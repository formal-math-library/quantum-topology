/-
The cochain complex of a lax functor from the cube to the Burnside category.
-/
import Canon.Burnside.Bicategory
import Canon.Burnside.Cube
import Canon.Lemmas.Algebra.FilteredCohomology
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.CorrespondencePullback
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Tactic.LinearCombination

/-!
# The cochain complex of a functor from the cube to the Burnside category

A lax functor `F` from the cube `2^n` to the Burnside category gives a cube of modules: the
functions on the set `F v` at the vertex `v`, and for a morphism `v ⟶ w` of the cube the
pull-back of functions along the correspondence `F (v ⟶ w)`, from the functions on `F w` to
the functions on `F v`.  With a sign on every edge of the cube, the cube of modules
totalises to a sequence of modules and maps: in the degree `m` the functions on the elements
over the vertices with `m` coordinates `1`, and the differential, which is the signed sum of
the pull-backs along the edges.  This is the cellular cochain complex of a realisation of `F`.

## Main definitions

* `Burnside.CubeCochain.Cochain F M m`: the cochains of degree `m`.
* `Burnside.CubeCochain.differential F S M sg m`: the differential for the signs `sg`.
* `Burnside.CubeCochain.gauge η m`: multiplication by a sign `η v` at every vertex `v`.

## Main results

* `Burnside.Correspondence.pullback_apply_eq_sum`: the pull-back as a matrix of cardinalities.
* `Burnside.CubeCochain.gauge_differential`: signs that differ by a gauge have differentials
  that correspond under the gauge.
* `Burnside.CubeCochain.nonempty_linearEquiv_homology_of_gauge`: they have isomorphic
  cohomology.
-/

universe u v w

open CategoryTheory

namespace Burnside

namespace Correspondence

variable {X Y Z : FiniteSet.{u}} (S : Type w) [Semiring S] (M : Type v) [AddCommMonoid M]
  [Module S M]

/-- The pull-back along a correspondence, as a sum over all elements of the correspondence. -/
theorem pullback_apply_eq_sum_ite [DecidableEq X.carrier] (A : Correspondence X Y)
    [Fintype A.carrier] (φ : Y.carrier → M) (x : X.carrier) :
    A.pullback S M φ x = ∑ a : A.carrier, if A.source a = x then φ (A.target a) else 0 := by
  rw [pullback_apply, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_ite]
  rw [Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp

/-- **The pull-back as a matrix.**  The pull-back of a function along a correspondence takes
at `x` the sum over `y` of the values of the function, each as many times as the correspondence
has elements from `x` to `y`. -/
theorem pullback_apply_eq_sum (A : Correspondence X Y) [Fintype Y.carrier]
    (φ : Y.carrier → M) (x : X.carrier) :
    A.pullback S M φ x =
      ∑ y : Y.carrier, Nat.card {a : A.carrier // A.source a = x ∧ A.target a = y} • φ y := by
  classical
  have := A.finite
  have : Fintype A.carrier := Fintype.ofFinite _
  rw [pullback_apply_eq_sum_ite]
  have h1 : ∀ a : A.carrier, (if A.source a = x then φ (A.target a) else 0) =
      ∑ y : Y.carrier, if A.source a = x ∧ A.target a = y then φ y else 0 := by
    intro a
    by_cases ha : A.source a = x
    · simp [ha]
    · simp [ha]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Correspondence

namespace CubeCochain

variable {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})

/-- The morphism of the cube from the vertex `v` to the vertex with the coordinate `c` of `v`
replaced by `0`: an edge of the cube if the coordinate was `1`, and an identity otherwise. -/
def edge (v : Cube n) (c : Fin n) :
    (⟨v⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨Function.update v.vertex c false⟩⟩ :=
  ⟨⟨⟨fun i => by
    change Function.update v.vertex c false i ≤ v.vertex i
    by_cases hi : i = c
    · subst hi
      rw [Function.update_self]
      exact Bool.false_le _
    · rw [Function.update_of_ne hi]⟩⟩⟩

/-- Replacing a coordinate `1` of a vertex by `0` lowers the number of coordinates `1` by
one. -/
theorem weight_update_false {v : Cube n} {m : ℕ} (hv : v.weight = m + 1)
    {c : Fin n} (hc : v.vertex c = true) :
    (Cube.mk (Function.update v.vertex c false)).weight = m := by
  unfold Cube.weight at hv ⊢
  have h : (Finset.univ.filter fun i => Function.update v.vertex c false i = true) =
      (Finset.univ.filter fun i => v.vertex i = true).erase c := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp
    · simp [hi]
  change (Finset.univ.filter fun i => Function.update v.vertex c false i = true).card = m
  rw [h, Finset.card_erase_of_mem (by simp [hc])]
  change (Finset.univ.filter fun i => v.vertex i = true).card = m + 1 at hv
  omega

variable (M : Type v) [AddCommGroup M]

/-- The cochains of degree `m` of a lax functor `F` from the cube to the Burnside category,
with values in `M`: a function on the set of `F` at every vertex with `m` coordinates `1`. -/
abbrev Cochain (m : ℕ) : Type (max u v) :=
  ∀ v : {v : Cube n // v.weight = m}, (F.obj ⟨v.1⟩).carrier → M

variable (S : Type w) [Ring S] [Module S M]

/-- **The differential of the cochains of a functor on the cube**, for signs `sg` of the
edges: `sg s c` is the sign of the edge at the vertex `s`, whose coordinate `c` is `0`, in the
direction `c`.  The differential of a cochain `g` is, over a vertex `v`, the sum, over the
coordinates `c` of `v` that are `1`, of the sign of the edge from `v` to the vertex `v` with
`c` replaced by `0`, times the pull-back along the correspondence of this edge of the part of
`g` over that vertex. -/
noncomputable def differential (sg : (Fin n → Bool) → Fin n → ℤ) (m : ℕ) :
    Cochain F M m →ₗ[S] Cochain F M (m + 1) :=
  LinearMap.pi fun v => ∑ c : Fin n,
    if h : v.1.vertex c = true then
      sg (Function.update v.1.vertex c false) c •
        ((F.map (edge v.1 c)).pullback S M ∘ₗ
          LinearMap.proj (⟨⟨Function.update v.1.vertex c false⟩, weight_update_false v.2 h⟩ :
            {v : Cube n // v.weight = m}))
    else 0

/-- The value of the differential of a cochain over a vertex `v`: the sum, over the coordinates `c`
of `v` that are `1`, of the sign of the edge into `v` in the direction `c` times the pull-back along
that edge of the part of the cochain over the vertex `v` with `c` replaced by `0`. -/
theorem differential_apply (sg : (Fin n → Bool) → Fin n → ℤ) (m : ℕ) (g : Cochain F M m)
    (v : {v : Cube n // v.weight = m + 1}) :
    differential F M S sg m g v = ∑ c : Fin n,
      if h : v.1.vertex c = true then
        sg (Function.update v.1.vertex c false) c •
          (F.map (edge v.1 c)).pullback S M
            (g ⟨⟨Function.update v.1.vertex c false⟩, weight_update_false v.2 h⟩)
      else 0 := by
  unfold differential
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : v.1.vertex c = true
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h]
    rfl

/-- Multiplication of the cochains by a sign `η s` at every vertex `s`, a gauge
transformation. -/
def gaugeMap (η : (Fin n → Bool) → ℤ) (m : ℕ) : Cochain F M m →ₗ[S] Cochain F M m :=
  LinearMap.pi fun v => η v.1.vertex • LinearMap.proj v

/-- Over a vertex `v` the gauge map multiplies a cochain by the sign `η v`. -/
@[simp]
theorem gaugeMap_apply (η : (Fin n → Bool) → ℤ) (m : ℕ) (g : Cochain F M m)
    (v : {v : Cube n // v.weight = m}) :
    gaugeMap F M S η m g v = η v.1.vertex • g v :=
  rfl

/-- Multiplication of the cochains by signs at the vertices is an isomorphism, its own
inverse. -/
def gauge (η : (Fin n → Bool) → ℤ) (hη : ∀ s, η s * η s = 1) (m : ℕ) :
    Cochain F M m ≃ₗ[S] Cochain F M m :=
  { gaugeMap F M S η m with
    invFun := gaugeMap F M S η m
    left_inv := fun g => funext fun v => by
      change gaugeMap F M S η m (gaugeMap F M S η m g) v = g v
      rw [gaugeMap_apply, gaugeMap_apply, smul_smul, hη, one_smul]
    right_inv := fun g => funext fun v => by
      change gaugeMap F M S η m (gaugeMap F M S η m g) v = g v
      rw [gaugeMap_apply, gaugeMap_apply, smul_smul, hη, one_smul] }

/-- Over a vertex `v` the gauge isomorphism multiplies a cochain by the sign `η v`. -/
@[simp]
theorem gauge_apply (η : (Fin n → Bool) → ℤ) (hη : ∀ s, η s * η s = 1) (m : ℕ)
    (g : Cochain F M m) (v : {v : Cube n // v.weight = m}) :
    gauge F M S η hη m g v = η v.1.vertex • g v :=
  rfl

/-- **Signs that differ by a gauge give corresponding differentials.**  If the signs `sg` and
`sg'` of the edges of the cube differ by the signs `η` of the vertices at the two ends of every
edge, then multiplication by `η` carries the differential for `sg` to the differential for
`sg'`. -/
theorem gauge_differential (sg sg' : (Fin n → Bool) → Fin n → ℤ) (η : (Fin n → Bool) → ℤ)
    (hη : ∀ s, η s * η s = 1)
    (h : ∀ s c, s c = false → sg s c = η s * sg' s c * η (Function.update s c true)) (m : ℕ)
    (g : Cochain F M m) :
    gauge F M S η hη (m + 1) (differential F M S sg m g) =
      differential F M S sg' m (gauge F M S η hη m g) := by
  funext v
  rw [gauge_apply, differential_apply, differential_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : v.1.vertex c = true
  · rw [dif_pos hc, dif_pos hc, gauge_apply, map_zsmul, smul_smul, smul_smul]
    congr 1
    have hupd : Function.update v.1.vertex c true = v.1.vertex :=
      Function.update_eq_self_iff.2 hc.symm
    have h1 := h (Function.update v.1.vertex c false) c
      (Function.update_self c false v.1.vertex)
    rw [Function.update_idem, hupd] at h1
    rw [h1]
    have h2 := hη v.1.vertex
    have h3 := hη (Function.update v.1.vertex c false)
    generalize η v.1.vertex = a at h2 ⊢
    generalize η (Function.update v.1.vertex c false) = b at h3 ⊢
    generalize sg' (Function.update v.1.vertex c false) c = d
    linear_combination (b * d) * h2
  · rw [dif_neg hc, dif_neg hc, smul_zero]

/-- **Gauge invariance of the cohomology.**  Signs of the edges of the cube that differ by
signs of the vertices give cochains with isomorphic cohomology in every degree. -/
theorem nonempty_linearEquiv_homology_of_gauge (sg sg' : (Fin n → Bool) → Fin n → ℤ)
    (η : (Fin n → Bool) → ℤ) (hη : ∀ s, η s * η s = 1)
    (h : ∀ s c, s c = false → sg s c = η s * sg' s c * η (Function.update s c true)) (m : ℕ) :
    Nonempty ((↥(LinearMap.ker (differential F M S sg m)) ⧸
        (FilteredCohomology.coboundaries (differential F M S sg) m).comap
          (LinearMap.ker (differential F M S sg m)).subtype) ≃ₗ[S]
      (↥(LinearMap.ker (differential F M S sg' m)) ⧸
        (FilteredCohomology.coboundaries (differential F M S sg') m).comap
          (LinearMap.ker (differential F M S sg' m)).subtype)) :=
  FilteredCohomology.nonempty_linearEquiv_homology_of_linearEquiv
    (differential F M S sg) (differential F M S sg') (gauge F M S η hη)
    (fun m g => gauge_differential F M S sg sg' η hη h m g) m

end CubeCochain

end Burnside

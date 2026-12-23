/-
The cohomology of a finite wedge of spheres is the product of the cohomologies of the spheres.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.BoxMap.WedgeMap
import Canon.Lemmas.BoxMap.WedgeWellPointed
import Mathlib.RingTheory.FiniteType

/-!
# The wedge axiom for finitely many spheres

The wedge `BoxMap.Wedge X k` of the spheres of dimension `k` over a set `X` contains the sphere
of every `x ∈ X`, by the inclusion `BoxMap.Wedge.incl k x`, and is mapped onto it by the
projection `BoxMap.Wedge.proj k x`, which sends the other spheres to the base point.  For a
finite set `X` and a finitely generated module of coefficients, the restrictions to the spheres
identify the cohomology of the wedge relative to its base point with the product of the
cohomologies of the spheres.

The restrictions are surjective, because the restriction to the sphere of `y` of a class pulled
back by the projection to the sphere of `x` is the class itself for `x = y` and zero otherwise.
In the dimension of the spheres both sides are isomorphic to the module of functions from `X`
to the coefficients, which is finitely generated, and a surjective endomorphism of a finitely
generated module over a commutative ring is injective; in the other degrees both sides vanish.

## Main definitions

* `BoxMap.Wedge.incl k x`: the inclusion of the sphere of `x` in the wedge.
* `BoxMap.Wedge.proj k x`: the projection of the wedge to the sphere of `x`.

## Main results

* `AlgebraicTopology.relativeCohomology.map_eq_zero_of_forall_mem`: a map of pairs with all its
  values in the subspace of the target induces zero on relative cohomology.
* `BoxMap.Wedge.bijective_relativeCohomology_map_incl`: the wedge axiom.
* `BoxMap.Wedge.relativeCohomology_eq_sum_map_proj`: every class of the wedge is the sum of
  the pull-backs by the projections of its restrictions to the spheres.
-/

universe u v w

open unitInterval

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- A continuous map of pairs `(X, S) → (Y, T)` all of whose values lie in `T` induces the zero
homomorphism on relative cohomology. -/
theorem relativeCohomology.map_eq_zero_of_forall_mem {S : Set X} {T : Set Y} (n : ℕ)
    (f : C(X, Y)) (hf : Set.MapsTo f S T) (h : ∀ x, f x ∈ T) :
    relativeCohomology.map R A n f hf = 0 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, LinearMap.zero_apply]
  have h0 : relativeCocycleMap R A n f hf φ = 0 := by
    refine Subtype.ext ?_
    change singularCochainMap R A n f (φ : singularCochain Y A n) = 0
    funext τ
    rw [singularCochainMap_apply]
    exact mem_relativeCochains_iff_forall.1 φ.2.1 _ fun s => by
      rw [toMap_toSSet_map]
      exact h _
  rw [h0, Submodule.Quotient.mk_zero]

end AlgebraicTopology

namespace BoxMap

namespace Wedge

open AlgebraicTopology

variable {X : Type u} {k : ℕ}

/-- The inclusion of the sphere of `x` in the wedge of the spheres over `X`: the point with
coordinates `p` of the sphere goes to the point with coordinates `p` in the box of `x`. -/
def incl (k : ℕ) (x : X) : C(Wedge PUnit.{u + 1} k, Wedge X k) :=
  ⟨Wedge.map fun _ => x, Wedge.continuous_map _⟩

/-- The inclusion of the sphere of `x` sends the point with coordinates `p` of the sphere to the
point with coordinates `p` in the box of `x`. -/
@[simp]
theorem incl_mk (x : X) (p : Fin k → I) : incl k x (mk PUnit.unit p) = mk x p :=
  rfl

/-- The inclusion of the sphere of `x` sends the base point to the base point. -/
@[simp]
theorem incl_base (k : ℕ) (x : X) : incl k x (base : Wedge PUnit.{u + 1} k) = base :=
  rfl

/-- The inclusion of a sphere in the wedge keeps the base point. -/
theorem mapsTo_incl (k : ℕ) (x : X) :
    Set.MapsTo (incl k x) {(base : Wedge PUnit.{u + 1} k)} {(base : Wedge X k)} := fun _ h => by
  rw [Set.mem_singleton_iff] at h ⊢
  rw [h, incl_base]

open Classical in
/-- The projection of the wedge of the spheres over `X` to the sphere of `x`, as a function:
the point with coordinates `p` in the box of `x` goes to the point with coordinates `p` of the
sphere, and the other boxes go to the base point. -/
noncomputable def projFun (k : ℕ) (x : X) : Wedge X k → Wedge PUnit.{u + 1} k :=
  Quot.lift
    (fun a : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} =>
      Sum.elim (fun q => if q.1 = x then Wedge.mk PUnit.unit q.2 else Wedge.base)
        (fun _ => (Wedge.base : Wedge PUnit.{u + 1} k)) a)
    (by
      have key : ∀ q : Σ _ : X, Fin k → unitInterval, (∃ j, q.2 j = 0 ∨ q.2 j = 1) →
          (if q.1 = x then Wedge.mk PUnit.unit q.2 else Wedge.base) =
            (Wedge.base : Wedge PUnit.{u + 1} k) := fun q hq => by
        split_ifs
        · exact Wedge.mk_eq_base _ hq
        · rfl
      rintro (q | _) (q' | _) ⟨h₁, h₂⟩
      · exact (key q h₁).trans (key q' h₂).symm
      · exact key q h₁
      · exact (key q' h₂).symm
      · rfl)

/-- The projection of the wedge to a sphere is continuous. -/
theorem continuous_projFun (k : ℕ) (x : X) : Continuous (projFun k x) := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, continuous_const⟩)
  refine continuous_sigma fun y => ?_
  by_cases h : y = x
  · simpa [h] using Wedge.continuous_mk (k := k) PUnit.unit.{u + 1}
  · simpa [h] using continuous_const

/-- The projection of the wedge of the spheres over `X` to the sphere of `x`: the point with
coordinates `p` in the box of `x` goes to the point with coordinates `p` of the sphere, and the
other boxes go to the base point. -/
noncomputable def proj (k : ℕ) (x : X) : C(Wedge X k, Wedge PUnit.{u + 1} k) :=
  ⟨projFun k x, continuous_projFun k x⟩

/-- The projection to the sphere of `x` sends the base point to the base point. -/
@[simp]
theorem proj_base (k : ℕ) (x : X) : proj k x (base : Wedge X k) = base :=
  rfl

/-- The projection to the sphere of `x` sends the point with coordinates `p` in the box of `x` to
the point with coordinates `p` of the sphere. -/
@[simp]
theorem proj_mk_self (x : X) (p : Fin k → unitInterval) :
    proj k x (Wedge.mk x p) = Wedge.mk PUnit.unit p :=
  if_pos rfl

/-- The projection to the sphere of `x` sends every point in the box of another element to the base
point. -/
theorem proj_mk_of_ne {x y : X} (h : y ≠ x) (p : Fin k → unitInterval) :
    proj k x (Wedge.mk y p) = base :=
  if_neg h

/-- The projection of the wedge to a sphere keeps the base point. -/
theorem mapsTo_proj (k : ℕ) (x : X) :
    Set.MapsTo (proj k x) {(base : Wedge X k)} {(base : Wedge PUnit.{u + 1} k)} := fun _ h => by
  rw [Set.mem_singleton_iff] at h ⊢
  rw [h, proj_base]

/-- The inclusion of the sphere of `x` followed by the projection to it is the identity. -/
theorem proj_comp_incl_self (k : ℕ) (x : X) :
    (proj k x).comp (incl k x) = ContinuousMap.id (Wedge PUnit.{u + 1} k) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk u p => exact proj_mk_self x p

/-- The inclusion of the sphere of `y` followed by the projection to the sphere of another
element is constant. -/
theorem proj_incl_of_ne {x y : X} (h : y ≠ x) (z : Wedge PUnit.{u + 1} k) :
    proj k x (incl k y z) = base := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk u p => exact proj_mk_of_ne h p

variable (R : Type w) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The restriction to the sphere of `x` of the pull-back of a class by the projection to the
sphere of `x` is the class. -/
theorem relativeCohomology_map_incl_map_proj_self (k m : ℕ) (x : X)
    (d : relativeCohomology R (Wedge PUnit.{u + 1} k) M {(base : Wedge PUnit.{u + 1} k)} m) :
    relativeCohomology.map R M m (incl k x) (mapsTo_incl k x)
      (relativeCohomology.map R M m (proj k x) (mapsTo_proj k x) d) = d := by
  have hid : Set.MapsTo (ContinuousMap.id (Wedge PUnit.{u + 1} k))
      {(base : Wedge PUnit.{u + 1} k)} {(base : Wedge PUnit.{u + 1} k)} := fun _ h => h
  rw [relativeCohomology.map_map R M m (proj k x) (incl k x) (mapsTo_proj k x) (mapsTo_incl k x) d
      ((mapsTo_proj k x).comp (mapsTo_incl k x)),
    relativeCohomology.map_congr R M m _ hid (proj_comp_incl_self k x),
    relativeCohomology.map_id, LinearMap.id_apply]

/-- The restriction to the sphere of `y` of the pull-back of a class by the projection to the
sphere of another element is zero. -/
theorem relativeCohomology_map_incl_map_proj_of_ne (k m : ℕ) {x y : X} (h : y ≠ x)
    (d : relativeCohomology R (Wedge PUnit.{u + 1} k) M {(base : Wedge PUnit.{u + 1} k)} m) :
    relativeCohomology.map R M m (incl k y) (mapsTo_incl k y)
      (relativeCohomology.map R M m (proj k x) (mapsTo_proj k x) d) = 0 := by
  rw [relativeCohomology.map_map R M m (proj k x) (incl k y) (mapsTo_proj k x) (mapsTo_incl k y) d
      ((mapsTo_proj k x).comp (mapsTo_incl k y)),
    relativeCohomology.map_eq_zero_of_forall_mem R M m _ _ fun z => proj_incl_of_ne h z,
    LinearMap.zero_apply]

/-- The restriction to the sphere of `y` of the sum of the pull-backs, by the projections, of
one class for every sphere is the class for the sphere of `y`. -/
theorem relativeCohomology_map_incl_sum_map_proj [Fintype X] (k m : ℕ)
    (d : X → relativeCohomology R (Wedge PUnit.{u + 1} k) M {(base : Wedge PUnit.{u + 1} k)} m)
    (y : X) :
    relativeCohomology.map R M m (incl k y) (mapsTo_incl k y)
      (∑ x : X, relativeCohomology.map R M m (proj k x) (mapsTo_proj k x) (d x)) = d y := by
  rw [map_sum, Finset.sum_eq_single y
    (fun x _ hx => relativeCohomology_map_incl_map_proj_of_ne R M k m (Ne.symm hx) (d x))
    (fun hy => absurd (Finset.mem_univ y) hy),
    relativeCohomology_map_incl_map_proj_self]

/-- **The wedge axiom for finitely many spheres** and a finitely generated module of
coefficients: the restrictions to the spheres identify the cohomology of the wedge relative to
its base point with the product of the cohomologies of the spheres. -/
theorem bijective_relativeCohomology_map_incl [Finite X] [Module.Finite R M] (k m : ℕ) :
    Function.Bijective fun (c : relativeCohomology R (Wedge X k) M {(base : Wedge X k)} m)
      (x : X) => relativeCohomology.map R M m (incl k x) (mapsTo_incl k x) c := by
  have := Fintype.ofFinite X
  have hsurj : Function.Surjective fun
      (c : relativeCohomology R (Wedge X k) M {(base : Wedge X k)} m) (x : X) =>
        relativeCohomology.map R M m (incl k x) (mapsTo_incl k x) c := fun d =>
    ⟨∑ x : X, relativeCohomology.map R M m (proj k x) (mapsTo_proj k x) (d x),
      funext fun y => relativeCohomology_map_incl_sum_map_proj R M k m d y⟩
  refine ⟨?_, hsurj⟩
  by_cases h : m = k
  · subst h
    obtain ⟨e⟩ := nonempty_relativeCohomology_linearEquiv R M X m
    obtain ⟨e₁⟩ := nonempty_relativeCohomology_linearEquiv R M PUnit.{u + 1} m
    let e₂ : (X → relativeCohomology R (Wedge PUnit.{u + 1} m) M
        {(base : Wedge PUnit.{u + 1} m)} m) ≃ₗ[R] (X → M) :=
      LinearEquiv.piCongrRight fun _ => e₁.trans (LinearEquiv.funUnique PUnit.{u + 1} R M)
    let Φ : relativeCohomology R (Wedge X m) M {(base : Wedge X m)} m →ₗ[R]
        (X → relativeCohomology R (Wedge PUnit.{u + 1} m) M
          {(base : Wedge PUnit.{u + 1} m)} m) :=
      LinearMap.pi fun x => relativeCohomology.map R M m (incl m x) (mapsTo_incl m x)
    have hΦ : Function.Surjective Φ := hsurj
    have hinj : Function.Injective ((e₂.toLinearMap.comp Φ).comp e.symm.toLinearMap) :=
      OrzechProperty.injective_of_surjective_endomorphism _
        ((e₂.surjective.comp hΦ).comp e.symm.surjective)
    intro c c' hcc'
    have h' : Φ c = Φ c' := hcc'
    apply e.injective
    apply hinj
    change e₂ (Φ (e.symm (e c))) = e₂ (Φ (e.symm (e c')))
    rw [e.symm_apply_apply, e.symm_apply_apply, h']
  · have := subsingleton_relativeCohomology_of_ne R M X h
    exact Function.injective_of_subsingleton _

/-- Every class of a finite wedge of spheres is the sum of the pull-backs, by the projections
to the spheres, of its restrictions to the spheres. -/
theorem relativeCohomology_eq_sum_map_proj [Fintype X] [Module.Finite R M] (k m : ℕ)
    (c : relativeCohomology R (Wedge X k) M {(base : Wedge X k)} m) :
    c = ∑ x : X, relativeCohomology.map R M m (proj k x) (mapsTo_proj k x)
      (relativeCohomology.map R M m (incl k x) (mapsTo_incl k x) c) :=
  (bijective_relativeCohomology_map_incl R M k m).1 <| funext fun y =>
    (relativeCohomology_map_incl_sum_map_proj R M k m
      (fun x => relativeCohomology.map R M m (incl k x) (mapsTo_incl k x) c) y).symm

end Wedge

end BoxMap

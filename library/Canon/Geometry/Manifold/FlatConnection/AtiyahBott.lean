/-
The symplectic form of Atiyah–Bott and Goldman on twisted cohomology of a closed surface.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Geometry.Manifold.LieGroup.InvariantPolynomial

/-!
# The form of Atiyah and Bott at a flat connection

A flat connection on a closed oriented surface of genus `g`, or on the punctured surface with a
central element `d` as holonomy around the puncture, is given up to gauge by a point `ρ` of
`FlatConnection.centralHolonomyVariety g G d`.  The twisted first cohomology at `ρ` consists of
the tuples of Lie algebra elements, one for each generator, that are killed by the derivative of
the relator, modulo those coming from conjugation.  An invariant symmetric form on the Lie algebra
gives an alternating form on it, the cup product evaluated on the fundamental class.

## Main definitions

* `FlatConnection.twistedCohomology`: cocycles on the generators modulo coboundaries.
* `FlatConnection.surfacePairing`: the form on this cohomology for an invariant form `B`.
* `FlatConnection.atiyahBottGoldmanForm`: the case of the adjoint representation of a Lie group.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FlatConnection

section Representation

variable {g : ℕ} {G : Type*} [Group G] {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  (A : Representation k G V) (ρ : Fin g × Fin 2 → G)

/-- The tuple that an infinitesimal conjugation `ξ` induces on the generators. -/
def infinitesimalConj : V →ₗ[k] Fin g × Fin 2 → V :=
  LinearMap.pi fun x => A (ρ x) - 1

/-- The first cohomology of the surface twisted by `A` and `ρ`: tuples killed by the derivative
of the relator, modulo the infinitesimal conjugations. -/
abbrev twistedCohomology : Type _ :=
  tangentCocycles A ρ ⧸
    (LinearMap.range (infinitesimalConj A ρ)).comap (tangentCocycles A ρ).subtype

/-- `A` at the value of `ρ` on the first `l` letters of the relator. -/
def prefixOp (l : ℕ) : V →ₗ[k] V :=
  A (FreeGroup.lift ρ (FreeGroup.mk ((surfaceWord g).take l)))

theorem prefixOp_succ (l : Fin (surfaceWord g).length) :
    prefixOp A ρ (l + 1) =
      prefixOp A ρ l * A (FreeGroup.lift ρ (FreeGroup.mk [(surfaceWord g).get l])) := by
  rw [prefixOp, prefixOp, ← map_mul, ← map_mul, FreeGroup.mul_mk, List.get_eq_getElem,
    List.take_succ_eq_append_getElem l.2]

theorem termCocycle_infinitesimalConj (l : Fin (surfaceWord g).length) (ξ : V) :
    termCocycle A ρ l (infinitesimalConj A ρ ξ) =
      prefixOp A ρ (l + 1) ξ - prefixOp A ρ l ξ := by
  rw [prefixOp_succ, Module.End.mul_apply, ← map_sub, termCocycle, LinearMap.comp_apply]
  refine congrArg (prefixOp A ρ l) ?_
  obtain ⟨x, _ | _⟩ := (surfaceWord g).get l <;>
    simp [letterCocycle, infinitesimalConj]

theorem sum_apply_get_surfaceWord {M : Type*} [AddCommMonoid M]
    (h : (Fin g × Fin 2) × Bool → M) :
    ∑ l, h ((surfaceWord g).get l) = ∑ x, (h (x, true) + h (x, false)) := by
  rw [← List.sum_ofFn, List.ofFn_comp' (f := (surfaceWord g).get) (g := h), List.ofFn_get,
    surfaceWord, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    Fintype.sum_prod_type, ← List.sum_ofFn, List.ofFn_eq_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp [Fin.sum_univ_two]
  abel

theorem sum_Iio_eq_sum_range {M : Type*} [AddCommMonoid M] {n : ℕ} (l : Fin n) (f : ℕ → M) :
    ∑ m ∈ Finset.Iio l, f m = ∑ m ∈ Finset.range l, f m := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
  rfl

variable {A ρ} {B : LinearMap.BilinForm k V}

theorem prefixOp_zero : prefixOp A ρ 0 = 1 := by
  simp [prefixOp, ← FreeGroup.one_eq_mk]

theorem sum_termCocycle {v : Fin g × Fin 2 → V} (hv : v ∈ tangentCocycles A ρ) :
    ∑ l, termCocycle A ρ l v = 0 := by
  simpa [tangentCocycles] using hv

theorem infinitesimalConj_mem (hP : A (FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g))) = 1)
    (ξ : V) : infinitesimalConj A ρ ξ ∈ tangentCocycles A ρ := by
  have hlast : prefixOp A ρ (surfaceWord g).length ξ = ξ := by
    rw [prefixOp, List.take_length, hP, Module.End.one_apply]
  simp only [tangentCocycles, LinearMap.mem_ker, LinearMap.sum_apply,
    termCocycle_infinitesimalConj]
  rw [Fin.sum_univ_eq_sum_range (fun l => prefixOp A ρ (l + 1) ξ - prefixOp A ρ l ξ),
    Finset.sum_range_sub (fun l => prefixOp A ρ l ξ), hlast, prefixOp_zero, Module.End.one_apply,
    sub_self]

theorem apply_apply_eq (hB : ∀ a x y, B (A a x) (A a y) = B x y) (a : G) (x y : V) :
    B x (A a⁻¹ y) = B (A a x) y := by
  conv_lhs => rw [← hB a, Representation.self_inv_apply]

theorem apply_letterCocycle (hB : ∀ a x y, B (A a x) (A a y) = B x y)
    (u v : Fin g × Fin 2 → V) (y : (Fin g × Fin 2) × Bool) :
    B (letterCocycle A ρ y u) (letterCocycle A ρ y v) = B (u y.1) (v y.1) := by
  obtain ⟨x, _ | _⟩ := y <;> simp [letterCocycle, hB]

theorem goldmanForm_infinitesimalConj (hB : ∀ a x y, B (A a x) (A a y) = B x y) (ξ : V)
    {v : Fin g × Fin 2 → V} (hv : v ∈ tangentCocycles A ρ) :
    goldmanForm A B ρ (infinitesimalConj A ρ ξ) v = 0 := by
  have hin : ∀ l : Fin (surfaceWord g).length,
      ∑ m ∈ Finset.Iio l, B (termCocycle A ρ m (infinitesimalConj A ρ ξ)) (termCocycle A ρ l v) =
        B ξ (letterCocycle A ρ ((surfaceWord g).get l) v) - B ξ (termCocycle A ρ l v) := by
    intro l
    rw [← LinearMap.sum_apply, ← map_sum,
      Finset.sum_congr rfl fun m _ => termCocycle_infinitesimalConj A ρ m ξ,
      sum_Iio_eq_sum_range l (fun m => prefixOp A ρ (m + 1) ξ - prefixOp A ρ m ξ),
      Finset.sum_range_sub (fun m => prefixOp A ρ m ξ), prefixOp_zero, Module.End.one_apply,
      map_sub, LinearMap.sub_apply]
    exact congrArg (· - _) (hB _ _ _)
  simp only [goldmanForm, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.proj_apply, hin, Finset.sum_sub_distrib, ← map_sum, sum_termCocycle hv, map_zero,
    sub_zero]
  rw [sum_apply_get_surfaceWord (fun y => letterCocycle A ρ y v), map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [letterCocycle, infinitesimalConj, apply_apply_eq hB]
  ring

theorem goldmanForm_swap (hs : B.IsSymm) (hB : ∀ a x y, B (A a x) (A a y) = B x y)
    {u v : Fin g × Fin 2 → V} (hu : u ∈ tangentCocycles A ρ) :
    goldmanForm A B ρ v u = -goldmanForm A B ρ u v := by
  set p := fun l => termCocycle A ρ l u
  set q := fun l => termCocycle A ρ l v
  have hdiag : ∑ l, B (p l) (q l) = ∑ x, B (u x) (v x) + ∑ x, B (u x) (v x) := by
    rw [← Finset.sum_add_distrib, ← sum_apply_get_surfaceWord (fun y => B (u y.1) (v y.1))]
    exact Finset.sum_congr rfl fun l _ => (hB _ _ _).trans (apply_letterCocycle hB u v _)
  have hsplit : ∀ l : Fin (surfaceWord g).length,
      ∑ m, B (p m) (q l) =
        ∑ m ∈ Finset.Iio l, B (p m) (q l) + B (p l) (q l) + ∑ m ∈ Finset.Ioi l, B (p m) (q l) := by
    intro l
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ l)]
    simp only [not_le, Finset.filter_ge_eq_Iic, Finset.filter_lt_eq_Ioi]
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm (B (p l) (q l))]
  have hall : ∑ l, ∑ m, B (p m) (q l) = 0 := by
    simp only [← LinearMap.sum_apply, ← map_sum, p, sum_termCocycle hu, map_zero,
      LinearMap.zero_apply, Finset.sum_const_zero]
  have hswap : ∑ l, ∑ m ∈ Finset.Ioi l, B (p m) (q l) =
      ∑ l, ∑ m ∈ Finset.Iio l, B (q m) (p l) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun m => Finset.Iio m) (by simp)]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => hs.eq _ _
  simp only [hsplit, Finset.sum_add_distrib, hdiag, hswap] at hall
  simp only [goldmanForm, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.proj_apply, hs.eq (v _) (u _)]
  change ∑ l, ∑ m ∈ Finset.Iio l, B (q m) (p l) + _ =
    -(∑ l, ∑ m ∈ Finset.Iio l, B (p m) (q l) + _)
  linear_combination hall

/-- An infinitesimal conjugation pairs to zero with every cocycle, on either side. -/
theorem goldmanForm_infinitesimalConj_both (hs : B.IsSymm)
    (hB : ∀ a x y, B (A a x) (A a y) = B x y)
    (hP : A (FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g))) = 1) (ξ : V)
    {v : Fin g × Fin 2 → V} (hv : v ∈ tangentCocycles A ρ) :
    goldmanForm A B ρ (infinitesimalConj A ρ ξ) v = 0 ∧
      goldmanForm A B ρ v (infinitesimalConj A ρ ξ) = 0 := by
  have h := goldmanForm_infinitesimalConj hB ξ hv
  refine ⟨h, ?_⟩
  rw [goldmanForm_swap hs hB (infinitesimalConj_mem hP ξ), h, neg_zero]

variable (B ρ) in
/-- The cup product of two twisted classes, paired by `B` and evaluated on the fundamental class:
`FlatConnection.goldmanForm` on representing cocycles. -/
def surfacePairing (hs : B.IsSymm) (hB : ∀ a x y, B (A a x) (A a y) = B x y)
    (hP : A (FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g))) = 1) :
    LinearMap.BilinForm k (twistedCohomology A ρ) :=
  let S := (LinearMap.range (infinitesimalConj A ρ)).comap (tangentCocycles A ρ).subtype
  let Φ := (goldmanForm A B ρ).compl₁₂ (tangentCocycles A ρ).subtype
    (tangentCocycles A ρ).subtype
  have h1 : ∀ u ∈ S, ∀ v, Φ u v = 0 := fun u ⟨ξ, hξ⟩ v => by
    have h := goldmanForm_infinitesimalConj_both hs hB hP ξ v.2
    rw [hξ] at h
    simp_all [Φ]
  have h2 : ∀ v ∈ S, ∀ u, Φ u v = 0 := fun v ⟨ξ, hξ⟩ u => by
    have h := goldmanForm_infinitesimalConj_both hs hB hP ξ u.2
    rw [hξ] at h
    simp_all [Φ]
  (S.liftQ (S.liftQ Φ.flip fun v hv => LinearMap.ext fun u => h2 v hv u).flip fun u hu =>
    LinearMap.ext fun q => by
      induction q using Submodule.Quotient.induction_on
      exact h1 u hu _)

end Representation

variable {g : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {d : Subgroup.center G}

omit [TopologicalSpace G] in
theorem centralHolonomyVariety.lift_relator (ρ : centralHolonomyVariety g G d) :
    FreeGroup.lift (fun x => ρ.1 (some x)) (FreeGroup.mk (surfaceWord g)) = d.1 := by
  have h := ρ.2.1 _ (Set.mem_insert _ _)
  have h3 : (FreeGroup.lift ρ.1).comp (FreeGroup.map some) =
      FreeGroup.lift fun x => ρ.1 (some x) :=
    FreeGroup.ext_hom _ _ fun x => by simp
  rwa [map_mul, map_inv, FreeGroup.lift_apply_of, ← MonoidHom.comp_apply, h3, mul_inv_eq_one,
    ρ.2.2] at h

theorem adjointRepresentation_center (d : Subgroup.center G) :
    LieGroup.adjointRepresentation I G d.1 = 1 := by
  have h : (fun a : G => d.1 * a * d.1⁻¹) = id := funext fun a => by
    rw [← Subgroup.mem_center_iff.1 d.2 a, mul_inv_cancel_right]; rfl
  change (LieGroup.adjointRep I d.1).toLinearMap = 1
  unfold LieGroup.adjointRep
  rw [h, mfderiv_id]
  rfl

/-- The symplectic form of Atiyah and Bott at the flat connection on a closed oriented surface
of genus `g` given by `ρ`, where `d` is the central holonomy around a puncture (`d = 1` without
one): on the classes `[δA]`, `[δB]` of twisted first cohomology it is `∫ ⟨δA ∧ δB⟩`, the cup
product of the cocycles paired by the invariant form and evaluated on the fundamental class.

See more: andersen-asymptotic-faithfulness p.5
See more: teleman-five-lectures-tft p.7; andersen-asymptotic-faithfulness p.5
Convention: `H¹(Σ; d_A)` and the integral are written in group cohomology, with the polygon spelling `∏ [aᵢ, bᵢ]` run anticlockwise; `G` is any Lie group; the form is given on `H¹` at every point, which is the tangent space of the moduli space at the irreducible ones. -/
def atiyahBottGoldmanForm (B : LieGroup.OrthogonalStructure I G)
    (ρ : centralHolonomyVariety g G d) :
    LinearMap.BilinForm ℝ
      (twistedCohomology (LieGroup.adjointRepresentation I G) fun x => ρ.1 (some x)) :=
  surfacePairing (A := LieGroup.adjointRepresentation I G) (fun x => ρ.1 (some x)) B.form
    B.isSymm B.adjoint_invariant
    (by rw [centralHolonomyVariety.lift_relator, adjointRepresentation_center])

end FlatConnection

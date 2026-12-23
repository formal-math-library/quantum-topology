/-
A Johnson value is determined where the group is free and the form is symplectic.
-/
import Canon.Lemmas.GroupTheory.CommutatorWedge
import Canon.Lemmas.LinearAlgebra.ExteriorContraction
import Canon.Lemmas.Surface.JohnsonValue
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Surface.JohnsonHomomorphism
import Canon.Surface.SymplecticBasis

/-!
# Uniqueness of the Johnson value from a symplectic basis

On a free group a Johnson value is seen by the wedge class of the displacement, so all its
contractions with the functionals `a ↦ Q(a, h x)` are determined; for a symplectic form these are
all functionals.  A surface with one boundary circle has free fundamental group.

## Main results

* `FiniteTypeFoundations.MoritaCore.johnsonValue_eq_of_free`: uniqueness on a free group.
* `FiniteTypeFoundations.MoritaCore.exists_mulEquiv_freeGroup`: the group is free at every point.
-/

open AlgebraicTopology Function Set
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

/-- **Uniqueness.**  On a free group with a surjective additive class map and a symplectic form
two Johnson values of one map are equal. -/
theorem johnsonValue_eq_of_free {G X A : Type*} [Group G] [AddCommGroup A] [Module ℤ A] {g : ℕ}
    (e : G ≃* FreeGroup X) {h : G → A} (hadd : ∀ x y, h (x * y) = h x + h y)
    (hsurj : Surjective h) (b : Module.Basis (Fin g ⊕ Fin g) ℤ A) {Q : LinearMap.BilinForm ℤ A}
    (hQ : ∀ i j, Q (b i) (b j) = -Matrix.J (Fin g) ℤ i j) {θ : G → G} {t t' : ⋀[ℤ]^3 A}
    (ht : Surface.IsJohnsonValue h Q θ t) (ht' : Surface.IsJohnsonValue h Q θ t') : t = t' := by
  let hF : FreeGroup X →* Multiplicative A :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (h (e.symm a))) fun a a' => by
      rw [map_mul, hadd]
      rfl
  have hh : ∀ x, (hF (e x)).toAdd = h x := fun x => by simp [hF]
  have hθ : ∀ x, e (θ x) = (fun a => e (θ (e.symm a))) (e x) := fun x => by simp
  rw [Surface.isJohnsonValue_iff_of_mulEquiv (h' := fun a => (hF a).toAdd)
    (θ' := fun a => e (θ (e.symm a))) e hh hθ] at ht ht'
  obtain ⟨w, hwadd, hwcomm, hwzero⟩ := FreeGroup.exists_commutatorWedge b hF
  have key : ∀ {s : ⋀[ℤ]^3 A}, Surface.IsJohnsonValue (fun a => (hF a).toAdd) Q
      (fun a => e (θ (e.symm a))) s → ∀ a, CliffordAlgebra.contractLeft (Q.flip (hF a).toAdd)
        (s : ExteriorAlgebra ℤ A) = w (e (θ (e.symm a)) * a⁻¹) := by
    intro s hs a
    obtain ⟨n, y, z, hy, hsum⟩ := hs a
    have hprod : ∀ (n : ℕ) (y z : Fin n → FreeGroup X),
        w (List.ofFn fun i => ⁅y i, z i⁆).prod =
          ∑ i, ExteriorAlgebra.ι ℤ (hF (y i)).toAdd * ExteriorAlgebra.ι ℤ (hF (z i)).toAdd := by
      intro n
      induction n with
      | zero => intro y z; simp [hwzero 1 (one_mem _)]
      | succ n ih =>
        intro y z
        rw [List.ofFn_succ, List.prod_cons, hwadd _ (Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)), hwcomm, ih, Fin.sum_univ_succ]
    have h1 := hwadd _ (Subgroup.lowerCentralSeries_antitone _ one_le_two hy)
      (List.ofFn fun i => ⁅y i, z i⁆).prod
    rw [inv_mul_cancel_right, hwzero _ hy, zero_add, hprod] at h1
    exact hsum.symm.trans h1.symm
  have hflip : ∀ r, CliffordAlgebra.contractLeft (Q.flip (b r)) (t : ExteriorAlgebra ℤ A) =
      CliffordAlgebra.contractLeft (Q.flip (b r)) (t' : ExteriorAlgebra ℤ A) := fun r => by
    obtain ⟨x, hx⟩ := hsurj (b r)
    rw [← hx, ← hh x, key ht, key ht']
  refine Subtype.ext (ExteriorAlgebra.eq_of_contractLeft_coord_eq b three_ne_zero t.2 t'.2
    fun r => ?_)
  rcases r with i | i
  · have : b.coord (.inl i) = Q.flip (b (.inr i)) := b.ext fun p => by
      rw [LinearMap.BilinForm.flip_apply, hQ]
      rcases p with j | j <;> rcases eq_or_ne j i with rfl | hji <;> simp [Matrix.J, *]
    rw [this, hflip]
  · have : b.coord (.inr i) = -Q.flip (b (.inl i)) := b.ext fun p => by
      rw [LinearMap.neg_apply, LinearMap.BilinForm.flip_apply, hQ]
      rcases p with j | j <;> rcases eq_or_ne j i with rfl | hji <;> simp [Matrix.J, *]
    rw [this, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, hflip]

/-- The fundamental group of a surface of type `(g, 1, 0)` is free at every point. -/
theorem exists_mulEquiv_freeGroup {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (x₀ : S) :
    Nonempty (FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) := by
  have := hS.pathConnectedSpace
  obtain ⟨x, hx⟩ : (TopManifold.boundary 2 S).Nonempty := by
    have hbd := hS.topManifold_boundary_eq_setOf_not_isPlanarAt
    obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hS
    have hM : ∀ y : Surface.standard g, Surface.IsPlanarAt y := Surface.StandardModel.exists_chart g
    have hmem : D 0 (Surface.circlePlane 1) ∈
        ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard g)))ᶜ :=
      Surface.circles_subset_compl_discs D P (fun j => (hD j).injective) hdisj hDP
        (mem_iUnion.2 ⟨0, Surface.circlePlane 1,
          mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane 1), rfl⟩)
    refine ⟨e.symm ⟨_, hmem⟩, ?_⟩
    rw [hbd, mem_ofPred_eq, ← Surface.isPlanarAt_homeomorph_iff e,
      Surface.not_isPlanarAt_compl_discs_iff D (P : Set (Surface.standard g)) hM
        (fun j => (hD j).continuous) P.finite_toSet, e.apply_symm_apply]
    exact mem_iUnion.2 ⟨0, Surface.circlePlane 1,
      mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane 1), rfl⟩
  obtain ⟨γ, hγ, hrange, -⟩ := hS.exists_boundaryCircle hx
  obtain ⟨e, -⟩ := hS.exists_mulEquiv_circleClass γ hγ fun z => by
    have h : γ z ∈ TopManifold.boundary 2 S := hrange ▸ mem_range_self z
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt] at h
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ (γ 1)).trans e⟩

/-- **Uniqueness of the Johnson homomorphism** on a surface with one boundary circle whose
homology has a basis that is symplectic for the form. -/
theorem johnsonValue_eq {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (x₀ : S)
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : ∀ i j, Q (b i) (b j) = -Matrix.J (Fin g) ℤ i j)
    {θ : (FundamentalGroup S x₀)ᵐᵒᵖ → (FundamentalGroup S x₀)ᵐᵒᵖ}
    {t t' : ⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (ht : Surface.IsJohnsonValue (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
      Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x.unop)) Q θ t)
    (ht' : Surface.IsJohnsonValue (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
      Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x.unop)) Q θ t') :
    t = t' := by
  have := hS.pathConnectedSpace
  obtain ⟨e⟩ := exists_mulEquiv_freeGroup hS x₀
  refine johnsonValue_eq_of_free ((MulEquiv.inv' (FundamentalGroup S x₀)).symm.trans e)
    (fun x y => ?_) (fun a => ?_) b hQ ht ht'
  · rw [MulOpposite.unop_mul, ofMul_mul, map_add, add_comm]
  · obtain ⟨y, rfl⟩ :=
      Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ a
    exact ⟨MulOpposite.op y.toMul, rfl⟩

end FiniteTypeFoundations.MoritaCore

end

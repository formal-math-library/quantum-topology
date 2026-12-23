import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle


noncomputable section

namespace FiniteGaugeBundleWidening.AutMassProbe

open CategoryTheory MulOpposite Topology PrincipalBundle
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

variable (G) in
abbrev trivialBundle (M : Type) [TopologicalSpace M] : PrincipalBundle.{0} G M :=
  letI : MulAction Gᵐᵒᵖ (M × G) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Gᵐᵒᵖ (M × G) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
  { E := M × G
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (M × G)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by
          simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ]
        target_eq := by
          simp only [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, True.intro, fun _ _ _ => rfl⟩ }

def funGauge {M : Type} [TopologicalSpace M] (f : C(M, G)) : Aut (trivialBundle G M) where
  hom := Hom.mk ⟨fun x : M × G => (x.1, f x.1 * x.2), by fun_prop⟩ (fun _ => rfl)
    (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)
  inv := Hom.mk ⟨fun x : M × G => (x.1, (f x.1)⁻¹ * x.2), by fun_prop⟩ (fun _ => rfl)
    (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)
  hom_inv_id := Hom.ext (ContinuousMap.ext fun x => Prod.ext rfl (inv_mul_cancel_left _ _))
  inv_hom_id := Hom.ext (ContinuousMap.ext fun x => Prod.ext rfl (mul_inv_cancel_left _ _))

theorem funGauge_injective {M : Type} [TopologicalSpace M] :
    Function.Injective (funGauge (G := G) (M := M)) := by
  intro f f' h
  refine ContinuousMap.ext fun m => ?_
  have h2 := congrArg
    (fun α : Aut (trivialBundle G M) => (Hom.toFun α.hom (m, (1 : G))).2) h
  change f m * 1 = f' m * 1 at h2
  rwa [mul_one, mul_one] at h2

theorem infinite_aut_trivialBundle_nat [Nontrivial G] :
    Infinite (Aut (trivialBundle G ℕ)) :=
  haveI : Infinite C(ℕ, G) :=
    Infinite.of_injective _ (ContinuousMap.equivFnOfDiscrete (α := ℕ) (β := G)).symm.injective
  Infinite.of_injective _ funGauge_injective

theorem isoClassMass_mk_eq {C : Type*} [Category C] (x : C) :
    isoClassMass (Quotient.mk (isIsomorphicSetoid C) x) = autMass x := by
  obtain ⟨e⟩ := Quotient.mk_out (s := isIsomorphicSetoid C) x
  simp only [isoClassMass, autMass, ENat.card_congr (Iso.conjAut e).toEquiv]

theorem autMass_trivialBundle_nat [Finite G] [Nontrivial G] :
    autMass (trivialBundle G ℕ) = 0 ∧
      isoClassMass (Quotient.mk (isIsomorphicSetoid _) (trivialBundle G ℕ)) = 0 ∧
      ¬ Finite (Aut (trivialBundle G ℕ)) := by
  have := infinite_aut_trivialBundle_nat (G := G)
  have h0 : autMass (trivialBundle G ℕ) = 0 := by
    rw [autMass, ENat.card_eq_top_of_infinite, ENat.toENNReal_top, ENNReal.inv_top]
  exact ⟨h0, (isoClassMass_mk_eq _).trans h0, not_finite_iff_infinite.2 inferInstance⟩

theorem autMass_eq_inv_natCard_pos {C : Type*} [Category C] (x : C) [Finite (Aut x)] :
    autMass x = ((Nat.card (Aut x) : ℝ≥0∞))⁻¹ ∧ autMass x ≠ 0 := by
  have h : autMass x = ((Nat.card (Aut x) : ℝ≥0∞))⁻¹ := by
    rw [autMass, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
  exact ⟨h, by rw [h, ENNReal.inv_ne_zero]; exact ENNReal.natCast_ne_top _⟩

end FiniteGaugeBundleWidening.AutMassProbe

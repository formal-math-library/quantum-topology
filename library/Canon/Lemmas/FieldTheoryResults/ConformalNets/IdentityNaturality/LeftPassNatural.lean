/-
The left identity on morphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.ExpandedTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit

/-!
# The left identity on morphisms

An isomorphism of defects induces a morphism of left identity sectors, the canonical unitary read
through twists by one collapse.

## Main results

* `FieldTheoryResults.ConformalNets.exists_leftUnitHom`: the left identity on morphisms, through the twists.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A A' B B' : FiniteNet}

/-- **An isomorphism of defects induces a morphism of left identity sectors**, the canonical
unitary read through twists by one collapse. -/
theorem exists_leftUnitHom {c : ℝ → ℝ} {hc : IsGapCollapse c} {D : Defect A B}
    {D' : Defect A' B'}
    {α : NormalStarAlgHom ((O.comp (Defect.identity A) D).net.alg standard).alg
      (D.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    {α' : NormalStarAlgHom ((O.comp (Defect.identity A') D').net.alg standard).alg
      (D'.net.alg standard).alg}
    (hα' : IsCollapseHom (O.fusion (Defect.identity A') D') hc α')
    {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] (O.leftUnit D').sector.space}
    (hu : ∀ x w, u ((O.standard D).rep (α x) w) =
      (O.leftUnit D).sector.toBimodule.left x (u w))
    (hu₁ : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ x w, u' ((O.standard D').rep (α' x) w) =
      (O.leftUnit D').sector.toBimodule.left x (u' w))
    (hu'₁ : ∀ y w, u' (((O.standard D').right y).unop w) =
      ((O.leftUnit D').sector.toBimodule.right y).unop (u' w))
    (e : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩)
    (κ : DefectIsoOver e.src e.tgt (O.comp (Defect.identity A) D).net
      (O.comp (Defect.identity A') D').net)
    (hκ : IsFusedIso (α := e.src) (β := e.src) (γ := e.tgt) (O.fusion (Defect.identity A) D)
      (O.fusion (Defect.identity A') D') (identityFunctor.map (X := A) (Y := A') e.src).iso
      e.iso κ) :
    ∃ k : SectorHom ⟨A, B, O.comp (Defect.identity A) D, D, O.leftUnit D⟩
        ⟨A', B', O.comp (Defect.identity A') D', D', O.leftUnit D'⟩,
      SectorObj.upperFunctor.map k = ⟨e.src, e.tgt, κ⟩ ∧ SectorObj.lowerFunctor.map k = e ∧
        ∀ {W : (O.standard D).space ≃ₗᵢ[ℂ] (O.standard D').space},
          IsCanonicalUnitary (O.standard D) (O.standard D') (e.iso.hom standard) W →
            ∀ w, k.toCLM (u w) = u' (W w) := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard D) (O.standard D') (e.iso.hom standard)
    (e.iso.bijective standard)
  let T : (O.leftUnit D).sector.space →L[ℂ] (O.leftUnit D').sector.space :=
    ((u.symm.trans W).trans u').toContinuousLinearEquiv
  have hT : ∀ w, T (u w) = u' (W w) := fun w =>
    congrArg (fun z => u' (W z)) (u.symm_apply_apply w)
  obtain ⟨k, hs, ht, h₁, h₂, hk⟩ := exists_sectorHom_of_bimodule
    (H := ⟨A, B, O.comp (Defect.identity A) D, D, O.leftUnit D⟩)
    (K := ⟨A', B', O.comp (Defect.identity A') D', D', O.leftUnit D'⟩) κ e.iso T
    (fun x => ContinuousLinearMap.ext fun z => by
      obtain ⟨w, rfl⟩ := u.surjective z
      show T ((O.leftUnit D).sector.toBimodule.left x (u w)) =
        (O.leftUnit D').sector.toBimodule.left (κ.hom standard x) (T (u w))
      exact (congrArg T (hu x w).symm).trans ((hT _).trans ((congrArg u' ((hW.1 _ w).trans
        (congrArg (fun n => (O.standard D').rep n (W w))
          (hα.natural hα' (fun _ _ => rfl) hκ x).symm))).trans
        ((hu' _ _).trans (congrArg _ (hT w).symm)))))
    fun y => ContinuousLinearMap.ext fun z => by
      obtain ⟨w, rfl⟩ := u.surjective z
      show T (((O.leftUnit D).sector.toBimodule.right y).unop (u w)) =
        ((O.leftUnit D').sector.toBimodule.right (e.iso.hom standard y)).unop (T (u w))
      exact (congrArg T (hu₁ y w).symm).trans ((hT _).trans ((congrArg u' (hW.right y w)).trans
        ((hu'₁ _ _).trans (congrArg _ (hT w).symm))))
  refine ⟨k, DefectHom.ext hs ht h₁, DefectHom.ext hs ht h₂, fun {W'} hW' w => ?_⟩
  obtain rfl := hW.unique (e.iso.bijective standard) hW'
  rw [hk, hT]

end FieldTheoryResults.ConformalNets

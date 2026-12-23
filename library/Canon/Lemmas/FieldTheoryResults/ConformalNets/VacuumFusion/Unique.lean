/-
The `1 ⊠ 1` isomorphism is unique.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.VacuumFusionPresentation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.RealUnit

/-!
# Uniqueness of the `1 ⊠ 1` isomorphism

The products that have to be positive span a dense subspace of the fusion of two vacuum sectors, and
a unitary that commutes with the upper half circle and keeps the positive vectors is the identity.
So there is at most one `1 ⊠ 1` isomorphism.

## Main results

* `FieldTheoryResults.ConformalNets.IsPositiveUnitary.exists_presentation`: a positive unitary is a positive
  presentation.
* `FieldTheoryResults.ConformalNets.IsPositiveUnitary.unique`: there is one positive unitary.
* `FieldTheoryResults.ConformalNets.subsingleton_vacuumFusion`: there is at most one isomorphism.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
  {f g : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
    ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}

/-- **A positive unitary is a positive presentation** of the vacuum sector of the fused defect, for
the quarter turn of the middle net. -/
theorem IsPositiveUnitary.exists_presentation (h : IsPositiveUnitary O D E f)
    {T : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space}
    (hT : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) T) :
    ∃ (c : (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.toBimodule.space ≃ₗᵢ[ℂ]
        (O.vacuum (O.comp D E)).sector.space)
      (hc : IsHorizontalFusionUnitary (O.fusion D E) (O.fusion D E) (O.vacuum (O.comp D E)).sector
        (⟨O.middle B, (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product⟩ :
          Sector.Gluing (O.vacuum D).sector (O.vacuum E).sector) c),
      IsPositivePresentation T (O.vacuumIso D) (O.vacuumIso E) (O.vacuumIso (O.comp D E))
          ⟨_, c, hc⟩ ∧
        ∀ v, f.toCLM ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso v) = c v := by
  obtain ⟨⟨hu, hl⟩, ⟨W, hW⟩, hpos⟩ := h
  obtain ⟨hc, -⟩ := exists_fusion_congrTarget (O.horizontalFusion (O.vacuum D) (O.vacuum E)) hu hl
    W hW
  exact ⟨_, hc, fun ξ η h₁ h₂ => hW _ ▸ hpos T ξ η hT h₁ h₂, fun v => hW _⟩

/-- **There is one positive unitary.** -/
theorem IsPositiveUnitary.unique (hf : IsPositiveUnitary O D E f) (hg : IsPositiveUnitary O D E g) :
    f = g := by
  obtain ⟨T, hT⟩ := exists_isQuarterRotation B.isConformal (O.middle B)
    (O.standard (Defect.identity B))
  obtain ⟨c, hc, hp, e⟩ := hf.exists_presentation hT
  obtain ⟨c', hc', hp', e'⟩ := hg.exists_presentation hT
  obtain ⟨-, -, -, hd, -⟩ := Operations.exists_turnedPresentation D E hT
    (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
  exact Operations.sectorHom_eq (hf.1.1.trans hg.1.1.symm) (hf.1.2.trans hg.1.2.symm)
    (DFunLike.congr_fun (HorizontalFusion.ext_tmul (O.horizontalFusion (O.vacuum D) (O.vacuum E))
      fun ξ η => (e _).trans ((hp.unique (O.isBimoduleUnitary_vacuumIso (O.comp D E)) hp' hd ξ
        η).trans (e' _).symm)))

/-- **There is at most one `1 ⊠ 1` isomorphism.** -/
instance subsingleton_vacuumFusion : Subsingleton (VacuumFusion O) where
  allEq Ω Ω' := by
    obtain ⟨f, hn, hf⟩ := Ω
    obtain ⟨g, hn', hg⟩ := Ω'
    have e : @f = @g := by
      funext A B C D E
      exact (hg D E _).1 ((hf D E _).2 rfl)
    subst e
    rfl

end FieldTheoryResults.ConformalNets

end

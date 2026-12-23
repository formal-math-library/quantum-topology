/-
The flip operator between the two bracketings of a fusion.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionFlip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalAssociator
import Canon.Lemmas.ConformalNet.Dual.DefectIso

/-!
# The flip operator between two bracketings

Let the two bracketings of two defects and the identity defect between them act on one space
through the same two parts, the one with the gap collapsed by the right collapse of a gap shift
inside the first defect, the other by its left collapse inside the second. Then the flip operator
of the shift exists and carries the one action to the other, read through the associator.

## Main results

* `FieldTheoryResults.ConformalNets.exists_flipOperator_bracket`: the operator.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

variable {A B C : Net} {D D₁ : BicolouredNet A B} {E E₁ : BicolouredNet B C}
  {P Q : BicolouredNet A C} {ρ : BicolouredNet.Fusion D (BicolouredNet.identity B) D₁}
  {ψ : BicolouredNet.Fusion (BicolouredNet.identity B) E E₁}
  {a : BicolouredNet.Fusion D₁ E P} {b : BicolouredNet.Fusion D E₁ Q}
  {α : DefectIso P Q} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {ℓ : (D.alg standard.leftPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
  {r : (E.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
  {πX : (P.alg standard).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}
  {πY : (Q.alg standard).Elements →⋆ₐ[ℂ] (S →L[ℂ] S)}

/-- **The flip operator of two bracketings.** -/
theorem exists_flipOperator_bracket (G : GapShift) (hB : B.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) (hα : BicolouredNet.IsAssociator ρ a ψ b α)
    (hℓ : IsNormalMap fun x => ℓ x) (hr : IsNormalMap fun z => r z)
    (hcomm : ∀ x z, Commute (ℓ x) (r z)) (hπX : IsNormalMap fun z => πX z)
    (hπY : IsNormalMap fun z => πY z)
    (l : BiInterval.Emb standard.leftPart standard.leftPart)
    (hl : ∀ u, (l.toFun u : ℝ) = G.right ((u : ℝ) - 1 / 3))
    (q : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart)
    (hq : ∀ u, (q.toFun u : ℝ) = G.right ((u : ℝ) + 1 / 3))
    (q' : BiInterval.WhiteEmb standard.rightPart.leftPart.oriented standard.rightPart)
    (hq' : ∀ u, (q'.toFun u : ℝ) = G.left ((u : ℝ) - 1 / 3))
    (p : BiInterval.Emb standard.rightPart standard.rightPart)
    (hp : ∀ u, (p.toFun u : ℝ) = G.left ((u : ℝ) + 1 / 3))
    (X₁ : ∀ x, πX (a.left standard (ρ.left standard.leftPart x)) = ℓ (D.map l x))
    (X₂ : ∀ m, πX (a.left standard (ρ.right standard.leftPart m)) = ℓ (D.black q m))
    (X₃ : ∀ z, πX (a.right standard z) = r z) (Y₁ : ∀ x, πY (b.left standard x) = ℓ x)
    (Y₂ : ∀ m, πY (b.right standard (ψ.left standard.rightPart m)) = r (E.white q' m))
    (Y₃ : ∀ z, πY (b.right standard (ψ.right standard.rightPart z)) = r (E.map p z)) :
    ∃ F, IsFlipOperator G ℓ r F ∧ ∀ z, F ∘L πX z = πY (α.hom standard z) ∘L F := by
  -- the left identity part crosses the junction on the first bracketing
  let τ : (E₁.alg standard.rightPart).Elements →⋆ₐ[ℂ] (S →L[ℂ] S) :=
    πX.comp ((α.symm.hom standard).comp (b.right standard)).toStarAlgHom
  have hτ : IsNormalMap fun w => τ w :=
    isNormalMap_comp (φ := fun w => ((α.symm.hom standard).comp (b.right standard)).toStarAlgHom w)
      ((α.symm.hom standard).comp (b.right standard)).isNormal hπX
  have hτl : ∀ (q₁ : BiInterval.BlackEmb standard.rightPart.leftPart.oriented standard.leftPart),
      (∀ u, (q₁.toFun u : ℝ) = G.right ((u : ℝ) + 1 / 3)) →
        ∀ m, τ (ψ.left standard.rightPart m) = ℓ (D.black q₁ m) := fun q₁ hq₁ m => by
    rw [show q₁ = q from BiInterval.BlackEmb.ext (funext fun u => Subtype.ext
      ((hq₁ u).trans (hq u).symm)), ← X₂ m]
    refine congrArg πX ?_
    show α.symm.hom standard (b.right standard (ψ.left standard.rightPart m)) = _
    rw [← (hα standard).2.1 m]
    exact α.symm_hom_apply standard _
  have hτr : ∀ z, τ (ψ.right standard.rightPart z) = r z := fun z => by
    refine Eq.trans (congrArg πX ?_) (X₃ z)
    show α.symm.hom standard (b.right standard (ψ.right standard.rightPart z)) = _
    rw [← (hα standard).2.2 z]
    exact α.symm_hom_apply standard _
  obtain ⟨F, hF⟩ := exists_flipOperator G hB hD hE (ψ := ψ) hℓ hcomm hτ hτl hτr
  obtain ⟨f₁, f₂, f₃⟩ := hF.spec hB hD hE hℓ hr hcomm l hl q hq q' hq' p hp
  refine ⟨F, hF, fun z => comp_eq_of_iterated ρ a standard
    (π' := πY.comp (α.hom standard).toStarAlgHom) hπX
    (isNormalMap_comp (φ := fun z => (α.hom standard).toStarAlgHom z)
      (α.hom standard).isNormal hπY) F (fun x => ?_) (fun m => ?_) (fun w => ?_) z⟩
  · show F * πX _ = πY (α.hom standard _) * F
    rw [X₁, (hα standard).1 x]
    exact (f₁ x).trans (congrArg (· * F) (Y₁ x).symm)
  · show F * πX _ = πY (α.hom standard _) * F
    rw [X₂, (hα standard).2.1 m]
    exact (f₂ m).trans (congrArg (· * F) (Y₂ m).symm)
  · show F * πX _ = πY (α.hom standard _) * F
    rw [X₃, (hα standard).2.2 w]
    exact (f₃ w).trans (congrArg (· * F) (Y₃ w).symm)

end FieldTheoryResults.ConformalNets

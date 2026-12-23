import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SplitCurrying
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictToConstants
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallFamilies

/-!
# Currying pointed actions

The pointed actions on a part `E₁` that are an algebra at the module colour are, by currying, the
inert-preserving maps on small families to the marked power of `E₁` that are the algebra at the
module colour.

## Main results

* `FieldTheoryResults.DefectTriple.exists_smallCurrying_isIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {E₁ : E.Subcomplex}

/-- **Currying the pointed actions.** -/
theorem exists_smallCurrying_isIso (hq : IsCoCartesianFibration q) (hp : InnerFibration p)
    (B : E ⟶ V) (b : (partPowers p q E₁ : SSet.{u}) _⦋0⦌)
    (hb : (partPowers.proj p q E₁).app _ b = NFin.pt 1)
    (hbB : lift (𝟙 (E₁ : SSet.{u})) (SSet.const b.1) ≫ powers.eval q _ = E₁.ι ≫ B) :
    ∃ φ : (smallSections (partPowers.proj p q E₁) b : SSet.{u}) ⟶
        (constantActions p q E₁.ι B : SSet.{u}),
      uncurry (φ ≫ (constantActions p q E₁.ι B).ι) =
          powerVariables (nerve SmallFamily.{u}) (E₁ : SSet.{u}) _ ≫
            (E₁ : SSet.{u}) ◁ (uncurry (smallSections (partPowers.proj p q E₁) b).ι ≫
              (partPowers p q E₁).ι) ≫ powers.eval q (smashPairing (E₁.ι ≫ p)) ∧
        IsIso φ := by
  let N : Set ((nerve SmallFamily.{u}) _⦋1⦌) := {e | IsCoCartesianEdge moduleEnvelope
    ((smallInclusion ≫ nerveMap splitInclusion).app _ e)}
  have e₁ : curriedBase (smashPairing (E₁.ι ≫ p)) smallEnvelope.{u} =
      nerve SmallFamily.{u} ◁ E₁.ι ≫ smashProj smallEnvelope p := by
    rw [curriedBase_smashPairing]
    ext d t
    rfl
  have e₂ : (fun g : nerve SmallFamily.{u} ⊗ (E₁ : SSet.{u}) ⟶ V =>
      ∀ e ∈ N, ∀ e' ∈ {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1},
        IsCoCartesianEdge q (g.app _ (e, e'))) =
      IsPointedAction q (inertOver p E₁.ι) ∅ :=
    funext fun g => propext ⟨fun h => ⟨fun e e' he' he => h e he e' he',
      fun _ _ _ hl => hl.elim⟩, fun h e he e' he' => h.1 e e' he' he⟩
  have h := exists_currying_isIso (c := smallEnvelope.{u}) (β := smashPairing (E₁.ι ≫ p))
    (N := N) (M := {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1}) hq
    (fun x => by
      show IsCoCartesianEdge moduleEnvelope _
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ (p := moduleEnvelope.{u}) (innerFibration_nerveMap _) _)
    (fun o => by
      show IsCoCartesianEdge p ((E₁.ι).app _ ((E₁ : SSet.{u}).σ 0 o))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ hp _)
    (nerveEquiv.symm smallModule.{u}) b (hb.trans (ComposableArrows.ext₀ rfl))
  rw [e₁, e₂, hbB] at h
  exact h

end FieldTheoryResults.DefectTriple

end

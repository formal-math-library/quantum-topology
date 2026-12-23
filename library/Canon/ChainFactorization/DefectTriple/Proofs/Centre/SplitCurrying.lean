import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.PowerCurrying
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation

/-!
# Currying actions on split families

The inert-preserving maps on split families and a part `E₁` that are an algebra at the module
colour are, by currying, the inert-preserving maps on split families to the marked power of `E₁`
that are the algebra at the module colour.

## Main results

* `FieldTheoryResults.DefectTriple.exists_splitCurrying_isIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

section Pairing

variable {O : SSet.{u}}

/-- The slice of the pairing at one point is `p`. -/
theorem lift_const_smashPairing (p : O ⟶ NFin.{u}) :
    lift (𝟙 O) (SSet.const (NFin.pt.{u} 1)) ≫ smashPairing p = p := by
  ext Δ x
  let α : ComposableArrows FinPtd.{u} Δ.unop.len := p.app Δ x
  show Functor.prod' ((Functor.const _).obj (FinPtd.of.{u} 1)) α ⋙ FinPtd.smash = α
  refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (one_mul (α.obj i).card))
    fun i j h => ?_
  exact FinPtd.smash_map_one (α.map h)

end Pairing

variable {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (E₁ : E.Subcomplex)

/-- The power along `E₁` on the diagrams that send coCartesian edges to coCartesian edges. -/
abbrev partPowers : (powers q (smashPairing (E₁.ι ≫ p))).Subcomplex :=
  markedPowers q (smashPairing (E₁.ι ≫ p))
    {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1}

/-- Its map to pointed finite sets. -/
abbrev partPowers.proj : (partPowers p q E₁ : SSet.{u}) ⟶ NFin.{u} :=
  markedPowers.proj q (smashPairing (E₁.ι ≫ p))
    {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1}

/-- The inert-preserving maps on split families to the power along `E₁` that are `b` at the
module colour. -/
abbrev pointedSplitSections (b : (partPowers p q E₁ : SSet.{u}) _⦋0⦌) :
    ((ihom (nerve SplitFamily.{u})).obj (partPowers p q E₁ : SSet.{u})).Subcomplex :=
  relativeSections (partPowers.proj p q E₁) (nerveMap splitInclusion.{u} ≫ moduleEnvelope)
    (fun g => ∀ e, IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion.{u}).app _ e) →
      IsCoCartesianEdge (partPowers.proj p q E₁) (g.app _ e))
    (SSet.const (nerveEquiv.symm moduleColour.{u}) : Δ[0] ⟶ nerve SplitFamily.{u})
    (SSet.const b)

variable {p q E₁}

/-- An algebra restricted to `E₁` is a vertex of the power over one point. -/
theorem exists_partPowers_vertex (B : E ⟶ V) (hB : IsSymMonFunctor p q B) :
    ∃ b : (partPowers p q E₁ : SSet.{u}) _⦋0⦌, (partPowers.proj p q E₁).app _ b = NFin.pt 1 ∧
      lift (𝟙 (E₁ : SSet.{u})) (SSet.const b.1) ≫ powers.eval q _ = E₁.ι ≫ B :=
  exists_markedPowers_vertex (NFin.pt 1) (E₁.ι ≫ B)
    (by rw [Category.assoc, hB.1, lift_const_smashPairing]) fun _ he => hB.2 _ he

/-- **Currying the split actions.** -/
theorem exists_splitCurrying_isIso (hq : IsCoCartesianFibration q) (hp : InnerFibration p)
    (B : E ⟶ V) (b : (partPowers p q E₁ : SSet.{u}) _⦋0⦌)
    (hb : (partPowers.proj p q E₁).app _ b = NFin.pt 1)
    (hbB : lift (𝟙 (E₁ : SSet.{u})) (SSet.const b.1) ≫ powers.eval q _ = E₁.ι ≫ B) :
    ∃ φ : (pointedSplitSections p q E₁ b : SSet.{u}) ⟶ (splitActions p q E₁ B : SSet.{u}),
      uncurry (φ ≫ (splitActions p q E₁ B).ι) =
          powerVariables (nerve SplitFamily.{u}) (E₁ : SSet.{u}) _ ≫
            (E₁ : SSet.{u}) ◁ (uncurry (pointedSplitSections p q E₁ b).ι ≫ (partPowers p q E₁).ι) ≫
              powers.eval q (smashPairing (E₁.ι ≫ p)) ∧
        IsIso φ := by
  let mc : (nerve SplitFamily.{u}) _⦋0⦌ := nerveEquiv.symm moduleColour.{u}
  have e₁ : curriedBase (smashPairing (E₁.ι ≫ p)) (nerveMap splitInclusion.{u} ≫ moduleEnvelope) =
      splitPartInclusion E₁ ≫ smashProj moduleEnvelope p := by
    rw [curriedBase_smashPairing]
    ext d t
    rfl
  have e₂ : (fun g : nerve SplitFamily.{u} ⊗ (E₁ : SSet.{u}) ⟶ V =>
      ∀ e ∈ {e | IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion.{u}).app _ e)},
        ∀ e' ∈ {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1},
          IsCoCartesianEdge q (g.app _ (e, e'))) = IsInertPreserving p q E₁ :=
    funext fun g => propext ⟨fun h e e' he he' => h e he e' he', fun h e he e' he' => h e e' he he'⟩
  have h := exists_currying_isIso (c := nerveMap splitInclusion.{u} ≫ moduleEnvelope)
    (β := smashPairing (E₁.ι ≫ p))
    (N := {e | IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion.{u}).app _ e)})
    (M := {e : (E₁ : SSet.{u}) _⦋1⦌ | IsCoCartesianEdge p e.1}) hq
    (fun x => by
      show IsCoCartesianEdge moduleEnvelope _
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ (p := moduleEnvelope.{u}) (innerFibration_nerveMap _) _)
    (fun o => by
      show IsCoCartesianEdge p ((E₁.ι).app _ ((E₁ : SSet.{u}).σ 0 o))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ hp _)
    mc b (hb.trans (ComposableArrows.ext₀ rfl))
  rw [e₁, e₂, hbB] at h
  exact h

end FieldTheoryResults.DefectTriple

end

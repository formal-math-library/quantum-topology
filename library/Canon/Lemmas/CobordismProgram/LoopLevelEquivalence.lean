import Canon.Lemmas.CobordismProgram.KanLifts
import Canon.Lemmas.CobordismProgram.LoopLevelStages

/-!
# Weak equivalences of loop objects of Kan complexes

A based weak equivalence of Kan complexes induces a weak equivalence of loop objects.

## Main results

* `CobordismProgram.LoopLevel.isWeakEquivalence_map`: invariance under weak equivalences.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra Limits HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.LoopLevel

open SSet (loopLift loopEval loopLevel_hom_ext whiskerLeft_boundary_loopEval
  whiskerRight_loopLift_loopEval)

variable {L L' : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} {ℓ' : 𝟙_ SSet.{u} ⟶ L'}

/-- The interchange of the parameter of a homotopy with the parameter of loops. -/
def swapTimes (Y : SSet.{u}) : (Y ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Y ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := ↾fun p => ((p.1.1, p.2), p.1.2)
  naturality _ _ _ := rfl

/-- A based weak equivalence of Kan complexes induces a weak equivalence of loop objects. -/
theorem isWeakEquivalence_map [SSet.KanComplex L] [SSet.KanComplex L'] (f : L ⟶ L')
    (hf : ℓ ≫ f = ℓ') (hw : IsWeakEquivalence f) : IsWeakEquivalence (map f hf) := by
  have := kanComplex ℓ
  have := kanComplex ℓ'
  refine KanLifts.isWeakEquivalence_of_lifts _ fun l σ τ hστ => ?_
  let S : (Δ[l] : SSet.{u}).Subcomplex := ∂Δ[l]
  let B : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  have po := SSet.Subcomplex.unionProd.isPushout S B
  let a : (S.unionProd B : SSet.{u}) ⟶ L :=
    po.desc (toUnit _ ≫ ℓ) ((σ ▷ Δ[1]) ≫ loopEval) (by
      rw [boundary_eval, ← Category.assoc, comp_toUnit])
  have ha : a ≫ f = (S.unionProd B).ι ≫ (τ ▷ Δ[1]) ≫ loopEval := by
    refine po.hom_ext ?_ ?_
    · rw [po.inl_desc_assoc, Category.assoc, hf, SSet.Subcomplex.unionProd.ι₁_ι_assoc,
        boundary_eval]
    · rw [po.inr_desc_assoc, SSet.Subcomplex.unionProd.ι₂_ι_assoc, ← comp_whiskerRight_assoc,
        ← hστ, comp_map_loopEval]
  obtain ⟨g, T, hg, hT₀, hT₁, hT⟩ :=
    KanLifts.exists_lift_homotopy_rel f hw (S.unionProd B).ι a ((τ ▷ Δ[1]) ≫ loopEval) ha
  have hg₁ : (Δ[l] ◁ B.ι) ≫ g = toUnit _ ≫ ℓ := by
    rw [← SSet.Subcomplex.unionProd.ι₁_ι S B, Category.assoc, hg, po.inl_desc]
  have hg₂ : (S.ι ▷ Δ[1]) ≫ g = (σ ▷ Δ[1]) ≫ loopEval := by
    rw [← SSet.Subcomplex.unionProd.ι₂_ι S B, Category.assoc, hg, po.inr_desc]
  have hT' : ((Δ[l] : SSet.{u}) ⊗ Δ[1]) ◁ B.ι ≫ swapTimes _ ≫ T = toUnit _ ≫ ℓ' := by
    have h := congrArg (fun φ => (SSet.Subcomplex.unionProd.ι₁ S B) ▷ Δ[1] ≫ φ) hT
    simp only [← comp_whiskerRight_assoc, SSet.Subcomplex.unionProd.ι₁_ι,
      whiskerRight_fst_assoc] at h
    rw [po.inl_desc_assoc, Category.assoc, hf] at h
    ext k ⟨⟨x, t⟩, e⟩
    exact congrArg (fun φ => φ.app k ((x, e), t)) h
  refine ⟨loopLift g hg₁, loopLift (swapTimes _ ≫ T) hT', loopLevel_hom_ext ?_, ?_, ?_, ?_⟩
  · rw [comp_whiskerRight, Category.assoc, whiskerRight_loopLift_loopEval, hg₂]
  · refine loopLevel_hom_ext ?_
    rw [comp_whiskerRight, Category.assoc, whiskerRight_loopLift_loopEval, ← hT₀,
      ← Category.assoc]
    rfl
  · refine loopLevel_hom_ext ?_
    rw [comp_map_loopEval, whiskerRight_loopLift_loopEval, ← hT₁, comp_whiskerRight,
      Category.assoc, whiskerRight_loopLift_loopEval, ← Category.assoc]
    rfl
  · refine loopLevel_hom_ext ?_
    rw [← Category.assoc _ σ, comp_map_loopEval, comp_whiskerRight, Category.assoc,
      whiskerRight_loopLift_loopEval, comp_whiskerRight, Category.assoc]
    have h := congrArg (fun φ => (SSet.Subcomplex.unionProd.ι₂ S B) ▷ Δ[1] ≫ φ) hT
    simp only [← comp_whiskerRight_assoc, SSet.Subcomplex.unionProd.ι₂_ι,
      whiskerRight_fst_assoc] at h
    rw [po.inr_desc_assoc] at h
    ext k ⟨⟨x, t⟩, e⟩
    exact congrArg (fun φ => φ.app k ((x, e), t)) h

end CobordismProgram.LoopLevel

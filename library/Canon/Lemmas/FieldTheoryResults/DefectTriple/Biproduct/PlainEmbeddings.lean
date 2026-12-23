/-
Rectilinear embeddings of unions of cubes against embeddings of unions of unmarked pieces.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SliceDeformation

/-!
# Embeddings of unmarked pieces are little cubes

When the subspace is everything a marked piece is a cube with no condition on its embeddings.
So the deformation of embeddings of marked pieces to rectilinear embeddings of their slices
deforms the embeddings of unmarked pieces.

## Main results

* `FieldTheoryResults.DefectTriple.extendEmb_refl`
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_plainFunctor_map`
-/

open CategoryTheory FactorizationHomology ChainFactorization ChainFactorization.SliceExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- Extension by no further coordinates changes nothing. -/
theorem extendEmb_refl {a b : CubeObj n} (f : a ⟶ b) : extendEmb le_rfl f = f.1 := by
  have hv : ∀ (z : Fin n → ℝ) (y : Fin n → ℝ), pad z + rest n n y = z := fun z y =>
    funext fun i => by simp [pad_apply, rest_apply, i.is_lt]
  have hr : ∀ y : Cube n, cubeRestrict le_rfl y = y := fun y => Subtype.ext (funext fun _ => rfl)
  refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun q => ?_)
  · refine Prod.ext (congrArg (fun y => (f.1.map (p.1, y)).1) (hr p.2)) (Subtype.ext ?_)
    exact (hv _ _).trans (congrArg (fun y => ((f.1.map (p.1, y)).2 : Fin n → ℝ)) (hr p.2))
  · change extendGL le_rfl (f.1.path ((q.1.1, cubeRestrict le_rfl q.1.2), q.2)) = f.1.path q
    rw [hr]
    exact Units.ext (ContinuousLinearMap.ext fun v => (hv _ v).trans
      (congrArg _ (funext fun _ => rfl)))

variable (d n) in
/-- Marked embeddings for the subspace that is everything are embeddings of unmarked pieces. -/
def allMarkedHomeomorph (a b : CubeObj n) :
    ((sliceEmbedding (n := n) le_rfl).obj a ⟶ (sliceEmbedding le_rfl).obj b) ≃ₜ
      ((plainFunctor d n).obj a ⟶ (plainFunctor d n).obj b) where
  toFun f := ⟨f.1, fun _ => iff_of_false (fun h => Bool.false_ne_true h.1)
    fun h => Bool.false_ne_true h.1, fun _ hp => absurd hp.1 Bool.false_ne_true⟩
  invFun f := ⟨f.1, fun _ => iff_of_true ⟨rfl, fun i hi => absurd i.is_lt (not_lt.2 hi)⟩
    ⟨rfl, fun i hi => absurd i.is_lt (not_lt.2 hi)⟩,
    fun _ _ _ _ _ i hi => absurd i.is_lt (not_lt.2 hi)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- **Unmarked pieces are little cubes.** -/
theorem exists_homotopyEquiv_plainFunctor_map (a b : CubeObj n) :
    ∃ e : ContinuousMap.HomotopyEquiv (a ⟶ b)
        ((plainFunctor d n).obj a ⟶ (plainFunctor d n).obj b),
      ∀ f, e.toFun f = (plainFunctor d n).map f := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_sliceEmbedding (n := n) (d := n) le_rfl (a := a) (b := b)
  refine ⟨e.trans (allMarkedHomeomorph d n a b).toHomotopyEquiv, fun f => ?_⟩
  change allMarkedHomeomorph d n a b (e.toFun f) = _
  rw [he]
  exact Subtype.ext (extendEmb_refl f)

end FieldTheoryResults.DefectTriple

end

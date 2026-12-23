import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.Framed
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideValue

/-!
# Band slides of the marked component whatever the directions

If reversing circles changes a function of series only through the marked circle, the directions
that a closed braid form of a banding gives to the components do not matter: banding the marked
component with its direction kept along any other keeps the marked value.

## Main definitions

* `SkeinStructure.NullType.IsReversalCompatible`: reversals act through the circle `1` alone.

## Main results

* `SkeinStructure.NullType.IsMarkedValue.reverseComponents`.
* `SkeinStructure.NullType.IsMarkedValue.of_isBandedAlong`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon Canon.FiniteType Canon.Kontsevich

variable {k : ℕ} {α : Type*} {F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α}
  {ρ : α → α}

/-- Reversing circles changes `F` by `ρ` if the circle `1` is among them, and not otherwise. -/
def IsReversalCompatible (F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α)
    (ρ : α → α) : Prop :=
  ∀ (r : Fin (k + 2) → Bool) J,
    F (fun d => FramedChordSpace.reverse (reversedCircles r) (J d)) =
      if r 1 then ρ (F J) else F J

/-- Running circles backwards twice gives a class back. -/
theorem reverse_reverse {X : Skeleton} {d : ℕ} (r : X.Component → Bool)
    (x : FramedChordSpace ℂ X d) :
    FramedChordSpace.reverse r (FramedChordSpace.reverse r x) = x := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    have hw : (w.reverseAt r).reverseAt r = w := by
      ext1
      funext c
      simp only [ChordWord.reverseAt, ChordWord.reverseWords]
      split_ifs <;> simp
    have hsign : ChordWord.endsSign ℂ r (w.reverseAt r).word = ChordWord.endsSign ℂ r w.word :=
      ChordWord.endsSign_congr r fun c => by
        simp only [ChordWord.reverseAt, ChordWord.reverseWords]
        split_ifs <;> simp
    rw [FramedChordSpace.reverse_ofDiagram, map_smul, FramedChordSpace.reverse_ofDiagram, hw,
      hsign, smul_smul, ChordWord.endsSign_mul_self, one_smul]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]

/-- Renaming the circles carries the set of reversed ones along. -/
theorem mapCircles_reverse {n n' d : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Bool)
    (x : FramedChordSpace ℂ (Skeleton.circles n) d) :
    FramedChordSpace.mapCircles e (FramedChordSpace.reverse (reversedCircles r) x) =
      FramedChordSpace.reverse (reversedCircles (r ∘ e.symm))
        (FramedChordSpace.mapCircles e x) := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.reverse_ofDiagram, map_smul, FramedChordSpace.mapCircles_ofDiagram,
      FramedChordSpace.mapCircles_ofDiagram, ChordDiagram.mapCircles_mk,
      ChordDiagram.mapCircles_mk, FramedChordSpace.reverse_ofDiagram]
    refine congrArg₂ (· • ·) ?_ (congrArg (fun u => FramedChordSpace.ofDiagram ℂ (.mk u)) ?_)
    · exact Fintype.prod_equiv (circlesCongr e) _ _ fun c => by
        rcases c with c | c
        · simp [reversedCircles, circlesCongr]
          rfl
        · exact c.elim0
    · ext1
      funext c
      rcases c with c | c
      · rfl
      · exact c.elim0
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]

/-- Undoing the reversal of the marked circle. -/
theorem IsMarkedValue.reversal_involutive (hρ : IsReversalCompatible F ρ) {L : SpatialFramedLink}
    {i : Fin L.numComponents} {v : α} (h : IsMarkedValue F L i v) : ρ (ρ v) = v := by
  obtain ⟨G, e, J, σ, -, -, -, rfl⟩ := h
  set J' := fun d => FramedChordSpace.mapCircles σ.symm (J d)
  have h1 := hρ (fun _ => true) fun d => FramedChordSpace.reverse (reversedCircles fun _ => true)
    (J' d)
  simp only [reverse_reverse, if_true, hρ (fun _ => true) J'] at h1
  exact h1.symm

/-- Reversing components changes the marked value through the marked component alone. -/
theorem IsMarkedValue.reverseComponents (hρ : IsReversalCompatible F ρ) {L : SpatialFramedLink}
    {i : Fin L.numComponents} {v : α} (h : IsMarkedValue F L i v)
    (r : Fin L.numComponents → Bool) :
    IsMarkedValue F (L.reverseComponents r) i (if r i then ρ v else v) := by
  obtain ⟨G, e, J, σ, hG, hJ, hσ, rfl⟩ := h
  have hG' := hG.reverseComponents (r ∘ e.symm)
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at hG'
  refine ⟨G.reverseComponents (r ∘ e.symm), e, _, σ, hG', hJ.reverseComponents _, hσ, ?_⟩
  have hr : r i = ((r ∘ e.symm) ∘ σ.symm.symm) 1 := by
    simp only [Equiv.symm_symm, Function.comp_apply, hσ]
    exact congrArg r (e.symm_apply_apply i).symm
  rw [hr, ← hρ]
  exact congrArg F (funext fun d => (mapCircles_reverse σ.symm _ (J d)).symm)

/-- **A banding that keeps the direction of the marked component keeps its value.** -/
theorem IsMarkedValue.of_isBandedAlong (hF : IsDoublingInvariant F) (hsym : IsSymmetricBeside F)
    (hρ : IsReversalCompatible F ρ) {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents} {ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : A.IsBandedAlong B e i j ε ψ)
    (hkeep : SpatialFramedLink.KeepsFraming (ψ '' bandCube) (A.curve i) (deriv (A.curve i))
      (B.curve (e i)) (deriv (B.curve (e i))))
    {v : α} (hv : IsMarkedValue F A i v) : IsMarkedValue F B (e i) v := by
  obtain ⟨r, r', -, hi, hband⟩ := IsDoublingInvariant.isMarkedValue_of_isBandedAlong h
  have h1 := hband F hF hsym _ (hv.reverseComponents hρ r)
  have h2 := h1.reverseComponents hρ r'
  have key : ∀ (L L' : SpatialFramedLink) (hn : L.numComponents = L'.numComponents), L = L' →
      ∀ (l : Fin L.numComponents) (w : α), IsMarkedValue F L l w →
        IsMarkedValue F L' (Fin.cast hn l) w := by
    rintro L _ _ rfl l w hw
    exact hw
  have h3 : IsMarkedValue F B (e i) _ := key ((B.reverseComponents r').reverseComponents r') B rfl
    ((B.reverseComponents_reverseComponents r' r').trans (by simp only [Bool.xor_self,
      SpatialFramedLink.reverseComponents_false])) (e i) _ h2
  rw [hi hkeep] at h3
  cases hr : r i <;> simp only [hr, if_true, Bool.false_eq_true, if_false] at h3
  · exact h3
  · rwa [hv.reversal_involutive hρ] at h3

end SkeinStructure.NullType

end

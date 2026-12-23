import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Move
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MovedCorner

/-!
# The moved vectors form a transport

Over the bordism with the new values and identifications the moved vectors of a stage satisfy the
hypotheses of a transport.

## Main results

* `CobordismSingularities.Extend.isTransport_moveVector`.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p p₁ : X.toStructured.Tuple m K l}

/-- **The moved vectors form a transport.** -/
theorem isTransport_moveVector (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
    (h : IsStage X i R W τ A C G p)
    (hp₁ : p₁.1 = (p.intervals, reStrata X i W p (reLink X i R W τ G p),
      reWalls X i W p (reLink X i R W τ G p))) :
    IsTransport X i (W / 4) (W / 16) p₁ (moveVector X i R W τ A C G p) where
  pos := by linarith [h.pos]
  lt := by linarith [h.pos]
  keep j β z hz := by
    refine ⟨?_, h.moveVector_coord hX hk (fst_mem_of_mem_reStrata hp₁ h.flat hX hk hz)⟩
    unfold moveVector
    split_ifs <;> exact ⟨rfl, rfl⟩
  const j β q hq a b ha ha' := by
    obtain ⟨q', hq', he⟩ := exists_bandVector_eq_of_reWalls hp₁ hq
    rw [← bandVector_zero hq, he a b, he 0 0, bandVector_zero hq']
    exact h.moveVector_band hX hk hq' ha ha'
  slide i' hi j β z hz hlt a b ha ha' :=
    h.moveVector_slide hX hk (fst_mem_of_mem_reStrata hp₁ h.flat hX hk hz) hi hlt ha ha'
  band i' j β zS hzS e he a b ha ha' := by
    obtain ⟨zS', hS', hmem, hlink⟩ := mem_wallSource_iff.1 he
    obtain ⟨z₀, hz₀, h1, h2⟩ := h.exists_same_label hX hk hp₁ (j := i'.succ) hS'
    exact h.moveVector_corner hX hk ⟨z₀, hz₀, h1.trans hmem⟩
      (mem_wallSource_iff.2 ⟨z₀, hz₀, h1.trans hmem, h2.symm ▸ hlink⟩) ha ha'
  radial_pos i' j β hj z hz hle :=
    h.moveVector_radial_pos hX hk (fst_mem_of_mem_reStrata hp₁ h.flat hX hk hz) hj hle
  move j := exists_moveMap h hX hk hp₁ j

end CobordismSingularities.Extend

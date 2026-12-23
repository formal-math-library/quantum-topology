import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Diffeo
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Smooth
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Defs

/-!
# The new link vectors of a stage form a reidentification

## Main results

* `CobordismSingularities.Extend.isReidentification_reLink`: the new link vectors may be used to
  give a bordism new identifications, in the bands of a quarter of the width.
-/

open HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l}

/-- **The new link vectors of a stage form a reidentification.** -/
theorem isReidentification_reLink (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
    (h : IsStage X i R W τ A C G p) :
    IsReidentification X i W (W / 4) p (reLink X i R W τ G p) where
  pos := by linarith [h.pos]
  le := by linarith [h.pos]
  mem _ _ _ hq a b _ _ := h.reLink_mem hX hk hq a b
  label _ _ _ hq a b _ _ := h.label_reLink hX hk hq a b
  bijOn j β s a b _ _ := h.bijOn_reLink hX hk j β s a b
  fst_eq _ _ _ hq _ hq' h1 h2 a b b' _ _ := reLink_fst_eq hq hq' h1 h2 a b b'
  linear _ _ _ hq _ hq' h1 h2 a b b' c c' _ _ := h.reLink_smul_add hX hk hq hq' h1 h2 a b b' c c'
  eq_old := ⟨3 * W / 4, by linarith [h.pos], fun _ _ _ hq a b ha _ =>
    h.reLink_eq_old_of_lt hX hk hq b (by linarith [h.pos])⟩
  const _ _ _ hq a b ha ha' := h.reLink_const hq b ha ha'
  slide _ hi _ _ _ hq hlt _ b' a b ha' ha'' _ _ :=
    h.reLink_slide hX hk hq hi hlt b' ha' ha'' a b
  band i' j _ s eS e _ b' ha' ha'' hqS he a b _ _ :=
    h.reLink_cornerPoint hX hk i' j s eS e b' ha' ha'' hqS he a b
  continuousOn j β := h.continuousOn_reLink hX hk j β
  smooth i' hi j β := h.smooth_reLink hX hk i' hi j β

end CobordismSingularities.Extend

import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Retraction
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Homotopy
import Canon.CobordismSingularities.Structured.Proofs.Extend.WideLinks

/-!
# One more straight wall

Flattening and then the stage deform the bordisms with straight walls below a codimension into
those with one more straight wall, so these include by a weak equivalence.

## Main results

* `CobordismSingularities.Extend.isWeakEquivalence_nextSub_ι`: the inclusion.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Extend

variable {n k : ℕ} {X : SingularityShape n k}

/-- **The bordisms with one more straight wall include by a weak equivalence.** -/
theorem isWeakEquivalence_nextSub_ι (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (i : Fin k) :
    IsWeakEquivalence (nextSub X m K i).ι := by
  classical
  have R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x := fun x =>
    (nonempty_linkRetraction (x := x) hX (i.isLt.trans_le hk)).some
  choose W hW hwide using fun (i' : Fin k) (x : (X.toStructured.bundle i'.succ).Base) =>
    exists_isWideLink X (hX i' x.ofTopology)
  let c : ∀ i' : Fin k, (X.toStructured.bundle i'.succ).Base → ℝ := fun i' x =>
    if h : i' = i then min (W i' x) ((R (h ▸ x)).c / 2) else W i' x
  have hc : ∀ i' x, 0 < c i' x := fun i' x => by
    simp only [c]
    split_ifs
    exacts [lt_min (hW i' x) (half_pos (R _).pos), hW i' x]
  have hcw : ∀ i' x, c i' x ≤ W i' x := fun i' x => by
    simp only [c]
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  have hR : ∀ x, c i x ≤ (R x).c / 2 := fun x => by
    simp only [c, dif_pos]
    exact min_le_right _ _
  obtain ⟨g, hg, hflat⟩ := exists_flatten X m K i c hX hk fun i' x =>
    ⟨hc i' x, (hwide i' x).mono X (hcw i' x)⟩
  obtain ⟨g', hg', hland⟩ :=
    exists_stage hX hk hc hR (hasExtensions_stageProj hX hk hc) hg hflat
  exact hg'.isWeakEquivalence_ι hland

end CobordismSingularities.Extend

/-
The pairing of the marked points of a picture by its arcs.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Invariance

/-!
# The arcs of a picture pair its marked points

Every marked point of a picture is an end of exactly one arc, so that the arcs which are not closed
pair the marked points.

## Main results

* `BarNatan.ArcPicture.exists_pair`
-/

open Set

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-- Every marked point is joined by an arc to another one. -/
theorem exists_partner (P : ArcPicture ι ks k) (x : ArcEnd ι ks k) :
    ∃ y, ∃ A ∈ P.arcs, Jordan.IsArc A (P.mark x) (P.mark y) ∧
      A \ {P.mark x, P.mark y} ⊆ P.inner := by
  obtain ⟨A, hA, hx⟩ := P.exists_arc x
  have hn : P.mark x ∉ P.inner := fun h => (P.disjoint_inner_range _).le_bot ⟨h, P.mark_mem x⟩
  rcases P.closed_or_ends A hA with h | ⟨u, v, h, hi⟩
  · exact absurd (h.2 hx) hn
  · change Jordan.IsArc A (P.mark u) (P.mark v) at h
    change A \ {P.mark u, P.mark v} ⊆ P.inner at hi
    have huv : P.mark x ∈ ({P.mark u, P.mark v} : Set ℂ) := by
      by_contra hne
      exact hn (hi ⟨hx, hne⟩)
    rcases huv with hu | hv
    · obtain rfl := P.mark_injective hu
      exact ⟨v, A, hA, h, hi⟩
    · obtain rfl := P.mark_injective hv
      exact ⟨u, A, hA, h.symm, by rwa [pair_comm]⟩

/-- The arcs of a picture which are not closed pair its marked points: every marked point `x` is an
end of one arc `A x`, whose other end is the marked point `pair x`, and every arc that is not closed
is one of these. -/
theorem exists_pair (P : ArcPicture ι ks k) : ∃ pair : ArcEnd ι ks k → ArcEnd ι ks k,
    (∀ x, pair (pair x) = x) ∧ (∀ x, pair x ≠ x) ∧ ∃ A : ArcEnd ι ks k → Set ℂ,
      (∀ x, A x ∈ P.arcs) ∧ (∀ x, Jordan.IsArc (A x) (P.mark x) (P.mark (pair x))) ∧
      (∀ x, A x \ {P.mark x, P.mark (pair x)} ⊆ P.inner) ∧ (∀ x, A (pair x) = A x) ∧
      ∀ B ∈ P.arcs, (Jordan.IsJordanCurve B ∧ B ⊆ P.inner) ∨ ∃ x, B = A x := by
  choose pair A hA h hi using P.exists_partner
  refine ⟨pair, fun x => partner_unique (hA _) (hA x) (h _) (h x).symm,
    fun x hx => (h x).ne (congrArg P.mark hx).symm, A, hA, h, hi,
    fun x => P.disjoint_arcs.elim_set (hA _) (hA x) _ (h _).left_mem (h x).right_mem,
    fun B hB => (P.closed_or_ends B hB).imp_right ?_⟩
  rintro ⟨x, y, hxy, -⟩
  exact ⟨x, P.disjoint_arcs.elim_set hB (hA x) _ hxy.left_mem (h x).left_mem⟩

end BarNatan.ArcPicture

/-
The open strings on one boundary circle of an open-closed surface.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Ends
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Loops

/-!
# The open strings on one boundary circle

The run of the boundary leads through all open strings on a boundary circle.

## Main results

* `ComplementaryLemmas.Clifford.mem_orbit`: the pieces that meet a connected part of the boundary.
* `ComplementaryLemmas.Clifford.IsAlong.sameCycle`: two open strings on one boundary circle.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

variable {L : Type*} {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}

/-- The piece `q` is a string in the run of the boundary through the string `s`, or a
boundary-sector curve that starts from such a string. -/
def IsAlong (S : OpenClosedBorderedSurface.{0} L) (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n)
    (π : Equiv.Perm (Open a ⊕ Open b)) (s : Open a ⊕ Open b) (q : Fin S.n) : Prop :=
  ∃ t, π.SameCycle s t ∧ (stringOf inc out t = q ∨
    S.label q ≠ none ∧ (leaveEnd S inc out t ∩ (S.piece q).carrier).Nonempty)

variable {S : OpenClosedBorderedSurface.{0} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
  {π : Equiv.Perm (Open a ⊕ Open b)} {s : Open a ⊕ Open b}

/-- A piece that meets a piece in the run of the boundary belongs to this run. -/
theorem IsAlong.of_meet (h : IsEnumeration S a b inc out)
    (hπ : ∀ s t, Runs S inc out s t ↔ π s = t) {q q' : Fin S.n} (hq : IsAlong S inc out π s q)
    {z : S.W} (hz : z ∈ (S.piece q).carrier) (hz' : z ∈ (S.piece q').carrier) :
    IsAlong S inc out π s q' := by
  by_cases hqq : q = q'
  · exact hqq ▸ hq
  obtain ⟨lo, hi, he, -, hs⟩ := exists_lo_hi h
  obtain ⟨t, hst, rfl | ⟨hl, w, hw, hwq⟩⟩ := hq
  · obtain ⟨h1, h2⟩ := S.meet _ _ hqq z ⟨hz, hz'⟩
    have hl' : S.label q' ≠ none := h2.1 (hs t).1
    rw [he _ (hs t).2.1] at h1
    rcases h1 with rfl | rfl
    · exact ⟨t, hst, Or.inr ⟨hl', _, (hs t).2.2.1.superset rfl, hz'⟩⟩
    · obtain ⟨k, hk, h3, w, hw, hwk⟩ := (hπ (π.symm t) t).2 (π.apply_symm_apply t)
      rw [(hs t).2.2.2, mem_singleton_iff] at hw
      obtain rfl : k = q' := eq_of_label hk hl' hwk (hw ▸ hz')
      exact ⟨π.symm t, hst.symm_apply_right, Or.inr ⟨hl', h3⟩⟩
  · obtain ⟨h1, h2⟩ := S.meet _ _ (Ne.symm hqq) z ⟨hz', hz⟩
    have hl' : S.label q' = none := h2.2 hl
    obtain ⟨t', rfl⟩ : ∃ t' : Open a ⊕ Open b, stringOf inc out t' = q' := by
      rcases mem_range_of_label h hl' with ⟨i, hi, h3⟩ | ⟨i, hi, h3⟩
      · exact ⟨.inl ⟨i, h3 ⟨z, h1⟩⟩, hi⟩
      · exact ⟨.inr ⟨i, h3 ⟨z, h1⟩⟩, hi⟩
    rw [he _ ⟨z, h1⟩] at h1
    rcases h1 with rfl | rfl
    · -- the curve starts from both strings
      obtain ⟨k, hk, ⟨w', hw', hwk'⟩, h3⟩ := (hπ t' _).2 rfl
      rw [(hs t').2.2.1, mem_singleton_iff] at hw'
      obtain rfl : k = q := eq_of_label hk hl hwk' (hw' ▸ hz)
      obtain rfl : t = t' := π.injective ((hπ t (π t')).1 ⟨k, hk, ⟨w, hw, hwq⟩, h3⟩)
      exact ⟨t, hst, Or.inl rfl⟩
    · have h3 : π t = t' := (hπ t t').1 ⟨q, hl, ⟨w, hw, hwq⟩, _, (hs t').2.2.2.superset rfl, hz⟩
      exact ⟨t', h3 ▸ hst.apply_right, Or.inl rfl⟩

/-- The pieces that meet a connected part of the boundary which contains a point of an open string
belong to the run of the boundary through this string. -/
theorem mem_orbit (h : IsEnumeration S a b inc out) (hπ : ∀ s t, Runs S inc out s t ↔ π s = t)
    {C : Set S.W} (hC : IsPreconnected C) (hCb : C ⊆ (𝓡∂ 2).boundary S.W)
    (hs : (C ∩ (S.piece (stringOf inc out s)).carrier).Nonempty) {q : Fin S.n}
    (hq : (C ∩ (S.piece q).carrier).Nonempty) : IsAlong S inc out π s q := by
  have hcl : ∀ P : Fin S.n → Prop, IsClosed (⋃ q : {q // P q}, (S.piece q.1).carrier) := fun P =>
    isClosed_iUnion_of_finite fun q => (isCompact_carrier S q.1).isClosed
  obtain ⟨x, hx, hxs⟩ := hs
  obtain ⟨y, hy, hyq⟩ := hq
  by_contra hne
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hC _ _ (hcl (IsAlong S inc out π s))
    (hcl fun q => ¬ IsAlong S inc out π s q) (fun z hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (S.boundary_subset (hCb hz))
      by_cases hk' : IsAlong S inc out π s k
      · exact Or.inl (mem_iUnion.2 ⟨⟨k, hk'⟩, hk⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hk'⟩, hk⟩))
    ⟨x, hx, mem_iUnion.2 ⟨⟨_, s, .refl _ _, Or.inl rfl⟩, hxs⟩⟩
    ⟨y, hy, mem_iUnion.2 ⟨⟨q, hne⟩, hyq⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hz'
  exact k'.2 (k.2.of_meet h hπ hk hk')

/-- A piece in the run of the boundary through an open string is a segment. -/
theorem IsAlong.ends_nonempty (h : IsEnumeration S a b inc out) {q : Fin S.n}
    (hq : IsAlong S inc out π s q) : (S.piece q).ends.Nonempty := by
  obtain ⟨lo, hi, he, -, hs⟩ := exists_lo_hi h
  obtain ⟨t, -, rfl | ⟨hl, z, hz, hzq⟩⟩ := hq
  · exact (hs t).2.1
  · exact ⟨z, (S.meet q _ (fun e => hl (e ▸ (hs t).1)) z ⟨hzq, leaveEnd_subset t hz⟩).1⟩

/-- An open string in the run of the boundary through another one lies in its cycle. -/
theorem IsAlong.sameCycle (h : IsEnumeration S a b inc out) {t : Open a ⊕ Open b}
    (ht : IsAlong S inc out π s (stringOf inc out t)) : π.SameCycle s t := by
  obtain ⟨lo, hi, -, -, hs⟩ := exists_lo_hi h
  obtain ⟨t', h1, h2 | ⟨hl, -⟩⟩ := ht
  · exact stringOf_injective h h2 ▸ h1
  · exact absurd (hs t).1 hl

end ComplementaryLemmas.Clifford

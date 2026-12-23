/-
Isolated connected parts of relative framed links.
-/
import Canon.Lemmas.Skein.Relative.CollaredGluing

/-!
# Isolated connected parts

A connected part of a relative framed link which is open and closed in it and contains the centre
of a framed point is one rectangle, the one which ends there.

## Main results

* `Skein.IsRelLinkParam.isolated_arc`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **An isolated connected part at a framed point is the rectangle ending there.** -/
theorem IsRelLinkParam.isolated_arc (h : IsRelLinkParam I N ξ b a) {C : Set W}
    (hC : IsPreconnected C) (hCc : IsClosed C) (hCL : C ⊆ bandSet b ∪ arcSet a)
    (hU : ∃ U, IsOpen U ∧ (bandSet b ∪ arcSet a) ∩ U = C) {j : Fin m} {e : Bool}
    (he : endGerm (a j) e (0, 0) ∈ C) :
    (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ C) ∧
      ∀ y, y ≠ Sum.inr j → ∀ σ ∈ KRel.coreDom y, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim b a y (σ, t) ∉ C := by
  classical
  obtain ⟨U, hU, hUC⟩ := hU
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let P : Fin n ⊕ Fin m → Set W := fun y => Sum.elim b a y '' R
  have hmemP : ∀ y, ∀ σ ∈ KRel.coreDom y, ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim b a y (σ, t) ∈ P y := by
    rintro (i | i) σ hσ t ht
    · refine ⟨(Int.fract σ, t), ⟨⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩, ht⟩, ?_⟩
      have hp : Function.Periodic (fun s => b i (s, t)) 1 := fun s => h.1.2.1 i s t
      have := hp.int_mul ⌊σ⌋ (Int.fract σ)
      simp only [mul_one, Int.fract_add_floor] at this
      exact this.symm
    · exact ⟨(σ, t), ⟨hσ, ht⟩, rfl⟩
  have hPL : ∀ y, P y ⊆ bandSet b ∪ arcSet a := by
    rintro (i | i) _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exacts [Or.inl ⟨i, s, t, abs_le.2 ⟨ht.1, ht.2⟩, rfl⟩,
      Or.inr ⟨i, s, t, hs.1, hs.2, abs_le.2 ⟨ht.1, ht.2⟩, rfl⟩]
  have hLP : bandSet b ∪ arcSet a ⊆ ⋃ y, P y := by
    rintro x (⟨i, s, t, ht, rfl⟩ | ⟨i, s, t, hs, hs', ht, rfl⟩)
    · exact mem_iUnion.2 ⟨Sum.inl i, hmemP (Sum.inl i) s trivial t (abs_le.1 ht)⟩
    · exact mem_iUnion.2 ⟨Sum.inr i, hmemP (Sum.inr i) s ⟨hs, hs'⟩ t (abs_le.1 ht)⟩
  have hPc : ∀ y, IsCompact (P y) := fun y => by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    rcases y with i | i
    exacts [(h.1.1 i).continuous.continuousOn, (h.2.2.1 i).continuousOn]
  have hPd : ∀ y y', ∀ x ∈ P y, x ∈ P y' → y = y' := by
    rintro (i | i) (i' | i') x ⟨p, hp, rfl⟩ ⟨p', hp', he'⟩
    · exact congrArg Sum.inl (h.1.2.2.2.1 i' i p'.1 p'.2 p.1 p.2 (abs_le.2 hp'.2) (abs_le.2 hp.2)
        he').1.symm
    · exact absurd he'.symm (h.2.2.2.2.2.1 i i' p.1 p.2 (abs_le.2 hp.2) _ hp')
    · exact absurd he' (h.2.2.2.2.2.1 i' i p'.1 p'.2 (abs_le.2 hp'.2) _ hp)
    · exact congrArg Sum.inr (h.2.2.2.2.1 i' i _ hp' _ hp he').1.symm
  have hL : IsClosed (bandSet b ∪ arcSet a) := by
    rw [subset_antisymm hLP (iUnion_subset hPL)]
    exact (isCompact_iUnion hPc).isClosed
  have hend : endGerm (a j) e (0, 0) ∈ P (Sum.inr j) := by
    cases e
    · exact ⟨(0, -0), ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩, rfl⟩
    · exact ⟨(1 - 0, 0), ⟨by norm_num, by norm_num⟩, rfl⟩
  have hin : P (Sum.inr j) ⊆ C := by
    have hc : IsPreconnected (P (Sum.inr j)) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ (h.2.2.1 j).continuousOn
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hc C ((bandSet b ∪ arcSet a) \ U) hCc
      (hL.sdiff hU) (fun x hx => ?_) ?_).elim id fun hout => ?_
    · by_cases hxU : x ∈ U
      exacts [Or.inl (hUC.subset ⟨hPL _ hx, hxU⟩), Or.inr ⟨hPL _ hx, hxU⟩]
    · exact eq_empty_iff_forall_notMem.2 fun x hx => hx.2.2.2 (hUC.superset hx.2.1).2
    · exact absurd (hUC.superset he).2 (hout hend).2
  have hC' : C ⊆ P (Sum.inr j) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hC (P (Sum.inr j))
      (⋃ y ∈ {y | y ≠ Sum.inr j}, P y) (hPc _).isClosed
      ((toFinite _).isClosed_biUnion fun y _ => (hPc y).isClosed) (fun x hx => ?_) ?_).elim id
      fun hout => ?_
    · obtain ⟨y, hy⟩ := mem_iUnion.1 (hLP (hCL hx))
      by_cases hyj : y = Sum.inr j
      exacts [Or.inl (hyj ▸ hy), Or.inr (mem_biUnion hyj hy)]
    · refine eq_empty_iff_forall_notMem.2 fun x ⟨_, hx, hx'⟩ => ?_
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx'
      exact hy (hPd y _ x hxy hx)
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hout he)
      exact absurd (hPd y _ _ hxy hend) hy
  exact ⟨fun q hq => hin ⟨q, hq, rfl⟩, fun y hy σ hσ t ht hx =>
    hy (hPd y _ _ (hmemP y σ hσ t ht) (hC' hx))⟩

end Skein

end

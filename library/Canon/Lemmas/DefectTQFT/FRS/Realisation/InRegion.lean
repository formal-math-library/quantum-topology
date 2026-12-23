/-
Networks that lie in the region of a double.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Basic

/-!
# Networks in the region

A network lies in the region `t² < h` when its ribbons do between their ends and its free ends are
on the double `t² = h`.  Ends at squares are then inside, and replacements inherit the property.

## Main definitions

* `DefectTQFT.FRS.Network.IsInRegion D N`: the condition.

## Main results

* `DefectTQFT.FRS.Network.IsInRegion.le`, `DefectTQFT.FRS.Network.IsInRegion.lt`: at all times.
* `DefectTQFT.FRS.IsReplacement.isInRegion`: replacements lie in the region.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

namespace Network

/-- The ribbons are in the region between their ends, the free ends on the double. -/
structure IsInRegion (D : Double X) (N : Network X) : Prop where
  inner : ∀ r, ∀ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).2 ^ 2 < D.height (N.strand r s).1
  free_end : ∀ b, N.graph.IsFree b → (N.strand b.1 (RibbonGraphB.level b.2)).2 ^ 2 =
    D.height (N.strand b.1 (RibbonGraphB.level b.2)).1

variable {N : Network X}

/-- An end at a square is inside the region. -/
theorem sq_lt_of_not_isFree (D : Double X) {b : Fin N.graph.ribbons × Bool}
    (hb : ¬ N.graph.IsFree b) : (N.strand b.1 (RibbonGraphB.level b.2)).2 ^ 2 <
      D.height (N.strand b.1 (RibbonGraphB.level b.2)).1 := by
  obtain ⟨c, p, hp, e⟩ := N.exists_plaque_eq_of_not_isFree hb
  rw [e, zero_pow two_ne_zero]
  refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun h => ?_
  have hbd := (D.isBoundaryDefining.eq_zero_iff _).1 h.symm
  rw [← ModelWithCorners.compl_interior] at hbd
  exact hbd (N.plaque_interior c p hp)

/-- Away from the free ends a ribbon is inside the region. -/
theorem IsInRegion.lt (h : IsInRegion D N) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hne : ∀ b, N.graph.IsFree (r, b) → s ≠ RibbonGraphB.level b) :
    (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 := by
  rcases eq_or_lt_of_le hs.1 with e | h0
  · subst e
    exact sq_lt_of_not_isFree D fun hf => hne false hf (by simp [RibbonGraphB.level])
  rcases eq_or_lt_of_le hs.2 with e | h1
  · subst e
    exact sq_lt_of_not_isFree D fun hf => hne true hf (by simp [RibbonGraphB.level])
  exact h.inner r s ⟨h0, h1⟩

/-- All ribbons are in the closed region. -/
theorem IsInRegion.le (h : IsInRegion D N) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (N.strand r s).2 ^ 2 ≤ D.height (N.strand r s).1 := by
  by_cases hne : ∀ b, N.graph.IsFree (r, b) → s ≠ RibbonGraphB.level b
  · exact (h.lt hs hne).le
  · push Not at hne
    obtain ⟨b, hb, rfl⟩ := hne
    exact (h.free_end (r, b) hb).le

end Network

namespace Network.IsSplicedStrand

/-- An inner time follows an inner time of one of the networks. -/
theorem exists_inner {N N' : Network X} {O : Set X.carrier} (hO : IsOpen O)
    (hends : ∀ r e, (N'.strand r (RibbonGraphB.level e)).1 ∉ frontier O)
    {r : Fin N'.graph.ribbons} {f : ℝ → X.carrier × ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {a b : ℝ} {σ : ℝ → ℝ}
    (hs : IsSplicedStrand N N' O r f ν a b σ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (∃ ρ, ∃ s ∈ Ioo (0 : ℝ) 1, f τ = N.strand ρ s) ∨
      ∃ r', ∃ s ∈ Ioo (0 : ℝ) 1, f τ = N'.strand r' s := by
  have hcont : ContinuousWithinAt (fun t => (f t).1) (Icc 0 1) τ :=
    (continuous_fst.comp_continuousOn hs.framed.1.continuousOn) τ (Ioo_subset_Icc_self hτ)
  rcases lt_or_ge τ a with hτa | hτa
  · obtain ⟨ρ, π, -, hπm, -, hπ0, hπa, -, hπs⟩ := hs.entry (hτ.1.trans hτa)
    have ha : a ∈ Icc 0 a := right_mem_Icc.2 (hτ.1.trans hτa).le
    exact Or.inl ⟨ρ, π τ, ⟨hπ0 ▸ hπm ⟨le_rfl, ha.1⟩ ⟨hτ.1.le, hτa.le⟩ hτ.1,
      (hπm ⟨hτ.1.le, hτa.le⟩ ha hτa).trans_le hπa.1.2⟩, (hπs τ ⟨hτ.1.le, hτa.le⟩).1⟩
  rcases lt_or_ge b τ with hbτ | hbτ
  · obtain ⟨ρ, π, -, hπm, -, hπ1, hπb, -, hπs⟩ := hs.exit (hbτ.trans hτ.2)
    have hb : b ∈ Icc b 1 := left_mem_Icc.2 hs.le_one
    exact Or.inl ⟨ρ, π τ, ⟨hπb.1.1.trans_lt (hπm hb ⟨hbτ.le, hτ.2.le⟩ hbτ),
      hπ1 ▸ hπm ⟨hbτ.le, hτ.2.le⟩ (right_mem_Icc.2 hs.le_one) hτ.2⟩, (hπs τ ⟨hbτ.le, hτ.2.le⟩).1⟩
  have hm : τ ∈ Icc a b := ⟨hτa, hbτ⟩
  obtain ⟨hI, -⟩ : σ τ ∈ N'.outsideTimes O r := hs.range.symm ▸
    ⟨hs.strictMono.monotoneOn (left_mem_Icc.2 hs.lt.le) hm hτa,
      hs.strictMono.monotoneOn hm (right_mem_Icc.2 hs.lt.le) hbτ⟩
  -- at the ends of the outside interval one is on the frontier
  have hfr : (τ = a ∨ τ = b) → (f τ).1 ∈ frontier O := by
    intro h
    rw [hO.frontier_eq]
    refine ⟨?_, (hs.outside τ (Ioo_subset_Icc_self hτ)).2 hm⟩
    by_contra hcl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (hcont.preimage_mem_nhdsWithin (isClosed_closure.isOpen_compl.mem_nhds hcl))
    rcases h with rfl | rfl
    · set t := max 0 (τ - ε / 2)
      have ht : t < τ := max_lt hτ.1 (by linarith)
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht.le.trans hτ.2.le⟩
      have hd : dist t τ < ε := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht)]
        linarith [le_max_right 0 (τ - ε / 2)]
      exact hball ⟨hd, htI⟩ (subset_closure (by_contra fun hn =>
        absurd ((hs.outside t htI).1 hn).1 (not_le.2 ht)))
    · set t := min 1 (τ + ε / 2)
      have ht : τ < t := lt_min hτ.2 (by linarith)
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le.trans ht.le, min_le_left _ _⟩
      have hd : dist t τ < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht)]
        linarith [min_le_right 1 (τ + ε / 2)]
      exact hball ⟨hd, htI⟩ (subset_closure (by_contra fun hn =>
        absurd ((hs.outside t htI).1 hn).2 (not_le.2 ht)))
  have hne : ∀ e, σ τ ≠ RibbonGraphB.level e := fun e he => by
    have hab : τ = a ∨ τ = b := by
      by_contra! h
      have h1 := hs.strictMono (left_mem_Icc.2 hs.lt.le) hm (lt_of_le_of_ne hτa (Ne.symm h.1))
      have h2 := hs.strictMono hm (right_mem_Icc.2 hs.lt.le) (lt_of_le_of_ne hbτ h.2)
      have hα : σ a ∈ N'.outsideTimes O r := hs.range.symm ▸ left_mem_Icc.2 (h1.trans h2).le
      have hβ : σ b ∈ N'.outsideTimes O r := hs.range.symm ▸ right_mem_Icc.2 (h1.trans h2).le
      rw [he] at h1 h2
      cases e <;> simp [RibbonGraphB.level] at h1 h2 <;> linarith [hα.1.1, hβ.1.2]
    refine hends r e ?_
    rw [← he, ← (hs.same τ hm).1]
    exact hfr hab
  exact Or.inr ⟨r, σ τ,
    ⟨lt_of_le_of_ne hI.1 fun e => hne false (by simp [← e, RibbonGraphB.level]),
      lt_of_le_of_ne hI.2 fun e => hne true (by simp [e, RibbonGraphB.level])⟩, (hs.same τ hm).1⟩

end Network.IsSplicedStrand

/-- **Replacements lie in the region.** -/
theorem IsReplacement.isInRegion {P : Model D} {G V E G' V' E' : Set X.carrier}
    {disc disc' : X.carrier → Net.Disc X.carrier} {K K' H : Network X} {q : X.carrier} {c : ℝ}
    (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H) (hK : K.IsInRegion D)
    (hK' : K'.IsInRegion D) : H.IsInRegion D := by
  obtain ⟨U, -, -, hs, hs', -, -⟩ := h.band
  refine ⟨fun r τ hτ => ?_, fun b hb => ?_⟩
  · rcases h.splice.ribbon r with ⟨ρ, -, e1, -, -⟩ | ⟨r', a, b, σ, -, hsp⟩
    · rw [e1]
      exact hK.inner ρ τ hτ
    · rcases hsp.exists_inner h.isOpen_region
        (fun r e => by cases e <;> [exact (hs'.ends r).1; exact (hs'.ends r).2]) hτ with
        ⟨ρ, s, hs, e⟩ | ⟨ρ, s, hs, e⟩
      · rw [e]
        exact hK.inner ρ s hs
      · rw [e]
        exact hK'.inner ρ s hs
  · rcases h.splice.isFree_source hs hs' hb with ⟨-, ρ, hf, e⟩ | ⟨-, ρ, hf, e⟩
    · rw [e]
      exact hK.free_end (ρ, b.2) hf
    · rw [e]
      exact hK'.free_end (ρ, b.2) hf

end DefectTQFT.FRS

end

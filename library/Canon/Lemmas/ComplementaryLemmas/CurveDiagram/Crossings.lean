/-
The crossings of a curve diagram are determined by the set that the diagram covers.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.LocalModel

/-!
# The crossings of a curve diagram, seen in the set that it covers

A point of a curve diagram that is not marked is a crossing if and only if the set covered by the
diagram has at least three branches there. So the crossings depend on that set only.

* `ComplementaryLemmas.CurveBranches.mem_cross_iff_hasBranches`.
-/

open Set Topology Filter CurveDiagram

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The strand of radius `δ` about the parameter `q`, without the point of `q`. -/
def puncturedStrand (q : (Fin D.nA ⊕ Fin D.nL) × ℝ) (δ : ℝ) : Set S :=
  D.path q.1 '' (Icc (q.2 - δ) (q.2 + δ) \ {q.2})

/-- The path of the diagram is continuous on inner parameters. -/
theorem continuousOn_path_innerDom (c : Fin D.nA ⊕ Fin D.nL) :
    ContinuousOn (D.path c) (innerDom c) :=
  (continuousOn_path D c).mono (innerDom_subset_dom c)

/-- Adding a simple strand through `x` to a set adds two branches at `x`. -/
theorem hasBranches_union_puncturedStrand [T2Space S] {x : S} {n : ℕ} {O : Set S}
    {q : (Fin D.nA ⊕ Fin D.nL) × ℝ} (hq : D.path q.1 q.2 = x) {δ : ℝ} (hδ : 0 < δ)
    (hin : Icc (q.2 - δ) (q.2 + δ) ⊆ innerDom q.1)
    (hinj : ∀ h ∈ Icc (-δ) δ, ∀ h' ∈ Icc (-δ) δ,
      D.path q.1 (q.2 + h) = D.path q.1 (q.2 + h') → h = h')
    (hO : IsClosed (insert x O)) (hd : Disjoint O (puncturedStrand D q δ)) :
    HasBranches (n + 2) (O ∪ puncturedStrand D q δ) x ↔ HasBranches n O x := by
  -- the two legs
  have hmem : ∀ σ ∈ ({1, -1} : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1, σ * δ * t ∈ Icc (-δ) δ := by
    rintro σ (rfl | rfl) t ht
    · constructor <;> nlinarith [ht.1, ht.2]
    · constructor <;> nlinarith [ht.1, ht.2]
  have hcont : ∀ σ ∈ ({1, -1} : Set ℝ),
      ContinuousOn (fun t ↦ D.path q.1 (q.2 + σ * δ * t)) (Icc 0 1) := by
    intro σ hσ
    refine (continuousOn_path_innerDom D q.1).comp (by fun_prop) fun t ht ↦ hin ?_
    have := hmem σ hσ t ht
    constructor <;> linarith [this.1, this.2]
  have hz : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hne : ∀ σ ∈ ({1, -1} : Set ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, D.path q.1 (q.2 + σ * δ * t) ≠ x := by
    intro σ hσ t ht h
    have h1 := hinj _ (hmem σ hσ t ⟨ht.1.le, ht.2⟩) 0 hz (by rw [h, add_zero, hq])
    rcases hσ with rfl | rfl <;> nlinarith [ht.1]
  have h0 : ∀ σ : ℝ, D.path q.1 (q.2 + σ * δ * 0) = x := fun σ ↦ by rw [mul_zero, add_zero, hq]
  have hleg : ∀ σ ∈ ({1, -1} : Set ℝ), ∀ t ∈ Ioc (0 : ℝ) 1,
      D.path q.1 (q.2 + σ * δ * t) ∈ puncturedStrand D q δ := by
    intro σ hσ t ht
    refine mem_image_of_mem _ ⟨?_, fun h ↦ ?_⟩
    · have := hmem σ hσ t ⟨ht.1.le, ht.2⟩
      constructor <;> linarith [this.1, this.2]
    · have h : q.2 + σ * δ * t = q.2 := h
      rcases hσ with rfl | rfl <;> nlinarith [ht.1]
  have hunion : O ∪ puncturedStrand D q δ = (O ∪ (fun t ↦ D.path q.1 (q.2 + 1 * δ * t)) '' Ioc 0 1)
      ∪ (fun t ↦ D.path q.1 (q.2 + (-1) * δ * t)) '' Ioc 0 1 := by
    apply subset_antisymm
    · rintro y (hy | ⟨s, ⟨hs, hsq⟩, rfl⟩)
      · exact Or.inl (Or.inl hy)
      · rcases lt_or_gt_of_ne (show s ≠ q.2 from hsq) with h | h
        · refine Or.inr ⟨(q.2 - s) / δ, ⟨div_pos (by linarith) hδ, ?_⟩, ?_⟩
          · rw [div_le_one hδ]; linarith [hs.1]
          · change D.path q.1 (q.2 + -1 * δ * ((q.2 - s) / δ)) = _
            congr 1
            field_simp
            ring
        · refine Or.inl (Or.inr ⟨(s - q.2) / δ, ⟨div_pos (by linarith) hδ, ?_⟩, ?_⟩)
          · rw [div_le_one hδ]; linarith [hs.2]
          · change D.path q.1 (q.2 + 1 * δ * ((s - q.2) / δ)) = _
            congr 1
            field_simp
            ring
    · rintro y ((hy | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact Or.inl hy
      · exact Or.inr (hleg 1 (by simp) t ht)
      · exact Or.inr (hleg (-1) (by simp) t ht)
  have hclosed : IsClosed (insert x (O ∪ (fun t ↦ D.path q.1 (q.2 + 1 * δ * t)) '' Ioc 0 1)) := by
    have h1 : insert x (O ∪ (fun t ↦ D.path q.1 (q.2 + 1 * δ * t)) '' Ioc 0 1) =
        insert x O ∪ (fun t ↦ D.path q.1 (q.2 + 1 * δ * t)) '' Icc 0 1 := by
      rw [← Ioc_insert_left (zero_le_one' ℝ), image_insert_eq, h0 1]
      ext y
      simp only [mem_insert_iff, mem_union]
      tauto
    rw [h1]
    exact hO.union (isCompact_Icc.image_of_continuousOn (hcont 1 (by simp))).isClosed
  rw [hunion, hasBranches_union_leg (hcont (-1) (by simp)) (h0 (-1)) (hne (-1) (by simp)) hclosed,
    hasBranches_union_leg (hcont 1 (by simp)) (h0 1) (hne 1 (by simp)) hO]
  · exact fun t ht h ↦ disjoint_left.1 hd h (hleg 1 (by simp) t ht)
  · rintro t ht (h | ⟨s, hs, h⟩)
    · exact disjoint_left.1 hd h (hleg (-1) (by simp) t ht)
    · have h1 := hinj _ (hmem 1 (by simp) s ⟨hs.1.le, hs.2⟩) _
        (hmem (-1) (by simp) t ⟨ht.1.le, ht.2⟩) h
      nlinarith [hs.1, ht.1, mul_pos hδ hs.1, mul_pos hδ ht.1]

/-- A point with two different strands is a crossing. -/
theorem mem_cross_of_strands {x : S} {q r : (Fin D.nA ⊕ Fin D.nL) × ℝ} (hq : q ∈ strands D x)
    (hr : r ∈ strands D x) (hqr : q ≠ r) : x ∈ D.cross :=
  ⟨q, r, hqr, hq.1, hr.1, hq.2, hr.2⟩

/-- A punctured strand lies in the diagram. -/
theorem puncturedStrand_subset {q : (Fin D.nA ⊕ Fin D.nL) × ℝ} {δ : ℝ}
    (hin : Icc (q.2 - δ) (q.2 + δ) ⊆ innerDom q.1) : puncturedStrand D q δ ⊆ D.support := by
  rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
  exact mem_iUnion.2 ⟨q.1, s, innerDom_subset_dom _ (hin hs), rfl⟩

/-- **The crossings are seen in the set that the diagram covers.** A point that is not marked is a
crossing if and only if the set covered by the diagram has at least three branches there. -/
theorem mem_cross_iff_hasBranches [T2Space S] {x : S} (hx : x ∉ (P : Set S)) :
    x ∈ D.cross ↔ HasBranches 3 D.support x := by
  obtain ⟨δ, hδ, hin, hsimple⟩ := exists_radius D x one_pos
  have hinj : ∀ q ∈ strands D x, ∀ h ∈ Icc (-δ) δ, ∀ h' ∈ Icc (-δ) δ,
      D.path q.1 (q.2 + h) = D.path q.1 (q.2 + h') → h = h' := by
    intro q hq h hh h' hh' heq
    rcases hsimple q hq q hq h hh h' hh' heq with ⟨rfl, rfl⟩ | ⟨-, h1⟩
    · rfl
    · exact h1
  have hnear := eventually_mem_strand D hx hδ.1
  have hx0 : IsClosed (insert x (∅ : Set S)) := by
    rw [insert_empty_eq]
    exact isClosed_singleton
  -- a point of the diagram near `x` lies on a punctured strand
  have hpunct : ∀ᶠ y in 𝓝 x, y ≠ x → y ∈ D.support → ∃ q ∈ strands D x,
      y ∈ puncturedStrand D q δ := by
    filter_upwards [hnear] with y hy hyx hyD
    obtain ⟨q, hq, s, hs, rfl⟩ := hy hyD
    refine ⟨q, hq, s, ⟨⟨hs.1.le, hs.2.le⟩, fun h ↦ hyx ?_⟩, rfl⟩
    rw [show s = q.2 from h, hq.2]
  constructor
  · rintro ⟨q, r, hqr, hq1, hr1, hq2, hr2⟩
    have hq : q ∈ strands D x := ⟨hq1, hq2⟩
    have hr : r ∈ strands D x := ⟨hr1, hr2⟩
    have hdisj : Disjoint (∅ ∪ puncturedStrand D q δ) (puncturedStrand D r δ) := by
      rw [empty_union, disjoint_left]
      rintro _ ⟨s, ⟨hs, hsq⟩, rfl⟩ ⟨t, ⟨ht, htr⟩, h⟩
      rcases hsimple q hq r hr (s - q.2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t - r.2)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
          rw [add_sub_cancel, add_sub_cancel]; exact h.symm) with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hsq (sub_eq_zero.1 h1)
      · exact hqr h1
    have hcl : IsClosed (insert x (∅ ∪ puncturedStrand D q δ)) := by
      have h1 : insert x (∅ ∪ puncturedStrand D q δ) = D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) := by
        rw [empty_union, puncturedStrand, ← hq.2, ← image_insert_eq, insert_sdiff_singleton,
          insert_eq_of_mem]
        exact ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
      rw [h1]
      exact (isCompact_Icc.image_of_continuousOn
        ((continuousOn_path_innerDom D q.1).mono (hin q hq))).isClosed
    have h4 : HasBranches 4 ((∅ ∪ puncturedStrand D q δ) ∪ puncturedStrand D r δ) x := by
      rw [hasBranches_union_puncturedStrand D hr.2 hδ.1 (hin r hr) (hinj r hr) hcl hdisj,
        hasBranches_union_puncturedStrand D hq.2 hδ.1 (hin q hq) (hinj q hq) hx0
          (empty_disjoint _)]
      exact hasBranches_zero
    refine (h4.congr hpunct fun y hy hyx ↦ ⟨?_, fun hyD ↦ ?_⟩).pred
    · rintro ((h | h) | h)
      · exact absurd h (notMem_empty _)
      · exact puncturedStrand_subset D (hin q hq) h
      · exact puncturedStrand_subset D (hin r hr) h
    · obtain ⟨u, hu, h⟩ := hy hyx hyD
      rcases D.simple q r u hq.1 hr.1 hu.1 (hq.2.trans hr.2.symm) (hq.2.trans hu.2.symm) with
        h1 | rfl | rfl
      · exact absurd h1 hqr
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  · intro h
    by_contra hcross
    have huniq : ∀ q ∈ strands D x, ∀ r ∈ strands D x, q = r := fun q hq r hr ↦ by
      by_contra hqr
      exact hcross (mem_cross_of_strands D hq hr hqr)
    rcases (strands D x).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · refine not_hasBranches_succ (n := 2) hpunct (fun y hy hyD ↦ ?_) h
      by_contra hyx
      obtain ⟨q, hq, -⟩ := hy hyx hyD
      rw [h0] at hq
      exact hq
    · have h1 : HasBranches (1 + 2) (∅ ∪ puncturedStrand D q δ) x := by
        refine h.congr hpunct fun y hy hyx ↦ ⟨fun hyD ↦ ?_, ?_⟩
        · obtain ⟨r, hr, hyr⟩ := hy hyx hyD
          rw [← huniq q hq r hr] at hyr
          exact Or.inr hyr
        · rintro (h1 | h1)
          · exact absurd h1 (notMem_empty _)
          · exact puncturedStrand_subset D (hin q hq) h1
      rw [hasBranches_union_puncturedStrand D hq.2 hδ.1 (hin q hq) (hinj q hq) hx0
        (empty_disjoint _)] at h1
      exact not_hasBranches_succ (n := 0) univ_mem (fun y _ hy ↦ absurd hy (notMem_empty _)) h1

end ComplementaryLemmas.CurveBranches

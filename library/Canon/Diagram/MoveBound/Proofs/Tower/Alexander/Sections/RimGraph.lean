/-
The graph in the gap of a box.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.RimColours

/-!
# The graph round a window

In the gap of a box the slices of the surface outside the window and the intervals of the rim of
the window in the colour of a set form a graph with two edges at each vertex, which moves affinely
with the height without crossing itself.

## Main results

* `LowDimensionalTopology.Tower.exists_rimGraph`: the graph and its properties.

This file contains auxiliary lemmas only.
-/

open Set Filter Topology Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The graph in the gap of a box.** -/
theorem exists_rimGraph {T : Finset (Finset Space3)} {c : ℂ} {ρ η : ℝ} {S : Set Space3}
    (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hR : IsRounding T c ρ η) (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3))
    {v : Space3} (hv : v ∈ vertices T) {C : Set ℂ}
    (hC : ∀ z ∉ sliceSet S (v 2 + η), ∀ᶠ y in 𝓝 z, (y ∈ C ↔ z ∈ C))
    (hflip : ∀ z d : ℂ, d ≠ 0 →
      (∀ᶠ y in 𝓝 z, (y ∈ sliceSet S (v 2 + η)) ↔ ∃ r : ℝ, y - z = r • d) →
      ∃ ε > 0, ∀ y ∈ Metric.ball z ε, ∀ y' ∈ Metric.ball z ε,
        0 < ((y - z) / d).im → ((y' - z) / d).im < 0 → (y ∈ C ↔ y' ∉ C)) :
    ∃ (Z : Finset (Finset (Finset Space3 ⊕ Fin 3))) (U : ℝ → Set ℂ),
      (∀ s, U s = ⋃ e ∈ Z, convexHull ℝ ((fun a => gapPos c ρ v a s) '' e)) ∧
      Z.card ≤ 2 * T.card + 9 ∧
      (∀ e ∈ Z, e.card = 2) ∧
      (∀ a ∈ vertices Z, (Z.filter (a ∈ ·)).card = 2) ∧
      (∀ a b, {a, b} ∈ Z → ∃ d : ℂ, ∀ s, ∃ r : ℝ, gapPos c ρ v b s - gapPos c ρ v a s = r • d) ∧
      (∀ s ∈ Icc (v 2 - η) (v 2 + η),
        InjOn (fun a => gapPos c ρ v a s) (vertices Z : Set (Finset Space3 ⊕ Fin 3))) ∧
      (∀ s ∈ Icc (v 2 - η) (v 2 + η), ∀ e ∈ Z, ∀ f ∈ Z, e ≠ f →
        convexHull ℝ ((fun a => gapPos c ρ v a s) '' e) ∩
            convexHull ℝ ((fun a => gapPos c ρ v a s) '' f) ⊆
          (fun a => gapPos c ρ v a s) '' ↑(e ∩ f)) ∧
      (∀ s ∈ Icc (v 2 - η) (v 2 + η), ∀ z ∉ window c ρ v, z ∈ U s ↔ z ∈ sliceSet S s) ∧
      (∀ s ∈ Icc (v 2 - η) (v 2 + η), Disjoint (U s) (interior (window c ρ v))) ∧
      (∀ s ∈ Icc (v 2 - η) (v 2 + η), sliceSet S s ∩ frontier (window c ρ v) ⊆
        U s ∩ closure (frontier (window c ρ v) \ U s)) ∧
      (∀ z ∈ frontier (window c ρ v), z ∉ sliceSet S (v 2 + η) →
        (z ∈ U (v 2 + η) ↔ z ∈ C)) ∧
      ∀ s ∈ Icc (v 2 - η) (v 2 + η), ∀ z ∈ frontier (window c ρ v), z ∈ U s → z ∉ sliceSet S s →
        ∀ᶠ q in 𝓝 (s, z), q.1 ∈ Icc (v 2 - η) (v 2 + η) → q.2 ∈ frontier (window c ρ v) →
          q.2 ∈ U q.1 := by
  classical
  have h3 := hS.card_eq
  have hinj : ∀ {t}, t ∈ T → InjOn (fun x : Space3 => x 2) (t : Set Space3) := fun ht =>
    hheight.mono (Finset.coe_subset.2 (subset_vertices ht))
  set σ := v 2 + η with hσdef
  have hσ : σ ∈ Icc (v 2 - η) (v 2 + η) := ⟨by linarith [hR.height_pos], le_rfl⟩
  set P := fun (a : Finset Space3 ⊕ Fin 3) (s : ℝ) => gapPos c ρ v a s with hP
  set M := fun a b => midpoint ℝ (P a σ) (P b σ) with hM
  set Z := (T.filter (Crosses (v 2))).image (outEdge v) ∪
    Finset.univ.biUnion (rimEdges T c ρ v C σ) with hZdef
  have hmemZ : ∀ {e}, e ∈ Z ↔ (∃ t ∈ T, Crosses (v 2) t ∧ e = outEdge v t) ∨
      ∃ i a b, IsNext T c ρ v i a b ∧ M a b ∈ C ∧ e = {a, b} := by
    intro e
    simp only [hZdef, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, mem_rimEdges]
    refine or_congr ⟨fun ⟨t, h, e⟩ => ⟨t, h.1, h.2, e.symm⟩,
      fun ⟨t, h, h', e⟩ => ⟨t, ⟨h, h'⟩, e.symm⟩⟩ (exists_congr fun i => ?_)
    exact ⟨fun ⟨a, b, he, hn, hm⟩ => ⟨a, b, hn, hm, he⟩,
      fun ⟨a, b, hn, hm, he⟩ => ⟨a, b, he, hn, hm⟩⟩
  have hpair : ∀ (a b : Finset Space3 ⊕ Fin 3) (s : ℝ),
      convexHull ℝ ((fun x => gapPos c ρ v x s) '' ↑({a, b} : Finset (Finset Space3 ⊕ Fin 3))) =
        segment ℝ (P a s) (P b s) := fun a b s => by
    rw [Finset.coe_pair, image_pair, convexHull_pair]
  -- slices on the frontier
  have hexit {z : ℂ} {s : ℝ} :=
    exists_exit_of_mem_sliceSet hR hv h3 hheight hU (z := z) (s := s)
  have hcorner : ∀ {k s}, s ∈ Icc (v 2 - η) (v 2 + η) → P (Sum.inr k) s ∉ sliceSet S s := by
    intro k s hs hz
    have hk : Sum.inr k ∈ sideLabels T c v k := inr_mem_sideLabels.2 (.inr rfl)
    obtain ⟨t, ht, hvt, hct, -, he⟩ :=
      hexit hs hz (side_bounds hR hv h3 hheight hk hs).1
    exact absurd (eq_of_gapPos_eq_side hR hv h3 hheight hk
      (exit_mem_sideLabels ht hvt hct) hs he) (by simp)
  -- an end of an interval outside the slice is a corner
  have hend : ∀ {i a b x s}, IsNext T c ρ v i a b → x ∈ ({a, b} : Finset _) →
      s ∈ Icc (v 2 - η) (v 2 + η) → P x s ∉ sliceSet S s → ∃ k, x = Sum.inr k := by
    intro i a b x s hn hx hs hns
    rcases x with t | k
    · exfalso
      have hx' : Sum.inl t ∈ sideLabels T c v i := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with e | e <;> rw [e]
        exacts [hn.1, hn.2.1]
      obtain ⟨ht, hvt, hct, -⟩ := inl_mem_sideLabels.1 hx'
      obtain ⟨-, -, -, -, r₀, r₁, hr₀, hr₁, -, hsl, -⟩ :=
        exists_middle_param hR hv ht (h3 t ht) (hinj ht) hvt hct hs
      refine hns ((mem_sliceSet_biUnion hU).2 ⟨t, ht, ?_⟩)
      rw [hsl, hP]
      exact ⟨0, ⟨hr₀.le, hr₁.le⟩, by simp [gapPos_exit h3 ht]⟩
    · exact ⟨k, rfl⟩
  -- the colours at the top
  have hcolour {i : Fin 3} {a b : Finset Space3 ⊕ Fin 3} {z : ℂ} :=
    mem_iff_midpoint_of_mem_segment hR hv h3 hheight hU hC (i := i) (a := a) (b := b) (z := z)
  have hchange {t : Finset Space3} {a b : Finset Space3 ⊕ Fin 3} :=
    midpoint_mem_iff_notMem_of_exit hR hv h3 hheight hU hC hflip (t := t) (a := a) (b := b)
  -- membership
  set U := fun s => ⋃ e ∈ Z, convexHull ℝ ((fun a => gapPos c ρ v a s) '' ↑e) with hUdef
  have hmemU : ∀ {z s}, s ∈ Icc (v 2 - η) (v 2 + η) → (z ∈ U s ↔
      (z ∈ sliceSet S s ∧ z ∉ interior (window c ρ v)) ∨
        ∃ i a b, IsNext T c ρ v i a b ∧ M a b ∈ C ∧ z ∈ segment ℝ (P a s) (P b s)) := by
    intro z s hs
    simp only [hUdef, mem_iUnion₂]
    constructor
    · rintro ⟨e, he, hz⟩
      rcases hmemZ.1 he with ⟨t, ht, hct, rfl⟩ | ⟨i, a, b, hn, hm, rfl⟩
      · have := (convexHull_outEdge hR hv h3 hheight ht hct hs).1 hz
        exact .inl ⟨(mem_sliceSet_biUnion hU).2 ⟨t, ht, this.1⟩, this.2⟩
      · exact .inr ⟨i, a, b, hn, hm, hpair a b s ▸ hz⟩
    · rintro (⟨hz, hzi⟩ | ⟨i, a, b, hn, hm, hz⟩)
      · obtain ⟨t, ht, hzt⟩ := (mem_sliceSet_biUnion hU).1 hz
        have hct := crosses_of_mem_slice_of_notMem hR hv h3 hheight ht hs hzt hzi
        exact ⟨_, hmemZ.2 (.inl ⟨t, ht, hct, rfl⟩),
          (convexHull_outEdge hR hv h3 hheight ht hct hs).2 ⟨hzt, hzi⟩⟩
      · exact ⟨_, hmemZ.2 (.inr ⟨i, a, b, hn, hm, rfl⟩), (hpair a b s).symm ▸ hz⟩
  -- the labels
  have hlabels : ∀ {a}, a ∈ vertices Z →
      (∃ e, ∃ t ∈ T, a = Sum.inl e ∧ e ⊆ t ∧ e.card = 2 ∧ Crosses (v 2) e) ∨
        ∃ i, a ∈ sideLabels T c v i := by
    intro a ha
    obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.1 ha
    simp only [id] at hae
    rcases hmemZ.1 he with ⟨t, ht, hct, rfl⟩ | ⟨i, x, y, hn, -, rfl⟩
    · rcases a with f | k
      · rcases inl_mem_outEdge.1 hae with h | ⟨hvt, rfl⟩
        · exact .inl ⟨f, t, ht, rfl, mem_crossEdges.1 h⟩
        · exact .inr ⟨_, exit_mem_sideLabels ht hvt hct⟩
      · exact absurd hae (inr_notMem_outEdge k)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hae
      rcases hae with rfl | rfl
      exacts [.inr ⟨i, hn.1⟩, .inr ⟨i, hn.2.1⟩]
  have hedgeW : ∀ {e t s}, t ∈ T → e ⊆ t → e.card = 2 → Crosses (v 2) e →
      s ∈ Icc (v 2 - η) (v 2 + η) → P (Sum.inl e) s ∉ window c ρ v := by
    intro e t s ht he he2 hec hs
    have := labelPos_notMem_window hR hv h3 hheight ht he he2 hec hs
    simpa [hP, gapPos, he2] using this
  have hsideW : ∀ {i a s}, a ∈ sideLabels T c v i → s ∈ Icc (v 2 - η) (v 2 + η) →
      P a s ∈ window c ρ v := fun ha hs =>
    (isCompact_window hR.ne_zero).isClosed.frontier_subset (side_bounds hR hv h3 hheight ha hs).1
  -- no pair of an edge is a cut
  have hnotside : ∀ {e : Finset Space3} {i}, e.card = 2 → Sum.inl e ∉ sideLabels T c v i := by
    intro e i he h
    have := h3 e (inl_mem_sideLabels.1 h).1
    omega
  refine ⟨Z, U, fun s => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the number of edges
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ((T.filter (Crosses (v 2))).image (outEdge v)).card ≤ T.card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h2 : (Finset.univ.biUnion (rimEdges T c ρ v C σ)).card ≤ T.card + 6 :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ =>
        card_rimEdges_le hR hv h3 hheight C i).trans sum_card_sideLabels)
    omega
  · intro e he
    rcases hmemZ.1 he with ⟨t, ht, hct, rfl⟩ | ⟨i, a, b, hn, -, rfl⟩
    · exact card_outEdge (h3 t ht) (hinj ht) hv hheight ht hct
    · exact Finset.card_pair fun e => hn.2.2.1.ne (by rw [e])
  · -- two edges at each vertex
    intro a ha
    rcases hlabels ha with ⟨e, t, ht, rfl, het, he2, hec⟩ | ⟨i, hai⟩
    · have hdeg : degree T e = 2 :=
        degree_eq_two_of_closed hS hb (mem_edges.2 ⟨he2, t, ht, het⟩)
      have : Z.filter (Sum.inl e ∈ ·) = (T.filter (e ⊆ ·)).image (outEdge v) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hf, hef⟩
          rcases hmemZ.1 hf with ⟨u, hu, -, rfl⟩ | ⟨j, x, y, hn, -, rfl⟩
          · rcases inl_mem_outEdge.1 hef with h | ⟨-, rfl⟩
            · exact ⟨u, ⟨hu, (mem_crossEdges.1 h).1⟩, rfl⟩
            · exact ⟨e, ⟨hu, Finset.Subset.rfl⟩, rfl⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hef
            rcases hef with h | h
            · exact absurd (h ▸ hn.1) (hnotside he2)
            · exact absurd (h ▸ hn.2.1) (hnotside he2)
        · rintro ⟨u, ⟨hu, heu⟩, rfl⟩
          exact ⟨hmemZ.2 (.inl ⟨u, hu, hec.mono heu, rfl⟩),
            inl_mem_outEdge.2 (.inl (mem_crossEdges.2 ⟨heu, he2, hec⟩))⟩
      rw [this, Finset.card_image_of_injOn]
      · exact hdeg
      · intro u hu u' hu' h
        simp only [Finset.coe_filter, mem_ofPred_eq] at hu hu'
        exact outEdge_inj h3 hv hheight hu.1 hu'.1 (hec.mono hu.2) h
    · rcases a with t | k
      · -- an exit
        obtain ⟨ht, hvt, hct, rfl⟩ := inl_mem_sideLabels.1 hai
        obtain ⟨x, hx, hxu⟩ := exists_isNext_left hR hv h3 hheight hai (by simp)
        obtain ⟨y, hy, hyu⟩ := exists_isNext_right hR hv h3 hheight hai (by simp)
        have hxy := hchange ht hvt hct hx hy
        set p : Finset (Finset Space3 ⊕ Fin 3) :=
          if M x (Sum.inl t) ∈ C then {x, Sum.inl t} else {Sum.inl t, y} with hp
        have : Z.filter (Sum.inl t ∈ ·) = {outEdge v t, p} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hf, htf⟩
            rcases hmemZ.1 hf with ⟨u, hu, -, rfl⟩ | ⟨j, a, b, hn, hm, rfl⟩
            · left
              rcases inl_mem_outEdge.1 htf with h | ⟨-, rfl⟩
              · have := (mem_crossEdges.1 h).2.1
                rw [h3 t ht] at this
                omega
              · rfl
            · right
              simp only [Finset.mem_insert, Finset.mem_singleton] at htf
              rcases htf with rfl | rfl
              · obtain rfl := (inl_mem_sideLabels.1 hn.1).2.2.2
                obtain rfl := hyu b hn
                rw [hp, if_neg (fun h => hxy.1 h hm)]
              · obtain rfl := (inl_mem_sideLabels.1 hn.2.1).2.2.2
                obtain rfl := hxu a hn
                rw [hp, if_pos hm]
          · rintro (rfl | rfl)
            · exact ⟨hmemZ.2 (.inl ⟨t, ht, hct, rfl⟩), inl_mem_outEdge.2 (.inr ⟨hvt, rfl⟩)⟩
            · rw [hp]
              split_ifs with h
              · exact ⟨hmemZ.2 (.inr ⟨_, _, _, hx, h, rfl⟩), by simp⟩
              · exact ⟨hmemZ.2 (.inr ⟨_, _, _, hy, by tauto, rfl⟩), by simp⟩
        rw [this, Finset.card_pair]
        intro h
        have hmem : Sum.inl (t.erase v) ∈ p := by
          rw [← h, outEdge_of_mem (h3 t ht) (hinj ht) hvt hct]
          simp
        have he2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, h3 t ht]
        rw [hp] at hmem
        split_ifs at hmem <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;>
          rcases hmem with e | e
        exacts [hnotside he2 (e ▸ hx.1), hnotside he2 (e ▸ hai),
          hnotside he2 (e ▸ hai), hnotside he2 (e ▸ hy.2.1)]
      · -- a corner
        have hk : Sum.inr k ∈ sideLabels T c v k := inr_mem_sideLabels.2 (.inr rfl)
        have hk' : Sum.inr k ∈ sideLabels T c v (k + 1) :=
          inr_mem_sideLabels.2 (.inl (by fin_cases k <;> decide))
        obtain ⟨x, hx, hxu⟩ := exists_isNext_left hR hv h3 hheight hk
          (by simp only [ne_eq, Sum.inr.injEq]; fin_cases k <;> decide)
        obtain ⟨y, hy, hyu⟩ := exists_isNext_right hR hv h3 hheight hk'
          (by simp only [ne_eq, Sum.inr.injEq]; fin_cases k <;> decide)
        have hsame : M x (Sum.inr k) ∈ C ↔ M (Sum.inr k) y ∈ C :=
          (hcolour hx (right_mem_segment ℝ _ _) (hcorner hσ)).symm.trans
            (hcolour hy (left_mem_segment ℝ _ _) (hcorner hσ))
        have honly : ∀ {j a b}, IsNext T c ρ v j a b → Sum.inr k ∈ ({a, b} : Finset _) →
            j = k ∧ a = x ∧ b = Sum.inr k ∨ j = k + 1 ∧ a = Sum.inr k ∧ b = y := by
          intro j a b hn hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · rcases inr_mem_sideLabels.1 hn.1 with rfl | rfl
            · have : j = j + 2 + 1 := by fin_cases j <;> decide
              have hn' : IsNext T c ρ v (j + 2 + 1) (Sum.inr (j + 2)) b := by rwa [← this]
              exact .inr ⟨this, rfl, hyu b hn'⟩
            · exact absurd hn (not_isNext_corner hR hv h3 hheight).1
          · rcases inr_mem_sideLabels.1 hn.2.1 with rfl | rfl
            · exact absurd hn (not_isNext_corner hR hv h3 hheight).2
            · exact .inl ⟨rfl, hxu a hn, rfl⟩
        obtain ⟨f, hf, hkf⟩ := Finset.mem_biUnion.1 ha
        simp only [id] at hkf
        have hcol : M x (Sum.inr k) ∈ C := by
          rcases hmemZ.1 hf with ⟨u, -, -, rfl⟩ | ⟨j, a, b, hn, hm, rfl⟩
          · exact absurd hkf (inr_notMem_outEdge k)
          · rcases honly hn hkf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
            exacts [hm, hsame.2 hm]
        have : Z.filter (Sum.inr k ∈ ·) = {{x, Sum.inr k}, {Sum.inr k, y}} := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hg, hkg⟩
            rcases hmemZ.1 hg with ⟨u, -, -, rfl⟩ | ⟨j, a, b, hn, -, rfl⟩
            · exact absurd hkg (inr_notMem_outEdge k)
            · rcases honly hn hkg with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
              exacts [.inl rfl, .inr rfl]
          · rintro (rfl | rfl)
            · exact ⟨hmemZ.2 (.inr ⟨_, _, _, hx, hcol, rfl⟩), by simp⟩
            · exact ⟨hmemZ.2 (.inr ⟨_, _, _, hy, hsame.1 hcol, rfl⟩), by simp⟩
        rw [this, Finset.card_pair]
        intro h
        have hmem : x ∈ ({Sum.inr k, y} : Finset (Finset Space3 ⊕ Fin 3)) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hxk : x ≠ Sum.inr k := fun e => hx.2.2.1.ne (by rw [e])
        rcases hmem with e | e
        · exact hxk e
        · exact hxk (eq_inr_of_mem_two_sides hx.1 (e ▸ hy.2.1))
  · -- directions
    intro a b hab
    have hdir : ∀ {p q : Finset Space3 ⊕ Fin 3} {d : ℂ},
        ({a, b} : Finset (Finset Space3 ⊕ Fin 3)) = {p, q} →
        (∀ s, ∃ r : ℝ, gapPos c ρ v p s - gapPos c ρ v q s = r • d) →
        ∃ d : ℂ, ∀ s, ∃ r : ℝ, gapPos c ρ v b s - gapPos c ρ v a s = r • d := by
      intro p q d he h
      refine ⟨d, fun s => ?_⟩
      obtain ⟨r, hr⟩ := h s
      have h' : ({a, b} : Set (Finset Space3 ⊕ Fin 3)) = {p, q} := by
        simpa using congrArg (fun e : Finset _ => (e : Set (Finset Space3 ⊕ Fin 3))) he
      rcases pair_eq_pair_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨-r, by rw [neg_smul, ← hr, neg_sub]⟩
      · exact ⟨r, hr⟩
    rcases hmemZ.1 hab with ⟨t, ht, hct, he⟩ | ⟨i, x, y, hn, -, he⟩
    · by_cases hvt : v ∈ t
      · obtain ⟨_, _, -, -, -, hm, -, -, -, hlab⟩ := exists_middle (h3 t ht) (hinj ht) hvt hct
        refine hdir (he.trans (outEdge_of_mem (h3 t ht) (hinj ht) hvt hct))
          (d := exitDir t) fun s => ?_
        have he2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, h3 t ht]
        refine ⟨(ρ - windowForm c (exitSide c t) (labelPos t s - planeProj (middle t))) /
          windowForm c (exitSide c t) (exitDir t), ?_⟩
        rw [gapPos_exit h3 ht, exitPos_apply]
        simp [gapPos, he2, hlab]
      · obtain ⟨l, m, h', rfl, h₁, h₂⟩ := exists_sorted (h3 t ht) (hinj ht)
        have hm : m 2 ≠ v 2 := fun e => hvt <| by
          rw [← hheight (subset_vertices ht (by simp)) hv e]
          simp
        have hl : l 2 < v 2 ∧ v 2 < h' 2 := by
          obtain ⟨⟨x, hx, hxs⟩, y, hy, hys⟩ := hct
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          constructor
          · rcases hx with rfl | rfl | rfl <;> linarith
          · rcases hy with rfl | rfl | rfl <;> linarith
        rw [outEdge_of_notMem hvt] at he
        have hlm : l ≠ m := fun e => by simp [e] at h₁
        have hmh : m ≠ h' := fun e => by simp [e] at h₂
        have hlh : l ≠ h' := fun e => by rw [e] at h₁; linarith
        rcases lt_or_gt_of_ne hm with hm | hm
        · rw [(crossEdges_eq h₁ h₂).2 ⟨hm, hl.2⟩, Finset.image_insert, Finset.image_singleton] at he
          refine hdir he (d := linePos l h' (m 2) - planeProj m) fun s => ?_
          simp only [gapPos, Sum.elim_inl, Finset.card_pair hlh, Finset.card_pair hmh,
            (by norm_num : ¬ (2 : ℕ) = 3), if_false, labelPos_pair (h₁.trans h₂), labelPos_pair h₂]
          exact ⟨_, linePos_sub_upper h₂ (h₁.trans h₂) s⟩
        · rw [(crossEdges_eq h₁ h₂).1 ⟨hl.1, hm⟩, Finset.image_insert, Finset.image_singleton] at he
          refine hdir he (d := linePos l h' (m 2) - planeProj m) fun s => ?_
          simp only [gapPos, Sum.elim_inl, Finset.card_pair hlh, Finset.card_pair hlm,
            (by norm_num : ¬ (2 : ℕ) = 3), if_false, labelPos_pair (h₁.trans h₂), labelPos_pair h₁]
          exact ⟨_, linePos_sub_lower h₁ s⟩
    · refine hdir he (d := windowCorner c ρ v i - windowCorner c ρ v (i + 2)) fun s => ?_
      refine exists_smul_side hR ?_
      have h1 := windowForm_side hR hv h3 hheight hn.1 s
      have h2 := windowForm_side hR hv h3 hheight hn.2.1 s
      simp only [map_sub] at h1 h2 ⊢
      linarith
  · -- the places differ
    intro s hs a ha b hb hab
    rcases hlabels ha with ⟨e, t, ht, rfl, het, he2, hec⟩ | ⟨i, hai⟩ <;>
      rcases hlabels hb with ⟨f, u, hu, rfl, hfu, hf2, hfc⟩ | ⟨j, hbj⟩
    · have hsub := subset_vertices ht
      have hsub' := subset_vertices hu
      refine congrArg Sum.inl (eq_of_labelPos_eq hind hint ht hu het hfu he2 hf2
        ((hR.crosses_iff hv (het.trans hsub) (notMem_of_crosses he2 hec) hs).2 hec)
        ((hR.crosses_iff hv (hfu.trans hsub') (notMem_of_crosses hf2 hfc) hs).2 hfc) ?_)
      simpa [gapPos, he2, hf2] using hab
    · exact absurd (hsideW hbj hs) (fun h => hedgeW ht het he2 hec hs
        ((show P (Sum.inl e) s = P b s from hab) ▸ h))
    · exact absurd (hsideW hai hs) (fun h => hedgeW hu hfu hf2 hfc hs
        ((show P a s = P (Sum.inl f) s from hab) ▸ h))
    · exact eq_of_gapPos_eq_side hR hv h3 hheight hai hbj hs hab
  · -- no crossing
    intro s hs e he f hf hne z ⟨hze, hzf⟩
    have mixed : ∀ {t i a b}, t ∈ T → Crosses (v 2) t → IsNext T c ρ v i a b →
        z ∈ convexHull ℝ ((fun x => gapPos c ρ v x s) '' ↑(outEdge v t)) →
        z ∈ segment ℝ (P a s) (P b s) →
        ∃ x ∈ outEdge v t ∩ {a, b}, gapPos c ρ v x s = z := by
      intro t i a b ht hct hn hzt hzr
      obtain ⟨hzt, -⟩ := (convexHull_outEdge hR hv h3 hheight ht hct hs).1 hzt
      obtain ⟨hvt, -, he⟩ := eq_exitPos_of_mem_frontier hR hv h3 hheight ht hs hzt
        (segment_subset_frontier hR hv h3 hheight hn hs hzr)
      exact ⟨Sum.inl t, Finset.mem_inter.2 ⟨inl_mem_outEdge.2 (.inr ⟨hvt, rfl⟩),
        inl_mem_of_exit_mem_segment hR hv h3 hheight hn ht hvt hct hs (he ▸ hzr)⟩,
        by rw [gapPos_exit h3 ht, he]⟩
    rcases hmemZ.1 he with ⟨t, ht, hct, rfl⟩ | ⟨i, a, b, hn, -, rfl⟩ <;>
      rcases hmemZ.1 hf with ⟨u, hu, hcu, rfl⟩ | ⟨j, a', b', hn', -, rfl⟩
    · obtain ⟨hzt, hzi⟩ := (convexHull_outEdge hR hv h3 hheight ht hct hs).1 hze
      obtain ⟨x, hx, e⟩ := exists_common_end hR hv hint h3 hheight ht hu (fun h => hne (h ▸ rfl))
        hs hzt ((convexHull_outEdge hR hv h3 hheight hu hcu hs).1 hzf).1 hzi
      exact ⟨x, Finset.mem_coe.2 hx, e⟩
    · obtain ⟨x, hx, e⟩ := mixed ht hct hn' hze (hpair a' b' s ▸ hzf)
      exact ⟨x, Finset.mem_coe.2 hx, e⟩
    · obtain ⟨x, hx, e⟩ := mixed hu hcu hn hzf (hpair a b s ▸ hze)
      exact ⟨x, Finset.mem_coe.2 (Finset.mem_inter.2 (Finset.mem_inter.1 hx).symm), e⟩
    · obtain ⟨x, hx, e⟩ := exists_common_cut hR hv h3 hheight hn hn' hne hs (hpair a b s ▸ hze)
        (hpair a' b' s ▸ hzf)
      exact ⟨x, Finset.mem_coe.2 hx, e⟩
  · -- outside the window
    intro s hs z hz
    rw [hmemU hs]
    refine ⟨?_, fun h => .inl ⟨h, fun hi => hz (interior_subset hi)⟩⟩
    rintro (h | ⟨i, a, b, hn, -, h⟩)
    · exact h.1
    · exact absurd ((isCompact_window hR.ne_zero).isClosed.frontier_subset
        (segment_subset_frontier hR hv h3 hheight hn hs h)) hz
  · intro s hs
    rw [Set.disjoint_left]
    intro z hz hzi
    rcases (hmemU hs).1 hz with h | ⟨i, a, b, hn, -, h⟩
    · exact h.2 hzi
    · exact (segment_subset_frontier hR hv h3 hheight hn hs h).2 hzi
  · -- exits are on the closure of the rest of the frontier
    rintro s hs z ⟨hzs, hzf⟩
    refine ⟨(hmemU hs).2 (.inl ⟨hzs, hzf.2⟩), ?_⟩
    obtain ⟨t, ht, hvt, hct, -, hzP⟩ := hexit hs hzs hzf
    have hai := exit_mem_sideLabels (c := c) ht hvt hct
    obtain ⟨x, hx, -⟩ := exists_isNext_left hR hv h3 hheight hai (by simp)
    obtain ⟨y, hy, -⟩ := exists_isNext_right hR hv h3 hheight hai (by simp)
    have hxy := hchange ht hvt hct hx hy
    obtain ⟨a, b, hn, hab, hzseg⟩ : ∃ a b, IsNext T c ρ v (exitSide c t) a b ∧ M a b ∉ C ∧
        z ∈ segment ℝ (P a s) (P b s) := by
      by_cases h : M x (Sum.inl t) ∈ C
      · exact ⟨_, _, hy, hxy.1 h, hzP ▸ left_mem_segment ℝ _ _⟩
      · exact ⟨_, _, hx, h, hzP ▸ right_mem_segment ℝ _ _⟩
    rw [← closure_openSegment] at hzseg
    refine closure_mono (fun w hw => ?_) hzseg
    have hwf := segment_subset_frontier hR hv h3 hheight hn hs (openSegment_subset_segment ℝ _ _ hw)
    obtain ⟨hwa, hwb⟩ := ne_of_mem_openSegment_side hR hv h3 hheight hn hs hw
    have hno : ∀ {x}, x ∈ ({a, b} : Finset (Finset Space3 ⊕ Fin 3)) →
        P x s ≠ w := by
      intro x hx e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [hwa e.symm, hwb e.symm]
    refine ⟨hwf, fun hwU => ?_⟩
    rcases (hmemU hs).1 hwU with h | ⟨j, a', b', hn', hm, h⟩
    · obtain ⟨u, hu, hvu, hcu, he, he'⟩ := hexit hs h.1 hwf
      exact hno (inl_mem_of_exit_mem_segment hR hv h3 hheight hn hu hvu hcu hs
        (he ▸ openSegment_subset_segment ℝ _ _ hw)) he'.symm
    · by_cases heq : ({a, b} : Finset (Finset Space3 ⊕ Fin 3)) = {a', b'}
      · exact hab ((show M a b = M a' b' from midpoint_eq_of_pair_eq (P · σ) heq).symm ▸ hm)
      · obtain ⟨x, hx, e⟩ := exists_common_cut hR hv h3 hheight hn hn' heq hs
          (openSegment_subset_segment ℝ _ _ hw) h
        exact hno (Finset.mem_inter.1 hx).1 e
  · -- the colour at the top
    intro z hzf hzs
    rw [hmemU hσ]
    constructor
    · rintro (h | ⟨i, a, b, hn, hm, h⟩)
      exacts [absurd h.1 hzs, (hcolour hn h hzs).2 hm]
    · intro hzC
      obtain ⟨i, a, b, hn, h⟩ := exists_isNext_of_mem_frontier hR hv h3 hheight hσ hzf
      exact .inr ⟨i, a, b, hn, (hcolour hn h hzs).1 hzC, h⟩
  · -- the rim part is relatively open
    intro s hs z hzf hzU hzs
    obtain ⟨i₀, a₀, b₀, hn₀, hm₀, hz₀⟩ := ((hmemU hs).1 hzU).resolve_left fun h => hzs h.1
    have hev : ∀ᶠ q in 𝓝 (s, z), ∀ i : Fin 3, ∀ a ∈ sideLabels T c v i,
        ∀ b ∈ sideLabels T c v i, IsNext T c ρ v i a b → M a b ∉ C →
          ¬ (windowForm c i (q.2 - planeProj v) = ρ ∧
            sideKey c ρ v i a q.1 ≤ windowForm c (i + 1) (q.2 - planeProj v) ∧
            windowForm c (i + 1) (q.2 - planeProj v) ≤ sideKey c ρ v i b q.1) := by
      refine eventually_all.2 fun i => (eventually_all_finset _).2 fun a _ =>
        (eventually_all_finset _).2 fun b _ => ?_
      by_cases hn : IsNext T c ρ v i a b ∧ M a b ∉ C
      swap
      · exact Eventually.of_forall fun q h1 h2 => absurd ⟨h1, h2⟩ hn
      have hcont : ∀ x, Continuous fun q : ℝ × ℂ => sideKey c ρ v i x q.1 := fun x => by
        have := (gapPos c ρ v x).continuous_of_finiteDimensional
        simp only [sideKey]
        fun_prop
      have hcl : IsClosed {q : ℝ × ℂ | windowForm c i (q.2 - planeProj v) = ρ ∧
          sideKey c ρ v i a q.1 ≤ windowForm c (i + 1) (q.2 - planeProj v) ∧
          windowForm c (i + 1) (q.2 - planeProj v) ≤ sideKey c ρ v i b q.1} :=
        (isClosed_eq (by fun_prop) continuous_const).inter
          ((isClosed_le (hcont a) (by fun_prop)).inter (isClosed_le (by fun_prop) (hcont b)))
      refine Eventually.mono (hcl.isOpen_compl.mem_nhds fun hq => ?_) fun q hq _ _ => hq
      have hz := (mem_segment_side hR hv h3 hheight hn.1.1 hn.1.2.1 hn.1.2.2.1 hs).2 hq
      by_cases heq : ({a₀, b₀} : Finset (Finset Space3 ⊕ Fin 3)) = {a, b}
      · exact hn.2 ((show M a₀ b₀ = M a b from midpoint_eq_of_pair_eq (P · σ) heq) ▸ hm₀)
      · obtain ⟨x, hx, e⟩ := exists_common_cut hR hv h3 hheight hn₀ hn.1 heq hs hz₀ hz
        rw [Finset.mem_inter] at hx
        obtain ⟨k, rfl⟩ := hend hn₀ hx.1 hs fun h => hzs (e ▸ (show gapPos c ρ v x s ∈ _ from h))
        have hkey : ∀ {j a' b'}, IsNext T c ρ v j a' b' →
            Sum.inr k ∈ ({a', b'} : Finset (Finset Space3 ⊕ Fin 3)) →
            (P (Sum.inr k) σ ∈ C ↔ M a' b' ∈ C) := by
          intro j a' b' hn' hk
          refine hcolour hn' ?_ (hcorner hσ)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with e | e <;> rw [e]
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
        exact hn.2 ((hkey hn.1 hx.2).1 ((hkey hn₀ hx.1).2 hm₀))
    filter_upwards [hev] with q hq hq1 hq2
    obtain ⟨i, a, b, hn, h⟩ := exists_isNext_of_mem_frontier hR hv h3 hheight hq1 hq2
    refine (hmemU hq1).2 (.inr ⟨i, a, b, hn, not_not.1 fun hm => ?_, h⟩)
    exact hq i a hn.1 b hn.2.1 hn hm
      ((mem_segment_side hR hv h3 hheight hn.1 hn.2.1 hn.2.2.1 hq1).1 h)

end LowDimensionalTopology.Tower

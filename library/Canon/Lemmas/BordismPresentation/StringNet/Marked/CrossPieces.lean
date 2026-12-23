import Canon.Lemmas.BordismPresentation.StringNet.Marked.BoxLegs
import Canon.Lemmas.BordismPresentation.StringNet.Marked.BoxLoop

/-!
# The crossing of a loop round a marked point

In the bent coordinates of a disc round a marked point, the part of a small loop near its crossing
with the edge from the marked point has the half-braiding as value.

## Main results

* `BordismPresentation.StringNets.IsCrossLoop.hasValue_lower`: a level piece.
* `BordismPresentation.StringNets.IsCrossLoop.hasValue_middle`: an upright piece.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- Combinations on a vertical line. -/
theorem vertical_combination (c a b t : ℝ) :
    (⟨c, (1 - t) * a + t * b⟩ : ℂ) = ((1 - t : ℝ) : ℂ) * ⟨c, a⟩ + (t : ℂ) * ⟨c, b⟩ := by
  apply Complex.ext <;> simp
  ring

/-- Combinations on a horizontal line. -/
theorem horizontal_combination (c a b t : ℝ) :
    (⟨(1 - t) * a + t * b, c⟩ : ℂ) = ((1 - t : ℝ) : ℂ) * ⟨a, c⟩ + (t : ℂ) * ⟨b, c⟩ := by
  apply Complex.ext <;> simp
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h g : ℂ → S} {r : ℝ} {y : Center C} {A : C} {α β : ℝ}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {G L : ColouredGraph C σ U} {a₁ a₂ b : ℝ}

/-- **The value of the crossing of a loop** in a piece with four legs. -/
theorem IsCrossLoop.hasValue_crossing (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : 0 < β) (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (h₁ : a₁ < 1 / 2) (h₂ : 1 / 2 < a₂)
    (hb : 1 / 2 + β < b) (hb' : b ≤ 1) {z z' : ℂ}
    (hV : ∀ z ∈ Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b, bentDisc g z ∈ range L.vertex →
      z = ⟨1 / 2, 1 / 2 + β⟩)
    (H : HasLegs L.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b)
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨z, (A, false)⟩, ⟨⟨1 / 2, b⟩, (y.1, true)⟩,
        ⟨z', (A, true)⟩]) :
    HasValue L.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b)
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨z, (A, false)⟩, ⟨⟨1 / 2, b⟩, (y.1, true)⟩,
        ⟨z', (A, true)⟩] (letterCrossing y (A, false)) := by
  have hmem : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → g ⟨1 / 2, c⟩ ∈
      bentDisc g '' (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b) → 1 / 2 + β / 2 ≤ c := fun {c} hc hw => by
    have := (mem_bentDisc_iff hd ha₁ ha₂ (by linarith) hb' (w := ⟨1 / 2, c⟩)
      ⟨by norm_num, hc⟩).1 hw
    simpa using this.2.1
  obtain ⟨E, hE, -, himg, hdE⟩ := exists_bentChart hd (P := ∅) (by simp) (h₁.trans h₂)
    (show 1 / 2 + β / 2 < b by linarith) ha₁ ha₂ (by linarith) hb'
  obtain ⟨_, q, e, l, e', -, hq, -, -, hhe, hon, he, hc⟩ := hL.exists_loop
  rw [hg, Function.comp_apply, boxMap_rim_top] at hq
  rw [← hc]
  refine H.hasValue_vertex_image hE hdE himg ⟨⟨1 / 2, 1 / 2 + β⟩, ⟨⟨h₁.le, h₂.le⟩, by linarith,
    by linarith⟩, by simp [hq, bentDisc]⟩ (fun w ⟨z, hz, hzw⟩ => L.vertex_injective ?_)
    ⟨false, fun i hi => ?_⟩ he (s := [false, false, true, true]) rfl (by decide)
  · rw [← hzw, hV z hz ⟨w, hzw.symm⟩, hq]
    simp [bentDisc]
  · rw [hhe] at hi
    simp only [List.mem_cons, Prod.mk.injEq, Bool.false_eq_true, and_true, and_false,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine ⟨0, by norm_num, .inl fun hw => ?_⟩
      rw [(hon 0 (by norm_num)).1, AffineMap.lineMap_apply_zero, hg, Function.comp_apply,
        boxMap_squareCentre] at hw
      linarith [hmem (by norm_num) hw]
    · refine ⟨1 / 2, by norm_num, .inl fun hw => ?_⟩
      have h2 : Int.fract (5 / 8 + 1 / 2 : ℝ) = 1 / 8 := by
        rw [Int.fract_eq_iff]
        exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
      have h3 : boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β) (rim (1 / 8)) =
          ⟨1 / 2, 1 / 2 - β⟩ := by
        rw [(rim_quarters _).1 (by norm_num), boxMap_apply]
        apply Complex.ext <;> simp
        ring
      rw [(hon (1 / 2) (by norm_num)).2, h2, hg, Function.comp_apply, h3] at hw
      linarith [hmem ⟨by linarith, by linarith⟩ hw]

omit [T2Space S] in
/-- The vertices of a graph with a loop near the crossing. -/
theorem IsCrossLoop.eq_of_mem_vertex (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : β ∈ Ioc (0 : ℝ) (1 / 2)) (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (hb : b ≤ 1)
    (hG : ∀ z ∈ Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b, bentDisc g z ∉ range G.vertex) :
    ∀ z ∈ Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b, bentDisc g z ∈ range L.vertex →
      z = ⟨1 / 2, 1 / 2 + β⟩ := fun z hz hv => by
  have hw := bend_mem_unitSquare ha₁ ha₂ (by linarith [hβ.1]) hb hz
  have key : ∀ c, (⟨z.re, z.im - |z.re - 1 / 2|⟩ : ℂ) = ⟨1 / 2, c⟩ → z = ⟨1 / 2, c⟩ :=
    fun c h => by
      have h4 : z.re = 1 / 2 := congrArg Complex.re h
      have h5 : z.im - |z.re - 1 / 2| = c := congrArg Complex.im h
      exact Complex.ext h4 (by rwa [h4, sub_self, abs_zero, sub_zero] at h5)
  rcases hL.mem_vertex hd hg (Ioc_subset_Icc_self hβ) hw hv with h4 | h4 | h4
  · have : 1 / 2 + β / 2 ≤ z.im := hz.2.1
    rw [key _ h4] at this
    simp only at this
    linarith [hβ.1]
  · exact key _ h4
  · exact absurd h4 (hG z hz)

/-- **The legs near the crossing of a loop**, when those of the loop are known. -/
theorem IsCrossLoop.hasLegs_crossing (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) (hβ : 0 < β) (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (h₁ : a₁ < 1 / 2)
    (h₂ : 1 / 2 < a₂) (hb : 1 / 2 + β < b) {c : ℝ} (hbc : b < c) (hc : c ≤ 1)
    (hrun : IsRun L.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2, c⟩ y.1)
    (hG : ∀ z ∈ Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b, bentDisc g z ∈ G.support → z.re = 1 / 2)
    (hV : ∀ z ∈ Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b, bentDisc g z ∈ range L.vertex →
      z = ⟨1 / 2, 1 / 2 + β⟩) {z z' : ℂ}
    (hz : z ∈ frontier (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b))
    (hz' : z' ∈ frontier (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b)) (hre : 1 / 2 < z.re)
    (hre' : z'.re < 1 / 2)
    (hat : IsLegAt L.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b) ⟨z, (A, false)⟩)
    (hat' : IsLegAt L.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b) ⟨z', (A, true)⟩)
    (hrim : ∀ w ∈ frontier (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b),
      (⟨w.re, w.im - |w.re - 1 / 2|⟩ : ℂ) ∈ boxRim α β → w = z ∨ w = z') :
    HasLegs L.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b)
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨z, (A, false)⟩, ⟨⟨1 / 2, b⟩, (y.1, true)⟩,
        ⟨z', (A, true)⟩] := by
  have hr : IsRun L.toGraphData g ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, 1 / 2 + β⟩ y.1 :=
    hL.isRun_radius hg (boxMap_squareCentre α β) (boxMap_rim_top α β)
  have hmem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (g ⟨1 / 2, x⟩ ∈
      bentDisc g '' (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) b) ↔ 1 / 2 + β / 2 ≤ x ∧ x ≤ b) :=
    fun {x} hx => by
      rw [mem_bentDisc_iff hd ha₁ ha₂ (by linarith) (hbc.le.trans hc) (w := ⟨1 / 2, x⟩)
        ⟨by norm_num, hx⟩]
      simp [show a₁ ≤ 2⁻¹ by linarith, show 2⁻¹ ≤ a₂ by linarith]
  refine hasLegs_of_isCcwList (m := ⟨1 / 2, 1 / 2 + β⟩) (isPiece_box ha₁ ha₂ (by linarith)
    (hbc.le.trans hc)).convex ?_ ?_ ?_ ?_ ?_ (fun w hw hws => ?_) fun w hw hwv => ?_
  · rw [interior_box]
    exact ⟨⟨h₁, h₂⟩, by simp only; linarith, hb⟩
  · refine IsCcwList.of_pairwise ?_
    simp only [Ccw, CcwVec, cross, List.pairwise_cons, List.forall_mem_cons, Complex.sub_re,
      Complex.sub_im]
    simp
    refine ⟨⟨⟨?_, ?_⟩, .inr (.inr ⟨?_, ?_⟩)⟩, ?_, ?_⟩ <;> nlinarith
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, Complex.mk.injEq,
      List.not_mem_nil, or_false, not_or, not_and]
    refine ⟨⟨?_, fun _ h => ?_, ?_⟩, ⟨?_, ?_⟩, ?_, id, List.nodup_nil⟩
    · rintro rfl
      exact hre.false
    · linarith
    · rintro rfl
      exact hre'.false
    · rintro rfl
      exact hre.false
    · rintro rfl
      exact hre.not_gt hre'
    · rintro rfl
      exact hre'.false
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
    exact ⟨mem_frontier_box ⟨h₁.le, h₂.le⟩ ⟨le_rfl, by simp only; linarith⟩ (by simp), hz,
      mem_frontier_box ⟨h₁.le, h₂.le⟩ ⟨by simp only; linarith, le_rfl⟩ (by simp), hz'⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
    refine ⟨?_, hat, ?_, hat'⟩
    · refine IsRun.isLegAt_line (vertical_combination (1 / 2)) hr (x₀ := 1 / 2 + β / 2)
        ⟨by linarith, by linarith⟩ (by simp [bentDisc]) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 1 / 2 < 1 / 2 + β / 2 by
        linarith) (show 1 / 2 + β / 2 < b by linarith))] with x hx
      rw [hmem ⟨by linarith [hx.1], by linarith [hx.2]⟩, and_iff_left hx.2.le]
      simp
    · refine IsRun.isLegAt_line (vertical_combination (1 / 2)) hrun (x₀ := b)
        ⟨by linarith, hbc⟩ (by simp [bentDisc]) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 1 / 2 + β / 2 < b by
        linarith) hbc), self_mem_nhdsWithin] with x hx hne
      rw [hmem ⟨by linarith [hx.1], by linarith [hx.2]⟩, and_iff_right hx.1.le]
      simpa only [iff_true] using ⟨fun h => h.lt_of_ne hne, le_of_lt⟩
  · obtain ⟨h3, h4, h5⟩ := of_mem_frontier_box hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    have key : w.re = 1 / 2 → (⟨1 / 2, 1 / 2 + β / 2⟩ : ℂ) = w ∨ z = w ∨
        (⟨1 / 2, b⟩ : ℂ) = w ∨ z' = w := fun h => by
      rcases h5 with h5 | h5 | h5 | h5
      · linarith
      · linarith
      · exact .inl (Complex.ext h.symm h5.symm)
      · exact .inr (.inr (.inl (Complex.ext h.symm h5.symm)))
    rcases hL.mem_support hd hg hα ⟨hβ, by linarith⟩ (bend_mem_unitSquare ha₁ ha₂ (by linarith)
      (hbc.le.trans hc) ⟨h3, h4⟩) hws with h6 | h6 | h6
    · exact key h6.1
    · rcases hrim w hw h6 with rfl | rfl
      exacts [.inr (.inl rfl), .inr (.inr (.inr rfl))]
    · exact key (hG w ⟨h3, h4⟩ h6)
  · obtain ⟨h3, h4, h5⟩ := of_mem_frontier_box hw
    obtain rfl := hV w ⟨h3, h4⟩ hwv
    simp only at h5
    rcases h5 with h5 | h5 | h5 | h5 <;> linarith

/-- **The lower part of a loop that a strand passes above** has the half-braiding as value. -/
theorem IsCrossLoop.hasValue_lower (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hrun : IsRun L.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2, 3 / 4⟩ y.1)
    (hG : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (1 / 2 + β / 2) (5 / 8), bentDisc g z ∈ G.support →
      z.re = 1 / 2)
    (hG' : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (1 / 2 + β / 2) (5 / 8), bentDisc g z ∉ range G.vertex) :
    HasValue L.toGraphData (bentDisc g) (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (5 / 8))
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, (A, false)⟩,
        ⟨⟨1 / 2, 5 / 8⟩, (y.1, true)⟩, ⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, (A, true)⟩]
      (letterCrossing y (A, false)) := by
  have hr := (hL.isRun_sides hg).2.2.1
  have hV := hL.eq_of_mem_vertex hd hg ⟨hβ, by linarith⟩ le_rfl le_rfl (by norm_num) hG'
  have h3 : 0 < 3 * β / 2 := by linarith
  have hmem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (g ⟨x, 1 / 2 - β⟩ ∈
      bentDisc g '' (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (5 / 8)) ↔
        3 * β / 2 ≤ |x - 1 / 2| ∧ |x - 1 / 2| ≤ 1 / 8 + β) := fun {x} hx => by
      rw [mem_bentDisc_iff hd le_rfl le_rfl (by linarith) (by norm_num) (w := ⟨x, 1 / 2 - β⟩)
        ⟨hx, by simp only; linarith, by simp only; linarith⟩, and_iff_right hx, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine hL.hasValue_crossing hd hg hβ le_rfl le_rfl (by norm_num) (by norm_num) (by linarith)
    (by norm_num) hV (hL.hasLegs_crossing hd hg ⟨by linarith, by linarith⟩ hβ le_rfl le_rfl
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) hrun hG hV ?_ ?_ ?_ ?_
      ?_ ?_ fun w hw hwr => ?_)
  · exact mem_frontier_box ⟨by simp only; linarith, by simp only; linarith⟩
      ⟨by simp only; linarith, by simp only; linarith⟩ (by simp)
  · exact mem_frontier_box ⟨by simp only; linarith, by simp only; linarith⟩
      ⟨by simp only; linarith, by simp only; linarith⟩ (by simp)
  · simp only
    linarith
  · simp only
    linarith
  · refine IsRun.isLegAt_line (γ := fun x => ⟨x, 1 / 2 - β⟩) (horizontal_combination _) hr
      (x₀ := 1 / 2 + 3 * β / 2) ⟨by linarith, by linarith⟩ (by
        simp only [bentDisc, add_sub_cancel_left, abs_of_pos h3]
        ring_nf) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 1 / 2 < 1 / 2 + 3 * β / 2 by
      linarith) (show 1 / 2 + 3 * β / 2 < 5 / 8 by linarith))] with x hx
    rw [hmem ⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_of_pos (sub_pos.2 hx.1)]
    simp only [Bool.false_eq_true, iff_false, not_lt]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [hx.2]⟩⟩
  · refine IsRun.isLegAt_line (γ := fun x => ⟨x, 1 / 2 - β⟩) (horizontal_combination _) hr
      (x₀ := 1 / 2 - 3 * β / 2) ⟨by linarith, by linarith⟩ (by
        simp only [bentDisc, sub_sub_cancel_left, abs_neg, abs_of_pos h3]
        ring_nf) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 3 / 8 < 1 / 2 - 3 * β / 2 by
      linarith) (show 1 / 2 - 3 * β / 2 < 1 / 2 by linarith)), self_mem_nhdsWithin] with x hx hne
    rw [hmem ⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_of_neg (sub_neg.2 hx.2)]
    simp only [iff_true]
    exact ⟨fun h => lt_of_le_of_ne (by linarith [h.1]) hne, fun h =>
      ⟨by linarith, by linarith [hx.1]⟩⟩
  · obtain ⟨-, -, h6⟩ := of_mem_frontier_box hw
    have h7 : |w.re - 1 / 2| ≤ α := hwr.elim (fun h => h.1.le) fun h => h.2
    have h8 := abs_le.1 h7
    have h9 : w.im = 1 / 2 + β / 2 ∨ w.im = 5 / 8 := by
      rcases h6 with h6 | h6 | h6
      · linarith
      · linarith
      · exact h6
    have h10 : |w.re - 1 / 2| = 3 * β / 2 ∧ w.im = 1 / 2 + β / 2 := by
      have h11 := abs_nonneg (w.re - 1 / 2)
      rcases hwr with ⟨h12, h13⟩ | ⟨h12, -⟩
      · simp only at h12 h13
        have h14 := abs_le.1 h13
        rcases h9 with h9 | h9 <;> linarith
      · rcases abs_eq hβ.le |>.1 h12 with h13 | h13 <;> simp only at h13 <;>
          rcases h9 with h9 | h9 <;> first | linarith | exact ⟨by linarith, h9⟩
    rcases abs_eq h3.le |>.1 h10.1 with h11 | h11
    · exact .inl (Complex.ext (by simp only; linarith) h10.2)
    · exact .inr (Complex.ext (by simp only; linarith) h10.2)

/-- **The middle of the upper side of a loop** has the half-braiding as value. -/
theorem IsCrossLoop.hasValue_middle (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hrun : IsRun L.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2, 1⟩ y.1)
    (hG : ∀ z ∈ Icc (1 / 2 - β / 2) (1 / 2 + β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8),
      bentDisc g z ∈ G.support → z.re = 1 / 2)
    (hG' : ∀ z ∈ Icc (1 / 2 - β / 2) (1 / 2 + β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8),
      bentDisc g z ∉ range G.vertex) :
    HasValue L.toGraphData (bentDisc g)
      (Icc (1 / 2 - β / 2) (1 / 2 + β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨⟨1 / 2 + β / 2, 1 / 2 + 3 * β / 2⟩, (A, false)⟩,
        ⟨⟨1 / 2, 7 / 8⟩, (y.1, true)⟩, ⟨⟨1 / 2 - β / 2, 1 / 2 + 3 * β / 2⟩, (A, true)⟩]
      (letterCrossing y (A, false)) := by
  obtain ⟨hr', -, -, -, hr⟩ := hL.isRun_sides hg
  have ha₁ : 0 ≤ 1 / 2 - β / 2 := by linarith
  have ha₂ : 1 / 2 + β / 2 ≤ 1 := by linarith
  have hV := hL.eq_of_mem_vertex hd hg ⟨hβ, by linarith⟩ ha₁ ha₂ (by norm_num) hG'
  have h3 : 0 < β / 2 := half_pos hβ
  have hmem : ∀ {x : ℝ}, x ∈ Ioo (3 / 8 : ℝ) (5 / 8) → (g ⟨x, 1 / 2 + β⟩ ∈
      bentDisc g '' (Icc (1 / 2 - β / 2) (1 / 2 + β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) ↔
        x ∈ Icc (1 / 2 - β / 2) (1 / 2 + β / 2)) := fun {x} hx => by
      have h4 : |x - 1 / 2| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [mem_bentDisc_iff hd ha₁ ha₂ (by linarith) (by norm_num) (w := ⟨x, 1 / 2 + β⟩)
        ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp only; linarith, by simp only; linarith⟩]
      exact and_iff_left ⟨by linarith [abs_nonneg (x - 1 / 2)], by linarith⟩
  refine hL.hasValue_crossing hd hg hβ ha₁ ha₂ (by linarith) (by linarith) (by linarith)
    (by norm_num) hV (hL.hasLegs_crossing hd hg ⟨by linarith, by linarith⟩ hβ ha₁ ha₂
      (by linarith) (by linarith) (by linarith) (by norm_num) le_rfl hrun hG hV ?_ ?_ ?_ ?_ ?_ ?_
      fun w hw hwr => ?_)
  · exact mem_frontier_box ⟨by simp only; linarith, le_rfl⟩
      ⟨by simp only; linarith, by simp only; linarith⟩ (by simp)
  · exact mem_frontier_box ⟨le_rfl, by simp only; linarith⟩
      ⟨by simp only; linarith, by simp only; linarith⟩ (by simp)
  · simp only
    linarith
  · simp only
    linarith
  · refine IsRun.isLegAt_line_neg (γ := fun x => ⟨x, 1 / 2 + β⟩) (horizontal_combination _) hr
      (x₀ := 1 / 2 + β / 2) ⟨by linarith, by linarith⟩ (by
        simp only [bentDisc, add_sub_cancel_left, abs_of_pos h3]
        ring_nf) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 1 / 2 < 1 / 2 + β / 2 by
      linarith) (show 1 / 2 + β / 2 < 5 / 8 by linarith))] with x hx
    rw [hmem ⟨by linarith [hx.1], hx.2⟩, mem_Icc, and_iff_right (by linarith [hx.1])]
    simp
  · refine IsRun.isLegAt_line_neg (γ := fun x => ⟨x, 1 / 2 + β⟩) (horizontal_combination _) hr'
      (x₀ := 1 / 2 - β / 2) ⟨by linarith, by linarith⟩ (by
        simp only [bentDisc, sub_sub_cancel_left, abs_neg, abs_of_pos h3]
        ring_nf) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 3 / 8 < 1 / 2 - β / 2 by
      linarith) (show 1 / 2 - β / 2 < 1 / 2 by linarith)), self_mem_nhdsWithin] with x hx hne
    rw [hmem ⟨hx.1, by linarith [hx.2]⟩, mem_Icc, and_iff_left (by linarith [hx.2])]
    simpa only [iff_true] using ⟨fun h => h.lt_of_ne' hne, le_of_lt⟩
  · obtain ⟨h4, ⟨h5, -⟩, h6⟩ := of_mem_frontier_box hw
    have h7 : |w.re - 1 / 2| ≤ β / 2 := abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
    have h8 : w.im = 1 / 2 + β + |w.re - 1 / 2| := by
      rcases hwr with ⟨h9, -⟩ | ⟨h9, -⟩
      · simp only at h9
        linarith
      · rcases abs_eq hβ.le |>.1 h9 with h10 | h10 <;> simp only at h10 <;> linarith
    have h9 := abs_nonneg (w.re - 1 / 2)
    rcases h6 with h6 | h6 | h6 | h6
    · refine .inr (Complex.ext h6 ?_)
      rw [h8, h6, sub_sub_cancel_left, abs_neg, abs_of_pos h3]
      ring
    · refine .inl (Complex.ext h6 ?_)
      rw [h8, h6, add_sub_cancel_left, abs_of_pos h3]
      ring
    · linarith
    · linarith

end BordismPresentation.StringNets

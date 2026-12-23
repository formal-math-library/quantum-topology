import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowRight
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossPieces
import Canon.Lemmas.BordismPresentation.StringNet.Marked.RimRun
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SlideSplit

/-!
# A loop round a marked point above a strand

Below a marked point the lower half of a small loop and a strand that passes there are parallel
strands.

## Main result

* `BordismPresentation.StringNets.IsCrossLoop.hasValue_below`: the value below the marked point.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h g : ℂ → S} {r : ℝ} {y : Center C} {A Z : C} {α β : ℝ}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {G L : ColouredGraph C σ U}

/-- **The value of a strand**: the piece has no vertex and the graph leaves it at two points. -/
theorem hasValue_of_isLegAt {Q : Set ℂ} (hd : IsEmbeddedDisc σ univ g) (hQ : IsPiece Q)
    (hi : (interior Q).Nonempty) {p q : ℂ} (hpq : p ≠ q) (hp : p ∈ frontier Q)
    (hq : q ∈ frontier Q) (hlp : IsLegAt L.toGraphData g Q ⟨p, (A, false)⟩)
    (hlq : IsLegAt L.toGraphData g Q ⟨q, (A, true)⟩)
    (hs : ∀ w ∈ frontier Q, g w ∈ L.support → w = p ∨ w = q)
    (hv : ∀ w ∈ Q, g w ∉ range L.vertex) :
    HasValue L.toGraphData g Q [⟨q, (A, true)⟩, ⟨p, (A, false)⟩]
      (linePairing.cup [(A, false)]) := by
  have H : HasLegs L.toGraphData g Q [⟨q, (A, true)⟩, ⟨p, (A, false)⟩] := by
    refine ⟨by simp [hp, hq], by simp [hlp, hlq], by simp [hpq.symm], fun z _ => by
      simp [IsCcwList], fun z hz hzs => ?_, fun z hz v hvz =>
        hv z (hQ.isClosed.frontier_subset hz) ⟨v, hvz⟩⟩
    rcases hs z hz hzs with rfl | rfl <;> simp
  rw [← turnOn_eq_cup]
  exact H.hasValue_strand hd hQ hi (disjoint_left.2 fun _ hv' ⟨z, hz, e⟩ => hv z hz (e ▸ hv'))

/-- **The lower half of a loop and a strand below it** are parallel strands. -/
theorem IsCrossLoop.hasValue_below (hL : IsCrossLoop h (5 / 8) r y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h r = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hrun : IsRun L.toGraphData g ⟨1, 1 / 4⟩ ⟨0, 1 / 4⟩ Z)
    (hs : ∀ w ∈ unitSquare, g w ∈ G.support → w.re = 1 / 2 ∧ 1 / 2 ≤ w.im ∨ w.im = 1 / 4)
    (hv : ∀ w ∈ unitSquare, g w ∈ range G.vertex → w = squareCentre) :
    HasValue L.toGraphData g (lowerBox β) (lowerLegs α β (Z, false) A)
      (linePairing.cup [(Z, false), (A, true)]) := by
  obtain ⟨-, hl, -, hr, -⟩ := hL.isRun_sides hg
  -- the vertices and the points below the marked point
  have hV : ∀ w ∈ unitSquare, w.im < 1 / 2 → g w ∉ range L.vertex := fun w hw him hwv => by
    rcases hL.mem_vertex hd hg ⟨hβ.le, by linarith⟩ hw hwv with rfl | rfl | h
    · simp at him
    · simp only at him
      linarith
    · rw [hv w hw h] at him
      simp at him
  have hS : ∀ w ∈ unitSquare, w.im < 1 / 2 → g w ∈ L.support → w ∈ boxRim α β ∨ w.im = 1 / 4 :=
    fun w hw him hws => by
      rcases hL.mem_support hd hg ⟨by linarith, by linarith⟩ ⟨hβ, by linarith⟩ hw hws with h | h | h
      · exact absurd h.2 him.not_ge
      · exact .inl h
      · exact .inr ((hs w hw h).resolve_left fun h => him.not_ge h.2)
  have h₁ : lowerBox β ∩ lowerSide Complex.I (3 / 8) = Icc 0 1 ×ℂ Icc 0 (3 / 8) := by
    ext w
    simp only [mem_inter_iff, Complex.mem_reProdIm, mem_ofPred_eq, (conj_I_mul w).1, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, by linarith⟩, h3⟩
  have h₂ : lowerBox β ∩ upperSide Complex.I (3 / 8) = Icc 0 1 ×ℂ Icc (3 / 8) (1 / 2 - β / 2) := by
    ext w
    simp only [mem_inter_iff, Complex.mem_reProdIm, mem_ofPred_eq, (conj_I_mul w).1, mem_Icc]
    constructor
    · rintro ⟨⟨h1, -, h2⟩, h3⟩
      exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h3, h2⟩
      exact ⟨⟨h1, by linarith, h2⟩, h3⟩
  refine IsCutLegs.hasValue_nested (a := (Z, false)) (c := (A, true)) (n := Complex.I) (b := 3 / 8)
    ?_ ?_ ?_
  · refine isCutLegs_of_midpoint Complex.I_ne_zero (s := ⟨0, 3 / 8⟩) (t := ⟨1, 3 / 8⟩)
      (by rw [interior_box]; constructor <;> norm_num; linarith)
      (mem_frontier_box (by norm_num) ⟨by norm_num, by simp only; linarith⟩ (by norm_num))
      (mem_frontier_box (by norm_num) ⟨by norm_num, by simp only; linarith⟩ (by norm_num))
      (conj_I_mul _).1 (conj_I_mul _).1
      (by rw [(conj_I_mul _).2, (conj_I_mul _).2]; norm_num) (by simp) ?_ .nil ?_ ?_ ?_ ?_
    · simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true, (conj_I_mul _).1]
      refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> linarith
    · simp [cross]
      norm_num
    · simp [cross]
      linarith
    · simp [cross]
      norm_num
    · simp [cross]
      nlinarith
  · -- the strand
    rw [h₁]
    have hQ := isPiece_box (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 3 / 8) le_rfl le_rfl le_rfl
      (by norm_num)
    have hmem : ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (3 / 8), g w ∈ L.support → w.im = 1 / 4 :=
      fun w hw hws => (hS w (hQ.subset hw) (by linarith [hw.2.2]) hws).resolve_left fun h => by
        have h1 : |w.im - 1 / 2| ≤ β := h.elim (fun h => h.2) fun h => h.1.le
        linarith [(abs_le.1 h1).1, hw.2.2]
    have hseg : ∀ w : ℂ, w ∈ segment ℝ (⟨1, 1 / 4⟩ : ℂ) ⟨0, 1 / 4⟩ ↔
        w.re ∈ Icc (0 : ℝ) 1 ∧ w.im = 1 / 4 := fun w => by
      rw [mem_segment_iff_exists]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [ht.1, ht.2]
      · rintro ⟨h1, h2⟩
        exact ⟨1 - w.re, ⟨by linarith [h1.2], by linarith [h1.1]⟩, Complex.ext (by simp)
          (by simp [h2]; ring)⟩
    have hsq : segment ℝ (⟨1, 1 / 4⟩ : ℂ) ⟨0, 1 / 4⟩ ⊆ Icc 0 1 ×ℂ Icc 0 (3 / 8) := fun w hw =>
      ⟨((hseg w).1 hw).1, by rw [mem_preimage, ((hseg w).1 hw).2]; norm_num⟩
    have hne : (⟨1, 1 / 4⟩ : ℂ) ≠ ⟨0, 1 / 4⟩ := fun h => one_ne_zero (congrArg Complex.re h)
    have hat : ∀ {p z : ℂ} {b : Bool}, p ≠ z →
        segment ℝ p z = segment ℝ (⟨1, 1 / 4⟩ : ℂ) ⟨0, 1 / 4⟩ →
        IsRun L.toGraphData g (cond b p z) (cond b z p) Z →
        IsLegAt L.toGraphData g (Icc 0 1 ×ℂ Icc 0 (3 / 8)) ⟨z, (Z, b)⟩ := fun {p z b} hpz he hb => by
      have hz := hsq (he ▸ right_mem_segment ℝ p z)
      refine hb.isLegAt_end L hd hpz (he ▸ hsq.trans hQ.subset)
        (hV z (hQ.subset hz) (by linarith [hz.2.2])) rfl ?_ (.of_forall fun x hx ⟨w, hw, e⟩ => ?_)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact mem_image_of_mem g (hsq (he ▸ mem_segment_iff_exists.2 ⟨t, Ioo_subset_Icc_self ht,
          rfl⟩))
      · exact ⟨w, he ▸ (hseg w).2 ⟨hw.1, hmem w hw (e ▸ hx)⟩, e⟩
    refine hasValue_of_isLegAt hd hQ ?_ hne ?_ ?_ (hat hne.symm (segment_symm ..) hrun)
      (hat hne rfl hrun) (fun w hw hws => ?_) fun w hw => hV w (hQ.subset hw) (by linarith [hw.2.2])
    · rw [interior_box]
      exact ⟨⟨1 / 2, 1 / 4⟩, by norm_num, by norm_num⟩
    · exact mem_frontier_box (by norm_num) (by norm_num) (by norm_num)
    · exact mem_frontier_box (by norm_num) (by norm_num) (by norm_num)
    · obtain ⟨h1, h2, h3⟩ := of_mem_frontier_box hw
      have h4 := hmem w ⟨h1, h2⟩ hws
      rcases h3 with h3 | h3 | h3 | h3
      · exact .inr (Complex.ext h3 h4)
      · exact .inl (Complex.ext h3 h4)
      · linarith
      · linarith
  · -- the lower half of the loop
    rw [h₂]
    have hQ := isPiece_box (a₁ := 0) (a₂ := 1) (b₁ := 3 / 8) (b₂ := 1 / 2 - β / 2) le_rfl le_rfl
      (by norm_num) (by linarith)
    have hmem : ∀ {c x : ℝ}, c ∈ Icc (0 : ℝ) 1 → x ∈ Ioo (3 / 8 : ℝ) (1 / 2) →
        (g ⟨c, x⟩ ∈ g '' (Icc 0 1 ×ℂ Icc (3 / 8) (1 / 2 - β / 2)) ↔ x ≤ 1 / 2 - β / 2) :=
      fun {c x} hc hx => by
        rw [hd.injOn.mem_image_iff hQ.subset ⟨hc, by simp only; linarith [hx.1],
          by simp only; linarith [hx.2]⟩]
        exact ⟨fun h => h.2.2, fun h => ⟨hc, hx.1.le, h⟩⟩
    refine hasValue_cup_swap (hasValue_of_isLegAt hd hQ ?_ (fun h => ?_) ?_ ?_ ?_ ?_
      (fun w hw hws => ?_) fun w hw => hV w (hQ.subset hw) (by linarith [hw.2.2]))
    · rw [interior_box]
      exact ⟨⟨1 / 2, 7 / 16⟩, by norm_num, by norm_num, by simp only; linarith⟩
    · linarith [congrArg Complex.re h]
    · exact mem_frontier_box ⟨by simp only; linarith, by simp only; linarith⟩
        ⟨by simp only; linarith, le_rfl⟩ (by simp)
    · exact mem_frontier_box ⟨by simp only; linarith, by simp only; linarith⟩
        ⟨by simp only; linarith, le_rfl⟩ (by simp)
    · refine IsRun.isLegAt_line_neg (γ := fun x => ⟨1 / 2 - α, x⟩) (vertical_combination _) hl
        (x₀ := 1 / 2 - β / 2) ⟨by linarith, by linarith⟩ rfl ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 3 / 8 < 1 / 2 - β / 2 by
        linarith) (show 1 / 2 - β / 2 < 1 / 2 by linarith))] with x hx
      rw [hmem ⟨by linarith, by linarith⟩ hx]
      simp
    · refine IsRun.isLegAt_line (γ := fun x => ⟨1 / 2 + α, x⟩) (vertical_combination _) hr
        (x₀ := 1 / 2 - β / 2) ⟨by linarith, by linarith⟩ rfl ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show 3 / 8 < 1 / 2 - β / 2 by
        linarith) (show 1 / 2 - β / 2 < 1 / 2 by linarith)), self_mem_nhdsWithin] with x hx hne
      rw [hmem ⟨by linarith, by linarith⟩ hx]
      simpa only [iff_true] using ⟨fun h => h.lt_of_ne hne, le_of_lt⟩
    · obtain ⟨h1, h2, h3⟩ := of_mem_frontier_box hw
      have h4 := (hS w (hQ.subset ⟨h1, h2⟩) (by linarith [h2.2]) hws).resolve_right fun h => by
        linarith [h2.1]
      have h5 : |w.re - 1 / 2| ≤ α := h4.elim (fun h => h.1.le) fun h => h.2
      have h6 : |w.im - 1 / 2| ≤ β := h4.elim (fun h => h.2) fun h => h.1.le
      rw [abs_le] at h5 h6
      have h7 : w.im = 1 / 2 - β / 2 := by
        rcases h3 with h3 | h3 | h3 | h3 <;> linarith
      have h8 : |w.re - 1 / 2| = α := by
        rcases h4 with h4 | h4
        · exact h4.1
        · rw [h7, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hβ)] at h4
          linarith [h4.1]
      rcases abs_eq (by linarith) |>.1 h8 with h9 | h9
      · exact .inr (Complex.ext (by simp only; linarith) h7)
      · exact .inl (Complex.ext (by simp only; linarith) h7)

end BordismPresentation.StringNets

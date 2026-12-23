import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossPieces
import Canon.Lemmas.BordismPresentation.StringNet.Marked.FoldAgree
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SlideSplit

/-!
# The graphs of the slide below the bent rectangle

A graph with a small loop round a marked point that a strand passes above, and a graph whose loop is
joined to a strand below the marked point, are the same in the part of the disc that is left when
the bent rectangle above the marked point is taken out.

## Main results

* `BordismPresentation.StringNets.IsCrossLoop.isFoldRest`: the graph with the loop.
* `BordismPresentation.StringNets.IsLowerSplit.isFoldRest`: the graph with the joined loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- The points of a vertical segment. -/
theorem mem_vertical_segment {c a b : ℝ} {w : ℂ} (hw : w.re = c) (hx : w.im ∈ Icc a b) :
    w ∈ segment ℝ (⟨c, a⟩ : ℂ) ⟨c, b⟩ := by
  rw [← segment_eq_Icc (hx.1.trans hx.2), segment_eq_image] at hx
  obtain ⟨t, ht, hx⟩ := hx
  refine mem_segment_iff_exists.2 ⟨t, ht, ?_⟩
  rw [← vertical_combination]
  exact Complex.ext hw.symm hx

/-- The points of a horizontal segment. -/
theorem mem_horizontal_segment {c a b : ℝ} {w : ℂ} (hw : w.im = c) (hx : w.re ∈ Icc a b) :
    w ∈ segment ℝ (⟨a, c⟩ : ℂ) ⟨b, c⟩ := by
  rw [← segment_eq_Icc (hx.1.trans hx.2), segment_eq_image] at hx
  obtain ⟨t, ht, hx⟩ := hx
  refine mem_segment_iff_exists.2 ⟨t, ht, ?_⟩
  rw [← horizontal_combination]
  exact Complex.ext hx hw.symm

/-- The coordinates of a point of a horizontal segment. -/
theorem of_mem_horizontal_segment {c a b : ℝ} (hab : a ≤ b) {w : ℂ}
    (hw : w ∈ segment ℝ (⟨a, c⟩ : ℂ) ⟨b, c⟩) : w.im = c ∧ w.re ∈ Icc a b := by
  obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hw
  rw [← horizontal_combination]
  exact ⟨rfl, by simp only; nlinarith [ht.1], by simp only; nlinarith [ht.2]⟩

/-- The coordinates of a point of a vertical segment. -/
theorem of_mem_vertical_segment {c a b : ℝ} (hab : a ≤ b) {w : ℂ}
    (hw : w ∈ segment ℝ (⟨c, a⟩ : ℂ) ⟨c, b⟩) : w.re = c ∧ w.im ∈ Icc a b := by
  obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hw
  rw [← vertical_combination]
  exact ⟨rfl, by simp only; nlinarith [ht.1], by simp only; nlinarith [ht.2]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h g : ℂ → S} {ρ : ℝ} {y : Center C} {A : C} {α β : ℝ}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {G L : ColouredGraph C σ U}

omit [PivotalCategoryB C] [T2Space S] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The rest of the disc, from the points of the graph there. -/
theorem isFoldRest_of_support {G : GraphData C S} (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (h₁ : g '' segment ℝ squareCentre ⟨1 / 2, 1 / 2 + β⟩ ⊆ G.support)
    (h₂ : g '' segment ℝ ⟨1 / 2, 3 / 4⟩ ⟨1 / 2, 1⟩ ⊆ G.support)
    (h₃ : g '' segment ℝ ⟨1 / 2 - α, 1 / 2 - β⟩ ⟨1 / 2 + α, 1 / 2 - β⟩ ⊆ G.support)
    (hc : g squareCentre ∈ range G.vertex)
    (hs : ∀ w ∈ unitSquare, w.im + |w.re - 1 / 2| ∉ Icc (1 / 2 + β / 2) (7 / 8) → g w ∈ G.support →
      w.re = 1 / 2 ∧ 1 / 2 ≤ w.im ∨ w ∈ boxRim α β)
    (hv : ∀ w ∈ unitSquare, w.im + |w.re - 1 / 2| ∉ Icc (1 / 2 + β / 2) (7 / 8) →
      g w ∈ range G.vertex → w = squareCentre) : IsFoldRest G g β := by
  refine ⟨fun w hw hn => ⟨fun hws => ?_, ?_⟩, fun w hw hn => ⟨hv w hw hn, ?_⟩⟩
  · have h0 := abs_nonneg (w.re - 1 / 2)
    have h4 : w.im + |w.re - 1 / 2| < 1 / 2 + β / 2 ∨ 7 / 8 < w.im + |w.re - 1 / 2| := by
      by_contra hno
      simp only [not_or, not_lt] at hno
      exact hn hno
    rcases hs w hw hn hws with ⟨h5, h6⟩ | h5
    · rw [h5, sub_self, abs_zero, add_zero] at h4
      exact .inl ⟨h5, h4.imp (fun h => ⟨h6, h.le⟩) fun h => ⟨h.le, hw.2.2⟩⟩
    · rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · have h7 := abs_le.1 h6
        rcases h4 with h4 | h4 <;> linarith
      · rcases abs_eq hβ.le |>.1 h5 with h7 | h7
        · rcases h4 with h4 | h4 <;> linarith
        · refine .inr ⟨by linarith, ?_⟩
          rcases h4 with h4 | h4 <;> linarith
  · rintro (⟨h4, h5 | h5⟩ | ⟨h4, h5⟩)
    · exact h₁ ⟨w, mem_vertical_segment h4 ⟨h5.1, by linarith [h5.2]⟩, rfl⟩
    · exact h₂ ⟨w, mem_vertical_segment h4 ⟨by linarith [h5.1], h5.2⟩, rfl⟩
    · have h6 := abs_le.1 h5
      exact h₃ ⟨w, mem_horizontal_segment h4 ⟨by linarith, by linarith⟩, rfl⟩
  · rintro rfl
    exact hc

/-- **A graph with a loop that a strand passes above**, outside the bent rectangle. -/
theorem IsCrossLoop.isFoldRest (hL : IsCrossLoop h (5 / 8) ρ y A G.toGraphData L.toGraphData)
    (hd : IsEmbeddedDisc σ univ g)
    (hg : shrunkDisc h ρ = g ∘ boxMap (1 / 2 - α) (1 / 2 + α) (1 / 2 - β) (1 / 2 + β))
    (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hrun : IsRun L.toGraphData g ⟨1 / 2, 3 / 4⟩ ⟨1 / 2, 1⟩ y.1)
    (hs : ∀ w ∈ unitSquare, g w ∈ G.support →
      w.re = 1 / 2 ∧ 1 / 2 ≤ w.im ∨ w.im + |w.re - 1 / 2| = 3 / 4)
    (hv : ∀ w ∈ unitSquare, g w ∈ range G.vertex → w = squareCentre ∨ w = ⟨1 / 2, 3 / 4⟩) :
    IsFoldRest L.toGraphData g β := by
  have h0 : squareCentre ∈ unitSquare := interior_subset squareCentre_mem_interior
  have hseg : ∀ {p q : ℂ}, p ∈ unitSquare → q ∈ unitSquare → segment ℝ p q ⊆ unitSquare :=
    fun hp hq => isPiece_unitSquare.convex.segment_subset hp hq
  have h1 : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (⟨1 / 2, x⟩ : ℂ) ∈ unitSquare := fun hx =>
    ⟨by norm_num, hx⟩
  refine isFoldRest_of_support hβ hβα hα ((hL.isRun_radius hg (boxMap_squareCentre α β)
    (boxMap_rim_top α β)).image_segment_subset hd L (hseg h0 (h1 ⟨by linarith, by linarith⟩)))
    (hrun.image_segment_subset hd L (hseg (h1 (by norm_num)) (h1 (by norm_num))))
    ((hL.isRun_sides hg).2.2.1.image_segment_subset hd L (hseg
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
        by simp only; linarith⟩ ⟨⟨by simp only; linarith, by simp only; linarith⟩,
          by simp only; linarith, by simp only; linarith⟩)) ?_ (fun w hw hn hws => ?_)
    fun w hw hn hwv => ?_
  · obtain ⟨p, -, -, -, -, hp, -⟩ := hL.exists_loop
    exact ⟨p, hp.trans (apply_squareCentre_eq hg)⟩
  · rcases hL.mem_support hd hg ⟨by linarith, by linarith⟩ ⟨hβ, by linarith⟩ hw hws with
      h2 | h2 | h2
    · exact .inl h2
    · exact .inr h2
    · refine .inl ((hs w hw h2).resolve_right fun h3 => hn ?_)
      rw [h3]
      exact ⟨by linarith, by norm_num⟩
  · rcases hL.mem_vertex hd hg ⟨hβ.le, by linarith⟩ hw hwv with h2 | rfl | h2
    · exact h2
    · refine absurd ?_ hn
      simp only [sub_self, abs_zero, add_zero]
      exact ⟨by linarith, by linarith⟩
    · refine (hv w hw h2).resolve_right ?_
      rintro rfl
      refine hn ?_
      simp only [sub_self, abs_zero, add_zero]
      exact ⟨by linarith, by norm_num⟩

omit [PivotalCategoryB C] [T2Space S] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The points of a star are on its legs. -/
theorem exists_mem_segment_of_isStar {G : GraphData C S} (hg : InjOn g unitSquare) {Q : Set ℂ}
    (hQ : Q ⊆ unitSquare) {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} (hs : G.IsStar g Q v m q)
    (hq : ∀ z ∈ q, z ∈ unitSquare) {w : ℂ} (hw : w ∈ Q) (hws : g w ∈ G.support) :
    w = m ∨ ∃ z ∈ q, w ∈ segment ℝ m z := by
  obtain ⟨hm, -, -, hv, -, hone, hsub⟩ := hs
  have hm' := hQ (interior_subset hm)
  rcases hws with ⟨v', hv'⟩ | hws
  · refine .inl (hg (hQ hw) hm' (hv'.symm.trans ?_))
    rw [hone v' (hv' ▸ mem_image_of_mem g hw), hv]
  · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hws
    obtain ⟨z, hz, w', hw', hwe⟩ := hsub e t ht (he ▸ mem_image_of_mem g hw)
    refine .inr ⟨z, hz, ?_⟩
    rwa [hg (hQ hw) (isPiece_unitSquare.convex.segment_subset hm' (hq z hz) hw')
      (he.symm.trans hwe.symm)]

/-- The points of a segment from a lower corner of the loop to the end of the strand on its side are
in the bent rectangle. -/
theorem mem_Icc_of_outer_segment (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16) {t x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x = (1 - t) * α + t * (1 / 2)) :
    (1 - t) * (1 / 2 - β) + t * (1 / 4) + x ∈ Icc (1 / 2 + β / 2) (7 / 8) := by
  have h1 := mul_nonneg (sub_nonneg.2 ht.2) (show 0 ≤ α - 4 * β by linarith)
  have h2 := mul_nonneg ht.1 (show 0 ≤ 1 / 4 - 3 * β by linarith)
  have h3 := mul_nonneg (sub_nonneg.2 ht.2) (show 0 ≤ 3 / 8 - α + β by linarith)
  have h4 := ht.1
  subst hx
  constructor <;> nlinarith

variable {a : C × Bool} {i r : C} {u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
  {w : 𝟙_ C ⟶ lineObj [(i, false), opposite a, (r, true)]}

omit [PivotalCategoryB C] in
/-- **A graph whose loop is joined to a strand below the marked point**, outside the bent
rectangle. -/
theorem IsLowerSplit.isFoldRest (hG : IsLowerSplit G.toGraphData g α β a i r u w)
    (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16) {X X' : C}
    (h₁ : IsRun G.toGraphData g squareCentre ⟨1 / 2, 1 / 2 + β⟩ X)
    (h₂ : IsRun G.toGraphData g ⟨1 / 2, 1 / 2 + β⟩ ⟨1 / 2, 1⟩ X')
    (hc : g squareCentre ∈ range G.vertex)
    (hs : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ G.support →
      z.re = 1 / 2 ∧ 1 / 2 ≤ z.im ∨ z ∈ boxRim α β)
    (hv : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ range G.vertex →
      z = squareCentre ∨ z = ⟨1 / 2, 1 / 2 + β⟩) : IsFoldRest G.toGraphData g β := by
  obtain ⟨⟨v, hv₁, hev, -⟩, v', hv₂, hev', -⟩ := hG
  have hseg : ∀ {p q : ℂ}, p ∈ unitSquare → q ∈ unitSquare → segment ℝ p q ⊆ unitSquare :=
    fun hp hq => isPiece_unitSquare.convex.segment_subset hp hq
  have h1 : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (⟨1 / 2, x⟩ : ℂ) ∈ unitSquare := fun hx =>
    ⟨by norm_num, hx⟩
  have hA : (⟨1 / 2 - α, 1 / 2 - β⟩ : ℂ) ∈ unitSquare := ⟨⟨by simp only; linarith,
    by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
  have hB : (⟨1 / 2 + α, 1 / 2 - β⟩ : ℂ) ∈ unitSquare := ⟨⟨by simp only; linarith,
    by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
  have hm : (⟨1 / 2, 1 / 2 - β⟩ : ℂ) ∈ unitSquare := h1 ⟨by linarith, by linarith⟩
  have hlow : lowerBox β ⊆ unitSquare := (isPiece_box le_rfl le_rfl le_rfl (by linarith)).subset
  refine isFoldRest_of_support hβ hβα hα (h₁.image_segment_subset hd G (hseg (h1 (by norm_num))
    (h1 ⟨by linarith, by linarith⟩))) ?_ ?_ hc (fun z hz hn hzs => ?_) fun z hz hn hzv => ?_
  · refine subset_trans (image_mono ((convex_segment _ _).segment_subset (mem_vertical_segment rfl
      ⟨by simp only; linarith, by norm_num⟩) (right_mem_segment _ _ _)))
      (h₂.image_segment_subset hd G (hseg (h1 ⟨by linarith, by linarith⟩) (h1 (by norm_num))))
  · have h3 : IsRun G.toGraphData g ⟨1 / 2 - α, 1 / 2 - β⟩ ⟨1 / 2, 1 / 2 - β⟩ r :=
      IsRun.of_isStar_out hv₁ (i := 2) rfl (by rw [hev]; rfl)
    have h4 : IsRun G.toGraphData g ⟨1 / 2, 1 / 2 - β⟩ ⟨1 / 2 + α, 1 / 2 - β⟩ r :=
      IsRun.of_isStar_in hv₂ (i := 0) rfl (by rw [hev']; rfl)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h5, h6⟩ := of_mem_horizontal_segment (by linarith) hz
    rcases le_total z.re (1 / 2) with h7 | h7
    · exact h3.image_segment_subset hd G (hseg hA hm)
        ⟨z, mem_horizontal_segment h5 ⟨h6.1, h7⟩, rfl⟩
    · exact h4.image_segment_subset hd G (hseg hm hB)
        ⟨z, mem_horizontal_segment h5 ⟨h7, h6.2⟩, rfl⟩
  · by_cases hzl : z ∈ lowerBox β
    · refine .inr ?_
      have hside : |z.re - 1 / 2| = α → z.im ∈ Icc (1 / 2 - β) (1 / 2 - β / 2) → z ∈ boxRim α β :=
        fun h3 h4 => .inl ⟨h3, abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩
      have hbot : z.im = 1 / 2 - β → z.re ∈ Icc (1 / 2 - α) (1 / 2 + α) → z ∈ boxRim α β :=
        fun h3 h4 => .inr ⟨by rw [h3, sub_sub_cancel_left, abs_neg, abs_of_pos hβ],
          abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩
      rcases le_total z.re (1 / 2) with h3 | h3
      · rcases exists_mem_segment_of_isStar hd.injOn (fun w hw => hlow hw.1) hv₁ (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
          exact ⟨hlow ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
            le_rfl⟩, ⟨by norm_num, by norm_num⟩, hm⟩) ⟨hzl, h3⟩ hzs with rfl | ⟨x, hx, hzx⟩
        · exact hbot rfl ⟨le_rfl, by simp only; linarith⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · obtain ⟨h4, h5⟩ := of_mem_vertical_segment (by linarith) hzx
            exact hside (by rw [h4, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]) h5
          · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hzx
            refine absurd ?_ hn
            convert mem_Icc_of_outer_segment hβ hβα hα ht rfl using 2
            · simp
            · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero] at h3 ⊢
              rw [abs_of_nonpos (by linarith)]
              ring
          · obtain ⟨h4, h5⟩ := of_mem_horizontal_segment (by linarith) hzx
            exact hbot h4 ⟨h5.1, by linarith [h5.2]⟩
      · rcases exists_mem_segment_of_isStar hd.injOn (fun w hw => hlow hw.1) hv₂ (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
          exact ⟨hm, ⟨by norm_num, by norm_num⟩, hlow ⟨⟨by simp only; linarith,
            by simp only; linarith⟩, by simp only; linarith, le_rfl⟩⟩) ⟨hzl, h3⟩ hzs with
          rfl | ⟨x, hx, hzx⟩
        · exact hbot rfl ⟨by simp only; linarith, le_rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · rw [segment_symm] at hzx
            obtain ⟨h4, h5⟩ := of_mem_horizontal_segment (by linarith) hzx
            exact hbot h4 ⟨by linarith [h5.1], h5.2⟩
          · obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hzx
            refine absurd ?_ hn
            convert mem_Icc_of_outer_segment hβ hβα hα ht rfl using 2
            · simp
            · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero] at h3 ⊢
              rw [abs_of_nonneg (by linarith)]
              ring
          · obtain ⟨h4, h5⟩ := of_mem_vertical_segment (by linarith) hzx
            exact hside (by rw [h4, add_sub_cancel_left, abs_of_pos (by linarith)]) h5
    · exact hs z ⟨hz, hzl⟩ hzs
  · by_cases hzl : z ∈ lowerBox β
    · obtain ⟨x, hx⟩ := hzv
      refine absurd ?_ hn
      rcases le_total z.re (1 / 2) with h3 | h3
      · have h4 := hv₁.2.2.2.2.2.1 x (hx ▸ mem_image_of_mem g ⟨hzl, h3⟩)
        obtain rfl := hd.injOn hz hA (hx.symm.trans (h4 ▸ hv₁.2.2.2.1))
        simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (show 0 < α by linarith)]
        exact ⟨by linarith, by linarith⟩
      · have h4 := hv₂.2.2.2.2.2.1 x (hx ▸ mem_image_of_mem g ⟨hzl, h3⟩)
        obtain rfl := hd.injOn hz hB (hx.symm.trans (h4 ▸ hv₂.2.2.2.1))
        simp only [add_sub_cancel_left, abs_of_pos (show 0 < α by linarith)]
        exact ⟨by linarith, by linarith⟩
    · refine (hv z ⟨hz, hzl⟩ hzv).resolve_right ?_
      rintro rfl
      refine hn ?_
      simp only [sub_self, abs_zero, add_zero]
      exact ⟨by linarith, by linarith⟩

end BordismPresentation.StringNets

import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Ends
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.CircleLifts
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Tree
import Canon.Lemmas.Jordan.ArcChain

/-!
# The two sides of a cycle of nodes and bands at one of its nodes

Let a node carry two ends of bands of a part of a figure which joins them also away from the node.
Then no connected open set outside the part reaches both gaps between the two ends: an arc in it
and a chord of the node would make a Jordan curve, with the part on both its sides.

Route: the sources read this off their pictures; it is the Jordan curve theorem.

## Main results

* `Canon.ShadowRow.RibbonFigure.not_reaches_both_gaps`: the separation.
-/

open Set Metric Relation Jordan
open scoped ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

theorem turn_add_smul (x y : ℂ) {z w : ℂ} {s t : ℝ} (h : s + t = 1) :
    turn x y (s • z + t • w) = s * turn x y z + t * turn x y w := by
  obtain rfl : t = 1 - s := by linarith
  simp [turn, Complex.mul_im]
  ring

theorem convex_setOf_pos_turn (x y : ℂ) :
    Convex ℝ {z ∈ closedBall (0 : ℂ) 1 | 0 < turn x y z} :=
  (convex_closedBall _ _).inter fun z hz w hw s t hs ht hst => by
    show 0 < turn x y _
    rw [turn_add_smul x y hst]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst
      simpa [hst] using (show 0 < turn x y w from hw)
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hz) (mul_nonneg ht (le_of_lt hw))

theorem turn_eq_zero_of_mem_segment {x y z : ℂ} (hz : z ∈ segment ℝ x y) : turn x y z = 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  rw [turn_add_smul x y hst, turn_self_right, turn_self_end]
  simp

theorem normSq_lineMap {x y : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) (hy : y ∈ sphere (0 : ℂ) 1) (t : ℝ) :
    Complex.normSq ((1 - t) • x + t • y) = 1 - t * (1 - t) * Complex.normSq (x - y) := by
  have hx' : x.re * x.re + x.im * x.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx, one_pow]
  have hy' : y.re * y.re + y.im * y.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hy, one_pow]
  simp [Complex.normSq_apply]
  linear_combination (1 - t) * hx' + t * hy'

/-- A chord meets the disc only in its segment. -/
theorem mem_segment_of_turn_eq_zero {x y z : ℂ} (hx : x ∈ sphere (0 : ℂ) 1)
    (hy : y ∈ sphere (0 : ℂ) 1) (hxy : x ≠ y) (hz : z ∈ closedBall (0 : ℂ) 1)
    (h : turn x y z = 0) : z ∈ segment ℝ x y := by
  have hpos : 0 < Complex.normSq (x - y) := Complex.normSq_pos.2 (sub_ne_zero.2 hxy)
  set t : ℝ := (conj (y - x) * (z - x)).re / Complex.normSq (x - y)
  have hzt : z = (1 - t) • x + t • y := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne' :
      ((Complex.normSq (x - y) : ℝ) : ℂ) ≠ 0)
    have e : conj (y - x) * (z - x) = ((t * Complex.normSq (x - y) : ℝ) : ℂ) :=
      Complex.ext (by simp [t, div_mul_cancel₀ _ hpos.ne']) (by simpa [turn] using h)
    have e2 : (Complex.normSq (x - y) : ℂ) = (y - x) * conj (y - x) := by
      rw [Complex.mul_conj, ← neg_sub x y, Complex.normSq_neg]
    rw [Complex.real_smul, Complex.real_smul]
    push_cast at e ⊢
    linear_combination (y - x) * e + (z - x) * e2
  have hn : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz)
  rw [hzt, normSq_lineMap hx hy] at hn
  have ht : 0 ≤ t * (1 - t) := nonneg_of_mul_nonneg_left (by linarith) hpos
  exact ⟨1 - t, t, by nlinarith, by nlinarith, by ring, hzt.symm⟩

theorem eq_or_eq_of_mem_segment_sphere {x y z : ℂ} (hx : x ∈ sphere (0 : ℂ) 1)
    (hy : y ∈ sphere (0 : ℂ) 1) (hxy : x ≠ y) (hz : z ∈ segment ℝ x y)
    (hzs : z ∈ sphere (0 : ℂ) 1) : z = x ∨ z = y := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  obtain rfl : s = 1 - t := by linarith
  have h := normSq_lineMap hx hy t
  rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hzs, one_pow] at h
  have : t * (1 - t) = 0 := (mul_eq_zero.1 (by linarith :
    t * (1 - t) * Complex.normSq (x - y) = 0)).resolve_right
      (Complex.normSq_pos.2 (sub_ne_zero.2 hxy)).ne'
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (by simp [h])
  · exact .inr (by simp [show t = 1 by linarith])

namespace RibbonFigure

variable {N B : Type*}

/-- Joined by a band of `Z` neither end of which is at `v`. -/
def AdjAvoiding {X : Type*} [TopologicalSpace X] (F : RibbonFigure X N B) (Z : Set B) (v : N)
    (n m : N) : Prop :=
  n ≠ v ∧ m ≠ v ∧ ∃ e ∈ Z, ∃ b, F.ends e b = n ∧ F.ends e (!b) = m

/-- Joined by a band of `P` between two nodes of `S`. -/
def AdjWithin {X : Type*} [TopologicalSpace X] (F : RibbonFigure X N B) (S : Set N) (P : Set B)
    (n m : N) : Prop :=
  ∃ e ∈ P, ∃ b, F.ends e b = n ∧ F.ends e (!b) = m ∧ n ∈ S ∧ m ∈ S

/-- Nodes joined by bands form a preconnected set with all bands that end on one of them. -/
theorem isPreconnected_partSupport (F : RibbonFigure ℂ N B) {S : Set N} {P : Set B}
    (hP : ∀ e ∈ P, ∃ b, F.ends e b ∈ S)
    (hconn : ∀ n ∈ S, ∀ m ∈ S, ReflTransGen (F.AdjWithin S P) n m) :
    IsPreconnected (F.partSupport S P) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set s : N → Set ℂ := fun n => ⋃₀ ({F.node n '' closedBall 0 1} ∪
    (fun e => F.node n '' closedBall 0 1 ∪ F.band e '' bandDomain) ''
      {e ∈ P | ∃ b, F.ends e b = n})
  have hs' : ∀ {e : B} {b : Bool}, e ∈ P → F.band e '' bandDomain ⊆ s (F.ends e b) :=
    fun {e b} he z hz => ⟨_, .inr ⟨e, ⟨he, b, rfl⟩, rfl⟩, .inr hz⟩
  have heq : F.partSupport S P = ⋃ n ∈ S, s n := by
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · exact biUnion_mono Subset.rfl fun n _ z hz => ⟨_, .inl rfl, hz⟩
    · refine iUnion₂_subset fun e he => ?_
      obtain ⟨b, hb⟩ := hP e he
      exact (hs' he).trans (subset_biUnion_of_mem (u := s) hb)
    · refine iUnion₂_subset fun n hn z hz => ?_
      obtain ⟨t, ht, hzt⟩ := hz
      rcases ht with rfl | ⟨e, he, rfl⟩
      · exact .inl (mem_iUnion₂.2 ⟨n, hn, hzt⟩)
      · exact hzt.elim (fun h => .inl (mem_iUnion₂.2 ⟨n, hn, h⟩))
          fun h => .inr (mem_iUnion₂.2 ⟨e, he.1, h⟩)
  rw [heq]
  refine IsPreconnected.biUnion_of_reflTransGen (fun n _ => ?_) fun n hn m hm => ?_
  · refine isPreconnected_sUnion (F.node n 0) _ (fun t ht => ?_) fun t ht => ?_
    · rcases ht with rfl | ⟨e, -, rfl⟩
      · exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      · exact .inl ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    · have hnode := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (F.continuousOn_node n)
      rcases ht with rfl | ⟨e, ⟨-, b, hb⟩, rfl⟩
      · exact hnode
      · refine IsPreconnected.union' ⟨F.band e (endTime b, 0), ?_,
          ⟨_, end_mem_bandDomain h0, rfl⟩⟩ hnode
            ((isPreconnected_Icc.prod isPreconnected_Icc).image _ (F.continuousOn_band e))
        exact hb ▸ ⟨_, sphere_subset_closedBall (F.endPoint_mem e b h0), F.node_endPoint e b h0⟩
  · refine ReflTransGen.mono ?_ _ _ (hconn n hn m hm)
    rintro k l ⟨e, he, b, hb, hb', hk, -⟩
    exact ⟨⟨F.band e (endTime b, 0), hb ▸ hs' he ⟨_, end_mem_bandDomain h0, rfl⟩,
      hb' ▸ hs' he ⟨_, end_mem_bandDomain h0, rfl⟩⟩, hk⟩

/-- **Separation.** If the part made of the nodes in `Q` and the bands in `Z` joins the ends `p`
and `q` at `v` away from `v`, no arc outside the part leads from one gap between them to the
other. -/
theorem not_reaches_both_gaps (G : RibbonFigure ℂ N B) {v : N} {Q : Set N} {Z : Set B}
    (hv : v ∈ Q) (hZQ : ∀ e ∈ Z, ∀ b, G.ends e b ∈ Q) (hZv : ∀ e ∈ Z, ∃ b, G.ends e b ≠ v)
    (hconn : ∀ n ∈ Q, n ≠ v → ∀ m ∈ Q, m ≠ v → ReflTransGen (G.AdjAvoiding Z v) n m)
    {p q : B × Bool} (hpZ : p.1 ∈ Z) (hqZ : q.1 ∈ Z) (hp : G.ends p.1 p.2 = v)
    (hq : G.ends q.1 q.2 = v) {x y : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) (hy : y ∈ sphere (0 : ℂ) 1)
    (hxp : 0 < turn (G.endPoint p.1 p.2 0) x (G.endPoint q.1 q.2 0))
    (hyp : turn (G.endPoint p.1 p.2 0) y (G.endPoint q.1 q.2 0) < 0)
    (hxZ : ∀ e ∈ Z, G.node v x ∉ G.band e '' bandDomain)
    (hyZ : ∀ e ∈ Z, G.node v y ∉ G.band e '' bandDomain)
    {C : Set ℂ} (hC : IsArc C (G.node v y) (G.node v x))
    (hCout : ∀ z ∈ C, z ≠ G.node v y → z ≠ G.node v x → z ∉ G.partSupport Q Z) : False := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hq', hp'⟩ :=
    turn_opposite_swap (G.endPoint_mem p.1 p.2 h0) (G.endPoint_mem q.1 q.2 h0) hx hy hxp hyp
  rw [turn_swap] at hq' hp'
  have hxy : x ≠ y := fun e => by subst e; linarith
  -- the two halves of the node
  set Hp : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | 0 < turn x y z}
  set Hq : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | 0 < turn y x z}
  have hyx : ∀ z, turn y x z = -turn x y z := fun z => by
    rw [← turn_rotate x y z, turn_swap, turn_rotate]
  have hpH : G.endPoint p.1 p.2 0 ∈ Hp :=
    ⟨sphere_subset_closedBall (G.endPoint_mem _ _ h0), by linarith⟩
  have hqH : G.endPoint q.1 q.2 0 ∈ Hq :=
    ⟨sphere_subset_closedBall (G.endPoint_mem _ _ h0), by
      rw [hyx]; linarith⟩
  have hseg : segment ℝ x y ⊆ closedBall (0 : ℂ) 1 := (convex_closedBall _ _).segment_subset
    (sphere_subset_closedBall hx) (sphere_subset_closedBall hy)
  -- the rest of the part
  set K₀ : Set ℂ := G.partSupport {n ∈ Q | n ≠ v} Z
  have hK₀ : IsPreconnected K₀ := by
    refine G.isPreconnected_partSupport (fun e he => ?_) fun n hn m hm => ?_
    · obtain ⟨b, hb⟩ := hZv e he
      exact ⟨b, hZQ e he b, hb⟩
    · refine ReflTransGen.mono ?_ _ _ (hconn n hn.1 hn.2 m hm.1 hm.2)
      rintro k l ⟨hk, hl, e, he, b, hb, hb'⟩
      exact ⟨e, he, b, hb, hb', ⟨hb ▸ hZQ e he b, hk⟩, ⟨hb' ▸ hZQ e he _, hl⟩⟩
  have hband' : ∀ e ∈ Z, G.band e '' bandDomain ⊆ K₀ := fun e he z hz =>
    .inr (mem_iUnion₂.2 ⟨e, he, hz⟩)
  set R : Set ℂ := G.node v '' Hp ∪ K₀ ∪ G.node v '' Hq
  have hHp : Hp ⊆ closedBall (0 : ℂ) 1 := fun z hz => hz.1
  have hHq : Hq ⊆ closedBall (0 : ℂ) 1 := fun z hz => hz.1
  have hR : IsPreconnected R := by
    have hpK : G.node v (G.endPoint p.1 p.2 0) ∈ K₀ := by
      rw [← hp, G.node_endPoint p.1 p.2 h0]
      exact hband' _ hpZ ⟨_, end_mem_bandDomain h0, rfl⟩
    have hqK : G.node v (G.endPoint q.1 q.2 0) ∈ K₀ := by
      rw [← hq, G.node_endPoint q.1 q.2 h0]
      exact hband' _ hqZ ⟨_, end_mem_bandDomain h0, rfl⟩
    exact IsPreconnected.union' ⟨_, .inr hqK, ⟨_, hqH, rfl⟩⟩
      (IsPreconnected.union' ⟨_, ⟨_, hpH, rfl⟩, hpK⟩
        ((convex_setOf_pos_turn x y).isPreconnected.image _ ((G.continuousOn_node v).mono hHp))
        hK₀)
      ((convex_setOf_pos_turn y x).isPreconnected.image _ ((G.continuousOn_node v).mono hHq))
  -- the curve
  have hRs : K₀ ⊆ G.partSupport Q Z := union_subset_union
    (biUnion_subset_biUnion_left fun n hn => hn.1) Subset.rfl
  have hvs : G.node v '' closedBall 0 1 ⊆ G.partSupport Q Z := fun w hw =>
    .inl (mem_iUnion₂.2 ⟨v, hv, hw⟩)
  have hA : IsArc (G.node v '' segment ℝ x y) (G.node v x) (G.node v y) := by
    obtain ⟨γ, hγ, hγi, himg, h1, h2⟩ := isArc_segment hxy
    have hm : MapsTo γ (Icc 0 1) (closedBall 0 1) := fun t ht =>
      hseg (himg ▸ mem_image_of_mem γ ht)
    exact ⟨G.node v ∘ γ, (G.continuousOn_node v).comp hγ hm, (G.injOn_node v).comp hγi hm,
      by rw [image_comp, himg], by simp [h1], by simp [h2]⟩
  have hJ : IsJordanCurve (G.node v '' segment ℝ x y ∪ C) := by
    refine hA.isJordanCurve_union hC (Subset.antisymm ?_ ?_)
    · rintro z ⟨hz, hzC⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hCout z hzC hne.2 hne.1 (hvs (image_mono hseg hz))
    · rintro z (rfl | rfl)
      exacts [⟨hA.left_mem, hC.right_mem⟩, ⟨hA.right_mem, hC.left_mem⟩]
  set J := G.node v '' segment ℝ x y ∪ C
  have hnotH : ∀ z ∈ closedBall (0 : ℂ) 1, turn x y z ≠ 0 → G.node v z ∉ J := by
    rintro z hz hne (⟨w, hw, hwz⟩ | hzC)
    · exact hne ((G.injOn_node v (hseg hw) hz hwz) ▸ turn_eq_zero_of_mem_segment hw)
    · refine hCout _ hzC (fun e => hne ?_) (fun e => hne ?_) (hvs ⟨z, hz, rfl⟩)
      · rw [G.injOn_node v hz (sphere_subset_closedBall hy) e, turn_self_end]
      · rw [G.injOn_node v hz (sphere_subset_closedBall hx) e, turn_self_right]
  have hRJ : R ⊆ Jᶜ := by
    rintro z ((⟨w, hw, rfl⟩ | hz) | ⟨w, hw, rfl⟩) hzJ
    · exact hnotH w hw.1 hw.2.ne' hzJ
    · have hzb : ∀ t ∈ segment ℝ x y, G.node v t ∉ K₀ := by
        intro t ht htK
        rcases htK with htK | htK <;> simp only [mem_iUnion] at htK
        · obtain ⟨n, hn, htn⟩ := htK
          exact disjoint_left.1 (G.disjoint_node hn.2.symm) ⟨t, hseg ht, rfl⟩ htn
        · obtain ⟨e, he, w, hw, hwt⟩ := htK
          obtain ⟨b, hb, hbv⟩ := G.band_node e v w hw ⟨t, hseg ht, hwt.symm⟩
          have hts : G.endPoint e b w.2 = t :=
            endPoint_eq (hseg ht) (by rw [hbv, ← hb]; exact hwt.symm)
          rcases eq_or_eq_of_mem_segment_sphere hx hy hxy ht (hts ▸ G.endPoint_mem e b hw.2)
            with rfl | rfl
          · exact hxZ e he ⟨w, hw, hwt⟩
          · exact hyZ e he ⟨w, hw, hwt⟩
      rcases hzJ with ⟨t, ht, rfl⟩ | hzC
      · exact hzb t ht hz
      · refine hCout z hzC (fun e => ?_) (fun e => ?_) (hRs hz)
        · exact hzb y (right_mem_segment ℝ x y) (e ▸ hz)
        · exact hzb x (left_mem_segment ℝ x y) (e ▸ hz)
    · exact hnotH w hw.1 (fun h => hw.2.ne' (by rw [hyx, h, neg_zero])) hzJ
  -- both sides come to the middle of the chord
  set m : ℂ := (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y
  have hmseg : m ∈ segment ℝ x y := ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmball : m ∈ ball (0 : ℂ) 1 := by
    refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 (hseg hmseg)) fun h => ?_)
    rcases eq_or_eq_of_mem_segment_sphere hx hy hxy hmseg h with e | e <;>
      refine hxy ?_ <;> simp only [m, Complex.ext_iff, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] at e ⊢ <;>
        constructor <;> linarith [e.1, e.2]
  have hU := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball
    ((G.continuousOn_node v).mono ball_subset_closedBall)
    ((G.injOn_node v).mono ball_subset_closedBall)
  have hmJ : G.node v m ∈ J := .inl ⟨m, hmseg, rfl⟩
  have hmeet : ∀ {T : Set ℂ}, T ⊆ Jᶜ → frontier T = J → (R ∩ T).Nonempty := by
    intro T hTJ hT
    obtain ⟨z, ⟨w, hw, rfl⟩, hzT⟩ :=
      mem_closure_iff.1 (frontier_subset_closure (hT.symm ▸ hmJ)) _ hU ⟨m, hmball, rfl⟩
    have hw' := ball_subset_closedBall hw
    rcases lt_trichotomy 0 (turn x y w) with h | h | h
    · exact ⟨_, .inl (.inl ⟨w, ⟨hw', h⟩, rfl⟩), hzT⟩
    · exact absurd (.inl ⟨w, mem_segment_of_turn_eq_zero hx hy hxy hw' h.symm, rfl⟩ :
        G.node v w ∈ J) (hTJ hzT)
    · exact ⟨_, .inr ⟨w, ⟨hw', by rw [hyx]; linarith⟩, rfl⟩, hzT⟩
  obtain ⟨z₁, h₁, h₁'⟩ := hmeet inside_subset_compl hJ.frontier_inside
  obtain ⟨z₂, h₂, h₂'⟩ := hmeet outside_subset_compl hJ.frontier_outside
  rcases isPreconnected_iff_subset_of_disjoint.1 hR _ _ hJ.isOpen_inside hJ.isOpen_outside
    (by rw [inside_union_outside]; exact hRJ)
    (by rw [(disjoint_inside_outside J).inter_eq, inter_empty]) with h | h
  · exact disjoint_left.1 (disjoint_inside_outside J) (h h₂) h₂'
  · exact disjoint_left.1 (disjoint_inside_outside J) h₁' (h h₁)

end RibbonFigure

end Canon.ShadowRow

end

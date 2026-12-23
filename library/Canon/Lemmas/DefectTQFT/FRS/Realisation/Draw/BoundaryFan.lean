/-
Contents of discs at vertices on boundary segments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BoundarySetting

/-!
# Contents at boundary vertices

A disc at a vertex on a boundary segment holds one coupon on the line of the module ribbons: a
rectangle in the coordinates at the point, with the lower half of the line on its bottom and the
inner rays, in their order, and the upper half on its top.

## Main results

* `DefectTQFT.FRS.nonempty_content_boundaryFan`: these discs have contents.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

set_option maxHeartbeats 1000000 in
-- one long construction
/-- **The content of a vertex on a boundary segment.** -/
theorem nonempty_content_boundaryFan (P : Model D) {G E : Set X.carrier} (t : X.Bulk → ℝ → ℝ)
    {ε : ℝ} {K₁ : Network X} (hK₁ : IsFringe P K₁ ε) (hG : (𝓡∂ 2).boundary X.carrier ⊆ G)
    {q : X.carrier} {W : Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G W θ)
    (hc : W.centrePt = q) (hb : q ∈ (𝓡∂ 2).boundary X.carrier) (hq : q ∉ range X.bdryPt)
    (hqE : q ∉ E) (hmarks : markSet X ∩ W.carrier ⊆ {q})
    (hfar : ∀ b, Disjoint (P.push '' W.carrier) (P.ring b (Iic ((P.zone b).radius + 2 * ε)))) :
    Nonempty (Content P G E t ε K₁ q W θ) := by
  classical
  subst hc
  have hε := hK₁.pos
  have hqW : W.centrePt ∈ W.openPart := W.centrePt_mem_openPart
  have hqc := W.openPart_subset_carrier hqW
  -- the label near the point
  set y₀ : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) := ⟨W.centrePt, hb, hq⟩
  obtain ⟨N, hN, hNeq⟩ := isOpen_induced_iff.1 (X.isLocallyConstant_segmentLabel.isOpen_fiber
    (X.segmentLabel y₀))
  have hqN : W.centrePt ∈ N := by
    have : y₀ ∈ Subtype.val ⁻¹' N := by rw [hNeq]; exact rfl
    exact this
  have hlabel : ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), y.1 ∈ N →
      X.segmentLabel y = X.segmentLabel y₀ := fun y hy => by
    have : y ∈ Subtype.val ⁻¹' N := hy
    rw [hNeq] at this
    exact this
  obtain ⟨O, hO, hOp⟩ := hK₁.exists_nhds_push hb
    (fun b => disjoint_left.1 (hfar b) (mem_image_of_mem _ hqc)) (hN.mem_nhds hqN)
  obtain ⟨Φ, δ, r, M, up, lo, γ, g, hBC, hΦO⟩ := exists_isBoundaryChart P hG h hb hO
  obtain ⟨h₀, hh₀, hcross⟩ := hBC.exists_crossing
  have hM := hBC.slope
  have hδ := hBC.pos
  -- the rectangle
  set H := min (h₀ / 2) (δ / (2 * (M + 1))) with hHdef
  have hH : 0 < H := lt_min (half_pos hh₀) (div_pos hδ (by linarith))
  set L := (M + 1) * H with hLdef
  have hL : 0 < L := mul_pos (by linarith) hH
  have hHL : H ≤ L := le_mul_of_one_le_left hH.le (by linarith)
  have hLδ : L < δ := by
    have := (le_div_iff₀ (by linarith)).1 (min_le_right (h₀ / 2) (δ / (2 * (M + 1))))
    rw [← hHdef] at this
    nlinarith
  obtain ⟨a, ha⟩ := hcross (fun _ => H) fun _ =>
    ⟨hH, (min_le_left _ _).trans_lt (half_lt_self hh₀)⟩
  set o : Plane := !₂[-L, -H] with ho
  set u : Plane := !₂[L - -L, 0] with hu
  set v : Plane := !₂[0, H - -H] with hv
  have hsq : ∀ z : ℝ × ℝ, affineSquare o u v z 0 = L * (2 * z.1 - 1) ∧
      affineSquare o u v z 1 = H * (2 * z.2 - 1) := fun z => by
    obtain ⟨e0, e1⟩ := affineSquare_rectangle (-L) L (-H) H z
    exact ⟨e0.trans (by ring), e1.trans (by ring)⟩
  have himg := image_rectangle (neg_lt_self hL) (neg_lt_self hH)
  have hU : MapsTo (affineSquare o u v) unitSquare (chartBox δ) := fun z hz => by
    obtain ⟨h1, h2⟩ := himg.le (mem_image_of_mem _ hz)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hrect : ∀ z : Plane, |z 0| ≤ L → |z 1| ≤ H →
      z ∈ affineSquare o u v '' unitSquare := fun z h0 h1 =>
    himg.ge ⟨abs_le.1 h0, abs_le.1 h1⟩
  have hra : ∀ j, a j ∈ Icc 0 r := fun j => Ioo_subset_Icc_self (ha j).1
  have hinrect : ∀ j, ∀ ρ ∈ Icc 0 (a j), γ j ρ ∈ affineSquare o u v '' unitSquare :=
    fun j ρ hρ => by
    have hρr : ρ ∈ Icc 0 r := ⟨hρ.1, hρ.2.trans (hra j).2⟩
    have h1 := (ha j).2.2.1 ρ hρ
    exact hrect _ ((hBC.abs_zero_le hρr h1).1.trans (by nlinarith)) h1
  -- the slots
  set z : Fin n → Plane := fun j => γ j (a j) with hz
  have hz1 : ∀ j, z j 1 = (if j = lo then -H else H) := fun j => (ha j).2.1
  have hzbox : ∀ j, z j ∈ chartBox δ := fun j => by
    obtain ⟨y, hy, e⟩ := hinrect j (a j) (right_mem_Icc.2 (hra j).1)
    simp only [hz]
    exact e ▸ hU hy
  set x : Fin n → ℝ := fun j => (z j 0 + L) / (2 * L) with hx
  have hx0 : ∀ j, j = up ∨ j = lo → x j = 1 / 2 := fun j hj => by
    simp only [hx, hz, (hBC.line j hj _ (hra j)).1]
    field_simp
    ring
  have hxlt : ∀ j, j ≠ up → j ≠ lo → 0 < x j ∧ x j < 1 / 2 := fun j h1 h2 => by
    obtain ⟨i1, i2, -⟩ := hBC.inner j h1 h2 _ ⟨(ha j).1.1, (ha j).1.2.le⟩
    have e : γ j (a j) 1 = H := by simpa [hz, h2] using hz1 j
    rw [e] at i2
    simp only [hx, hz]
    constructor
    · exact div_pos (by nlinarith) (by linarith)
    · rw [div_lt_iff₀ (by linarith)]
      linarith
  have hxI : ∀ j, x j ∈ Ioo (0 : ℝ) 1 := fun j => by
    by_cases hj : j = up ∨ j = lo
    · rw [hx0 j hj]; norm_num
    · obtain ⟨h1, h2⟩ := hxlt j (fun e => hj (Or.inl e)) (fun e => hj (Or.inr e))
      exact ⟨h1, by linarith⟩
  have hplace : ∀ j, z j = affineSquare o u v (x j, level (decide (j ≠ lo))) := fun j => by
    obtain ⟨e0, e1⟩ := hsq (x j, level (decide (j ≠ lo)))
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · refine (Eq.trans ?_ e0.symm)
      simp only [hx]
      field_simp
      ring
    · refine ((hz1 j).trans ?_).trans e1.symm
      by_cases hj : j = lo <;> simp [hj, level]
      all_goals ring
  set w : Fin n → Plane := fun j => derivWithin (γ j) (Icc 0 r) (a j) with hw
  have hw1 : ∀ j, j ≠ lo → 0 < w j 1 := fun j hj => hBC.upwards j hj _ (hra j)
  have hwlo : w lo 1 < 0 := hBC.downwards _ (hra lo)
  have hleave : ∀ j, LeavesSide u v (decide (j ≠ lo)) (w j) := fun j =>
    leavesSide_rectangle (neg_lt_self hL) (neg_lt_self hH) (by
      by_cases hj : j = lo
      · simp [outward, hj, hwlo]
      · simp [outward, hj, hw1 j hj])
  have hzinj : ∀ i j, z i = z j → i = j := fun i j e => by
    have hi := ((hBC.ray i).2.2 _ (hra i)).1 (hzbox i)
    have hj := ((hBC.ray j).2.2 _ (hra j)).1 (hzbox j)
    rw [show γ i (a i) = γ j (a j) from e, hj] at hi
    exact (h.rayCurve_injective ⟨(ha j).1.1, (ha j).1.2.le.trans hBC.radius.2⟩
      ⟨(ha i).1.1.le, (ha i).1.2.le.trans hBC.radius.2⟩ (P.injective_push hi)).1.symm
  -- the legs on the top
  obtain ⟨m, ι, hιx, hιne, hιall, hιinj⟩ : ∃ (m : ℕ) (ι : Fin m → Fin n),
      StrictMono (x ∘ ι) ∧ (∀ i, ι i ≠ up ∧ ι i ≠ lo) ∧
      (∀ j, j ≠ up → j ≠ lo → ∃ i, ι i = j) ∧ Function.Injective ι := by
    set e := (Fintype.equivFin {j // j ≠ up ∧ j ≠ lo}).symm
    set y : Fin (Fintype.card {j // j ≠ up ∧ j ≠ lo}) → ℝ := fun i => x (e i).1 with hy
    set ι : Fin (Fintype.card {j // j ≠ up ∧ j ≠ lo}) → Fin n :=
      fun i => (e (Tuple.sort y i)).1 with hι
    have hinj : Function.Injective ι :=
      Subtype.val_injective.comp (e.injective.comp (Tuple.sort y).injective)
    refine ⟨_, ι, (Tuple.monotone_sort y).strictMono_of_injective ?_,
      fun i => (e _).2, fun j h1 h2 => ⟨(Tuple.sort y).symm (e.symm ⟨j, h1, h2⟩), by simp [hι]⟩,
      hinj⟩
    intro i i' ei
    have ei' : x (ι i) = x (ι i') := ei
    refine hinj (hzinj _ _ ?_)
    rw [hplace, hplace, ei', decide_eq_true (e _).2.2, decide_eq_true (e _).2.2]
  set col : Fin n → C := fun j => if j = up ∨ j = lo then (X.segmentLabel y₀).X else A with hcol
  have hcolin : ∀ i, col (ι i) = A := fun i => if_neg (by simp [(hιne i).1, (hιne i).2])
  set topl : List (Empty ⊕ Fin n) := List.ofFn fun i => Sum.inr (ι i) with htopl
  have htoplmap : topl.map (Sum.elim Empty.elim col) = List.replicate m A :=
    map_ofFn_eq_replicate _ _ fun i => hcolin i
  set pp : PlanePart X (chartBox δ) 1 n z w (fun j => decide (j ≠ lo)) col := {
    Coupon := Unit
    Inner := Empty
    colour := Empty.elim
    kind := fun _ => .boundaryVertex y₀
    corner := fun _ => o
    base := fun _ => u
    height := fun _ => v
    core := Empty.elim
    legs := fun _ b => if b then topl ++ [.inr up] else [.inr lo]
    morph := fun _ => Arrow.mk (boundaryFan A (X.segmentLabel y₀).X m)
    morph_left := fun _ => by simp [hcol, RibbonGraphB.tensorList]
    morph_right := fun _ => by
      simp only [if_true, List.map_append, htoplmap]
      simp [hcol]
    positive := fun _ => by simp [area, hu, hv]; positivity
    square_mem := fun _ => hU
    square_disjoint := fun c c' hne => absurd (Subsingleton.elim c c') hne
    core_smooth := fun r => r.elim
    core_mem := fun r => r.elim
    core_regular := fun r => r.elim
    core_injective := fun r => r.elim
    core_square := fun r => r.elim
    pt_mem := hzbox
    core_pt := fun r => r.elim
    legs_nodup := fun _ b => by
      cases b
      · simp
      · simp only [if_true, List.nodup_append, htopl]
        refine ⟨List.nodup_ofFn.2 (Sum.inr_injective.comp hιinj), List.nodup_singleton _, ?_⟩
        intro p hp p' hp'
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        rw [List.mem_singleton.1 hp']
        exact fun e => (hιne i).1 (Sum.inr_injective e)
    legs_unique := fun c c' _ _ _ _ => Subsingleton.elim c c'
    legs_out := fun _ b j hj => by
      cases b
      · simp at hj
        simp [hj]
      · simp only [if_true, List.mem_append, List.mem_singleton, htopl, List.mem_ofFn] at hj
        rcases hj with ⟨i, e⟩ | e
        · simp [← Sum.inr_injective e, (hιne i).2]
        · simp [Sum.inr_injective e, hBC.ne]
    slot_leg := fun j => ⟨(), by
      by_cases hj : j = lo
      · simp [hj]
      · rw [if_pos (decide_eq_true hj), List.mem_append, htopl, List.mem_ofFn]
        by_cases hju : j = up
        · exact Or.inr (by simp [hju])
        · obtain ⟨i, rfl⟩ := hιall j hju hj
          exact Or.inl ⟨i, rfl⟩⟩
    legs_attached := fun _ b => by
      cases b
      · refine ⟨[x lo], by simp [List.sortedLT_iff_pairwise],
          fun p hp => List.mem_singleton.1 hp ▸ hxI lo, ?_⟩
        simp only [Bool.false_eq_true, if_false, List.forall₂_cons, List.Forall₂.nil, and_true,
          Sum.elim_inr]
        exact ⟨by simpa using hplace lo, by simpa using hleave lo⟩
      · refine ⟨(List.ofFn fun i => x (ι i)) ++ [x up], ?_, ?_, ?_⟩
        · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
          refine ⟨List.pairwise_ofFn.2 fun i i' hii => hιx hii, List.pairwise_singleton _ _, ?_⟩
          intro p hp p' hp'
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
          rw [List.mem_singleton.1 hp', hx0 up (Or.inl rfl)]
          exact (hxlt _ (hιne i).1 (hιne i).2).2
        · intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
            exact hxI _
          · rw [List.mem_singleton.1 hp]
            exact hxI _
        · simp only [if_true, htopl]
          refine List.rel_append ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
          · rw [List.forall₂_iff_get]
            refine ⟨by simp, fun i hi hi' => ?_⟩
            simp only [List.get_eq_getElem, List.getElem_ofFn, Sum.elim_inr]
            exact ⟨by simpa [(hιne _).2] using hplace (ι ⟨i, by simpa using hi⟩),
              by simpa [(hιne _).2] using hleave (ι ⟨i, by simpa using hi⟩)⟩
          · simp only [Sum.elim_inr]
            exact ⟨by simpa [hBC.ne] using hplace up, by simpa [hBC.ne] using hleave up⟩ }
  have hppim : pp.image = affineSquare o u v '' unitSquare := by
    have : IsEmpty pp.Inner := inferInstanceAs (IsEmpty Empty)
    rw [PlanePart.image, iUnion_of_empty (fun r : pp.Inner => pp.core r '' Icc (0 : ℝ) 1),
      union_empty]
    show (⋃ _ : Unit, affineSquare o u v '' unitSquare) = _
    exact iUnion_const _
  have hbox : ∀ y ∈ unitSquare, Φ (affineSquare o u v y) ∈ O := fun y hy =>
    hΦO (mem_image_of_mem _ (hU hy))
  have hint : ∀ c : pp.Coupon, ∀ y ∈ unitSquare,
      Φ (pp.square c y) ∈ (𝓡∂ 2).interior X.carrier := fun _ y hy => by
    rw [← ModelWithCorners.compl_boundary]
    intro hy'
    have h1 : P.depth (Φ (affineSquare o u v y)) = 0 := (P.isCollar.1.eq_zero_iff _).2 hy'
    linarith [(hOp _ (hbox y hy)).1]
  set part := pp.toLocalPart hBC.drawing (fun z hz a b hab => hBC.positive z hz a b
    (by simpa using hab)) hint
  have himage : part.image = Φ '' (affineSquare o u v '' unitSquare) := by
    rw [← hppim]
    exact PlanePart.image_toLocalPart pp _ _ _
  have hpush : ∀ j, ∀ ρ ∈ Icc 0 (a j), P.push (W.rayCurve θ j ρ) ∈ part.image := fun j ρ hρ => by
    obtain ⟨y, hy, e⟩ := hinrect j ρ hρ
    rw [himage]
    exact ⟨γ j ρ, ⟨y, hy, e⟩,
      ((hBC.ray j).2.2 ρ ⟨hρ.1, hρ.2.trans (hra j).2⟩).1 (e ▸ hU hy)⟩
  have hptpush : ∀ j, Φ (z j) = P.push (W.rayCurve θ j (a j)) := fun j =>
    ((hBC.ray j).2.2 _ (hra j)).1 (hzbox j)
  have hbdry : ∀ j, W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier → j = up ∨ j = lo :=
    fun j => hBC.eq_up_or_lo ⟨(ha j).1.1, (ha j).1.2.le⟩
  have hyN : ∀ y, P.push y ∈ part.image → y ∈ N := fun y hy => by
    rw [himage] at hy
    obtain ⟨_, ⟨y', hy', rfl⟩, e⟩ := hy
    exact (hOp _ (hbox y' hy')).2.2.2 y e.symm
  refine ⟨{
    a := a
    pt := fun j => Φ (z j)
    vec := fun j => drawDeriv Φ (chartBox δ) (z j) (w j)
    out := fun j => decide (j ≠ lo)
    col := col
    part := part
    a_mem := fun j => ⟨(ha j).1.1, (ha j).1.2.trans_le hBC.radius.2⟩
    pt_eq := hptpush
    vec_eq := fun j => ⟨1, one_pos, by
      rw [one_smul]
      exact hBC.mfderivWithin_push_rayCurve (ha j).1 (hzbox j)⟩
    out_interior := ?_
    out_boundary := ?_
    image_subset := ?_
    meet := ?_
    connected := ?_
    covered := ?_
    coupon := fun c => ⟨?_, Or.inr ⟨Or.inl ?_, 1 / 2, by norm_num, ?_, ?_, ?_⟩⟩
    inner := fun r => r.elim
    module_bottom := ?_
    leg_bottom := fun c b x hk _ => by simp [part, pp, PlanePart.toLocalPart] at hk
    module_slot := ?_
    field := fun b hb' => absurd ⟨b, hb'.symm⟩ hq
    free := fun r => r.elim
    inner_times := fun r => r.elim
    fringe_eq := ?_
    fringe_same := fun r => r.elim
    ring_lt := ?_
    cut := ?_ }⟩
  · intro j hj
    have hjl : ¬(j = up ∨ j = lo) := fun e => by
      rw [← ModelWithCorners.compl_boundary] at hj
      exact hj (hBC.line j e _ (hra j)).2
    rw [not_or] at hjl
    simp [hcol, hjl.1, hjl.2, hqE]
  · intro j hj
    have hjl := hbdry j hj
    refine ⟨fun y hy => ?_, fun v' hv' => ?_⟩
    · rw [hlabel y (hyN _ (hy ▸ hpush j (a j) (right_mem_Icc.2 (hra j).1)))]
      simp [hcol, hjl]
    · exact hBC.positive_line hjl (hra j) (hzbox j) v' hv'
  · rw [himage]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨P.openReach_subset_reach le_rfl _ (hBC.subset _ (hU hy)), fun hzone => ?_⟩
    obtain ⟨b, hb'⟩ := mem_iUnion.1 hzone
    rw [P.openPart_eq_ring] at hb'
    exact (hOp _ (hbox y hy)).2.2.1 b
      (P.ring_mono ((Iio_subset_Iio (by linarith)).trans Iio_subset_Iic_self) hb')
  · intro y hy hyi
    rw [himage] at hyi
    obtain ⟨_, ⟨y', hy', rfl⟩, e⟩ := hyi
    rcases hBC.near y hy (e ▸ mem_image_of_mem _ (hU hy')) with e' | ⟨j, ρ, hρ, e'⟩
    · exact Or.inl e'
    refine Or.inr ⟨j, ρ, ⟨hρ.1, (ha j).2.2.2 ρ ⟨hρ.1.le, hρ.2⟩ ?_⟩, e'⟩
    rw [← ((hBC.ray j).2.2 ρ ⟨hρ.1.le, hρ.2⟩).2 _ (hU hy') (e.trans (congrArg P.push e')),
      (hsq y').2, abs_le]
    constructor <;> nlinarith [hy'.2.1, hy'.2.2]
  · rw [himage, image_image, show (fun y => Φ (affineSquare o u v y)) '' unitSquare ∩
      {x | 1 ≤ P.depth x} = (fun y => Φ (affineSquare o u v y)) '' (Icc 0 (1 / 2) ×ˢ Icc 0 1) from
      ?_]
    · refine ((convex_Icc (0 : ℝ) (1 / 2)).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image _
        ((hBC.drawing.smooth.continuousOn).comp
          (contDiff_affineSquare o u v).continuous.continuousOn fun y hy => hU ?_)
      exact ⟨⟨hy.1.1, hy.1.2.trans (by norm_num)⟩, hy.2⟩
    · ext p
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hd⟩
        refine ⟨y, ⟨⟨hy.1.1, ?_⟩, hy.2⟩, rfl⟩
        simp only [mem_ofPred_eq, hBC.depth_eq _ (hU hy), (hsq y).1] at hd
        nlinarith
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ unitSquare := ⟨⟨hy.1.1, hy.1.2.trans (by norm_num)⟩, hy.2⟩
        refine ⟨⟨y, hy', rfl⟩, ?_⟩
        show 1 ≤ P.depth _
        rw [hBC.depth_eq _ (hU hy'), (hsq y).1]
        nlinarith [hy.1.2]
  · intro y hy hyb
    rcases exists_rayCurve_of_mem h (hG hyb) (W.openPart_subset_carrier hy) with
      e | ⟨j, ρ, hρ, e⟩
    · refine Or.inl ?_
      rw [e, himage, ← hBC.zero]
      exact mem_image_of_mem _ (hrect 0 (by simpa using hL.le) (by simpa using hH.le))
    rcases le_total ρ (a j) with hle | hle
    · exact Or.inl (e ▸ hpush j ρ ⟨hρ.1.le, hle⟩)
    · exact Or.inr ⟨j, ρ, ⟨hle, hρ.2⟩, e⟩
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩
    exact (hOp _ (hbox y hy)).2.1
  · refine ⟨y₀, rfl, .inr lo, .inr up, topl, rfl, rfl, by simp [hcol], by simp [hcol], ?_, ?_⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hcolin i
    · exact congrArg (fun i => Arrow.mk (boundaryFan A (X.segmentLabel y₀).X i))
        (show topl.length = m by simp [htopl]).symm
  · intro y hy
    have he : P.depth (part.plaque c y) = 1 - L * (2 * y.1 - 1) := by
      show P.depth (Φ (affineSquare o u v y)) = _
      rw [hBC.depth_eq _ (hU hy), (hsq y).1]
    rw [he]
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
    · nlinarith
    · rw [e]; ring
    · nlinarith
    · nlinarith
  · intro y hk
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hy : y₀ = y := by simpa [part, pp, PlanePart.toLocalPart] using hk
    rw [← hy]
    show P.proj (Φ (affineSquare o u v (1 / 2, 1 / 2))) = W.centrePt
    rw [show affineSquare o u v (1 / 2, 1 / 2) = 0 from ?_, hBC.zero, (P.push_boundary _ hb).2]
    obtain ⟨e0, e1⟩ := hsq (1 / 2, 1 / 2)
    ext i
    fin_cases i
    · exact e0.trans (by simp)
    · exact e1.trans (by simp)
  · intro y hy
    have := (hOp _ (hbox y hy)).1
    exact lt_of_lt_of_le' this (by linarith)
  · intro c x _ hx'
    obtain rfl : Sum.inr lo = x := Option.some.inj hx'
    exact (hBC.line lo (Or.inr rfl) _ (hra lo)).2
  · intro j _ hout
    refine ⟨(), trivial, ?_⟩
    have : j = lo := by simpa using hout
    rw [this]
    rfl
  · intro y hy hyr
    refine ⟨fun hyi => ?_, fun htr => absurd htr (hK₁.notMem_trace_of_marks hfar hy hyr ?_)⟩
    · rw [himage] at hyi
      obtain ⟨_, ⟨y', hy', rfl⟩, rfl⟩ := hyi
      linarith [(P.collarRing_reach hK₁ hfar hy hyr).1, (hOp _ (hbox y' hy')).1]
    · intro b hbW _
      exact hq ⟨b, hmarks ⟨Or.inr ⟨b, rfl⟩, hbW⟩⟩
  all_goals
    intro b hb'
    have hi := X.bulkPt_interior b
    rw [← hb', ← ModelWithCorners.compl_boundary] at hi
    exact absurd hb hi

end DefectTQFT.FRS

end

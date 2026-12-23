/-
The two graphs between which the used part of a planar block lies.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Halves
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Profile
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.UsedPicture

/-!
# The ends of a planar block

After the motion that deepens the cones, the used cones and tubes of a planar block are exactly
what lies strictly between two continuous graphs over the plane.

## Main definitions

* `Canon.CraneYetter.planePoint`: a point of the plane of the block in space;
* `Canon.CraneYetter.BlockEnds`: the properties of the two graphs;

## Main results

* `Canon.CraneYetter.exists_usedEnds`: the graphs;
* `Canon.CraneYetter.closure_modelCone`: a cone with its boundary;
* `Canon.CraneYetter.BlockEnds.mem_used_iff`: what lies between them.
-/

open Set Real Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point of the plane of a block in space. -/
def planePoint (x : ℝ × ℝ) : E := !₂[x.1, x.2, 0]

@[simp]
theorem groundPoint_planePoint (x : ℝ × ℝ) : groundPoint (planePoint x) = x := by
  simp [groundPoint, planePoint]

theorem eq_planePoint_iff {p : E} {x : ℝ × ℝ} :
    p = planePoint x ↔ groundPoint p = x ∧ p 2 = 0 := by
  constructor
  · rintro rfl; simp [planePoint, groundPoint]
  · rintro ⟨rfl, h⟩; ext i; fin_cases i <;> simp [planePoint, groundPoint, h]

/-- The graphs over the plane between which the deepened cones at the fingers `K` and the lowered
tubes of the arcs `J` lie. -/
structure BlockEnds (B : BlockArcs) (K : Finset (Fin 5)) (J : Finset (Fin 10))
    (g : Bool → ℝ × ℝ → ℝ) : Prop where
  continuous : ∀ b, Continuous (g b)
  le : ∀ x, g false x ≤ g true x
  near : ∀ k ∈ K, ∀ x : ℝ × ℝ, |x.1 - 16 * (k : ℕ)| ≤ 1 → 23 ≤ x.2 → ∀ b,
    g b x = nodeEnd (usedSlots B J k) b (x.1 - 16 * (k : ℕ)) x.2
  strip : ∀ j ∈ J, ∀ q ∈ stripBox, (stripPoint B j q).2 ≤ 383 / 16 → ∀ b,
    g b (stripPoint B j q) = B.arc j q.1 2 +
      sideSign b * max (stripHeight B j q) (blockCap K b (stripPoint B j q))
  cap_eq : ∀ j ∈ J, ∀ q ∈ stripBox, blockCap K false (stripPoint B j q) ≤ stripHeight B j q →
    blockCap K true (stripPoint B j q) = blockCap K false (stripPoint B j q)
  free : ∀ x, g false x = g true x ↔ x ∈ blockFree B K J
  far : ∀ x : ℝ × ℝ, 25 ≤ x.2 → ∀ b, g b x = 0

theorem blockCap_nonneg (K : Finset (Fin 5)) (up : Bool) (x : ℝ × ℝ) : 0 ≤ blockCap K up x :=
  Finset.sum_nonneg fun k _ => by
    cases up
    exacts [capLow_nonneg _ _, (capLow_nonneg _ _).trans (capLow_le_capHigh _ _)]

theorem blockCap_false_le_true (K : Finset (Fin 5)) (x : ℝ × ℝ) :
    blockCap K false x ≤ blockCap K true x :=
  Finset.sum_le_sum fun _ _ => capLow_le_capHigh _ _

/-- Near a finger or not. -/
theorem near_or_far (K : Finset (Fin 5)) (x : ℝ × ℝ) :
    (∃ k ∈ K, |x.1 - 16 * (k : ℕ)| ≤ 1 ∧ 23 ≤ x.2) ∨
      ∀ k ∈ K, 23 ≤ x.2 → 1 < |x.1 - 16 * (k : ℕ)| := by
  by_cases h : ∃ k ∈ K, |x.1 - 16 * (k : ℕ)| ≤ 1 ∧ 23 ≤ x.2
  · exact .inl h
  · exact .inr fun k hk hy => not_le.1 fun h' => h ⟨k, hk, h', hy⟩

/-- **The graphs.** -/
theorem exists_usedEnds {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)}
    (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) (hinj : HasPlanarShadows B J) :
    ∃ g, BlockEnds B K J g := by
  obtain ⟨H, M, hH, hM, hHq, hH0, hMq, hnear, hfar⟩ := exists_blockProfile hJK hinj
  have hnn : ∀ x, 0 ≤ H x := fun x => by
    by_cases h : ∀ j ∈ J, ∀ q ∈ stripBox, stripPoint B j q ≠ x
    · rw [hH0 x h]
    · simp only [not_forall, not_not] at h
      obtain ⟨j, hj, q, hq, rfl⟩ := h
      rw [hHq j hj q hq]
      exact stripHeight_nonneg B j q
  have hcap : ∀ x, blockCap K false x ≤ H x → blockCap K true x = blockCap K false x := by
    intro x hx
    rcases near_or_far K x with ⟨k, hk, h, hy⟩ | h
    · rw [(hnear k hk x h hy).1, blockCap_of_near hk h false] at hx
      rw [blockCap_of_near hk h true, blockCap_of_near hk h false]
      exact capHigh_eq_capLow _ hx
    · rw [blockCap_eq_zero h true, blockCap_eq_zero h false]
  refine ⟨fun b x => M x + sideSign b * max (H x) (blockCap K b x),
    fun b => hM.add (continuous_const.mul (hH.max (continuous_blockCap K b))), fun x => ?_,
    fun k hk x h hy b => ?_, fun j hj q hq hy b => ?_, fun j hj q hq h => ?_, fun x => ?_,
    fun x hy b => ?_⟩
  · simp only [sideSign, cond_true, cond_false]
    linarith [le_max_left (H x) (blockCap K true x), le_max_left (H x) (blockCap K false x), hnn x]
  · obtain ⟨h1, h2⟩ := hnear k hk x h hy
    simp only [h1, h2, blockCap_of_near hk h]
    cases b <;> simp [nodeEnd, sideSign]; ring
  · simp only [hHq j hj q hq, hMq j hj q hq hy]
  · exact hcap _ (by rwa [hHq j hj q hq])
  · have h0 := blockCap_nonneg K false x
    have hn := hnn x
    constructor
    · intro e
      simp only [sideSign, cond_true, cond_false] at e
      have hz : H x = 0 ∧ blockCap K false x = 0 :=
        ⟨by linarith [le_max_left (H x) (blockCap K true x), le_max_left (H x) (blockCap K false x)],
          by linarith [le_max_left (H x) (blockCap K true x),
            le_max_right (H x) (blockCap K false x)]⟩
      refine ⟨hz.2, fun j hj q hq hx => ?_⟩
      rw [← hHq j hj q hq, hx, hz.1]
    · rintro ⟨hc, hs⟩
      have hz : H x = 0 := by
        by_cases h : ∀ j ∈ J, ∀ q ∈ stripBox, stripPoint B j q ≠ x
        · exact hH0 x h
        · simp only [not_forall, not_not] at h
          obtain ⟨j, hj, q, hq, rfl⟩ := h
          rw [hHq j hj q hq, hs j hj q hq rfl]
      have := hcap x (by linarith)
      simp [sideSign, hz, hc, this]
  · have hcz : blockCap K b x = 0 := Finset.sum_eq_zero fun k _ => by
      have hs : capShare (x.1 - 16 * ((k : ℕ) : ℝ)) x.2 = 0 := by
        rw [capShare, if_neg (by linarith), show coneRadiusAt x.2 = 0 from max_eq_left (by linarith),
          sqrt_eq_zero'.2 (by nlinarith [sq_nonneg (x.1 - 16 * ((k : ℕ) : ℝ))]), zero_div]
      cases b <;> simp [capLow, capHigh, hs]
    have hz : H x = 0 := hH0 x fun j _ q hq e => by
      have := snd_stripPoint_le B j hq
      rw [e] at this
      linarith
    simp [hfar x hy, hz, hcz]

/-- A cone with its boundary is its closure. -/
theorem closure_modelCone (k : Fin 5) :
    closure (modelCone k) = modelCone k ∪ modelConeBoundary k := by
  have hfp : Continuous (fingerPoint k) := by
    unfold fingerPoint
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  set C : Set (ℂ × ℝ) := {x | ‖x.1‖ ≤ -x.2 - 1 / 2 ∧ -x.2 ≤ 1} with hC
  have hCc : IsCompact C := by
    refine (((ProperSpace.isCompact_closedBall (0 : ℂ) (1 / 2)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 0))).of_isClosed_subset ?_ ?_)
    · exact (isClosed_le (continuous_fst.norm : Continuous fun x : ℂ × ℝ => ‖x.1‖)
        (continuous_snd.neg.sub continuous_const)).inter
        (isClosed_le continuous_snd.neg continuous_const)
    · rintro x ⟨h1, h2⟩
      have := norm_nonneg x.1
      exact ⟨by simp; linarith, by linarith, by linarith⟩
  have hsub : openConeModel false ∪ coneBoundaryModel false = C := by
    ext x
    simp only [hC, openConeModel, coneBoundaryModel, sideSign, cond_false, mem_union, mem_ofPred_eq,
      neg_mul, one_mul]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
      exacts [⟨h1.le, h2.le⟩, ⟨h1, h2⟩]
    · rintro ⟨h1, h2⟩
      rcases h1.eq_or_lt with e | h1'
      · exact .inr ⟨h1, h2, .inl e⟩
      rcases h2.eq_or_lt with e | h2'
      · exact .inr ⟨h1, h2, .inr e⟩
      · exact .inl ⟨h1', h2'⟩
  rw [modelCone, modelConeBoundary, ← image_union, hsub]
  refine (closure_minimal (image_mono ?_) (hCc.image hfp).isClosed).antisymm ?_
  · exact hsub ▸ subset_union_left
  refine (image_mono fun x hx => ?_).trans (image_closure_subset_closure_image hfp)
  have hpath : Continuous fun t : ℝ => ((1 - t) • x.1, (1 - t) * x.2 - t * (3 / 4)) := by fun_prop
  have hmem : MapsTo (fun t : ℝ => ((1 - t) • x.1, (1 - t) * x.2 - t * (3 / 4))) (Ioc 0 1)
      (openConeModel false) := fun t ⟨h0, h1⟩ => by
    obtain ⟨a, b⟩ := hx
    simp only [openConeModel, sideSign, cond_false, mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 h1)]
    constructor <;> nlinarith
  have := hmem.closure hpath (x := (0 : ℝ))
    (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_smul, one_mul, zero_mul, Prod.mk.eta] at this
  exact this

/-- A tube above the box in the coordinates along its finger. -/
theorem exists_upright_of_mem {B : BlockArcs} {J : Finset (Fin 10)} {j : Fin 10} (hj : j ∈ J)
    {k : Fin 5} {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) {P : E} (hP : ribbonTube (B.arc j) p = P)
    (hx : |P 0 - 16 * (k : ℕ)| ≤ 1) (hy : 23 ≤ P 1) :
    ∃ e m, B.endAt j e = (k, m) ∧ m ∈ usedSlots B J k ∧ p.1 = uprightParam e (P 1) ∧
      P 0 - 16 * (k : ℕ) - (strandPlace m).1 = (strandShift e p.2).1 ∧
      P 2 - (strandPlace m).2 = (strandShift e p.2).2 := by
  have hre := (Complex.abs_re_le_norm p.2).trans hp
  obtain ⟨e, he⟩ := exists_uprightParam B j (p := p) (by linarith) (by rw [hP]; linarith)
  rw [hP] at he
  have h := ribbonTube_upright B j e (y := P 1) (by linarith) p.2
  rw [← he, Prod.mk.eta, hP] at h
  have h0 : P 0 = _ := congrArg (fun v : E => v 0) h
  have h2 : P 2 = _ := congrArg (fun v : E => v 2) h
  simp at h0 h2
  have hk : (B.endAt j e).1 = k := by
    refine finger_unique (x := P 0) ?_ hx
    refine (abs_slot_lt (B.endAt j e).2 (x := P 0 - 16 * ((B.endAt j e).1 : ℕ)) ?_).le.trans
      (by norm_num)
    rw [h0, show ∀ a b c : ℝ, a + b + c - a - b = c by intros; ring, abs_strandShift_fst]
    exact mul_le_of_le_one_right (by norm_num [tubeRadius]) hre
  refine ⟨e, (B.endAt j e).2, Prod.ext hk rfl,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, e, Prod.ext hk rfl⟩, he, ?_, ?_⟩
  · rw [h0, hk]; ring
  · rw [h2]; ring

/-- Up to the tops of the strips a parameter of a strip point is in the box of the strip. -/
theorem mem_stripBox_of_le (B : BlockArcs) (j : Fin 10) {q : ℝ × ℝ} (ha : |q.2| ≤ 1)
    (hy : (stripPoint B j q).2 ≤ 383 / 16 + 1 / 1000) : q ∈ stripBox := by
  obtain ⟨s, a⟩ := q
  refine ⟨?_, abs_le.1 ha⟩
  rcases le_or_gt s 0 with h | h
  · simp [stripPoint, groundPoint, (B.ribbonTube_eq j s _).1 h] at hy
    constructor <;> simp only <;> linarith
  rcases le_or_gt 1 s with h' | h'
  · simp [stripPoint, groundPoint, (B.ribbonTube_eq j s _).2 h'] at hy
    constructor <;> simp only <;> linarith
  · constructor <;> simp only <;> linarith

theorem stripHeight_of_le (B : BlockArcs) (j : Fin 10) {q : ℝ × ℝ}
    (hy : (stripPoint B j q).2 ≤ 383 / 16) :
    stripHeight B j q = tubeRadius * √(1 - q.2 ^ 2) := by
  rw [stripHeight, show unitClamp (1000 * (383 / 16 + 1 / 1000 - (stripPoint B j q).2)) = 1 by
    simp only [unitClamp]; rw [min_eq_left (by linarith)]; simp, mul_one]

/-- Where the motion pushes nothing. -/
theorem deepen_symm_of_far {K : Finset (Fin 5)} {Ψ : E ≃ₜ E}
    (hΨ : ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2]) {v : E}
    (h : ∀ k ∈ K, 23 ≤ v 1 → 1 < |v 0 - 16 * (k : ℕ)|) : Ψ.symm v = v := by
  rw [Homeomorph.symm_apply_eq, hΨ]
  have : fingerPush K v = 0 := by
    rcases lt_or_ge (v 1) 23 with hy | hy
    · exact fingerPush_of_low (by linarith)
    · exact fingerPush_of_far fun k hk => by linarith [h k hk hy]
  ext i; fin_cases i <;> simp [this]

/-- The motion moves along the fingers, and down. -/
theorem deepen_symm_apply {K : Finset (Fin 5)} {Ψ : E ≃ₜ E}
    (hΨ : ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2]) (v : E) :
    Ψ.symm v 0 = v 0 ∧ Ψ.symm v 2 = v 2 ∧ v 1 ≤ Ψ.symm v 1 := by
  obtain ⟨p, rfl⟩ := Ψ.surjective v
  rw [Ψ.symm_apply_apply, hΨ]
  have := Finset.sum_nonneg (s := K) fun k _ => capPush_nonneg (p 0 - 16 * (k : ℕ)) (p 1) (p 2)
  simp [fingerPush, this]

/-- **The used part lies between the graphs.** -/
theorem BlockEnds.mem_used_iff {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)}
    {g : Bool → ℝ × ℝ → ℝ} (hg : BlockEnds B K J g) (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K)
    {Ψ : E ≃ₜ E} (hΨ : ∀ p, Ψ p = !₂[p 0, p 1 - fingerPush K p, p 2]) (v : E) :
    Ψ.symm v ∈ (⋃ k ∈ (K : Set (Fin 5)), modelCone k) ∪ B.usedTubes J ↔
      v ∈ betweenGraphs (g false) (g true) := by
  obtain ⟨h0, h2, h1⟩ := deepen_symm_apply hΨ v
  rcases near_or_far K (groundPoint v) with ⟨k, hk, hx, hy⟩ | hfar
  · simp only [groundPoint] at hx hy
    obtain ⟨hcone, hcut⟩ := deepen_mem_iff hΨ hk v hx
    set x := v 0 - 16 * ((k : ℕ) : ℝ) with hxdef
    have hiff := (hcone.trans (mem_deepCone_iff x (v 1) (v 2)))
    set S := usedSlots B J k
    have hL := capLow_nonneg x (v 1)
    have hLH := capLow_le_capHigh x (v 1)
    have hh := slotHeight_nonneg S x (v 1)
    simp only [betweenGraphs, mem_ofPred_eq, groundPoint, hg.near k hk (v 0, v 1) hx hy, nodeEnd,
      Bool.false_eq_true, if_false, if_true, ← hxdef]
    have hdisc : ∀ m, |x - (strandPlace m).1| ≤ tubeRadius → v 1 ≤ 383 / 16 →
        m ∈ S → slotHeight S x (v 1) =
          √(tubeRadius ^ 2 - (x - (strandPlace m).1) ^ 2) ∧ capCentre x (v 1) = (strandPlace m).2 := by
      intro m hd hyc hm
      refine ⟨?_, by rw [capCentre, if_pos hyc, capMiddle_strand m hd]⟩
      rw [slotHeight_of_mem hm hd,
        show unitClamp (1000 * (383 / 16 + 1 / 1000 - v 1)) = 1 by
          simp only [unitClamp]; rw [min_eq_left (by linarith)]; simp, mul_one,
        show tubeRadius ^ 2 - (x - (strandPlace m).1) ^ 2 =
          tubeRadius ^ 2 * (1 - ((x - (strandPlace m).1) / tubeRadius) ^ 2) by
            simp only [tubeRadius]; ring,
        sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num [tubeRadius])]
    constructor
    · rintro (hc | ⟨hcy, j, hj, p, hp, hP⟩)
      · obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hc
        have hd := ((mem_modelCone_iff l _).1 hl).1
        obtain rfl : l = k := by
          refine finger_unique (x := v 0) ?_ hx
          rw [h0] at hd
          refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (Ψ.symm v 2)]
        obtain ⟨a, b⟩ := hiff.1 hl
        exact ⟨by linarith [le_max_right (slotHeight S x (v 1)) (capLow x (v 1))],
          by linarith [le_max_right (slotHeight S x (v 1)) (capHigh x (v 1))]⟩
      · obtain ⟨e, m, -, hm, -, e0, e2⟩ :=
          exists_upright_of_mem hj hp.le hP (by rwa [h0]) (by linarith)
        rw [h0, ← hxdef] at e0
        rw [h2] at e2
        have hsq := norm_strandShift e p.2
        rw [← e0, ← e2] at hsq
        have hlt : (x - (strandPlace m).1) ^ 2 + (v 2 - (strandPlace m).2) ^ 2 <
            tubeRadius ^ 2 := by
          rw [hsq]
          exact mul_lt_of_lt_one_left (by norm_num [tubeRadius])
            ((sq_lt_one_iff₀ (norm_nonneg _)).2 hp)
        have hd : |x - (strandPlace m).1| ≤ tubeRadius :=
          abs_le_of_sq_le_sq (by nlinarith) (by norm_num [tubeRadius])
        obtain ⟨eh, ec⟩ := hdisc m hd (h1.trans (by linarith)) hm
        rw [ec]
        have habs : |v 2 - (strandPlace m).2| < slotHeight S x (v 1) := by
          rw [eh, lt_sqrt (abs_nonneg _), sq_abs]
          linarith
        obtain ⟨a, b⟩ := abs_lt.1 habs
        exact ⟨by linarith [le_max_left (slotHeight S x (v 1)) (capLow x (v 1))],
          by linarith [le_max_left (slotHeight S x (v 1)) (capHigh x (v 1))]⟩
    · rintro ⟨ha, hb⟩
      by_cases hin : capCentre x (v 1) - capLow x (v 1) < v 2 ∧
          v 2 < capCentre x (v 1) + capHigh x (v 1)
      · exact .inl (mem_iUnion₂.2 ⟨k, hk, hiff.2 hin⟩)
      have hbig : capLow x (v 1) < slotHeight S x (v 1) ∧
          |v 2 - capCentre x (v 1)| < slotHeight S x (v 1) := by
        rw [abs_lt]
        rcases not_and_or.1 hin with hn | hn <;> rw [not_lt] at hn
        · have : capLow x (v 1) < slotHeight S x (v 1) := by
            by_contra! h
            rw [max_eq_right h] at ha
            linarith
          rw [max_eq_left this.le] at ha
          exact ⟨this, by linarith, by linarith⟩
        · have : capHigh x (v 1) < slotHeight S x (v 1) := by
            by_contra! h
            rw [max_eq_right h] at hb
            linarith
          rw [max_eq_left this.le] at hb
          exact ⟨by linarith, by linarith, by linarith⟩
      have hyc : v 1 < 383 / 16 := not_le.1 fun h => by linarith [slotHeight_le_capLow S x h, hbig.1]
      obtain ⟨m, hm, hd⟩ : ∃ m ∈ S, |x - (strandPlace m).1| < tubeRadius :=
        (slotHeight_cases S x (v 1)).resolve_left fun h => by linarith [hbig.1]
      obtain ⟨eh, ec⟩ := hdisc m hd.le hyc.le hm
      have hlow : v 1 ≤ 383 / 16 - capDepth x (v 2) := by
        by_contra! h
        have hdep : 0 < capDepth x (v 2) := by linarith
        have hdisc' : x ^ 2 + v 2 ^ 2 < (3 / 80) ^ 2 :=
          not_le.1 fun h' => hdep.ne' (capDepth_eq_zero h')
        refine hin ((mem_deepCone_iff x (v 1) (v 2)).1 ⟨hdisc', h, ?_⟩)
        have := le_max_left (0 : ℝ) (5 / 6 * (3 / 80 - √(x ^ 2 + v 2 ^ 2)))
        simp only [coneTop]
        linarith
      obtain ⟨j, hj, e, he⟩ := (Finset.mem_filter.1 hm).2
      obtain ⟨w, hw, hwn⟩ := exists_strandShift e (x - (strandPlace m).1)
        (v 2 - (strandPlace m).2)
      refine .inr ⟨by linarith [hcut.2 hlow], j, hj, (uprightParam e (Ψ.symm v 1), w), ?_, ?_⟩
      · have hlt : (x - (strandPlace m).1) ^ 2 + (v 2 - (strandPlace m).2) ^ 2 <
            tubeRadius ^ 2 := by
          have h' := hbig.2
          rw [ec, eh, lt_sqrt (abs_nonneg _), sq_abs] at h'
          linarith
        rw [← hwn, mul_lt_iff_lt_one_left (by norm_num [tubeRadius])] at hlt
        exact (sq_lt_one_iff₀ (norm_nonneg _)).1 hlt
      · rw [ribbonTube_upright B j e (by linarith), he, hw]
        ext i
        fin_cases i <;> simp [h0, h2, hxdef]
  · have hv := deepen_symm_of_far hΨ (v := v) hfar
    rw [hv]
    have hcap := fun b => blockCap_eq_zero hfar b
    have hnotcone : v ∉ ⋃ k ∈ (K : Set (Fin 5)), modelCone k := fun hc => by
      obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hc
      obtain ⟨hd, hy, -⟩ := (mem_modelCone_iff l v).1 hm
      have := hfar l hl (show 23 ≤ v 1 by linarith)
      have h' : |v 0 - 16 * (l : ℕ)| ≤ 3 / 80 :=
        abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v 2)]) (by norm_num)
      simp only [groundPoint] at this
      linarith
    simp only [mem_union, hnotcone, false_or, betweenGraphs, mem_ofPred_eq]
    constructor
    · rintro ⟨hc, j, hj, ⟨s, w⟩, hw, rfl⟩
      have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw.le
      have hgr := groundPoint_ribbonTube B j s w
      have hy' : (stripPoint B j (s, w.re)).2 ≤ 383 / 16 := by
        rw [← hgr]; simp only [groundPoint]; linarith
      have hbox := mem_stripBox_of_le B j (q := (s, w.re)) hre (by linarith)
      rw [hgr] at hcap ⊢
      rw [hg.strip j hj _ hbox hy', hg.strip j hj _ hbox hy', hcap, hcap,
        max_eq_left (stripHeight_nonneg B j _), stripHeight_of_le B j hy',
        ribbonTube_apply_two]
      have him : |w.im| < √(1 - w.re ^ 2) := by
        rw [lt_sqrt (abs_nonneg _), sq_abs]
        have := (sq_lt_one_iff₀ (norm_nonneg w)).2 hw
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        nlinarith
      obtain ⟨a, b⟩ := abs_lt.1 him
      simp only [sideSign, cond_false, cond_true, tubeRadius]
      constructor <;> linarith
    · rintro ⟨ha, hb⟩
      have hne : groundPoint v ∉ blockFree B K J := fun h => by
        rw [(hg.free _).2 h] at ha
        linarith
      simp only [blockFree, mem_ofPred_eq, hcap, true_and, not_forall] at hne
      obtain ⟨j, hj, q, hq, hx, hpos⟩ := hne
      have hy' : (stripPoint B j q).2 ≤ 383 / 16 := by
        by_contra! hyc
        obtain ⟨e, -, -, hcol⟩ := exists_column B hj (q := q) (by linarith [abs_le.2 hq.2])
          (by linarith)
        have hd := hcol.trans_le (mul_le_of_le_one_right (by norm_num [tubeRadius]) (abs_le.2 hq.2))
        have := hfar _ (hJK j hj e) (show 23 ≤ (groundPoint v).2 by rw [← hx]; linarith)
        rw [← hx] at this
        linarith [abs_slot_lt _ hd]
      rw [← hx] at ha hb
      rw [hg.strip j hj q hq hy', show blockCap K _ (stripPoint B j q) = 0 from hx ▸ hcap _,
        max_eq_left (stripHeight_nonneg B j q), stripHeight_of_le B j hy'] at ha hb
      simp only [sideSign, cond_false, cond_true] at ha hb
      refine ⟨(hx ▸ hy' : (groundPoint v).2 ≤ 383 / 16).trans (by norm_num), j, hj,
        (q.1, ⟨q.2, (v 2 - B.arc j q.1 2) / tubeRadius⟩), ?_, ?_⟩
      · have : |(v 2 - B.arc j q.1 2) / tubeRadius| < √(1 - q.2 ^ 2) := by
          rw [abs_div, abs_of_pos (show (0 : ℝ) < tubeRadius by norm_num [tubeRadius]),
            div_lt_iff₀ (by norm_num [tubeRadius]), abs_lt]
          constructor <;> linarith
        rw [lt_sqrt (abs_nonneg _), sq_abs] at this
        refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith
      · have hgr := groundPoint_ribbonTube B j q.1 ⟨q.2, (v 2 - B.arc j q.1 2) / tubeRadius⟩
        rw [hx] at hgr
        simp only [groundPoint, Prod.ext_iff] at hgr
        ext i
        fin_cases i
        · exact hgr.1
        · exact hgr.2
        · show ribbonTube _ _ 2 = v 2
          rw [ribbonTube_apply_two]
          simp only [tubeRadius]
          ring

end Canon.CraneYetter

end

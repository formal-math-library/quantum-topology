/-
The sheets of the lifts of the loops of a layout in strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripPlaces

/-!
# The sheets of the lifted loops

A lift of a connected plane set off the upper arcs stays on one sheet.  The boundary of the disc
of a gap is cut by the two axes into four corners; at each cut it crosses an upper arc near an end
of it, so a lift changes its sheet there, as the named sheets do.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_eqOn_onSheet`: the sheet of a connected lift.
* `FloerAnalysis.BDC.StripLayout.gapLift_eq`: the sheets along the loop of a gap.
-/

open Set Metric Topology Manifold BranchedCover BranchedCover.BridgeModel Manifold3

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (s : Fin 2 → C(L.data.upperOff, Y))

open scoped Classical in
/-- The value of a sheet over a point of a strip. -/
def onSheet (i : Fin 2) (x : X) (z : ℂ) : Y :=
  if h : L.stripPoint x z ∈ L.data.upperOff then s i ⟨_, h⟩ else s i ⟨_, L.pole_mem_upperOff⟩

theorem onSheet_eq (i : Fin 2) {x : X} {z : ℂ} (h : L.stripPoint x z ∈ L.data.upperOff) :
    L.onSheet s i x z = s i ⟨_, h⟩ := by
  rw [onSheet, dif_pos h]

variable {s} (hs : ∀ i x, π (s i x) = (x : sphere _ _)) (hne : ∀ x, s 0 x ≠ s 1 x)

include hne in
theorem sheet_injective (x : L.data.upperOff) : Function.Injective fun i => s i x := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h (hne x)
    | exact absurd h.symm (hne x)

include hs hne in
theorem notMem_carrier (hπ : IsDoubleBranchedCover π L.data.carrier) (x : L.data.upperOff) :
    (x : sphere _ _) ∉ L.data.carrier := fun hx => by
  obtain ⟨y, hy, huniq⟩ := existsUnique_of_mem hπ hx
  exact hne x ((huniq _ (hs 0 x)).trans (huniq _ (hs 1 x)).symm)

include hs hne in
/-- **A connected lift stays on one sheet.** -/
theorem exists_eqOn_onSheet [T2Space Y] (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) {x : X} {S : Set ℂ}
    (hS : IsPreconnected S) {z₀ : ℂ} (hz₀ : z₀ ∈ S)
    (hoff : ∀ z ∈ S, L.stripPoint x z ∈ L.data.upperOff) {τ : ℂ → Y} (hτ : ContinuousOn τ S)
    (hτp : ∀ z ∈ S, π (τ z) = L.stripPoint x z) :
    ∃ i, EqOn τ (L.onSheet s i x) S := by
  obtain ⟨i, hi⟩ := hall (τ z₀) (by rw [hτp z₀ hz₀]; exact hoff z₀ hz₀)
  have hcont : ContinuousOn (L.onSheet s i x) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ((s i).continuous.comp
      (?_ : Continuous fun z : S => (⟨_, hoff z z.2⟩ : L.data.upperOff))) fun z =>
        (L.onSheet_eq s i (hoff z z.2)).symm
    exact ((continuous_equatorPoint.comp (L.place x).continuous).comp
      continuous_subtype_val).subtype_mk _
  refine ⟨i, lifts_eqOn hπ hS hτ hcont (fun z hz => ?_) (fun z hz => ?_) hz₀ ?_⟩
  · rw [hτp z hz, L.onSheet_eq s i (hoff z hz), hs]
  · rw [hτp z hz]
    exact L.notMem_carrier hs hne hπ ⟨_, hoff z hz⟩
  · rw [L.onSheet_eq s i (hoff z₀ hz₀)]
    convert hi.symm using 3
    exact (hτp z₀ hz₀).symm

theorem parity_flip (m : ℕ) : parity (m + 1) = 1 - parity m := by
  apply Fin.ext
  simp only [parity, Fin.sub_def, Fin.val_one]
  omega

theorem eq_one_sub {i j : Fin 2} (h : i ≠ j) : i = 1 - j := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The place on the ray of an exit at which the loop of the gap crosses it. -/
def exitTime : Fin 4 → ℝ :=
  ![1 / 5, 1 / 5, 1 / 5, 3 / 10]

/-- The point at height `t` of the loop of the gap about a crossing with the upper arcs. -/
def exitPoint (k : Fin 4) (t : ℝ) : ℂ :=
  (gapExit k).1 + (gapExit k).2 * ⟨exitTime k, t⟩

theorem exitPoint_mem_gapRim (k : Fin 4) {t : ℝ} (ht : |t| ≤ 1 / 10) :
    exitPoint k t ∈ gapRim := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [mem_gapRim]
  fin_cases k <;> simp [exitPoint, exitTime, gapExit] <;> norm_num <;> constructor <;> linarith

theorem gapExit_snd_ne_zero (k : Fin 4) : (gapExit k).2 ≠ 0 := by
  fin_cases k <;> simp [gapExit]

theorem exists_gapExit_eq_lowerEnd (e : ℤˣ) (n : ℕ) (k : Fin 4) :
    ∃ (r : LowerRole n) (b : Bool), (gapExit k).1 = lowerEnd e r b := by
  fin_cases k
  · exact ⟨.gap, false, by simp [gapExit, lowerEnd]⟩
  · exact ⟨.cross, false, by simp [gapExit, lowerEnd]⟩
  · exact ⟨.cross, true, by simp [gapExit, lowerEnd]⟩
  · exact ⟨.leg 0, true, Complex.ext (by simp [gapExit, lowerEnd]) (by simp [gapExit, lowerEnd])⟩

include hs hne in
/-- A lift changes its sheet where the loop of a gap crosses an upper arc. -/
theorem gapLift_flip [T2Space Y] (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) {x : X} {τ : ℂ → Y}
    (hτ : ContinuousOn τ gapRim) (hτp : ∀ z ∈ gapRim, π (τ z) = L.stripPoint x z) (k : Fin 4) :
    ∃ j, τ (exitPoint k (1 / 20)) = L.onSheet s j x (exitPoint k (1 / 20)) ∧
      τ (exitPoint k (-(1 / 20))) = L.onSheet s (1 - j) x (exitPoint k (-(1 / 20))) := by
  classical
  set x₀ := exitTime k
  have hx₀ : 1 / 10 ≤ x₀ ∧ x₀ + 1 / 10 ≤ 2 / 5 := by
    fin_cases k <;> norm_num [x₀, exitTime]
  let E : ℂ → ℂ := fun w => (gapExit k).1 + (gapExit k).2 * w
  let φ : ℂ → ℂ := fun w => L.place x (E w)
  have hφ : IsEmbedding φ := (L.place x).isEmbedding.comp
    ((Homeomorph.mulLeft₀ _ (gapExit_snd_ne_zero k)).trans
      (Homeomorph.addLeft (gapExit k).1)).isEmbedding
  have hpts : ∀ w ∈ ball (0 : ℂ) (2 / 5), w ≠ 0 → dir (φ w) ∉ L.data.points := fun w hw hw0 h => by
    obtain ⟨hstrip, hup, hlow⟩ := upperSet_near_end (e := L.turn x) (n := L.num x) k hw
    obtain ⟨r, b, hrb⟩ := L.exists_lowerEnd_of_mem_points hstrip h
    obtain ⟨h0, h1⟩ := hup.1 (hrb ▸ lowerEnd_mem_upperSet r b)
    refine hlow (lt_of_le_of_ne h1 fun e => hw0 (Complex.ext e.symm h0)) h0 r ?_
    rw [hrb]
    cases b
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hU : ∀ w ∈ ball (0 : ℂ) (2 / 5),
      φ w ∈ (⋃ i, L.data.upper i) ↔ w.im = 0 ∧ 0 ≤ w.re := fun w hw =>
    (L.mem_upper_iff_upperSet (upperSet_near_end k hw).1).trans (upperSet_near_end k hw).2.1
  have h0 : dir (φ 0) ∈ L.data.points := by
    obtain ⟨r, b, hrb⟩ := exists_gapExit_eq_lowerEnd (L.turn x) (L.num x) k
    simpa [φ, E, hrb] using L.dir_place_lowerEnd_mem_points x r b
  have hball : ∀ w ∈ ball (x₀ : ℂ) (1 / 10), w ∈ ball (0 : ℂ) (2 / 5) ∧ w ≠ 0 := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
    · have h2 := norm_le_norm_add_norm_sub' w (x₀ : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx₀.1] : (0 : ℝ) ≤ x₀)] at h2
      linarith [hx₀.2]
    · rw [h, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hx₀.1] : (0 : ℝ) ≤ x₀)] at hw
      linarith [hx₀.1]
  have hB : ∀ w ∈ ball (x₀ : ℂ) (1 / 10), equatorPoint (φ w) ∉ L.data.carrier := fun w hw h =>
    hpts w (hball w hw).1 (hball w hw).2 ((L.data.equatorPoint_mem_carrier_iff g.succ_pos _).1 h)
  have : ContractibleSpace (ball (x₀ : ℂ) (1 / 10)) :=
    (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self (by norm_num)⟩
  have : LocallyPathConnectedSpace (ball (x₀ : ℂ) (1 / 10)) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨σs, hσs, -, hσall⟩ := exists_sheets_of_map hπ
    (⟨fun w : ball (x₀ : ℂ) (1 / 10) => equatorPoint (φ w),
      (continuous_equatorPoint.comp hφ.continuous).comp continuous_subtype_val⟩ : C(_, _))
    fun w => hB w w.2
  -- the lift of the disc which agrees with the loop
  let seg : ℝ → ℂ := fun t => ⟨x₀, t⟩
  have hseg : ∀ t ∈ Ioo (-(1 / 10) : ℝ) (1 / 10), seg t ∈ ball (x₀ : ℂ) (1 / 10) := fun t ht => by
    rw [mem_ball, dist_eq_norm,
      show seg t - x₀ = (t : ℂ) * Complex.I from Complex.ext (by simp [seg]) (by simp [seg]),
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact abs_lt.2 ht
  have hrim : ∀ t ∈ Ioo (-(1 / 10) : ℝ) (1 / 10), exitPoint k t ∈ gapRim := fun t ht =>
    exitPoint_mem_gapRim k (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
  have h0mem : (0 : ℝ) ∈ Ioo (-(1 / 10) : ℝ) (1 / 10) := by norm_num
  obtain ⟨i, hi⟩ := hσall (τ (exitPoint k 0)) ⟨seg 0, hseg 0 h0mem⟩ (hτp _ (hrim 0 h0mem))
  let τ' : ℂ → Y := fun w =>
    if h : w ∈ ball (x₀ : ℂ) (1 / 10) then σs i ⟨w, h⟩ else τ (exitPoint k 0)
  have hτ' : ∀ w, ∀ h : w ∈ ball (x₀ : ℂ) (1 / 10), τ' w = σs i ⟨w, h⟩ := fun w h => dif_pos h
  have hτ'c : ContinuousOn τ' (ball (x₀ : ℂ) (1 / 10)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (σs i).continuous.congr fun w => (hτ' w w.2).symm
  have hτ'p : ∀ w ∈ ball (x₀ : ℂ) (1 / 10), π (τ' w) = equatorPoint (φ w) := fun w hw => by
    rw [hτ' w hw]
    exact hσs i _
  have hsegc : Continuous seg := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_id)
  have heq : EqOn (fun t => τ (exitPoint k t)) (fun t => τ' (seg t))
      (Ioo (-(1 / 10) : ℝ) (1 / 10)) := by
    refine lifts_eqOn hπ isPreconnected_Ioo
      (hτ.comp (continuous_const.add (continuous_const.mul hsegc)).continuousOn hrim)
      (hτ'c.comp hsegc.continuousOn hseg) (fun t ht => ?_) (fun t ht => ?_) h0mem ?_
    · rw [hτp _ (hrim t ht), hτ'p _ (hseg t ht)]
      rfl
    · rw [hτp _ (hrim t ht)]
      exact hB _ (hseg t ht)
    · rw [hτ' _ (hseg 0 h0mem)]
      exact hi.symm
  obtain ⟨j, hj⟩ := L.data.upperSheets_change hπ hs hne hall hφ (by norm_num : (0 : ℝ) < 2 / 5)
    h0 hpts hU (by norm_num : (0 : ℝ) < 1 / 10) hx₀.1 hx₀.2 hτ'c hτ'p
  have hoff : ∀ t ∈ Ioo (-(1 / 10) : ℝ) (1 / 10), t ≠ 0 →
      equatorPoint (φ (seg t)) ∈ L.data.upperOff := fun t ht ht0 =>
    ⟨equatorPoint_mem_equator _, fun h => ht0 <| by
      simpa [seg] using ((hU _ (hball _ (hseg t ht)).1).1
        (equatorPoint_injective.mem_set_image.1 h)).1⟩
  have hp : (1 / 20 : ℝ) ∈ Ioo (-(1 / 10) : ℝ) (1 / 10) := by norm_num
  have hm : (-(1 / 20) : ℝ) ∈ Ioo (-(1 / 10) : ℝ) (1 / 10) := by norm_num
  refine ⟨j, (heq hp).trans ?_, (heq hm).trans ?_⟩
  · refine ((hj _ (hseg _ hp) (hoff _ hp (by norm_num))).1 (by norm_num [seg])).trans ?_
    exact (L.onSheet_eq s j (hoff _ hp (by norm_num))).symm
  · refine ((hj _ (hseg _ hm) (hoff _ hm (by norm_num))).2 (by norm_num [seg])).trans ?_
    exact (L.onSheet_eq s (1 - j) (hoff _ hm (by norm_num))).symm

/-- The four corners of the loop of a gap. -/
def gapCorner (A B : ℝ) : Set ℂ :=
  {z ∈ gapRim | 0 < A * z.re ∧ 0 < B * z.im}

theorem isPreconnected_gapCorner {A B : ℝ} (hA : A = -(6 / 5) ∨ A = 83 / 10)
    (hB : B = -(6 / 5) ∨ B = 7 / 10) : IsPreconnected (gapCorner A B) := by
  have hA0 : A ≠ 0 := by rcases hA with rfl | rfl <;> norm_num
  have hB0 : B ≠ 0 := by rcases hB with rfl | rfl <;> norm_num
  let I : Set ℝ := Icc (-(6 / 5)) (83 / 10) ∩ {t | 0 < A * t}
  let J : Set ℝ := Icc (-(6 / 5)) (7 / 10) ∩ {t | 0 < B * t}
  have hI : Convex ℝ I :=
    (convex_Icc _ _).inter (convex_halfSpace_gt (LinearMap.mulLeft ℝ A).isLinear 0)
  have hJ : Convex ℝ J :=
    (convex_Icc _ _).inter (convex_halfSpace_gt (LinearMap.mulLeft ℝ B).isLinear 0)
  have h1 : Convex ℝ ({A} ×ℂ J : Set ℂ) :=
    ((convex_singleton A).linear_preimage Complex.reLm).inter (hJ.linear_preimage Complex.imLm)
  have h2 : Convex ℝ (I ×ℂ {B} : Set ℂ) :=
    (hI.linear_preimage Complex.reLm).inter ((convex_singleton B).linear_preimage Complex.imLm)
  have hAI : A ∈ I := ⟨by rcases hA with rfl | rfl <;> norm_num, mul_self_pos.2 hA0⟩
  have hBJ : B ∈ J := ⟨by rcases hB with rfl | rfl <;> norm_num, mul_self_pos.2 hB0⟩
  have heq : gapCorner A B = ({A} ×ℂ J : Set ℂ) ∪ (I ×ℂ {B}) := by
    ext z
    simp only [gapCorner, mem_ofPred_eq, mem_gapRim, mem_union, Complex.mem_reProdIm,
      mem_singleton_iff, I, J, mem_inter_iff]
    constructor
    · rintro ⟨⟨⟨hre, him⟩, h | h | h | h⟩, ha, hb⟩
      · left
        refine ⟨?_, him, hb⟩
        rcases hA with rfl | rfl
        · exact h
        · exfalso; rw [h] at ha; norm_num at ha
      · left
        refine ⟨?_, him, hb⟩
        rcases hA with rfl | rfl
        · exfalso; rw [h] at ha; norm_num at ha
        · exact h
      · right
        refine ⟨⟨hre, ha⟩, ?_⟩
        rcases hB with rfl | rfl
        · exact h
        · exfalso; rw [h] at hb; norm_num at hb
      · right
        refine ⟨⟨hre, ha⟩, ?_⟩
        rcases hB with rfl | rfl
        · exfalso; rw [h] at hb; norm_num at hb
        · exact h
    · rintro (⟨h, him, hb⟩ | ⟨⟨hre, ha⟩, h⟩)
      · refine ⟨⟨⟨h ▸ hAI.1, him⟩, ?_⟩, by rw [h]; exact mul_self_pos.2 hA0, hb⟩
        rcases hA with rfl | rfl
        exacts [Or.inl h, Or.inr (Or.inl h)]
      · refine ⟨⟨⟨hre, h ▸ hBJ.1⟩, ?_⟩, ha, by rw [h]; exact mul_self_pos.2 hB0⟩
        rcases hB with rfl | rfl
        exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  rw [heq]
  exact IsPreconnected.union (⟨A, B⟩ : ℂ) ⟨rfl, hBJ⟩ ⟨hAI, rfl⟩ h1.isPreconnected h2.isPreconnected

/-- A point of the loop off the axes lies in a corner. -/
theorem exists_gapCorner {z : ℂ} (hz : z ∈ gapRim) (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    ∃ A B, (A = -(6 / 5) ∨ A = 83 / 10) ∧ (B = -(6 / 5) ∨ B = 7 / 10) ∧ z ∈ gapCorner A B := by
  rcases lt_or_gt_of_ne hre with h | h <;> rcases lt_or_gt_of_ne him with h' | h'
  · exact ⟨_, _, Or.inl rfl, Or.inl rfl, hz, mul_pos_of_neg_of_neg (by norm_num) h,
      mul_pos_of_neg_of_neg (by norm_num) h'⟩
  · exact ⟨_, _, Or.inl rfl, Or.inr rfl, hz, mul_pos_of_neg_of_neg (by norm_num) h,
      mul_pos (by norm_num) h'⟩
  · exact ⟨_, _, Or.inr rfl, Or.inl rfl, hz, mul_pos (by norm_num) h,
      mul_pos_of_neg_of_neg (by norm_num) h'⟩
  · exact ⟨_, _, Or.inr rfl, Or.inr rfl, hz, mul_pos (by norm_num) h,
      mul_pos (by norm_num) h'⟩

theorem gapSheet_corner (e : ℤˣ) (n : ℕ) {A B : ℝ} {z z' : ℂ} (hz : z ∈ gapCorner A B)
    (hz' : z' ∈ gapCorner A B) : gapSheet e n z = gapSheet e n z' := by
  obtain ⟨-, ha, hb⟩ := hz
  obtain ⟨-, ha', hb'⟩ := hz'
  have key : ∀ {a u v : ℝ}, 0 < a * u → 0 < a * v → (0 < u ↔ 0 < v) := fun {a u v} h1 h2 => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨a1, u1⟩ | ⟨a1, u1⟩ <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨a2, v1⟩ | ⟨a2, v1⟩ <;>
      constructor <;> intro <;> linarith
  have e1 := key ha ha'
  have e2 : 0 < ((e : ℤ) : ℝ) * z.im ↔ 0 < ((e : ℤ) : ℝ) * z'.im := by
    rcases Int.units_eq_one_or e with rfl | rfl
    · simpa using key hb hb'
    · simpa using key (a := -B) (u := -z.im) (v := -z'.im) (by linarith) (by linarith)
  simp only [gapSheet, e1, e2]

theorem gapSheet_exit (e : ℤˣ) (n : ℕ) (k : Fin 4) :
    gapSheet e n (exitPoint k (-(1 / 20))) = 1 - gapSheet e n (exitPoint k (1 / 20)) := by
  have h2 : ∀ i : Fin 2, 1 - (1 - i) = i := by decide
  rcases Int.units_eq_one_or e with rfl | rfl <;> fin_cases k <;>
    simp [gapSheet, exitPoint, exitTime, gapExit] <;>
    norm_num <;> simp [parity_flip, h2, add_assoc]

include hs hne in
/-- **The sheets along the loop of a gap.**  A lift of the loop on the named sheet at one point
off the axes is on the named sheet at all. -/
theorem gapLift_eq [T2Space Y] (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) {x : X} {τ : ℂ → Y}
    (hτ : ContinuousOn τ gapRim) (hτp : ∀ z ∈ gapRim, π (τ z) = L.stripPoint x z) {z₀ : ℂ}
    (hz₀ : z₀ ∈ gapCorner (83 / 10) (7 / 10))
    (h₀ : τ z₀ = L.onSheet s (gapSheet (L.turn x) (L.num x) z₀) x z₀) {z : ℂ} (hz : z ∈ gapRim)
    (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    τ z = L.onSheet s (gapSheet (L.turn x) (L.num x) z) x z := by
  set σ : ℂ → Fin 2 := gapSheet (L.turn x) (L.num x) with hσ
  let Good : ℂ → Prop := fun z => τ z = L.onSheet s (σ z) x z
  have hoff : ∀ z ∈ gapRim, z.re ≠ 0 → z.im ≠ 0 → L.stripPoint x z ∈ L.data.upperOff :=
    fun z hz h h' => (L.stripPoint_mem_upperOff_iff (gapDisc_subset_strip hz.1)).2 fun hu =>
      ((mem_upperSet_iff_of_mem_gapRim hz).1 hu).elim h h'
  have hoffC : ∀ {A B z}, z ∈ gapCorner A B → L.stripPoint x z ∈ L.data.upperOff := fun h =>
    hoff _ h.1 (fun e => by have := h.2.1; rw [e, mul_zero] at this; exact lt_irrefl _ this)
      (fun e => by have := h.2.2; rw [e, mul_zero] at this; exact lt_irrefl _ this)
  -- along a corner
  have hcorner : ∀ {A B : ℝ}, (A = -(6 / 5) ∨ A = 83 / 10) → (B = -(6 / 5) ∨ B = 7 / 10) →
      ∀ {u v}, u ∈ gapCorner A B → v ∈ gapCorner A B → Good u → Good v := by
    intro A B hA hB u v hu hv hgu
    obtain ⟨i, hi⟩ := L.exists_eqOn_onSheet hs hne hπ hall (isPreconnected_gapCorner hA hB) hu
      (fun z hz => hoffC hz) (hτ.mono fun z hz => hz.1) (fun z hz => hτp z hz.1)
    have hiu : i = σ u := L.sheet_injective hne ⟨_, hoffC hu⟩ (by
      show s i _ = s (σ u) _
      rw [← L.onSheet_eq s i (hoffC hu), ← L.onSheet_eq s (σ u) (hoffC hu), ← hi hu]
      exact hgu)
    show τ v = _
    rw [hi hv, hiu, hσ, gapSheet_corner _ _ hv hu]
  -- across a crossing
  have hflip : ∀ k, Good (exitPoint k (1 / 20)) ↔ Good (exitPoint k (-(1 / 20))) := by
    intro k
    obtain ⟨j, h1, h2⟩ := L.gapLift_flip hs hne hπ hall hτ hτp k
    have hmem : ∀ t : ℝ, |t| ≤ 1 / 10 → t ≠ 0 → L.stripPoint x (exitPoint k t) ∈ L.data.upperOff := by
      intro t ht ht0
      refine hoff _ (exitPoint_mem_gapRim k ht) ?_ ?_ <;>
        fin_cases k <;> simp [exitPoint, exitTime, gapExit] <;> norm_num <;> exact ht0
    have key : ∀ t : ℝ, |t| ≤ 1 / 10 → t ≠ 0 → ∀ i,
        τ (exitPoint k t) = L.onSheet s i x (exitPoint k t) →
          (Good (exitPoint k t) ↔ i = σ (exitPoint k t)) := fun t ht ht0 i hi =>
      ⟨fun hG => L.sheet_injective hne ⟨_, hmem t ht ht0⟩ (by
        show s i _ = s (σ _) _
        rw [← L.onSheet_eq s i (hmem t ht ht0), ← L.onSheet_eq s _ (hmem t ht ht0), ← hi]
        exact hG), fun e => hi.trans (by rw [e])⟩
    rw [key _ (by norm_num) (by norm_num) j h1, key _ (by norm_num) (by norm_num) (1 - j) h2, hσ,
      gapSheet_exit]
    exact ⟨fun e => by rw [e], fun e => sub_right_injective e⟩
  have hex : ∀ {k : Fin 4} {t A B : ℝ}, |t| ≤ 1 / 10 →
      0 < A * (exitPoint k t).re → 0 < B * (exitPoint k t).im → exitPoint k t ∈ gapCorner A B :=
    fun ht h h' => ⟨exitPoint_mem_gapRim _ ht, h, h'⟩
  have hpp : ∀ v ∈ gapCorner (83 / 10) (7 / 10), Good v := fun v hv =>
    hcorner (Or.inr rfl) (Or.inr rfl) hz₀ hv h₀
  have hmp : ∀ v ∈ gapCorner (-(6 / 5)) (7 / 10), Good v := fun v hv =>
    hcorner (Or.inl rfl) (Or.inr rfl)
      (hex (k := 2) (t := 1 / 20) (by norm_num)
        (by simp [exitPoint, exitTime, gapExit])
        (by simp [exitPoint, exitTime, gapExit]; norm_num)) hv
      ((hflip 2).2 (hpp _ (hex (by norm_num) (by simp [exitPoint, exitTime, gapExit])
        (by simp [exitPoint, exitTime, gapExit]; norm_num))))
  have hpm : ∀ v ∈ gapCorner (83 / 10) (-(6 / 5)), Good v := fun v hv =>
    hcorner (Or.inr rfl) (Or.inl rfl)
      (hex (k := 3) (t := -(1 / 20)) (by norm_num)
        (by simp [exitPoint, exitTime, gapExit]; norm_num)
        (by simp [exitPoint, exitTime, gapExit])) hv
      ((hflip 3).1 (hpp _ (hex (by norm_num) (by simp [exitPoint, exitTime, gapExit]; norm_num)
        (by simp [exitPoint, exitTime, gapExit]))))
  have hmm : ∀ v ∈ gapCorner (-(6 / 5)) (-(6 / 5)), Good v := fun v hv =>
    hcorner (Or.inl rfl) (Or.inl rfl)
      (hex (k := 0) (t := 1 / 20) (by norm_num)
        (by simp [exitPoint, exitTime, gapExit]; norm_num)
        (by simp [exitPoint, exitTime, gapExit])) hv
      ((hflip 0).2 (hmp _ (hex (by norm_num) (by simp [exitPoint, exitTime, gapExit]; norm_num)
        (by simp [exitPoint, exitTime, gapExit]))))
  obtain ⟨A, B, hA, hB, hzC⟩ := exists_gapCorner hz hre him
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  exacts [hmm z hzC, hmp z hzC, hpm z hzC, hpp z hzC]

end FloerAnalysis.BDC.StripLayout

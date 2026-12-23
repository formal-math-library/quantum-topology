import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Holes.Keeping
import Canon.Lemmas.BordismPresentation.GenusZero.PantsReparam
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Orientation

/-!
# Straightening the boundary circles of a holed disc

A homeomorphism of the plane that keeps the discs of a layout and preserves orientation is joined,
through homeomorphisms that keep them, to one that is the identity on each boundary circle, one
circle after another: a turn supported near the circle brings its lowest point back, and a change
of parameters supported there then undoes the motion along it.

## Main results

* `Canon.exists_isotopic_fixing`: a symmetry of the holed disc is joined either to a
  homeomorphism fixing the discs pointwise or to the product of one with the conjugation.
-/

open Set Metric Filter
open BordismPresentation.GenusZero
open scoped Topology

noncomputable section

namespace Canon

variable {ι : Type*} (p : ι → ℂ) (R : ℝ)

/-- The centre of a boundary circle: `none` is the outer one. -/
def holeRimCentre (q : Option ι) : ℂ := q.elim 0 p

/-- The radius of a boundary circle. -/
def rimRadius (q : Option ι) : ℝ := q.elim R fun _ => 1 / 2

/-- A boundary circle. -/
def rim (q : Option ι) : Set ℂ := sphere (holeRimCentre p q) (rimRadius R q)

variable {p R}

theorem mem_rim {q : Option ι} {z : ℂ} :
    z ∈ rim p R q ↔ ‖z - holeRimCentre p q‖ = rimRadius R q :=
  mem_sphere_iff_norm

/-- A homeomorphism keeping the discs keeps each boundary circle. -/
theorem apply_mem_rim_iff {f : ℂ ≃ₜ ℂ} (hf : f ∈ keepingGroup p R) (q : Option ι) (z : ℂ) :
    f z ∈ rim p R q ↔ z ∈ rim p R q := by
  cases q with
  | none => simp [mem_rim, holeRimCentre, rimRadius, le_antisymm_iff, (hf.1 z).1, (hf.1 z).2]
  | some i => simp only [mem_rim, holeRimCentre, rimRadius, Option.elim, le_antisymm_iff, (hf.2 i z).1,
      (hf.2 i z).2]

/-- Orientation survives an isotopy. -/
theorem positive_of_isotopicThrough {H : Subgroup (ℂ ≃ₜ ℂ)} {f g : ℂ ≃ₜ ℂ}
    (h : Homeomorph.IsotopicThrough H f g) (hf : ∀ z, IsOrientationPreservingAt f z) (z : ℂ) :
    IsOrientationPreservingAt g z := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k _ hk using hF
  have h2 : IsOrientationPreservingAt (fun u => F (projIcc 0 1 zero_le_one 1, f.symm u)) (f z) :=
    BordismPresentation.Twist.isOrientationPreservingAt_of_family isOpen_univ
      (τ := fun t u => F (projIcc 0 1 zero_le_one t, f.symm u))
      (by
        refine (F.continuous.comp ?_).continuousOn
        exact (continuous_projIcc.comp continuous_fst).prodMk
          (f.symm.continuous.comp continuous_snd))
      (fun t u _ v _ huv => f.symm.injective ((k _).injective (by rw [hk, hk]; exact huv)))
      (fun u _ => by simp only [projIcc_left]; exact (h0 _).trans (f.apply_symm_apply u))
      (mem_univ _)
  refine (IsOrientationPreservingAt.comp h2 (hf z)).congr (Eventually.of_forall fun u => ?_)
  simp only [Function.comp_apply, projIcc_right, f.symm_apply_apply]
  exact h1 u

/-- The change of parameters of full weight moves the circle through the lift. -/
theorem reparamMap_circlePoint (a : ℂ) (L : CircleLift) {r : ℝ} (hr : 0 < r) (ε : ℝ) (x : ℝ) :
    reparamMap a L (fun _ => 1) r ε 1 (circlePoint a r x) = circlePoint a r (L.toFun x) := by
  have hn := norm_circlePoint_sub a hr.le x
  have h := exp_turnAngle (circlePoint a r x - a)
  rw [hn] at h
  simp only [circlePoint, add_sub_cancel_left] at h
  rw [mul_left_inj' (by exact_mod_cast hr.ne'), Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hk' := congrArg Complex.im hk
  simp at hk'
  have e : turnAngle (circlePoint a r x - a) = x + k := by
    refine mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_
    simp only [circlePoint, add_sub_cancel_left]
    push_cast
    linarith
  have hd : displacement L (fun _ => 1) r ε r (x + k) = L.toFun x - x := by
    rw [displacement_add_int]
    simp only [displacement, squeeze, sectorWidth, bandWeight, min_self, max_eq_right zero_le_one,
      Real.arccos_one, zero_div, mul_zero, sub_zero, add_zero, sub_self, abs_zero, one_mul,
      div_one, max_eq_right (Int.fract_nonneg x)]
    have := L.map_add_int (Int.fract x) ⌊x⌋
    rw [Int.fract_add_floor] at this
    linarith [Int.fract_add_floor x]
  rw [reparamMap, hn, e, hd]
  simp only [circlePoint, add_sub_cancel_left]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- A homeomorphism fixing the boundary circles pointwise agrees on the holed disc with one that
fixes the discs pointwise. -/
theorem exists_fixing_eqOn [Finite ι] {g : ℂ ≃ₜ ℂ} (hg : g ∈ keepingGroup p R)
    (hfix : ∀ q, ∀ w ∈ rim p R q, g w = w) :
    ∃ G ∈ Homeomorph.fixing (heldSet p R (1 / 2)), ∀ w ∈ holeModel p R, G w = g w := by
  classical
  let T : (ℂ ≃ₜ ℂ) → ℂ → ℂ := fun f => (holeModel p R).piecewise f id
  have hcover : ∀ w, w ∈ holeModel p R ∨ w ∈ heldSet p R (1 / 2) := fun w => by
    by_contra! h
    rw [mem_heldSet, not_or, not_exists] at h
    exact h.1 ⟨(not_le.1 h.2.1).le, fun i => (not_le.1 (h.2.2 i)).le⟩
  have hboth : ∀ w ∈ holeModel p R, w ∈ heldSet p R (1 / 2) → ∃ q, w ∈ rim p R q := by
    intro w hw hw'
    rcases mem_heldSet.1 hw' with h | ⟨i, h⟩
    · exact ⟨none, mem_rim.2 (by simpa [holeRimCentre, rimRadius] using le_antisymm hw.1 h)⟩
    · exact ⟨some i, mem_rim.2 (le_antisymm h (hw.2 i))⟩
  have hTh : ∀ f : ℂ ≃ₜ ℂ, (∀ q, ∀ w ∈ rim p R q, f w = w) →
      EqOn (T f) id (heldSet p R (1 / 2)) := fun f hf w hw => by
    by_cases h : w ∈ holeModel p R
    · obtain ⟨q, hq⟩ := hboth w h hw
      simp [T, piecewise_eq_of_mem _ _ _ h, hf q w hq]
    · simp [T, piecewise_eq_of_notMem _ _ _ h]
  have hclosed : IsClosed (heldSet p R (1 / 2)) :=
    isOpen_ball.isClosed_compl.union (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have hTc : ∀ f : ℂ ≃ₜ ℂ, (∀ q, ∀ w ∈ rim p R q, f w = w) → Continuous (T f) := fun f hf => by
    rw [← continuousOn_univ, ← eq_univ_of_forall (s := holeModel p R ∪ heldSet p R (1 / 2)) hcover]
    exact (f.continuous.continuousOn.congr (piecewise_eqOn _ _ _)).union_of_isClosed
      (continuousOn_id.congr (hTh f hf)) isCompact_holeModel.isClosed hclosed
  have hinv : ∀ f ∈ keepingGroup p R, ∀ w, T f⁻¹ (T f w) = w := fun f hf w => by
    by_cases h : w ∈ holeModel p R
    · simp [T, piecewise_eq_of_mem _ _ _ h,
        piecewise_eq_of_mem _ _ _ ((apply_mem_holeModel_iff hf w).2 h)]
    · simp [T, piecewise_eq_of_notMem _ _ _ h]
  have hfix' : ∀ q, ∀ w ∈ rim p R q, g⁻¹ w = w := fun q w hw => by
    conv_lhs => rw [← hfix q w hw]
    exact g.symm_apply_apply w
  let G : ℂ ≃ₜ ℂ :=
    { toFun := T g
      invFun := T g⁻¹
      left_inv := hinv g hg
      right_inv := fun w => by simpa using hinv g⁻¹ (inv_mem hg) w
      continuous_toFun := hTc g hfix
      continuous_invFun := hTc g⁻¹ hfix' }
  exact ⟨G, fun w hw => hTh g hfix hw, fun w hw => piecewise_eq_of_mem _ _ _ hw⟩

namespace HoleLayout

variable (hp : HoleLayout p R)
include hp

theorem rimRadius_pos (q : Option ι) : 0 < rimRadius R q := by
  cases q with
  | none => simp only [rimRadius, Option.elim]; linarith [hp.pos]
  | some i => simp [rimRadius]

/-- The bands of width `1/20` about two of the circles are apart. -/
theorem rim_far {q q' : Option ι} (h : q ≠ q') :
    holeRimCentre p q' = holeRimCentre p q ∨
      ‖holeRimCentre p q - holeRimCentre p q'‖ + (rimRadius R q + 1 / 20) < rimRadius R q' ∨
      rimRadius R q' + (rimRadius R q + 1 / 20) < ‖holeRimCentre p q - holeRimCentre p q'‖ ∨
      rimRadius R q' + ‖holeRimCentre p q - holeRimCentre p q'‖ < rimRadius R q - 1 / 20 := by
  rcases q with _ | i <;> rcases q' with _ | j <;> simp only [holeRimCentre, rimRadius, Option.elim]
  · exact absurd rfl h
  · refine .inr (.inr (.inr ?_))
    rw [zero_sub, norm_neg]
    linarith [hp.inside j]
  · refine .inr (.inl ?_)
    rw [sub_zero]
    linarith [hp.inside i]
  · refine .inr (.inr (.inl ?_))
    linarith [hp.sep i j fun e => h (e ▸ rfl)]

/-- A point of one circle lies off the band about another. -/
theorem off_band {q q' : Option ι} (h : q ≠ q') {w : ℂ} (hw : w ∈ rim p R q') :
    1 / 20 ≤ |‖w - holeRimCentre p q‖ - rimRadius R q| := by
  rw [mem_rim] at hw
  by_contra hb
  rw [not_le, abs_lt] at hb
  rcases q with _ | i <;> rcases q' with _ | j <;>
    simp only [holeRimCentre, rimRadius, Option.elim] at hb hw
  · exact h rfl
  · have h1 := norm_sub_le_norm_sub_add_norm_sub w (p j) 0
    simp only [sub_zero] at h1 hb
    linarith [hp.inside j]
  · have h1 := norm_sub_le_norm_sub_add_norm_sub w (p i) 0
    simp only [sub_zero] at h1 hw
    linarith [hp.inside i]
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (p i) w (p j)
    rw [norm_sub_rev (p i) w] at h1
    linarith [hp.sep i j fun e => h (e ▸ rfl)]

/-- A family supported in the band about one circle that keeps the distance to its centre is an
isotopy keeping the discs, and its last stage fixes the other circles pointwise. -/
theorem exists_band_move (q : Option ι) {H : ℝ × ℂ → ℂ} (hc : Continuous H)
    (hbij : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective fun w => H (t, w))
    (hn : ∀ t w, ‖H (t, w) - holeRimCentre p q‖ = ‖w - holeRimCentre p q‖)
    (hoff : ∀ t w, 1 / 20 ≤ |‖w - holeRimCentre p q‖ - rimRadius R q| → H (t, w) = w)
    (h0 : ∀ w, H (0, w) = w) :
    ∃ B : ℂ ≃ₜ ℂ, (∀ w, B w = H (1, w)) ∧ Homeomorph.IsotopicThrough (keepingGroup p R) B 1 ∧
      ∀ q' ≠ q, ∀ w ∈ rim p R q', B w = w := by
  have hct : ∀ t, Continuous fun w => H (t, w) := fun t => hc.comp (by fun_prop)
  have hproper : ∀ t, IsProperMap fun w => H (t, w) := fun t => by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hct t, fun C hC => ?_⟩
    obtain ⟨M, hM⟩ := (isBounded_iff_subset_closedBall (holeRimCentre p q)).1 hC.isBounded
    refine (isCompact_closedBall (holeRimCentre p q) M).of_isClosed_subset
      (hC.isClosed.preimage (hct t)) fun w hw => ?_
    rw [mem_closedBall, dist_eq_norm, ← hn t w, ← dist_eq_norm]
    exact hM hw
  let K : unitInterval → ℂ ≃ₜ ℂ := fun t => (Equiv.ofBijective _ (hbij t t.2)
    ).toHomeomorphOfContinuousClosed (hct _) (hproper _).isClosedMap
  have hK : ∀ t, K t ∈ keepingGroup p R := by
    intro t
    have hs := fun q' => side_eq (T := fun w => H ((t : ℝ), w)) (hn _) (hoff _)
      (c' := holeRimCentre p q') (r' := rimRadius R q') <| by
        rcases eq_or_ne q q' with rfl | h
        exacts [.inl rfl, hp.rim_far h]
    refine ⟨fun w => ?_, fun i w => ?_⟩
    · have := hs none w
      simp only [holeRimCentre, rimRadius, Option.elim, sub_zero] at this
      exact ⟨this.2, not_lt.symm.trans ((not_congr this.1).trans not_lt)⟩
    · have := hs (some i) w
      simp only [holeRimCentre, rimRadius, Option.elim] at this
      exact ⟨this.2, not_lt.symm.trans ((not_congr this.1).trans not_lt)⟩
  refine ⟨K 1, fun w => by simp [K], ?_, fun q' hq' w hw => ?_⟩
  · refine (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun x => H ((x.1 : ℝ), x.2), by fun_prop⟩, fun w => ?_, fun w => ?_,
        fun t => ⟨K t, hK t, fun w => rfl⟩⟩).symm
    · simp [h0]
    · simp [K]
  · exact hoff _ w (hp.off_band hq'.symm hw)

/-- A turn in the band about a circle brings a point of it to any other. -/
theorem exists_band_turn (q : Option ι) {u v : ℂ} (hu : u ∈ rim p R q) (hv : v ∈ rim p R q) :
    ∃ B : ℂ ≃ₜ ℂ, B u = v ∧ Homeomorph.IsotopicThrough (keepingGroup p R) B 1 ∧
      ∀ q' ≠ q, ∀ w ∈ rim p R q', B w = w := by
  set a := holeRimCentre p q
  set r := rimRadius R q
  have hr : 0 < r := hp.rimRadius_pos q
  rw [mem_rim] at hu hv
  set θ : ℝ := (v - a).arg - (u - a).arg
  let H : ℝ × ℂ → ℂ := fun x => a + (x.2 - a) *
    Complex.exp (((x.1 * θ * bandWeight r (1 / 20) ‖x.2 - a‖ : ℝ) : ℂ) * Complex.I)
  have hn : ∀ t w, ‖H (t, w) - a‖ = ‖w - a‖ := fun t w => by
    simp only [H, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hinv : ∀ t w, H (-t, H (t, w)) = w := fun t w => by
    have h := hn t w
    simp only [H] at h ⊢
    rw [h, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
    simp
  obtain ⟨B, hB, hiso, hfix⟩ := hp.exists_band_move q (H := H)
    (by unfold H bandWeight; fun_prop)
    (fun t _ => Function.bijective_iff_has_inverse.2 ⟨fun w => H (-t, w), hinv t,
      fun w => by simpa using hinv (-t) w⟩)
    hn (fun t w hw => by
      have : bandWeight r (1 / 20) ‖w - a‖ = 0 :=
        max_eq_left (by linarith [(one_le_div (by norm_num : (0 : ℝ) < 1 / 20)).2 hw])
      simp only [H]
      rw [this]
      simp)
    (fun w => by simp [H])
  refine ⟨B, ?_, hiso, hfix⟩
  have hw : bandWeight r (1 / 20) ‖u - a‖ = 1 := by
    rw [show ‖u - a‖ = r from hu]; simp [bandWeight]
  rw [hB]
  simp only [H, hw, one_mul, mul_one]
  conv_lhs => arg 2; arg 1; rw [← Complex.norm_mul_exp_arg_mul_I (u - a)]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hu,
    add_sub_cancel, ← hv, Complex.norm_mul_exp_arg_mul_I]
  exact add_sub_cancel a v

/-- **One circle is straightened**, leaving those already straight. -/
theorem exists_straighten {g : ℂ ≃ₜ ℂ} (hg : g ∈ keepingGroup p R)
    (hpos : ∀ z, IsOrientationPreservingAt g z) (q : Option ι) :
    ∃ B : ℂ ≃ₜ ℂ, Homeomorph.IsotopicThrough (keepingGroup p R) (B * g) g ∧
      (∀ w ∈ rim p R q, (B * g) w = w) ∧
      ∀ q' ≠ q, ∀ w ∈ rim p R q', B w = w := by
  set a := holeRimCentre p q
  set r := rimRadius R q
  have hr : 0 < r := hp.rimRadius_pos q
  have hc0 : circlePoint a r 0 ∈ rim p R q := mem_rim.2 (norm_circlePoint_sub a hr.le 0)
  obtain ⟨B₁, hB₁, hiso₁, hfix₁⟩ :=
    hp.exists_band_turn q ((apply_mem_rim_iff hg q _).2 hc0) hc0
  set g₂ := B₁ * g
  have hi₂ : Homeomorph.IsotopicThrough (keepingGroup p R) g₂ g := by
    simpa using hiso₁.mul (Homeomorph.IsotopicThrough.refl hg)
  have hpos₂ := positive_of_isotopicThrough hi₂.symm hpos
  have hg₂ := hi₂.mem_left
  obtain ⟨L, hL⟩ := exists_circleLift_of_homeomorph g₂.symm
    (isOrientationPreservingAt_symm hpos₂) hr hr (a := a) (b := a)
    (by
      ext w
      rw [g₂.image_symm]
      exact apply_mem_rim_iff hg₂ q w)
    (g₂.symm_apply_eq.2 hB₁.symm)
  obtain ⟨B₂, hB₂, hiso₂, hfix₂⟩ := hp.exists_band_move q
    (H := fun x => reparamMap a L (fun _ => 1) r (1 / 20) x.1 x.2)
    (continuous_reparamMap a L continuous_const r _)
    (fun t ht => bijective_reparamMap a L continuous_const r (by norm_num) ht)
    (fun t w => norm_reparamMap_sub a L _ r _ t w)
    (fun t w hw => by
      have : bandWeight r (1 / 20) ‖w - a‖ = 0 :=
        max_eq_left (by linarith [(one_le_div (by norm_num : (0 : ℝ) < 1 / 20)).2 hw])
      simp only [reparamMap, displacement, squeeze, this]
      simp)
    (fun w => by simp [reparamMap])
  refine ⟨B₂ * B₁, ?_, fun w hw => ?_, fun q' hq' w hw => ?_⟩
  · rw [mul_assoc]
    simpa using (hiso₂.mul (Homeomorph.IsotopicThrough.refl hg₂)).trans (by simpa using hi₂)
  · have h2 : g₂ w ∈ sphere a r := (apply_mem_rim_iff hg₂ q w).2 hw
    obtain ⟨x, hx⟩ := (range_circlePoint a hr.le).symm.subset h2
    show B₂ (B₁ (g w)) = w
    rw [show B₁ (g w) = g₂ w from rfl, ← hx, hB₂, reparamMap_circlePoint a L hr, ← hL, hx,
      g₂.symm_apply_apply]
  · show B₂ (B₁ w) = w
    rw [hfix₁ q' hq' w hw, hfix₂ q' hq' w hw]

variable [Finite ι]

/-- **All circles are straightened.** -/
theorem exists_isotopic_fixing_rims {g : ℂ ≃ₜ ℂ} (hg : g ∈ keepingGroup p R)
    (hpos : ∀ z, IsOrientationPreservingAt g z) :
    ∃ g', Homeomorph.IsotopicThrough (keepingGroup p R) g g' ∧
      ∀ q, ∀ w ∈ rim p R q, g' w = w := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset (Option ι), ∃ g', Homeomorph.IsotopicThrough (keepingGroup p R) g g' ∧
      ∀ q ∈ s, ∀ w ∈ rim p R q, g' w = w by
    obtain ⟨g', h1, h2⟩ := this Finset.univ
    exact ⟨g', h1, fun q => h2 q (Finset.mem_univ q)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨g, .refl hg, by simp⟩
  | @insert q s hq ih =>
    obtain ⟨g', h1, h2⟩ := ih
    obtain ⟨B, hB, hBq, hBo⟩ := hp.exists_straighten h1.mem_right
      (positive_of_isotopicThrough h1 hpos) q
    refine ⟨B * g', h1.trans hB.symm, fun q' hq' w hw => ?_⟩
    rcases eq_or_ne q' q with rfl | hne
    · exact hBq w hw
    · show B (g' w) = w
      rw [h2 q' (Finset.mem_of_mem_insert_of_ne hq' hne) w hw, hBo q' hne w hw]

omit [Finite ι] in
/-- The conjugation keeps a layout whose centres are real. -/
theorem conj_mem_keepingGroup : Complex.conjCLE.toHomeomorph ∈ keepingGroup p R := by
  refine ⟨fun w => by simp, fun i w => ?_⟩
  have h : Complex.conjCLE.toHomeomorph w - p i = (starRingEnd ℂ) (w - p i) := by
    rw [map_sub, Complex.conj_eq_iff_im.2 (hp.real i)]
    simp
  rw [h, Complex.norm_conj]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **The circles of a symmetry can be straightened**, after a conjugation if it reverses
orientation. -/
theorem exists_isotopic_fixing {φ : holeModel p R ≃ₜ holeModel p R} (hφ : φ ∈ circleGroup p R) :
    ∃ (G : ℂ ≃ₜ ℂ) (hG : G ∈ Homeomorph.fixing (heldSet p R (1 / 2))),
      Homeomorph.IsotopicThrough (circleGroup p R) φ
          (keepingRestrict ⟨G, fixing_heldSet_le_keepingGroup hG⟩) ∨
        Homeomorph.IsotopicThrough (circleGroup p R) φ
          (keepingRestrict ⟨_, hp.conj_mem_keepingGroup⟩ *
            keepingRestrict ⟨G, fixing_heldSet_le_keepingGroup hG⟩) := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := hp.exists_keepingRestrict_eq hφ
  set C : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have hC : C ∈ keepingGroup p R := hp.conj_mem_keepingGroup
  have key : ∀ f : keepingGroup p R, (∀ z, IsOrientationPreservingAt (f : ℂ ≃ₜ ℂ) z) →
      ∃ (G : ℂ ≃ₜ ℂ) (hG : G ∈ Homeomorph.fixing (heldSet p R (1 / 2))),
        Homeomorph.IsotopicThrough (circleGroup p R) (keepingRestrict f)
          (keepingRestrict ⟨G, fixing_heldSet_le_keepingGroup hG⟩) := fun f hpos => by
    obtain ⟨g', h1, h2⟩ := hp.exists_isotopic_fixing_rims f.2 hpos
    obtain ⟨G, hG, hGe⟩ := exists_fixing_eqOn h1.mem_right h2
    refine ⟨G, hG, ?_⟩
    rw [keepingRestrict_eq (f := ⟨G, fixing_heldSet_le_keepingGroup hG⟩)
      (g := ⟨g', h1.mem_right⟩) hGe]
    exact isotopicThrough_keepingRestrict h1
  rcases Complex.isOrientationPreservingAt_or_conj isOpen_univ g.continuous.continuousOn
    g.injective.injOn (mem_univ 0) with h | h
  · obtain ⟨G, hG, h1⟩ := key ⟨g, hg⟩ fun z =>
      LocalDegree.isOrientationPreservingAt_of_isPreconnected (by rw [Complex.finrank_real_complex])
        isOpen_univ g.continuous.continuousOn g.injective.injOn isPreconnected_univ Subset.rfl
        (mem_univ _) (mem_univ _) h
    exact ⟨G, hG, .inl h1⟩
  · obtain ⟨G, hG, h1⟩ := key (⟨C, hC⟩ * ⟨g, hg⟩) fun z =>
      LocalDegree.isOrientationPreservingAt_of_isPreconnected (by rw [Complex.finrank_real_complex])
        isOpen_univ (C * g).continuous.continuousOn (C * g).injective.injOn isPreconnected_univ
        Subset.rfl (mem_univ _) (mem_univ _) h
    refine ⟨G, hG, .inr ?_⟩
    have h2 := (Homeomorph.IsotopicThrough.refl (keepingRestrict_mem ⟨C, hC⟩)).mul h1
    convert h2 using 1
    rw [map_mul, ← mul_assoc, ← map_mul]
    have : (⟨C, hC⟩ * ⟨C, hC⟩ : keepingGroup p R) = 1 :=
      Subtype.ext (Homeomorph.ext fun w => by simp [C])
    rw [this, map_one, one_mul]

end HoleLayout

end Canon

end

/-
The levels next to the sheet of a surface exterior and the band between them.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceCollar
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceEquiv
import Canon.KnotFloer.Proofs.Fibred.FibreSurfacePeriod

/-!
# The levels next to the sheet

Turning carries the open part of a level next to the sheet onto the collar on its side and the
exterior less the sheet onto the band between two such levels.  When the germs of the first piece
are onto, the two levels and the band are therefore connected, and both levels carry the
fundamental group of the band.

## Main result

* `FarFloer.FibredDetection.IsSheetTurning.exists_levels`
-/

open Canon Canon.Sutured Set Metric Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.FibredDetection

/-- The angle in `(0, 2π)` of a number of modulus one other than one. -/
theorem arg_neg_add_pi_spec {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) :
    Complex.arg (-w) + π ∈ Ioo 0 (2 * π) ∧
      w = Complex.exp ((Complex.arg (-w) + π : ℝ) * Complex.I) := by
  have hexp : w = Complex.exp ((Complex.arg (-w) + π : ℝ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg, hw, Complex.ofReal_one, one_mul] at h
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I]
    ring
  have hne : Complex.arg (-w) ≠ π := fun h => h1 (by
    rw [hexp, h]
    push_cast
    rw [show ((π : ℂ) + π) * Complex.I = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I])
  exact ⟨⟨by linarith [Complex.neg_pi_lt_arg (-w)],
    by linarith [(Complex.arg_le_pi (-w)).lt_of_ne hne]⟩, hexp⟩

/-- An angle in `(0, 2π)` is read off from its point on the circle. -/
theorem arg_neg_add_pi_exp {t : ℝ} (ht : t ∈ Ioo 0 (2 * π)) :
    Complex.arg (-Complex.exp (t * Complex.I)) + π = t := by
  have h : -Complex.exp (t * Complex.I) = Complex.exp ((t - π : ℝ) * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [h, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {Θ : ℝ → SphereThree → SphereThree} {ε : ℝ}

/-- Turning the exterior by an amount for which the turn is known adds it to the angle. -/
theorem IsSheetTurning.turn_exterior (h : IsSheetTurning (toSphereThree ∘ τ) φ Θ ε)
    (hX : IsSurfaceExterior F τ E φ) {x : SphereThree} (hx : 0 ≤ E.height x) {θ c : ℝ}
    (hθ : φ x = Complex.exp (θ * Complex.I))
    (hc : c = 0 ∨ E.height x < 1 ∨ (|θ| ≤ ε ∨ |θ - 2 * π| ≤ ε) ∧ |c| ≤ ε) :
    0 ≤ E.height (Θ c x) ∧ φ (Θ c x) = Complex.exp ((θ + c : ℝ) * Complex.I) ∧
      (0 < E.height x → 0 < E.height (Θ c x)) ∧
      (E.height x < 1 → E.height (Θ c x) = E.height x) := by
  have hx34 : x ∉ (toSphereThree ∘ τ) '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) := fun h' =>
    hX.side_eq.le hx (image_mono (prod_mono subset_rfl (ball_subset_ball (by norm_num))) h')
  have hlow : E.height x < 1 → ∃ z w, ‖w‖ ≤ 3 / 2 ∧ (toSphereThree ∘ τ) (z, w) = x := fun h1 => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := not_not.1 fun h => h1.not_ge (hX.one_le_height x h)
    refine ⟨z, w, ?_, rfl⟩
    rw [show E.height ((toSphereThree ∘ τ) (z, w)) = ‖w‖ ^ 2 - 1 from
      hX.height_tube z w (mem_ball_zero_iff.1 hw)] at h1
    nlinarith [norm_nonneg w]
  refine ⟨?_, ?_, fun h0 => ?_, fun h1 => ?_⟩
  · exact hX.side_eq.ge fun h' => hX.side_eq.le hx ((h.flow_mem_ball_iff (by norm_num) c x).1 h')
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← hθ, mul_comm]
    rcases hc with rfl | h1 | ⟨hθ', hc'⟩
    · simp [h.flow_zero]
    · obtain ⟨z, w, hw, rfl⟩ := hlow h1
      exact h.map_flow_shell hx34 ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩ c
    · refine h.turn x hx34 ?_ c hc'
      rcases hθ' with h' | h'
      · rw [hθ, mul_comm]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rwa [Real.norm_eq_abs])
      · rw [hθ, show (θ : ℂ) * Complex.I =
          Complex.I * (θ - 2 * π : ℝ) + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
          Complex.exp_two_pi_mul_I, mul_one]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rwa [Real.norm_eq_abs])
  · exact (hX.height_pos_iff _).2 fun h' =>
      (hX.height_pos_iff x).1 h0 ((h.flow_mem_closedBall_iff (by norm_num) c x).1 h')
  · obtain ⟨z, w, hw, rfl⟩ := hlow h1
    have hw2 : ‖w‖ < 2 := by linarith
    rw [h.rotate c z w hw]
    show E.height (toSphereThree (τ _)) = E.height (toSphereThree (τ _))
    rw [hX.height_tube z w hw2, hX.height_tube z _ (by
        rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]),
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The angle of a point of the exterior off the sheet, and its cosine and sine. -/
private theorem angle_spec (hX : IsSurfaceExterior F τ E φ) {x : SphereThree}
    (hx : x ∈ {x | 0 ≤ E.height x ∧ φ x ≠ 1}) :
    Complex.arg (-φ x) + π ∈ Ioo 0 (2 * π) ∧
      φ x = Complex.exp ((Complex.arg (-φ x) + π : ℝ) * Complex.I) ∧
      (φ x).re = Real.cos (Complex.arg (-φ x) + π) ∧
      (φ x).im = Real.sin (Complex.arg (-φ x) + π) := by
  obtain ⟨h1, h2⟩ := arg_neg_add_pi_spec (hX.isSheet.norm_eq_one x hx.1) hx.2
  refine ⟨h1, h2, ?_, ?_⟩
  · conv_lhs => rw [h2, Complex.exp_ofReal_mul_I_re]
  · conv_lhs => rw [h2, Complex.exp_ofReal_mul_I_im]

/-- A point with a given angle in `(0, 2π)` is off the sheet and has that angle. -/
private theorem angle_eq {x : SphereThree} {t : ℝ} (ht : t ∈ Ioo 0 (2 * π))
    (hx : φ x = Complex.exp (t * Complex.I)) :
    Complex.arg (-φ x) + π = t ∧ φ x ≠ 1 := by
  have he : Complex.arg (-φ x) + π = t := by
    rw [hx]
    exact arg_neg_add_pi_exp ht
  refine ⟨he, fun h1 => ?_⟩
  rw [h1, Complex.arg_neg_one] at he
  linarith [ht.2]

/-- The angle is continuous on the exterior less the sheet. -/
private theorem continuousOn_angle (h : IsSheetTurning (toSphereThree ∘ τ) φ Θ ε)
    (hX : IsSurfaceExterior F τ E φ) :
    ContinuousOn (fun x => Complex.arg (-φ x) + π) {x | 0 ≤ E.height x ∧ φ x ≠ 1} := fun x hx => by
  refine ((Complex.continuousAt_arg ?_).comp_continuousWithinAt
    ((h.contMDiff_map.continuous.neg).continuousWithinAt)).add continuousWithinAt_const
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun he => ?_, fun he => ?_⟩
  · have h1 := (angle_spec hX hx).1.2
    rw [Pi.neg_apply] at he
    rw [he] at h1
    linarith
  · have h1 := hX.isSheet.norm_eq_one x hx.1
    rw [Pi.neg_apply] at he
    rw [← norm_neg, he, norm_zero] at h1
    exact zero_ne_one h1

/-- A family of turns by a continuous amount is continuous. -/
private theorem continuousOn_turn (h : IsSheetTurning (toSphereThree ∘ τ) φ Θ ε)
    {S : Set SphereThree} {c : SphereThree → ℝ} (hc : ContinuousOn c S) :
    ContinuousOn (fun p : unitInterval × SphereThree => Θ (p.1 * c p.2) p.2) (univ ×ˢ S) :=
  h.continuous_flow.comp_continuousOn ((((continuous_subtype_val.comp
    continuous_fst).continuousOn).mul (hc.comp continuousOn_snd fun _ hp => hp.2)).prodMk
      continuousOn_snd)

/-- Turning a point off the sheet by an amount for which the turn is known adds it to the
angle. -/
private theorem turn_angle (h : IsSheetTurning (toSphereThree ∘ τ) φ Θ ε)
    (hX : IsSurfaceExterior F τ E φ) {T : ℝ} (hTε : T ≤ ε) {x : SphereThree}
    (hx : x ∈ {x | 0 ≤ E.height x ∧ φ x ≠ 1}) {c : ℝ}
    (hxc : Complex.arg (-φ x) + π + c ∈ Ioo 0 (2 * π))
    (hc : c = 0 ∨ E.height x < 1 ∨
      (Complex.arg (-φ x) + π ≤ T ∨ 2 * π - T ≤ Complex.arg (-φ x) + π) ∧ |c| ≤ ε) :
    Θ c x ∈ {x | 0 ≤ E.height x ∧ φ x ≠ 1} ∧
      Complex.arg (-φ (Θ c x)) + π = Complex.arg (-φ x) + π + c ∧
      (0 < E.height x → 0 < E.height (Θ c x)) ∧
      (E.height x < 1 → E.height (Θ c x) = E.height x) := by
  obtain ⟨hI, hexp, -⟩ := angle_spec hX hx
  obtain ⟨h1, h2, h3, h4⟩ := h.turn_exterior hX hx.1 (c := c) hexp
    (hc.imp id (Or.imp id fun hh => ⟨hh.1.imp
      (fun h' => by rw [abs_of_pos hI.1]; linarith)
      (fun h' => by rw [abs_of_neg (by linarith [hI.2])]; linarith), hh.2⟩))
  exact ⟨⟨h1, (angle_eq hxc h2).2⟩, (angle_eq hxc h2).1, h3, h4⟩

/-- The open levels next to the sheet are turned onto the collars. -/
private theorem isGroupoidEquiv_openLevel (h : IsSheetTurning (toSphereThree ∘ τ) φ Θ ε)
    (hX : IsSurfaceExterior F τ E φ) {η a : ℝ} (hη : η < 1) (ha : a ∈ Ioo 0 (Real.sin ε))
    (hplus : IsGroupoidEquiv {x | 0 < E.height x ∧ 0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 a}
      {x | 0 < E.height x ∧ φ x ≠ 1})
    (hminus : IsGroupoidEquiv {x | 0 < E.height x ∧ φ x ≠ 1 ∧
        (0 < (φ x).re ∧ (φ x).im ∈ Ioo (-a) 0 ∨ E.height x < η)}
      {x | 0 < E.height x ∧ φ x ≠ 1}) :
    ∀ t, t = Real.arcsin a / 2 ∨ t = 2 * π - Real.arcsin a / 2 →
      IsGroupoidEquiv {x | 0 < E.height x ∧ φ x = Complex.exp (t * Complex.I)}
        {x | 0 < E.height x ∧ φ x ≠ 1} := by
  have hπ := Real.pi_gt_three
  have hε1 := h.lt_one
  set T := Real.arcsin a
  have hsT : Real.sin T = a := Real.sin_arcsin (by linarith [ha.1])
    (by linarith [ha.2, Real.sin_le_one ε])
  have hT0 : 0 < T := Real.arcsin_pos.2 ha.1
  have hTε : T < ε := by
    rw [show T = Real.arcsin a from rfl,
      Real.arcsin_lt_iff_lt_sin' ⟨by linarith [h.pos], by linarith⟩]
    exact ha.2
  let ang : SphereThree → ℝ := fun x => Complex.arg (-φ x) + π
  let W : Set SphereThree := {x | 0 ≤ E.height x ∧ φ x ≠ 1}
  have hangW : ∀ x ∈ W, ang x ∈ Ioo 0 (2 * π) ∧ φ x = Complex.exp (ang x * Complex.I) :=
    fun x hx => ⟨(angle_spec hX hx).1, (angle_spec hX hx).2.1⟩
  have hcs : ∀ x ∈ W, (φ x).re = Real.cos (ang x) ∧ (φ x).im = Real.sin (ang x) := fun x hx =>
    ⟨(angle_spec hX hx).2.2.1, (angle_spec hX hx).2.2.2⟩
  have hangE : ∀ {x : SphereThree} {t : ℝ}, t ∈ Ioo 0 (2 * π) →
      φ x = Complex.exp (t * Complex.I) → ang x = t ∧ φ x ≠ 1 := angle_eq
  have hangc : ContinuousOn ang W := continuousOn_angle h hX
  -- pushing a collar onto one of its levels
  have hpush : ∀ l r t : ℝ, 0 ≤ l → r ≤ 2 * π → l < t → t < r → (r ≤ T ∨ 2 * π - T ≤ l) →
      IsGroupoidEquiv {x | 0 < E.height x ∧ φ x = Complex.exp (t * Complex.I)}
        {x | 0 < E.height x ∧ φ x ≠ 1 ∧ ang x ∈ Ioo l r} := by
    intro l r t hl hr hlt htr hlr
    set Cl : Set SphereThree := {x | 0 < E.height x ∧ φ x ≠ 1 ∧ ang x ∈ Ioo l r}
    have htI : t ∈ Ioo 0 (2 * π) := ⟨hl.trans_lt hlt, htr.trans_le hr⟩
    have hlev : ∀ x, 0 < E.height x ∧ φ x = Complex.exp (t * Complex.I) → x ∈ Cl ∧ ang x = t :=
      fun x hx => ⟨⟨hx.1, (hangE htI hx.2).2, by rw [(hangE htI hx.2).1]; exact ⟨hlt, htr⟩⟩,
        (hangE htI hx.2).1⟩
    have key : ∀ x ∈ Cl, ∀ u : unitInterval, Θ (u * (t - ang x)) x ∈ Cl ∧
        ang (Θ (u * (t - ang x)) x) = ang x + u * (t - ang x) := fun x hx u => by
      have hW : x ∈ W := ⟨hx.1.le, hx.2.1⟩
      have hmem : ang x + u * (t - ang x) ∈ Ioo l r :=
        (convex_Ioo l r).add_smul_sub_mem hx.2.2 ⟨hlt, htr⟩ u.2
      obtain ⟨h1, h2, h3, -⟩ := turn_angle h hX hTε.le hW (c := u * (t - ang x))
        ⟨hl.trans_lt hmem.1, hmem.2.trans_le hr⟩ (.inr (.inr ⟨hlr.imp
          (fun h' => hx.2.2.2.le.trans h') fun h' => h'.trans hx.2.2.1.le, by
          rw [abs_le]
          rcases hlr with h' | h' <;>
            constructor <;> linarith [hmem.1, hmem.2, hx.2.2.1, hx.2.2.2]⟩))
      have h2' : ang (Θ (u * (t - ang x)) x) = ang x + u * (t - ang x) := h2
      exact ⟨⟨h3 hx.1, h1.2, by rw [h2']; exact hmem⟩, h2'⟩
    refine IsGroupoidEquiv.of_push (fun x hx => (hlev x hx).1)
      (fun p => Θ (p.1 * (t - ang p.2)) p.2)
      (continuousOn_turn h (continuousOn_const.sub (hangc.mono fun x hx => ⟨hx.1.le, hx.2.1⟩)))
      (fun x _ => by simp [h.flow_zero]) (fun u x hx => (key x hx u).1)
      (fun u x hx => ?_) fun x hx => ?_
    · simp only [(hlev x hx).2, sub_self, mul_zero, h.flow_zero]
      exact hx
    · obtain ⟨⟨h1, h2, -⟩, h3⟩ := key x hx 1
      refine ⟨h1, ?_⟩
      have h4 := (hangW _ ⟨h1.le, h2⟩).2
      simp only [Icc.coe_one, one_mul] at h3 h4 ⊢
      rw [h4, h3, add_sub_cancel]
  rintro t (rfl | rfl)
  · -- above the sheet
    have hCeq : {x | 0 < E.height x ∧ 0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 a} =
        {x | 0 < E.height x ∧ φ x ≠ 1 ∧ ang x ∈ Ioo 0 T} := by
      ext x
      refine ⟨fun ⟨h0, hre, him, hia⟩ => ?_, fun ⟨h0, h1, hl, hr⟩ => ?_⟩
      · have h1 : φ x ≠ 1 := fun h1 => by simp [h1] at him
        obtain ⟨⟨hp, hq⟩, -⟩ := hangW x ⟨h0.le, h1⟩
        obtain ⟨ec, es⟩ := hcs x ⟨h0.le, h1⟩
        rw [ec] at hre
        rw [es] at him hia
        refine ⟨h0, h1, hp, ?_⟩
        have hA : ang x < π := by
          by_contra hge
          rw [not_lt] at hge
          have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := ang x - 2 * π) (by linarith)
            (by linarith)
          rw [Real.sin_sub_two_pi] at this
          linarith
        have hB : ang x < π / 2 := by
          by_contra hge
          rw [not_lt] at hge
          linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)]
        by_contra hge
        rw [not_lt] at hge
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hB.le hge
        linarith
      · obtain ⟨ec, es⟩ := hcs x ⟨h0.le, h1⟩
        refine ⟨h0, ec ▸ Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
          es ▸ Real.sin_pos_of_pos_of_lt_pi hl (by linarith), ?_⟩
        rw [es, ← hsT]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr
    rw [hCeq] at hplus
    exact (hpush 0 T (T / 2) le_rfl (by linarith) (by linarith) (by linarith)
      (.inl le_rfl)).trans hplus
  · -- below the sheet, with a collar of the edge
    have hGeq : {x | 0 < E.height x ∧ φ x ≠ 1 ∧
          (0 < (φ x).re ∧ (φ x).im ∈ Ioo (-a) 0 ∨ E.height x < η)} =
        {x | 0 < E.height x ∧ φ x ≠ 1 ∧ (2 * π - T < ang x ∨ E.height x < η)} := by
      ext x
      refine and_congr_right fun h0 => and_congr_right fun h1 => or_congr_left ?_
      obtain ⟨⟨hp, hq⟩, -⟩ := hangW x ⟨h0.le, h1⟩
      obtain ⟨ec, es⟩ := hcs x ⟨h0.le, h1⟩
      rw [ec, es]
      refine ⟨fun ⟨hre, hia, him⟩ => ?_, fun hl => ⟨?_, ?_, ?_⟩⟩
      · have hA : π < ang x := by
          by_contra hle
          rw [not_lt] at hle
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi hp.le hle]
        have hB : 3 * π / 2 < ang x := by
          by_contra hle
          rw [not_lt] at hle
          linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (x := ang x) (by linarith)
            (by linarith)]
        by_contra hle
        rw [not_lt] at hle
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := ang x - 2 * π) (y := -T)
          (by linarith) (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi, Real.sin_neg] at this
        linarith
      · rw [← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      · rw [← Real.sin_sub_two_pi, ← hsT, ← Real.sin_neg]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith)
      · rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [hGeq] at hminus
    refine ((hpush (2 * π - T) (2 * π) (2 * π - T / 2) (by linarith) le_rfl (by linarith)
      (by linarith) (.inr le_rfl)).trans ?_).trans hminus
    -- the collar of the edge is turned into the collar below the sheet
    set G : Set SphereThree :=
      {x | 0 < E.height x ∧ φ x ≠ 1 ∧ (2 * π - T < ang x ∨ E.height x < η)}
    set c : SphereThree → ℝ := fun x => max 0 (2 * π - T / 2 - ang x)
    have hA : ∀ x, x ∈ {x | 0 < E.height x ∧ φ x ≠ 1 ∧ ang x ∈ Ioo (2 * π - T) (2 * π)} →
        x ∈ G := fun x hx => ⟨hx.1, hx.2.1, .inl hx.2.2.1⟩
    have key : ∀ x ∈ G, ∀ u : unitInterval, Θ (u * c x) x ∈ G ∧
        ang (Θ (u * c x) x) = ang x + u * c x ∧ ang x + u * c x < 2 * π := fun x hx u => by
      have hW : x ∈ W := ⟨hx.1.le, hx.2.1⟩
      obtain ⟨hp, hq⟩ := (hangW x hW).1
      have hc0 : 0 ≤ c x := le_max_left _ _
      have hc1 : c x ≤ max 0 (2 * π - T / 2 - ang x) := le_rfl
      have huc : (u : ℝ) * c x ≤ c x := mul_le_of_le_one_left hc0 u.2.2
      have hub : ang x + u * c x < 2 * π := by
        rcases max_cases 0 (2 * π - T / 2 - ang x) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          linarith [show c x = _ from e]
      obtain ⟨h1, h2, h3, h4⟩ := turn_angle h hX hTε.le hW (c := u * c x)
        ⟨by linarith [mul_nonneg u.2.1 hc0], hub⟩ (hx.2.2.elim (fun hh => .inr (.inr
          ⟨.inr hh.le, by
            rw [abs_of_nonneg (mul_nonneg u.2.1 hc0)]
            rcases max_cases 0 (2 * π - T / 2 - ang x) with ⟨e, -⟩ | ⟨e, -⟩ <;>
              linarith [show c x = _ from e]⟩)) fun hh => .inr (.inl (hh.trans hη)))
      refine ⟨⟨h3 hx.1, h1.2, hx.2.2.imp (fun hh => ?_) fun hh => ?_⟩, h2, hub⟩
      · rw [show ang (Θ (u * c x) x) = ang x + u * c x from h2]
        linarith [mul_nonneg u.2.1 hc0]
      · rw [h4 (hh.trans hη)]
        exact hh
    refine IsGroupoidEquiv.of_push hA (fun p => Θ (p.1 * c p.2) p.2)
      (continuousOn_turn h ((continuous_const.max continuous_id).comp_continuousOn
        (continuousOn_const.sub (hangc.mono fun x hx => ⟨hx.1.le, hx.2.1⟩))))
      (fun x _ => by simp [h.flow_zero]) (fun u x hx => (key x hx u).1)
      (fun u x hx => ?_) fun x hx => ?_
    · obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := key x (hA x hx) u
      have h5 : 0 ≤ (u : ℝ) * c x := mul_nonneg u.2.1 (le_max_left _ _)
      refine ⟨h1, h2, ?_⟩
      rw [h3]
      exact ⟨by linarith [hx.2.2.1], h4⟩
    · obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := key x hx 1
      rw [Icc.coe_one, one_mul] at h1 h2 h3 h4 ⊢
      refine ⟨h1, h2, ?_⟩
      rw [h3]
      exact ⟨by linarith [show 2 * π - T / 2 - ang x ≤ c x from le_max_right _ _], h4⟩

/-- The exterior less the sheet is turned onto the band between two levels next to the sheet. -/
private theorem isGroupoidEquiv_band (h : IsSheetTurning (toSphereThree ∘ τ) φ Θ ε)
    (hX : IsSurfaceExterior F τ E φ) {δ T : ℝ} (hT0 : 0 < T) (hTε : T ≤ ε)
    (hδT : 2 * π * δ = T / 2) :
    IsGroupoidEquiv {x | 0 ≤ E.height x ∧ ∃ t ∈ Icc δ (1 - δ),
        φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)} {x | 0 ≤ E.height x ∧ φ x ≠ 1} ∧
      (IsConnected {x | 0 ≤ E.height x ∧ φ x ≠ 1} →
        IsConnected {x | 0 ≤ E.height x ∧ ∃ t ∈ Icc δ (1 - δ),
          φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)}) := by
  have hπ := Real.pi_gt_three
  have hε1 := h.lt_one
  have hδ0 : 0 < δ := by nlinarith
  let ang : SphereThree → ℝ := fun x => Complex.arg (-φ x) + π
  let W : Set SphereThree := {x | 0 ≤ E.height x ∧ φ x ≠ 1}
  have hangW : ∀ x ∈ W, ang x ∈ Ioo 0 (2 * π) ∧ φ x = Complex.exp (ang x * Complex.I) :=
    fun x hx => ⟨(angle_spec hX hx).1, (angle_spec hX hx).2.1⟩
  have hangE : ∀ {x : SphereThree} {t : ℝ}, t ∈ Ioo 0 (2 * π) →
      φ x = Complex.exp (t * Complex.I) → ang x = t ∧ φ x ≠ 1 := angle_eq
  have hangc : ContinuousOn ang W := continuousOn_angle h hX
  -- the exterior less the sheet is turned onto the band
  set B : Set SphereThree := {x | 0 ≤ E.height x ∧ ∃ t ∈ Icc δ (1 - δ),
    φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)}
  have hB : ∀ x, x ∈ B ↔ x ∈ W ∧ ang x ∈ Icc (T / 2) (2 * π - T / 2) := by
    refine fun x => ⟨fun ⟨h0, t, ht, hx⟩ => ?_, fun ⟨hx, hl⟩ => ?_⟩
    · obtain ⟨e1, e2⟩ := hangE (t := 2 * π * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ hx
      refine ⟨⟨h0, e2⟩, ?_⟩
      rw [e1, ← hδT]
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · refine ⟨hx.1, ang x / (2 * π), ?_, ?_⟩
      · rw [← hδT] at hl
        rw [mem_Icc, le_div_iff₀ Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
        constructor <;> linarith [hl.1, hl.2]
      · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
        exact (hangW x hx).2
  set c : SphereThree → ℝ := fun x => max (T / 2) (min (ang x) (2 * π - T / 2)) - ang x
  have hcc : ContinuousOn c W :=
    ((continuous_const.max (continuous_id.min continuous_const)).comp_continuousOn hangc).sub hangc
  have hcase : ∀ x, ang x < T / 2 ∧ c x = T / 2 - ang x ∨
      ang x ∈ Icc (T / 2) (2 * π - T / 2) ∧ c x = 0 ∨
        2 * π - T / 2 < ang x ∧ c x = 2 * π - T / 2 - ang x := fun x => by
    simp only [c]
    rcases lt_or_ge (ang x) (T / 2) with hl | hl
    · exact .inl ⟨hl, by rw [min_eq_left (by linarith), max_eq_left hl.le]⟩
    rcases le_or_gt (ang x) (2 * π - T / 2) with hr | hr
    · exact .inr (.inl ⟨⟨hl, hr⟩, by rw [min_eq_left hr, max_eq_right hl, sub_self]⟩)
    · exact .inr (.inr ⟨hr, by rw [min_eq_right hr.le, max_eq_right (by linarith)]⟩)
  have key : ∀ x ∈ W, ∀ u : unitInterval, Θ (u * c x) x ∈ W ∧
      ang (Θ (u * c x) x) = ang x + u * c x := fun x hx u => by
    obtain ⟨hp, hq⟩ := (hangW x hx).1
    obtain ⟨h1, h2, -⟩ := turn_angle h hX hTε hx (c := u * c x) (by
        rcases hcase x with ⟨k, e⟩ | ⟨⟨k, k'⟩, e⟩ | ⟨k, e⟩ <;>
          constructor <;> nlinarith [u.2.1, u.2.2]) (by
        rcases hcase x with ⟨k, e⟩ | ⟨-, e⟩ | ⟨k, e⟩
        · exact .inr (.inr ⟨.inl (by linarith), abs_le.2
            ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩⟩)
        · exact .inl (by rw [e, mul_zero])
        · exact .inr (.inr ⟨.inr (by linarith), abs_le.2
            ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩⟩))
    exact ⟨h1, h2⟩
  have hfix : ∀ x ∈ B, c x = 0 := fun x hx => by
    obtain ⟨-, hl, hr⟩ := (hB x).1 hx
    simp only [c, min_eq_left hr, max_eq_right hl, sub_self]
  have hend : ∀ x ∈ W, Θ (c x) x ∈ B := fun x hx => by
    obtain ⟨k1, k2⟩ := key x hx 1
    rw [Icc.coe_one, one_mul] at k1 k2
    refine (hB _).2 ⟨k1, ?_⟩
    rw [k2, show ang x + c x = max (T / 2) (min (ang x) (2 * π - T / 2)) by simp only [c]; ring]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hBW : IsGroupoidEquiv B W :=
    IsGroupoidEquiv.of_push (fun x hx => ((hB x).1 hx).1) (fun p => Θ (p.1 * c p.2) p.2)
      (continuousOn_turn h hcc) (fun x _ => by simp [h.flow_zero]) (fun u x hx => (key x hx u).1)
      (fun u x hx => by simpa [hfix x hx, h.flow_zero] using hx)
      fun x hx => by simpa using hend x hx
  refine ⟨hBW, fun hW => ?_⟩
  convert hW.image (fun x => Θ (c x) x)
    (h.continuous_flow.comp_continuousOn (hcc.prodMk continuousOn_id)) using 1
  refine subset_antisymm (fun x hx => ⟨x, ((hB x).1 hx).1, ?_⟩) (image_subset_iff.2 hend)
  simp [hfix x hx, h.flow_zero]

/-- **The levels and the band.**  Where the germs of the first piece are onto, the levels over
the ends of some short symmetric cut of the circle and the band between them are connected, and
both levels carry the fundamental group of the band. -/
theorem IsSheetTurning.exists_levels (h : IsSheetTurning (toSphereThree ∘ τ) φ Θ ε)
    (hX : IsSurfaceExterior F τ E φ) {g : ℕ} (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g)
    (H : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ η →
      P₀.height = E.cutHeight φ η →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = ∅ → P₀.IsTaut → IsGermOnto P₀.height P₀.sign) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 2 * π * δ ≤ ε ∧
      IsConnected {x | 0 ≤ E.height x ∧ ∃ t ∈ Icc δ (1 - δ),
        φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)} ∧
      ∀ c, c = δ ∨ c = 1 - δ →
        IsConnected {x | 0 ≤ E.height x ∧ φ x = Complex.exp ((2 * π * c : ℝ) * Complex.I)} ∧
        ∀ (hc : {x | 0 ≤ E.height x ∧ φ x = Complex.exp ((2 * π * c : ℝ) * Complex.I)} ⊆
          {x | 0 ≤ E.height x ∧ ∃ t ∈ Icc δ (1 - δ),
            φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)}) x,
          Bijective (FundamentalGroup.map (ContinuousMap.inclusion hc) x) := by
  have hπ := Real.pi_gt_three
  have hε := h.pos
  have hε1 := h.lt_one
  have hsε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  obtain ⟨η, hcol, hη⟩ := ((eventually_isGroupoidEquiv_collars hX hg hF H).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨a, ⟨hplus, hminus⟩, ha⟩ := (hcol.and (Ioo_mem_nhdsGT hsε)).exists
  set T := Real.arcsin a
  have hsT : Real.sin T = a := Real.sin_arcsin (by linarith [ha.1])
    (by linarith [ha.2, Real.sin_le_one ε])
  have hT0 : 0 < T := Real.arcsin_pos.2 ha.1
  have hTε : T < ε := by
    rw [show T = Real.arcsin a from rfl, Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩]
    exact ha.2
  set δ := T / (4 * π)
  have hδ0 : 0 < δ := by positivity
  have hδT : 2 * π * δ = T / 2 := by
    simp only [δ]
    field_simp
    ring
  have hδ4 : δ < 1 / 4 := by nlinarith
  let W : Set SphereThree := {x | 0 ≤ E.height x ∧ φ x ≠ 1}
  have hangE : ∀ {x : SphereThree} {t : ℝ}, t ∈ Ioo 0 (2 * π) →
      φ x = Complex.exp (t * Complex.I) → φ x ≠ 1 := fun ht hx => (angle_eq ht hx).2
  have hopen := isGroupoidEquiv_openLevel h hX hη.2 ha hplus hminus
  obtain ⟨hBW, hBconn⟩ := isGroupoidEquiv_band h hX hT0 hTε.le hδT
  -- the exterior is pushed into its open part
  obtain ⟨Φ, hΦ, hΦ0, hΦφ, hΦkeep, hΦ1⟩ := exists_radialPush hX
  have hclose : ∀ S : Set ℂ, IsGroupoidEquiv {x | 0 < E.height x ∧ φ x ∈ S}
      {x | 0 ≤ E.height x ∧ φ x ∈ S} := fun S =>
    IsGroupoidEquiv.of_push (fun x hx => ⟨hx.1.le, hx.2⟩) Φ
      (hΦ.mono (prod_mono subset_rfl fun x hx => hx.1)) (fun x hx => hΦ0 x hx.1)
      (fun u x hx => ⟨(hΦφ u x hx.1).1, show φ (Φ (u, x)) ∈ S by
        rw [(hΦφ u x hx.1).2]; exact hx.2⟩)
      (fun u x hx => ⟨hΦkeep u x hx.1, show φ (Φ (u, x)) ∈ S by
        rw [(hΦφ u x hx.1.le).2]; exact hx.2⟩)
      fun x hx => ⟨hΦ1 x hx.1, show φ (Φ (1, x)) ∈ S by rw [(hΦφ 1 x hx.1).2]; exact hx.2⟩
  -- the closed levels
  have hlevel : ∀ t, t = T / 2 ∨ t = 2 * π - T / 2 →
      IsConnected {x | 0 ≤ E.height x ∧ φ x = Complex.exp (t * Complex.I)} ∧
      IsGroupoidEquiv {x | 0 ≤ E.height x ∧ φ x = Complex.exp (t * Complex.I)} W := fun t ht => by
    have htI : t ∈ Ioo 0 (2 * π) := by rcases ht with rfl | rfl <;> constructor <;> linarith
    refine ⟨?_, ((hopen t ht).trans (hclose {1}ᶜ)).of_subset
      (hclose {Complex.exp (t * Complex.I)}).toIsGroupoidOnto
      fun x hx => ⟨hx.1, hangE htI hx.2⟩⟩
    obtain ⟨θ, hθ, hθt⟩ : ∃ θ : ℝ, |θ| ≤ ε ∧
        Complex.exp (t * Complex.I) = Complex.exp (θ * Complex.I) := by
      rcases ht with rfl | rfl
      · exact ⟨T / 2, by rw [abs_of_pos (half_pos hT0)]; linarith, rfl⟩
      · refine ⟨-(T / 2), by rw [abs_neg, abs_of_pos (half_pos hT0)]; linarith, ?_⟩
        rw [show ((2 * π - T / 2 : ℝ) : ℂ) * Complex.I =
          ((-(T / 2) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
          Complex.exp_two_pi_mul_I, mul_one]
    have himage := (h.bijOn_level (show (3 : ℝ) / 4 ≤ 1 by norm_num) (by norm_num) hθ).image_eq
    have hside : ∀ w : ℂ, {x | 0 ≤ E.height x ∧ φ x = w} =
        {x | x ∉ (toSphereThree ∘ τ) '' (univ ×ˢ ball (0 : ℂ) 1) ∧ φ x = w} := fun w =>
      Set.ext fun x => and_congr_left fun _ => Set.ext_iff.1 hX.side_eq x
    rw [hθt, hside, ← himage, ← hside]
    exact hX.isConnected_sheet.image _ (h.contMDiff_flow_apply θ).continuous.continuousOn
  obtain ⟨hL, hLW⟩ := hlevel (T / 2) (.inl rfl)
  have hWconn : IsConnected W := by
    obtain ⟨o, ho⟩ := hL.nonempty
    refine ⟨⟨o, hLW.subset ho⟩, isPreconnected_of_forall o fun y hy => ?_⟩
    obtain ⟨l, hl, γ, hγ⟩ := hLW.joined y hy
    exact ⟨{x | 0 ≤ E.height x ∧ φ x = Complex.exp ((T / 2 : ℝ) * Complex.I)} ∪ range γ,
      union_subset hLW.subset (range_subset_iff.2 hγ), Or.inl ho,
      Or.inr ⟨0, γ.source⟩,
      hL.isPreconnected.union l hl ⟨1, γ.target⟩
        (isPreconnected_range γ.continuous)⟩
  refine ⟨δ, hδ0, hδ4, by linarith, ?_, fun d hd => ?_⟩
  · exact hBconn hWconn
  · obtain ⟨t, ht, heq⟩ : ∃ t, (t = T / 2 ∨ t = 2 * π - T / 2) ∧ t = 2 * π * d :=
      ⟨_, hd.imp (fun e => by rw [e, hδT]) (fun e => by rw [e, mul_sub, hδT, mul_one]), rfl⟩
    obtain ⟨hc1, hc2⟩ := hlevel t ht
    rw [heq] at hc1 hc2
    exact ⟨hc1, fun hc x => hc2.bijective_map_of_common hBW hc x⟩

end FarFloer.FibredDetection

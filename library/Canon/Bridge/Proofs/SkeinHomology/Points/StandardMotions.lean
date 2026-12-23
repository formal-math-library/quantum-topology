/-
The framed centres of the standard motions of discs.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigFrames
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations

/-!
# Frames of the standard motions

Read in the plane, run in a smooth time that stands still near the ends, the motions of discs that
carry associativity and the units give points moving in a row, the half turn gives two crossing
points from the planes of a pair to the planes of a pair exchanged, and the full turn gives the
twist. Configurations compose as their affine maps do.

## Main definitions

* `RibbonGraphB.IsMotionTime`: the times.
* `RibbonGraphB.discFrames`: the framed centres at one time of chosen discs of a motion.

## Main statements

* `RibbonGraphB.configMap_comp`, `configFrame_comp`: discs inside discs.
* `RibbonGraphB.isRowPath_assoc`, `isRowPath_grow`, `isCrossPath_halfTurn`.
* `RibbonGraphB.SkeinCat.pointCoupon_map_twist_fullTurn`.
-/

open CategoryTheory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff unitInterval Real

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A smooth time in `[0, 1]` that stands still at `0` and at `1` near the ends. -/
structure IsMotionTime (τ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ τ
  mem : ∀ t, τ t ∈ Icc (0 : ℝ) 1
  bottom : ∀ᶠ t in 𝓝 0, τ t = 0
  top : ∀ᶠ t in 𝓝 1, τ t = 1

theorem isMotionTime_smoothStep {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    IsMotionTime (smoothStep p q) where
  contDiff := contDiff_smoothStep p q
  mem t := ⟨smoothStep_nonneg p q t, smoothStep_le_one p q t⟩
  bottom := (eventually_le_nhds hp).mono fun _ h => smoothStep_of_le hpq h
  top := (eventually_ge_nhds hq).mono fun _ h => smoothStep_of_ge hpq h

variable {s r n : ℕ} {τ : ℝ → ℝ}

/-- The framed centres of the discs `f` of a motion at the time `τ`. -/
def discFrames (m : Canon.DiscMotion s r) (f : Fin n → Fin s) (τ : ℝ → I) (i : Fin n) (t : ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  configFrame ((m.config (τ t)).centre (f i)) ((m.config (τ t)).scale (f i))

variable (hτ : IsMotionTime τ)

/-- The time as a point of the interval. -/
abbrev IsMotionTime.clock (t : ℝ) : I :=
  ⟨τ t, hτ.mem t⟩

include hτ in
theorem IsMotionTime.clock_zero : hτ.clock 0 = 0 :=
  Subtype.ext hτ.bottom.self_of_nhds

include hτ in
theorem IsMotionTime.clock_one : hτ.clock 1 = 1 :=
  Subtype.ext hτ.top.self_of_nhds

/-- A disc inside a disc is the disc of the composite affine map. -/
theorem configMap_comp (a w : ℂ) {b v : ℂ} (hv : v ≠ 0) (h' : ‖b‖ + ‖v‖ ≤ 1) :
    configMap a w ∘ configMap b v = configMap (a + w * b) (w * v) := by
  funext p
  rw [comp_apply, configMap, planeCoord_configMap, configMap]
  refine congrArg planeCoord.symm ?_
  rw [spreadMap, squeeze_spreadMap hv h', spreadMap]
  ring_nf

/-- The frame of a disc inside a disc is carried by the disc around it. -/
theorem configFrame_comp {a w b v : ℂ} (hw : w ≠ 0) (h : ‖a‖ + ‖w‖ ≤ 1) (hv : v ≠ 0)
    (h' : ‖b‖ + ‖v‖ ≤ 1) :
    (configMap a w (configFrame b v).1,
      fderiv ℝ (configMap a w) (configFrame b v).1 (configFrame b v).2) =
        configFrame (a + w * b) (w * v) := by
  have hd : ∀ {a w : ℂ}, w ≠ 0 → ‖a‖ + ‖w‖ ≤ 1 → Differentiable ℝ (configMap a w) :=
    fun hw h => (contDiff_planeCoord_symm.comp ((isPlaneEmbedding_spreadMap hw h).contDiff.comp
      contDiff_planeCoord)).differentiable (by simp)
  have hsum : ‖a + w * b‖ + ‖w * v‖ ≤ 1 := by
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg w, norm_nonneg a]
  rw [← configMap_frame hv h', ← configMap_frame (mul_ne_zero hw hv) hsum,
    ← configMap_comp a w hv h', fderiv_comp _ (hd hw h _) (hd hv h' _)]
  rfl

include hτ in
/-- **The motion of associativity moves three points in a row.** -/
theorem isRowPath_assoc (r : ℕ) :
    IsRowPath (discFrames (Canon.DiscMotion.assoc r) ![0, Fin.succ 0, Fin.succ (Fin.succ 0)]
      hτ.clock) := by
  let a : Fin 3 → ℝ → ℝ :=
    ![fun t => (τ t - 3) / 4, fun t => (2 * τ t - 1) / 4, fun t => (2 + τ t) / 4]
  let w : Fin 3 → ℝ → ℝ := ![fun t => (1 + τ t) / 4, fun _ => 1 / 4, fun t => (2 - τ t) / 4]
  have e : discFrames (Canon.DiscMotion.assoc r) ![0, Fin.succ 0, Fin.succ (Fin.succ 0)] hτ.clock =
      fun i t => configFrame (a i t : ℂ) (w i t : ℂ) := by
    funext i t
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have hc := hτ.contDiff
  have hend : ∀ {t c : ℝ}, τ t = c → τ 0 = c → ∀ i, a i t = a i 0 ∧ w i t = w i 0 := by
    intro t c h h' i
    fin_cases i <;> simp [a, w, h, h']
  rw [e]
  refine isRowPath_configFrame (fun i => ?_) (fun i => ?_) (fun i t => ?_) (fun i t _ => ?_)
    (fun t _ => ?_) (fun i => hτ.bottom.mono fun t h => hend h hτ.bottom.self_of_nhds i)
    fun i => hτ.top.mono fun t h => ?_
  · fin_cases i <;> simp only [a, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp <;> fun_prop
  · fin_cases i <;> simp only [w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp <;> fun_prop
  · have := hτ.mem t
    fin_cases i <;> simp [a, abs_lt] <;> constructor <;> linarith [this.1, this.2]
  · have := hτ.mem t
    fin_cases i <;> simp [w] <;> linarith [this.1, this.2]
  · have := hτ.mem t
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [a] <;> linarith [this.1, this.2]
  · fin_cases i <;> simp [a, w, h, hτ.top.self_of_nhds]

include hτ in
/-- **A growing disc with centre on the real axis moves one point in a row.** -/
theorem isRowPath_grow (r : ℕ) {ε : ℝ} (hε : ε ∈ Icc (-1 : ℝ) 1) (hn : ‖(ε : ℂ)‖ = 1) :
    IsRowPath (discFrames (Canon.DiscMotion.grow r (ε : ℂ) hn) (fun _ : Fin 1 => 0) hτ.clock) := by
  let a : Fin 1 → ℝ → ℝ := fun _ t => ε * ((1 - τ t) / 2)
  let w : Fin 1 → ℝ → ℝ := fun _ t => (1 + τ t) / 2
  have e : discFrames (Canon.DiscMotion.grow r (ε : ℂ) hn) (fun _ : Fin 1 => 0) hτ.clock =
      fun i t => configFrame (a i t : ℂ) (w i t : ℂ) := by
    funext i t
    simp [discFrames, Canon.DiscMotion.grow, a, w]
  have hc := hτ.contDiff
  rw [e]
  refine isRowPath_configFrame (fun i => by simp only [a]; fun_prop)
    (fun i => by simp only [w]; fun_prop) (fun i t => ?_) (fun i t _ => ?_)
    (fun t _ => Subsingleton.strictMono _)
    (fun i => hτ.bottom.mono fun t h => by simp [a, w, h, hτ.bottom.self_of_nhds])
    fun i => hτ.top.mono fun t h => by simp [a, w, h, hτ.top.self_of_nhds]
  · have := hτ.mem t
    simp only [a, abs_mul]
    rw [abs_of_nonneg (show 0 ≤ (1 - τ t) / 2 by linarith [this.2])]
    exact (mul_le_of_le_one_left (by linarith [this.2]) (abs_le.2 hε)).trans_lt
      (by linarith [this.1])
  · simp only [w]
    linarith [(hτ.mem t).1]

include hτ in
/-- The centre of the half turn at the two ends, and its height. -/
theorem halfTurn_frames (r : ℕ) (i : Fin 2) (t : ℝ) :
    discFrames (Canon.DiscMotion.halfTurn r) ![0, Fin.succ 0] hτ.clock i t =
      configFrame ((pairSign i / 2 : ℝ) * Complex.exp ((π * τ t : ℝ) * Complex.I))
        ((1 / 2 : ℝ) : ℂ) := by
  fin_cases i <;> simp [discFrames, Canon.DiscMotion.halfTurn, pairSign] <;> ring_nf

include hτ in
/-- **The half turn moves two points that cross.** -/
theorem isCrossPath_halfTurn (r : ℕ) :
    IsCrossPath (discFrames (Canon.DiscMotion.halfTurn r) ![0, Fin.succ 0] hτ.clock) := by
  let a : Fin 2 → ℝ → ℂ := fun i t =>
    (pairSign i / 2 : ℝ) * Complex.exp ((π * τ t : ℝ) * Complex.I)
  let w : Fin 2 → ℝ → ℝ := fun _ _ => 1 / 2
  have e : discFrames (Canon.DiscMotion.halfTurn r) ![0, Fin.succ 0] hτ.clock =
      fun i t => configFrame (a i t) (w i t : ℂ) :=
    funext fun i => funext fun t => halfTurn_frames hτ r i t
  have hn : ∀ i t, ‖a i t‖ = 1 / 2 := fun i t => by
    simp only [a]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I]
    fin_cases i <;> norm_num [pairSign]
  have him : ∀ i t, (a i t).im = pairSign i / 2 * Real.sin (π * τ t) := fun i t => by
    simp only [a]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hc : ∀ i, ContDiff ℝ ∞ (a i) := fun i =>
    contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hτ.contDiff)).mul contDiff_const))
  rw [e]
  refine isCrossPath_configFrame hc (fun _ => contDiff_const) (fun i t => by rw [hn]; norm_num)
    (fun i t _ => by norm_num) (fun t _ h => ?_) (fun t _ => ?_)
    (fun i => hτ.bottom.mono fun t h => ⟨by simp [a, h, hτ.bottom.self_of_nhds], rfl⟩)
    fun i => hτ.top.mono fun t h => ⟨by simp [a, h, hτ.top.self_of_nhds], rfl⟩
  · have h' : ((pairSign 0 / 2 : ℝ) : ℂ) = ((pairSign 1 / 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) h
    norm_num [pairSign] at h'
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg (hτ.mem t).1)
      (mul_le_of_le_one_right Real.pi_nonneg (hτ.mem t).2)
    simp only [configRadius, hn, him]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    simp [pairSign]
    linarith

include hτ in
theorem halfTurn_frames_zero (r : ℕ) (i : Fin 2) :
    discFrames (Canon.DiscMotion.halfTurn r) ![0, Fin.succ 0] hτ.clock i 0 =
      SkeinCat.pairFrame i := by
  rw [halfTurn_frames hτ, hτ.bottom.self_of_nhds, ← configFrame_pair]
  simp

include hτ in
theorem halfTurn_frames_one (r : ℕ) (i : Fin 2) :
    discFrames (Canon.DiscMotion.halfTurn r) ![0, Fin.succ 0] hτ.clock i 1 =
      SkeinCat.pairFrame (Equiv.swap (0 : Fin 2) 1 i) := by
  rw [halfTurn_frames hτ, hτ.top.self_of_nhds, ← configFrame_pair]
  fin_cases i <;> norm_num [pairSign]

include hτ in
/-- The frame of the full turn. -/
theorem fullTurn_frames (r : ℕ) (t : ℝ) :
    discFrames (Canon.DiscMotion.fullTurn r) (fun _ : Fin 1 => 0) hτ.clock 0 t =
      ((1 / 2, 1 / 2), (1 * Real.cos (2 * π * τ t), 1 * Real.sin (2 * π * τ t))) := by
  show configFrame 0 (Complex.exp ((2 * π * τ t : ℝ) * Complex.I)) = _
  rw [configFrame_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_mul, one_mul]

namespace SkeinCat

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)

include hτ in
/-- **The full turn is the twist.** -/
theorem pointCoupon_map_twist_fullTurn (r : ℕ) (a : C)
    (hx : IsFramePath (discFrames (Canon.DiscMotion.fullTurn r) (fun _ : Fin 1 => 0) hτ.clock))
    (hA : (rowBoundary (pointRow a)).pts = framedPoints
      (discFrames (Canon.DiscMotion.fullTurn r) (fun _ : Fin 1 => 0) hτ.clock · 0) fun _ => a)
    (hB : (rowBoundary (pointRow a)).pts = framedPoints
      (discFrames (Canon.DiscMotion.fullTurn r) (fun _ : Fin 1 => 0) hτ.clock · 1) fun _ => a) :
    (pointCoupon k θ hθ).map (θ.hom.app a) = frameTrack k θ hx hA hB := by
  have e : discFrames (Canon.DiscMotion.fullTurn r) (fun _ : Fin 1 => 0) hτ.clock =
      fun (_ : Fin 1) t => ((1 / 2, 1 / 2),
        ((fun _ => (1 : ℝ)) t * Real.cos ((fun t => 2 * π * τ t) t),
          (fun _ => (1 : ℝ)) t * Real.sin ((fun t => 2 * π * τ t) t))) := by
    funext i t
    obtain rfl := Subsingleton.elim i 0
    exact fullTurn_frames hτ r t
  have hx' := e ▸ hx
  rw [pointCoupon_map_twist k θ hθ a (p := fun _ => (1 / 2, 1 / 2)) (r := fun _ => 1)
    (φ := fun t => 2 * π * τ t) contDiff_const contDiff_const (contDiff_const.mul hτ.contDiff)
    (fun _ _ => one_pos) (hτ.bottom.mono fun t h => ⟨rfl, rfl, by simp [h]⟩)
    (hτ.top.mono fun t h => ⟨rfl, rfl, by simp [h]⟩) hx' (by simpa only [e] using hA)
    (by simpa only [e] using hB)]
  exact frameTrack_congr k θ _ _ _ _ _ _ fun i t _ => by rw [e]

end SkeinCat

end RibbonGraphB

end

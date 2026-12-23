/-
Curves transferred to the discs of two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleReadings
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlue
import Canon.Lemmas.BorderedFloer.Strips.East.LimitSheets

/-!
# Transferred curves

Off the closed inner half discs of two merging sheets let a curve be moved to the old source, over
a deformed projection, with values on the sheets of the form of the pair.  Then the readings of
the pair continue it over the discs, and if the moved curves converge to the curve of the model
off the inner discs then so do the continuations everywhere.

## Main definitions

* `BorderedFloer.Strips.East.DoublePair.IsTransfer`: the moved curves.
* `BorderedFloer.Strips.East.DoublePair.transferMap`: the continuation over the discs.

## Main results

* `BorderedFloer.Strips.East.DoublePair.IsTransfer.transferMap_eq`: outside it is the moved curve.
* `BorderedFloer.Strips.East.DoublePair.tendsto_pair`: the pairs converge.
* `BorderedFloer.Strips.East.DoublePair.tendsto_transferMap`: the continuations converge.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

/-- A function real on the axis continued by conjugation commutes with it. -/
theorem upperReflect_conj {f : ℂ → ℂ} {w : ℂ} (hreal : w.im = 0 → (f w).im = 0) :
    upperReflect f (conj w) = conj (upperReflect f w) := by
  rcases lt_trichotomy w.im 0 with h | h | h
  · rw [upperReflect_of_nonneg (by rw [Complex.conj_im]; linarith), upperReflect, if_neg h.not_ge,
      Complex.conj_conj]
  · rw [Complex.conj_eq_iff_im.2 h, upperReflect_of_nonneg h.ge,
      Complex.conj_eq_iff_im.2 (hreal h)]
  · rw [upperReflect_of_nonneg h.le, upperReflect,
      if_neg (show ¬0 ≤ (conj w).im by rw [Complex.conj_im]; linarith), Complex.conj_conj]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

namespace DoublePair

variable (D : DoublePair M t₀)

/-- The points off the closed half discs of radius `r` on the two sheets. -/
def far (r : ℝ) : Set X :=
  {a | ∀ k, a ∉ D.sheet k '' (closedBall 0 r ∩ {w | 0 ≤ w.im})}

variable {D}

/-- A point is off the discs exactly when its coordinates in them are large. -/
theorem mem_far_iff {r : ℝ} (hr : r < D.radius) {a : X} :
    a ∈ D.far r ↔ ∀ k, a ∈ D.disc k → r < ‖D.coordOf k a‖ := by
  refine ⟨fun ha k hk => ?_, fun ha k => ?_⟩
  · obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    exact lt_of_not_ge fun hle => ha k ⟨_, ⟨mem_closedBall_zero_iff.2 hle, hw.2⟩, he⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hd, he, -⟩ := D.sheet_spec k ⟨closedBall_subset_ball hr hw.1, hw.2⟩
    have := ha k hd
    rw [he] at this
    exact this.not_ge (mem_closedBall_zero_iff.1 hw.1)

/-- The points off smaller discs include those off larger ones. -/
theorem far_anti {r r' : ℝ} (h : r ≤ r') : D.far r' ⊆ D.far r := fun _ ha k hk =>
  ha k (image_mono (inter_subset_inter_left _ (closedBall_subset_closedBall h)) hk)

/-- The points off closed discs form an open set. -/
theorem isOpen_far [T2Space X] {r : ℝ} (hr : r < D.radius) : IsOpen (D.far r) := by
  rw [show D.far r = (⋃ k, D.sheet k '' (closedBall 0 r ∩ {w | 0 ≤ w.im}))ᶜ by
    ext; simp [far]]
  exact (isClosed_iUnion_of_finite fun k => (((isCompact_closedBall (0 : ℂ) r).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
      ((D.continuousOn_sheet k).mono (inter_subset_inter_left _
        (closedBall_subset_ball hr)))).isClosed).isOpen_compl

variable (D) in
/-- A curve `(u', v')` moved by `Φ` to the old source off the inner half discs, over the deformed
projection, with values on the sheets in the form of the pair `η`. -/
structure IsTransfer (b : M.data.Parameter) (β : ℝ) (s : ℝ × ℝ) (η : Bool → ℂ → ℂ) {X' : Type}
    [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] (u' : X' → H.Surface)
    (v' : X' → ℂ) (Pm' Pp' E' : Set X') (Φ : X → X') : Prop where
  /-- The numbers are small. -/
  small : 0 < s.1 ∧ 0 < s.2 ∧ 8 * s.1 < D.gluingRadius ∧ 8 * s.2 < D.gluingRadius
  /-- The motion is continuous. -/
  continuousOn : ContinuousOn Φ (D.far D.gluingRadius)
  /-- It is injective. -/
  injOn : InjOn Φ (D.far D.gluingRadius)
  /-- It is open. -/
  isOpen_image : ∀ A ⊆ D.far D.gluingRadius, IsOpen A → IsOpen (Φ '' A)
  /-- It keeps the punctures. -/
  mem_iff : ∀ a ∈ D.far D.gluingRadius,
    (Φ a ∈ Pm' ↔ a ∈ Pm) ∧ (Φ a ∈ Pp' ↔ a ∈ Pp) ∧ (Φ a ∈ E' ↔ a ∈ E)
  /-- It keeps the boundary. -/
  boundary_iff : ∀ a ∈ D.far D.gluingRadius, Φ a ∈ (𝓡∂ 2).boundary X' ↔ a ∈ (𝓡∂ 2).boundary X
  /-- It lies over the deformed projection. -/
  map : ∀ a ∈ D.far D.gluingRadius, a ∉ Pm ∪ Pp → v' (Φ a) = M.data.deform b a
  /-- The deformed projection on the sheets. -/
  shift : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im},
    M.data.deform b (D.sheet k w) = eastPoint (t₀ + β) w
  /-- The functions of the pair are holomorphic. -/
  holomorphic : (∀ j, DifferentiableOn ℂ (η j) (ball 0 D.radius)) ∧ η true 0 = η false 0 ∧
    ∀ j, ∀ w ∈ ball (0 : ℂ) D.radius, η j (conj w) = conj (η j w)
  /-- The values on the sheets. -/
  value : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius < ‖w‖ →
    u' (Φ (D.sheet k w)) ∈ H.endChart.source ∧
      H.endChart (u' (Φ (D.sheet k w))) = Complex.exp ((D.angle : ℂ) * Complex.I +
        doubleLog s.1 s.2 D.left D.right D.lower (sheetRoot s.1 s.2 k w) +
        pairFunction (η true) (η false) s.1 s.2 (sheetRoot s.1 s.2 k w))

variable (D) in
/-- The constant that matches a sheet of a pair. -/
def matchShift (s : ℝ × ℝ) (k : Bool) : ℝ :=
  if k then 0 else (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2

variable (D) in
/-- The logarithm of the quotient of a pair by the centre on a sheet. -/
def transferValue (s : ℝ × ℝ) (η : Bool → ℂ → ℂ) (k : Bool) (w : ℂ) : ℂ :=
  D.pairValue s η k w + D.matchShift s k - D.holo k w

open scoped Classical in
variable (D) in
/-- The continuation of `f` over the discs by the readings of a pair. -/
def transferMap (s : ℝ × ℝ) (η : Bool → ℂ → ℂ) (f : X → H.Surface) (a : X) : H.Surface :=
  if h : ∃ k, a ∈ D.disc k then H.endChart.symm (H.endChart (M.centre a) *
    Complex.exp (D.transferValue s η h.choose (D.coordOf h.choose a)))
  else f a

variable {s : ℝ × ℝ} {η : Bool → ℂ → ℂ}

/-- The continuation in a disc. -/
theorem transferMap_of_mem (f : X → H.Surface) {k : Bool} {a : X} (ha : a ∈ D.disc k) :
    D.transferMap s η f a = H.endChart.symm (H.endChart (M.centre a) *
      Complex.exp (D.transferValue s η k (D.coordOf k a))) := by
  classical
  have h : ∃ k', a ∈ D.disc k' := ⟨k, ha⟩
  rw [transferMap, dif_pos h, D.eq_of_mem_disc h.choose_spec ha]

/-- The continuation outside the discs. -/
theorem transferMap_of_notMem (f : X → H.Surface) {a : X} (ha : ∀ k, a ∉ D.disc k) :
    D.transferMap s η f a = f a := by
  classical
  exact dif_neg fun ⟨k, hk⟩ => ha k hk

/-- In a disc the centre is the curve, in the chart at the puncture. -/
theorem centre_of_mem_disc {k : Bool} {a : X} (ha : a ∈ D.disc k) :
    M.centre a = u a ∧ u a ∈ H.endChart.source ∧ ‖H.endChart (u a)‖ < M.size := by
  have hne : (M.cover.nbhd (D.chart k) ∩ E).Nonempty :=
    ⟨_, (D.spec k).puncture.2.1, (D.spec k).puncture.1⟩
  have hn := M.cover.mem_nbhd ha.1
  exact ⟨M.isCentre.eqOn_east _ hne hn, M.cover.image_east _ hne hn⟩

/-- The exponential form of the centre on a sheet. -/
theorem endChart_centre_sheet {k : Bool} {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) (hw0 : w ≠ 0) :
    H.endChart (M.centre (D.sheet k w)) = Complex.exp
      (((if k then D.angle else D.angle + (D.left - D.lower) * Real.pi : ℝ) : ℂ) * Complex.I +
        D.holo k w + ((if k then D.left + D.right - D.lower else D.lower : ℝ) : ℂ) *
          upperLog w) := by
  have h := (D.spec k).value _ (planePoint_mem hw)
  rw [planePoint, edgeCoord_eastPoint, upperPower_of_ne _ hw0, ← planePoint, ← Complex.exp_add]
    at h
  exact h

namespace IsTransfer

variable {b : M.data.Parameter} {β : ℝ} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {u' : X' → H.Surface} {v' : X' → ℂ}
  {Pm' Pp' E' : Set X'} {Φ : X → X'}

/-- The roots of small numbers. -/
theorem abs_lt (h : D.IsTransfer b β s η u' v' Pm' Pp' E' Φ) {w : ℂ}
    (hw : D.gluingRadius < ‖w‖) : |s.1| < ‖w‖ / 8 ∧ |s.2| < ‖w‖ / 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.small
  rw [abs_of_pos h1, abs_of_pos h2]
  constructor <;> linarith

/-- **On the sheets** the moved curve is the centre times the exponential of the pair. -/
theorem endChart_value (h : D.IsTransfer b β s η u' v' Pm' Pp' E' Φ) (k : Bool) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) (hg : D.gluingRadius < ‖w‖) :
    H.endChart (u' (Φ (D.sheet k w))) = H.endChart (M.centre (D.sheet k w)) *
      Complex.exp (η k w + D.sheetShift s k w +
        sheetMixing s.1 s.2 w * (η k w - η (!k) w) + D.matchShift s k - D.holo k w) := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (D.gluingRadius_spec.1.trans hg)
  obtain ⟨hp, hq⟩ := h.abs_lt hg
  have hps := h.small
  obtain ⟨hs1, hs2⟩ := pairFunction_sheets (η₁ := η true) (η₂ := η false) hp hq
    (mul_pos hps.1 hps.2.1).ne' h.holomorphic.2.1
  rw [(h.value k w hw hg).2, endChart_centre_sheet hw hw0, ← Complex.exp_add]
  congr 1
  cases k
  · simp only [sheetRoot, Bool.false_eq_true, if_false, sheetShift, matchShift, Bool.not_false,
      hs2, doubleLog_inner (show s.1 < ‖w‖ / 8 by linarith [le_abs_self s.1])
        (show s.2 < ‖w‖ / 8 by linarith [le_abs_self s.2]) hps.1 hps.2.1 hw.2]
    push_cast
    ring
  · simp only [sheetRoot, if_true, sheetShift, matchShift, Bool.not_true, hs1,
      doubleLog_outer hp hq hw.2]
    push_cast
    ring

/-- **Where the correction is cut off** the continuation is the moved curve. -/
theorem transferMap_eq (h : D.IsTransfer b β s η u' v' Pm' Pp' E' Φ) {a : X}
    (ha : ∀ k, a ∈ D.disc k → D.cut.rOut ≤ ‖D.coordOf k a‖) :
    D.transferMap s η (fun x => u' (Φ x)) a = u' (Φ a) := by
  by_cases hk : ∃ k, a ∈ D.disc k
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    have hg : D.gluingRadius < ‖D.coordOf k a‖ := by
      obtain ⟨h0, h3, -⟩ := D.gluingRadius_spec
      linarith [ha k hk, D.cut.rIn_lt_rOut]
    have hv := h.endChart_value k hw hg
    rw [he] at hv
    rw [transferMap_of_mem _ hk, transferValue, pairValue_of_ge k (ha k hk), ← hv,
      H.endChart.left_inv (he ▸ (h.value k _ hw hg).1)]
  · push Not at hk
    exact transferMap_of_notMem _ hk

/-- The curve off the rims. -/
theorem transferMap_eq_of_far (h : D.IsTransfer b β s η u' v' Pm' Pp' E' Φ) {a : X}
    (ha : a ∈ D.far D.cut.rOut) : D.transferMap s η (fun x => u' (Φ x)) a = u' (Φ a) :=
  h.transferMap_eq fun k hk => ((mem_far_iff D.cut_lt).1 ha k hk).le

end IsTransfer

section Limit

variable {b : ℕ → M.data.Parameter} {β : ℕ → ℝ} {s : ℕ → ℝ × ℝ} {η : ℕ → Bool → ℂ → ℂ}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {Φ : ∀ n, X → Xn n}
  (hu : Continuous u) (hs : Tendsto s atTop (𝓝 0))
  (hT : ∀ᶠ n in atTop,
    D.IsTransfer (b n) (β n) (s n) (η n) (un n) (vn n) (Pmn n) (Ppn n) (En n) (Φ n))
  (hlim : ∀ a ∈ D.far D.gluingRadius,
    Tendsto (fun x : ℕ × X => un x.1 (Φ x.1 x.2)) (atTop ×ˢ 𝓝 a) (𝓝 (u a)))
include hu hs hT hlim

/-- **The pairs converge**: the matching constant, and with it added each function. -/
theorem tendsto_pair :
    Tendsto (fun n => (D.matchShift (s n) false : ℂ)) atTop
        (𝓝 (D.holo false 0 - D.holo true 0)) ∧
      ∀ k, ∀ r < D.radius, TendstoUniformlyOn (fun n w => η n k w + D.matchShift (s n) k)
        (upperReflect (D.holo k)) atTop (closedBall 0 r) := by
  obtain ⟨hρ0, hρ3, hρR⟩ := D.gluingRadius_spec
  have hreal : ∀ j, ∀ w ∈ ball (0 : ℂ) D.radius, w.im = 0 → (D.holo j w).im = 0 :=
    fun j => (D.spec j).holomorphic.2
  have hsymm : ∀ z ∈ ball (0 : ℂ) D.radius, conj z ∈ ball (0 : ℂ) D.radius := fun z hz => by
    simpa using hz
  have hg : ∀ j, DifferentiableOn ℂ (upperReflect (D.holo j)) (ball 0 D.radius) := fun j =>
    differentiableOn_upperReflect isOpen_ball hsymm
      ((D.spec j).holomorphic.1.continuousOn.mono inter_subset_left)
      ((D.spec j).holomorphic.1.mono inter_subset_left) (hreal j)
  have key : ∀ r, D.gluingRadius < r → r < D.radius →
      Tendsto (fun n => (D.matchShift (s n) false : ℂ)) atTop
          (𝓝 (D.holo false 0 - D.holo true 0)) ∧
        TendstoUniformlyOn (fun n => η n true) (upperReflect (D.holo true)) atTop
          (closedBall 0 r) ∧
        TendstoUniformlyOn (fun n w => η n false w + D.matchShift (s n) false)
          (upperReflect (D.holo false)) atTop (closedBall 0 r) := fun r hr hrR => by
    have hr0 : 0 < r := hρ0.trans hr
    set S := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    obtain ⟨hSc, hSp⟩ := isCompact_isPreconnected_semicircle hr0.le
    have hmem : ∀ w ∈ S, w ∈ ball (0 : ℂ) D.radius ∩ {z | 0 ≤ z.im} ∧ D.gluingRadius < ‖w‖ ∧
        ∀ k, D.sheet k w ∈ D.far D.gluingRadius := fun w hw => by
      have hwr := mem_sphere_zero_iff_norm.1 hw.1
      have hwb : w ∈ ball (0 : ℂ) D.radius ∩ {z | 0 ≤ z.im} :=
        ⟨mem_ball_zero_iff.2 (hwr.trans_lt hrR), hw.2⟩
      refine ⟨hwb, hwr.symm ▸ hr, fun k => (mem_far_iff (by linarith)).2 fun k' hk' => ?_⟩
      rw [D.eq_of_mem_disc hk' (D.sheet_spec k hwb).1, (D.sheet_spec k hwb).2.1, hwr]
      exact hr
    let f := fun (k : Bool) (n : ℕ) (w : ℂ) => η n k w + D.sheetShift (s n) k w +
      sheetMixing (s n).1 (s n).2 w * (η n k w - η n (!k) w) + D.matchShift (s n) k - D.holo k w
    -- the quotient by the centre tends to one
    have hf : ∀ k, TendstoUniformlyOn (f k) 0 atTop S := fun k => by
      have hne : ∀ w ∈ S, H.endChart (M.centre (D.sheet k w)) ≠ 0 := fun w hw => by
        rw [endChart_centre_sheet (hmem w hw).1 (norm_pos_iff.1 (hρ0.trans (hmem w hw).2.1))]
        exact Complex.exp_ne_zero _
      have hcs : ContinuousOn (D.sheet k) S :=
        (D.continuousOn_sheet k).mono fun w hw => (hmem w hw).1
      have hcu : ContinuousOn (fun w => H.endChart (u (D.sheet k w))) S :=
        H.endChart.continuousOn.comp (hu.comp_continuousOn hcs) fun w hw =>
          (centre_of_mem_disc (D.sheet_spec k (hmem w hw).1).1).2.1
      have hq : TendstoUniformlyOn (fun n w => H.endChart (un n (Φ n (D.sheet k w))) /
          H.endChart (u (D.sheet k w))) 1 atTop S := by
        refine tendstoUniformlyOn_of_joint hSc continuousOn_const fun w hw => ?_
        obtain ⟨hce, hus, -⟩ := centre_of_mem_disc (D.sheet_spec k (hmem w hw).1).1
        have h0 : H.endChart (u (D.sheet k w)) ≠ 0 := hce ▸ hne w hw
        have h1 : Tendsto (fun a : ℕ × ℂ => un a.1 (Φ a.1 (D.sheet k a.2)))
            (atTop ×ˢ 𝓝[S] w) (𝓝 (u (D.sheet k w))) :=
          (hlim _ ((hmem w hw).2.2 k)).comp
            (tendsto_fst.prodMk ((hcs w hw).tendsto.comp tendsto_snd))
        have := ((H.endChart.continuousAt hus).tendsto.comp h1).div
          ((hcu w hw).tendsto.comp tendsto_snd) h0
        rwa [div_self h0] at this
      refine tendstoUniformlyOn_zero_of_exp hSp
        (x₀ := (r : ℂ)) ⟨by simp [abs_of_pos hr0], by simp⟩ ?_ ?_ (hq.congr ?_)
      · filter_upwards [hT] with n hn
        have hc : ∀ j, ContinuousOn (η n j) S := fun j =>
          (hn.holomorphic.1 j).continuousOn.mono fun w hw => (hmem w hw).1.1
        have hsh : ContinuousOn (D.sheetShift (s n) k) S := fun w hw =>
          (differentiableAt_sheetShift k (hn.abs_lt (hmem w hw).2.1).1
            (hn.abs_lt (hmem w hw).2.1).2).continuousAt.continuousWithinAt
        have hm : ContinuousOn (sheetMixing (s n).1 (s n).2) S := fun w hw =>
          (differentiableAt_sheetCorrection (hn.abs_lt (hmem w hw).2.1).1
            (hn.abs_lt (hmem w hw).2.1).2 0 0 0).2.continuousAt.continuousWithinAt
        exact ((((hc k).add hsh).add (hm.mul ((hc k).sub (hc (!k))))).add
          continuousOn_const).sub ((D.spec k).holomorphic.1.continuousOn.mono
            fun w hw => (hmem w hw).1.1)
      · filter_upwards [hT] with n hn
        have hrm : (r : ℂ) ∈ S := ⟨by simp [abs_of_pos hr0], by simp⟩
        obtain ⟨hp, hq'⟩ := hn.abs_lt (hmem _ hrm).2.1
        have hη : ∀ j, (η n j r).im = 0 := fun j => Complex.conj_eq_iff_im.1 (by
          rw [← hn.holomorphic.2.2 j _ (hmem _ hrm).1.1, Complex.conj_ofReal])
        have hk : (D.sheetShift (s n) k r).im = 0 := Complex.conj_eq_iff_im.1 (by
          cases k
          · simpa [sheetShift] using
              (sheetCorrection_conj hp hq' D.lower D.right D.left).1.symm
          · simpa [sheetShift] using
              (sheetCorrection_conj hp hq' (D.left + D.right - D.lower) D.left D.right).1.symm)
        have hm : (sheetMixing (s n).1 (s n).2 r).im = 0 := Complex.conj_eq_iff_im.1 (by
          simpa using (sheetCorrection_conj hp hq' 0 0 0).2.symm)
        simp [f, hη, hk, hm, hreal k _ (hmem _ hrm).1.1 (Complex.ofReal_im r)]
      · filter_upwards [hT] with n hn w hw
        obtain ⟨hwb, hwg, -⟩ := hmem w hw
        have h0 := hne w hw
        rw [(centre_of_mem_disc (D.sheet_spec k hwb).1).1] at h0
        show _ / _ = Complex.exp (f k n w)
        rw [hn.endChart_value k hwb hwg, (centre_of_mem_disc (D.sheet_spec k hwb).1).1,
          mul_div_cancel_left₀ _ h0]
    -- the small logarithms tend to zero
    have hsh : ∀ k, TendstoUniformlyOn (fun n => D.sheetShift (s n) k) 0 atTop S := fun k => by
      refine tendstoUniformlyOn_of_joint hSc continuousOn_const fun w hw => ?_
      have hw0 : (0 : ℝ) < ‖w‖ := hρ0.trans (hmem w hw).2.1
      have hc := fun κ a c => (contDiffAt_sheetCorrection (p := 0) (q := 0) (w := w)
        (by simpa using hw0) (by simpa using hw0) κ a c (n := 0)).1.continuousAt
      have htt : Tendsto (fun a : ℕ × ℂ => (((s a.1).1, (s a.1).2), a.2)) (atTop ×ˢ 𝓝[S] w)
          (𝓝 (((0 : ℝ), (0 : ℝ)), w)) :=
        (hs.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      cases k
      · have := (hc D.lower D.right D.left).tendsto.comp htt
        rwa [sheetCorrection_zero _ _ _ (norm_pos_iff.1 hw0)] at this
      · have := (hc (D.left + D.right - D.lower) D.left D.right).tendsto.comp htt
        rwa [sheetCorrection_zero _ _ _ (norm_pos_iff.1 hw0)] at this
    have hsum : ∀ k, TendstoUniformlyOn (fun n w => η n k w +
        sheetMixing (s n).1 (s n).2 w * (η n k w - η n (!k) w) + D.matchShift (s n) k)
        (upperReflect (D.holo k)) atTop S := fun k => by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 ((hf k).sub (hsh k)) ε hε] with n hn w hw
      have h1 := hn w hw
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, dist_zero_left, f] at h1
      rw [upperReflect_of_nonneg hw.2, dist_comm, dist_eq_norm]
      refine lt_of_eq_of_lt (congrArg _ ?_) h1
      ring
    have hpair : ∀ᶠ n in atTop, ∀ w ∈ S,
        pairFunction (η n true) (η n false) (s n).1 (s n).2 (outerRoot (s n).1 (s n).2 w) =
          η n true w + (η n true w - η n false w) * sheetMixing (s n).1 (s n).2 w ∧
        pairFunction (η n true) (η n false) (s n).1 (s n).2
            (-(((s n).1 * (s n).2 : ℝ) : ℂ) / outerRoot (s n).1 (s n).2 w) =
          η n false w - (η n true w - η n false w) * sheetMixing (s n).1 (s n).2 w :=
      hT.mono fun n hn w hw => pairFunction_sheets (hn.abs_lt (hmem w hw).2.1).1
        (hn.abs_lt (hmem w hw).2.1).2 (mul_pos hn.small.1 hn.small.2.1).ne' hn.holomorphic.2.1
    have e₁ : ∀ᶠ n in atTop, EqOn (fun w => η n true w +
        sheetMixing (s n).1 (s n).2 w * (η n true w - η n (!true) w) + D.matchShift (s n) true)
        (fun w => pairFunction (η n true) (η n false) (s n).1 (s n).2
          (outerRoot (s n).1 (s n).2 w)) S :=
      hpair.mono fun n hn w hw => by
        simp only [(hn w hw).1, matchShift, if_true, Complex.ofReal_zero, add_zero, Bool.not_true]
        ring
    have e₂ : ∀ᶠ n in atTop, EqOn (fun w => η n false w +
        sheetMixing (s n).1 (s n).2 w * (η n false w - η n (!false) w) + D.matchShift (s n) false)
        (fun w => pairFunction (η n true) (η n false) (s n).1 (s n).2
          (-(((s n).1 * (s n).2 : ℝ) : ℂ) / outerRoot (s n).1 (s n).2 w) +
            D.matchShift (s n) false) S :=
      hpair.mono fun n hn w hw => by
        simp only [(hn w hw).2, Bool.not_false]
        ring
    obtain ⟨h0, h1, h2⟩ := tendstoUniformlyOn_pair_of_upper (η₁ := fun n => η n true)
      (η₂ := fun n => η n false) (μ := fun n => D.matchShift (s n) false)
      (g₁ := upperReflect (D.holo true)) (g₂ := upperReflect (D.holo false)) hr0 hrR
      ((continuous_fst.tendsto _).comp hs) ((continuous_snd.tendsto _).comp hs)
      (hT.mono fun n hn => ⟨hn.small.1, hn.small.2.1⟩)
      (hT.mono fun n hn => ⟨hn.holomorphic.1 true, hn.holomorphic.1 false, hn.holomorphic.2.1⟩)
      (hT.mono fun n hn x hx => ⟨hn.holomorphic.2.2 true x hx, hn.holomorphic.2.2 false x hx⟩)
      (hg true) (hg false)
      (fun x hx => ⟨upperReflect_conj (hreal true x hx), upperReflect_conj (hreal false x hx)⟩)
      ((hsum true).congr e₁) ((hsum false).congr e₂)
    exact ⟨by simpa [upperReflect_of_nonneg] using h0, h1, h2⟩
  obtain ⟨r₁, hr₁, hr₁R⟩ := exists_between (show D.gluingRadius < D.radius by linarith)
  refine ⟨(key r₁ hr₁ hr₁R).1, fun k r hr => ?_⟩
  obtain ⟨-, h1, h2⟩ := key (max r r₁) (hr₁.trans_le (le_max_right _ _)) (max_lt hr hr₁R)
  cases k
  · exact h2.mono (closedBall_subset_closedBall (le_max_left _ _))
  · refine (h1.mono (closedBall_subset_closedBall (le_max_left _ _))).congr
      (Eventually.of_forall fun n w _ => ?_)
    simp [matchShift]

/-- The logarithms of the quotients tend to zero on the half discs. -/
theorem tendsto_transferValue (k : Bool) {r : ℝ} (hr : r < D.radius) :
    TendstoUniformlyOn (fun n => D.transferValue (s n) (η n) k) 0 atTop
      (closedBall 0 r ∩ {w | 0 ≤ w.im}) := by
  obtain ⟨hμ, hη⟩ := tendsto_pair hu hs hT hlim
  have hsymm : ∀ z ∈ ball (0 : ℂ) D.radius, conj z ∈ ball (0 : ℂ) D.radius := fun z hz => by
    simpa using hz
  have hcont : ∀ j, ContinuousOn (upperReflect (D.holo j)) (closedBall 0 r) := fun j =>
    ((differentiableOn_upperReflect isOpen_ball hsymm
      ((D.spec j).holomorphic.1.continuousOn.mono inter_subset_left)
      ((D.spec j).holomorphic.1.mono inter_subset_left)
      (D.spec j).holomorphic.2).continuousOn).mono (closedBall_subset_ball hr)
  have h := (tendstoUniformlyOn_pairValue (D := D) (θ := η)
    (μ := fun n j => (D.matchShift (s n) j : ℂ))
    (L := fun j => if j then (0 : ℂ) else D.holo false 0 - D.holo true 0) hs
    (fun j => by cases j <;> simp [matchShift] at hμ ⊢; exact hμ) hcont
    (fun j => hη j r hr) k).mono (inter_subset_left (t := {w : ℂ | 0 ≤ w.im}))
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn w hw
  have h1 := hn w hw
  rw [upperReflect_of_nonneg hw.2, dist_comm, dist_eq_norm] at h1
  rw [Pi.zero_apply, dist_zero_left, transferValue]
  exact h1

/-- **The continuations converge.** -/
theorem tendsto_transferMap [T2Space X] (a : X) :
    Tendsto (fun x : ℕ × X => D.transferMap (s x.1) (η x.1) (fun y => un x.1 (Φ x.1 y)) x.2)
      (atTop ×ˢ 𝓝 a) (𝓝 (u a)) := by
  by_cases ha : a ∈ D.far D.cut.rOut
  · refine (hlim a (far_anti ?_ ha)).congr' ?_
    · obtain ⟨h0, h3, -⟩ := D.gluingRadius_spec
      linarith [D.cut.rIn_lt_rOut]
    · filter_upwards [prod_mem_prod hT ((isOpen_far D.cut_lt).mem_nhds ha)]
        with x ⟨hn, hx⟩
      exact (IsTransfer.transferMap_eq_of_far hn hx).symm
  obtain ⟨k, w, ⟨hw, hwi⟩, rfl⟩ : ∃ k, a ∈ D.sheet k '' (closedBall 0 D.cut.rOut ∩
      {w | 0 ≤ w.im}) := by
    by_contra hne
    exact ha fun k hk => hne ⟨k, hk⟩
  obtain ⟨r, hr, hrR⟩ := exists_between D.cut_lt
  have hwb : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨closedBall_subset_ball D.cut_lt hw, hwi⟩
  obtain ⟨hd, hc, -⟩ := D.sheet_spec k hwb
  have hd' : D.disc k ∈ 𝓝 (D.sheet k w) := (D.isOpen_disc k).mem_nhds hd
  have hco : ContinuousAt (D.coordOf k) (D.sheet k w) :=
    (D.continuousOn_coordOf k).continuousAt hd'
  have hσ : Tendsto (fun x : ℕ × X => D.transferValue (s x.1) (η x.1) k (D.coordOf k x.2))
      (atTop ×ˢ 𝓝 (D.sheet k w)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hev : ∀ᶠ y in 𝓝 (D.sheet k w), y ∈ D.disc k ∧ ‖D.coordOf k y‖ < r := by
      refine Filter.Eventually.and hd' (hco.norm.eventually_lt continuousAt_const ?_)
      rw [hc]
      exact (mem_closedBall_zero_iff.1 hw).trans_lt hr
    filter_upwards [prod_mem_prod (Metric.tendstoUniformlyOn_iff.1
      (tendsto_transferValue hu hs hT hlim k hrR) ε hε) hev] with x ⟨hn, hy, hyr⟩
    rw [dist_comm]
    exact hn _ ⟨mem_closedBall_zero_iff.2 hyr.le, (D.exists_sheet_eq k hy).1.2⟩
  obtain ⟨-, hus, -⟩ := centre_of_mem_disc hd
  have hu' : Tendsto (fun x : ℕ × X => H.endChart (u x.2) *
      Complex.exp (D.transferValue (s x.1) (η x.1) k (D.coordOf k x.2)))
      (atTop ×ˢ 𝓝 (D.sheet k w)) (𝓝 (H.endChart (u (D.sheet k w)))) := by
    have := (((H.endChart.continuousAt hus).tendsto.comp
      (hu.tendsto _)).comp tendsto_snd).mul ((Complex.continuous_exp.tendsto 0).comp hσ)
    rwa [Complex.exp_zero, mul_one] at this
  have := (H.endChart.continuousAt_symm (H.endChart.map_source hus)).tendsto.comp hu'
  rw [H.endChart.left_inv hus] at this
  refine this.congr' ?_
  filter_upwards [prod_mem_prod univ_mem hd'] with x ⟨_, hx⟩
  rw [Function.comp_apply, transferMap_of_mem _ hx, (centre_of_mem_disc hx).1]

end Limit

end DoublePair

end BorderedFloer.Strips.East

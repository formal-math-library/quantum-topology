/-
Fillings of a marked model surface by drawings carried into the standard handlebody.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.SheetMarks
import Canon.Homfly.GraphBasis.Proofs.Existence.Region
import Canon.Homfly.GraphBasis.Proofs.Closing.Glued
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.Skein.RelativeRibbon.Closed
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Fillings by drawings carried into the handlebody

A map of space that carries a drawing in the cube into the handlebody, preserves orientation and
near the top of the cube is vertical over the marked points gives a filling of the marked model
surface.

## Main definitions

* `SkeinStructure.GraphBasis.Model.collarTime`: the height in the cube at a time of the collar.
* `SkeinStructure.GraphBasis.Model.shearMap`, `SkeinStructure.GraphBasis.Model.shearInv`: a map
  of space with vertical lines kept vertical, and back.
* `SkeinStructure.GraphBasis.Model.IsFillingShear`, `SkeinStructure.GraphBasis.Model.fillingGraph`,
  `SkeinStructure.GraphBasis.Model.fillingCobordism`: the filling by a carried drawing.

## Main results

* `SkeinStructure.GraphBasis.Model.exists_collarTime_mem`: the collar is read just below the top.
* `SkeinStructure.GraphBasis.Model.isProductEnd_sheetMark`: a vertical ribbon ends at its mark.
* `SkeinStructure.GraphBasis.Model.map_figure_fillingGraph`,
  `SkeinStructure.GraphBasis.Model.image_support_fillingGraph`: the filling read in space.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter DGGPR RibbonGraphB BordismB CategoryTheory MonoidalCategory
open Canon.HandlebodyProfile (edge)
open Canon.DoubleModel (collarLevel)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Model

variable (G : ℕ)

/-- The height in the cube, scaled by the height of the sheet, at the time `u` of the collar. -/
def collarTime (u : ℝ) : ℝ := √(edge - collarLevel G u) / sheetHeight G

/-- The time in the collar is continuous. -/
theorem continuous_collarTime : Continuous (collarTime G) :=
  ((continuous_const.sub (Canon.DoubleModel.contDiff_collarLevel G).continuous).sqrt).div_const _

/-- On the surface the time is one. -/
theorem collarTime_zero : collarTime G 0 = 1 := by
  rw [collarTime, Canon.DoubleModel.collarLevel_zero]
  exact div_self (sheetHeight_pos G).ne'

/-- Inside the collar the time is less than one. -/
theorem collarTime_lt_one {u : ℝ} (hu : 0 < u) : collarTime G u < 1 := by
  rw [collarTime, div_lt_one (sheetHeight_pos G), sheetHeight, ← Canon.DoubleModel.collarLevel_zero]
  exact Real.sqrt_lt_sqrt
    (sub_nonneg.2 (collarLevel_lt_edge G (zero_mem_flat G) u).le)
    (sub_lt_sub_left (Canon.DoubleModel.strictMono_collarLevel G hu) _)

/-- Times shortly after zero are read above any height below the top. -/
theorem exists_collarTime_mem {t₀ : ℝ} (ht : t₀ < 1) :
    ∃ δ > 0, ∀ u ∈ Ioo 0 δ, collarTime G u ∈ Ioo t₀ 1 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 ((continuous_collarTime G).continuousAt (x := 0))
    (1 - t₀) (sub_pos.2 ht)
  refine ⟨δ, hδ, fun u hu => ⟨?_, collarTime_lt_one G hu.1⟩⟩
  have := h (x := u) (show dist u 0 < δ by simpa [abs_of_pos hu.1] using hu.2)
  rw [collarTime_zero, Real.dist_eq] at this
  linarith [(abs_lt.1 this).1]

/-- The time tends to one from inside. -/
theorem tendsto_collarTime : Tendsto (collarTime G) (𝓝[>] 0) (𝓝 1) := by
  simpa [collarTime_zero] using
    ((continuous_collarTime G).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- Over the flat part the points between the two sheets are inside the handlebody. -/
theorem mem_openSolid_of_abs_lt {q : ℝ × ℝ} (hq : q ∈ flat G) {z : ℝ}
    (hz : |z| < sheetHeight G) : (q.1, q.2, z) ∈ openSolid G := by
  show _ < Canon.HandlebodyProfile.rounded G (Skein.ofCoords3 (q.1, q.2, z))
  have e : Skein.ofCoords3 (q.1, q.2, z) = !₂[q.1, q.2, z] :=
    Knot.coords3_injective (by rw [Skein.coords3_ofCoords3]; simp [Knot.coords3])
  rw [e, Canon.HandlebodyProfile.rounded, profile_of_mem_flat G hq]
  have := mul_self_lt_mul_self (abs_nonneg z) hz
  rw [abs_mul_abs_self, ← sq, ← sq, sq_sheetHeight] at this
  simpa using by linarith

/-- A map of space that moves the plane affinely and keeps vertical lines vertical: at `t = 1` it
is on the upper sheet wherever `lift` vanishes. -/
def shearMap (o a : ℝ × ℝ) (c : ℝ) (lift : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (o.1 + a.1 * p.1, o.2 + a.2 * p.2.1,
    sheetHeight G * (1 + c * (p.2.2 - 1)) + lift (p.1, p.2.1))

/-- A shear by a smooth lift is smooth. -/
theorem contDiff_shearMap (o a : ℝ × ℝ) (c : ℝ) {lift : ℝ × ℝ → ℝ} (hl : ContDiff ℝ ∞ lift) :
    ContDiff ℝ ∞ (shearMap G o a c lift) := by
  unfold shearMap
  fun_prop

/-- The inverse of `shearMap`. -/
def shearInv (o a : ℝ × ℝ) (c : ℝ) (lift : ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((z.1 - o.1) / a.1, (z.2.1 - o.2) / a.2,
    1 + ((z.2.2 - lift ((z.1 - o.1) / a.1, (z.2.1 - o.2) / a.2)) / sheetHeight G - 1) / c)

/-- The inverse undoes the shear. -/
theorem shearInv_shearMap {o a : ℝ × ℝ} {c : ℝ} (ha : a.1 ≠ 0 ∧ a.2 ≠ 0) (hc : c ≠ 0)
    (lift : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    shearInv G o a c lift (shearMap G o a c lift p) = p := by
  have hH := (sheetHeight_pos G).ne'
  obtain ⟨x, y, t⟩ := p
  simp [shearInv, shearMap, mul_div_cancel_left₀, ha.1, ha.2, hc, hH]

/-- A shear with positive sides keeps the orientation. -/
theorem det3_fderiv_shearMap_pos {o a : ℝ × ℝ} {c : ℝ} (ha : 0 < a.1 ∧ 0 < a.2) (hc : 0 < c)
    {lift : ℝ × ℝ → ℝ} (hl : ContDiff ℝ ∞ lift) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (shearMap G o a c lift) p (1, 0, 0))
      (fderiv ℝ (shearMap G o a c lift) p (0, 1, 0))
      (fderiv ℝ (shearMap G o a c lift) p (0, 0, 1)) := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h₁ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => o.1 + a.1 * x.1) (a.1 • π₁) p :=
    (π₁.hasFDerivAt.const_mul a.1).const_add o.1
  have h₂ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => o.2 + a.2 * x.2.1) (a.2 • π₂) p :=
    (π₂.hasFDerivAt.const_mul a.2).const_add o.2
  have h₃ : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ => sheetHeight G * (1 + c * (x.2.2 - 1)) + lift (x.1, x.2.1))
      (sheetHeight G • c • π₃ + (fderiv ℝ lift (p.1, p.2.1)).comp (π₁.prod π₂)) p :=
    ((((π₃.hasFDerivAt.sub_const 1).const_mul c).const_add 1).const_mul (sheetHeight G)).add
      ((hl.differentiable (by simp) _).hasFDerivAt.comp p (π₁.prod π₂).hasFDerivAt)
  have hd : HasFDerivAt (shearMap G o a c lift) _ p := h₁.prodMk (h₂.prodMk h₃)
  rw [hd.fderiv]
  have h0 : fderiv ℝ lift (p.1, p.2.1) (0, 0) = 0 := map_zero _
  simp [det3, π₁, π₂, π₃, h0]
  have := sheetHeight_pos G
  nlinarith [mul_pos (mul_pos ha.1 ha.2) (mul_pos this hc)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A drawing that is vertical under the point `a` of the top face ends at the marked point of
the sheet over it. -/
theorem isProductEnd_sheetMark {N : Set (ℝ × ℝ × ℝ)} {χ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {L : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (haU : a.1 ∈ U) (hL : DifferentiableAt ℝ L a.1) {q : {q : ℝ × ℝ // q ∈ flat G}}
    (hq : L a.1 = q) {v : {v : ℝ × ℝ // v ≠ 0}} (hv : fderiv ℝ L a.1 a.2.1 = v)
    {c t₀ : ℝ} (hc : 0 < c) (ht₀ : t₀ ∈ Ico (0 : ℝ) 1)
    (hLU : ∀ x ∈ U, L x ∈ flat G)
    (htop : ∀ x ∈ U, ∀ t ∈ Ioo t₀ 1, (x.1, x.2, t) ∈ N ∧
      χ (x.1, x.2, t) = ((L x).1, (L x).2, sheetHeight G * (1 + c * (t - 1)))) :
    IsProductEnd (bordism G).outCollar N (ofSpace G ∘ χ) true a
      (sheetMark G q v (a.2.2.1, a.2.2.2)) := by
  obtain ⟨δ, hδ, hδt⟩ := exists_collarTime_mem G (t₀ := 1 + c * (t₀ - 1)) (by nlinarith [ht₀.2])
  set k : ℝ → ℝ := fun u => 1 + (collarTime G u - 1) / c with hk
  have hkt : ∀ u ∈ Ioo 0 δ, k u ∈ Ioo t₀ 1 := fun u hu => by
    obtain ⟨h0, h1⟩ := hδt u hu
    have e0 : t₀ - 1 < (collarTime G u - 1) / c := (lt_div_iff₀ hc).2 (by linarith)
    have e1 : (collarTime G u - 1) / c < 0 := div_neg_of_neg_of_pos (by linarith) hc
    simp only [hk, mem_Ioo]
    constructor <;> linarith
  have hkl : Tendsto k (𝓝[>] 0) (𝓝 1) := by
    simpa [hk] using (((tendsto_collarTime G).sub_const 1).div_const c).const_add 1
  refine ⟨rfl, rfl, sheetPoint G ∘ L, k, U, δ, hU, haU, hδ,
    (continuous_const.add
      (((continuous_collarTime G).sub continuous_const).div_const c)).continuousOn,
    fun u hu => ⟨ht₀.1.trans_lt (hkt u hu).1, (hkt u hu).2⟩, hkl,
    congrArg (sheetPoint G) hq, ?_, fun x hx u hu => ?_⟩
  · have h := mfderiv_comp a.1 (mdifferentiableAt_sheetPoint G (hLU _ haU))
      hL.mdifferentiableAt
    refine (congrArg (fun T => T a.2.1) h).trans ?_
    rw [mfderiv_eq_fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (sheetPoint G) (L a.1) (fderiv ℝ L a.1 a.2.1) = _
    rw [hv, hq]
    rfl
  · obtain ⟨hN, hχ⟩ := htop x hx _ (hkt u hu)
    refine ⟨hN, ?_⟩
    have hcancel : 1 + c * (k u - 1) = collarTime G u := by
      simp only [hk]
      field_simp
      ring
    have hy := toSpace_outCollar_sheetPoint G (hLU x hx) hu.1.le
    have hH : sheetHeight G * collarTime G u = √(edge - collarLevel G u) :=
      mul_div_cancel₀ _ (sheetHeight_pos G).ne'
    rw [Function.comp_apply, hχ, hcancel, hH]
    show ofSpace G ((L x).1, (L x).2, √(edge - collarLevel G u)) = _
    rw [← hy]
    exact ofSpace_toSpace G _

/-- The point of the plane under a point of the square. -/
def fillingPlace (o a : ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (o.1 + a.1 * q.1, o.2 + a.2 * q.2)

/-- The placing of the square is affine. -/
theorem hasFDerivAt_fillingPlace (o a q : ℝ × ℝ) :
    HasFDerivAt (fillingPlace o a)
      ((a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  ((hasFDerivAt_fst.const_mul a.1).const_add o.1).prodMk
    ((hasFDerivAt_snd.const_mul a.2).const_add o.2)

/-- The part of the open cube that the shear carries into the handlebody. -/
def fillingNhd (o a : ℝ × ℝ) (c : ℝ) (lift : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  openCube ∩ shearMap G o a c lift ⁻¹' openSolid G

/-- The part of the cube placed inside the handlebody is open. -/
theorem isOpen_fillingNhd (o a : ℝ × ℝ) (c : ℝ) {lift : ℝ × ℝ → ℝ} (hl : ContDiff ℝ ∞ lift) :
    IsOpen (fillingNhd G o a c lift) :=
  isOpen_openCube_space.inter
    ((isOpen_openSolid G).preimage (contDiff_shearMap G o a c hl).continuous)

/-- The hypotheses on a drawing in the cube to be placed by a shear as a filling of the marked
surface: the shear is smooth and vanishes near the points of the top face, these lie under the
marked points, and the drawing lands inside the handlebody. -/
structure IsFillingShear {n : ℕ} (place : Fin n → {q : ℝ × ℝ // q ∈ flat G})
    (v : {v : ℝ × ℝ // v ≠ 0}) (row : Fin n → C × Bool) (o a : ℝ × ℝ) (c : ℝ)
    (lift : ℝ × ℝ → ℝ) {B : Boundary C} (D : Diagram Boundary.empty B) : Prop where
  pos : 0 < a.1 ∧ 0 < a.2 ∧ 0 < c
  contDiff : ContDiff ℝ ∞ lift
  exists_pts : ∃ (x : Fin n → ℝ × ℝ) (w : ℝ × ℝ),
    B.pts = range (fun i => (x i, w, (row i).1, (row i).2)) ∧ v.1 = (a.1 * w.1, a.2 * w.2) ∧
    ∀ i, fillingPlace o a (x i) = (place i).1 ∧ ∀ᶠ q in 𝓝 (x i), lift q = 0
  mem_openSolid : ∀ p ∈ D.support ∩ openCube, shearMap G o a c lift p ∈ openSolid G

variable {G} {l : Lagrangian G} {n : ℕ} {place : Fin n → {q : ℝ × ℝ // q ∈ flat G}}
  {v : {v : ℝ × ℝ // v ≠ 0}} {row : Fin n → C × Bool} {o a : ℝ × ℝ} {c : ℝ}
  {lift : ℝ × ℝ → ℝ} {B : Boundary C} {D : Diagram Boundary.empty B}

/-- The end of a sheared drawing at a marked point. -/
theorem IsFillingShear.exists_isProductEnd (h : IsFillingShear G place v row o a c lift D) :
    ∃ (x : Fin n → ℝ × ℝ) (w : ℝ × ℝ),
      B.pts = range (fun i => (x i, w, (row i).1, (row i).2)) ∧
      ∀ i, shearMap G o a c lift ((x i).1, (x i).2, 1) =
          ((place i).1.1, (place i).1.2, sheetHeight G) ∧
        (fillingNhd G o a c lift).Nonempty ∧
        IsProductEnd (bordism G).outCollar (fillingNhd G o a c lift)
          (ofSpace G ∘ shearMap G o a c lift) true (x i, w, (row i).1, (row i).2)
          (sheetMark G (place i) v (row i)) := by
  obtain ⟨x, w, hB, hv, hx⟩ := h.exists_pts
  refine ⟨x, w, hB, fun i => ?_⟩
  have ha : (x i, w, (row i).1, (row i).2) ∈ B.pts := hB ▸ mem_range_self i
  have hcp : Continuous (fillingPlace o a) :=
    (Differentiable.continuous (𝕜 := ℝ) fun q => (hasFDerivAt_fillingPlace o a q).differentiableAt)
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 ((hx i).2.and
    (((isOpen_Ioo.prod isOpen_Ioo).eventually_mem (B.mem_openSquare _ ha)).and
      (((isOpen_flat G).preimage hcp).eventually_mem
        (show fillingPlace o a (x i) ∈ flat G from (hx i).1 ▸ (place i).2))))
  have hc := h.pos.2.2
  have hH := sheetHeight_pos G
  set t₀ : ℝ := max 0 (1 - 1 / c) with ht₀
  have ht₀' : t₀ ∈ Ico (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_lt one_pos (sub_lt_self _ (by positivity))⟩
  have htop : ∀ y ∈ U, ∀ t ∈ Ioo t₀ 1, (y.1, y.2, t) ∈ fillingNhd G o a c lift ∧
      shearMap G o a c lift (y.1, y.2, t) = ((fillingPlace o a y).1, (fillingPlace o a y).2,
        sheetHeight G * (1 + c * (t - 1))) := fun y hy t ht => by
    have e : shearMap G o a c lift (y.1, y.2, t) = ((fillingPlace o a y).1, (fillingPlace o a y).2,
        sheetHeight G * (1 + c * (t - 1))) := by
      simp [shearMap, fillingPlace, (hU y hy).1]
    obtain ⟨h0, h1⟩ := ht
    have h0' : 0 < t := (le_max_left _ _).trans_lt h0
    have h0'' : 1 - 1 / c < t := (le_max_right _ _).trans_lt h0
    refine ⟨⟨⟨(hU y hy).2.1, h0', h1⟩, ?_⟩, e⟩
    rw [mem_preimage, e]
    refine mem_openSolid_of_abs_lt G (hU y hy).2.2 ?_
    have hneg : c * (t - 1) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
    have hgt : -1 < c * (t - 1) := by
      have := mul_lt_mul_of_pos_left h0'' hc
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hc.ne'] at this
      nlinarith
    rw [abs_of_nonneg (mul_nonneg hH.le (by linarith))]
    exact mul_lt_of_lt_one_right hH (by linarith)
  have hend := isProductEnd_sheetMark G (χ := shearMap G o a c lift)
    (N := fillingNhd G o a c lift) (a := (x i, w, (row i).1, (row i).2)) hUo haU
    (hasFDerivAt_fillingPlace o a _).differentiableAt (q := place i) (hx i).1 (v := v)
    (by rw [(hasFDerivAt_fillingPlace o a _).fderiv, hv]; rfl) hc ht₀'
    (fun y hy => (hU y hy).2.2) htop
  refine ⟨?_, ⟨_, (htop _ haU ((t₀ + 1) / 2) ⟨by linarith [ht₀'.2], by linarith [ht₀'.2]⟩).1⟩, hend⟩
  rw [← (hx i).1]
  simp [shearMap, fillingPlace, (hx i).2.self_of_nhds]

/-- **The filling graph**: a drawing in the sheared cube, as a graph in the handlebody. -/
def fillingGraph (l : Lagrangian G) (hplace : Function.Injective place)
    (h : IsFillingShear G place v row o a c lift D) :
    CobordismGraph (S := DecoratedSurface.empty) (S' := markedSurface G l place hplace v row)
      (bordism G) where
  bottom := Boundary.empty
  top := B
  diagram := D
  nhd := fillingNhd G o a c lift
  chart := fun _ => ofSpace G ∘ shearMap G o a c lift
  isOpen_nhd := isOpen_fillingNhd G o a c h.contDiff
  support_subset_nhd := fun p hp => ⟨hp.2, h.mem_openSolid p hp⟩
  contMDiffOn_chart := fun _ =>
    (contMDiffOn_ofSpace G).comp (contDiff_shearMap G o a c h.contDiff).contMDiff.contMDiffOn
      fun p hp => hp.2
  injOn_chart := fun _ p hp p' hp' e => by
    have := congrArg (shearInv G o a c lift ∘ toSpace G) e
    simpa [toSpace_ofSpace G (openSolid_subset_solid G hp.2),
      toSpace_ofSpace G (openSolid_subset_solid G hp'.2),
      shearInv_shearMap G ⟨h.pos.1.ne', h.pos.2.1.ne'⟩ h.pos.2.2.ne'] using this
  preservesAt_chart := fun _ p hp =>
    (preservesAt_ofSpace G hp.2).comp (preservesAt_space_of_det3_pos
      (det3_fderiv_shearMap_pos G ⟨h.pos.1, h.pos.2.1⟩ h.pos.2.2 h.contDiff p))
      (((contMDiffOn_ofSpace G).contMDiffAt
        ((isOpen_openSolid G).mem_nhds hp.2)).mdifferentiableAt (by simp))
      ((contDiff_shearMap G o a c h.contDiff).differentiable (by simp) p).mdifferentiableAt
  bottom_end := fun b hb => hb.elim
  marks_bottom := fun p hp => hp.elim
  top_end := fun b hb => by
    obtain ⟨x, w, hB, hend⟩ := h.exists_isProductEnd
    rw [hB] at hb
    obtain ⟨i, rfl⟩ := hb
    exact ⟨_, mem_marks_markedSurface G l place hplace v row i, (hend i).2.1, (hend i).2.2⟩
  marks_top := fun p hp => by
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨x, w, hB, hend⟩ := h.exists_isProductEnd
    exact ⟨_, hB ▸ mem_range_self i, (hend i).2.1, (hend i).2.2⟩

/-- **The filling** of weight zero. -/
def fillingCobordism (l : Lagrangian G) (hplace : Function.Injective place)
    (h : IsFillingShear G place v row o a c lift D) :
    DecoratedCobordism DecoratedSurface.empty (markedSurface G l place hplace v row) where
  toBordismB := bordism G
  graph := fillingGraph l hplace h
  weight := 0

/-- **The filling graph read in space** has the figure of the drawing placed by the shear. -/
theorem map_figure_fillingGraph {hplace : Function.Injective place}
    (h : IsFillingShear G place v row o a c lift D) (hne : (fillingNhd G o a c lift).Nonempty) :
    ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) (toSpace G) (fillingGraph l hplace h).figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (shearMap G o a c lift)
        ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2) :=
  map_figure_eq (fillingGraph l hplace h) hne
    (fun _ _ => (contMDiff_toSpace G).mdifferentiableAt (by simp))
    fun _ hp => toSpace_ofSpace G (openSolid_subset_solid G hp.2)

/-- **The filling graph read in space** has the points of the drawing placed by the shear. -/
theorem image_support_fillingGraph {hplace : Function.Injective place}
    (h : IsFillingShear G place v row o a c lift D) :
    toSpace G '' (fillingGraph l hplace h).support = shearMap G o a c lift '' D.support := by
  obtain ⟨x, w, hB, hx⟩ := h.exists_isProductEnd
  have hrepr : (fillingGraph l hplace h).support =
      (ofSpace G ∘ shearMap G o a c lift) '' (D.support ∩ openCube) ∪
        (bordism G).outEnd '' (MarkedPoint.pt '' (markedSurface G l place hplace v row).marks) := by
    unfold CobordismGraph.support
    rw [show (DecoratedSurface.empty : DecoratedSurface C).marks = ∅ from rfl,
      image_empty, image_empty, union_empty]
    refine congrArg (· ∪ _) (subset_antisymm (iUnion_subset fun _ => subset_rfl) ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨⟨p, hp.2, h.mem_openSolid p hp⟩, p, hp, rfl⟩
  have hmark : ∀ i, toSpace G ((bordism G).outEnd (sheetPoint G (place i).1)) =
      shearMap G o a c lift ((x i).1, (x i).2, 1) := fun i => by
    rw [(hx i).1]
    refine (toSpace_outCollar_sheetPoint G (place i).2 le_rfl).trans ?_
    simp [sheetHeight, Canon.DoubleModel.collarLevel_zero]
  rw [hrepr]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, hp, rfl⟩ | ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨p, hp.1, (toSpace_ofSpace G (openSolid_subset_solid G (h.mem_openSolid p hp))).symm⟩
    · have ha : (x i, w, (row i).1, (row i).2) ∈ B.pts := hB ▸ mem_range_self i
      obtain ⟨b, -, hb⟩ := D.boundary_covered true _ ha
      refine ⟨_, Or.inl (mem_iUnion.2 ⟨b.1, level b.2, ?_, hb⟩), ?_⟩
      · cases b.2 <;> simp [level]
      · refine (?_ : _ = _).trans (hmark i).symm
        simp [level]
  · rintro _ ⟨p, hp, rfl⟩
    rcases DGGPR.mem_openCube_or_face D hp with hc | ⟨top, b, hb, rfl⟩
    · exact ⟨_, Or.inl ⟨p, ⟨hp, hc⟩, rfl⟩,
        toSpace_ofSpace G (openSolid_subset_solid G (h.mem_openSolid p ⟨hp, hc⟩))⟩
    · cases top
      · exact hb.elim
      · change b ∈ B.pts at hb
        rw [hB] at hb
        obtain ⟨i, rfl⟩ := hb
        refine ⟨_, Or.inr ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        refine (hmark i).trans ?_
        simp [level]

end SkeinStructure.GraphBasis.Model

end

/-
The folded map of the filling of a cut sheet to the surgery along the circle that is cut.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeSurgery
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFold.Space
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetLift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles

/-!
# The map to the surgery along the circle

Two connecting manifolds are given, of a sheet `X` and of `X` cut along a circle, over doubles
whose equations agree off the circle, and the surgery along the tube over the circle.  The filling
of the cut sheet is mapped to the surgery: off a band it is carried over, the column over a cap is
folded onto half of the band, and the axis of a column runs along the new core.

## Main definitions

* `DefectTQFT.FRS.CircleColumn.foldGlue`: the map.

## Main results

* `DefectTQFT.FRS.CircleColumn.foldGlue_of_cap`, `DefectTQFT.FRS.CircleColumn.foldGlue_of_rest`,
  `DefectTQFT.FRS.CircleColumn.columnMap_eq_newTube`: the map in the three kinds of coordinates.
* `DefectTQFT.FRS.CircleColumn.continuous_foldGlue`: it is continuous.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} (Y : CircleCut X f r i j i' j' φ φ') (D : Double X)
  (D' : Double Y.sheet)
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  (eX : W.carrier → X.carrier × ℝ) {τ : Circle × ℂ → W.carrier} (S : RT.TubeSurgery W τ)
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  (eY : W'.carrier → Y.sheet.carrier × ℝ)

/-- The point of the region over a point of the band and a relative level. -/
def regionPoint (f : ℝ × ℝ × ℝ → X.carrier) (h : X.carrier → ℝ) (x : (ℝ × ℝ × ℝ) × ℝ) :
    X.carrier × ℝ :=
  (f x.1, x.2 * √(h (f x.1)))

/-- A point of the region, carried to the surgery. -/
def liftCarry (a : X.carrier × ℝ) : S.manifold.carrier :=
  haveI : Nonempty W.carrier := ⟨τ (1, 0)⟩
  S.carry (invFun eX a)

open Classical in
/-- The column over the cap `b`, folded into the surgery. -/
def columnMap (f : ℝ × ℝ × ℝ → X.carrier) (r : ℝ) (b : Bool) (x : (ℝ × ℝ × ℝ) × ℝ) :
    S.manifold.carrier :=
  if x.1 = pole b then S.newTube (axisTurn b x.2, 0)
  else liftCarry D eX S (regionPoint f D.height (bandFold r b x))

/-- The relative level of a point of the region of the cut sheet. -/
def levelOf (a : Y.sheet.carrier × ℝ) : ℝ :=
  a.2 / √(D'.height a.1)

open Classical in
/-- The map of the filling of the cut sheet to the surgery. -/
def foldGlue (z : W'.carrier) : S.manifold.carrier :=
  if h : ∃ a : Bool × (ℝ × ℝ × ℝ), a.2 ∈ sphereCap r a.1 ∧ Y.cap a.1 a.2 = (eY z).1 then
    columnMap D eX S f r h.choose.1 (h.choose.2, levelOf Y D' (eY z))
  else
    haveI : Nonempty X.carrier := ⟨f 0⟩
    liftCarry D eX S (invFunOn Y.rest (f '' equator)ᶜ (eY z).1, (eY z).2)

variable {Y D D' eX S eY} {b : Bool} {p q : ℝ × ℝ × ℝ} {u U : ℝ}

theorem equatorialAnnulus_mono {s t : ℝ} (h : s ≤ t) :
    equatorialAnnulus s ⊆ equatorialAnnulus t :=
  fun _ hp => ⟨hp.1, hp.2.trans_le h⟩

theorem equator_subset_equatorialAnnulus {s : ℝ} (h : 0 < s) : equator ⊆ equatorialAnnulus s :=
  fun p hp => ⟨hp.1, by rw [hp.2, abs_zero]; exact h⟩

/-- The core of the tube lies over the equator. -/
theorem tubePoint_zero_mem_equator (r : ℝ) (c : Circle) :
    (tubePoint r (c, (0 : ℂ))).1 ∈ equator := by
  have h : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  refine ⟨?_, by simp [tubePoint, latitude]⟩
  simp [tubePoint, latitude, roundSphere]
  nlinarith

/-- Off the caps the sheet is the rest, off the band. -/
theorem exists_rest_of_notMem_cap {y : Y.sheet.carrier}
    (hy : ¬∃ a : Bool × (ℝ × ℝ × ℝ), a.2 ∈ sphereCap r a.1 ∧ Y.cap a.1 a.2 = y) :
    ∃ x, x ∉ f '' equatorialAnnulus r ∧ x ∉ f '' equator ∧ Y.rest x = y := by
  rcases Y.cover y with ⟨x, hx, hxy⟩ | ⟨b, p, hp, hpy⟩
  · refine ⟨x, ?_, hx, hxy⟩
    rintro ⟨p, hp, rfl⟩
    have hz : p.2.2 ≠ 0 := fun e => hx ⟨p, ⟨hp.1, e⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, side b * p.2.2 < 0 := by
      rcases hz.lt_or_gt with h | h
      exacts [⟨true, by simpa [side] using h⟩, ⟨false, by simpa [side] using h⟩]
    have hcap : p ∈ sphereCap r b :=
      ⟨hp.1, (abs_lt.1 ((abs_side_mul' b p.2.2).trans_lt hp.2)).1⟩
    exact hy ⟨(b, p), hcap, ((Y.overlap _ hx b p hcap).2 ⟨hb, rfl⟩).symm.trans hxy⟩
  · exact absurd ⟨(b, p), hp, hpy⟩ hy

/-- A narrow band of the sphere, closed, is compact. -/
theorem isCompact_narrowBand (r : ℝ) :
    IsCompact {q : ℝ × ℝ × ℝ | q ∈ roundSphere ∧ |q.2.2| ≤ r / 2} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := 1)).subset fun q hq => ?_)
  · exact IsClosed.inter
      (isClosed_eq (f := fun q : ℝ × ℝ × ℝ => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) (by fun_prop)
        continuous_const)
      (isClosed_le (f := fun q : ℝ × ℝ × ℝ => |q.2.2|) (by fun_prop) continuous_const)
  · have h1 : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 := hq.1
    simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;> nlinarith

section Region

variable (he : D.IsConnectingManifold W eX) (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)

theorem regionPoint_mem (hU : U ∈ Icc (-1 : ℝ) 1) :
    (regionPoint f D.height (q, U)).2 ^ 2 ≤ D.height (regionPoint f D.height (q, U)).1 := by
  show (U * √(D.height (f q))) ^ 2 ≤ D.height (f q)
  rw [mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
  exact mul_le_of_le_one_left (D.isBoundaryDefining.nonneg _)
    ((sq_le_one_iff_abs_le_one U).2 (abs_le.2 hU))

include hτ in
theorem regionPoint_tubePoint (p : Circle × ℂ) :
    regionPoint f D.height (tubePoint r p) = eX (τ p) := by
  have h : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hτ, regionPoint, tubePoint, h, ← add_assoc]
  rfl

include he

theorem exists_eq_of_mem_region {a : X.carrier × ℝ} (ha : a.2 ^ 2 ≤ D.height a.1) :
    ∃ w, eX w = a :=
  (he.range_eq.symm ▸ ha : a ∈ range eX)

theorem liftCarry_apply (w : W.carrier) : liftCarry D eX S (eX w) = S.carry w := by
  have : Nonempty W.carrier := ⟨w⟩
  rw [liftCarry, leftInverse_invFun he.injective w]

include hτ

theorem mem_coreCircle_iff (hf : IsCircleCollar X f r) {w : W.carrier}
    (hq : q ∈ equatorialAnnulus r) (hw : eX w = regionPoint f D.height (q, U)) :
    w ∈ Canon.coreCircle τ ↔ q.2.2 = 0 ∧ U = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [← regionPoint_tubePoint hτ] at hw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
    have hq0 : (tubePoint r (c, (0 : ℂ))).1 = q := hf.injOn
      (equator_subset_equatorialAnnulus hf.width.1 (tubePoint_zero_mem_equator r c)) hq h1
    have hpos := Real.sqrt_pos.2 (D.height_pos (hf.interior ⟨q, hq, rfl⟩))
    refine ⟨by rw [← hq0]; simp [tubePoint, latitude], ?_⟩
    have h2' : (0 : ℝ) = U * √(D.height (f q)) := by simpa [regionPoint, tubePoint] using h2
    exact (mul_eq_zero.1 h2'.symm).resolve_right hpos.ne'
  · rintro ⟨hz, rfl⟩
    have h1 : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 := hq.1
    let c : Circle := ⟨q.1 + q.2.1 * Complex.I, by
      show _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_add_mul_I, Real.sqrt_eq_one]
      simpa [hz] using h1⟩
    refine ⟨c, he.injective ?_⟩
    rw [hw, ← regionPoint_tubePoint hτ]
    obtain ⟨a, a', a''⟩ := q
    obtain rfl : a'' = 0 := hz
    simp [tubePoint, latitude, regionPoint, c]

/-- A point of the tube off the core goes to the new tube. -/
theorem liftCarry_tubePoint {c : Circle} {v : ℂ} (hv : v ≠ 0) :
    liftCarry D eX S (regionPoint f D.height (tubePoint r (c, v))) =
      S.newTube (Circle.exp v.arg, (‖v‖ : ℂ) * c) := by
  rw [regionPoint_tubePoint hτ, liftCarry_apply he]
  exact S.carry_tube c v hv

/-- **Near a pole the column runs through the new tube.** -/
theorem columnMap_eq_newTube (hf : IsCircleCollar X f r) (hp : p ∈ roundSphere)
    (hζ : 1 / 2 ≤ side b * p.2.2) (hu : u ∈ Icc (-1 : ℝ) 1) :
    columnMap D eX S f r b (p, u) = S.newTube (axisTurn b u, poleDisc p) := by
  rcases eq_or_ne p (pole b) with rfl | hne
  · rw [columnMap, if_pos rfl, poleDisc_pole]
  · obtain ⟨c, v, hv, h1, h2, h3⟩ := bandFold_eq_tubePoint hf.width.1 hp hζ hne hu
    rw [columnMap, if_neg hne, ← h1, liftCarry_tubePoint he hτ hv, h2, h3]

end Region

/-- The map on the column over a cap. -/
theorem foldGlue_of_cap {z : W'.carrier} (hp : p ∈ sphereCap r b) (h : (eY z).1 = Y.cap b p) :
    foldGlue Y D D' eX S eY z = columnMap D eX S f r b (p, levelOf Y D' (eY z)) := by
  have hex : ∃ a : Bool × (ℝ × ℝ × ℝ), a.2 ∈ sphereCap r a.1 ∧ Y.cap a.1 a.2 = (eY z).1 :=
    ⟨(b, p), hp, h.symm⟩
  rw [foldGlue, dif_pos hex]
  obtain ⟨e1, e2⟩ := Y.cap_injective _ _ _ _ hex.choose_spec.1 hp (hex.choose_spec.2.trans h)
  rw [e1, e2]

/-- The map off a narrow band. -/
theorem foldGlue_of_rest (hf : IsCircleCollar X f r)
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x) {z : W'.carrier} {x : X.carrier}
    (hx : x ∉ f '' equatorialAnnulus (r / 8)) (h : (eY z).1 = Y.rest x) :
    foldGlue Y D D' eX S eY z = liftCarry D eX S (x, (eY z).2) := by
  obtain ⟨hr, hr1⟩ := hf.width
  have hxe : x ∉ f '' equator := fun hmem =>
    hx (image_mono (equator_subset_equatorialAnnulus (by linarith)) hmem)
  by_cases hex : ∃ a : Bool × (ℝ × ℝ × ℝ), a.2 ∈ sphereCap r a.1 ∧ Y.cap a.1 a.2 = (eY z).1
  · obtain ⟨⟨b, p⟩, hp, hpy⟩ := hex
    obtain ⟨hneg, rfl⟩ := (Y.overlap x hxe b p hp).1 (h.symm.trans hpy.symm)
    have h8 : side b * p.2.2 ≤ -(r / 8) := by
      by_contra hlt
      refine hx ⟨p, ⟨hp.1, ?_⟩, rfl⟩
      rw [← abs_side_mul' b]
      exact abs_lt.2 ⟨not_le.1 hlt, hneg.trans (by linarith)⟩
    have hne : p ≠ pole b := fun e => by
      subst e
      cases b <;> simp [pole, side] at h8 <;> linarith
    rw [foldGlue_of_cap hp hpy.symm, columnMap, if_neg hne,
      bandFold_eq_self hr hr1.le hp h8, regionPoint, levelOf, h, hh _ hxe]
    congr 2
    refine div_mul_cancel₀ _
      (Real.sqrt_pos.2 (D.height_pos (hf.interior ⟨p, ⟨hp.1, ?_⟩, rfl⟩))).ne'
    rw [← abs_side_mul' b]
    exact abs_lt.2 ⟨hp.2, hneg.trans hr⟩
  · rw [foldGlue, dif_neg hex, h]
    have : Nonempty X.carrier := ⟨x⟩
    congr 2
    refine Y.rest_injOn (invFunOn_mem (s := (f '' equator)ᶜ) ⟨x, hxe, rfl⟩) hxe ?_
    exact invFunOn_eq (s := (f '' equator)ᶜ) ⟨x, hxe, rfl⟩

section Continuity

variable (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
  (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)

theorem levelOf_mem (he' : D'.IsConnectingManifold W' eY) (z : W'.carrier) :
    levelOf Y D' (eY z) ∈ Icc (-1 : ℝ) 1 := by
  have h : (eY z).2 ^ 2 ≤ D'.height (eY z).1 :=
    (he'.range_eq ▸ mem_range_self z : eY z ∈ {a : Y.sheet.carrier × ℝ | a.2 ^ 2 ≤ D'.height a.1})
  rw [mem_Icc, ← abs_le, levelOf, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt h) (Real.sqrt_nonneg _)

include he

theorem continuousWithinAt_liftCarry {a : X.carrier × ℝ} {w : W.carrier} (hw : eX w = a)
    (hcore : w ∉ Canon.coreCircle τ) :
    ContinuousWithinAt (liftCarry D eX S) {a : X.carrier × ℝ | a.2 ^ 2 ≤ D.height a.1} a := by
  rw [← he.range_eq]
  have hemb := (he.contMDiff.continuous.isClosedEmbedding he.injective).isEmbedding
  rw [← hw]
  show Tendsto _ (𝓝[range eX] (eX w)) _
  rw [← hemb.map_nhds_eq, tendsto_map'_iff,
    show liftCarry D eX S ∘ eX = S.carry from funext (liftCarry_apply he), liftCarry_apply he]
  exact (S.isLocalDiffeomorphAt_carry w hcore).contMDiffAt.continuousAt

include hf hτ

/-- The folded column is continuous. -/
theorem continuousOn_columnMap (b : Bool) :
    ContinuousOn (columnMap D eX S f r b) (sphereCap r b ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨hr, hr1⟩ := hf.width
  rintro ⟨p, u⟩ ⟨hp, hu⟩
  by_cases hne : p = pole b
  · have hζ : 1 / 2 < side b * p.2.2 := by
      subst hne
      cases b <;> norm_num [pole, side]
    have hev : ∀ᶠ x in 𝓝[sphereCap r b ×ˢ Icc (-1 : ℝ) 1] (p, u),
        1 / 2 < side b * x.1.2.2 ∧ x ∈ sphereCap r b ×ˢ Icc (-1 : ℝ) 1 :=
      Filter.Eventually.and ((continuous_const.mul (continuous_fst.snd.snd :
        Continuous fun x : (ℝ × ℝ × ℝ) × ℝ => x.1.2.2)).continuousWithinAt.eventually
          (lt_mem_nhds hζ)) self_mem_nhdsWithin
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun x : (ℝ × ℝ × ℝ) × ℝ =>
      S.newTube (axisTurn b x.2, poleDisc x.1)) ?_ (hev.mono fun x hx =>
        columnMap_eq_newTube he hτ hf hx.2.1.1 hx.1.le hx.2.2)
      (columnMap_eq_newTube he hτ hf hp.1 hζ.le hu)
    refine ContinuousAt.continuousWithinAt
      (S.isOpenEmbedding_newTube.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ ?_))
    · exact Circle.exp.continuous.continuousAt.comp
        (by cases b <;> simp only [if_true, if_false, Bool.false_eq_true] <;> fun_prop)
    · unfold poleDisc
      fun_prop
  · obtain ⟨hmem, hU, -, hoff⟩ := bandFold_mem hr hr1.le hp hne hu
    obtain ⟨w, hw⟩ := exists_eq_of_mem_region he (regionPoint_mem (f := f) hU)
    have hcore : w ∉ Canon.coreCircle τ := fun hc => by
      obtain ⟨h1, h2⟩ := (mem_coreCircle_iff he hτ hf hmem hw).1 hc
      exact hoff.elim (fun h => h h1) fun h => h h2
    have hev : ∀ᶠ x in 𝓝[sphereCap r b ×ˢ Icc (-1 : ℝ) 1] (p, u),
        x.1 ≠ pole b ∧ x ∈ sphereCap r b ×ˢ Icc (-1 : ℝ) 1 :=
      Filter.Eventually.and (nhdsWithin_le_nhds
        (((isOpen_ne (x := pole b)).preimage (continuous_fst (Y := ℝ))).mem_nhds
          (x := (p, u)) hne)) self_mem_nhdsWithin
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun x : (ℝ × ℝ × ℝ) × ℝ =>
      liftCarry D eX S (regionPoint f D.height (bandFold r b x))) ?_
      (hev.mono fun x hx => if_neg hx.1) (if_neg hne)
    obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
    have hs2 := sq_snd_snd_lt_one hp hne hr1.le
    have hband : ContinuousAt (bandFold r b) (p, u) := by
      have h1 : √(1 - p.2.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have hF : Continuous fun x : (ℝ × ℝ × ℝ) × ℝ => fold r (side b * x.1.2.2, x.2) :=
        (continuous_fold r).comp (by fun_prop)
      have hF1 : Continuous fun x : (ℝ × ℝ × ℝ) × ℝ =>
          √(1 - (-side b * (r / 2) * (fold r (side b * x.1.2.2, x.2)).1) ^ 2) := by
        have := hF.fst
        fun_prop
      refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_))
        hF.snd.continuousAt
      · exact (hF1.continuousAt.div (by fun_prop) h1).mul (by fun_prop)
      · exact (hF1.continuousAt.div (by fun_prop) h1).mul (by fun_prop)
      · exact continuousAt_const.mul hF.fst.continuousAt
    have hfb : ContinuousAt (fun x => f (bandFold r b x).1) (p, u) :=
      (hs.continuousOn.continuousAt (hO.mem_nhds (hsub hmem))).comp
        (f := fun x => (bandFold r b x).1) (continuous_fst.continuousAt.comp hband)
    have hreg : ContinuousAt (fun x => regionPoint f D.height (bandFold r b x)) (p, u) :=
      hfb.prodMk ((continuous_snd.continuousAt.comp hband).mul
        (Real.continuous_sqrt.continuousAt.comp
          (D.isBoundaryDefining.contMDiff.continuous.continuousAt.comp hfb)))
    refine Tendsto.comp (g := liftCarry D eX S)
      (f := fun x => regionPoint f D.height (bandFold r b x))
      (continuousWithinAt_liftCarry he hw hcore) ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hreg.continuousWithinAt, hev.mono fun x hx =>
      regionPoint_mem (bandFold_mem hr hr1.le hx.2.1 hx.1 hx.2.2).2.1⟩

/-- **The map is continuous.** -/
theorem continuous_foldGlue (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (he' : D'.IsConnectingManifold W' eY) : Continuous (foldGlue Y D D' eX S eY) := by
  obtain ⟨hr, hr1⟩ := hf.width
  rw [continuous_iff_continuousAt]
  intro z
  have hy : Continuous fun z => (eY z).1 := he'.contMDiff.continuous.fst
  by_cases hex : ∃ a : Bool × (ℝ × ℝ × ℝ), a.2 ∈ sphereCap r a.1 ∧ Y.cap a.1 a.2 = (eY z).1
  · obtain ⟨⟨b, p⟩, hp, hpy⟩ := hex
    set Φ := Y.isLocalDiffeomorphAt_cap b hp
    set G : Y.sheet.carrier → ℝ × ℝ × ℝ :=
      fun y => RoundSheets.spacePoint (Φ.localInverse y) with hG
    have hbase : (Y.cap b ∘ RoundSheets.spacePoint) (RoundSphere.ofSpace p) = (eY z).1 := by
      rw [comp_apply, spacePoint_ofSpace hp.1, hpy]
    have hGc : ContinuousAt G (eY z).1 := by
      rw [← hbase]
      exact contMDiff_spacePoint.continuous.continuousAt.comp
        Φ.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt
    have hG0 : G (eY z).1 = p := by
      rw [hG, ← hbase]
      simp only [Φ.localInverse_left_inv Φ.localInverse_mem_target]
      exact spacePoint_ofSpace hp.1
    have hev : ∀ᶠ z' in 𝓝 z, G (eY z').1 ∈ sphereCap r b ∧
        (eY z').1 = Y.cap b (G (eY z').1) := by
      refine hy.continuousAt.eventually (p := fun y => G y ∈ sphereCap r b ∧ y = Y.cap b (G y)) ?_
      have h1 := Φ.localInverse_eventuallyEq_right
      rw [hbase] at h1
      have h2 : ∀ᶠ y in 𝓝 (eY z).1, -r < side b * (G y).2.2 :=
        hGc.eventually ((isOpen_lt continuous_const
          (continuous_const.mul (continuous_snd.snd : Continuous fun q : ℝ × ℝ × ℝ => q.2.2))
            ).mem_nhds (hG0.symm ▸ hp.2))
      filter_upwards [h1, h2] with y h1' h2'
      exact ⟨⟨spacePoint_mem_roundSphere _, h2'⟩, h1'.symm⟩
    have hpos : 0 < D'.height (eY z).1 := hpy ▸ D'.height_pos (Y.cap_positive b p hp).1
    have hlev : ContinuousAt (fun z' => levelOf Y D' (eY z')) z :=
      he'.contMDiff.continuous.snd.continuousAt.div (Real.continuous_sqrt.continuousAt.comp
        (D'.isBoundaryDefining.contMDiff.continuous.continuousAt.comp hy.continuousAt))
        (Real.sqrt_pos.2 hpos).ne'
    refine ContinuousAt.congr_of_eventuallyEq (f := fun z' =>
      columnMap D eX S f r b (G (eY z').1, levelOf Y D' (eY z'))) ?_
      (hev.mono fun z' h => foldGlue_of_cap h.1 h.2)
    refine Tendsto.comp (g := columnMap D eX S f r b)
      (f := fun z' => (G (eY z').1, levelOf Y D' (eY z')))
      (continuousOn_columnMap hf he hτ b (G (eY z).1, levelOf Y D' (eY z))
        ⟨hev.self_of_nhds.1, levelOf_mem he' z⟩) ?_
    exact tendsto_nhdsWithin_iff.2 ⟨(hGc.comp (f := fun z' => (eY z').1) hy.continuousAt).prodMk
      hlev, hev.mono fun z' h => ⟨h.1, levelOf_mem he' z'⟩⟩
  · obtain ⟨x, hx, hxe, hxy⟩ := exists_rest_of_notMem_cap hex
    set K : Set (ℝ × ℝ × ℝ) := {q | q ∈ roundSphere ∧ |q.2.2| ≤ r / 2} with hK
    have hKsub : K ⊆ equatorialAnnulus r := fun q hq => ⟨hq.1, hq.2.trans_lt (by linarith)⟩
    have hKc : IsClosed (f '' K) := by
      obtain ⟨O, -, hsub, hs⟩ := hf.contMDiffOn
      exact ((isCompact_narrowBand r).image_of_continuousOn
        (hs.continuousOn.mono (hKsub.trans hsub))).isClosed
    set Φ := Y.isLocalDiffeomorphAt_rest hf hxe
    have hGc : ContinuousAt Φ.localInverse (eY z).1 :=
      hxy ▸ Φ.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt
    have hG0 : Φ.localInverse (eY z).1 = x :=
      hxy ▸ Φ.localInverse_left_inv Φ.localInverse_mem_target
    have hev : ∀ᶠ z' in 𝓝 z, Φ.localInverse (eY z').1 ∉ f '' equatorialAnnulus (r / 8) ∧
        (eY z').1 = Y.rest (Φ.localInverse (eY z').1) := by
      refine hy.continuousAt.eventually
        (p := fun y => Φ.localInverse y ∉ f '' equatorialAnnulus (r / 8) ∧
          y = Y.rest (Φ.localInverse y)) ?_
      have h1 := Φ.localInverse_eventuallyEq_right
      rw [hxy] at h1
      have h2 : ∀ᶠ y in 𝓝 (eY z).1, Φ.localInverse y ∈ (f '' K)ᶜ :=
        hGc.eventually (hKc.isOpen_compl.mem_nhds (hG0.symm ▸ fun h => hx (image_mono hKsub h)))
      filter_upwards [h1, h2] with y h1' h2'
      exact ⟨fun h => h2' (image_mono (fun q (hq : q ∈ equatorialAnnulus (r / 8)) =>
        (⟨hq.1, by linarith [hq.2]⟩ : q ∈ roundSphere ∧ |q.2.2| ≤ r / 2)) h), h1'.symm⟩
    refine ContinuousAt.congr_of_eventuallyEq (f := fun z' =>
      liftCarry D eX S (Φ.localInverse (eY z').1, (eY z').2)) ?_
      (hev.mono fun z' h => foldGlue_of_rest hf hh h.1 h.2)
    have hmemev : ∀ᶠ z' in 𝓝 z, (eY z').2 ^ 2 ≤ D.height (Φ.localInverse (eY z').1) :=
      hev.mono fun z' h => by
        rw [← hh _ fun h' => h.1 (image_mono (equator_subset_equatorialAnnulus (by linarith)) h'),
          ← h.2]
        exact (he'.range_eq ▸ mem_range_self z' :
          eY z' ∈ {a : Y.sheet.carrier × ℝ | a.2 ^ 2 ≤ D'.height a.1})
    obtain ⟨w, hw⟩ := exists_eq_of_mem_region he
      (a := (x, (eY z).2)) (hG0 ▸ hmemev.self_of_nhds)
    have hcore : w ∉ Canon.coreCircle τ := by
      rintro ⟨c, rfl⟩
      rw [← regionPoint_tubePoint hτ] at hw
      exact hx ⟨_, equator_subset_equatorialAnnulus hr (tubePoint_zero_mem_equator r c),
        congrArg Prod.fst hw⟩
    refine Tendsto.comp (g := liftCarry D eX S)
      (f := fun z' => (Φ.localInverse (eY z').1, (eY z').2))
      (hG0.symm ▸ continuousWithinAt_liftCarry he hw hcore :
        ContinuousWithinAt (liftCarry D eX S) _ (Φ.localInverse (eY z).1, (eY z).2)) ?_
    exact tendsto_nhdsWithin_iff.2 ⟨(hGc.comp (f := fun z' => (eY z').1) hy.continuousAt).prodMk
      he'.contMDiff.continuous.snd.continuousAt, hmemev⟩

end Continuity

end DefectTQFT.FRS.CircleColumn

end

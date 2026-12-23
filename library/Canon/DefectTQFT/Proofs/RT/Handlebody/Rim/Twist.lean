/-
The turn in a hole restricts to a Dehn twist of the surface.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.Column
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.OutsideMaps
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceOrientation
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.IccCurve

/-!
# The turn in a hole as a Dehn twist

The boundary circles of the discs in the window of heights form an annulus of the surface on
which the turn is the twist of the annulus; elsewhere it moves nothing.

## Main definitions

* `DefectTQFT.HandlebodyModel.rimSheet`: the upper sheet round a hole over the plane.
* `DefectTQFT.HandlebodyModel.rimAnnulus`: the annulus.

## Main results

* `DefectTQFT.HandlebodyModel.exists_rimTurnDiffeo`: the turn as a diffeomorphism of the outside,
  and as the right-handed Dehn twist about the middle circle.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB RibbonGraphB
open DGGPR.StateSpace (Handlebody.solid Handlebody.openSolid)
open DGGPR.StateSpace
open Canon.HandlebodyProfile (rounded profile edge)
open Canon.StandardSurface (plane)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ} (j : Fin (g + 1))

/-- The time of the turn on the circle of the annulus over `s`. -/
def annulusParam (s : ℝ) : ℝ :=
  4 / 9 + (s - 1 / 3) / 3

/-- The height of the circle of the annulus over `s`. -/
def annulusHeight (j : ℕ) (s : ℝ) : ℝ :=
  rimHeight j (annulusParam s)

/-- The place in the hole of a point of the circle over `s`, from a point of the unit circle. -/
def annulusReading (g j : ℕ) (w : ℂ) (s : ℝ) : ℂ :=
  discMap (rimRadiusSq g (annulusHeight j s)) (-rimPoint j (annulusHeight j s))
    ((√(rimRadiusSq g (annulusHeight j s)) : ℂ) * w)

/-- A point of the annulus in space. -/
def annulusPlace (g j : ℕ) (w : ℂ) (s : ℝ) : ℝ × ℝ × ℝ :=
  rimPlace j (annulusReading g j w s) (annulusHeight j s)

/-- The annulus. -/
def rimAnnulus (g j : ℕ) (p : Circle × Icc (0 : ℝ) 1) : (Handlebody.surface g).carrier :=
  (collarCoord g (annulusPlace g j (p.1 : ℂ) p.2)).1

variable {g' j' : ℕ} {w : ℂ} {s : ℝ}

theorem annulusHeight_mem (hs : s ∈ Icc (-1 : ℝ) 2) :
    annulusHeight j' s ∈ rimWindow j' ∧ rimParam j' (annulusHeight j' s) = annulusParam s ∧
      annulusParam s ∈ Ioo (-2 : ℝ) 3 := by
  have h : annulusParam s ∈ Ioo (-2 : ℝ) 3 := by
    unfold annulusParam
    constructor <;> linarith [hs.1, hs.2]
  exact ⟨⟨_, h, rfl⟩, rimParam_rimHeight h, h⟩

theorem annulusCircle_mem (hs : s ∈ Icc (-1 : ℝ) 2) (hw : Complex.normSq w = 1) :
    Complex.normSq (rimPoint j' (annulusHeight j' s)) < rimRadiusSq g' (annulusHeight j' s) ∧
      Complex.normSq (-rimPoint j' (annulusHeight j' s)) < rimRadiusSq g' (annulusHeight j' s) ∧
      Complex.normSq ((√(rimRadiusSq g' (annulusHeight j' s)) : ℂ) * w) =
        rimRadiusSq g' (annulusHeight j' s) := by
  have h := normSq_rimPoint_lt (g := g') (annulusHeight_mem (j' := j') hs).1
  refine ⟨h, by rwa [Complex.normSq_neg], ?_⟩
  rw [map_mul, hw, mul_one, Complex.normSq_ofReal,
    Real.mul_self_sqrt ((Complex.normSq_nonneg _).trans h.le)]

theorem normSq_annulusReading (hs : s ∈ Icc (-1 : ℝ) 2) (hw : Complex.normSq w = 1) :
    Complex.normSq (annulusReading g' j' w s) = rimRadiusSq g' (annulusHeight j' s) :=
  (normSq_discMap_eq_iff (annulusCircle_mem hs hw).2.1 (annulusCircle_mem hs hw).2.2.le).2
    (annulusCircle_mem hs hw).2.2

/-- **The annulus is on the middle level.** -/
theorem annulusPlace_mem (hs : s ∈ Icc (-1 : ℝ) 2) (hw : Complex.normSq w = 1) :
    rounded (g + 1) (Skein.ofCoords3 (annulusPlace g j w s)) =
      Canon.StandardCollar.level (g + 1) / 2 := by
  have hb := (rimWindow_bounds (annulusHeight_mem (j' := j.1) hs).1).2
  have hR := (rimRadiusSq_mem (g := g) hb).2
  have e := normSq_annulusReading (g' := g) (j' := j.1) hs hw
  rw [annulusPlace, rounded_near_hole j (by rw [rimReading_rimPlace, e]; linarith),
    rimReading_rimPlace, e, rimRadiusSq,
    holeProfile_levelSq (rimLevel_mem hb).1 (rimLevel_mem hb).2]
  simp [rimPlace]

theorem surfacePlace_rimAnnulus (p : Circle × Icc (0 : ℝ) 1) :
    surfacePlace g (rimAnnulus g j p) = annulusPlace g j (p.1 : ℂ) p.2 :=
  (toSpace_outEnd_collarCoord (annulusPlace_mem j
    ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩ (Circle.normSq_coe _))).2

theorem contDiffAt_annulusPlace {u : ℝ × ℂ} (hs : u.1 ∈ Icc (-1 : ℝ) 2)
    (hw : Complex.normSq u.2 = 1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => annulusPlace g' j' x.2 x.1) u := by
  obtain ⟨hW, -, -⟩ := annulusHeight_mem (j' := j') hs
  obtain ⟨h1, h2, h3⟩ := annulusCircle_mem (g' := g') (j' := j') hs hw
  have hb := (rimWindow_bounds hW).2
  have hz : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => annulusHeight j' x.1) u := by
    have h : ContDiff ℝ ∞ fun x : ℝ × ℂ => annulusParam x.1 := by unfold annulusParam; fun_prop
    exact (contDiff_rimHeight.comp h).contDiffAt
  have hR := (contDiffAt_rimRadiusSq (g := g') hb).comp u hz
  have hpos : rimRadiusSq g' (annulusHeight j' u.1) ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (Complex.normSq_nonneg _) h1)
  have hV : ContDiffAt ℝ ∞
      (fun x : ℝ × ℂ => (√(rimRadiusSq g' (annulusHeight j' x.1)) : ℂ) * x.2) u :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp u (hR.sqrt hpos)).mul contDiffAt_snd
  have hP : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => -rimPoint j' (annulusHeight j' x.1)) u :=
    ((contDiffAt_rimPoint hW).comp (f := fun x : ℝ × ℂ => annulusHeight j' x.1) u hz).neg
  exact contDiff_rimPlace.contDiffAt.comp u ((contDiffAt_discMap
    (R := fun x : ℝ × ℂ => rimRadiusSq g' (annulusHeight j' x.1)) hR hP hV
    (discMap_den_ne_zero h2 h3.le)).prodMk hz)

theorem contMDiff_rimAnnulus :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (rimAnnulus g j) := by
  have := finrank_real_complex_fact'
  intro p
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  have hs : (p.2 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  have e := annulusPlace_mem j hs (Circle.normSq_coe p.1)
  have h : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => ((p.2 : ℝ), (p.1 : ℂ)) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_fst)
  exact (contMDiffAt_fst.comp _ (contMDiffAt_collarCoord
    (by rw [e]; linarith) (by rw [e]; linarith))).comp p
    ((contDiffAt_annulusPlace (g' := g) (j' := j.1) (u := ((p.2 : ℝ), (p.1 : ℂ))) hs
      (Circle.normSq_coe _)).contMDiffAt.comp p h.contMDiffAt)

/-- The coordinates of a point of space that read back the annulus. -/
def annulusCoord (g j : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (1 / 3 + 3 * (rimParam j q.2.2 - 4 / 9),
    discMap (rimRadiusSq g q.2.2) (rimPoint j q.2.2) (rimReading j q) /
      (√(rimRadiusSq g q.2.2) : ℂ))

theorem annulusCoord_annulusPlace (hs : s ∈ Icc (-1 : ℝ) 2) (hw : Complex.normSq w = 1) :
    annulusCoord g' j' (annulusPlace g' j' w s) = (s, w) := by
  obtain ⟨hW, hp, -⟩ := annulusHeight_mem (j' := j') hs
  obtain ⟨h1, -, h3⟩ := annulusCircle_mem (g' := g') (j' := j') hs hw
  have hpos : 0 < rimRadiusSq g' (annulusHeight j' s) :=
    lt_of_le_of_lt (Complex.normSq_nonneg _) h1
  refine Prod.ext ?_ ?_
  · show 1 / 3 + 3 * (rimParam j' (annulusHeight j' s) - 4 / 9) = s
    rw [hp, annulusParam]
    ring
  · show discMap _ (rimPoint j' (annulusHeight j' s))
      (rimReading j' (annulusPlace g' j' w s)) / _ = w
    rw [annulusPlace, rimReading_rimPlace, annulusReading]
    show discMap (rimRadiusSq g' (annulusHeight j' s)) (rimPoint j' (annulusHeight j' s))
      (discMap _ _ _) / (√(rimRadiusSq g' (annulusHeight j' s)) : ℂ) = w
    rw [discMap_discMap_neg h1 h3.le, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne')]

theorem annulusCoord_rimAnnulus (p : Circle × Icc (0 : ℝ) 1) :
    annulusCoord g j (surfacePlace g (rimAnnulus g j p)) = ((p.2 : ℝ), (p.1 : ℂ)) := by
  rw [surfacePlace_rimAnnulus,
    annulusCoord_annulusPlace ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
      (Circle.normSq_coe _)]

theorem injective_rimAnnulus : Injective (rimAnnulus g j) := fun p q h => by
  have e := congrArg (fun y => annulusCoord g j (surfacePlace g y)) h
  simp only [annulusCoord_rimAnnulus] at e
  exact Prod.ext (Subtype.ext (congrArg Prod.snd e)) (Subtype.ext (congrArg Prod.fst e))

theorem injective_mfderiv_rimAnnulus (p : Circle × Icc (0 : ℝ) 1) :
    Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (rimAnnulus g j) p) := by
  have := finrank_real_complex_fact'
  have hs : (p.2 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  obtain ⟨hW, -, -⟩ := annulusHeight_mem (j' := j.1) hs
  obtain ⟨h1, -, -⟩ := annulusCircle_mem (g' := g) (j' := j.1) hs (Circle.normSq_coe p.1)
  have hb := (rimWindow_bounds hW).2
  have hT := surfacePlace_rimAnnulus j p
  have hq : (surfacePlace g (rimAnnulus g j p)).2.2 = annulusHeight j (p.2 : ℝ) := by rw [hT]; rfl
  have hread : Complex.normSq (rimReading j (surfacePlace g (rimAnnulus g j p))) ≤
      rimRadiusSq g (surfacePlace g (rimAnnulus g j p)).2.2 := by
    rw [hq, hT, annulusPlace, rimReading_rimPlace,
      normSq_annulusReading hs (Circle.normSq_coe p.1)]
  have hcd : ContDiffAt ℝ ∞ (annulusCoord g j) (surfacePlace g (rimAnnulus g j p)) := by
    obtain ⟨ho, hc⟩ := isOpen_rimWindow_and_contDiffOn (j := j.1)
    have hz : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.2)
        (surfacePlace g (rimAnnulus g j p)) := by fun_prop
    have hW' : (surfacePlace g (rimAnnulus g j p)).2.2 ∈ rimWindow j := hq ▸ hW
    have hb' := (rimWindow_bounds hW').2
    have hR := (contDiffAt_rimRadiusSq (g := g) hb').comp
      (f := fun x : ℝ × ℝ × ℝ => x.2.2) _ hz
    have hP := (contDiffAt_rimPoint hW').comp (f := fun x : ℝ × ℝ × ℝ => x.2.2) _ hz
    have hpos : 0 < rimRadiusSq g (surfacePlace g (rimAnnulus g j p)).2.2 :=
      lt_of_le_of_lt (Complex.normSq_nonneg _) (normSq_rimPoint_lt hW')
    refine (contDiffAt_const.add (contDiffAt_const.mul (((hc.contDiffAt (ho.mem_nhds hW')).comp
      (f := fun x : ℝ × ℝ × ℝ => x.2.2) _ hz).sub contDiffAt_const))).prodMk ?_
    exact (contDiffAt_discMap hR hP contDiff_rimReading.contDiffAt
      (discMap_den_ne_zero (normSq_rimPoint_lt hW') hread)).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hR.sqrt hpos.ne')).inv
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'))
  have hL : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℂ) (fun y => annulusCoord g j (surfacePlace g y))
      (rimAnnulus g j p) :=
    (hcd.contMDiffAt.comp _ contMDiff_surfacePlace.contMDiffAt).mdifferentiableAt (by simp)
  have he : (fun y => annulusCoord g j (surfacePlace g y)) ∘ rimAnnulus g j =
      fun p => ((p.2 : ℝ), (p.1 : ℂ)) := funext (annulusCoord_rimAnnulus j)
  have hc := mfderiv_comp p hL ((contMDiff_rimAnnulus j).mdifferentiable (by simp) p)
  rw [he] at hc
  have h1' : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.1 :=
    (contMDiff_coe_sphere (m := ∞) (n := 1) (E := ℂ)).mdifferentiable (by simp) _
  have h2' : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable (by simp) _
  have hd := ((h2'.hasMFDerivAt.comp p (hasMFDerivAt_snd p)).prodMk
    (h1'.hasMFDerivAt.comp p (hasMFDerivAt_fst p)))
  have hi : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ)
      (fun p : Circle × Icc (0 : ℝ) 1 => ((p.2 : ℝ), (p.1 : ℂ))) p) := by
    have hi := (hasFDerivAt_id (𝕜 := ℝ) ((p.2 : ℝ), (p.1 : ℂ))).hasMFDerivAt.comp p hd
    intro v u hvu
    rw [show (fun p : Circle × Icc (0 : ℝ) 1 => ((p.2 : ℝ), (p.1 : ℂ))) = (fun q : ℝ × ℂ => q) ∘
      fun p : Circle × Icc (0 : ℝ) 1 => ((p.2 : ℝ), (p.1 : ℂ)) from rfl] at hvu
    have e := (congrArg (fun L => L v) hi.mfderiv).symm.trans
      (hvu.trans (congrArg (fun L => L u) hi.mfderiv))
    exact Prod.ext (HigherBord.injective_mfderiv_circle_coe p.1 (congrArg Prod.snd e))
      (Manifold.injective_mfderiv_subtypeVal_Icc p.2 (congrArg Prod.fst e))
  rw [hc] at hi
  exact Injective.of_comp (hi : Injective (_ ∘ _))

/-- The open annulus of the plane under the upper sheet round a hole. -/
def sheetRegion (g : ℕ) : Set (ℝ × ℝ) :=
  {a | rimRadiusSq g 0 < a.1 ^ 2 + a.2 ^ 2 ∧ a.1 ^ 2 + a.2 ^ 2 < 14 / 5}

/-- The point of the middle level over a point of the plane, from the axis of a hole. -/
def sheetPlace (g j : ℕ) (a : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (holeMiddle j + a.1, a.2,
    √(holeProfile (a.1 ^ 2 + a.2 ^ 2) - Canon.StandardCollar.level (g + 1) / 2))

/-- The upper sheet round a hole over the plane. -/
def rimSheet (g j : ℕ) (a : ℝ × ℝ) : (Handlebody.surface g).carrier :=
  (collarCoord g (sheetPlace g j a)).1

theorem sheetRoot_pos {a : ℝ × ℝ} (ha : a ∈ sheetRegion g') :
    0 < holeProfile (a.1 ^ 2 + a.2 ^ 2) - Canon.StandardCollar.level (g' + 1) / 2 := by
  obtain ⟨h0, h1⟩ := rimLevel_mem (g := g') (z := 0)
    (by simpa using Canon.HandlebodyProfile.edge_pos)
  have h := ha.1
  rw [rimRadiusSq] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h h0 h1
  rw [sub_pos]
  exact lt_of_not_ge fun hle => h.not_ge (((holeProfile_le_iff h0 h1 _).1).1 hle)

theorem rounded_sheetPlace {a : ℝ × ℝ} (ha : a ∈ sheetRegion g) :
    rounded (g + 1) (Skein.ofCoords3 (sheetPlace g j a)) =
      Canon.StandardCollar.level (g + 1) / 2 := by
  have e : Complex.normSq (rimReading j (sheetPlace g j a)) = a.1 ^ 2 + a.2 ^ 2 := by
    simp [rimReading, sheetPlace, Complex.normSq_mk, sq]
  rw [rounded_near_hole j (by rw [e]; exact ha.2), e]
  show _ - √_ ^ 2 = _
  rw [Real.sq_sqrt (sheetRoot_pos ha).le]
  ring

theorem surfacePlace_rimSheet {a : ℝ × ℝ} (ha : a ∈ sheetRegion g) :
    surfacePlace g (rimSheet g j a) = sheetPlace g j a :=
  (toSpace_outEnd_collarCoord (rounded_sheetPlace j ha)).2

theorem contMDiffAt_rimSheet {a : ℝ × ℝ} (ha : a ∈ sheetRegion g) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (rimSheet g j) a := by
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  have h : ContDiffAt ℝ ∞ (sheetPlace g j) a := by
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
        holeProfile (x.1 ^ 2 + x.2 ^ 2) - Canon.StandardCollar.level (g + 1) / 2) a :=
      ((contDiff_holeProfile.comp (by fun_prop)).sub contDiff_const).contDiffAt
    exact (contDiffAt_const.add contDiffAt_fst).prodMk
      (contDiffAt_snd.prodMk (h1.sqrt (sheetRoot_pos ha).ne'))
  have e := rounded_sheetPlace j ha
  exact (contMDiffAt_fst.comp _ (contMDiffAt_collarCoord
    (by rw [e]; linarith) (by rw [e]; linarith))).comp a h.contMDiffAt

theorem isOpen_sheetRegion : IsOpen (sheetRegion g') := by
  have h : Continuous fun a : ℝ × ℝ => a.1 ^ 2 + a.2 ^ 2 := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

theorem isPreconnected_sheetRegion : IsPreconnected (sheetRegion g') := by
  obtain ⟨h0, -⟩ := rimRadiusSq_mem (g := g') (z := 0)
    (by simpa using Canon.HandlebodyProfile.edge_pos)
  have e : sheetRegion g' = (fun u : ℝ × ℝ => (√u.1 * Real.cos u.2, √u.1 * Real.sin u.2)) ''
      (Ioo (rimRadiusSq g' 0) (14 / 5) ×ˢ univ) := by
    ext a
    constructor
    · intro ha
      refine ⟨(a.1 ^ 2 + a.2 ^ 2, Complex.arg ⟨a.1, a.2⟩), ⟨ha, mem_univ _⟩, ?_⟩
      have hn : √(a.1 ^ 2 + a.2 ^ 2) = ‖(⟨a.1, a.2⟩ : ℂ)‖ := by
        simp [Complex.norm_def, Complex.normSq_mk, sq]
      simp only [hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have : (√r * Real.cos θ) ^ 2 + (√r * Real.sin θ) ^ 2 = r := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hr0]
      show _ ∧ _
      simp only [this]
      exact hr
  rw [e]
  exact ((convex_Ioo _ _).prod convex_univ).isPreconnected.image _ (by fun_prop)

/-- **The sheet is positive.** -/
theorem preservesAt_rimSheet {a : ℝ × ℝ} (ha : a ∈ sheetRegion g) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation).PreservesAt
      (Handlebody.surface g).orientation (rimSheet g j) a := by
  obtain ⟨h1, h2⟩ := rimRadiusSq_mem (g := g) (z := 0)
    (by simpa using Canon.HandlebodyProfile.edge_pos)
  have ha₀ : ((8 / 5, 0) : ℝ × ℝ) ∈ sheetRegion g := by
    constructor <;> norm_num
    linarith
  have hπd : ∀ y, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g + 1)) y := fun y =>
    Canon.StandardSurface.contMDiff_plane.mdifferentiableAt (by simp)
  -- at a flat point the projection reads the sheet back
  have hflat : ∀ x ∈ {x : ℝ × ℝ | x ∈ sheetRegion g ∧ 3 / 2 < x.1 ^ 2 + x.2 ^ 2},
      0 < Canon.RegularFunction.incl (rimSheet g j x) 2 ∧
        (profile (g + 1) =ᶠ[𝓝 (Canon.RegularFunction.incl (rimSheet g j x))] fun _ => edge) ∧
        plane (rimSheet g j x) = (holeMiddle j + x.1, x.2) := by
    rintro x ⟨hx, hx'⟩
    refine collarCoord_flat (q := sheetPlace g j x) (Real.sqrt_pos.2 (sheetRoot_pos hx)) ?_
      (rounded_sheetPlace j hx)
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
        (q 0 - holeMiddle j) ^ 2 + q 1 ^ 2 := by fun_prop
    have e : ((Skein.ofCoords3 (sheetPlace g j x)) 0 - holeMiddle j) ^ 2 +
        (Skein.ofCoords3 (sheetPlace g j x)) 1 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
      simp [sheetPlace, Skein.ofCoords3_apply]
    filter_upwards [hc.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (show _ ∈ Ioo (3 / 2 : ℝ) (14 / 5) from
        ⟨e.symm ▸ hx', e.symm ▸ hx.2⟩))] with q hq
    rw [profile_near_hole j hq.2, holeProfile_of_ge hq.1.le]
  have h₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
      Canon.Skein.Torus.planeOrientation).PreservesAt
      (Handlebody.surface g).orientation (rimSheet g j) (8 / 5, 0) := by
    have hx₀ : ((8 / 5, 0) : ℝ × ℝ) ∈
        {x : ℝ × ℝ | x ∈ sheetRegion g ∧ 3 / 2 < x.1 ^ 2 + x.2 ^ 2} := ⟨ha₀, by norm_num⟩
    obtain ⟨e1, e2, -⟩ := hflat _ hx₀
    have hπ : (Handlebody.surface g).orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation)
        (plane (g := g + 1)) (rimSheet g j (8 / 5, 0)) := by
      rw [DefectTQFT.AGS.handlebodySurface_orientation, Canon.StandardSurface.leftOrientation,
        Manifold.Orientation.preservesAt_iff_other]
      exact Canon.StandardSurface.preservesOrientationAt_plane e1 e2
    refine Manifold.Orientation.PreservesAt.of_comp_left hπ ?_ (hπd _)
      ((contMDiffAt_rimSheet j ha₀).mdifferentiableAt (by simp))
    have hop : IsOpen {x : ℝ × ℝ | x ∈ sheetRegion g ∧ 3 / 2 < x.1 ^ 2 + x.2 ^ 2} :=
      isOpen_sheetRegion.inter (isOpen_lt continuous_const
        (show Continuous fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2 by fun_prop))
    have hev : plane ∘ rimSheet g j =ᶠ[𝓝 ((8 / 5, 0) : ℝ × ℝ)]
        fun x => ((holeMiddle j, (0 : ℝ)) : ℝ × ℝ) + x := by
      filter_upwards [hop.mem_nhds hx₀] with x hx
      rw [comp_apply, (hflat x hx).2.2]
      exact Prod.ext rfl (zero_add _).symm
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev.symm
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos
      (f := fun x => ((holeMiddle j, (0 : ℝ)) : ℝ × ℝ) + x)
      (rfl : Canon.Skein.Torus.planeOrientation = _) rfl
      ((hasFDerivAt_id ((8 / 5, 0) : ℝ × ℝ)).const_add _).hasMFDerivAt.mfderiv ?_
    show 0 < LinearMap.det (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
    rw [LinearMap.det_id]
    exact one_pos
  refine h₀.of_isPreconnected isPreconnected_sheetRegion
    (fun x hx => (contMDiffAt_rimSheet j hx).of_le (by simp)) (fun x hx => ?_) ha₀ ha
  -- the horizontal coordinates read the sheet back
  let π : (Handlebody.surface g).carrier → ℝ × ℝ := fun y =>
    ((surfacePlace g y).1 - holeMiddle j, (surfacePlace g y).2.1)
  have hπs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ π :=
    ((show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1 - holeMiddle j, q.2.1) by
      fun_prop).contMDiff).comp
      contMDiff_surfacePlace
  have hev : π ∘ rimSheet g j =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_sheetRegion.mem_nhds hx] with y hy
    show ((surfacePlace g (rimSheet g j y)).1 - holeMiddle j,
      (surfacePlace g (rimSheet g j y)).2.1) = y
    rw [surfacePlace_rimSheet j hy]
    simp [sheetPlace]
  have hd := mfderiv_comp x (hπs.mdifferentiable (by simp) _)
    ((contMDiffAt_rimSheet j hx).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_id] at hd
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (rimSheet g j) x
  have hi : Injective L := Injective.of_comp
    (f := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) π (rimSheet g j x))
    (show Injective (_ ∘ L) from fun a b hab =>
      ((congrArg (fun T => T a) hd).trans hab).trans (congrArg (fun T => T b) hd).symm)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hi⟩

/-- The turn over `θ` and `s` seen from above. -/
def annulusPlan (g j : ℕ) (u : ℝ × ℝ) : ℝ × ℝ :=
  ((annulusReading g j (Circle.exp u.1) u.2).re, (annulusReading g j (Circle.exp u.1) u.2).im)

theorem contDiffAt_annulusPlan {u : ℝ × ℝ} (hs : u.2 ∈ Icc (-1 : ℝ) 2) :
    ContDiffAt ℝ ∞ (annulusPlan g' j') u := by
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((x.2, (Circle.exp x.1 : ℂ)) : ℝ × ℂ) := by
    simp only [Circle.coe_exp]
    exact contDiff_snd.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hq := (contDiffAt_annulusPlace (g' := g') (j' := j') (u := (u.2, (Circle.exp u.1 : ℂ)))
    hs (Circle.normSq_coe _)).comp u hc.contDiffAt
  have e : annulusPlan g' j' = fun x =>
      ((annulusPlace g' j' (Circle.exp x.1) x.2).1 - holeMiddle j',
        (annulusPlace g' j' (Circle.exp x.1) x.2).2.1) := funext fun x => by
    simp [annulusPlan, annulusPlace, rimPlace]
  rw [e]
  exact ((show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1 - holeMiddle j', q.2.1) by
    fun_prop).contDiffAt).comp u hq

/-- The rate of the squared radius along the annulus. -/
theorem exists_hasDerivAt_radiusSq (hs : s ∈ Ioo (-1 : ℝ) 2) :
    ∃ d < 0, HasDerivAt (fun x => rimRadiusSq g' (annulusHeight j' x)) d s := by
  obtain ⟨hW, -, hp⟩ := annulusHeight_mem (j' := j') (Ioo_subset_Icc_self hs)
  obtain ⟨hz, hb⟩ := rimWindow_bounds hW
  obtain ⟨h0, h1⟩ := rimLevel_mem (g := g') hb
  set ℓ := Canon.StandardCollar.level (g' + 1) / 2 + annulusHeight j' s ^ 2
  have hℓ : HasDerivAt levelSq (deriv levelSq ℓ) ℓ :=
    ((contDiffAt_levelSq h0 h1).differentiableAt (by simp)).hasDerivAt
  have hinv : deriv holeProfile (levelSq ℓ) * deriv levelSq ℓ = 1 := by
    have hc := ((contDiff_holeProfile.differentiable (by simp)) (levelSq ℓ)).hasDerivAt.comp ℓ hℓ
    have hev : (holeProfile ∘ levelSq) =ᶠ[𝓝 ℓ] id := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show ℓ ∈ Ioo 0 edge from ⟨by
          have := (Canon.StandardCollar.level_spec (g' + 1)).1
          positivity, h1⟩)] with x hx
      exact holeProfile_levelSq hx.1.le hx.2
    exact hc.unique ((hasDerivAt_id ℓ).congr_of_eventuallyEq hev)
  have hpos : 0 < deriv levelSq ℓ := by
    by_contra h
    nlinarith [deriv_holeProfile_pos (levelSq_mem h0 h1).2, not_lt.1 h]
  have ha : HasDerivAt annulusParam (1 / 3) s :=
    ((((hasDerivAt_id s).sub_const (1 / 3)).div_const 3).const_add (4 / 9)).congr_deriv
      (by norm_num)
  have hh : HasDerivAt (annulusHeight j') (deriv (rimHeight j') (annulusParam s) * (1 / 3)) s :=
    ((contDiff_rimHeight.differentiable (by simp)) _).hasDerivAt.comp s ha
  have hsq := (hh.pow 2).const_add (Canon.StandardCollar.level (g' + 1) / 2)
  refine ⟨_, ?_, hℓ.comp (h := fun x => Canon.StandardCollar.level (g' + 1) / 2 +
    annulusHeight j' x ^ 2) s hsq⟩
  refine mul_neg_of_pos_of_neg hpos ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos (deriv_rimHeight_neg hp) (by norm_num))

/-- **Seen from above the annulus is positive.** -/
theorem det_annulusPlan_pos :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (annulusPlan g' j') D (0, 1 / 2) ∧
      0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  have hs : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
  set D := fderiv ℝ (annulusPlan g' j') (0, 1 / 2)
  have hD : HasFDerivAt (annulusPlan g' j') D (0, 1 / 2) :=
    ((contDiffAt_annulusPlan (u := ((0 : ℝ), (1 / 2 : ℝ))) hs).differentiableAt
      (by simp)).hasFDerivAt
  refine ⟨D, hD, ?_⟩
  set ρ := rimRadiusSq g' (annulusHeight j' (1 / 2)) with hρdef
  set p := rimPoint j' (annulusHeight j' (1 / 2))
  obtain ⟨hp, hpn, hcirc⟩ := annulusCircle_mem (g' := g') (j' := j') hs (Complex.normSq_one)
  rw [← hρdef, mul_one] at hcirc
  have hρ : 0 < ρ := lt_of_le_of_lt (Complex.normSq_nonneg _) hp
  set w : ℂ := (√ρ : ℂ)
  have hden : (ρ : ℂ) + starRingEnd ℂ p * w ≠ 0 := by
    have h := discMap_den_ne_zero hpn hcirc.le
    rwa [map_neg, neg_mul, sub_neg_eq_add] at h
  set v := annulusReading g' j' 1 (1 / 2) with hv
  have hvd : v = (ρ : ℂ) * (w + p) / ((ρ : ℂ) + starRingEnd ℂ p * w) := by
    simp [hv, annulusReading, discMap, ρ, p, w]
  have hnv : v.re * v.re + v.im * v.im = ρ := normSq_annulusReading hs Complex.normSq_one
  -- along the circle
  have hγ1 : HasDerivAt (fun t : ℝ => ((t, 1 / 2) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
  have hγ2 : HasDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) (0, 1) (1 / 2) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have he : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
    simp only [Circle.coe_exp]
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hn := (((he.const_mul w).add_const p).const_mul (ρ : ℂ)).div
    (((he.const_mul w).const_mul (starRingEnd ℂ p)).const_add (ρ : ℂ)) (by simpa using hden)
  have hθ : HasDerivAt (fun t : ℝ => annulusReading g' j' (Circle.exp t) (1 / 2))
      ((ρ : ℂ) * (ρ - Complex.normSq p) * (Complex.I * w) /
        ((ρ : ℂ) + starRingEnd ℂ p * w) ^ 2) 0 := by
    refine (hn.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [Circle.exp_zero, Circle.coe_one, mul_one, ← Complex.mul_conj p]
      ring
    · simp [annulusReading, discMap, ρ, p, w]
  set a := D (1, 0)
  set b := D (0, 1)
  have ha' := hD.comp_hasDerivAt (0 : ℝ) hγ1
  have hb' := hD.comp_hasDerivAt (1 / 2 : ℝ) hγ2
  set k := ρ * (ρ - Complex.normSq p) /
    Complex.normSq ((ρ : ℂ) + starRingEnd ℂ p * w) with hk
  have hk0 : 0 < k := div_pos (mul_pos hρ (sub_pos.2 hp)) (Complex.normSq_pos.2 hden)
  have hvel : (ρ : ℂ) * (ρ - Complex.normSq p) * (Complex.I * w) /
      ((ρ : ℂ) + starRingEnd ℂ p * w) ^ 2 = (k : ℂ) * (Complex.I * v) := by
    have hww : w * w = ρ := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hρ.le]
    have hwc : starRingEnd ℂ w = w := Complex.conj_ofReal _
    have hN : (Complex.normSq ((ρ : ℂ) + starRingEnd ℂ p * w) : ℂ) =
        ((ρ : ℂ) + starRingEnd ℂ p * w) * (w * (w + p)) := by
      rw [← Complex.mul_conj]
      simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, hwc]
      linear_combination -(((ρ : ℂ) + starRingEnd ℂ p * w)) * hww
    have hwp : w + p ≠ 0 := fun h0 => by
      rw [h0, mul_zero, mul_zero, Complex.ofReal_eq_zero] at hN
      exact (Complex.normSq_pos.2 hden).ne' hN
    have hw0 : w ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hρ).ne'
    rw [hk, hvd]
    push_cast [hN]
    generalize (ρ : ℂ) + starRingEnd ℂ p * w = Δ at hden ⊢
    field_simp
    linear_combination (ρ : ℂ) * (ρ - Complex.normSq p) * hww
  rw [hvel] at hθ
  have ha1 : a.1 = -(k * v.im) ∧ a.2 = k * v.re := by
    constructor
    · have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ ha').unique
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hθ)
      simpa using h
    · have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ ha').unique
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hθ)
      simpa using h
  -- across the circles
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_radiusSq (g' := g') (j' := j')
    (s := (1 / 2 : ℝ)) (by norm_num)
  have hb1 : 2 * (v.re * b.1 + v.im * b.2) = d := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hb'
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hb'
    have h := (h1.mul h1).add (h2.mul h2)
    have hev : (fun x => rimRadiusSq g' (annulusHeight j' x)) =ᶠ[𝓝 (1 / 2 : ℝ)] fun x =>
        (annulusPlan g' j' (0, x)).1 * (annulusPlan g' j' (0, x)).1 +
          (annulusPlan g' j' (0, x)).2 * (annulusPlan g' j' (0, x)).2 := by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 2 by norm_num)] with x hx
      exact ((normSq_annulusReading hx (Circle.normSq_coe _)).symm : _)
    have := h.unique (hd.congr_of_eventuallyEq hev.symm)
    simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      annulusPlan, Circle.exp_zero, Circle.coe_one] at this
    rw [← this]
    ring
  have e : LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = a.1 * b.2 - a.2 * b.1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, a, b]
    ring
  rw [e, ha1.1, ha1.2]
  have : -(k * v.im) * b.2 - k * v.re * b.1 = -(k / 2) * d := by rw [← hb1]; ring
  rw [this]
  nlinarith

/-- **The annulus is positive.** -/
theorem preserves_rimAnnulus :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (Handlebody.surface g).orientation (rimAnnulus g j) := by
  let ι : ℝ × ℝ → Circle × Icc (0 : ℝ) 1 := Prod.map Circle.exp (Set.projIcc 0 1 zero_le_one)
  have hsm := contMDiff_rimAnnulus j
  have hjd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) (1 / 2) :=
    ((contMDiffOn_projIcc (n := 1) (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt one_ne_zero
  have hjd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) ι (0, 1 / 2) :=
    (Manifold.mdifferentiableAt_circleExp 0).prodMap hjd₂
  have hι : (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) ι (0, 1 / 2) :=
    Manifold.Orientation.PreservesAt.prodMap (Surface.preserves_circleExp 0)
      (Manifold.Orientation.preservesAt_projIcc (by norm_num) (by norm_num))
      (Manifold.mdifferentiableAt_circleExp 0) hjd₂
  obtain ⟨D, hD, hdet⟩ := det_annulusPlan_pos (g' := g) (j' := j.1)
  have hmem : ∀ u : ℝ × ℝ, u.2 ∈ Icc (-1 : ℝ) 2 → annulusPlan g j u ∈ sheetRegion g ∧
      sheetPlace g j (annulusPlan g j u) = annulusPlace g j (Circle.exp u.1) u.2 := by
    intro u hu
    have e : (annulusPlan g j u).1 ^ 2 + (annulusPlan g j u).2 ^ 2 =
        rimRadiusSq g (annulusHeight j u.2) := by
      rw [← normSq_annulusReading hu (Circle.normSq_coe (Circle.exp u.1)), Complex.normSq_apply]
      simp [annulusPlan, sq]
    obtain ⟨hz, hb⟩ := rimWindow_bounds (annulusHeight_mem (j' := j.1) hu).1
    obtain ⟨h0, h1⟩ := rimLevel_mem (g := g) hb
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e, rimRadiusSq, rimRadiusSq]
      refine levelSq_lt_levelSq ?_ ?_ h1
      · have := (Canon.StandardCollar.level_spec (g + 1)).1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        linarith
      · simpa using pow_pos hz 2
    · rw [e]; linarith [(rimRadiusSq_mem (g := g) hb).2]
    · rw [sheetPlace, e, rimRadiusSq, holeProfile_levelSq h0 h1, add_sub_cancel_left,
        Real.sqrt_sq hz.le]
      rfl
  have hev : rimSheet g j ∘ annulusPlan g j =ᶠ[𝓝 ((0, 1 / 2) : ℝ × ℝ)] rimAnnulus g j ∘ ι := by
    filter_upwards [continuousAt_snd.eventually_mem
      (Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))]
      with u hu
    simp only [comp_apply, rimSheet, (hmem u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2,
      rimAnnulus, ι, Prod.map, Set.projIcc_of_mem _ hu]
  have hD' : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (annulusPlan g j)
      (0, 1 / 2) D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hD.hasMFDerivAt
  have hmem₀ := (hmem ((0 : ℝ), (1 / 2 : ℝ)) (by norm_num)).1
  have hcomp : (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (Handlebody.surface g).orientation (rimSheet g j ∘ annulusPlan g j) (0, 1 / 2) :=
    (preservesAt_rimSheet j hmem₀).comp (f := annulusPlan g j)
      (Manifold.Orientation.preservesAt_of_det_mfderiv_pos
        (_root_.Orientation.prod_singleton_orientation (R := ℝ)) rfl hD'.mfderiv hdet)
      ((contMDiffAt_rimSheet j hmem₀).mdifferentiableAt (by simp)) hD'.mdifferentiableAt
  have h₀ : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (Handlebody.surface g).orientation (rimAnnulus g j) (ι (0, 1 / 2)) :=
    Manifold.Orientation.PreservesAt.of_comp_right (j := ι) hι
      (hcomp.congr_of_eventuallyEq hev) (hsm.mdifferentiable (by simp) _) hjd
  intro p
  refine h₀.of_isPreconnected isPreconnected_univ (fun q _ => (hsm.of_le (by simp)) q)
    (fun q _ => ?_) (mem_univ _) (mem_univ p)
  have hi := injective_mfderiv_rimAnnulus j q
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (rimAnnulus g j) q
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hi⟩

/-- On the annulus the angle is the profile of the twist. -/
theorem rimAngle_annulusParam (s : ℝ) :
    rimAngle (annulusParam s) = 2 * Real.pi * Surface.AnnulusTwist.profile s := by
  rw [rimAngle, annulusParam, Surface.AnnulusTwist.profile, smoothStep]
  congr 2
  ring

/-- Nothing far from the origin is turned. -/
theorem rimTurn_of_norm_le {A : ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (h : (holeMiddle j + 2) ^ 2 + 4 ≤ q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) :
    rimTurn g j A q = q := by
  refine rimTurn_of_far ?_
  by_contra hne
  rw [not_or, not_not, not_lt] at hne
  obtain ⟨hW, hv⟩ := hne
  obtain ⟨-, hb⟩ := rimWindow_bounds hW
  have hR := (rimRadiusSq_mem (g := g) hb).2
  have hm : (0 : ℝ) < holeMiddle j := by unfold holeMiddle; positivity
  simp only [rimReading, Complex.normSq_mk] at hv
  nlinarith [edge_le_one, sq_nonneg (q.1 - holeMiddle j - 2), sq_nonneg (q.2.1)]

/-- **The turn in a hole extends the Dehn twist about its middle circle over the outside.** -/
theorem exists_rimTurnDiffeo :
    ∃ (Ψ : (Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (Complement.bordism g).carrier)
      (f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier),
      (Complement.bordism g).orientation.Preserves (Complement.bordism g).orientation Ψ ∧
      (∀ w, Complement.toSpace g (Ψ.symm w) =
        outsideMap (rimTurn g j (-rimAngle)) (Complement.toSpace g w)) ∧
      (∀ y, Ψ ((Complement.bordism g).inEnd y) = (Complement.bordism g).inEnd (f y)) ∧
      ∃ F : Surface.diffeoGroup (Handlebody.surface g).orientation
          (∅ : Set (Handlebody.surface g).carrier),
        (F : _ ≃ₜ _) = f.toHomeomorph ∧
        Surface.IsDehnTwist (Handlebody.surface g).orientation ∅
          (rimAnnulus g j '' {p | (p.2 : ℝ) = 1 / 2}) (QuotientGroup.mk F) := by
  obtain ⟨Ψ, f, hΨ, -, hΨ', hbd, hf⟩ :=
    exists_diffeo_of_outsideMaps (G := rimTurn g j rimAngle) (G' := rimTurn g j (-rimAngle))
      (fun p hp => rimTurn_mem_solid_iff j hp) (fun p hp => rimTurn_mem_solid_iff j hp)
      (fun p _ => contDiffWithinAt_rimTurn (fun _ h => rimAngle_int h) j contDiff_rimAngle p)
      (fun p _ => contDiffWithinAt_rimTurn (fun _ h => neg_rimAngle_int h) j
        contDiff_rimAngle.neg p)
      (fun p _ => rimTurn_neg p)
      (fun p _ => by simpa using rimTurn_neg (g := g) (j := j) (A := -rimAngle) p)
      (M := (holeMiddle j + 2) ^ 2 + 4)
      fun p hp => ⟨rimTurn_of_norm_le j hp, rimTurn_of_norm_le j hp⟩
  refine ⟨Ψ, f, hΨ, hΨ', hbd, ?_⟩
  have hin : ∀ p, f (rimAnnulus g j p) = rimAnnulus g j (Surface.AnnulusTwist.twist 1 p) := by
    intro p
    apply injective_surfacePlace
    have hs : (p.2 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
    obtain ⟨hW, hP, -⟩ := annulusHeight_mem (j' := j.1) hs
    obtain ⟨h1, -, h3⟩ := annulusCircle_mem (g' := g) (j' := j.1) hs (Circle.normSq_coe p.1)
    rw [hf, surfacePlace_rimAnnulus, surfacePlace_rimAnnulus]
    rw [rimTurn_of_disc (show (annulusPlace g j _ _).2.2 ∈ rimWindow j from hW)
      (show Complex.normSq (rimReading j (annulusPlace g j _ _)) ≤ _ by
        rw [annulusPlace, rimReading_rimPlace, normSq_annulusReading hs (Circle.normSq_coe p.1)]
        exact le_rfl)]
    show rimPlace j (discTurn _ (rimPoint j (annulusHeight j p.2))
      (rimAngle (rimParam j (annulusHeight j p.2))) (rimReading j (annulusPlace g j _ _))) _ =
      rimPlace j (annulusReading g j ((p.1 * Circle.exp (2 * Real.pi * 1 *
        Surface.AnnulusTwist.profile p.2) : Circle) : ℂ) p.2) (annulusHeight j p.2)
    rw [annulusPlace, rimReading_rimPlace, hP, rimAngle_annulusParam, annulusReading,
      annulusReading, discTurn]
    show rimPlace j (discMap _ _ (_ * discMap (rimRadiusSq g (annulusHeight j p.2)) _ _)) _ = _
    rw [discMap_discMap_neg h1 h3.le, mul_one, Circle.coe_mul]
    congr 2
    ring
  have hout : ∀ y ∉ range (rimAnnulus g j), f y = y := by
    intro y hy
    apply injective_surfacePlace
    rw [hf]
    set q := surfacePlace g y with hq
    by_cases hK : q.2.2 ∈ rimHeight j '' Icc (4 / 9) (5 / 9)
    swap
    · exact (rimTurn_eventuallyEq_id (fun _ h => rimAngle_int h) hK).self_of_nhds
    obtain ⟨h, hh, hhq⟩ := hK
    refine rimTurn_of_far (Or.inr (lt_of_not_ge fun hv => hy ?_))
    have hW : q.2.2 ∈ rimWindow j :=
      ⟨h, Icc_subset_Ioo (by norm_num) (by norm_num) hh, hhq⟩
    obtain ⟨-, hb⟩ := rimWindow_bounds hW
    have hR := rimRadiusSq_mem (g := g) hb
    have heq : Complex.normSq (rimReading j q) = rimRadiusSq g q.2.2 :=
      le_antisymm hv (not_lt.1 fun hlt => ((notMem_openSolid_iff_disc j (q := q)
        (by linarith [hR.2]) hb).2.2 hlt) (surfacePlace_mem y))
    set s : ℝ := 1 / 3 + 3 * (h - 4 / 9) with hsdef
    have hs : s ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hh.1, hh.2]
    have hz : annulusHeight j s = q.2.2 := by
      rw [annulusHeight, annulusParam, hsdef, ← hhq]
      congr 1
      ring
    have hp := normSq_rimPoint_lt (g := g) hW
    set W := discMap (rimRadiusSq g q.2.2) (rimPoint j q.2.2) (rimReading j q)
    have hWn : Complex.normSq W = rimRadiusSq g q.2.2 :=
      (normSq_discMap_eq_iff hp hv).2 heq
    have hpos : 0 < √(rimRadiusSq g q.2.2) := Real.sqrt_pos.2 (by linarith [hR.1])
    refine ⟨(⟨W / (√(rimRadiusSq g q.2.2) : ℂ), ?_⟩, ⟨s, hs⟩), ?_⟩
    · show _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_def, hWn, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    · apply injective_surfacePlace
      rw [surfacePlace_rimAnnulus, ← hq, annulusPlace, annulusReading]
      simp only
      rw [hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne'),
        discMap_neg_discMap hp hv, rimPlace_rimReading]
  have hclosed : IsClosed (range (rimAnnulus g j)) :=
    (isCompact_range (contMDiff_rimAnnulus j).continuous).isClosed
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∉ range (rimAnnulus g j) := by
    have h8 : ((8 / 5, 0) : ℝ × ℝ) ∈ sheetRegion g := by
      constructor <;> norm_num
      linarith [(rimRadiusSq_mem (g := g) (z := 0)
        (by simpa using Canon.HandlebodyProfile.edge_pos)).2]
    refine ⟨rimSheet g j (8 / 5, 0), ?_⟩
    rintro ⟨p, hp⟩
    have hs : (p.2 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
    have e := congrArg (fun y => Complex.normSq (rimReading j (surfacePlace g y))) hp
    simp only [surfacePlace_rimAnnulus, surfacePlace_rimSheet j h8, annulusPlace,
      rimReading_rimPlace, normSq_annulusReading hs (Circle.normSq_coe p.1)] at e
    have := (rimRadiusSq_mem (g := g)
      (rimWindow_bounds (annulusHeight_mem (j' := j.1) hs).1).2).2
    rw [e] at this
    norm_num [rimReading, sheetPlace, Complex.normSq_mk] at this
  have hpres : (Handlebody.surface g).orientation.Preserves
      (Handlebody.surface g).orientation f := fun y => by
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := (∞ : WithTop ℕ∞)) (by simp) isPreconnected_univ (fun v _ => f.isLocalDiffeomorph v)
      (mem_univ y₀) ?_ (mem_univ y)
    refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hy₀] with v hv
    exact (hout v hv).symm
  refine ⟨⟨f.toHomeomorph, ⟨⟨f.contMDiff, f.symm.contMDiff, hpres⟩, fun y hy => ?_⟩,
    image_empty _⟩, rfl, rimAnnulus g j, _,
    ((contMDiff_rimAnnulus j).continuous.isClosedEmbedding (injective_rimAnnulus j)).isEmbedding,
    contMDiff_rimAnnulus j, preserves_rimAnnulus j, disjoint_empty _, rfl, hin, hout, rfl⟩
  exact absurd hy ((ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 2)
    (M := (Handlebody.surface g).carrier)).symm ▸ notMem_empty y)

end DefectTQFT.HandlebodyModel

end

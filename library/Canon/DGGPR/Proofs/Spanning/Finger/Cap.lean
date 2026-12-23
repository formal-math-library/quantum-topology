/-
The cap of a finger: the identity cylinder with one arch standing on the bottom.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Band
import Canon.DGGPR.Proofs.Spanning.Finger.Site
import Canon.Lemmas.Bordism.CylinderReparam

/-!
# The cap of a finger

Over a site of a decorated surface the cap is the cylinder with the vertical ribbons over the
marked points and one arch, of the colour of the site, standing on the bottom over the two further
marked points of the surface under the finger.

## Main definitions

* `DGGPR.Finger.Site.capGraph`, `DGGPR.Finger.Site.cap`: the graph and the cap.
* `DGGPR.Finger.Site.capWindow`: the window of the cylinder over the plane of the site.

## Main results

* `DGGPR.Finger.Site.isAdmissible_cap`: caps are admissible.
* `DGGPR.Finger.Site.figure_capGraph`: the figure of a cap.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold
open CGP (cylinderPoint planeEuclid tube tubeCentre tubeWidth)

noncomputable section

universe v u

namespace DGGPR.Finger

/-- A cylinder reparametrisation. -/
def reparam : ℝ → ℝ :=
  exists_isCylinderReparam.choose

theorem isCylinderReparam_reparam : IsCylinderReparam reparam :=
  exists_isCylinderReparam.choose_spec

/-- The height in the cylinder of a point of the collar. -/
def capHeight (u : ℝ) : ℝ :=
  (SmoothReparam.diffeomorph reparam isCylinderReparam_reparam.contDiff
    isCylinderReparam_reparam.deriv_pos
    (isCylinderReparam_reparam.strictMono.monotone.tendsto_atTop_atTop fun b =>
      (isCylinderReparam_reparam.surjective b).imp fun _ h => h.ge)
    (isCylinderReparam_reparam.strictMono.monotone.tendsto_atBot_atBot fun b =>
      (isCylinderReparam_reparam.surjective b).imp fun _ h => h.le)).symm (1 - u)

theorem reparam_capHeight (u : ℝ) : reparam (capHeight u) = 1 - u :=
  (SmoothReparam.diffeomorph reparam _ _ _ _).apply_symm_apply (1 - u)

theorem contDiff_capHeight : ContDiff ℝ ∞ capHeight :=
  ((SmoothReparam.diffeomorph reparam _ _ _ _).symm.contMDiff.contDiff).comp
    (contDiff_const.sub contDiff_id)

theorem injective_capHeight : Function.Injective capHeight := fun u v h => by
  have := congrArg reparam h
  rw [reparam_capHeight, reparam_capHeight] at this
  linarith

theorem deriv_capHeight_ne_zero (u : ℝ) : deriv capHeight u ≠ 0 := fun h => by
  have h1 := (isCylinderReparam_reparam.contDiff.differentiable (by simp) _).hasDerivAt.comp u
    (contDiff_capHeight.differentiable (by simp) u).hasDerivAt
  rw [h, mul_zero] at h1
  have h2 : HasDerivAt (reparam ∘ capHeight) (-1) u := by
    rw [show reparam ∘ capHeight = fun v => 1 - v from funext reparam_capHeight]
    simpa using (hasDerivAt_id u).const_sub 1
  simpa using h2.unique h1

theorem capHeight_one : capHeight 1 = 0 :=
  isCylinderReparam_reparam.strictMono.injective (by
    rw [reparam_capHeight, sub_self, isCylinderReparam_reparam.apply_zero])

theorem capHeight_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : capHeight u ∈ Ioo (0 : ℝ) 1 := by
  have hm := isCylinderReparam_reparam.strictMono
  constructor
  · refine hm.lt_iff_lt.1 ?_
    rw [reparam_capHeight, isCylinderReparam_reparam.apply_zero]
    linarith [hu.2]
  · refine hm.lt_iff_lt.1 ?_
    rw [reparam_capHeight, isCylinderReparam_reparam.apply_one]
    linarith [hu.1]

/-- The parameter of the arch in a cap. -/
def legParam (s : ℝ) : ℝ :=
  √(1 / 2) * (2 * s - 1)

theorem hasDerivAt_legParam (s : ℝ) : HasDerivAt legParam (√(1 / 2) * 2) s := by
  unfold legParam
  exact ((((hasDerivAt_id' s).const_mul 2).sub_const 1).const_mul √(1 / 2)).congr_deriv (by ring)

theorem sq_legParam_lt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : legParam s ^ 2 < 1 / 2 := by
  rw [legParam, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [hs.1, hs.2]

theorem arch_height_mem_Ioo {b : ℝ} (hb : b ^ 2 < 1 / 2) : arch b 2 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b), ?_⟩
  rw [arch_apply_two]
  exact (strictMono_rise (by linarith : (1 + b ^ 2) / 2 < 3 / 4)).trans_eq rise_three_quarters

theorem exists_legParam_eq {b : ℝ} (hb : b ^ 2 < 1 / 2) :
    ∃ s ∈ Ioo (0 : ℝ) 1, legParam s = b := by
  have hr : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have habs : |b| < √(1 / 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hb
  obtain ⟨h1, h2⟩ := abs_lt.1 habs
  refine ⟨(b / √(1 / 2) + 1) / 2, ⟨?_, ?_⟩, ?_⟩
  · have : -1 < b / √(1 / 2) := by rwa [lt_div_iff₀ hr, neg_one_mul]
    linarith
  · have : b / √(1 / 2) < 1 := by rwa [div_lt_one hr]
    linarith
  · rw [legParam]
    field_simp
    ring

/-- An arch in a window is framed by the direction across it. -/
theorem linearIndependent_windowArch {c : ℝ × ℝ} {w : ℝ} {h : ℝ → ℝ} (hw : 0 < w)
    (hh : ContDiff ℝ ∞ h) (hd : ∀ u, deriv h u ≠ 0) (s : ℝ) :
    LinearIndependent ℝ ![deriv (fun s => windowMap c w h (arch (legParam s))) s,
      fderiv ℝ (windowMap c w h) (arch (legParam s)) acrossDir] := by
  set L := fderiv ℝ (windowMap c w h) (arch (legParam s)) with hL
  have hd' : deriv (fun s => windowMap c w h (arch (legParam s))) s =
      L ((√(1 / 2) * 2) • deriv arch (legParam s)) :=
    (((contDiff_windowMap hh).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((contDiff_arch.differentiable (by simp) (legParam s)).hasDerivAt).scomp s
        (hasDerivAt_legParam s))).deriv
  rw [hd', LinearIndependent.pair_iff]
  intro x y e
  rw [← map_smul, ← map_smul, ← map_add, smul_smul] at e
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (linearIndependent_arch (legParam s)) _ _
    (injective_fderiv_windowMap hw hh (hd _) (e.trans (map_zero L).symm))
  exact ⟨(mul_eq_zero.1 h1).resolve_right (by positivity), h2⟩

theorem tube_subset_openSquare (n : ℕ) (i : Fin n) : tube n i ⊆ openSquare := by
  rintro q ⟨h1, h2⟩
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h2
  simp only [tubeCentre, tubeWidth] at a1 a2 b1 b2
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have e : (1 : ℝ) / (2 * (n + 1)) = (1 / (n + 1)) / 2 := by field_simp
  have hw : 1 / ((n : ℝ) + 1) ≤ ((i : ℕ) + 1 : ℝ) / (n + 1) := by gcongr; simp
  have hw' : ((i : ℕ) + 1 : ℝ) / (n + 1) + 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [← add_div, div_le_one hn]; linarith
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn]; simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable {C : Type u} {S : DecoratedSurface C}

namespace Site

variable (σ : Site S)

/-- Space, moved into the square at the site. -/
def capMap : E3 → ℝ × ℝ × ℝ :=
  windowMap (tubeCentre σ.count σ.index) σ.radius capHeight

/-- The window of the cylinder over the plane of the site. -/
def capWindow (p : E3) : (BordismB.cylinder S.surface).carrier :=
  cylinderPoint S.surface (capHeight (p 2)) (σ.plane (planePart p))

theorem capMap_mem_tube (p : E3) : ((σ.capMap p).1, (σ.capMap p).2.1) ∈ tube σ.count σ.index := by
  have h : ∀ i : Fin 2, |squash σ.radius (planePart p) i| < σ.radius := fun i =>
    lt_of_le_of_lt (PiLp.norm_apply_le (squash σ.radius (planePart p)) i)
      (mem_ball_zero_iff.1 (squash_mem_ball σ.radius_pos _))
  refine ⟨?_, ?_⟩
  · simpa [capMap, windowMap] using h 0
  · simpa [capMap, windowMap] using h 1

theorem chart_capMap (hne : σ.tubes.nhd.Nonempty) (p : E3) :
    σ.tubes.chart hne (σ.capMap p) = σ.capWindow p := by
  rw [σ.tubes.chart_of_mem hne (σ.capMap_mem_tube p)]
  show cylinderPoint S.surface (capHeight (p 2)) (σ.tubes.disc σ.index _) = _
  refine congrArg (fun a => cylinderPoint S.surface (capHeight (p 2)) (σ.tubes.disc σ.index a)) ?_
  ext i
  fin_cases i <;> simp [capMap, windowMap]

theorem mfderiv_coord (q : ℝ × ℝ) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (σ.tubes.coord σ.index) q v =
      mfderiv (𝓡 2) (𝓡 2) (σ.tubes.disc σ.index)
        (planeEuclid (q - tubeCentre σ.count σ.index)) (planeEuclid v) := by
  have hg : HasFDerivAt (fun q : ℝ × ℝ => planeEuclid (q - tubeCentre σ.count σ.index))
      ((planeEuclid : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
    planeEuclid.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
  refine (congrArg (fun L => L v) (mfderiv_comp q
    ((σ.tubes.contMDiff_disc σ.index).mdifferentiableAt (by simp))
    hg.differentiableAt.mdifferentiableAt)).trans ?_
  rw [mfderiv_eq_fderiv, hg.fderiv]
  rfl

/-- The position in the square of a leg. -/
def legPosition (top : Bool) : ℝ × ℝ :=
  tubeCentre σ.count σ.index + planeEuclid.symm (squash σ.radius (legFoot top))

/-- The framing in the square of a leg. -/
def legFraming (top : Bool) : ℝ × ℝ :=
  planeEuclid.symm (fderiv ℝ (squash σ.radius) (legFoot top) (EuclideanSpace.single 0 1))

theorem planeEuclid_symm_eq (a : E2) : planeEuclid.symm a = (a 0, a 1) :=
  planeEuclid.injective (by ext i; fin_cases i <;> simp)

theorem capMap_leg {top : Bool} {p : E3} (hp : planePart p = legFoot top) :
    σ.capMap p = ((σ.legPosition top).1, (σ.legPosition top).2, capHeight (p 2)) ∧
      fderiv ℝ σ.capMap p acrossDir = ((σ.legFraming top).1, (σ.legFraming top).2, 0) := by
  refine ⟨?_, ?_⟩
  · simp [capMap, windowMap, legPosition, planeEuclid_symm_eq, hp]
  · rw [capMap, fderiv_windowMap contDiff_capHeight, planePart_acrossDir, hp]
    simp [legFraming, planeEuclid_symm_eq, acrossDir]

theorem legPosition_mem_tube (top : Bool) : σ.legPosition top ∈ tube σ.count σ.index := by
  have h := σ.capMap_mem_tube !₂[0, outward top, 1]
  rwa [(σ.capMap_leg (planePart_leg top 1)).1] at h

theorem legFraming_ne_zero (top : Bool) : σ.legFraming top ≠ 0 := fun h => by
  refine one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1
    (injective_fderiv_squash σ.radius_pos (legFoot top) ?_))
  rw [map_zero]
  exact planeEuclid.symm.injective (h.trans (map_zero _).symm)

theorem coord_legPosition (top : Bool) :
    σ.tubes.coord σ.index (σ.legPosition top) = (σ.mark top).pt ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (σ.tubes.coord σ.index) (σ.legPosition top)
        (σ.legFraming top) = (σ.mark top).vec := by
  have e : planeEuclid (σ.legPosition top - tubeCentre σ.count σ.index) =
      squash σ.radius (legFoot top) := by
    rw [legPosition, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨congrArg (σ.tubes.disc σ.index) e, ?_⟩
  rw [σ.mfderiv_coord, e, legFraming, ContinuousLinearEquiv.apply_symm_apply]
  have hc := mfderiv_comp (legFoot top)
    ((σ.tubes.contMDiff_disc σ.index).mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 2) (𝓡 2) (σ.tubes.disc σ.index) (squash σ.radius (legFoot top)))
    ((contDiff_squash σ.radius).contMDiff.mdifferentiableAt (by simp))
  exact ((congrArg (fun L => L (EuclideanSpace.single 0 1 : E2)) hc).trans
    (by rw [mfderiv_eq_fderiv])).symm

/-- The point of the bottom face under a leg. -/
def legEnd (top : Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (σ.legPosition top, σ.legFraming top, σ.spot.colour, !top)

theorem mark_mem_marks {i : Fin σ.count} (hi : i ≠ σ.index) : σ.tubes.mark i ∈ S.marks :=
  (σ.tubes.mark_mem i).resolve_left fun h => hi (σ.tubes.eq_of_disc_eq i σ.index 0 0 (by
    rw [σ.tubes.disc_zero, σ.tubes.disc_zero, h, σ.mark_index]))

theorem legPosition_ne {top : Bool} {i : Fin σ.count} (hi : i ≠ σ.index) :
    tubeCentre σ.count i ≠ σ.legPosition top := fun h =>
  hi (CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube _ i) (h ▸ σ.legPosition_mem_tube top))

theorem legPosition_injective {a b : Bool} (h : σ.legPosition a = σ.legPosition b) : a = b := by
  simp only [legPosition, add_right_inj] at h
  have h' := congrArg (fun v : E2 => v 1) (injective_squash _ (planeEuclid.symm.injective h))
  simp [legFoot] at h'
  cases a <;> cases b <;> first | rfl | (simp [outward] at h'; norm_num at h')

/-- The points under the ribbons of a cap. -/
def capBottom : Boundary C where
  pts := {a | (∃ i, i ≠ σ.index ∧ a = σ.tubes.endPoint i) ∨ ∃ top, a = σ.legEnd top}
  finite := ((finite_range σ.tubes.endPoint).union (finite_range σ.legEnd)).subset fun a => by
    rintro (⟨i, -, rfl⟩ | ⟨top, rfl⟩)
    exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨top, rfl⟩]
  mem_openSquare := by
    rintro _ (⟨i, -, rfl⟩ | ⟨top, rfl⟩)
    exacts [CGP.tubeCentre_mem_openSquare _ i,
      tube_subset_openSquare _ _ (σ.legPosition_mem_tube top)]
  framing_ne_zero := by
    rintro _ (⟨i, -, rfl⟩ | ⟨top, rfl⟩)
    exacts [σ.tubes.frame_ne_zero i, σ.legFraming_ne_zero top]
  position_injective := by
    rintro _ (⟨i, hi, rfl⟩ | ⟨a, rfl⟩) _ (⟨j, hj, rfl⟩ | ⟨b, rfl⟩) h
    · rw [CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube _ i)
        (show tubeCentre σ.count i ∈ tube σ.count j from (show tubeCentre σ.count i = _ from h) ▸
          CGP.tubeCentre_mem_tube _ j)]
    · exact absurd h (σ.legPosition_ne hi)
    · exact absurd h.symm (σ.legPosition_ne hj)
    · rw [σ.legPosition_injective h]

/-- The points over the ribbons of a cap. -/
def capTop : Boundary C where
  pts := {a | ∃ i, i ≠ σ.index ∧ a = σ.tubes.endPoint i}
  finite := σ.capBottom.finite.subset fun _ => Or.inl
  mem_openSquare a ha := σ.capBottom.mem_openSquare a (Or.inl ha)
  framing_ne_zero a ha := σ.capBottom.framing_ne_zero a (Or.inl ha)
  position_injective a ha b hb := σ.capBottom.position_injective a (Or.inl ha) b (Or.inl hb)

/-- The ribbons of a cap. -/
def capCurve (i : Fin σ.count) : ℝ → ℝ × ℝ × ℝ :=
  if i = σ.index then fun s => σ.capMap (arch (legParam s)) else σ.tubes.points.curve i

/-- The framing of the ribbons of a cap. -/
def capFraming (i : Fin σ.count) : ℝ → ℝ × ℝ × ℝ :=
  if i = σ.index then fun s => fderiv ℝ σ.capMap (arch (legParam s)) acrossDir
  else σ.tubes.points.normal i

theorem capCurve_mem_tube (i : Fin σ.count) (s : ℝ) :
    ((σ.capCurve i s).1, (σ.capCurve i s).2.1) ∈ tube σ.count i := by
  unfold capCurve
  split_ifs with h
  · exact h ▸ σ.capMap_mem_tube _
  · exact CGP.tubeCentre_mem_tube _ i

theorem injective_capCurve (i : Fin σ.count) : Function.Injective (σ.capCurve i) := fun s t h => by
  unfold capCurve at h
  split_ifs at h
  · have := injective_arch (injective_windowMap injective_capHeight h)
    simp only [legParam, mul_eq_mul_left_iff] at this
    rcases this with this | this
    · linarith
    · exact absurd this (Real.sqrt_pos.2 (by norm_num)).ne'
  · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h

theorem capCurve_mem_openCube (i : Fin σ.count) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    σ.capCurve i s ∈ openCube := by
  refine ⟨tube_subset_openSquare _ _ (σ.capCurve_mem_tube i s), ?_⟩
  unfold capCurve
  split_ifs with h
  · exact capHeight_mem_Ioo (arch_height_mem_Ioo (sq_legParam_lt hs))
  · exact hs

theorem legParam_level (top : Bool) : legParam (level top) = outward top * √(1 / 2) := by
  cases top <;> simp [legParam, level, outward] <;> ring

theorem arch_legParam_level (top : Bool) : arch (legParam (level top)) = !₂[0, outward top, 1] := by
  have hσ : |outward top| = 1 := by cases top <;> simp [outward]
  have h2 : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hb : (legParam (level top)) ^ 2 = 1 / 2 := by
    rw [legParam_level, mul_pow, sq (outward top), h2, one_mul, Real.sq_sqrt (by norm_num)]
  rw [arch_eq_leg hσ (by rw [legParam_level, ← mul_assoc, h2, one_mul]; positivity)
    (by rw [hb]; norm_num) (by rw [hb]; norm_num), hb,
    show (1 + 1 / 2 : ℝ) / 2 = 3 / 4 by norm_num, rise_three_quarters]

theorem eventually_capMap_leg (top : Bool) :
    ∀ᶠ s in 𝓝 (level top), planePart (arch (legParam s)) = legFoot top := by
  have hσ : |outward top| = 1 := by cases top <;> simp [outward]
  have h2 : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hc : Continuous legParam := by unfold legParam; fun_prop
  have hlim : Tendsto (fun s => (outward top * legParam s)) (𝓝 (level top)) (𝓝 √(1 / 2)) := by
    have h := (by fun_prop : Continuous fun s => outward top * legParam s).tendsto (level top)
    rwa [legParam_level, ← mul_assoc, h2, one_mul] at h
  have hlim2 : Tendsto (fun s => legParam s ^ 2) (𝓝 (level top)) (𝓝 (1 / 2)) := by
    have h := (by fun_prop : Continuous fun s => legParam s ^ 2).tendsto (level top)
    rwa [legParam_level, mul_pow, sq (outward top), h2, one_mul, Real.sq_sqrt (by norm_num)] at h
  filter_upwards [hlim.eventually (eventually_gt_nhds (Real.sqrt_pos.2 (by norm_num))),
    hlim2.eventually (Ioo_mem_nhds (show (2 / 5 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 21 / 25 by norm_num))] with s hs hs2
  rw [arch_eq_leg hσ hs.le hs2.1.le hs2.2.le, planePart_leg]

/-- A leg is a product near the bottom. -/
theorem isProductEnd_leg (top : Bool) :
    IsProductEnd (BordismB.cylinder S.surface).inCollar σ.tubes.nhd
      (σ.tubes.chart (σ.tubes.nhd_nonempty σ.index)) false (σ.legEnd top) (σ.mark top) := by
  obtain ⟨hk1, hk2, hk3⟩ := CGP.collarHeight_bottom
  refine ⟨rfl, rfl, σ.tubes.coord σ.index, _, tube σ.count σ.index, 1, CGP.isOpen_tube _ _,
    σ.legPosition_mem_tube top, one_pos, hk1, hk2, hk3, (σ.coord_legPosition top).1,
    (σ.coord_legPosition top).2, fun q hq u hu => ⟨⟨⟨σ.index, hq⟩, hk2 u hu⟩, ?_⟩⟩
  rw [σ.tubes.chart_of_mem _ (p := (q.1, q.2, collarProfile u)) hq]
  exact (CGP.cylinder_inCollar_eq S.surface hu.1.le _).symm

theorem mdifferentiableAt_capWindow {p : E3} (hp : capHeight (p 2) ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) σ.capWindow p := by
  have h1 : ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : E3 => (capHeight (p 2), σ.plane (planePart p))) p :=
    (contDiff_capHeight.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff.contMDiffAt.prodMk
      ((σ.contMDiff_plane.comp planePart.contDiff.contMDiff).contMDiffAt)
  exact (((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).comp p h1).mdifferentiableAt
      (by simp)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem linearIndependent_capCurve (i : Fin σ.count) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (σ.capCurve i) s, σ.capFraming i s] := by
  unfold capCurve capFraming
  split_ifs with h
  · exact linearIndependent_windowArch σ.radius_pos contDiff_capHeight deriv_capHeight_ne_zero s
  · exact σ.tubes.points.diagram.framing_independent i s hs

/-- The drawing of a cap. -/
def capDiagram : Diagram σ.capBottom σ.capTop where
  graph := strands σ.count fun i => if i = σ.index then true else (σ.tubes.mark i).positive
  colouring := { ribbon := fun i => (σ.tubes.mark i).colour, coupon := fun c => c.elim0 }
  strand := σ.capCurve
  framing := σ.capFraming
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top
    · rcases ha with ⟨i, hi, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨(i, false), strands_isFree _ _ _, by
          simp [capCurve, hi, MovingPoints.curve, MarkTubes.points, MarkTubes.endPoint, level]⟩
      · refine ⟨(σ.index, e), strands_isFree _ _ _, ?_⟩
        simp only [capCurve, if_pos, arch_legParam_level, (σ.capMap_leg (planePart_leg e 1)).1]
        simp [legEnd, capHeight_one, level]
    · obtain ⟨i, hi, rfl⟩ := ha
      exact ⟨(i, true), strands_isFree _ _ _, by
        simp [capCurve, hi, MovingPoints.curve, MarkTubes.points, MarkTubes.endPoint, level]⟩
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun (i : Fin σ.count) => by
    unfold capCurve
    split_ifs
    · exact (contDiff_windowMap contDiff_capHeight).comp
        (contDiff_arch.comp (by unfold legParam; fun_prop))
    · exact σ.tubes.points.contDiff_curve i
  framing_contDiff := fun (i : Fin σ.count) => by
    unfold capFraming
    split_ifs
    · exact (((contDiff_windowMap contDiff_capHeight).fderiv_right (m := ∞) (by simp)).comp
        (contDiff_arch.comp (by unfold legParam; fun_prop))).clm_apply contDiff_const
    · exact σ.tubes.points.contDiff_normal i
  plaque_contDiff := fun c => c.elim0
  framing_independent := σ.linearIndependent_capCurve
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r h => by cases h
  strand_injective := by
    intro (r : Fin σ.count) (r' : Fin σ.count) s s' _ _ h
    obtain rfl := CGP.eq_of_mem_tube (σ.capCurve_mem_tube r s) (h ▸ σ.capCurve_mem_tube r' s')
    exact ⟨rfl, Or.inl (σ.injective_capCurve r h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun (r : Fin σ.count) s hs hfree => by
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact σ.capCurve_mem_openCube r ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    change Fin σ.count at r
    by_cases hr : r = σ.index
    · subst hr
      refine ⟨false, σ.legEnd e, Or.inr ⟨e, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact congrArg MarkedPoint.colour σ.mark_index
      · cases e <;> simp [legEnd, RibbonGraphB.upward, strands]
      · simp only [capCurve, if_pos, arch_legParam_level, (σ.capMap_leg (planePart_leg e 1)).1]
        simp [legEnd, capHeight_one, level]
      · simp only [capFraming, if_pos, arch_legParam_level, (σ.capMap_leg (planePart_leg e 1)).2]
        rfl
      · filter_upwards [nhdsWithin_le_nhds (eventually_capMap_leg e)] with s hs
        simp only [capCurve, capFraming, if_pos, arch_legParam_level, (σ.capMap_leg hs).1,
          (σ.capMap_leg hs).2, (σ.capMap_leg (planePart_leg e 1)).2, legEnd, and_self]
    · refine ⟨e, σ.tubes.endPoint r, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · cases e
        exacts [Or.inl ⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩]
      · cases e <;> cases hp : (σ.tubes.mark r).positive <;>
          simp [MarkTubes.endPoint, RibbonGraphB.upward, strands, hr, hp]
      · simp [capCurve, hr, MovingPoints.curve, MarkTubes.points, MarkTubes.endPoint]
      · simp [capFraming, hr, MovingPoints.normal, MarkTubes.points, MarkTubes.endPoint]
      · simp [capCurve, capFraming, hr, MovingPoints.curve, MovingPoints.normal, MarkTubes.points,
          MarkTubes.endPoint]

/-- The graph of a cap. -/
def capGraph : CobordismGraph (S := σ.surface) (S' := S) (BordismB.cylinder S.surface) where
  bottom := σ.capBottom
  top := σ.capTop
  diagram := σ.capDiagram
  nhd := σ.tubes.nhd
  chart := σ.tubes.chart
  isOpen_nhd := σ.tubes.graph.isOpen_nhd
  support_subset_nhd := by
    rintro p ⟨hp | hp, hcube⟩
    · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
      exact ⟨⟨i, σ.capCurve_mem_tube i s⟩, hcube.2⟩
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  contMDiffOn_chart := σ.tubes.graph.contMDiffOn_chart
  injOn_chart := σ.tubes.graph.injOn_chart
  preservesAt_chart := σ.tubes.graph.preservesAt_chart
  bottom_end := by
    rintro _ (⟨i, hi, rfl⟩ | ⟨top, rfl⟩)
    · exact ⟨σ.tubes.mark i, σ.mem_marks_surface.2 (Or.inr (σ.mark_mem_marks hi)), _,
        σ.tubes.isProductEnd_bottom i⟩
    · exact ⟨σ.mark top, σ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩), _, σ.isProductEnd_leg top⟩
  marks_bottom p hp := by
    rcases σ.mem_marks_surface.1 hp with ⟨top, rfl⟩ | hp
    · exact ⟨_, Or.inr ⟨top, rfl⟩, _, σ.isProductEnd_leg top⟩
    · obtain ⟨i, rfl⟩ := σ.tubes.exists_mark p (mem_insert_of_mem _ hp)
      exact ⟨_, Or.inl ⟨i, fun h => σ.notMem ⟨_, hp, by rw [h, σ.mark_index]⟩, rfl⟩, _,
        σ.tubes.isProductEnd_bottom i⟩
  top_end := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨σ.tubes.mark i, σ.mark_mem_marks hi, _, σ.tubes.isProductEnd_top i⟩
  marks_top p hp := by
    obtain ⟨i, rfl⟩ := σ.tubes.exists_mark p (mem_insert_of_mem _ hp)
    exact ⟨_, ⟨i, fun h => σ.notMem ⟨_, hp, by rw [h, σ.mark_index]⟩, rfl⟩, _,
      σ.tubes.isProductEnd_top i⟩

/-- The cap of a finger. -/
def cap : DecoratedCobordism σ.surface S :=
  ⟨BordismB.cylinder S.surface, σ.capGraph, 0⟩

/-- **Caps are admissible.** -/
theorem isAdmissible_cap : σ.cap.IsAdmissible := fun x hx =>
  absurd hx (CGP.not_disjoint_connectedComponent_inEnd
    (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (fun y => S.surface.orientation.preservesAt_id y)
    x)

/-- A cap has no coupon. -/
theorem figure_capGraph_snd : σ.capGraph.figure.2 = ∅ :=
  eq_empty_iff_forall_notMem.2 fun z hz => by
    obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (σ.capGraph.mem_figure_snd_iff z).1 hz
    exact c.elim0

/-- **The figure of a cap**: the vertical ribbons and the band along the arch. -/
theorem figure_capGraph :
    σ.capGraph.figure.1 =
      ribbonsOver (fun q => cylinderPoint S.surface q.1 q.2) S.marks (Ioo 0 1) ∪
        archBand σ.capWindow σ.spot.colour {b | b ^ 2 < 1 / 2} := by
  have hne : σ.tubes.nhd.Nonempty := σ.tubes.nhd_nonempty σ.index
  have hpts : ∀ s, {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (σ.capCurve σ.index s,
      (a * outward true) • deriv (σ.capCurve σ.index) s,
      b • σ.capFraming σ.index s + c • deriv (σ.capCurve σ.index) s, σ.spot.colour)} =
      cubeBand σ.capMap σ.spot.colour {legParam s} := fun s =>
    strandPoints_eq_cubeBand σ.spot.colour
      ((contDiff_windowMap contDiff_capHeight).differentiable (by simp) _) (hasDerivAt_legParam s)
      (by simp [outward])
      (by simp only [capCurve, if_pos]; rfl) (by simp [capFraming])
  have hpush : ∀ s ∈ Ioo (0 : ℝ) 1,
      pushPoint (σ.tubes.chart hne) '' cubeBand σ.capMap σ.spot.colour {legParam s} =
        archBand σ.capWindow σ.spot.colour {legParam s} := fun s hs => by
    refine image_pushPoint_cubeBand _ (fun b _ =>
      (contDiff_windowMap contDiff_capHeight).differentiable (by simp) _) (fun b hb => ?_)
      fun b _ => Eventually.of_forall (σ.chart_capMap hne)
    rw [mem_singleton_iff] at hb
    subst hb
    exact (σ.tubes.contMDiffAt_chart hne ⟨⟨σ.index, σ.capMap_mem_tube _⟩,
      capHeight_mem_Ioo (arch_height_mem_Ioo (sq_legParam_lt hs))⟩).mdifferentiableAt (by simp)
  have hcol : ∀ i : Fin σ.count,
      σ.capGraph.diagram.colouring.ribbon i = (σ.tubes.mark i).colour := fun _ => rfl
  have hcolI : (σ.tubes.mark σ.index).colour = σ.spot.colour :=
    congrArg MarkedPoint.colour σ.mark_index
  have hdir : ∀ i : Fin σ.count, σ.capGraph.diagram.graph.dir i =
      if i = σ.index then true else (σ.tubes.mark i).positive := fun _ => rfl
  ext z
  rw [σ.capGraph.mem_figure_fst_iff]
  constructor
  · rintro ⟨h, w, ⟨(r : Fin σ.count), s, hs, a, ha, b, hb, c, rfl⟩, hcube, rfl⟩
    change σ.capCurve r s ∈ openCube at hcube
    rw [hdir, hcol]
    show pushPoint _ (σ.capCurve r s, _ • deriv (σ.capCurve r) s,
      b • σ.capFraming r s + c • deriv (σ.capCurve r) s, _) ∈ _
    by_cases hr : r = σ.index
    · subst hr
      rw [if_pos rfl, hcolI]
      have hs' : s ∈ Ioo (0 : ℝ) 1 := by
        have h2 : capHeight (arch (legParam s) 2) ∈ Ioo (0 : ℝ) 1 := by
          have h := hcube.2
          rwa [show σ.capCurve σ.index s = σ.capMap (arch (legParam s)) by simp [capCurve]] at h
        have hend : ∀ top, s ≠ level top := fun top e => by
          rw [e, arch_legParam_level] at h2
          simp [capHeight_one] at h2
        exact ⟨hs.1.lt_of_ne' (hend false), hs.2.lt_of_ne (hend true)⟩
      refine Or.inr ?_
      obtain ⟨b', hb', r'⟩ := (hpush s hs').le
        (mem_image_of_mem _ ((hpts s).le ⟨a, ha, b, hb, c, rfl⟩))
      rw [mem_singleton_iff] at hb'
      subst hb'
      exact ⟨_, sq_legParam_lt hs', r'⟩
    · refine Or.inl ?_
      rw [show σ.capCurve r = σ.tubes.points.curve r from if_neg hr] at hcube ⊢
      rw [show σ.capFraming r = σ.tubes.points.normal r from if_neg hr, if_neg hr,
        mem_ribbonsOver_iff]
      refine ⟨σ.tubes.mark r, σ.mark_mem_marks hr, s, hcube.2, ?_⟩
      exact (σ.tubes.image_strand h r hcube.2).le
        ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩, rfl⟩
  · rintro (hz | hz)
    · obtain ⟨p, hp, t, ht, hz⟩ := mem_ribbonsOver_iff.1 hz
      obtain ⟨i, rfl⟩ := σ.tubes.exists_mark p (mem_insert_of_mem _ hp)
      have hi : i ≠ σ.index := fun h => σ.notMem ⟨_, hp, by rw [h, σ.mark_index]⟩
      obtain ⟨w, ⟨hw, hw1⟩, rfl⟩ := (σ.tubes.image_strand hne i ht).ge hz
      obtain ⟨(j : Fin σ.count), s, hs, a, ha, b, hb, c, rfl⟩ := hw
      obtain ⟨rfl, -⟩ := σ.tubes.points.diagram.strand_injective j i s t hs
        (Ioo_subset_Icc_self ht) hw1
      refine ⟨hne, _, ⟨j, s, hs, a, ha, b, hb, c, ?_⟩,
        hw1 ▸ ⟨CGP.tubeCentre_mem_openSquare _ j, ht⟩, rfl⟩
      rw [hdir, hcol, if_neg hi]
      show _ = (σ.capCurve j s, _ • deriv (σ.capCurve j) s,
        b • σ.capFraming j s + c • deriv (σ.capCurve j) s, _)
      rw [show σ.capCurve j = σ.tubes.points.curve j from if_neg hi,
        show σ.capFraming j = σ.tubes.points.normal j from if_neg hi]
      rfl
    · obtain ⟨b, hb, hz⟩ := hz
      obtain ⟨s, hs, rfl⟩ := exists_legParam_eq (show b ^ 2 < 1 / 2 from hb)
      obtain ⟨w, hw, rfl⟩ := (hpush s hs).ge ⟨_, rfl, hz⟩
      obtain ⟨a, ha, b', hb', c, rfl⟩ := (hpts s).ge hw
      refine ⟨hne, _, ⟨σ.index, s, Ioo_subset_Icc_self hs, a, ha, b', hb', c, ?_⟩,
        σ.capCurve_mem_openCube σ.index hs, rfl⟩
      rw [hdir, hcol, if_pos rfl, hcolI]
      rfl

end Site

end DGGPR.Finger

end

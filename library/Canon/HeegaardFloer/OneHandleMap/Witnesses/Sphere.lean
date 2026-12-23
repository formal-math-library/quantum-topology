/-
The sum of the diagram of genus zero of the three-sphere with `S¹ × S²`.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation.Sanity
import Canon.HeegaardFloer.AbsoluteGrading.Sanity
import Canon.HeegaardFloer.OneHandleMap
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SphereNeck
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroPaths
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.HeegaardFloer.OneHandle.NeckContinuation
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace
import Canon.Lemmas.FurtherNotions.SignedEdges.GenericConstant
import Canon.Models.FurtherNotions.PlusHomology.StrongAdmissibility
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle
import Canon.Models.StatementNotions.SignedTriangleMap.BigonPair

/-!
# The one-handle on the three-sphere

The diagram of genus zero of the three-sphere, summed with the diagram of `S¹ × S²`, is the diagram
of genus one of `S² × S¹` with two crossings.

## Main definitions

* `FloerAnalysis.OneHandleSphere.stretchedSum`: the stretched sum.
-/

open scoped Manifold ContDiff Polynomial
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.OneHandleSphere

open SphereCircleFinger (half half_mul_half)
open StabilisationExample (base baseSphere basePath torusCoordinate newLower)
open FloerTheory.SphereCircleVertex (based)
open StabilisationTests (datum eighth)
open FurtherTheory.OrientationSystems.SphereCircle (source theta isMaslovIndex_bigon
  eq_source_or_eq_target)
open FurtherTheory.OrientationSystems.SphereCircle renaming target → finish
open SphereCircleFinger renaming inclusion_torusBasepoint_mem → hw

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-! ### The shift of the torus -/

/-- The shift of the torus by half a turn in both angles. -/
def shiftHomeomorph : AngleTorus ≃ₜ AngleTorus :=
  (Homeomorph.mulRight half).prodCongr (Homeomorph.mulRight half)

theorem shiftHomeomorph_apply (q : AngleTorus) :
    shiftHomeomorph q = AngleTorus.mk (q.1 * half) (q.2 * half) := rfl

theorem shiftHomeomorph_shiftHomeomorph (q : AngleTorus) :
    shiftHomeomorph (shiftHomeomorph q) = q := by
  refine Prod.ext ?_ ?_ <;>
  · show _ * half * half = _
    rw [mul_assoc, half_mul_half, mul_one]

/-- The shift is holomorphic. -/
theorem contMDiff_shiftHomeomorph : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω shiftHomeomorph := by
  intro p
  refine contMDiffAt_iff.2 ⟨shiftHomeomorph.continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ]
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  have hp := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds hp] with z hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : z.re ∈ Ioo (-Real.pi) Real.pi ∧ z.im ∈ Ioo (-Real.pi) Real.pi := hz
  change AngleTorus.chart (shiftHomeomorph p) (shiftHomeomorph ((AngleTorus.chart p).symm z)) = z
  rw [AngleTorus.chart_symm_apply, shiftHomeomorph_apply, shiftHomeomorph_apply,
    AngleTorus.chart_apply]
  simp only [AngleTorus.mk, mul_right_comm _ _ half]
  rw [AngleTorus.angleChart_mul_exp _ (by linarith) (by linarith),
    AngleTorus.angleChart_mul_exp _ (by linarith) (by linarith), Complex.re_add_im]

/-- The shift as a biholomorphism. -/
def shift : AngleTorus ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus where
  toFun := shiftHomeomorph
  invFun := shiftHomeomorph
  left_inv := shiftHomeomorph_shiftHomeomorph
  right_inv := shiftHomeomorph_shiftHomeomorph
  contMDiff_toFun := contMDiff_shiftHomeomorph.of_le le_top
  contMDiff_invFun := contMDiff_shiftHomeomorph.of_le le_top

/-! ### The stretched sum -/

/-- The diagram of `S² × S¹` with two crossings. -/
abbrev target : AnalyticDiagram based.orientation :=
  SphereCircleFinger.diagram SphereCircleFinger.inclusion_torusBasepoint_mem

/-- The complex structure as a path on it. -/
abbrev targetPath : target.StructurePath := complexStructurePath target.SymProduct

/-- The upper circle before the shift. -/
def translate : Set AngleTorus := shift '' range (target.upper (0 : Fin 1))

/-- A point of the translate has its second angle at distance at most one from `π`. -/
theorem exists_of_mem_translate {q : AngleTorus} (h : q ∈ translate) :
    ∃ t ∈ Icc (-1 : ℝ) 1, q.2 = Circle.exp (Real.pi + t) := by
  obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := h
  refine ⟨((u * half : Circle) : ℂ).im, SineBigon.im_circle_mem _, ?_⟩
  show Circle.exp (1 * ((u * half : Circle) : ℂ).im) * half = _
  rw [one_mul, add_comm, Circle.exp_add]

theorem disjoint_translate :
    Disjoint (torusCoordinate.symm '' closedBall 0 1) translate := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  obtain ⟨t, ht, e⟩ := exists_of_mem_translate h
  rw [StabilisationExample.torusCoordinate_symm] at e
  have hz' := abs_le.1 ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  have hπ := Real.pi_gt_three
  have := SphereCircleFinger.eq_of_exp_eq (x := z.im) (y := Real.pi + t) e
    (abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  linarith [ht.1, hz'.2]

/-- The shift carries the lower circle of the torus to that of the diagram. -/
theorem image_newLower : shift '' range newLower = range (target.lower (0 : Fin 1)) := by
  ext q
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, Prod.ext rfl half_mul_half.symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, Prod.ext rfl half_mul_half⟩

theorem image_translate : shift '' translate = range (target.upper (0 : Fin 1)) := by
  rw [translate, image_image]
  exact (image_congr fun q _ => shiftHomeomorph_shiftHomeomorph q).trans (image_id _)

/-- The circles of the neck. -/
theorem curves_eq (η : Ioo (0 : ℝ) (1 / 4)) (i : Fin 1) :
    datum.lowerCurves η i = shift '' range (target.lower i) ∧
      (Fin.cons (datum.newPart η '' translate) fun k : Fin base.genus =>
        datum.oldPart η '' range (base.upper k) : Fin 1 → Set AngleTorus) i =
          shift '' range (target.upper i) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  constructor
  · have h : shift '' (shift '' range newLower) = range newLower := (image_image _ _ _).trans
      ((image_congr fun q _ => shiftHomeomorph_shiftHomeomorph q).trans (image_id _))
    exact (image_id _).trans (h.symm.trans (congrArg (shift '' ·) image_newLower))
  · exact image_id _

/-- With no old point, adding a point gives that point. -/
theorem eq_mk_of_addsPoint {S : Type*} [TopologicalSpace S] {e : base.Surface → S} {θ : S}
    {x : SymmetricProductSpace base.Surface (base.genus + 1 - 1)} {x' : SymmetricProductSpace S 1}
    (h : AddsPoint e θ x x') : x' = SymmetricProductSpace.mk fun _ => θ := by
  have : IsEmpty (Fin (base.genus + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine SymmetricProductSpace.ext (h.trans ?_)
  rw [SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk]
  simp [show base.genus = 0 from rfl]

/-- **The neck is long**: the discs of the two bigons are cut out transversally. -/
theorem hasRegularLowDiscs (η : Ioo (0 : ℝ) (1 / 4)) (s : baseSphere.SpinClass) :
    HasRegularLowDiscs (datum.lowerCurves η)
      (Fin.cons (datum.newPart η '' translate) fun k : Fin base.genus =>
        datum.oldPart η '' range (base.upper k))
      {x' | ∃ x ∈ base.spinGenerators s, ∃ θ ∈ range datum.lowerCircle ∩ translate,
        AddsPoint (datum.oldPart η) (datum.newPart η θ) x.1 x'} (datum.path η) := by
  have hgen := StatementNotions.SphereCircle.complexPath_mem_genericPaths
  refine FurtherTheory.FloerNaturality.hasRegularLowDiscs_of_intertwinesPaths
    (S := AngleTorus) (S' := AngleTorus) (n := 1) (n' := 1) rfl (h := shift.toHomeomorph)
    (shift.mdifferentiable (by simp)) (shift.symm.mdifferentiable (by simp))
    (FurtherTheory.FloerNaturality.Placement.intertwinesPaths_of_eq_smul_I rfl shift
      (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
    (J := targetPath) hgen.1.1 (a := range ∘ target.lower) (b := range ∘ target.upper)
    (π := Equiv.refl _) (ρ := Equiv.refl _) (fun i => (curves_eq η i).1)
    (fun i => (curves_eq η i).2)
    (G := torus (range ∘ target.lower) ∩ torus (range ∘ target.upper)) ?_
    fun x hx y hy φ _ _ _ => hgen.2.2 ⟨x, hx⟩ ⟨y, hy⟩ φ
  rintro x' ⟨x, -, θ, ⟨h1, h2⟩, hx⟩
  obtain rfl := eq_mk_of_addsPoint hx
  refine ⟨SymmetricProductSpace.mk fun _ => shift θ,
    ⟨⟨_, fun i => ?_, rfl⟩, ⟨_, fun i => ?_, rfl⟩⟩, _, Equiv.refl _, rfl,
    congrArg SymmetricProductSpace.mk (funext fun _ => shiftHomeomorph_shiftHomeomorph θ)⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact image_newLower.le (mem_image_of_mem _ h1)
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact image_translate.le (mem_image_of_mem _ h2)

/-- The circles of the diagram of `S² × S¹` are the meridian and the sine wave over it. -/
theorem curves_target :
    (range ∘ target.lower : Fin 1 → Set AngleTorus) = range ∘ TorusSlopes.flat ∧
      (range ∘ target.upper : Fin 1 → Set AngleTorus) = range ∘ SineBigon.wave 1 :=
  FloerTheory.SphereCircleVertex.circles_eq

/-- The upper common point `θ⁺`, from which the bigons leave. -/
abbrev top : AngleTorus := AngleTorus.mk (Circle.exp 0) 1

/-- The lower common point `θ⁻`, at which they arrive. -/
abbrev bottom : AngleTorus := AngleTorus.mk half 1

theorem top_ne_bottom : top ≠ bottom := fun h => by
  have := SphereCircleFinger.eq_of_exp_eq (congrArg Prod.fst h) (by
    rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
  exact Real.pi_pos.ne this

/-- The two circles have these two common points. -/
theorem pair_eq : ({top, bottom} : Set AngleTorus) =
    range (target.lower (0 : Fin 1)) ∩ range (target.upper (0 : Fin 1)) := by
  ext p
  have hp : p ∈ range (target.lower (0 : Fin 1)) ∩ range (target.upper (0 : Fin 1)) ↔
      (SineBigon.single p ∈ torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ SineBigon.wave 1)) := by
    rw [← curves_target.1, ← curves_target.2]
    constructor
    · intro h
      exact ⟨⟨fun _ => p, fun i => Subsingleton.elim (0 : Fin 1) i ▸ h.1, rfl⟩,
        ⟨fun _ => p, fun i => Subsingleton.elim (0 : Fin 1) i ▸ h.2, rfl⟩⟩
    · rintro ⟨⟨q, hq, e⟩, r, hr, e'⟩
      exact ⟨congrFun (TorusModel.mk_injective e) 0 ▸ hq 0,
        congrFun (TorusModel.mk_injective e') 0 ▸ hr 0⟩
  refine Iff.trans ?_ hp.symm
  constructor
  · rintro (rfl | rfl)
    exacts [SineBigon.upperGen.2, SineBigon.lowerGen.2]
  · intro h
    refine (SineBigon.eq_upperGen_or_eq_lowerGen ⟨_, h⟩).imp (fun e => ?_) fun e => ?_ <;>
      exact congrFun (TorusModel.mk_injective (congrArg Subtype.val e)) 0

/-- The diagram of genus zero has no circles. -/
theorem notMem_circlePoints (x : base.Surface) : x ∉ circlePoints base := by
  rintro (h | h) <;> obtain ⟨i, -⟩ := mem_iUnion.1 h <;> exact i.elim0

/-- The old surface goes to the points off the circles and the upper bigon. -/
theorem annulus_mem {x : base.Surface} (hx : x ∈ OneHandleAnnulus.annulus.source) :
    OneHandleAnnulus.annulus x ∈ offCurves (range ∘ target.lower) (range ∘ target.upper) ∧
      OneHandleAnnulus.annulus x ∉ FloerTheory.SphereCircleVertex.upperRegion := by
  have hm := OneHandleAnnulus.annulus.map_source hx
  obtain ⟨-, -, -, ⟨-, -, K, -, -, -, -, -, hK, -, ht⟩, -⟩ :=
    AbsoluteGradingSanity.isOneHandleSum_sphere
  refine ⟨fun h => (ht.le hm) (hK ?_), fun h => hm ?_⟩
  · refine h.imp (fun h => ?_) fun h => ?_ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h <;>
      exact Subsingleton.elim (α := Fin 1) i 0 ▸ hi
  · generalize OneHandleAnnulus.annulus x = q at h
    have e : q = AngleTorus.mk q.1 (Circle.exp (Complex.arg q.2)) :=
      Prod.ext rfl (Circle.exp_arg q.2).symm
    rw [e]
    exact OneHandleAnnulus.mk_exp_mem_band _
      ⟨by linarith [h.1], h.2.le.trans (SineBigon.im_circle_mem _).2⟩

/-- So the basepoint is off the circles and the upper bigon. -/
theorem basepoint_mem :
    target.basepoint ∈ offCurves (range ∘ target.lower) (range ∘ target.upper) ∧
      target.basepoint ∉ FloerTheory.SphereCircleVertex.upperRegion := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := AbsoluteGradingSanity.isOneHandleSum_sphere
  exact h2 ▸ annulus_mem h1

/-- **The stretched sum** of the diagram of genus zero with `S¹ × S²`. -/
def stretchedSum {R : baseSphere.carrier → based.carrier → Prop}
    (hb : R baseSphere.basepoint based.basepoint)
    (hR : ∀ y y', R y y' → (y' ∈ target.lowerBody ↔ y ∈ base.lowerBody) ∧
      (y' ∈ target.upperBody ↔ y ∈ base.upperBody)) (s : baseSphere.SpinClass) :
    OneHandleSum R s base basePath target targetPath where
  oldMap := OneHandleAnnulus.annulus
  lowerIndex := (0 : Fin 1)
  upperIndex := (0 : Fin 1)
  isSum := AbsoluteGradingSanity.isOneHandleSum_sphere
  isPlaced := by
    rintro _ (rfl | h)
    · have h : target.inclusion (OneHandleAnnulus.annulus base.basepoint) = based.basepoint :=
        (congrArg target.inclusion OneHandleAnnulus.annulus_zero).trans
          SphereCircleFinger.inclusion_torusBasepoint
      exact h.symm ▸ hb
    · exact absurd h (notMem_circlePoints _)
  bodies_iff := hR
  neck := datum
  translate := translate
  disjoint_translate := disjoint_translate
  parameter := eighth
  placing := shift.toHomeomorph
  holomorphic := ⟨shift.mdifferentiable (by simp), shift.symm.mdifferentiable (by simp),
    FurtherTheory.FloerNaturality.Placement.intertwinesPaths_of_eq_smul_I rfl shift
      (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  placing_eq := by
    rintro _ (rfl | h)
    · refine Eq.trans ?_ OneHandleAnnulus.annulus_zero.symm
      refine (congrArg shift (StabilisationExample.oldMap_coe eighth.2.1 0)).trans ?_
      rw [mul_zero, StabilisationExample.torusCoordinate_symm]
      exact Prod.ext (show Circle.exp (0 : ℂ).re * half = half by simp)
        (show Circle.exp (0 : ℂ).im * half = half by simp)
    · exact absurd h (notMem_circlePoints _)
  circles_eq := ⟨image_newLower.symm, image_translate.symm⟩
  isLong η _ := hasRegularLowDiscs η s
  top := top
  bottom := bottom
  inter_eq := ⟨top_ne_bottom, pair_eq⟩
  exists_class x x₁ x₂ h₁ h₂ := by
    obtain rfl : x₁ = source hw := Subtype.ext (eq_mk_of_addsPoint h₁)
    obtain rfl : x₂ = finish hw := Subtype.ext (eq_mk_of_addsPoint h₂)
    refine ⟨theta hw true, (isMaslovIndex_bigon curves_target.1 curves_target.2 true 1).2 rfl,
      fun p hp => ?_⟩
    obtain ⟨hoff, hu⟩ := annulus_mem hp.1
    exact (StatementNotions.hasClassMultiplicity_bigon_iff curves_target.1 curves_target.2 hoff
      true 0).2 (indicator_of_notMem hu _).symm

/-! ### The vertices -/

/-- A generic path has the identity as a continuation map to itself. -/
theorem isContinuationEdgeMap_id {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
    {J : D.StructurePath} (hJ : J ∈ GenericPaths D) (f : Flavour) (s : X.SpinClass) :
    IsContinuationEdgeMap D f s J J LinearMap.id := by
  obtain ⟨U, ⟨⟨W, -, rfl⟩, -⟩, hU⟩ := hJ.2.1
  exact FloerTheory.ContinuationTests.isContinuationMap_id hJ.1.1
    (fun r hr => ⟨(hU r hr).1, mem_univ _⟩) (FurtherNotions.SignedEdges.isRegularStripFamily_const hJ)
    (FurtherNotions.SignedEdges.constantInIndexZero_of_mem_genericPaths hJ) f s

/-- The vertex of genus zero of the three-sphere. -/
def startVertex (f : Flavour) (t : baseSphere.SpinClass) : FloerVertex baseSphere f t where
  diagram := base
  path := basePath
  inclusion_basepoint := rfl
  isAdmissible := haveI : PreconnectedSpace base.Surface :=
      inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
    SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl f t
  mem_generic := (GenericPaths.eq_of_genus_eq_zero base rfl).ge
    StabilisationExample.isNearlySymmetric_baseInterp

/-- The structure of the two crossings. -/
theorem exists_spinClass : ∃ s : based.SpinClass,
    target.spinGenerators s = univ ∧ ∀ f, target.IsAdmissibleFor f s := by
  obtain ⟨s, hs, hi⟩ := FurtherNotions.PlusHomology.exists_isAdmissibleFor_infinity hw
  exact ⟨s, hs, fun f => ⟨fun _ => hi.1 (mem_univ _), fun _ =>
    (FloerTheory.SphereCircleVertex.isAdmissibleFor_hat s).2 (by
      change ¬ ((-1 : ℤ) = 0)
      norm_num)⟩⟩

/-- The structure of the two crossings. -/
def crossingClass : based.SpinClass := exists_spinClass.choose

/-- The vertex of genus one of `S² × S¹`. -/
def endVertex (f : Flavour) : FloerVertex based f crossingClass where
  diagram := target
  path := targetPath
  inclusion_basepoint := SphereCircleFinger.inclusion_torusBasepoint
  isAdmissible := exists_spinClass.choose_spec.2 f
  mem_generic := StatementNotions.SphereCircle.complexPath_mem_genericPaths

/-! ### The cobordism -/

open OneHandleTrace (IsPlace)

/-- The basepoints have one place. -/
theorem isPlace_basepoint :
    IsPlace (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)) SphereCircleFinger.outerPoint := by
  rw [IsPlace, SphereDiagram.coe_embed_coe, Manifold3.SphereCircle.coe_equator_fst]
  refine ⟨by simp [SphereDiagram.planeVec], ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [SphereDiagram.planeVec]
  · simp [SphereDiagram.planeVec, Manifold3.SphereCircle.equator_snd]

/-- Points of one place lie in the same bodies. -/
theorem mem_bodies_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {y' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle} (h : IsPlace y y') :
    (y' ∈ Manifold3.SphereCircle.lower ↔ y ∈ Manifold3.UnknotDiagram.lower) ∧
      (y' ∈ Manifold3.SphereCircle.upper ↔ y ∈ Manifold3.UnknotDiagram.upper) := by
  obtain ⟨h1, h2, -⟩ := h
  have h3 : 0 < √(1 - y.1 3 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h4 : √(1 - y.1 3 ^ 2) * y'.1.1 2 = -y.1 1 := congrArg (fun v => v 2) h2
  rw [Manifold3.UnknotDiagram.mem_lower_iff, Manifold3.UnknotDiagram.mem_upper_iff]
  constructor
  · show y'.1.1 2 ≤ 0 ↔ _
    constructor <;> intro h <;> nlinarith
  · show 0 ≤ y'.1.1 2 ↔ _
    constructor <;> intro h <;> nlinarith

/-! ### The maps -/

open FloerTheory.StabilisationValue (singleClass levelCount_base apply_single)

/-- The two bigons cancel: the diagram of `S² × S¹` has no differential. -/
theorem levelCount_target (x y : target.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ target.lower) (range ∘ target.upper)
      target.basepoint targetPath x.1 y.1 n = 0 := by
  obtain ⟨w, hw, hwu⟩ := FloerTheory.SphereCircleVertex.exists_mem_regions.1
  obtain ⟨O, hO⟩ := StatementNotions.exists_isBigonPair_wave curves_target.1 curves_target.2
    (z := target.basepoint) (w := w) basepoint_mem.1 basepoint_mem.2
    FloerTheory.SphereCircleVertex.torusBasepoint_notMem.2
    (by rw [curves_target.1, curves_target.2]; exact hw) hwu
  exact hO.levelCount_eq_zero x.2 y.2 n

instance finite_generator : Finite target.Generator :=
  Set.finite_univ_iff.1 ((Set.toFinite {source hw, finish hw}).subset fun x _ =>
    eq_source_or_eq_target hw x)

/-- The crossing `θ⁺` as a generator of the structure. -/
def topGenerator : target.spinGenerators crossingClass :=
  ⟨source hw, exists_spinClass.choose_spec.1.ge (mem_univ _)⟩

/-- The crossing `θ⁻` as a generator of the structure. -/
def bottomGenerator : target.spinGenerators crossingClass :=
  ⟨finish hw, exists_spinClass.choose_spec.1.ge (mem_univ _)⟩

theorem coe_topGenerator : (topGenerator.1.1 : SymmetricProductSpace AngleTorus 1) =
    SymmetricProductSpace.mk fun _ => top := rfl

theorem coe_bottomGenerator : (bottomGenerator.1.1 : SymmetricProductSpace AngleTorus 1) =
    SymmetricProductSpace.mk fun _ => bottom := rfl

/-- A class of index one off the basepoint leads from `θ⁺` to `θ⁻`. -/
theorem exists_class_basepoint :
    ∃ φ : WhitneyClass (torus (range ∘ target.lower)) (torus (range ∘ target.upper))
      (topGenerator.1 : target.SymProduct) bottomGenerator.1,
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ target.lower) (range ∘ target.upper)
        φ 1 ∧
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ target.lower) (range ∘ target.upper)
        target.basepoint φ 0 :=
  ⟨theta hw true, (isMaslovIndex_bigon curves_target.1 curves_target.2 true 1).2 rfl,
    (StatementNotions.hasClassMultiplicity_bigon_iff curves_target.1 curves_target.2 basepoint_mem.1
      true 0).2 (indicator_of_notMem basepoint_mem.2 _).symm⟩

/-- The class of `[x, j]` at the vertex of the three-sphere. -/
def startClass (f : Flavour) (t : baseSphere.SpinClass) (x : base.spinGenerators t)
    (j : f.levels) : (startVertex f t).floerGroup :=
  singleClass (fun a b => levelCount_base basePath a.1 b.1) x j

/-- The class of `[x, j]` at the vertex of `S² × S¹`. -/
def endClass (f : Flavour) (x : target.spinGenerators crossingClass) (j : f.levels) :
    (endVertex f).floerGroup :=
  singleClass (fun a b => levelCount_target a.1 b.1) x j

/-- Adding a point to the empty tuple. -/
theorem addsPoint_iff {S : Type*} [TopologicalSpace S] {e : base.Surface → S} {θ : S}
    {x : SymmetricProductSpace base.Surface (base.genus + 1 - 1)} {x' : SymmetricProductSpace S 1} :
    AddsPoint e θ x x' ↔ x' = SymmetricProductSpace.mk fun _ => θ := by
  refine ⟨eq_mk_of_addsPoint, ?_⟩
  rintro rfl
  have : IsEmpty (Fin (base.genus + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  show SymmetricProductSpace.points _ = _
  rw [SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk]
  simp [show base.genus = 0 from rfl]

/-- The upper point alone is added to give the generator `θ⁺`. -/
theorem addsPoint_top_iff {t : baseSphere.SpinClass} (x : base.spinGenerators t)
    (y : target.spinGenerators crossingClass) :
    AddsPoint OneHandleAnnulus.annulus top x.1.1 y.1.1 ↔ y = topGenerator :=
  addsPoint_iff.trans ⟨fun h => Subtype.ext (Subtype.ext (h.trans coe_topGenerator.symm)),
    fun h => h ▸ coe_topGenerator⟩

/-- The lower point alone is added to give the generator `θ⁻`. -/
theorem addsPoint_bottom_iff {t : baseSphere.SpinClass} (x : base.spinGenerators t)
    (y : target.spinGenerators crossingClass) :
    AddsPoint OneHandleAnnulus.annulus bottom x.1.1 y.1.1 ↔ y = bottomGenerator :=
  addsPoint_iff.trans ⟨fun h => Subtype.ext (Subtype.ext (h.trans coe_bottomGenerator.symm)),
    fun h => h ▸ coe_bottomGenerator⟩

/-- The two generators are different. -/
theorem topGenerator_ne_bottomGenerator : topGenerator ≠ bottomGenerator := fun h => by
  have h' : (SymmetricProductSpace.mk fun _ => top : SymmetricProductSpace AngleTorus 1) =
      SymmetricProductSpace.mk fun _ => bottom := congrArg (fun y => (y.1.1 : _)) h
  exact top_ne_bottom (congrFun (TorusModel.mk_injective h') 0)

/-- The diagram of genus zero has one generator. -/
instance (t : baseSphere.SpinClass) : Subsingleton (base.spinGenerators t) :=
  ⟨fun x y => Subtype.ext (Subtype.ext (SymmetricProductSpace.ext (by
    have : IsEmpty (Fin (base.genus + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1.1
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective y.1.1
    rw [← hp, ← hq, Subsingleton.elim p q])))⟩

/-- A generator that is matched with none goes to zero. -/
theorem apply_single_eq_zero {G G' : Type*} {r : G → G' → Prop} {L : Set ℤ}
    {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} (hc : ∀ x y n, c x y n = 0)
    {m : levelHomology c L →ₗ[(ZMod 2)[X]] levelHomology c' L}
    (hm : InducesOnHomology (levelMap (pointCoefficient r) L) m) {x : G} (h : ∀ y, ¬ r x y)
    (j : L) : m (singleClass hc x j) = 0 := by
  obtain ⟨hfv, e⟩ := hm.2.2 _ (FloerTheory.StabilisationValue.mem_stableCycles hc
    (Finsupp.single (x, j) 1))
  refine e.trans ((congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans
    (Submodule.Quotient.mk_zero _))
  have h0 : levelMap (pointCoefficient r) L (Finsupp.single (x, j) 1) = 0 := by
    rw [levelMap, Finsupp.linearCombination_single, one_smul]
    exact finsum_eq_zero_of_forall_eq_zero fun p =>
      Finsupp.single_eq_zero.2 (if_neg fun hp => h _ hp.2)
  exact (congrArg (Module.AEval'.of (lowerLevel (ZMod 2) G' L)) h0).trans (map_zero _)

/-- **The maps of the one-handle and of the three-handle**: there is a one-handle cobordism from
the three-sphere to `S² × S¹` with the map `[x, j] ↦ [θ⁺, j]`, and turned around it has the map
`[θ⁻, j] ↦ [x, j]`, `[θ⁺, j] ↦ 0`. -/
theorem exists_maps : ∃ W : BordismB baseSphere.toClosedOrientedManifold
    based.toClosedOrientedManifold, ∀ (f : Flavour) (t : baseSphere.SpinClass),
      (∃ F, IsOneHandleMap W (startVertex f t) (endVertex f) F ∧
        ∀ x j, F (startClass f t x j) = endClass f topGenerator j) ∧
      ∃ F, IsThreeHandleMap W.reverse (endVertex f) (startVertex f t) F ∧
        ∀ x j, F (endClass f bottomGenerator j) = startClass f t x j ∧
          F (endClass f topGenerator j) = 0 := by
  obtain ⟨S, W, c, h, hS, hp⟩ := OneHandleTrace.exists_isTraceWith
  refine ⟨W, fun f t => ?_⟩
  have : Fintype (target.spinGenerators crossingClass) := Fintype.ofFinite _
  have : Fintype (base.spinGenerators t) := Fintype.ofFinite _
  have hc : ∀ (x y : base.spinGenerators t) n, levelCount SymmetricProductSpace.mk
      (range ∘ base.lower) (range ∘ base.upper) base.basepoint basePath x.1.1 y.1.1 n = 0 :=
    fun x y n => levelCount_base basePath x.1 y.1 n
  have hc' : ∀ (x y : target.spinGenerators crossingClass) n, levelCount SymmetricProductSpace.mk
      (range ∘ target.lower) (range ∘ target.upper) target.basepoint targetPath x.1.1 y.1.1 n = 0 :=
    fun x y n => levelCount_target x.1 y.1 n
  let G := stretchedSum (R := fun y y' => W.outEnd y' = c (y, 1)) ((hp _ _).2 isPlace_basepoint)
    (fun y y' h => mem_bodies_iff ((hp _ _).1 h)) t
  constructor
  · obtain ⟨F, hF⟩ := StabilisationTests.exists_inducesOnHomology_pointCoefficient
      (fun (x : base.spinGenerators t) (y : target.spinGenerators crossingClass) =>
        AddsPoint OneHandleAnnulus.annulus top x.1.1 y.1.1) (L := f.levels) hc hc'
    refine ⟨F, ⟨S, c, h, targetPath, G, F, LinearMap.id, hS, hF,
      .of_isContinuationMap (isContinuationEdgeMap_id (endVertex f).mem_generic f _), rfl⟩,
      fun x j => ?_⟩
    exact apply_single hc hc' hF ((addsPoint_top_iff x _).2 rfl)
      (fun y hy => (addsPoint_top_iff x y).1 hy) j
  · obtain ⟨F, hF⟩ := StabilisationTests.exists_inducesOnHomology_pointCoefficient
      (fun (y : target.spinGenerators crossingClass) (x : base.spinGenerators t) =>
        AddsPoint OneHandleAnnulus.annulus bottom x.1.1 y.1.1) (L := f.levels) hc' hc
    have hS' : S.IsTraceWith based.orientation W.reverse.reverse.orientation
        (Sum.elim W.reverse.outEnd W.reverse.inEnd) c h := by
      have e : W.reverse.reverse.orientation = W.orientation :=
        Manifold.Orientation.neg_neg W.orientation
      rw [e]
      exact hS
    refine ⟨F, ⟨S, c, h, targetPath, G, LinearMap.id, F, hS',
      .of_isContinuationMap (isContinuationEdgeMap_id (endVertex f).mem_generic f _), hF, rfl⟩,
      fun x j => ⟨?_, ?_⟩⟩
    · exact apply_single hc' hc hF ((addsPoint_bottom_iff x _).2 rfl)
        (fun y _ => Subsingleton.elim _ _) j
    · exact apply_single_eq_zero hc' hF (fun y hy =>
        topGenerator_ne_bottomGenerator ((addsPoint_bottom_iff y _).1 hy)) j

end FloerAnalysis.OneHandleSphere

end

/-
Small loops on the torus and their reduction discs.
-/
import Canon.Skein.Bracelet.Basic
import Canon.Lemmas.CurveDiagram.PlaneLoop
import Canon.Lemmas.CurveDiagram.SkeinReduction
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small loops on the torus

The torus `Circle × Circle` is a compact surface. The plane covers it by the map
`x + i y ↦ (exp (i x), exp (i y))` (`CurveDiagram.torusPoint`), which is one to one on every
disc of radius `1`. So the closed disc of radius `1` about a point `c` of the plane gives an
embedded closed disc of the torus (`CurveDiagram.torusDisc c`), and the circle of radius `1 / 2`
about `c` gives a simple closed curve in it, the small loop of the disc.

## Main results

* `CurveDiagram.isEmbedding_torusDisc` : the discs are embedded.
* `CurveDiagram.torusLoop` : the small loop of the disc about `c`, as a curve diagram on the
  torus with a finite set of marked points off the loop.
* `CurveDiagram.isPictureIn_torusLoop`, `CurveDiagram.replaces_torusLoop_empty` : in its disc
  the loop is the small loop of the unit disc, and removing it leaves the empty diagram.
* `CurveDiagram.complexity_torusLoop` : if the disc holds no mark, or one mark, at its centre,
  the diagram has complexity `(0, 1)`.
* `CurveDiagram.torusCoreLoop`, `CurveDiagram.torusFarLoop` : on the torus with the one marked
  point `(1, 1)`, the small loops of the disc about `0`, which holds the mark at its centre
  (`CurveDiagram.marks_torusDisc_zero`), and of the disc about `2`, which holds no mark
  (`CurveDiagram.marks_torusDisc_two`).
* `CurveDiagram.ambientIsotopic_torusLoop` : on the torus without marked points the small loops
  of any two discs are ambient isotopic, by the translations of the torus.
-/

open Set Topology
open scoped Manifold ContDiff Real

namespace CurveDiagram

/-- The model space of the torus `Circle × Circle` has dimension `2`. -/
instance fact_finrank_torusModel :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin]⟩

/-! ### The covering of the torus by the plane -/

/-- The covering of the torus by the plane: `x + i y ↦ (exp (i x), exp (i y))`. -/
noncomputable def torusPoint (z : ℂ) : Circle × Circle := (Circle.exp z.re, Circle.exp z.im)

/-- The covering of the torus by the plane is continuous. -/
theorem continuous_torusPoint : Continuous torusPoint :=
  (Circle.exp.continuous.comp Complex.continuous_re).prodMk
    (Circle.exp.continuous.comp Complex.continuous_im)

/-- Two real numbers less than a full turn apart with the same image on the circle are equal. -/
theorem eq_of_circleExp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b) (hab : |a - b| < 2 * π) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_pos
  have h1 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
    have : a - b = m * (2 * π) := by linarith
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hab
    linarith
  have h2 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h3 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [hm, h3]
  simp

/-- The covering is one to one on every disc of radius `1`. -/
theorem torusPoint_injOn (c : ℂ) : InjOn torusPoint (Metric.closedBall c 1) := by
  intro z hz w hw h
  have hz' : ‖z - c‖ ≤ 1 := by simpa [dist_eq_norm] using hz
  have hw' : ‖w - c‖ ≤ 1 := by simpa [dist_eq_norm] using hw
  have hpi := Real.two_le_pi
  have h1 := Complex.abs_re_le_norm (z - c)
  have h2 := Complex.abs_re_le_norm (w - c)
  have h3 := Complex.abs_im_le_norm (z - c)
  have h4 := Complex.abs_im_le_norm (w - c)
  simp only [Complex.sub_re, Complex.sub_im] at h1 h2 h3 h4
  have hre : z.re = w.re := by
    refine eq_of_circleExp_eq (congrArg Prod.fst h) ?_
    have : |z.re - w.re| ≤ |z.re - c.re| + |w.re - c.re| := by
      have := abs_sub_le z.re c.re w.re
      rwa [abs_sub_comm c.re w.re] at this
    linarith
  have him : z.im = w.im := by
    refine eq_of_circleExp_eq (congrArg Prod.snd h) ?_
    have : |z.im - w.im| ≤ |z.im - c.im| + |w.im - c.im| := by
      have := abs_sub_le z.im c.im w.im
      rwa [abs_sub_comm c.im w.im] at this
    linarith
  exact Complex.ext hre him

/-- The image of the origin is the point `(1, 1)` of the torus. -/
theorem torusPoint_zero : torusPoint 0 = (1, 1) := by
  simp [torusPoint]

/-- A point of the plane over the point `(1, 1)` of the torus has coordinates that are multiples
of `2 π`. -/
theorem exists_of_torusPoint_eq_one {z : ℂ} (h : torusPoint z = (1, 1)) :
    ∃ m n : ℤ, z.re = m * (2 * π) ∧ z.im = n * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (congrArg Prod.snd h)
  exact ⟨m, n, hm, hn⟩

/-! ### Discs of the torus -/

/-- The closed disc of radius `1` about the point `c` of the plane, in the torus. -/
noncomputable def torusDisc (c : ℂ) (z : Metric.closedBall (0 : ℂ) 1) : Circle × Circle :=
  torusPoint (c + z)

/-- The translate by `c` of a point of the closed unit disc lies in the closed disc of radius
`1` about `c`. -/
theorem add_mem_closedBall (c : ℂ) (z : Metric.closedBall (0 : ℂ) 1) :
    c + (z : ℂ) ∈ Metric.closedBall c 1 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  simpa [dist_eq_norm] using hz

/-- The discs of the torus are one to one. -/
theorem injective_torusDisc (c : ℂ) : Function.Injective (torusDisc c) := fun z w h =>
  Subtype.ext (add_left_cancel
    (torusPoint_injOn c (add_mem_closedBall c z) (add_mem_closedBall c w) h))

/-- The discs of the torus are embedded. -/
theorem isEmbedding_torusDisc (c : ℂ) : IsEmbedding (torusDisc c) :=
  haveI : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  ((continuous_torusPoint.comp (continuous_const.add continuous_subtype_val)).isClosedEmbedding
    (injective_torusDisc c)).isEmbedding

/-! ### The small loop of a disc -/

/-- The point at time `s` of the circle of radius `1 / 2` about the origin of the plane, run
once in a unit of time. -/
noncomputable def halfCircle (s : ℝ) : ℂ := 2⁻¹ * (Circle.exp (2 * π * s) : ℂ)

/-- The points of the circle of radius `1 / 2` have norm `1 / 2`. -/
theorem norm_halfCircle (s : ℝ) : ‖halfCircle s‖ = 2⁻¹ := by
  rw [halfCircle, norm_mul, Circle.norm_coe]
  norm_num

/-- The real part of the point at time `s` of the circle of radius `1 / 2`. -/
theorem halfCircle_re (s : ℝ) : (halfCircle s).re = Real.cos (2 * π * s) / 2 := by
  rw [halfCircle, Circle.coe_exp, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-- The imaginary part of the point at time `s` of the circle of radius `1 / 2`. -/
theorem halfCircle_im (s : ℝ) : (halfCircle s).im = Real.sin (2 * π * s) / 2 := by
  rw [halfCircle, Circle.coe_exp, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  ring

/-- The circle of radius `1 / 2` is run with period `1`. -/
theorem halfCircle_add_one (s : ℝ) : halfCircle (s + 1) = halfCircle s := by
  rw [halfCircle, halfCircle, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The circle of radius `1 / 2` is run through once in a unit of time. -/
theorem halfCircle_injOn : InjOn halfCircle (Ico 0 1) := by
  intro s hs t ht h
  have hpi := Real.pi_pos
  have h1 : Circle.exp (2 * π * s) = Circle.exp (2 * π * t) :=
    Circle.ext (mul_left_cancel₀ (by norm_num : (2⁻¹ : ℂ) ≠ 0) h)
  have h2 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith)
    (⟨by have := hs.1; positivity, by nlinarith [hs.2]⟩ : 2 * π * s ∈ Ico 0 (2 * π))
    (⟨by have := ht.1; positivity, by nlinarith [ht.2]⟩ : 2 * π * t ∈ Ico 0 (2 * π)) h1
  exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h2

/-- Every point of the circle of radius `1 / 2` about the origin is passed. -/
theorem exists_halfCircle_eq {w : ℂ} (hw : ‖w‖ = 2⁻¹) : ∃ s : ℝ, halfCircle s = w := by
  have hpi := Real.pi_pos
  have h2 : ‖2 * w‖ = 1 := by rw [norm_mul, hw]; norm_num
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨2 * w, by simpa [Submonoid.unitSphere] using h2⟩
  refine ⟨θ / (2 * π), ?_⟩
  rw [halfCircle, show 2 * π * (θ / (2 * π)) = θ by field_simp, hθ]
  simp

/-- The small loop of the disc about `c`, as a closed curve in the torus. -/
noncomputable def torusLoopPath (c : ℂ) (s : ℝ) : Circle × Circle :=
  torusPoint (c + halfCircle s)

/-- The two coordinates of the small loop. -/
theorem torusLoopPath_eq (c : ℂ) (s : ℝ) :
    torusLoopPath c s = (Circle.exp (c.re + Real.cos (2 * π * s) / 2),
      Circle.exp (c.im + Real.sin (2 * π * s) / 2)) := by
  rw [torusLoopPath, torusPoint, Complex.add_re, Complex.add_im, halfCircle_re, halfCircle_im]

/-- The small loop has period `1`. -/
theorem torusLoopPath_periodic (c : ℂ) : Function.Periodic (torusLoopPath c) 1 := fun s => by
  rw [torusLoopPath, torusLoopPath, halfCircle_add_one]

/-- The circle of radius `1 / 2` about `c` lies in the closed disc of radius `1` about `c`. -/
theorem add_halfCircle_mem_closedBall (c : ℂ) (s : ℝ) :
    c + halfCircle s ∈ Metric.closedBall c 1 := by
  have h := norm_halfCircle s
  have : ‖halfCircle s‖ ≤ 1 := by rw [h]; norm_num
  simpa [dist_eq_norm] using this

/-- The small loop is a simple closed curve. -/
theorem torusLoopPath_injOn (c : ℂ) : InjOn (torusLoopPath c) (Ico 0 1) := fun s hs t ht h =>
  halfCircle_injOn hs ht (add_left_cancel (torusPoint_injOn c
    (add_halfCircle_mem_closedBall c s) (add_halfCircle_mem_closedBall c t) h))

/-- The small loop is a smooth curve. -/
theorem contMDiff_torusLoopPath (c : ℂ) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (torusLoopPath c) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => c.re + Real.cos (2 * π * s) / 2 :=
    ContDiff.contMDiff (by fun_prop)
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => c.im + Real.sin (2 * π * s) / 2 :=
    ContDiff.contMDiff (by fun_prop)
  have h := (contMDiff_circleExp.comp h1).prodMk (contMDiff_circleExp.comp h2)
  have e : torusLoopPath c = fun s : ℝ =>
      ((Circle.exp ∘ fun s : ℝ => c.re + Real.cos (2 * π * s) / 2) s,
        (Circle.exp ∘ fun s : ℝ => c.im + Real.sin (2 * π * s) / 2) s) :=
    funext (torusLoopPath_eq c)
  rw [e]
  exact h

/-- The velocity of a curve `s ↦ exp (i g(s))` on the circle: the derivative of `g` times the
velocity of `t ↦ exp (i t)`. -/
theorem mfderiv_circleExp_comp_apply {g : ℝ → ℝ} {g' s : ℝ} (hg : HasDerivAt g g' s) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ g) s (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) =
      g' • Manifold.circleExpVelocity (g s) := by
  have hg' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g s (ContinuousLinearMap.toSpanSingleton ℝ g') :=
    hg.hasFDerivAt.hasMFDerivAt
  rw [((Manifold.mdifferentiableAt_circleExp (g s)).hasMFDerivAt.comp s hg').mfderiv]
  change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g s)
    (ContinuousLinearMap.toSpanSingleton ℝ g' (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact Manifold.mfderiv_circleExp_apply (g s) g'

/-- The derivative of the first coordinate of the circle of radius `1 / 2` about a point. -/
theorem hasDerivAt_cos_two_pi_mul (a s : ℝ) :
    HasDerivAt (fun s : ℝ => a + Real.cos (2 * π * s) / 2) (-(π * Real.sin (2 * π * s))) s := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  refine ((((Real.hasDerivAt_cos (2 * π * s)).comp s h).div_const 2).const_add a).congr_deriv ?_
  ring

/-- The derivative of the second coordinate of the circle of radius `1 / 2` about a point. -/
theorem hasDerivAt_sin_two_pi_mul (a s : ℝ) :
    HasDerivAt (fun s : ℝ => a + Real.sin (2 * π * s) / 2) (π * Real.cos (2 * π * s)) s := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  refine ((((Real.hasDerivAt_sin (2 * π * s)).comp s h).div_const 2).const_add a).congr_deriv ?_
  ring

/-- The velocity of the small loop does not vanish. -/
theorem mfderiv_torusLoopPath_ne_zero (c : ℂ) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusLoopPath c) s ≠ 0 := by
  have hd1 := hasDerivAt_cos_two_pi_mul c.re s
  have hd2 := hasDerivAt_sin_two_pi_mul c.im s
  have hA := (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp s
    hd1.hasFDerivAt.hasMFDerivAt
  have hB := (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp s
    hd2.hasFDerivAt.hasMFDerivAt
  have e : torusLoopPath c = fun s : ℝ =>
      ((Circle.exp ∘ fun s : ℝ => c.re + Real.cos (2 * π * s) / 2) s,
        (Circle.exp ∘ fun s : ℝ => c.im + Real.sin (2 * π * s) / 2) s) :=
    funext (torusLoopPath_eq c)
  intro h
  rw [e, (hA.prodMk hB).mfderiv] at h
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun s : ℝ => c.re + Real.cos (2 * π * s) / 2) s
      (1 : ℝ) = 0 := by
    rw [(hA).mfderiv]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (L (1 : ℝ)).1) h
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun s : ℝ => c.im + Real.sin (2 * π * s) / 2) s
      (1 : ℝ) = 0 := by
    rw [(hB).mfderiv]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (L (1 : ℝ)).2) h
  rw [mfderiv_circleExp_comp_apply hd1] at h1
  rw [mfderiv_circleExp_comp_apply hd2] at h2
  have hpi := Real.pi_pos
  have h3 : Real.sin (2 * π * s) = 0 := by
    rcases smul_eq_zero.1 h1 with h' | h'
    · have : π * Real.sin (2 * π * s) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hpi.ne'
    · exact absurd h' (Manifold.circleExpVelocity_ne_zero _)
  have h4 : Real.cos (2 * π * s) = 0 := by
    rcases smul_eq_zero.1 h2 with h' | h'
    · exact (mul_eq_zero.1 h').resolve_left hpi.ne'
    · exact absurd h' (Manifold.circleExpVelocity_ne_zero _)
  have h5 := Real.sin_sq_add_cos_sq (2 * π * s)
  rw [h3, h4] at h5
  norm_num at h5

/-! ### The small loop as a curve diagram -/

/-- The small loop of the disc about `c`, as a curve diagram on the torus with marked points `P`
off the loop: one loop and no arc. -/
noncomputable def torusLoop (P : Finset (Circle × Circle)) (c : ℂ)
    (hP : ∀ s, torusLoopPath c s ∉ P) :
    CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) P where
  nA := 0
  nL := 1
  path _ := torusLoopPath c
  contMDiffOn _ := (contMDiff_torusLoopPath c).contMDiffOn
  mfderivWithin_ne_zero d s _ := by
    rcases d with i | j
    · exact i.elim0
    change mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (torusLoopPath c) univ s ≠ 0
    rw [mfderivWithin_univ]
    exact mfderiv_torusLoopPath_ne_zero c s
  periodic _ := torusLoopPath_periodic c
  end_mem i := i.elim0
  notMem _ s _ := by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty, hP s]
  simple a b _ ha hb _ hab _ :=
    Or.inl (eq_of_snd_eq_of_loop a b (torusLoopPath_injOn c (mem_Ico_of_mem_openDom_of_loop a ha)
      (mem_Ico_of_mem_openDom_of_loop b hb) hab))
  transverse a b ha hb hne hab :=
    absurd (eq_of_snd_eq_of_loop a b (torusLoopPath_injOn c
      (mem_Ico_of_mem_openDom_of_loop a ha) (mem_Ico_of_mem_openDom_of_loop b hb) hab)) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    hne (eq_of_snd_eq_of_loop a b (torusLoopPath_injOn c (mem_Ico_of_mem_openDom_of_loop a ha)
      (mem_Ico_of_mem_openDom_of_loop b hb) (hxa.trans hxb.symm)))

variable (P : Finset (Circle × Circle)) (c : ℂ) (hP : ∀ s, torusLoopPath c s ∉ P)

/-- The small loop covers the image of the circle of radius `1 / 2` of its disc. -/
theorem support_torusLoop :
    (torusLoop P c hP).support = torusDisc c '' {z | ‖(z : ℂ)‖ = 2⁻¹} := by
  ext x
  simp only [support, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨i | j, s, -, rfl⟩
    · exact i.elim0
    · have h := norm_halfCircle s
      exact ⟨⟨halfCircle s, mem_closedBall_zero_iff.2 (by rw [h]; norm_num)⟩, h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ := exists_halfCircle_eq hz
    refine ⟨.inr (0 : Fin 1), s, mem_univ _, ?_⟩
    change torusPoint (c + halfCircle s) = torusPoint (c + z)
    rw [hs]

/-- The small loop has no crossing. -/
theorem cross_torusLoop : (torusLoop P c hP).cross = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    hne (eq_of_snd_eq_of_loop a b (torusLoopPath_injOn c (mem_Ico_of_mem_openDom_of_loop a ha)
      (mem_Ico_of_mem_openDom_of_loop b hb) (hxa.trans hxb.symm)))

/-- In its disc the small loop is the small loop of the unit disc, whatever marks `Q` the disc
holds. -/
theorem isPictureIn_torusLoop {Q : Set ℂ}
    (hQ : ↑P ∩ range (torusDisc c) = torusDisc c '' {z | ↑z ∈ Q}) :
    (torusLoop P c hP).IsPictureIn (torusDisc c) Q circlePicture := by
  refine ⟨isEmbedding_torusDisc c, hQ, ?_⟩
  rw [support_torusLoop, ← image_inter (injective_torusDisc c)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, circlePicture]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨-, h1⟩
    exact ⟨h1, by rw [h1]; norm_num⟩

/-- Removing the small loop, in its disc, leaves the empty diagram. -/
theorem replaces_torusLoop_empty {Q : Set ℂ}
    (hQ : ↑P ∩ range (torusDisc c) = torusDisc c '' {z | ↑z ∈ Q}) :
    (torusLoop P c hP).Replaces (torusDisc c) Q circlePicture ∅
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) P) := by
  refine ⟨isPictureIn_torusLoop P c hP hQ, ⟨isEmbedding_torusDisc c, hQ, ?_⟩, ?_⟩
  · rw [support_empty_eq, empty_inter]
    simp
  · rw [support_empty_eq, empty_sdiff, sdiff_eq_empty, support_torusLoop]
    rintro x ⟨z, hz, rfl⟩
    have h : ‖(z : ℂ)‖ = 2⁻¹ := hz
    exact Or.inl ⟨z, by change ‖(z : ℂ)‖ < 1; rw [h]; norm_num, rfl⟩

/-- The small loop is a reducible component of its diagram if its disc holds no mark, or one
mark, at the centre. -/
theorem isReducibleComponent_torusLoop
    (hQ : ↑P ∩ range (torusDisc c) = torusDisc c '' {z | ↑z ∈ (∅ : Set ℂ)} ∨
      ↑P ∩ range (torusDisc c) = torusDisc c '' {z | ↑z ∈ ({0} : Set ℂ)})
    (j : Fin (torusLoop P c hP).nA ⊕ Fin (torusLoop P c hP).nL) :
    (torusLoop P c hP).IsReducibleComponent j := by
  refine isReducibleComponent_of_support_eq (D := torusLoop P c hP) rfl (cross_torusLoop P c hP)
    (isEmbedding_torusDisc c) (hQ.elim
      (fun hQ ↦ (isPictureIn_torusLoop P c hP hQ).subsingleton_marks subsingleton_empty)
      fun hQ ↦ (isPictureIn_torusLoop P c hP hQ).subsingleton_marks subsingleton_singleton)
    (c₀ := 0) (by simp) ?_ j
  simpa using support_torusLoop P c hP

/-- The diagram of a small loop whose disc holds no mark, or one mark, at the centre, has
complexity `(0, 1)`: no crossing and one reducible component. -/
theorem complexity_torusLoop
    (hQ : ↑P ∩ range (torusDisc c) = torusDisc c '' {z | ↑z ∈ (∅ : Set ℂ)} ∨
      ↑P ∩ range (torusDisc c) = torusDisc c '' {z | ↑z ∈ ({0} : Set ℂ)}) :
    (torusLoop P c hP).complexity = toLex (0, 1) := by
  rw [complexity, cross_torusLoop, ncard_empty, reducibleCount, Nat.card_congr
    (Equiv.subtypeUnivEquiv (isReducibleComponent_torusLoop P c hP hQ)), Nat.card_eq_fintype_card]
  rfl

/-! ### The torus with one marked point -/

/-- The disc about `0` holds the marked point `(1, 1)` of the torus, at its centre. -/
theorem marks_torusDisc_zero :
    ↑({(1, 1)} : Finset (Circle × Circle)) ∩ range (torusDisc 0) =
      torusDisc 0 '' {z | ↑z ∈ ({0} : Set ℂ)} := by
  ext x
  simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨rfl, -⟩
    exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl, by
      rw [torusDisc, add_zero, torusPoint_zero]⟩
  · rintro ⟨z, hz, rfl⟩
    have h : torusDisc 0 z = (1, 1) := by rw [torusDisc, hz, add_zero, torusPoint_zero]
    exact ⟨h, z, rfl⟩

/-- The disc about `2` misses the point `(1, 1)` of the torus. -/
theorem torusDisc_two_ne (z : Metric.closedBall (0 : ℂ) 1) : torusDisc 2 z ≠ (1, 1) := by
  intro h
  obtain ⟨m, -, hm, -⟩ := exists_of_torusPoint_eq_one h
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h1 := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans hz)
  have hpi := Real.two_le_pi
  rw [Complex.add_re, Complex.re_ofNat] at hm
  rcases le_or_gt m 0 with h0 | h0
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h0
    nlinarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    nlinarith

/-- The disc about `2` holds no marked point of the torus with the one marked point `(1, 1)`. -/
theorem marks_torusDisc_two :
    ↑({(1, 1)} : Finset (Circle × Circle)) ∩ range (torusDisc 2) =
      torusDisc 2 '' {z | ↑z ∈ (∅ : Set ℂ)} := by
  ext x
  simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, mem_range, mem_image,
    mem_ofPred_eq, mem_empty_iff_false, false_and, exists_false, iff_false, not_and, not_exists]
  rintro rfl z
  exact torusDisc_two_ne z

/-- The small loop of the disc about `0` misses the point `(1, 1)`, the centre of the disc. -/
theorem torusLoopPath_zero_notMem (s : ℝ) :
    torusLoopPath 0 s ∉ ({(1, 1)} : Finset (Circle × Circle)) := by
  rw [Finset.mem_singleton]
  intro h
  have h0 : (0 : ℂ) + 0 ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have h1 := torusPoint_injOn 0 (add_halfCircle_mem_closedBall 0 s) h0
    (by rw [add_zero, torusPoint_zero]; exact h)
  have h2 := norm_halfCircle s
  rw [add_left_cancel h1, norm_zero] at h2
  norm_num at h2

/-- The small loop of the disc about `2` misses the point `(1, 1)`. -/
theorem torusLoopPath_two_notMem (s : ℝ) :
    torusLoopPath 2 s ∉ ({(1, 1)} : Finset (Circle × Circle)) := by
  rw [Finset.mem_singleton]
  have h := norm_halfCircle s
  exact torusDisc_two_ne ⟨halfCircle s, mem_closedBall_zero_iff.2 (by rw [h]; norm_num)⟩

/-- The core loop of the torus with the one marked point `(1, 1)`: the small loop of the disc
about the marked point. -/
noncomputable def torusCoreLoop :
    CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)} :=
  torusLoop {(1, 1)} 0 torusLoopPath_zero_notMem

/-- The far loop of the torus with the one marked point `(1, 1)`: the small loop of a disc
which misses the marked point. -/
noncomputable def torusFarLoop :
    CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)} :=
  torusLoop {(1, 1)} 2 torusLoopPath_two_notMem

/-- Removing the core loop of the once-marked torus in the disc about the marked point, which
holds the mark at its centre, leaves the empty diagram. -/
theorem replaces_torusCoreLoop_empty :
    torusCoreLoop.Replaces (torusDisc 0) {0} circlePicture ∅
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}) :=
  replaces_torusLoop_empty _ _ _ marks_torusDisc_zero

/-- Removing the far loop of the once-marked torus in its disc, which holds no mark, leaves the
empty diagram. -/
theorem replaces_torusFarLoop_empty :
    torusFarLoop.Replaces (torusDisc 2) ∅ circlePicture ∅
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}) :=
  replaces_torusLoop_empty _ _ _ marks_torusDisc_two

/-- The core loop of the once-marked torus has complexity `(0, 1)`. -/
theorem complexity_torusCoreLoop : torusCoreLoop.complexity = toLex (0, 1) :=
  complexity_torusLoop _ _ _ (Or.inr marks_torusDisc_zero)

/-- The far loop of the once-marked torus has complexity `(0, 1)`. -/
theorem complexity_torusFarLoop : torusFarLoop.complexity = toLex (0, 1) :=
  complexity_torusLoop _ _ _ (Or.inl marks_torusDisc_two)

/-! ### The torus without marked points -/

/-- The covering of the torus by the plane turns sums into products. -/
theorem torusPoint_add (z w : ℂ) : torusPoint (z + w) = torusPoint z * torusPoint w := by
  simp [torusPoint, Circle.exp_add]

/-- On the torus without marked points the small loops of any two discs are ambient isotopic,
by the translations of the torus. -/
theorem ambientIsotopic_torusLoop (c c' : ℂ) :
    (torusLoop ∅ c fun _ ↦ Finset.notMem_empty _).AmbientIsotopic
      (torusLoop ∅ c' fun _ ↦ Finset.notMem_empty _) := by
  refine ⟨fun t ↦ Homeomorph.mulRight (torusPoint ((t : ℝ) • (c' - c))), ?_, ?_,
    fun _ x hx ↦ absurd hx (Finset.notMem_empty x), Equiv.refl _, Equiv.refl _,
    fun j ↦ ⟨Homeomorph.refl ℝ, ?_, fun _ ↦ Or.inl fun _ ↦ rfl, fun s _ ↦ ?_⟩⟩
  · change Continuous fun p : unitInterval × (Circle × Circle) ↦
      p.2 * torusPoint ((p.1 : ℝ) • (c' - c))
    exact continuous_snd.mul (continuous_torusPoint.comp (by fun_prop))
  · ext x : 1
    change x * torusPoint (((0 : unitInterval) : ℝ) • (c' - c)) = x
    rw [Set.Icc.coe_zero, zero_smul, torusPoint_zero]
    exact mul_one x
  · rcases j with i | j <;> exact image_id _
  · change torusPoint (c + halfCircle s) * torusPoint (((1 : unitInterval) : ℝ) • (c' - c)) =
      torusPoint (c' + halfCircle s)
    rw [Set.Icc.coe_one, one_smul, ← torusPoint_add]
    congr 1
    ring

end CurveDiagram

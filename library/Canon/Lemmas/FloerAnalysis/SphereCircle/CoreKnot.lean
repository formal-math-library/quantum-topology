/-
Two parallel circles as a diagram of `S² × S¹`, and of knots around the circle in it.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.FloerAnalysis.Diagram.ParallelCircles
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSymmetries
import Canon.Lemmas.FloerAnalysis.INV.SurfaceCopy
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveDiagram
import Canon.Lemmas.Manifold3.CosineArc
import Canon.Lemmas.Manifold3.KnotWinding

/-!
# Parallel circles and the knots they present

The torus of two angles `(u, v)` is the product of the circle and the equator in `S² × S¹`.  The two
longitudes `u = 1` and `u = -1` are equators, so with one basepoint they are a diagram of
`S² × S¹`.  A section of the product over the circle, tilted so that it crosses the torus twice, has
them as a diagram with one basepoint on either side of the lower one.  With both basepoints between
the same two circles they present no knot that winds around the circle: every map to the circle has
degree zero on the knots they present.

## Main results

* `FloerAnalysis.SphereCircleKnot.isComplexHeegaardDiagram`: the diagram of `S² × S¹`.
* `FloerAnalysis.SphereCircleKnot.isKnotDiagram_core`: the diagram of the tilted section.
* `FloerAnalysis.SphereCircleKnot.exists_periodic_logarithm`: basepoints in one annulus.
* `FloerAnalysis.SphereCircleKnot.not_isKnotDiagram_of_winding`: the knots they do not present.
-/

open Set HeegaardFloer Manifold3 Manifold3.SphereCircle
open Bruschlinsky (IsNull cls isNull_const isNull_of_contractibleSpace isNull_iff_degree_eq_zero
  degree_cls cls_div cls_zsmul)
open Topology (IsEmbedding)
open scoped Manifold ContDiff Real
open HeegaardFloer.SphereCircleModel (Space)
open FloerAnalysis.TorusCircles (longitudeCurve)

noncomputable section

namespace FloerAnalysis.SphereCircleKnot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-! ### The diagram of the manifold -/

/-- The torus of two angles as the product of the circle and the equator. -/
def inclusion (q : AngleTorus) : Space := equator q.1 q.2

/-- It is a complex structure on the Heegaard torus. -/
theorem isSurfaceComplexStructure :
    IsSurfaceComplexStructure SphereCircleModel.orientation 1 lower upper inclusion := by
  have h := INV.isSurfaceComplexStructure_comp (TorusSymmetries.quarterTurn SphereCircleWaves.half)
    SphereCircleWaves.isSurfaceComplexStructure
  refine (funext fun q => ?_ : SphereCircleWaves.inclusion ∘
    TorusSymmetries.quarterTurn SphereCircleWaves.half = inclusion) ▸ h
  show equator q.1⁻¹⁻¹ (SphereCircleWaves.half * q.2 * SphereCircleWaves.half) = equator q.1 q.2
  rw [inv_inv, mul_right_comm, SphereCircleWaves.half_mul_half, one_mul]

/-- A longitude is a smoothly embedded circle of `S² × S¹`. -/
theorem isSmoothEmbedding_longitude (c : Circle) (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (inclusion ∘ longitudeCurve c i) :=
  SmoothEmbedding.isSmoothEmbedding_comp_circle isSurfaceComplexStructure.contMDiff
    isSurfaceComplexStructure.injective_mfderiv (fun _ => rfl)
    (isSurfaceComplexStructure.isEmbedding.injective.comp fun _ _ h => congrArg Prod.snd h)
    (AngleTorus.contMDiff_snd c)
    fun s => (TorusCircles.velocity_longitudeCurve c i s).trans_ne Complex.I_ne_zero

/-- **Two parallel circles** with one basepoint are a diagram of `S² × S¹`. -/
theorem isComplexHeegaardDiagram :
    IsComplexHeegaardDiagram SphereCircleModel.orientation 1 1 lower upper
      (fun i => inclusion ∘ longitudeCurve 1 i)
      (fun i => inclusion ∘ longitudeCurve (Circle.exp π) i)
      (inclusion ∘ fun _ => GenusOneDiagrams.secondPoint) inclusion where
  isPointed := isPointedHeegaardDiagram_equator GenusOneDiagrams.exp_pi_ne_one.symm
    GenusOneDiagrams.secondPoint_ne_one.symm GenusOneDiagrams.secondPoint_ne_exp_pi.symm 1
  complexStructure := isSurfaceComplexStructure
  lower_isSmoothEmbedding := isSmoothEmbedding_longitude 1
  upper_isSmoothEmbedding := isSmoothEmbedding_longitude (Circle.exp π)
  exists_crossing _ _ _ _ h := absurd (congrArg Prod.snd h).symm GenusOneDiagrams.exp_pi_ne_one

/-! ### The knot -/

/-- The point over the angle `-t` of the circle, at the latitude `δ` over a point of the equator. -/
def corePoint (t δ : ℝ) : Space :=
  (⟨!₂[Real.cos δ, 0, Real.sin δ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp⟩, Circle.exp (-t))

/-- On the Heegaard torus. -/
theorem corePoint_zero (t : ℝ) : corePoint t 0 = inclusion (AngleTorus.mk (Circle.exp (-t)) 1) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show !₂[Real.cos 0, 0, Real.sin 0] = _
  rw [inclusion, coe_equator_fst]
  simp [AngleTorus.mk]

/-- Equal points near the equator. -/
theorem eq_of_corePoint_eq {t t' δ δ' : ℝ} (hδ : |δ| ≤ 1 / 2) (hδ' : |δ'| ≤ 1 / 2)
    (h : corePoint t δ = corePoint t' δ') : δ = δ' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 : Real.sin δ = Real.sin δ' := congrFun (congrArg (⇑) (congrArg Subtype.val h1)) 2
  have hπ := Real.pi_gt_three
  have hd := abs_le.1 hδ
  have hd' := abs_le.1 hδ'
  refine ⟨Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h3, ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
  exact ⟨-k, by push_cast; linarith⟩

/-- The points depend smoothly on smooth parameters. -/
theorem contMDiff_corePoint {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => corePoint t (δ t) := by
  refine SphereCircleModel.contMDiff_ofProd.comp (ContMDiff.prodMk
    (ContMDiff.codRestrict_sphere (n := 2) ?_ _) (contMDiff_circleExp.comp contDiff_neg.contMDiff))
  refine (contDiff_euclidean.2 fun i => ?_).contMDiff
  fin_cases i
  exacts [hδ.cos, contDiff_const, hδ.sin]

/-- They depend continuously on both. -/
theorem continuous_corePoint : Continuous fun p : ℝ × ℝ => corePoint p.1 p.2 := by
  refine Continuous.prodMk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_)) _) (by fun_prop)
  fin_cases i
  exacts [Real.continuous_cos.comp continuous_snd, continuous_const,
    Real.continuous_sin.comp continuous_snd]

/-- **A knot over the circle**, run backwards and tilted about a point of the equator, so that it
crosses the Heegaard torus over the angles `-a - c` and `c - a`. -/
def core (a c : ℝ) : Knot.Link (𝓡 3) Space 1 where
  toFun _ t := corePoint t ((Real.cos (t - a) - Real.cos c) / 4)
  contMDiff' _ := contMDiff_corePoint (by fun_prop)
  periodic' _ t := by
    show corePoint (t + 2 * π) ((Real.cos (t + 2 * π - a) - Real.cos c) / 4) = _
    rw [add_sub_right_comm, Real.cos_add_two_pi]
    refine Prod.ext rfl ?_
    show Circle.exp (-(t + 2 * π)) = Circle.exp (-t)
    rw [neg_add, Circle.exp_add, Circle.exp_neg (2 * π), Circle.exp_two_pi, inv_one, mul_one]
  mfderiv_ne_zero' _ t h := by
    have h1 := ((SphereCircleModel.contMDiff_coe_snd _).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t
        ((contMDiff_corePoint (δ := fun t => (Real.cos (t - a) - Real.cos c) / 4)
          (by fun_prop) t).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h, ContinuousLinearMap.comp_zero] at h1
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((-t : ℝ) * Complex.I))
        (Complex.exp ((-t : ℝ) * Complex.I) * (((-1 : ℝ) : ℂ) * Complex.I)) t :=
      (((hasDerivAt_id t).neg.ofReal_comp).mul_const Complex.I).cexp
    have h3 : (0 : ℂ) =
        (1 : ℝ) • (Complex.exp ((-t : ℝ) * Complex.I) * (((-1 : ℝ) : ℂ) * Complex.I)) :=
      congrArg (fun A => A (1 : ℝ)) (hasMFDerivAt_unique h1
        (h2.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => Circle.coe_exp (-t))))
    simp at h3
  injective' i j s t h := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨Subsingleton.elim i j, -k, by push_cast; linarith⟩

/-- The points of the knot on the torus. -/
theorem core_of_cos_eq {a c t : ℝ} (h : Real.cos (t - a) = Real.cos c) :
    core a c 0 t = inclusion (AngleTorus.mk (Circle.exp (-t)) 1) := by
  rw [← corePoint_zero]
  show corePoint t ((Real.cos (t - a) - Real.cos c) / 4) = _
  rw [h, sub_self, zero_div]

/-- The angle of a point of the image of a longitude. -/
theorem snd_eq_of_mem_circleSet {c : Circle} {x : Space}
    (h : x ∈ circleSet fun i : Fin 1 => inclusion ∘ longitudeCurve c i) : x.2 = c := by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
  rfl

/-- **The knot over the circle is presented** by the two parallel circles with basepoints on the two
sides of the lower one. -/
theorem isKnotDiagram_core {c : ℝ} (hc0 : 0 < c) (hc : c < π) : IsKnotDiagram 1 1 lower upper
    (fun i => inclusion ∘ longitudeCurve 1 i) (fun i => inclusion ∘ longitudeCurve (Circle.exp π) i)
    (fun _ => inclusion (AngleTorus.mk (Circle.exp c) 1))
    (fun _ => inclusion (AngleTorus.mk (Circle.exp (-c)) 1)) (core 0 c) := by
  have hπ := Real.pi_gt_three
  have hz : core 0 c 0 c = inclusion (AngleTorus.mk (Circle.exp (-c)) 1) :=
    core_of_cos_eq (by rw [sub_zero])
  have hw : core 0 c 0 (2 * π - c) = inclusion (AngleTorus.mk (Circle.exp c) 1) := by
    rw [core_of_cos_eq (by rw [sub_zero, Real.cos_two_pi_sub]), neg_sub,
      Circle.periodic_exp.sub_eq]
  have hne : ∀ {x y : ℝ}, x ≠ y → |x - y| < 2 * π → Circle.exp x ≠ Circle.exp y :=
    GenusOneDiagrams.exp_ne_exp
  have h1 : ∀ {x : ℝ}, x ≠ 0 → |x| < 2 * π → Circle.exp x ≠ 1 := fun h h' => by
    simpa using hne h (by simpa using h')
  have h : IsKnotDiagram 1 1 lower upper (fun i => inclusion ∘ longitudeCurve 1 i)
      (fun i => inclusion ∘ longitudeCurve (Circle.exp π) i)
      ![inclusion (AngleTorus.mk (Circle.exp c) 1)]
      ![inclusion (AngleTorus.mk (Circle.exp (-c)) 1)] (core 0 c) := by
    refine isKnotDiagram_one_of_isPushedArc
      (isHeegaardDiagram_sphereCircle 1 (Circle.exp π) (fun i u => coe_equator_fst _ _)
        (fun _ _ => rfl) (fun i u => coe_equator_fst _ _) fun _ _ => rfl)
      (fun p hp => absurd ((snd_eq_of_mem_circleSet hp.2).symm.trans
        (snd_eq_of_mem_circleSet hp.1)) GenusOneDiagrams.exp_pi_ne_one)
      ⟨equator_mem _ _, fun h => h.elim
        (fun h => h1 hc0.ne' (abs_lt.2 ⟨by linarith, by linarith⟩) (snd_eq_of_mem_circleSet h))
        fun h => hne hc.ne (abs_lt.2 ⟨by linarith, by linarith⟩) (snd_eq_of_mem_circleSet h)⟩
      ⟨equator_mem _ _, fun h => h.elim
        (fun h => h1 (neg_neg_of_pos hc0).ne (abs_lt.2 ⟨by linarith, by linarith⟩)
          (snd_eq_of_mem_circleSet h))
        fun h => hne (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
          (snd_eq_of_mem_circleSet h)⟩
      (fun h => hne (x := c) (y := -c) (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
        (congrArg Prod.snd h))
      (by linarith) (by linarith) hz hw ?_ ?_
    · have h := isPushedArc_of_cosine (P := corePoint) (H := lower) (H' := upper)
        (C := circleSet fun i : Fin 1 => inclusion ∘ longitudeCurve 1 i) (t₀ := π) (c := π - c)
        (σ := -1) continuous_corePoint eq_of_corePoint_eq (by linarith) (by linarith) (by norm_num)
        (fun t δ h h' => Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
        (fun t δ h h' => ⟨fun hδ => (by linarith : δ ≤ 0).eq_of_not_lt fun hn =>
          (Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith)).not_ge hδ,
          fun hδ => hδ ▸ Real.sin_zero.ge⟩)
        (fun x hx hx' => by
          obtain ⟨h1', h2'⟩ := abs_le.1 hx
          exact h1 (x := -(π + (π - c) * x)) (by nlinarith) (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
            (snd_eq_of_mem_circleSet hx'))
      rw [corePoint_zero, corePoint_zero, sub_sub_cancel, show π + (π - c) = 2 * π - c by ring,
        ← core_of_cos_eq (a := 0) (c := c) (by rw [sub_zero]),
        ← core_of_cos_eq (a := 0) (c := c) (by rw [sub_zero, Real.cos_two_pi_sub]), hz, hw] at h
      refine (image_congr fun t _ => ?_ : _ = core 0 c 0 '' _) ▸ h
      show corePoint t _ = corePoint t ((Real.cos (t - 0) - Real.cos c) / 4)
      rw [Real.cos_sub_pi, Real.cos_pi_sub, sub_zero]
      ring_nf
    · have h := isPushedArc_of_cosine (P := corePoint) (H := upper) (H' := lower)
        (C := circleSet fun i : Fin 1 => inclusion ∘ longitudeCurve (Circle.exp π) i)
        (t₀ := 2 * π) (c := c) (σ := 1) continuous_corePoint eq_of_corePoint_eq hc0 hc (by norm_num)
        (fun t δ h h' => Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        (fun t δ h h' => ⟨fun hδ => (by linarith : 0 ≤ δ).eq_of_not_lt' fun hn =>
          (Real.sin_pos_of_pos_of_lt_pi hn (by linarith)).not_ge hδ,
          fun hδ => hδ ▸ Real.sin_zero.le⟩)
        (fun x hx hx' => by
          obtain ⟨h1', h2'⟩ := abs_le.1 hx
          refine hne (x := -(c * x)) (y := π) (by nlinarith) (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
            (Eq.trans ?_ (snd_eq_of_mem_circleSet hx'))
          show _ = Circle.exp (-(2 * π + c * x))
          rw [neg_add_rev, ← sub_eq_add_neg, Circle.periodic_exp.sub_eq])
      have hz' : core 0 c 0 (c + 2 * π) = inclusion (AngleTorus.mk (Circle.exp (-c)) 1) :=
        ((core 0 c).periodic 0 _).trans hz
      rw [corePoint_zero, corePoint_zero, add_comm (2 * π),
        ← core_of_cos_eq (a := 0) (c := c) (by rw [sub_zero, Real.cos_two_pi_sub]),
        ← core_of_cos_eq (a := 0) (c := c) (by rw [sub_zero, Real.cos_add_two_pi]), hz', hw] at h
      refine (image_congr fun t _ => ?_ : _ = core 0 c 0 '' _) ▸ h
      show corePoint t _ = corePoint t ((Real.cos (t - 0) - Real.cos c) / 4)
      rw [Real.cos_sub_two_pi, sub_zero, one_mul]
  convert h using 1 <;> exact funext fun i => by rw [Subsingleton.elim i 0]; rfl

/-! ### The basepoints on one side -/

/-- The angle is continuous off the negative numbers. -/
theorem continuousOn_arg {X : Type*} [TopologicalSpace X] {u : X → Circle} (hu : Continuous u) :
    ContinuousOn (fun x => (u x : ℂ).arg) {x | u x ≠ Circle.exp π} := fun x hx => by
  have h : (u x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h => hx (by rw [← h, Circle.exp_arg]), Circle.coe_ne_zero _⟩
  exact (ContinuousAt.comp (f := fun x => (u x : ℂ)) (Complex.continuousAt_arg h)
    (continuous_subtype_val.comp hu).continuousAt).continuousWithinAt

/-- **The basepoints on one side.**  Let two parallel circles with both basepoints in the same
annulus be a diagram of a knot.  Then every map of the manifold to the circle has degree zero along
the knot. -/
theorem exists_periodic_logarithm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] {H₁ H₂ : Set M} {ι : AngleTorus → M} (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) {K : Knot.Link I M 1} {p q : AngleTorus}
    (hp : 0 < (p.1 : ℂ).im) (hq : 0 < (q.1 : ℂ).im)
    (h : IsKnotDiagram 1 1 H₁ H₂ (fun i => ι ∘ longitudeCurve 1 i)
      (fun i => ι ∘ longitudeCurve (Circle.exp π) i) (fun _ => ι p) (fun _ => ι q) K)
    (f : C(M, Circle)) : ∃ L : C(ℝ, ℝ), (∀ t, f (K 0 t) = Circle.exp (L t)) ∧
      ∀ t, L (t + 2 * π) = L t := by
  have hmem : ∀ {c : Circle} {x : AngleTorus},
      ι x ∈ circleSet (fun i : Fin 1 => ι ∘ longitudeCurve c i) ↔ x.1 = c := by
    intro c x
    rw [← TorusCircles.mem_longitude, mem_circleSet, mem_circleSet]
    exact exists₂_congr fun i u => hι.injective.eq_iff
  let u : C(AngleTorus, Circle) := f.comp ⟨ι, hι.continuous⟩
  let P : C(AngleTorus, Circle) := ⟨fun x => x.1, continuous_fst⟩
  -- the longitudes bound a disc
  have hl : IsNull (u.comp (ParallelCircles.longitude 1)) := by
    obtain ⟨D, hD, -, -, hDc⟩ := h.isPointed.1.lower_bounds ⟨0, Nat.one_pos⟩
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    let b : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
      ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
        continuous_subtype_val.subtype_mk _⟩
    have h1 : u.comp (ParallelCircles.longitude 1) = (f.comp ⟨D, hD.continuous⟩).comp b :=
      ContinuousMap.ext fun v => congrArg f (hDc (b v) v rfl).symm
    exact h1 ▸ (isNull_of_contractibleSpace _).comp b
  -- the map is a power of the first angle times a map with a logarithm
  have hdeg : ∀ (v : C(AngleTorus, Circle)) (γ : C(Circle, AngleTorus)),
      IsNull (v.comp γ) ↔ Bruschlinsky.degree γ (cls v) = 0 := fun v γ => by
    rw [degree_cls, isNull_iff_degree_eq_zero]
  set b := Bruschlinsky.degree ParallelCircles.meridian (cls u) with hb
  obtain ⟨g, hg⟩ : IsNull (u / P ^ b) := by
    refine ParallelCircles.isNull_of_isNull_axes _ ((hdeg _ _).2 ?_) ((hdeg _ _).2 ?_) <;>
      rw [cls_div, cls_zsmul, map_sub, map_smul, smul_eq_mul]
    · have h1 : Bruschlinsky.degree ParallelCircles.meridian (cls P) = 1 := by
        rw [degree_cls]
        exact Circle.degree_id
      rw [h1, mul_one, sub_self]
    · have h1 : Bruschlinsky.degree (ParallelCircles.longitude 1) (cls P) = 0 :=
        (hdeg _ _).1 (isNull_const 1)
      rw [h1, (hdeg _ _).1 hl, mul_zero, sub_zero]
  have hu : ∀ x, f (ι x) = x.1 ^ b * Circle.exp (g x) := fun x => by
    rw [← hg x]
    exact (mul_div_cancel _ _).symm
  -- its logarithms off the circles
  have hexp : ∀ (θ : ℝ) (x : AngleTorus), Circle.exp θ = x.1 →
      f (ι x) = Circle.exp (b * θ + g x) := fun θ x hθ => by
    rw [hu, Circle.exp_add, Circle.exp_intCast_mul, hθ]
  have hπ : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hside : ∀ x : AngleTorus, 0 < (x.1 : ℂ).im →
      ((x.1 * Circle.exp π : Circle) : ℂ).arg + π = (x.1 : ℂ).arg := fun x hx => by
    rw [Circle.coe_mul, hπ, mul_neg_one, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hx, sub_add_cancel]
  have hA : ContinuousOn (fun x => b * (((x.1 * Circle.exp π : Circle) : ℂ).arg + π) + g x)
      {x | ι x ∉ circleSet fun i : Fin 1 => ι ∘ longitudeCurve 1 i} := by
    refine (continuousOn_const.mul (((continuousOn_arg (continuous_fst.mul continuous_const)).mono
      fun x hx => ?_).add continuousOn_const)).add g.continuous.continuousOn
    exact fun h => hx (hmem.2 (mul_eq_right.1 h))
  have hB : ContinuousOn (fun x => b * (x.1 : ℂ).arg + g x)
      {x | ι x ∉ circleSet fun i : Fin 1 => ι ∘ longitudeCurve (Circle.exp π) i} := by
    refine (continuousOn_const.mul ((continuousOn_arg continuous_fst).mono fun x hx => ?_)).add
      g.continuous.continuousOn
    exact fun h => hx (hmem.2 h)
  obtain ⟨L, hL, hL'⟩ := h.exists_logarithm hι hr f hA
    (fun x _ => hexp _ x (by
      rw [Circle.exp_add, Circle.exp_arg, mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi,
        mul_one]))
    hB (fun x _ => hexp _ x (Circle.exp_arg _)) rfl rfl
  refine ⟨L, hL, fun t => sub_eq_zero.1 ((hL' t).trans ?_)⟩
  rw [hside p hp, hside q hq]
  ring

/-- **A knot around the circle is not presented** by parallel circles with both basepoints in one
annulus. -/
theorem not_isKnotDiagram_of_winding {H₁ H₂ : Set Space} {ι : AngleTorus → Space}
    (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂) {p q : AngleTorus} (hp : 0 < (p.1 : ℂ).im)
    (hq : 0 < (q.1 : ℂ).im) {K : Knot.Link (𝓡 3) Space 1} {n : ℤ} (hn : n ≠ 0)
    (hK : ∀ t, (K 0 t).2 = Circle.exp (n * t)) :
    ¬ IsKnotDiagram 1 1 H₁ H₂ (fun i => ι ∘ longitudeCurve 1 i)
      (fun i => ι ∘ longitudeCurve (Circle.exp π) i) (fun _ => ι p) (fun _ => ι q) K := fun h => by
  obtain ⟨L, hL, hL'⟩ := exists_periodic_logarithm hι hr hp hq h ⟨fun x => x.2, continuous_snd⟩
  obtain ⟨k, -, hk⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected isPreconnected_univ
    L.continuous.continuousOn (continuous_const_mul (n : ℝ)).continuousOn
    fun t _ => (hL t).symm.trans (hK t)
  have h1 := hk (0 + 2 * π) (mem_univ _)
  have h2 := hk 0 (mem_univ _)
  rw [hL' 0] at h1
  have h3 : (n : ℝ) * (2 * π) = 0 := by linarith
  exact hn (by simpa [Real.pi_ne_zero] using h3)

end FloerAnalysis.SphereCircleKnot

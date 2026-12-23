/-
The exterior of the great circle as a circle times a disc, and spinor lifts of its fields.
-/
import Canon.Lemmas.EulerStructure.DistinguishedField
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Topology.SpinorTurn

/-!
# Fields without zeros on the exterior of the great circle

The exterior `|z₂|² ≥ 1/2` of the standard tube of the great circle is the product of the circle
of `z₂ / |z₂|` with the disc of `√2 z₁`.  Read in the quaternion frame, a field without zeros on
it is a map to `ℝ × ℂ` without zeros, and this map lifts to spinors on the whole exterior.

## Main results

* `Manifold3.ChargeDetermined.exteriorPoint`: the parametrization.
* `Manifold3.ChargeDetermined.exists_exterior_spinor`: the lift.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Metric PoleDegree

noncomputable section

namespace Manifold3.ChargeDetermined

open Knot.SphereTube UnknotSurgery

/-- A vector of `ℝ³` as a pair in `ℝ × ℂ`. -/
def pairOf : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ where
  toFun a := (a 0, (a 1 : ℂ) + (a 2 : ℂ) * Complex.I)
  map_add' a b := by
    refine Prod.ext (by simp) ?_
    simp
    ring
  map_smul' r a := by
    refine Prod.ext (by simp) ?_
    simp
    ring

/-- The coordinates of a tangent vector of the sphere in the quaternion frame, in `ℝ × ℂ`. -/
def fieldCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ × ℂ :=
  pairOf.comp (Manifold.quatFrame x).symm.toLinearMap

/-- The coordinates vanish exactly on the zero vector. -/
theorem fieldCoord_eq_zero_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {v : TangentSpace (𝓡 3) x} : fieldCoord x v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  set a := (Manifold.quatFrame x).symm v with ha
  have h' : pairOf a = 0 := h
  have h0 : a 0 = 0 := congrArg Prod.fst h'
  have h1 := congrArg (fun p : ℝ × ℂ => p.2.re) h'
  have h2 := congrArg (fun p : ℝ × ℂ => p.2.im) h'
  simp [pairOf] at h1 h2
  refine (Manifold.quatFrame x).symm.map_eq_zero_iff.1 ?_
  rw [← ha]
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- The coordinates are continuous in the image of the vector in `ℝ⁴`. -/
theorem continuousOn_fieldCoord {X : Type*} [TopologicalSpace X] {K : Set X}
    {γ : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {v : ∀ a, TangentSpace (𝓡 3) (γ a)} (hγ : ContinuousOn γ K)
    (hv : ContinuousOn (fun a => mvfderiv (𝓡 3)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (γ a) (v a)) K) :
    ContinuousOn (fun a => fieldCoord (γ a) (v a)) K := by
  have hj : ∀ i : Fin 3, ContinuousOn (fun a => (Manifold.quatFrame (γ a)).symm (v a) i) K :=
    fun i => by
      simp only [Manifold.quatFrame_symm_apply]
      exact hv.inner (Manifold.continuous_quatMul.comp_continuousOn
        ((continuous_subtype_val.comp_continuousOn hγ).prodMk continuousOn_const))
  exact ((hj 0).prodMk ((Complex.continuous_ofReal.comp_continuousOn (hj 1)).add
    ((Complex.continuous_ofReal.comp_continuousOn (hj 2)).mul
      (continuousOn_const (c := Complex.I))))).congr fun _ _ => rfl

/-- The coordinates of a continuous field along a map are continuous. -/
theorem continuousOn_fieldCoord_comp {X : Type*} [TopologicalSpace X] {K : Set X}
    {F : X → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {γ : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hγ : ContinuousOn γ K)
    (hF : ContinuousOn (fun a => (⟨γ a, F a (γ a)⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) K) :
    ContinuousOn (fun a => fieldCoord (γ a) (F a (γ a))) K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hT : Continuous (tangentMap (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))) :=
    ContMDiff.continuous_tangentMap (n := ∞) contMDiff_coe_sphere (by simp)
  exact continuousOn_fieldCoord hγ ((((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous).comp hT)).comp_continuousOn hF)

/-- The coordinates of a field with profiles. -/
theorem fieldCoord_torusField (A B C : ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    fieldCoord x (torusField A B C x) =
      (A (sndSq x) * (1 - sndSq x) - C (sndSq x) * sndSq x,
        ((B (sndSq x) : ℂ) + ((A (sndSq x) + C (sndSq x) : ℝ) : ℂ) * Complex.I) *
          (wCoord x * conj (zCoord x))) := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four x
  rw [torusField, fieldCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · simp [pairOf, torusCoeff, fstRotCoeff, sndRotCoeff, radialCoeff, sndSq] at h ⊢
    linear_combination A ((x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) * h
  · apply Complex.ext <;>
      simp [pairOf, torusCoeff, fstRotCoeff, sndRotCoeff, radialCoeff, zCoord, wCoord] <;> ring

/-! ### The parametrization of the exterior -/

/-- The value of `Q` in the second complex coordinate. -/
theorem sndSq_eq_norm_sq (y : EuclideanSpace ℝ (Fin 4)) : sndSq y = ‖wCoord y‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sndSq, wCoord]
  ring

/-- The modulus of the first coordinate of a point of the sphere. -/
theorem norm_zCoord_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖zCoord x‖ ^ 2 = 1 - sndSq x := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four x
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sndSq, zCoord]
  linarith

/-- The point of the exterior with `z₂ / |z₂| = c` and `√2 z₁` the retraction of `ζ` to the
disc. -/
def exteriorPoint (p : Circle × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨ofCoords (((Real.sqrt 2)⁻¹ : ℝ) * CircleLog.retract p.2)
      ((Real.sqrt (1 - ‖CircleLog.retract p.2‖ ^ 2 / 2) : ℝ) * (p.1 : ℂ)), by
    have h1 : ‖CircleLog.retract p.2‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (CircleLog.retract_mem p.2)
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq,
      zCoord_ofCoords, wCoord_ofCoords, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Circle.norm_coe, mul_one, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      inv_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (show 0 ≤ 1 - ‖CircleLog.retract p.2‖ ^ 2 / 2 by
        nlinarith [norm_nonneg (CircleLog.retract p.2)])]
    ring⟩

/-- The parametrization of the exterior is continuous. -/
theorem continuous_exteriorPoint : Continuous exteriorPoint := by
  refine Continuous.subtype_mk ?_ _
  have hz : Continuous fun p : Circle × ℂ =>
      ((Real.sqrt 2)⁻¹ : ℝ) * CircleLog.retract p.2 :=
    continuous_const.mul (CircleLog.continuous_retract.comp continuous_snd)
  have hw : Continuous fun p : Circle × ℂ =>
      ((Real.sqrt (1 - ‖CircleLog.retract p.2‖ ^ 2 / 2) : ℝ) : ℂ) * (p.1 : ℂ) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
      (((CircleLog.continuous_retract.comp continuous_snd).norm.pow 2).div_const 2)))).mul
      (continuous_subtype_val.comp continuous_fst)
  have ho : Continuous fun q : ℂ × ℂ => ofCoords q.1 q.2 := by
    unfold ofCoords
    fun_prop
  exact ho.comp (hz.prodMk hw)

/-- The second complex coordinate of a point of the parametrization. -/
theorem wCoord_exteriorPoint (p : Circle × ℂ) :
    wCoord (exteriorPoint p) =
      (Real.sqrt (1 - ‖CircleLog.retract p.2‖ ^ 2 / 2) : ℝ) * (p.1 : ℂ) :=
  wCoord_ofCoords _ _

/-- The first complex coordinate of a point of the parametrization. -/
theorem zCoord_exteriorPoint (p : Circle × ℂ) :
    zCoord (exteriorPoint p) = ((Real.sqrt 2)⁻¹ : ℝ) * CircleLog.retract p.2 :=
  zCoord_ofCoords _ _

/-- The value of `Q` at a point of the parametrization. -/
theorem sndSq_exteriorPoint (p : Circle × ℂ) :
    sndSq (exteriorPoint p) = 1 - ‖CircleLog.retract p.2‖ ^ 2 / 2 := by
  have h1 : ‖CircleLog.retract p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 (CircleLog.retract_mem p.2)
  rw [sndSq_eq_norm_sq, wCoord_exteriorPoint, norm_mul, Complex.norm_real, Circle.norm_coe,
    mul_one, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by nlinarith [norm_nonneg (CircleLog.retract p.2)])]

/-- The parametrization takes its values in the exterior. -/
theorem exteriorPoint_mem (p : Circle × ℂ) : exteriorPoint p ∈ (tube 0).exterior := by
  have h1 : ‖CircleLog.retract p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 (CircleLog.retract_mem p.2)
  rw [mem_exterior_tube_iff, sndSq_exteriorPoint]
  nlinarith [norm_nonneg (CircleLog.retract p.2)]

/-- The coordinates `(z₂ / |z₂|, √2 z₁)` of a point off the great circle. -/
def exteriorCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle × ℂ :=
  (Circle.exp (Complex.arg (wCoord x)), (Real.sqrt 2 : ℝ) * zCoord x)

/-- The point of the circle with the argument of `w` is the phase of `w`. -/
theorem circleExp_arg {w : ℂ} (hw : w ≠ 0) :
    (Circle.exp (Complex.arg w) : ℂ) = phase w := by
  rw [phase, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), Circle.coe_exp,
    mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The coordinates are continuous off the great circle. -/
theorem continuousOn_exteriorCoord :
    ContinuousOn exteriorCoord
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | wCoord x ≠ 0} := by
  have hw : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => wCoord x :=
    contDiff_wCoord.continuous.comp continuous_subtype_val
  refine ContinuousOn.prodMk ?_
    ((continuous_const.mul (contDiff_zCoord.continuous.comp continuous_subtype_val)).continuousOn)
  refine (Topology.IsInducing.subtypeVal (t := Metric.sphere (0 : ℂ) 1)).continuousOn_iff.2 ?_
  have hph : ContinuousOn
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => phase (wCoord x))
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | wCoord x ≠ 0} := fun x hx =>
    (ContinuousAt.comp (g := phase)
      (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => wCoord x)
      (contDiffAt_phase hx).continuousAt hw.continuousAt).continuousWithinAt
  exact hph.congr fun x hx => circleExp_arg hx

/-- The second complex coordinate has no zeros on the exterior. -/
theorem wCoord_ne_zero_of_mem {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ (tube 0).exterior) : wCoord x ≠ 0 := fun h => by
  have := (mem_exterior_tube_iff 0 x).1 hx
  rw [sndSq_eq_norm_sq, h] at this
  norm_num at this

/-- On the exterior the coordinates invert the parametrization. -/
theorem exteriorPoint_exteriorCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ (tube 0).exterior) : exteriorPoint (exteriorCoord x) = x := by
  have hq := (mem_exterior_tube_iff 0 x).1 hx
  have hn : ‖((Real.sqrt 2 : ℝ) : ℂ) * zCoord x‖ ^ 2 = 2 * (1 - sndSq x) := by
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt zero_le_two, norm_zCoord_sq]
  have hret : CircleLog.retract (exteriorCoord x).2 = (Real.sqrt 2 : ℝ) * zCoord x := by
    refine CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 ?_)
    change ‖((Real.sqrt 2 : ℝ) : ℂ) * zCoord x‖ ≤ 1
    nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) * zCoord x)]
  refine Subtype.ext ?_
  conv_rhs => rw [← ofCoords_zCoord_wCoord (x : EuclideanSpace ℝ (Fin 4))]
  change ofCoords _ _ = _
  congr 1
  · rw [hret, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 two_pos).ne', Complex.ofReal_one, one_mul]
  · have hw := wCoord_ne_zero_of_mem hx
    have hr : 1 - 2 * (1 - sndSq x) / 2 = ‖wCoord x‖ ^ 2 := by rw [← sndSq_eq_norm_sq]; ring
    rw [hret, hn, hr, Real.sqrt_sq (norm_nonneg _)]
    change (‖wCoord x‖ : ℂ) * (Circle.exp (Complex.arg (wCoord x)) : ℂ) = _
    rw [circleExp_arg hw, phase, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]

/-- The parametrization covers the exterior. -/
theorem range_exteriorPoint : range exteriorPoint = (tube 0).exterior :=
  Subset.antisymm (range_subset_iff.2 exteriorPoint_mem)
    fun _ hx => ⟨_, exteriorPoint_exteriorCoord hx⟩

/-- The exterior of the great circle is connected. -/
theorem isPreconnected_exterior : IsPreconnected (tube 0).exterior := by
  rw [← range_exteriorPoint]
  exact isPreconnected_range continuous_exteriorPoint

/-- **Spinors on the exterior.**  A field of the exterior without zeros lifts to spinors, in the
coordinates of the parametrization. -/
theorem exists_exterior_spinor (f : Circle × ℂ → ℝ × ℂ) (hf : Continuous f)
    (h0 : ∀ p, f p ≠ 0) (hret : ∀ c ζ, f (c, CircleLog.retract ζ) = f (c, ζ)) :
    ∃ S : Circle × ℂ → ℂ × ℂ, Continuous S ∧ ∀ p, IsSpinor (f p) (S p) ∧ S p ≠ 0 := by
  set e : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t) with he
  have hec : Continuous e := Circle.exp.continuous.comp (by fun_prop)
  have he1 : e 1 = e 0 := by simp [he]
  set K : Set (ℝ × ℂ) := Icc 0 1 ×ˢ closedBall 0 1 with hK
  obtain ⟨s, hs, hsx⟩ := exists_spinor (fun x => f (e x.1, x.2))
    (hf.comp ((hec.comp continuous_fst).prodMk continuous_snd)).continuousOn fun x _ => h0 _
  have hm0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, ((0 : ℝ), ζ) ∈ K :=
    fun ζ hζ => ⟨⟨le_rfl, zero_le_one⟩, hζ⟩
  have hm1 : ∀ ζ ∈ closedBall (0 : ℂ) 1, ((1 : ℝ), ζ) ∈ K :=
    fun ζ hζ => ⟨⟨zero_le_one, le_rfl⟩, hζ⟩
  have hs0 : ContinuousOn (fun ζ => s (0, ζ)) (closedBall 0 1) :=
    hs.comp (Continuous.continuousOn (by fun_prop)) hm0
  have hs1 : ContinuousOn (fun ζ => s (1, ζ)) (closedBall 0 1) :=
    hs.comp (Continuous.continuousOn (by fun_prop)) hm1
  set c : ℂ → ℂ := fun ζ => (conj (s (0, ζ)).1 * (s (1, ζ)).1 + conj (s (0, ζ)).2 * (s (1, ζ)).2) /
    ((s (0, ζ)).1 * conj (s (0, ζ)).1 + (s (0, ζ)).2 * conj (s (0, ζ)).2) with hc
  have hfac : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      s (1, ζ) = (c ζ * (s (0, ζ)).1, c ζ * (s (0, ζ)).2) := fun ζ hζ => by
    refine exists_factor (h0 (e 0, ζ)) (hsx _ (hm0 ζ hζ)).1 (hsx _ (hm0 ζ hζ)).2 ?_
    have := (hsx _ (hm1 ζ hζ)).1
    dsimp only at this
    rwa [he1] at this
  have hcc : ContinuousOn c (closedBall 0 1) :=
    (((Complex.continuous_conj.comp_continuousOn hs0.fst).mul hs1.fst).add
      ((Complex.continuous_conj.comp_continuousOn hs0.snd).mul hs1.snd)).div
      ((hs0.fst.mul (Complex.continuous_conj.comp_continuousOn hs0.fst)).add
        (hs0.snd.mul (Complex.continuous_conj.comp_continuousOn hs0.snd)))
      fun ζ hζ => sum_conj_ne_zero (hsx _ (hm0 ζ hζ)).2
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuousOn_log_closedBall c hcc fun ζ hζ h =>
    (hsx _ (hm1 ζ hζ)).2 (by rw [hfac ζ hζ, h]; simp)
  set μ : ℝ × ℂ → ℂ := fun x => Complex.exp (-((x.1 : ℂ) * l x.2)) with hμ
  have hμc : Continuous μ := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_fst).mul (hl.comp continuous_snd)).neg
  set s' : ℝ × ℂ → ℂ × ℂ := fun x => (μ x * (s x).1, μ x * (s x).2) with hs'
  have hs'c : ContinuousOn s' K :=
    (hμc.continuousOn.mul hs.fst).prodMk (hμc.continuousOn.mul hs.snd)
  have hs'x : ∀ x ∈ K, IsSpinor (f (e x.1, x.2)) (s' x) ∧ s' x ≠ 0 := fun x hx => by
    refine ⟨(hsx x hx).1.mul _, fun h => (hsx x hx).2 ?_⟩
    exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left (Complex.exp_ne_zero _))
      ((mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left (Complex.exp_ne_zero _))
  have hper : ∀ ζ ∈ closedBall (0 : ℂ) 1, s' (1, ζ) = s' (0, ζ) := fun ζ hζ => by
    have hne : c ζ ≠ 0 := fun h => (hsx _ (hm1 ζ hζ)).2 (by rw [hfac ζ hζ, h]; simp)
    simp only [hs', hμ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, Complex.exp_neg, hle ζ hζ, hfac ζ hζ]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp
  -- descend along the quotient map
  let q : Icc (0 : ℝ) 1 × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 :=
    fun a => (e a.1, a.2)
  have hqc : Continuous q :=
    (hec.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hqs : Function.Surjective q := by
    rintro ⟨z, ζ⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨(⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ζ),
      Prod.ext ?_ rfl⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
    change 2 * Real.pi * (θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋) = _
    push_cast
    field_simp
    ring
  have hquot : Topology.IsQuotientMap q :=
    (hqc.isClosedMap).isQuotientMap hqc hqs
  let F : Icc (0 : ℝ) 1 × closedBall (0 : ℂ) 1 → ℂ × ℂ := fun a => s' (a.1, a.2)
  have hF : Continuous F := hs'c.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun a => ⟨a.1.2, a.2.2⟩
  have hcongr : ∀ a b, q a = q b → F a = F b := by
    rintro ⟨⟨t, ht⟩, ζ⟩ ⟨⟨t', ht'⟩, ζ'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hd : t = t' + m := by
      have : (2 * Real.pi) * t = (2 * Real.pi) * (t' + m) := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have hlt : (-2 : ℝ) < m ∧ (m : ℝ) < 2 := ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
    have hm' : -2 < m ∧ m < 2 := by exact_mod_cast hlt
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · have : t = 0 ∧ t' = 1 := by push_cast at hd; constructor <;> linarith [ht.1, ht'.2]
      simp only [F, this.1, this.2]
      exact (hper _ ζ.2).symm
    · have : t = t' := by simpa using hd
      subst this
      rfl
    · have : t = 1 ∧ t' = 0 := by push_cast at hd; constructor <;> linarith [ht.2, ht'.1]
      simp only [F, this.1, this.2]
      exact hper _ ζ.2
  set G : Circle × closedBall (0 : ℂ) 1 → ℂ × ℂ := F ∘ Function.surjInv hqs with hG
  have hGq : G ∘ q = F := funext fun a => hcongr _ _ (Function.surjInv_eq hqs (q a))
  have hGc : Continuous G := hquot.continuous_iff.2 (hGq ▸ hF)
  refine ⟨fun p => G (p.1, ⟨CircleLog.retract p.2, CircleLog.retract_mem _⟩),
    hGc.comp (continuous_fst.prodMk (Continuous.subtype_mk
      (CircleLog.continuous_retract.comp continuous_snd) _)), fun p => ?_⟩
  obtain ⟨a, ha⟩ := hqs (p.1, ⟨CircleLog.retract p.2, CircleLog.retract_mem _⟩)
  dsimp only
  rw [← ha, show G (q a) = F a from congrFun hGq a]
  have h1 : e a.1 = p.1 := congrArg Prod.fst ha
  have h2 : (a.2 : ℂ) = CircleLog.retract p.2 := congrArg (fun x => ((x.2 : _) : ℂ)) ha
  have h3 := hs'x (a.1, a.2) ⟨a.1.2, a.2.2⟩
  dsimp only at h3
  rw [h1] at h3
  have hfp : f p = f (p.1, (a.2 : ℂ)) := by rw [h2, hret]
  rw [hfp]
  exact h3

end Manifold3.ChargeDetermined

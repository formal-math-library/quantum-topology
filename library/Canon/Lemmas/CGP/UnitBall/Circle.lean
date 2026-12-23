/-
A great circle through the poles of the equator of the 3-sphere, as a closed decorated cobordism.
-/
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.RoundSimilarity
import Canon.Lemmas.CGP.SphereCobordism
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.UnitBall.CoBall
import Canon.Lemmas.CGP.UnitBall.Halves

/-!
# The unknot through the two poles

The great circle on which the two middle coordinates of `ℝ⁴` vanish crosses the equator of the
3-sphere at the two points `(±1, 0, 0, 0)`.  Directed by `(v₃, 0, 0, -v₀)` at its point `v` and
framed by the second basis vector, it is the image of the round annulus under a rotation.  At an
odd level it is, coloured by `V_0`, a closed decorated cobordism with the zero class and with a
value of `Z` different from zero.

## Main definitions and results

* `CGP.UnitBall.spaceMap`, `CGP.UnitBall.image_ribbon`: figures read in `ℝ⁴`, and the image of
  a straight ribbon.
* `CGP.UnitBall.circleBand r I`: the band of the circle over a set of its points.
* `CGP.UnitBall.circleDrawing r`, `CGP.UnitBall.image_circleDrawing`: the rotated round annulus
  and its band.
* `CGP.UnitBall.circleCobordism`, `CGP.UnitBall.isValue_circleCobordism`: the closed decorated
  cobordism and a value of `Z` on it.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

namespace UnitBall

/-! ### Bands of the circle in `ℝ⁴` -/

/-- The points of the circle on which the two middle coordinates vanish. -/
def circlePoints : Set (EuclideanSpace ℝ (Fin 4)) :=
  {v | v 1 = 0 ∧ v 2 = 0 ∧ v 0 ^ 2 + v 3 ^ 2 = 1}

/-- The direction of the circle at the point `v`. -/
def circleVelocity (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[v 3, 0, 0, -(v 0)]

variable (r : ℕ) [NeZero r]

/-- The band of the circle over the points in `I`: coloured by `V_0`, directed by the velocity
and framed by the second basis vector. -/
def circleBand (I : Set (EuclideanSpace ℝ (Fin 4))) :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      WeightModuleB r) :=
  {z | ∃ v ∈ circlePoints ∩ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (v, a • circleVelocity v,
      b • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) + c • circleVelocity v,
      typicalModule r 0)}

variable {r}

omit [NeZero r] in
/-- The band over a union is the union of the bands. -/
theorem circleBand_union (I J : Set (EuclideanSpace ℝ (Fin 4))) :
    circleBand r (I ∪ J) = circleBand r I ∪ circleBand r J := by
  ext z
  constructor
  · rintro ⟨v, ⟨hv, hI | hJ⟩, h⟩
    exacts [Or.inl ⟨v, ⟨hv, hI⟩, h⟩, Or.inr ⟨v, ⟨hv, hJ⟩, h⟩]
  · rintro (⟨v, ⟨hv, hI⟩, h⟩ | ⟨v, ⟨hv, hJ⟩, h⟩)
    exacts [⟨v, ⟨hv, Or.inl hI⟩, h⟩, ⟨v, ⟨hv, Or.inr hJ⟩, h⟩]

omit [NeZero r] in
/-- A point, two vectors and a colour of space, moved to `ℝ⁴` by a map and its derivative. -/
def spaceMap (G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4))
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      WeightModuleB r :=
  (G z.1, fderiv ℝ G z.1 z.2.1, fderiv ℝ G z.1 z.2.2.1, z.2.2.2)

omit [NeZero r] in
/-- **The image of a straight ribbon.**  A map which carries the core into the circle, the
direction to a positive multiple of the velocity and the framing to a positive multiple of the
second basis vector, up to the velocity, carries the ribbon onto the band of the image of the
core. -/
theorem image_ribbon (G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ)
    (J : Set (EuclideanSpace ℝ (Fin 4))) (p w : ℝ → ℝ × ℝ × ℝ) (n : ℝ × ℝ × ℝ)
    (hJ : (fun s => G (p s)) '' I = circlePoints ∩ J)
    (hw : ∀ s ∈ I, ∃ a > (0 : ℝ), fderiv ℝ G (p s) (w s) = a • circleVelocity (G (p s)))
    (hn : ∀ s ∈ I, ∃ b > (0 : ℝ), ∃ c : ℝ, fderiv ℝ G (p s) n =
      b • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) +
        c • circleVelocity (G (p s))) :
    spaceMap G '' {z | ∃ s ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (p s, a • w s, b • n + c • w s, typicalModule r 0)} = circleBand r J := by
  ext y
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨α, hα, hα'⟩ := hw s hs
    obtain ⟨β, hβ, γ, hβ'⟩ := hn s hs
    refine ⟨G (p s), hJ ▸ mem_image_of_mem _ hs, a * α, mul_pos ha hα, b * β, mul_pos hb hβ,
      b * γ + c * α, ?_⟩
    simp only [spaceMap, map_add, map_smul, hα', hβ', smul_add, smul_smul, add_assoc, ← add_smul]
  · rintro ⟨v, hv, a, ha, b, hb, c, rfl⟩
    rw [← hJ] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    obtain ⟨α, hα, hα'⟩ := hw s hs
    obtain ⟨β, hβ, γ, hβ'⟩ := hn s hs
    refine ⟨(p s, (a / α) • w s, (b / β) • n + ((c - b / β * γ) / α) • w s, typicalModule r 0),
      ⟨s, hs, _, div_pos ha hα, _, div_pos hb hβ, _, rfl⟩, ?_⟩
    simp only [spaceMap, map_add, map_smul, hα', hβ', smul_add, smul_smul, add_assoc, ← add_smul,
      div_mul_cancel₀ _ hα.ne', div_mul_cancel₀ _ hβ.ne', add_sub_cancel]

/-- The point, the two vectors and the colour of a decorated point of the 3-sphere, in `ℝ⁴`. -/
def sphereLift
    (z : Σ x : (BordismB.sphere 2).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      WeightModuleB r :=
  (ballVal z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ballVal z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ballVal z.1 z.2.2.1, z.2.2.2)

/-- The differential of the coordinates of the 3-sphere is injective. -/
theorem injective_mfderiv_ballVal (y : (BordismB.sphere 2).carrier) :
    Function.Injective
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ballVal y) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp y (g := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) (f := s3Diffeo.symm)
    ((contMDiff_coe_sphere (n := 3) (m := 1) _).mdifferentiableAt (by simp))
    (s3Diffeo.symm.contMDiff.mdifferentiableAt (by simp))
  intro u v huv
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4)))
        (s3Diffeo.symm y) (mfderiv (𝓡∂ (2 + 1)) (𝓡 3) s3Diffeo.symm y u) =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4)))
        (s3Diffeo.symm y) (mfderiv (𝓡∂ (2 + 1)) (𝓡 3) s3Diffeo.symm y v) :=
    (DFunLike.congr_fun h u).symm.trans (huv.trans (DFunLike.congr_fun h v))
  exact ((s3Diffeo.symm.mfderivToContinuousLinearEquiv (by simp) y).injective
    (Manifold.injective_mfderiv_coe_sphere (s3Diffeo.symm y) h1))

omit [NeZero r] in
/-- A decorated point of the 3-sphere is determined by what it is in `ℝ⁴`. -/
theorem injective_sphereLift : Function.Injective (sphereLift (r := r)) := by
  rintro ⟨x, u, v, c⟩ ⟨y, u', v', c'⟩ h
  obtain rfl : x = y := ballVal_injective (congrArg Prod.fst h)
  have e2 : u = u' := injective_mfderiv_ballVal x (congrArg (fun z => z.2.1) h)
  have e3 : v = v' := injective_mfderiv_ballVal x (congrArg (fun z => z.2.2.1) h)
  have e4 : c = c' := congrArg (fun z => z.2.2.2) h
  rw [e2, e3, e4]

omit [NeZero r] in
/-- The image in `ℝ⁴` of a figure of space carried into the 3-sphere by a chart. -/
theorem image_sphereLift_ofChart (φ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier)
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ) (F : Figure (WeightModuleB r)) :
    sphereLift '' (ManifoldFigure.ofChart φ F).1 = spaceMap (ballVal ∘ φ) '' F.1 := by
  rw [ManifoldFigure.ofChart, image_image]
  refine image_congr fun z _ => ?_
  have h := mfderiv_comp z.1 (g := ballVal) (f := φ)
    (contMDiff_ballVal.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  simp only [sphereLift, spaceMap, h]
  rfl

/-! ### The rotated round annulus -/

/-- A curve in `ℝ⁴` whose coordinates have derivatives has the vector of these derivatives as its
derivative. -/
theorem hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ} (h₀ : HasDerivAt f₀ d₀ t)
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s => (!₂[f₀ s, f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 4)))
      !₂[d₀, d₁, d₂, d₃] t := by
  have h : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s]) ![d₀, d₁, d₂, d₃] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simpa
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The rotation `(v₀, v₁, v₂, v₃) ↦ (v₁, v₂, -v₃, v₀)` of `ℝ⁴`, as a linear map with inverse. -/
def circleTurnLinear : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[v 1, v 2, -(v 3), v 0]
  invFun v := !₂[v 3, v 0, v 1, -(v 2)]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' a v := by
    ext i
    fin_cases i <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

/-- The rotation as an isometry. -/
def circleTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearEquiv := circleTurnLinear
  norm_map' v := by
    simp only [circleTurnLinear, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
    ring_nf

/-- The coordinates of a rotated point. -/
theorem circleTurn_apply (v : EuclideanSpace ℝ (Fin 4)) :
    circleTurn v = !₂[v 1, v 2, -(v 3), v 0] := rfl

/-- The rotation has positive determinant. -/
theorem det_circleTurn_pos :
    0 < LinearMap.det (circleTurn.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (circleTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, circleTurn, circleTurnLinear]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The rotation as a diffeomorphism of the 3-sphere. -/
def circleRotation : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  have _hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  ⟨Manifold.sphereEquiv circleTurn,
    (Manifold.contMDiff_sphereEquiv (n := 3) circleTurn).of_le le_top,
    (Manifold.contMDiff_sphereEquiv (n := 3) circleTurn.symm).of_le le_top⟩

/-- The rotation preserves the orientation of the 3-sphere. -/
theorem preserves_circleRotation :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) circleRotation :=
  (Manifold.preserves_sphereEquiv_iff 3 circleTurn).2 det_circleTurn_pos

variable (r) in
/-- The drawing of the circle coloured by `V_0`: the round annulus, made round on the great
circle by a similarity and rotated. -/
def circleDrawing : InManifold.Drawing (WeightModuleB r) (BordismB.sphere 2).orientation :=
  (((sphereDrawing (Diagram.roundAnnulus (typicalModule r 0) true)).mapDiffeomorph roundSimilarity
      preserves_roundSimilarity).mapDiffeomorph circleRotation
        preserves_circleRotation).mapDiffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    preserves_diffeomorph_overHalfSpace_sphere

/-- The chart of the drawing in `ℝ⁴`. -/
theorem ballVal_circleDrawing_chart (p : ℝ × ℝ × ℝ) :
    ballVal ((circleDrawing r).chart p) =
      circleTurn (roundChart p : EuclideanSpace ℝ (Fin 4)) :=
  (show ballVal ((circleDrawing r).chart p) =
      circleTurn (roundSimilarity (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) :
        EuclideanSpace ℝ (Fin 4)) from rfl).trans (by rw [roundSimilarity_stereoInv])

/-- The point of the circle at the parameter `s` of the round annulus. -/
theorem ballVal_circleDrawing_roundStrand (s : ℝ) :
    ballVal ((circleDrawing r).chart (roundStrand s)) =
      !₂[Real.sin (2 * Real.pi * s), 0, 0, Real.cos (2 * Real.pi * s)] := by
  have hn : ‖Knot.unknotCurve (2 * Real.pi * s)‖ = 1 := by
    rw [Knot.unknotCurve, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  rw [ballVal_circleDrawing_chart, roundChart_roundStrand, Knot.stereoInv_apply, hn,
    circleTurn_apply]
  ext i
  fin_cases i <;> simp [Knot.unknotCurve] <;> ring

/-- The round annulus covers the circle. -/
theorem image_roundStrand_eq :
    (fun s => ballVal ((circleDrawing r).chart (roundStrand s))) '' Icc 0 1 =
      circlePoints ∩ univ := by
  rw [inter_univ]
  ext v
  constructor
  · rintro ⟨s, -, rfl⟩
    simp only [ballVal_circleDrawing_roundStrand]
    refine ⟨rfl, rfl, ?_⟩
    simp [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
  · rintro ⟨h1, h2, h3⟩
    let z : ℂ := ⟨v 3, v 0⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      show v 3 * v 3 + v 0 * v 0 = 1
      linarith [h3]
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
    refine ⟨Int.fract (z.arg / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have he : 2 * Real.pi * Int.fract (z.arg / (2 * Real.pi)) =
        z.arg - ⌊z.arg / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Int.fract]
      field_simp
    simp only [ballVal_circleDrawing_roundStrand, he, Real.sin_sub_int_mul_two_pi,
      Real.cos_sub_int_mul_two_pi, Complex.sin_arg, Complex.cos_arg hz0, hz, div_one]
    ext i
    fin_cases i <;> simp [z, h1, h2]

variable (r) in
/-- The chart of the drawing is smooth on all of space. -/
theorem contMDiff_circleDrawing_chart :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (circleDrawing r).chart :=
  contMDiffOn_univ.1 (circleDrawing r).contMDiffOn_chart

/-- **The band of the circle.**  The figure of the drawing is the band of the whole circle. -/
theorem image_circleDrawing :
    sphereLift '' (ManifoldFigure.ofChart (circleDrawing r).chart
      (circleDrawing r).diagram.figure).1 = circleBand r univ := by
  rw [image_sphereLift_ofChart _ (contMDiff_circleDrawing_chart r)]
  have hG : ∀ p : ℝ × ℝ × ℝ, DifferentiableAt ℝ (ballVal ∘ (circleDrawing r).chart) p := fun p =>
    (contMDiff_ballVal.comp (contMDiff_circleDrawing_chart r)).contDiff.differentiable (by simp) p
  have hset : (circleDrawing r).diagram.figure.1 =
      {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (roundStrand s, a • deriv roundStrand s,
          b • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + c • deriv roundStrand s, typicalModule r 0)} := by
    have ho : ∀ a : ℝ, a * outward true = a := fun a => by simp [outward]
    ext z
    constructor
    · rintro ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨s, hs, a, ha, b, hb, c, ?_⟩
      change (roundStrand s, (a * outward true) • deriv roundStrand s, _, _) = _
      rw [ho]
      rfl
    · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨(0 : Fin 1), s, hs, a, ha, b, hb, c, ?_⟩
      change _ = (roundStrand s, (a * outward true) • deriv roundStrand s, _, _)
      rw [ho]
      rfl
  rw [hset]
  refine image_ribbon _ _ _ _ _ _ image_roundStrand_eq (fun s _ => ?_) fun s _ => ?_
  · refine ⟨2 * Real.pi, by positivity, ?_⟩
    have h1 : HasDerivAt (fun t => (ballVal ∘ (circleDrawing r).chart) (roundStrand t))
        (fderiv ℝ (ballVal ∘ (circleDrawing r).chart) (roundStrand s) (deriv roundStrand s)) s :=
      (hG _).hasFDerivAt.comp_hasDerivAt s
        (contDiff_roundStrand.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun t => (ballVal ∘ (circleDrawing r).chart) (roundStrand t))
        ((2 * Real.pi) • circleVelocity (ballVal ((circleDrawing r).chart (roundStrand s)))) s := by
      have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      have h := hasDerivAt_vec4 ((Real.hasDerivAt_sin _).comp s hl)
        (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_const s (0 : ℝ))
        ((Real.hasDerivAt_cos _).comp s hl)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ballVal_circleDrawing_roundStrand t)
      rw [ballVal_circleDrawing_roundStrand, circleVelocity]
      ext i
      fin_cases i <;> simp <;> ring
    exact h1.unique h2
  · refine ⟨4, by norm_num, 0, ?_⟩
    have hl : HasDerivAt (fun t : ℝ => roundStrand s + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (1 : ℝ))).const_add
        (roundStrand s)
    have h1 : HasDerivAt
        (fun t : ℝ => (ballVal ∘ (circleDrawing r).chart)
          (roundStrand s + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
        (fderiv ℝ (ballVal ∘ (circleDrawing r).chart) (roundStrand s) (0, 0, 1)) 0 :=
      (hG _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    set θ := 2 * Real.pi * s with hθ
    have e : ∀ t : ℝ, roundScale (roundStrand s + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
        !₂[Real.cos θ, Real.sin θ, 4 * t] := fun t => by
      rw [roundScale, Skein.ofCoords3_apply]
      ext i
      fin_cases i <;> simp [roundStrand, hθ]
    have hden : HasDerivAt (fun t : ℝ => (1 + 16 * t ^ 2) + 1) 0 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 16).const_add 1).add_const 1
    have hn₁ : HasDerivAt (fun t : ℝ => 2 * (4 * t)) 8 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).const_mul 4).const_mul 2).congr_deriv ?_
      norm_num
    have hn₂ : HasDerivAt (fun t : ℝ => 1 + 16 * t ^ 2 - 1) 0 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 16).const_add 1).sub_const 1
    have hne : (1 + 16 * (0 : ℝ) ^ 2) + 1 ≠ 0 := by norm_num
    have h2 := hasDerivAt_vec4
      ((hasDerivAt_const (0 : ℝ) (2 * Real.sin θ)).fun_div hden hne)
      (hn₁.fun_div hden hne) (hn₂.fun_div hden hne).fun_neg
      ((hasDerivAt_const (0 : ℝ) (2 * Real.cos θ)).fun_div hden hne)
    refine h1.unique ((h2.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
    · ext i
      fin_cases i <;> norm_num
    · show ballVal ((circleDrawing r).chart _) = _
      rw [ballVal_circleDrawing_chart, roundChart, e, Knot.stereoInv_apply, circleTurn_apply,
        Knot.norm_sq_eq_sum_three]
      have hcs := Real.cos_sq_add_sin_sq θ
      ext i
      fin_cases i <;> simp [hcs, mul_pow] <;> ring_nf

/-! ### The closed decorated cobordism -/

/-- At an odd level the colour of the circle has degree zero. -/
theorem hasDegree_zero_circleDrawing (hr : Odd r)
    (ρ : Fin (circleDrawing r).diagram.graph.ribbons) :
    WeightModuleB.hasDegree r 0 ((circleDrawing r).diagram.colouring.ribbon ρ) := by
  have hd := (sphereRightMark r).hasDegree
  rwa [sphereRightMark_degree_eq_zero hr] at hd

/-- Every component of the 3-sphere meets the projective colour of the circle. -/
theorem admissible_circleDrawing (y : (BordismB.sphere 2).carrier) :
    ∃ (ρ : Fin (circleDrawing r).diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      (circleDrawing r).chart ((circleDrawing r).diagram.strand ρ s) ∈ connectedComponent y ∧
      Projective ((circleDrawing r).diagram.colouring.ribbon ρ) :=
  ⟨(0 : Fin 1), 1 / 2, by norm_num,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,
    WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)⟩

variable (r) in
/-- The 3-sphere with the circle coloured by `V_0`, the zero class and the weight `0`, as a
decorated cobordism between empty surfaces, at an odd level. -/
def circleCobordism (hr : Odd r) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  DecoratedCobordism.ofClosed (E := DecoratedSurface.empty r) (E' := DecoratedSurface.empty r)
    (BordismB.sphere 2) (circleDrawing r) (hasDegree_zero_circleDrawing hr)
    admissible_circleDrawing 0

/-- A value of `Z` on the circle is `η d(0)`. -/
theorem isValue_circleCobordism (hr : Odd r) (hr2 : 2 ≤ r) :
    (circleCobordism r hr).IsValue (eta r * modifiedDim r 0) := by
  have h4 : ¬ 4 ∣ r := fun h => by
    obtain ⟨n, rfl⟩ := hr
    omega
  have hP := (((isSurgeryPresentation_sphereGraph
      (Diagram.roundAnnulus (typicalModule r 0) true) (fun i : Fin 0 => i.elim0)).comp_diffeomorph
      roundSimilarity preserves_roundSimilarity).comp_diffeomorph circleRotation
        preserves_circleRotation).comp_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    preserves_diffeomorph_overHalfSpace_sphere
  have hg : (circleDrawing r).graph =
      (((sphereGraph (Diagram.roundAnnulus (typicalModule r 0) true)).mapDiffeomorph roundSimilarity
        preserves_roundSimilarity).mapDiffeomorph circleRotation
          preserves_circleRotation).mapDiffeomorph
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      preserves_diffeomorph_overHalfSpace_sphere := by
    refine (InManifold.Drawing.mapDiffeomorph_graph
      (((sphereDrawing (Diagram.roundAnnulus (typicalModule r 0) true)).mapDiffeomorph
        roundSimilarity preserves_roundSimilarity).mapDiffeomorph circleRotation
          preserves_circleRotation) _ _).trans ?_
    refine congrArg (fun T => InManifold.mapDiffeomorph T
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      preserves_diffeomorph_overHalfSpace_sphere) ?_
    refine (InManifold.Drawing.mapDiffeomorph_graph ((sphereDrawing _).mapDiffeomorph
      roundSimilarity preserves_roundSimilarity) _ _).trans ?_
    exact congrArg (fun T => InManifold.mapDiffeomorph T circleRotation preserves_circleRotation)
      (InManifold.Drawing.mapDiffeomorph_graph (sphereDrawing _) _ _)
  rw [← hg] at hP
  have hc : IsCompatible r ((circleDrawing r).graph.mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop) 0 :=
    isCompatible_zero_mapDiffeomorph (circleDrawing r) (hasDegree_zero_circleDrawing hr) _ _
  have hα : (∀ n : ℤ, (0 : ℂ) ≠ n) ∨ ∃ n : ℤ, (0 : ℂ) = n * r := Or.inr ⟨0, by simp⟩
  have hv := isSurgeryValue_zero_of_emptyTube h4 hc
    (hP.comp_diffeomorph (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop)
    ⟨(0 : Fin 1), WeightModuleB.projective_typicalModule hα⟩
    (isRenormalizedValue_roundAnnulus_typical hr2 hα)
  have h := DecoratedCobordism.isValue_ofClosed hr2 h4 (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r) (BordismB.sphere 2) (circleDrawing r)
    (hasDegree_zero_circleDrawing hr) admissible_circleDrawing 0 (v := modifiedDim r 0) (Or.inl hv)
  rwa [bettiNumber_one_of_simplyConnectedSpace, map_zero, pow_zero, mul_one, zpow_zero,
    one_mul] at h

end UnitBall

end CGP

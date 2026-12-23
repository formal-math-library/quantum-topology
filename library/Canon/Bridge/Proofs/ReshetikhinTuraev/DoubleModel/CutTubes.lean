/-
The tubes about the cut circles and the surgery onto the double along them.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.ClosedTransfer
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.CutModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.ExchangeReparam
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# The tubes about the cut circles

The tubes about the circles of the standard double, read with the cutting plane `y = 0` and the
circles run as `Canon.cutCircle`, have the framing numbers of the circles framed in their planes,
and surgery along them gives the standard double.

## Main definitions

* `Canon.DoubleModel.cutTube`.

## Main results

* `Canon.DoubleModel.hasTubeFramings_cutTube`,
  `Canon.DoubleModel.isSurgeryGluing_cutCircles`.
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.DoubleModel

open SolidTorus (coverManifoldOrientation)
open Link (tubeCover)

variable (g : ℕ)

/-- The tube about a cut circle. -/
def cutTube (i : Fin g) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  cutSpace.symm (ofSphereThree (sphereTube g i (tubeCover (turnTube p))))

theorem sphereTube_ne_northPole (i : Fin g) (q : Circle × ℂ) :
    sphereTube g i q ≠ SphereThree.northPole :=
  circleTube_ne_northPole (tubeRadius_pos g) (abs_sphereCentre_add_tubeRadius_le i) q

theorem toSphereThree_cutTube (i : Fin g) (p : ℝ × ℂ) :
    toSphereThree (cutTube g i p) = cutTurn.symm (sphereTube g i (tubeCover (turnTube p))) := by
  rw [← cutTurn.symm_apply_apply (toSphereThree (cutTube g i p)), cutTurn_toSphereThree, cutTube,
    ContinuousLinearEquiv.apply_symm_apply, toSphereThree_ofSphereThree (sphereTube_ne_northPole g i _)]

/-- The tubes read in the sphere form a system of tubes. -/
theorem isTubeSystem_sphereTube :
    IsTubeSystem fun i => (sphereTube g i ∘ tubeCover) ∘ turnTube :=
  (isFramedLinkTubes_sphereTube g).isTubeSystem_tubeCover.turn

/-- The tubes about the cut circles form a system of tubes. -/
theorem isTubeSystem_cutTube : IsTubeSystem (cutTube g) := by
  have h := (isTubeSystem_sphereTube g).ofSphereThree fun i p => sphereTube_ne_northPole g i _
  exact h.comp (U := univ) (fun _ _ => mem_univ _)
    (fun x _ => cutSpace.symm.toDiffeomorph.isLocalDiffeomorph x) cutSpace.symm.injective.injOn

/-- The tube along real longitudes runs on circles. -/
theorem cutTube_real (i : Fin g) (t x : ℝ) :
    cutTube g i (t, x) =
      cutCircle (sphereCentre g i + tubeRadius g * (x / √(1 + x ^ 2)))
        √(1 - (sphereCentre g i + tubeRadius g * (x / √(1 + x ^ 2))) ^ 2) t := by
  have hε := tubeRadius_pos g
  have hc := abs_sphereCentre_add_tubeRadius_le i
  set c := sphereCentre g i
  set a := c + tubeRadius g * (x / √(1 + x ^ 2)) with ha
  have hd : discPoint c (tubeRadius g) ((x : ℂ)) = a := by
    rw [discPoint, OpenPartialHomeomorph.univUnitBall_apply, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, ha]
    simp [Complex.real_smul, div_eq_inv_mul]
  have ha2 : 0 ≤ 1 - a ^ 2 := by
    have := normSq_discPoint_lt_one hε hc (x : ℂ)
    rw [hd, normSq_ofReal] at this
    nlinarith
  set s := √(1 - a ^ 2) with hsdef
  have hs : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha2
  have hS : sqLength (cutSpace (cutCircle a s t)) = 1 := by
    simp [sqLength, cutSpace_apply, cutCircle]
    linear_combination hs + s ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have key : sphereTube g i (tubeCover (turnTube (t, (x : ℂ)))) =
      toSphereThree (cutSpace (cutCircle a s t)) := by
    refine ext_coords ?_ ?_
    · rw [sphereTube, uCoord_circleTube hε hc]
      show discPoint c (tubeRadius g) (conj (x : ℂ)) = _
      rw [Complex.conj_ofReal, hd]
      refine Complex.ext ?_ ?_ <;> simp [uCoord, toSphereThree, SphereThree.mk', hS]
      simp [cutSpace_apply, cutCircle]
      ring
    · rw [sphereTube, fibreCoord_circleTube hε hc]
      show √(1 - normSq (discPoint c (tubeRadius g) (conj (x : ℂ)))) •
        ((Circle.exp (2 * Real.pi * -t) : Circle) : ℂ) = _
      rw [Complex.conj_ofReal, hd, normSq_ofReal, ← sq, ← hsdef]
      rw [show ((Circle.exp (2 * Real.pi * -t) : Circle) : ℂ) =
          ⟨Real.cos (2 * Real.pi * -t), Real.sin (2 * Real.pi * -t)⟩ from
        Complex.ext (by rw [Circle.coe_exp, exp_ofReal_mul_I_re])
          (by rw [Circle.coe_exp, exp_ofReal_mul_I_im])]
      refine Complex.ext ?_ ?_ <;>
        simp [fibreCoord, toSphereThree, SphereThree.mk', hS] <;>
        simp [cutSpace_apply, cutCircle, mul_neg] <;> ring
  rw [cutTube, key, ofSphereThree_toSphereThree, ContinuousLinearEquiv.symm_apply_apply]

/-- The cores are the cut circles. -/
theorem cutTube_zero (i : Fin g) (t : ℝ) :
    cutTube g i (t, 0) = (cutCircles (cutAxis g)).curve i t := by
  have h := cutTube_real g i t 0
  simp only [zero_div, mul_zero, add_zero, ofReal_zero] at h
  exact h

/-- The tubes about the cut circles are open tubes about them. -/
theorem isOpenTubeFamily_cutTube :
    (cutCircles (cutAxis g)).toLink.IsOpenTubeFamily (cutTube g) where
  smooth := (isTubeSystem_cutTube g).contDiff
  periodic := (isTubeSystem_cutTube g).periodic
  deriv_bijective := (isTubeSystem_cutTube g).bijective_fderiv
  eq_imp := (isTubeSystem_cutTube g).eq_imp
  core := cutTube_zero g

/-- The velocity of the tubes across their cores. -/
theorem tubeVector_cutTube (i : Fin g) (t : ℝ) :
    Link.tubeVector (L := (cutCircles (cutAxis g)).toLink) (cutTube g) i t =
      !₂[tubeRadius g,
        -(-(sphereCentre g i * tubeRadius g / √(1 - sphereCentre g i ^ 2)) *
          Real.sin (2 * Real.pi * t)),
        -(-(sphereCentre g i * tubeRadius g / √(1 - sphereCentre g i ^ 2)) *
          Real.cos (2 * Real.pi * t))] := by
  set c := sphereCentre g i
  set ε := tubeRadius g
  have h1 : HasDerivAt (fun x : ℝ => cutTube g i (t, (x : ℂ)))
      (fderiv ℝ (cutTube g i) (t, 0) (0, 1)) 0 := by
    have hc : HasDerivAt (fun x : ℝ => (t, (x : ℂ))) ((0 : ℝ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have := (((isTubeSystem_cutTube g).contDiff i).differentiable (by simp)
      (t, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0 hc
    simpa [Function.comp_def] using this
  have ha : HasDerivAt (fun x : ℝ => c + ε * (x / √(1 + x ^ 2))) ε 0 := by
    have hq : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) 0 0 :=
      ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt (by simp)).congr_deriv (by simp)
    exact ((((hasDerivAt_id (0 : ℝ)).div hq (by simp)).const_mul ε).const_add c).congr_deriv
      (by simp)
  have hs : HasDerivAt (fun x : ℝ => √(1 - (c + ε * (x / √(1 + x ^ 2))) ^ 2))
      (-(c * ε / √(1 - c ^ 2))) 0 := by
    refine (((ha.pow 2).const_sub 1).sqrt ?_).congr_deriv ?_
    · simpa using (one_sub_sq_sphereCentre_pos g i).ne'
    · simp
      field_simp
  refine h1.unique ?_
  simp only [cutTube_real]
  set v : EuclideanSpace ℝ (Fin 3) := !₂[ε, -(-(c * ε / √(1 - c ^ 2)) *
    Real.sin (2 * Real.pi * t)), -(-(c * ε / √(1 - c ^ 2)) * Real.cos (2 * Real.pi * t))] with hv
  have hj : ∀ j : Fin 3, HasDerivAt (fun x : ℝ => cutCircle (c + ε * (x / √(1 + x ^ 2)))
      √(1 - (c + ε * (x / √(1 + x ^ 2))) ^ 2) t j) (v j) 0 := fun j => by
    fin_cases j
    · simpa [cutCircle, hv] using ha
    · simpa [cutCircle, hv, Pi.neg_apply] using
        (hs.mul_const (Real.sin (2 * Real.pi * t))).fun_neg
    · simpa [cutCircle, hv, Pi.neg_apply] using
        (hs.mul_const (Real.cos (2 * Real.pi * t))).fun_neg
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro j
  rw [hasFDerivWithinAt_univ]
  refine (hj j).hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- The tubes frame the circles as their planes do. -/
theorem hasTubeFramings_cutTube :
    (cutCircles (cutAxis g)).toLink.HasTubeFramings (cutTube g)
      (cutCircles (cutAxis g)).framingNumber := by
  refine Link.hasTubeFramings_of_hasPushOffLinking (isOpenTubeFamily_cutTube g) fun i => ?_
  change Fin g at i
  set F := cutCircles (cutAxis g)
  set c := sphereCentre g i
  set k := -(c * tubeRadius g / √(1 - c ^ 2))
  let W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t =>
    !₂[u * tubeRadius g, -((1 - u + u * k) * Real.sin (2 * Real.pi * t)),
      -((1 - u + u * k) * Real.cos (2 * Real.pi * t))]
  have h0 : W 0 = F.framing i := funext fun t => by
    ext j; fin_cases j <;> simp [W, F, cutCircles]
  have h1 : W 1 = Link.tubeVector (L := F.toLink) (cutTube g) i := funext fun t => by
    rw [tubeVector_cutTube]
    ext j; fin_cases j <;> simp [W, k, c]
  rw [← h1]
  refine HasPushOffLinking.of_family (Γ := fun _ => F.curve i) (W := W)
    ((F.smooth i).comp contDiff_snd) ?_ (fun _ => F.periodic i)
    (fun _ s t e => (F.eq_imp i i s t e).2) (fun _ => F.deriv_ne_zero i) (fun u => ?_)
    (h0 ▸ F.hasPushOffLinking_framingNumber i)
  · exact contDiff_euclidean.2 fun j => by
      fin_cases j <;> simp [W, Function.uncurry] <;> fun_prop
  · exact
    { smooth := contDiff_euclidean.2 fun j => by fin_cases j <;> simp [W] <;> fun_prop
      periodic := fun t => by
        ext j; fin_cases j <;> simp [W, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
      ne_smul_deriv := fun t a e => by
        have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
        simp [W, F, cutCircles, deriv_cutCircle, (tubeRadius_pos g).ne'] at e0
        subst e0
        rw [h0] at e
        exact (F.isFraming i).ne_smul_deriv t a e }

/-- The tubes about the cut circles are positive. -/
theorem preservesOrientationAt_cutTube (i : Fin g) (p : ℝ × ℂ) :
    PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (cutTube g i) p := by
  have hs : ∀ q, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (fun q => ofSphereThree (sphereTube g i (tubeCover (turnTube q)))) q := fun q => by
    obtain ⟨hl, ho⟩ := isLocalDiffeomorphAt_ofSphereThree
      (sphereTube_ne_northPole g i (tubeCover (turnTube q)))
    have hd := ((isTubeSystem_sphereTube g).isLocalDiffeomorph i q).mdifferentiableAt
      (n := ∞) (by simp)
    refine PreservesOrientationAt.comp (g := ofSphereThree)
      (f := (sphereTube g i ∘ tubeCover) ∘ turnTube) ho ?_ (hl.mdifferentiableAt (by simp)) hd
    exact ((isFramedLinkTubes_sphereTube g).preservesOrientationAt_tubeCover i _).comp
      (preservesOrientationAt_turnTube q)
      (((isFramedLinkTubes_sphereTube g).isTubeSystem_tubeCover.isLocalDiffeomorph i
        _).mdifferentiableAt (by simp))
      (by rw [turnTube_eq]
          exact (discReflection.trans coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt
            |>.mdifferentiableAt)
  have hinv : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) cutSpace.symm
      (ofSphereThree (sphereTube g i (tubeCover (turnTube p)))) := by
    refine (preservesOrientationAt_cutSpace _).of_comp_left ?_
      cutSpace.differentiableAt.mdifferentiableAt cutSpace.symm.differentiableAt.mdifferentiableAt
    exact (preservesOrientationAt_id _).congr
      (.of_forall fun v => (cutSpace.apply_symm_apply v))
  exact hinv.comp (f := fun q => ofSphereThree (sphereTube g i (tubeCover (turnTube q)))) (hs p)
    cutSpace.symm.differentiableAt.mdifferentiableAt
    ((((isTubeSystem_sphereTube g).ofSphereThree fun i p => sphereTube_ne_northPole g i _).contDiff
      i).differentiable (by simp) _).mdifferentiableAt

/-- The standard double, read in a closed model, is surgery on the cut circles. -/
theorem isSurgeryGluing_cutCircles {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) C] [IsManifold (𝓡 3) ∞ C]
    {oC : ManifoldOrientation (𝓡 3) C}
    (κ : C ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (standardDouble g).carrier)
    (hκ : IsOrientationPreserving oC (standardDouble g).orientation κ) :
    (cutCircles (cutAxis g)).toLink.IsSurgeryGluing oC (cutTube g) (κ.symm ∘ cutPoint g)
      fun i => (κ.symm ∘ beltTube g i ∘ tubeCover) ∘ turnTube := by
  have h := ((isFramedSurgeryGluing_standardDouble g).read
    (Diffeomorph.refl (𝓡 3) SphereThree ∞) (fun q => preservesOrientationAt_id q)
    κ hκ).isSurgeryExchange.turn.precomp_diffeomorph cutTurn isOrientationPreserving_cutTurn
  have e : (fun (i : Fin g) (p : ℝ × ℂ) => toSphereThree (cutTube g i p)) = fun i =>
      cutTurn.symm ∘ (sphereTube g i ∘ tubeCover) ∘ turnTube :=
    funext₂ (toSphereThree_cutTube g)
  have key : IsSurgeryExchange (ManifoldOrientation.sphere 3) oC
      (fun (i : Fin g) (p : ℝ × ℂ) => toSphereThree (cutTube g i p))
      (fun i => (κ.symm ∘ beltTube g i ∘ tubeCover) ∘ turnTube) (κ.symm ∘ cutPoint g) := by
    rw [e]
    exact h
  exact (isOpenTubeFamily_cutTube g).isSurgeryGluing_of_isSurgeryExchange key

end Canon.DoubleModel

end

/-
Tests for tubular neighbourhoods of links.
-/
import Canon.Knot.Tube
import Canon.Knot.Complement
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.ExpTubeCritical
import Canon.Lemmas.Knot.ExpTubeRough
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Surgery.UnknotSolidTorus

/-!
# Tests for `Knot.Tube`, `Knot.Tube.exterior` and `Knot.Tube.boundaryTorus`

Examples: the exponential tube of the unknot of `ℝ³`, with its exterior and its boundary torus
computed, the tubes of the great circle of the 3-sphere, whose exterior is a solid torus bounded by
the Clifford torus, and a tube of every link of `ℝ³` and of the 3-sphere, inside any given
neighbourhood of the link.  Non-examples: a folded map that has every property of a tube except
injectivity, an injective map whose differential vanishes across the core, one whose differential
is singular only outside the solid torus, one that is not smooth there, a map that collapses a
circle, and two tubes around the circles of the unlink that overlap.  Properties: each solid torus
is a closed embedding of `S¹ × D²` with the component as core, so that the components are tame
knots; the open neighbourhood is open and the exterior is closed, compact in a compact manifold,
and contained in the complement of the link, which is homeomorphic to the interior of the exterior
and deformation retracts onto the exterior, so that the group of the exterior is the group of the
link, finitely generated for a knot of the 3-sphere, whose exterior is path connected;
two tubes of a link differ by a homeomorphism of the manifold that fixes the link, so that the
exterior does not depend on the tube up to homeomorphism, and isotopic links of `ℝ³` or of the
3-sphere have homeomorphic exteriors; the boundary tori are tori, they are the frontier of the
exterior and its intersection with the closed neighbourhood, and each has a collar
`S¹ × {w | 1 ≤ ‖w‖}` in the exterior; the meridian and the parallel of a component lie on its
boundary torus and meet in one point, the parallel is isotopic to the component, and in the
3-sphere the classes of the boundary torus that die in the first homology of the complement of the
component are the multiples of one class, that of the longitude with linking number zero.
-/

namespace Knot

namespace TubeSanity

open scoped Manifold ContDiff

open Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-! ### Examples and non-examples -/

/-- Example. The exponential tube of the unknot of `ℝ³`:
`(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)`. -/
noncomputable def expTube : Tube unknot where
  toFun _ := ExpTube.tubeFun
  contMDiff' _ := ExpTube.contMDiff_tubeFun
  periodic' _ t w := ExpTube.tubeFun_add_two_pi t w
  mfderiv_injective' _ p := ExpTube.mfderiv_tubeFun_injective p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, ExpTube.tubeFun_injective h⟩
  core' _ t := ExpTube.tubeFun_zero t

/-- Value. The exponential tube is the map `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)`. -/
theorem expTube_apply (t : ℝ) (w : ℂ) :
    expTube 0 (t, w) = !₂[Real.exp w.re * Real.cos t, Real.exp w.re * Real.sin t, w.im] :=
  rfl

/-- Value. The unknot is the circle `t ↦ (cos t, sin t, 0)`, and it is the core of the
exponential tube. -/
theorem expTube_core (t : ℝ) :
    unknot 0 t = !₂[Real.cos t, Real.sin t, 0] ∧ expTube 0 (t, 0) = unknot 0 t :=
  ⟨rfl, expTube.core 0 t⟩

/-- Example. The unknot of `ℝ³` has a tubular neighbourhood. -/
theorem nonempty_tube_unknot : Nonempty (Tube unknot) := ⟨expTube⟩

/-- Example, in the setting of the source. The great circle of the 3-sphere has a tubular
neighbourhood. -/
theorem nonempty_tube_greatCircle : Nonempty (Tube SphereTube.greatCircle) :=
  ⟨SphereTube.tube 0⟩

/-- Example: every link of `ℝ³` has a tubular neighbourhood. -/
theorem nonempty_tube (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Nonempty (Tube K) :=
  Tube.nonempty K

/-- Example, in the setting of the source: every link of the 3-sphere has a tubular
neighbourhood, and its closed tubular neighbourhood can be taken inside any given neighbourhood
of the link. -/
theorem exists_tube_closedTube_subset
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hU : IsOpen U)
    (hKU : K.carrier ⊆ U) : ∃ T : Tube K, T.closedTube ⊆ U :=
  Tube.exists_closedTube_subset_sphere K hU hKU

/-- Non-example. The exponential tube composed with the map `w ↦ (e^{2πiw} - 1) / (2πi)` of the
plane, a local diffeomorphism that fixes `0` and has period `1`, is smooth, periodic, has
injective differential and restricts to the unknot on `ℝ × {0}`, but it is not injective, and it
is not a tube of the unknot. -/
theorem exists_folded_not_tube :
    ∃ f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3),
      (∀ (t : ℝ) (w : ℂ), f (t, w) = expTube 0 (t,
        (Complex.exp (2 * Real.pi * Complex.I * w) - 1) / (2 * Real.pi * Complex.I))) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f ∧
      (∀ (t : ℝ) (w : ℂ), f (t + 2 * Real.pi, w) = f (t, w)) ∧
      (∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) ∧
      (∀ t : ℝ, f (t, 0) = unknot 0 t) ∧ ¬ ∃ T : Tube unknot, T 0 = f := by
  refine ⟨ExpTube.foldedFun, fun _ _ => rfl, ExpTube.contMDiff_foldedFun,
    ExpTube.foldedFun_add_two_pi, ExpTube.mfderiv_foldedFun_injective, ExpTube.foldedFun_zero, ?_⟩
  rintro ⟨T, hT⟩
  have h : T 0 (0, 1) = T 0 (0, 0) := by
    rw [hT, ExpTube.foldedFun_one, ExpTube.foldedFun_zero]
  exact one_ne_zero (T.injective h).2.1

/-- Non-example. The exponential tube composed with the homeomorphism `w ↦ ‖w‖² w` of the plane
is smooth, periodic, injective up to the period and restricts to the unknot on `ℝ × {0}`, but its
differential vanishes on the disc directions along the core, and it is not a tube of the
unknot. -/
theorem exists_cubed_not_tube :
    ∃ f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3),
      (∀ (t : ℝ) (w : ℂ), f (t, w) = expTube 0 (t, ((‖w‖ ^ 2 : ℝ) : ℂ) * w)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f ∧
      (∀ (t : ℝ) (w : ℂ), f (t + 2 * Real.pi, w) = f (t, w)) ∧
      (∀ (s t : ℝ) (w w' : ℂ), f (s, w) = f (t, w') →
        w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ t : ℝ, f (t, 0) = unknot 0 t) ∧ ¬ ∃ T : Tube unknot, T 0 = f := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, ((‖p.2‖ ^ 2 : ℝ) : ℂ) * p.2) := by
    refine contDiff_fst.prodMk ?_
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)).mul
      contDiff_snd
  have hcube : ∀ w w' : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) * w = ((‖w'‖ ^ 2 : ℝ) : ℂ) * w' → w = w' := by
    intro w w' h
    have hn : ‖w‖ ^ 3 = ‖w'‖ ^ 3 := by
      have h' := congrArg norm h
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm] at h'
      linarith [h']
    have hn' : ‖w‖ = ‖w'‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) three_ne_zero).1 hn
    rcases eq_or_ne ‖w'‖ 0 with h0 | h0
    · rw [h0, norm_eq_zero] at hn'
      rw [norm_eq_zero] at h0
      rw [hn', h0]
    · rw [hn'] at h
      exact mul_left_cancel₀ (by exact_mod_cast pow_ne_zero 2 h0) h
  refine ⟨fun p => ExpTube.tubeFun (p.1, ((‖p.2‖ ^ 2 : ℝ) : ℂ) * p.2), fun _ _ => rfl,
    Tube.contMDiff_of_contDiff (ExpTube.contDiff_tubeFun.comp hc),
    fun t w => ExpTube.tubeFun_add_two_pi t _, ?_, ?_, ?_⟩
  · intro s t w w' h
    obtain ⟨h2, hk⟩ := ExpTube.tubeFun_injective h
    exact ⟨hcube w w' h2, hk⟩
  · intro t
    show ExpTube.tubeFun (t, ((‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) * 0) = _
    rw [mul_zero]
    exact ExpTube.tubeFun_zero t
  · rintro ⟨T, hT⟩
    have hne := Tube.mfderiv_comp_ne_zero (T.contMDiff 0) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))) (Or.inr one_ne_zero)
      (T.mfderiv_injective 0 _)
    apply hne
    have hfun : (fun t : ℝ => T 0 ((0 : ℝ), Complex.ofRealCLM t)) =
        fun t : ℝ => ExpTube.tubeFun (0, ((t ^ 3 : ℝ) : ℂ)) := by
      funext t
      rw [hT]
      show ExpTube.tubeFun (0, ((‖(t : ℂ)‖ ^ 2 : ℝ) : ℂ) * (t : ℂ)) = _
      congr 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast
      ring
    have hd : HasDerivAt (fun t : ℝ => ExpTube.tubeFun (0, ((t ^ 3 : ℝ) : ℂ))) 0 0 := by
      rw [hasDerivAt_euclidean_iff]
      intro i
      fin_cases i
      · show HasDerivAt (fun s : ℝ => Real.exp ((s ^ 3 : ℝ) : ℂ).re * Real.cos 0) 0 0
        have h := ((hasDerivAt_pow 3 (0 : ℝ)).exp).mul_const (Real.cos 0)
        simp only [Complex.ofReal_re]
        simpa using h
      · show HasDerivAt (fun s : ℝ => Real.exp ((s ^ 3 : ℝ) : ℂ).re * Real.sin 0) 0 0
        simp only [Complex.ofReal_re, Real.sin_zero, mul_zero]
        exact hasDerivAt_const _ _
      · show HasDerivAt (fun s : ℝ => ((s ^ 3 : ℝ) : ℂ).im) 0 0
        simp only [Complex.ofReal_im]
        exact hasDerivAt_const _ _
    rw [hfun, mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
    rfl

/-- Non-example. The exponential tube composed with the homeomorphism
`x + iy ↦ ((x - 2)³ + 8) + iy` of the plane is smooth, periodic, injective up to the period,
restricts to the unknot on `ℝ × {0}` and has injective differential at the points of the solid
torus `‖w‖ ≤ 1`, but not at those with `Re w = 2`; it is not a tube of the unknot, as a tube
embeds all of `S¹ × ℂ` and not only the solid torus. -/
theorem exists_pinched_not_tube :
    ∃ f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3),
      (∀ (t : ℝ) (w : ℂ), f (t, w) = expTube 0 (t, ⟨(w.re - 2) ^ 3 + 8, w.im⟩)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f ∧
      (∀ (t : ℝ) (w : ℂ), f (t + 2 * Real.pi, w) = f (t, w)) ∧
      (∀ (s t : ℝ) (w w' : ℂ), f (s, w) = f (t, w') →
        w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ t : ℝ, f (t, 0) = unknot 0 t) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 →
        Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) ∧
      ¬ ∃ T : Tube unknot, T 0 = f := by
  refine ⟨ExpTube.pinchedFun, fun _ _ => rfl,
    Tube.contMDiff_of_contDiff ExpTube.contDiff_pinchedFun, ExpTube.pinchedFun_add_two_pi,
    fun _ _ _ _ h => ExpTube.pinchedFun_injective h, ExpTube.pinchedFun_zero,
    fun _ hp => ExpTube.mfderiv_pinchedFun_injective hp, ?_⟩
  rintro ⟨T, hT⟩
  exact ExpTube.not_mfderiv_pinchedFun_injective (hT ▸ T.mfderiv_injective 0 (0, 2))

/-- Non-example. The exponential tube composed with `x + iy ↦ (x + (x - 2) |x - 2| + 4) + iy` in
the disc coordinate is continuously differentiable, periodic, immersed and injective up to the
period, restricts to the unknot on `ℝ × {0}` and is smooth over the closed unit disc; it is not
twice differentiable at the points with `Re w = 2`, and it is not a tube of the unknot, as a tube
is infinitely differentiable on all of `S¹ × ℂ`. -/
theorem exists_rough_not_tube :
    ∃ f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3),
      (∀ (t : ℝ) (w : ℂ),
        f (t, w) = expTube 0 (t, ⟨w.re + (w.re - 2) * |w.re - 2| + 4, w.im⟩)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) 1 f ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f (Set.univ ×ˢ Metric.closedBall 0 1) ∧
      (∀ (t : ℝ) (w : ℂ), f (t + 2 * Real.pi, w) = f (t, w)) ∧
      (∀ (s t : ℝ) (w w' : ℂ), f (s, w) = f (t, w') →
        w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ t : ℝ, f (t, 0) = unknot 0 t) ∧
      (∀ p : ℝ × ℂ, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) ∧
      ¬ ∃ T : Tube unknot, T 0 = f := by
  let c : Fin 3 → ℝˣ := ![.mk0 _ (Real.exp_ne_zero 6), .mk0 _ (Real.exp_ne_zero 6), 1]
  let D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).trans
      (.piCongrRight fun i => ContinuousLinearEquiv.unitsEquivAut ℝ (c i))).trans
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hf (t : ℝ) (w : ℂ) : D (ExpTube.roughFun ((t, w) - (0, 2))) =
      ExpTube.tubeFun (t, ⟨w.re + (w.re - 2) * |w.re - 2| + 4, w.im⟩) := by
    have e : Real.exp (w.re - 2 + (w.re - 2) * |w.re - 2|) * Real.exp 6 =
        Real.exp (w.re + (w.re - 2) * |w.re - 2| + 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    ext i
    fin_cases i <;> simp [D, c, ExpTube.roughFun, ExpTube.rough, ExpTube.tubeFun, ← e] <;> ring
  refine ⟨fun p => D (ExpTube.roughFun (p - (0, 2))), hf, ?_, ?_, fun t w => ?_,
    fun s t w w' h => ?_, fun t => ?_, fun p => ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (D.contDiff.comp (ExpTube.contDiff_one_roughFun.comp
      (contDiff_id.sub contDiff_const))).contMDiff
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => ExpTube.tubeFun (p.1,
        ⟨p.2.re - (p.2.re - 2) ^ 2 + 4, p.2.im⟩) := by
      have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
      refine ExpTube.contDiff_tubeFun.comp (contDiff_fst.prodMk
        (Complex.equivRealProdCLM.symm.contDiff.comp
          (((hre.sub ((hre.sub contDiff_const).pow 2)).add contDiff_const).prodMk
            (Complex.imCLM.contDiff.comp contDiff_snd))))
    refine (Tube.contMDiff_of_contDiff h).contMDiffOn.congr fun p hp => ?_
    have h2 : p.2.re ≤ 1 :=
      (Complex.re_le_norm _).trans (mem_closedBall_zero_iff.1 hp.2)
    refine (hf p.1 p.2).trans ?_
    rw [abs_of_neg (by linarith)]
    congr 3
    ring
  · exact (hf _ w).trans ((ExpTube.tubeFun_add_two_pi t _).trans (hf t w).symm)
  · simpa using ExpTube.roughFun_injective (D.injective h)
  · have h : (⟨(0 : ℂ).re + ((0 : ℂ).re - 2) * |(0 : ℂ).re - 2| + 4, (0 : ℂ).im⟩ : ℂ) = 0 := by
      apply Complex.ext <;> norm_num
    exact (hf t 0).trans
      ((congrArg (fun w => ExpTube.tubeFun (t, w)) h).trans (ExpTube.tubeFun_zero t))
  · have h := ExpTube.mfderiv_roughFun_injective (p - (0, 2))
    rw [Tube.mfderiv_eq_fderiv_of_euclidean] at h ⊢
    have e : fderiv ℝ (fun p : ℝ × ℂ => D (ExpTube.roughFun (p - (0, 2)))) p =
        (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          (fderiv ℝ ExpTube.roughFun (p - (0, 2))) := by
      refine (D.comp_fderiv (f := fun p : ℝ × ℂ => ExpTube.roughFun (p - (0, 2)))).trans ?_
      rw [fderiv_comp_sub]
    rw [e]
    exact D.injective.comp h
  · rintro ⟨T, hT⟩
    refine ExpTube.not_contMDiff_roughFun ?_
    have h := T.contMDiff 0
    rw [hT, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    refine Tube.contMDiff_of_contDiff ?_
    have h' := D.symm.contDiff.comp
      (h.contDiff.comp (contDiff_id.add (contDiff_const (c := ((0 : ℝ), (2 : ℂ))))))
    convert h' using 1
    funext p
    simp

/-- Non-example. The map `(t, w) ↦ ((1 + Re w) cos t, (1 + Re w) sin t, Im w)`, which collapses
the circle `w = -1` to the origin, is not a tube of the unknot. -/
theorem not_exists_tube_eq_affine :
    ¬ ∃ T : Tube unknot, ∀ (t : ℝ) (w : ℂ),
      T 0 (t, w) = !₂[(1 + w.re) * Real.cos t, (1 + w.re) * Real.sin t, w.im] := by
  rintro ⟨T, hT⟩
  have h : T 0 (1, -1) = T 0 (0, -1) := by
    rw [hT, hT]
    simp
  obtain ⟨-, -, k, hk⟩ := T.injective h
  have hpi := Real.two_le_pi
  rcases le_or_gt k 0 with hk0 | hk0
  · have h0 : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    nlinarith
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith

/-- Non-example. The unlink with two components consists of the unit circles with centres
`(0, 0, 0)` and `(3, 0, 0)` in the plane `z = 0`; the exponential tubes around them overlap, and
together they are not a tube of the unlink. -/
theorem not_exists_tube_unlink_overlap :
    (∀ (i : Fin 2) (t : ℝ),
      unlink 2 i t = !₂[3 * ((i : ℕ) : ℝ) + Real.cos t, Real.sin t, 0]) ∧
    ¬ ∃ T : Tube (unlink 2), ∀ (i : Fin 2) (t : ℝ) (w : ℂ),
      T i (t, w) = !₂[3 * ((i : ℕ) : ℝ) + Real.exp w.re * Real.cos t,
        Real.exp w.re * Real.sin t, w.im] := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro ⟨T, hT⟩
  have hs : ∀ (c : ℝ) (t : ℝ) (w : ℂ), !₂[c + Real.exp w.re * Real.cos t,
      Real.exp w.re * Real.sin t, w.im] = ExpTube.shiftFun c (t, w) := by
    intro c t w
    ext j
    fin_cases j <;> simp [ExpTube.shiftFun, ExpTube.tubeFun, add_comm]
  have h : T 0 (Real.arccos (3 / (2 * Real.exp 1)), 1) =
      T 1 (Real.pi - Real.arccos (3 / (2 * Real.exp 1)), 1) := by
    rw [hT, hT, hs, hs]
    simpa using ExpTube.shiftFun_zero_eq_shiftFun_three
  exact absurd (T.injective h).1 (by decide)

/-- Degenerate case. The empty link has a tube, and its exterior is the whole manifold. -/
theorem exists_tube_of_zero (L : Link (𝓡 3) M 0) : ∃ T : Tube L, T.exterior = Set.univ := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  simp [exterior, openTube]

/-! ### The solid tori -/

/-- Property. The link lies in the open tubular neighbourhood. -/
theorem carrier_subset_openTube (T : Tube L) : L.carrier ⊆ T.openTube := by
  intro x hx
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨i, (t, 0), ⟨Set.mem_univ _, by simp⟩, T.core i t⟩

/-- Property. Two points of the solid tori have the same image exactly if they lie in the same
solid torus, have the same disc coordinate, and their circle coordinates differ by a multiple of
`2π`. -/
theorem apply_eq_iff (T : Tube L) (i j : Fin n) (s t : ℝ) (w w' : ℂ) :
    T i (s, w) = T j (t, w') ↔ i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  T.apply_eq_iff

/-- Property, giving back the notion of the source. In a Hausdorff manifold a tube restricts, for
each component, to a closed embedding of the solid torus `S¹ × D²` that carries the core circle
`S¹ × {0}` onto the component; its image is the `i`-th solid torus. -/
theorem exists_isClosedEmbedding_solidTorus [T2Space M] (T : Tube L) (i : Fin n) :
    ∃ ν : Circle × Metric.closedBall (0 : ℂ) 1 → M, Topology.IsClosedEmbedding ν ∧
      ν '' {p | (p.2 : ℂ) = 0} = Set.range (L i) ∧
      Set.range ν = T i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  refine ⟨fun p => T.solidTorusMap i (p.2, p.1), ?_, ?_, ?_⟩
  · exact (T.isClosedEmbedding_solidTorusMap i).comp (Homeomorph.prodComm _ _).isClosedEmbedding
  · ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      refine ⟨Complex.arg (z : ℂ), ?_⟩
      rw [← T.core i]
      show T i (Complex.arg (z : ℂ), 0) = T i (Complex.arg (z : ℂ), (w : ℂ))
      rw [hw']
    · rintro ⟨t, rfl⟩
      refine ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, ?_⟩
      show T.solidTorusMap i (⟨0, _⟩, Circle.exp t) = L i t
      rw [T.solidTorusMap_exp]
      exact T.core i t
  · rw [← T.range_solidTorusMap i]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.2, p.1), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p.2, p.1), rfl⟩

/-- Property, linking tubes with tame knots. Each component of a link that has a tube in a
Hausdorff manifold has a closed tube `Knot.IsTube`, the condition that defines tame knots. -/
theorem exists_isTube_range [T2Space M] (T : Tube L) (i : Fin n) :
    ∃ ν, IsTube (Set.range (L i)) ν := by
  obtain ⟨ν, hν, hcore, -⟩ := exists_isClosedEmbedding_solidTorus T i
  exact ⟨ν, IsTube.of_isEmbedding hν.isEmbedding hcore⟩

/-- Property. A smooth injective immersion of 3-manifolds, for example a diffeomorphism, carries
a tube of a link to a tube of the image link and its boundary tori to the boundary tori; when
the map is surjective it carries the exterior onto the exterior. -/
theorem exists_tube_map {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M'] (T : Tube L)
    (f : M → M')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    ∃ T' : Tube (L.map f hf hinj hd), (∀ i p, T' i p = f (T i p)) ∧
      (∀ i, T'.boundaryTorus i = f '' T.boundaryTorus i) ∧
      (Function.Surjective f → T'.exterior = f '' T.exterior) :=
  ⟨T.map f hf hinj hd, fun _ _ => rfl, fun i => T.boundaryTorus_map f hf hinj hd i,
    fun hsurj => T.exterior_map f hf hinj hd hsurj⟩

/-- Property, linking tubes of links with tubes of subsets. Each solid torus of a tube in a
Hausdorff manifold is the image of a map `ν` of `S¹ × D²` that is a tube of the component in the
sense of `Knot.IsTube`. -/
theorem exists_isTube [T2Space M] (T : Tube L) (i : Fin n) :
    ∃ ν : Circle × Metric.closedBall (0 : ℂ) 1 → M, IsTube (Set.range (L i)) ν ∧
      Set.range ν = T i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨ν, hν, hcore, hrange⟩ := exists_isClosedEmbedding_solidTorus T i
  exact ⟨ν, IsTube.of_isEmbedding hν.isEmbedding hcore, hrange⟩

/-- Property. The open tubular neighbourhood is open. -/
theorem isOpen_openTube (T : Tube L) : IsOpen T.openTube := T.isOpen_openTube

/-- Property. In a Hausdorff manifold the closure of the open tubular neighbourhood is the
closed one, which is compact. -/
theorem closure_openTube [T2Space M] (T : Tube L) :
    closure T.openTube = T.closedTube ∧ IsCompact T.closedTube :=
  ⟨T.closure_openTube, T.isCompact_closedTube⟩

/-! ### The exterior -/

/-- Property. The exterior is closed. -/
theorem isClosed_exterior (T : Tube L) : IsClosed T.exterior := T.isClosed_exterior

/-- Property of the source. In a compact manifold the exterior is compact. -/
theorem isCompact_exterior [CompactSpace M] (T : Tube L) : IsCompact T.exterior :=
  T.isCompact_exterior

/-- Property, in the setting of the source. The exterior of a link of the 3-sphere is compact. -/
theorem isCompact_exterior_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Tube K) :
    IsCompact T.exterior :=
  T.isCompact_exterior

/-- Property. The exterior lies in the complement of the link. -/
theorem exterior_subset_complement [T2Space M] (T : Tube L) :
    T.exterior ⊆ (L.complement : Set M) := by
  intro x hx
  show x ∉ L.carrier
  exact fun hxL => hx (carrier_subset_openTube T hxL)

/-- Property. Each boundary torus lies in the exterior. -/
theorem boundaryTorus_subset_exterior (T : Tube L) (i : Fin n) :
    T.boundaryTorus i ⊆ T.exterior :=
  T.boundaryTorus_subset_exterior i

/-- Property. The exterior and the closed tubular neighbourhood cover the manifold and meet in
the boundary tori. -/
theorem exterior_inter_closedTube (T : Tube L) :
    T.exterior ∪ T.closedTube = Set.univ ∧ T.exterior ∩ T.closedTube = ⋃ i, T.boundaryTorus i :=
  ⟨T.exterior_union_closedTube, T.exterior_inter_closedTube⟩

/-- Property. In a Hausdorff manifold the interior of the exterior is the complement of the
closed tubular neighbourhood. -/
theorem interior_exterior [T2Space M] (T : Tube L) : interior T.exterior = T.closedTubeᶜ :=
  T.interior_exterior

/-- Property of the source: the exterior is the closure of the complement of the closed tubular
neighbourhood. -/
theorem closure_compl_closedTube (T : Tube L) : closure T.closedTubeᶜ = T.exterior :=
  T.closure_compl_closedTube

/-- Property of the source: the complement of the link is homeomorphic to the interior of the
exterior. -/
theorem nonempty_complement_homeomorph_interior_exterior [T2Space M] (T : Tube L) :
    Nonempty (L.complement ≃ₜ interior T.exterior) :=
  T.nonempty_complement_homeomorph_interior_exterior

/-- Property: the choice of the tube is harmless. For two tubes around a link in a Hausdorff
3-manifold there is a homeomorphism of the manifold that fixes the link pointwise and carries the
closed tubular neighbourhood, the exterior and each boundary torus of the first tube onto those
of the second. -/
theorem exists_homeomorph_image_eq [T2Space M] (T T' : Tube L) :
    ∃ h : M ≃ₜ M, (∀ x ∈ L.carrier, h x = x) ∧ h '' T.closedTube = T'.closedTube ∧
      h '' T.exterior = T'.exterior ∧ ∀ i, h '' T.boundaryTorus i = T'.boundaryTorus i := by
  obtain ⟨h, h1, h2, -, h3, h4⟩ := Tube.exists_homeomorph_image_eq T T'
  exact ⟨h, h1, h2, h3, h4⟩

/-- Property of the source: the exterior of a link is well defined up to homeomorphism. The
exteriors of a link in a Hausdorff 3-manifold with respect to two tubes are homeomorphic. -/
theorem nonempty_homeomorph_exterior [T2Space M] (T T' : Tube L) :
    Nonempty (T.exterior ≃ₜ T'.exterior) :=
  Tube.nonempty_homeomorph_exterior T T'

/-- Property of the source: the exterior is an invariant of the link. Isotopic links of the
3-sphere have homeomorphic exteriors, whatever the tubes: a diffeomorphism of the sphere that
carries one link to the other carries a tube of the first to a tube of the second. -/
theorem nonempty_homeomorph_exterior_of_isotopic_sphere
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsotopicB K')
    (T : Tube K) (T' : Tube K') : Nonempty (T.exterior ≃ₜ T'.exterior) := by
  obtain ⟨Φ, rfl⟩ := h.exists_mapDiffeo_sphere
  have hΦ : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_exterior (T.map Φ Φ.contMDiff Φ.injective hΦ) T'
  have hext := T.exterior_map Φ Φ.contMDiff Φ.injective hΦ Φ.surjective
  exact ⟨((Φ.toHomeomorph.image T.exterior).trans (Homeomorph.setCongr hext.symm)).trans e⟩

/-- Property of the source: the exterior is an invariant of the link. Isotopic links of `ℝ³`
have homeomorphic exteriors, whatever the tubes. -/
theorem nonempty_homeomorph_exterior_of_isotopic
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB K')
    (T : Tube K) (T' : Tube K') : Nonempty (T.exterior ≃ₜ T'.exterior) := by
  obtain ⟨Φ, -, rfl⟩ := h.exists_mapDiffeo
  have hΦ : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_exterior (T.map Φ Φ.contMDiff Φ.injective hΦ) T'
  have hext := T.exterior_map Φ Φ.contMDiff Φ.injective hΦ Φ.surjective
  exact ⟨((Φ.toHomeomorph.image T.exterior).trans (Homeomorph.setCongr hext.symm)).trans e⟩

/-- Property of the source: the boundary of the exterior consists of tori. In a Hausdorff
manifold the frontier of the exterior is the union of the boundary tori. -/
theorem frontier_exterior [T2Space M] (T : Tube L) :
    frontier T.exterior = ⋃ i, T.boundaryTorus i :=
  T.frontier_exterior

/-- Property of the source: the boundary of the tubular neighbourhood is that of the exterior.
In a Hausdorff manifold the frontier of the closed tubular neighbourhood is the union of the
boundary tori. -/
theorem frontier_closedTube [T2Space M] (T : Tube L) :
    frontier T.closedTube = ⋃ i, T.boundaryTorus i :=
  T.frontier_closedTube

/-- Property of the source: the exterior is a manifold with boundary near its boundary tori. The
map `(v, w) ↦ T i (arg v, w)` of `S¹ × {w | 1 ≤ ‖w‖}` into the exterior is an open embedding, a
collar of the `i`-th boundary torus, and the points with `‖w‖ = 1` are those that go to the
boundary torus. -/
theorem exists_isOpenEmbedding_collar (T : Tube L) (i : Fin n) :
    ∃ c : Circle × {w : ℂ // 1 ≤ ‖w‖} → T.exterior, Topology.IsOpenEmbedding c ∧
      ∀ p, (c p : M) ∈ T.boundaryTorus i ↔ ‖(p.2 : ℂ)‖ = 1 := by
  set F : Circle × ℂ → M := fun x => T i (Complex.arg (x.1 : ℂ), x.2) with hF
  have hFc : Continuous F := by
    have h := T.continuous_apply_int_mul_arg i 1
    simp only [Int.cast_one, one_mul] at h
    exact h
  have hFinj : Function.Injective F := by
    intro x y h
    obtain ⟨-, h2, m, hm⟩ := T.injective h
    refine Prod.ext ?_ h2
    rw [← Circle.exp_arg x.1, ← Circle.exp_arg y.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have hFopen : IsOpenMap F := by
    intro U hU
    have h : F '' U = T i '' (Prod.map Circle.exp (id : ℂ → ℂ) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(Complex.arg (x.1 : ℂ), x.2), ?_, rfl⟩
        show (Circle.exp (Complex.arg (x.1 : ℂ)), x.2) ∈ U
        rw [Circle.exp_arg]
        exact hx
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(Circle.exp p.1, p.2), hp, T.apply_arg_exp i p.1 p.2⟩
    rw [h]
    exact T.isOpenMap i _ (hU.preimage (Circle.exp.continuous.prodMap continuous_id))
  have hmem : ∀ x : Circle × ℂ, F x ∈ T.exterior ↔ 1 ≤ ‖x.2‖ := fun x =>
    T.apply_mem_exterior_iff
  have hj : Topology.IsEmbedding
      (Prod.map id Subtype.val : Circle × {w : ℂ // 1 ≤ ‖w‖} → Circle × ℂ) :=
    Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
  refine ⟨fun p => ⟨F (p.1, p.2), (hmem _).2 p.2.2⟩, ?_, fun p => ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (hFc.comp hj.continuous).subtype_mk _
    · intro p q h
      have h' : ((p.1, (p.2 : ℂ)) : Circle × ℂ) = (q.1, (q.2 : ℂ)) :=
        hFinj (congrArg Subtype.val h)
      exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (congrArg Prod.snd h' :))
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := hj.isInducing.isOpen_iff.1 hU
      have h : (fun p : Circle × {w : ℂ // 1 ≤ ‖w‖} =>
          (⟨F (p.1, p.2), (hmem _).2 p.2.2⟩ : T.exterior)) ''
            (Prod.map id Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (F '' V) := by
        ext y
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1, p.2), hp, rfl⟩
        · rintro ⟨x, hx, hxy⟩
          have h1 : 1 ≤ ‖x.2‖ := (hmem x).1 (by rw [hxy]; exact y.2)
          exact ⟨(x.1, ⟨x.2, h1⟩), hx, Subtype.ext hxy⟩
      rw [h]
      exact (hFopen V hV).preimage continuous_subtype_val
  · show T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) ∈ T.boundaryTorus i ↔ _
    rw [T.apply_mem_boundaryTorus_iff]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- Property of the source: the exterior is a manifold whose boundary consists of tori. In a
Hausdorff manifold the boundary points of the exterior, those with a chart into the closed
half-space that sends them to the bounding plane, are the points of the boundary tori. -/
theorem boundary_exterior [T2Space M] (T : Tube L) :
    TopManifold.boundary 3 T.exterior = Subtype.val ⁻¹' ⋃ i, T.boundaryTorus i :=
  T.boundary_exterior

/-- Property of the source: the group of the exterior is the group of the link. The inclusion of
the exterior into the complement of the link is a homotopy equivalence, since the complement
deformation retracts onto the exterior, and so it induces an isomorphism of fundamental groups at
every base point of the exterior. -/
theorem exists_homotopyEquiv_exterior_complement [T2Space M] (T : Tube L) :
    ∃ e : ContinuousMap.HomotopyEquiv T.exterior L.complement, (∀ x, (e x : M) = x) ∧
      ∀ x, Nonempty (FundamentalGroup T.exterior x ≃* FundamentalGroup L.complement (e x)) :=
  ⟨T.exteriorHomotopyEquiv, fun _ => rfl,
    fun x => ⟨FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x⟩⟩

/-- Property, in the setting of the source: the exterior of a knot of the 3-sphere is path
connected, and its fundamental group, the group of the knot, is finitely generated. -/
theorem pathConnectedSpace_and_fg_exterior_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K) :
    PathConnectedSpace T.exterior ∧
      ∀ x : T.exterior, Group.FG (FundamentalGroup T.exterior x) := by
  have hK : PathConnectedSpace K.complement := K.pathConnectedSpace_complement_knot
  refine ⟨Function.Surjective.pathConnectedSpace (f := T.exteriorRetraction)
    (fun x => ⟨T.exteriorInclusion x, T.exteriorRetraction_exteriorInclusion x⟩)
    T.exteriorRetraction.continuous, fun x => ?_⟩
  let f := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x
  have h := K.fg_fundamentalGroup_complement (T.exteriorHomotopyEquiv x)
  exact Group.fg_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective

/-! ### The boundary tori -/

/-- Property. Each boundary torus lies in the closed tubular neighbourhood. -/
theorem boundaryTorus_subset_closedTube (T : Tube L) (i : Fin n) :
    T.boundaryTorus i ⊆ T.closedTube := by
  rw [T.closedTube_eq]
  exact (Set.subset_iUnion (fun i => T.boundaryTorus i) i).trans Set.subset_union_right

/-- Property. The boundary tori do not meet the link. -/
theorem disjoint_boundaryTorus_carrier (T : Tube L) (i : Fin n) :
    Disjoint (T.boundaryTorus i) L.carrier :=
  Set.disjoint_left.2 fun _ hx hxL =>
    T.boundaryTorus_subset_exterior i hx (carrier_subset_openTube T hxL)

/-- Property. The boundary tori of distinct components are disjoint. -/
theorem disjoint_boundaryTorus (T : Tube L) (i k : Fin n) (h : i ≠ k) :
    Disjoint (T.boundaryTorus i) (T.boundaryTorus k) :=
  T.disjoint_boundaryTorus h

/-- Property of the source: the boundary is a torus. In a Hausdorff manifold each boundary torus
is homeomorphic to the product of two circles. -/
theorem nonempty_homeomorph_boundaryTorus [T2Space M] (T : Tube L) (i : Fin n) :
    Nonempty (T.boundaryTorus i ≃ₜ Circle × Circle) :=
  T.nonempty_homeomorph_boundaryTorus i

/-- Property. The meridian and the parallel of a component lie on its boundary torus. -/
theorem range_meridian_union_range_parallel_subset (T : Tube L) (i : Fin n) :
    Set.range (T.meridian i 0) ∪ Set.range (T.parallel i 0) ⊆ T.boundaryTorus i := by
  rintro x (⟨θ, rfl⟩ | ⟨t, rfl⟩)
  · refine ⟨(0, Complex.exp (θ * Complex.I)), ⟨Set.mem_univ _, ?_⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
  · exact ⟨(t, 1), ⟨Set.mem_univ _, by simp⟩, rfl⟩

/-- Property. The parallel of a component is isotopic to the component. -/
theorem component_isotopic_parallel (T : Tube L) (i : Fin n) :
    (L.component i).IsotopicB (T.parallel i) := by
  have h := T.component_isotopic_torusKnot_one i 0 1 one_ne_zero
  have e : T.torusKnot i 0 1 1 one_ne_zero isCoprime_one_right = T.parallel i := by
    ext j t
    show T i (((1 : ℤ) : ℝ) * t, 1 * Complex.exp ((((0 : ℤ) : ℝ) * t : ℝ) * Complex.I)) =
      T i (t, 1)
    simp
  rwa [e] at h

/-- Property of the source: the standard longitude. Every link of the 3-sphere has a tube whose
parallels, curves on the boundary tori that run once along the components, are null-homologous
in the complements of the components. -/
theorem exists_tube_isZeroFramed_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ T : Tube K, T.IsZeroFramed ∧ ∀ i, Set.range (T.parallel i 0) ⊆ T.boundaryTorus i := by
  obtain ⟨T, hT⟩ := Tube.exists_isZeroFramed_sphere K
  exact ⟨T, hT, fun i =>
    Set.subset_union_right.trans (range_meridian_union_range_parallel_subset T i)⟩

/-- Property of the source: on the boundary torus of a component of a link of the 3-sphere the
classes that die in the first homology of the complement of the component form an infinite
cyclic group.  The meridian and the parallel of the `i`-th component are loops on the `i`-th
boundary torus, and there is exactly one integer `a` such that a combination `p [μ] + q [λ]` of
their classes vanishes in the first homology of the complement exactly if `p + q a = 0`: the
classes that vanish are the multiples of `[λ] - a [μ]`, the class of the longitude that has
linking number zero with the component. -/
theorem existsUnique_meridian_zpow_mul_parallel_zpow_eq_one_iff_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Tube K)
    (i : Fin n) :
    (∀ s, ((T.meridianLoop i s : ↥(Set.range (K i))ᶜ) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus i) ∧
    (∀ s, ((T.parallelLoop i s : ↥(Set.range (K i))ᶜ) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus i) ∧
    ∃! a : ℤ, ∀ p q : ℤ,
      T.meridianHomology i ^ p * T.parallelHomology i ^ q = 1 ↔ p + q * a = 0 := by
  refine ⟨fun s => ⟨(0, _), ⟨Set.mem_univ _, ?_⟩, rfl⟩,
    fun s => ⟨(_, 1), ⟨Set.mem_univ _, by simp⟩, rfl⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have h : (2 * Real.pi * (s : ℝ) * Complex.I : ℂ) =
        ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨a, ha, -⟩ := T.existsUnique_hasFraming_sphere i
    have key : ∀ p q : ℤ,
        T.meridianHomology i ^ p * T.parallelHomology i ^ q = 1 ↔ p + q * a = 0 := by
      intro p q
      have h1 : T.meridianHomology i ^ p * T.parallelHomology i ^ q =
          T.meridianHomology i ^ (p + q * a) := by
        rw [show T.parallelHomology i = T.meridianHomology i ^ a from ha, ← zpow_mul, ← zpow_add,
          mul_comm a q]
      rw [h1]
      exact ⟨fun h => T.meridianHomology_zpow_injective_sphere i (by simpa using h),
        fun h => by rw [h, zpow_zero]⟩
    refine ⟨a, key, fun b hb => ?_⟩
    have h2 := (hb (-a) 1).1 ((key (-a) 1).2 (by ring))
    linarith

/-- Property of the source: the standard longitude generates the classes of the boundary torus
that die in the complement.  For a zero-framed tube around a link of the 3-sphere, a combination
`p [μ] + q [λ]` of the classes of the meridian and of the parallel of a component vanishes in the
first homology of the complement of that component exactly if `p = 0`. -/
theorem meridian_zpow_mul_parallel_zpow_eq_one_iff_of_isZeroFramed
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Tube K)
    (hT : T.IsZeroFramed) (i : Fin n) (p q : ℤ) :
    T.meridianHomology i ^ p * T.parallelHomology i ^ q = 1 ↔ p = 0 := by
  rw [hT i, one_zpow, mul_one]
  exact ⟨fun h => T.meridianHomology_zpow_injective_sphere i (by simpa using h),
    fun h => by rw [h, zpow_zero]⟩

/-- Property. The meridian and the parallel of a component meet in exactly one point. -/
theorem range_meridian_inter_range_parallel (T : Tube L) (i : Fin n) :
    Set.range (T.meridian i 0) ∩ Set.range (T.parallel i 0) = {T i (0, 1)} := by
  ext x
  constructor
  · rintro ⟨⟨θ, rfl⟩, ⟨t, ht⟩⟩
    have h : T i (t, 1) = T i (0, Complex.exp (θ * Complex.I)) := ht
    have h1 : (1 : ℂ) = Complex.exp (θ * Complex.I) := (T.injective h).2.1
    show T i (0, Complex.exp (θ * Complex.I)) = T i (0, 1)
    rw [← h1]
  · rintro rfl
    refine ⟨⟨0, ?_⟩, ⟨0, rfl⟩⟩
    show T i (0, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = T i (0, 1)
    simp

/-! ### The exponential tube of the unknot -/

/-- The norm of `a + i b` is less than `1` exactly if `a² + b² < 1`. -/
theorem norm_mk_lt_one_iff (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ < 1 ↔ a ^ 2 + b ^ 2 < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk, sq, sq]

/-- The norm of `a + i b` is `1` exactly if `a² + b² = 1`. -/
theorem norm_mk_eq_one_iff (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = 1 ↔ a ^ 2 + b ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_mk,
    sq, sq]

/-- Value. The exterior of the exponential tube of the unknot consists of the `z`-axis and of
the points whose cylindrical coordinates `(r, z)` satisfy `(log r)² + z² ≥ 1`. -/
theorem exterior_expTube :
    expTube.exterior =
      {x | ¬(0 < x 0 ^ 2 + x 1 ^ 2 ∧ (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2) ^ 2 + x 2 ^ 2 < 1)} := by
  have h : expTube.openTube =
      ExpTube.tubeFun '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
    show ⋃ _ : Fin 1, ExpTube.tubeFun '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) = _
    exact Set.iUnion_const _
  rw [exterior, h, ExpTube.tubeFun_image]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_ball_zero_iff, norm_mk_lt_one_iff]

/-- Value. The boundary torus of the exponential tube of the unknot is the torus of revolution
`(log r)² + z² = 1`. -/
theorem boundaryTorus_expTube :
    expTube.boundaryTorus 0 =
      {x | 0 < x 0 ^ 2 + x 1 ^ 2 ∧ (Real.log (x 0 ^ 2 + x 1 ^ 2) / 2) ^ 2 + x 2 ^ 2 = 1} := by
  show ExpTube.tubeFun '' (Set.univ ×ˢ Metric.sphere (0 : ℂ) 1) = _
  rw [ExpTube.tubeFun_image]
  ext x
  simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, norm_mk_eq_one_iff]

/-- Example. The centre of the unknot lies in the exterior of its exponential tube. -/
theorem zero_mem_exterior_expTube : (0 : EuclideanSpace ℝ (Fin 3)) ∈ expTube.exterior := by
  rw [exterior_expTube]
  simp

/-- Non-example. The point `(1, 0, 0)` of the unknot does not lie in the exterior of its
exponential tube. -/
theorem notMem_exterior_expTube :
    (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ expTube.exterior := by
  rw [exterior_expTube]
  simp

/-! ### The standard tubes of the great circle of the 3-sphere -/

/-- Value. The great circle of the 3-sphere is the knot `t ↦ (cos t, sin t, 0, 0)`, and its
standard tube is the map `(t, w) ↦ (cos t, sin t, Re w, Im w) / √(1 + |w|²)`. -/
theorem tube_greatCircle_apply (t : ℝ) (w : ℂ) :
    ((SphereTube.greatCircle 0 t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] ∧
      ((SphereTube.tube 0 0 (t, w) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
          (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t, w.re, w.im] := by
  refine ⟨SphereTube.coe_greatCircle 0 t, ?_⟩
  show SphereTube.tubeFun 0 (t, w) = _
  simp [SphereTube.tubeFun, SphereTube.twist, SphereTube.rho]

/-- Value, in the setting of the source. The exterior of the great circle `x₂ = x₃ = 0` of the
3-sphere with respect to its standard tube is the set `x₂² + x₃² ≥ 1/2`. -/
theorem exterior_tube_greatCircle :
    (SphereTube.tube 0).exterior = {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :=
  Surgery.Unknot.exterior_tube_zero

/-- Value, in the setting of the source. The boundary torus of the standard tube of the great
circle of the 3-sphere is the Clifford torus `x₂² + x₃² = 1/2`. -/
theorem boundaryTorus_tube_greatCircle :
    (SphereTube.tube 0).boundaryTorus 0 = {y | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} :=
  Surgery.Unknot.boundaryTorus_tube_zero 0

/-- Example of the source's kind. The exterior of the unknot of the 3-sphere, with respect to
any tube, is a solid torus. -/
theorem nonempty_homeomorph_exterior_greatCircle (T : Tube SphereTube.greatCircle) :
    Nonempty (Metric.closedBall (0 : ℂ) 1 × Circle ≃ₜ T.exterior) := by
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_exterior (SphereTube.tube 0) T
  exact ⟨Surgery.Unknot.exteriorHomeo.trans e⟩

/-- Value. The twisted tubes of the great circle have the same exterior and the same boundary
torus as the standard one. -/
theorem exterior_tube_eq (k : ℤ) :
    (SphereTube.tube k).exterior = (SphereTube.tube 0).exterior ∧
      (SphereTube.tube k).boundaryTorus 0 = (SphereTube.tube 0).boundaryTorus 0 :=
  ⟨Surgery.Unknot.exterior_tube k, Surgery.Unknot.boundaryTorus_tube k 0⟩

/-! ### Orientations of the core, the meridian and the parallel -/

/-- Non-example. The exponential tube run backwards has the unknot as the set of its core, but it
is not a tube of the unknot: the core is the component with its parametrization. -/
theorem not_exists_tube_reversed :
    ¬ ∃ T : Tube unknot, ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = expTube 0 (-t, w) := by
  rintro ⟨T, hT⟩
  have h := (T.core 0 (Real.pi / 2)).symm.trans (hT _ _)
  rw [expTube_apply] at h
  have h1 := congrArg (fun x => x 1) h
  simp [expTube_core, Real.sin_neg] at h1
  linarith

/-- Value. The meridian of the exponential tube of the unknot is the circle
`θ ↦ (e^{cos θ}, 0, sin θ)`, and the parallel is the circle of radius `e` in the plane `z = 0`,
run in the direction of the unknot. -/
theorem meridian_parallel_expTube (θ : ℝ) :
    expTube.meridian 0 0 θ = !₂[Real.exp (Real.cos θ), 0, Real.sin θ] ∧
      expTube.parallel 0 0 θ =
        !₂[Real.exp 1 * Real.cos θ, Real.exp 1 * Real.sin θ, 0] := by
  constructor
  · show expTube 0 (0, Complex.exp (θ * Complex.I)) = _
    rw [expTube_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · show expTube 0 (θ, 1) = _
    rw [expTube_apply]
    simp

end TubeSanity

end Knot

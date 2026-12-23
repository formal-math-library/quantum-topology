/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.CircleMap
import Canon.Lemmas.Manifold.ClosedCurveVelocity

/-!
# Immersed curves in the punctured torus as immersions of the circle

An immersed closed curve in the punctured torus is a smooth immersion of the circle into the torus
`ℝ² / ℤ²` that misses `0`.  The lift of a closed curve is immersed, in the sense of
`BorderedFloer.IsImmersedCurve`, exactly when the map of the circle is, and two lifts are regularly
homotopic exactly when the maps of the circle are joined by immersions whose velocities depend
continuously on the point and on the time.

## Main results

* `BorderedFloer.PuncturedTorus.isImmersedCurve_iff_circleMap`
* `BorderedFloer.PuncturedTorus.isRegularlyHomotopic_iff_circleMap`
-/

open Set Function Manifold
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace BorderedFloer.PuncturedTorus

variable {γ γ' : ℝ → ℝ × ℝ}

/-- The coordinates of the plane. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The covering is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toTorus : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ toTorus := fun x =>
  (planeEquiv.toDiffeomorph.isLocalDiffeomorph x).comp (𝓡 2) (FlatTorus 2)
    (FlatTorus.isLocalDiffeomorph_proj ∞ _)

/-- The velocity of a curve on the torus is that of its lift. -/
theorem mfderiv_toTorus_comp {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => toTorus (γ t)) t (1 : ℝ) = planeEquiv (deriv γ t) := by
  have h1 := ((FlatTorus.contMDiff_proj 1 (planeEquiv (γ t))).mdifferentiableAt
    one_ne_zero).hasMFDerivAt.comp t
      (planeEquiv.hasFDerivAt.comp t h.hasFDerivAt).hasMFDerivAt
  rw [FlatTorus.mfderiv_proj] at h1
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h1.mfderiv

/-- A linear map of the line is injective exactly when it does not vanish at `1`. -/
theorem injective_iff_apply_one_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ →L[ℝ] V) : Injective T ↔ T 1 ≠ 0 := by
  refine ⟨fun h h1 => one_ne_zero (h (h1.trans (map_zero T).symm)), fun h => ?_⟩
  refine (injective_iff_map_eq_zero T).2 fun x hx => ?_
  rw [← mul_one x, ← smul_eq_mul, map_smul] at hx
  exact (smul_eq_zero.1 hx).resolve_right h

/-- A map of the circle is immersed at a point exactly when its velocity there is not zero. -/
theorem injective_mfderiv_iff {c : Circle → FlatTorus 2} {t : ℝ}
    (hc : MDifferentiableAt (𝓡 1) (𝓡 2) c (Circle.exp (2 * π * t))) :
    Injective (mfderiv (𝓡 1) (𝓡 2) c (Circle.exp (2 * π * t))) ↔
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => c (Circle.exp (2 * π * t))) t (1 : ℝ) ≠ 0 := by
  have he := isLocalDiffeomorph_circleExp_mul (n := 1) Real.two_pi_pos.ne'
  have hL : Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t) :=
    (he.mfderivToContinuousLinearEquiv one_ne_zero t).bijective
  have h : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => c (Circle.exp (2 * π * t))) t : ℝ → _) =
      mfderiv (𝓡 1) (𝓡 2) c (Circle.exp (2 * π * t)) ∘
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t :=
    congrArg DFunLike.coe (mfderiv_comp t hc (he.mdifferentiable one_ne_zero t))
  rw [← Injective.of_comp_iff' _ hL, ← h]
  exact injective_iff_apply_one_ne_zero (V := EuclideanSpace ℝ (Fin 2)) _

/-- **Immersed curves in the punctured torus.**  A lift is immersed exactly when the map of the
circle that it covers is a smooth immersion that misses the puncture. -/
theorem isImmersedCurve_iff_circleMap (hγ : Continuous γ) {c : Circle → FlatTorus 2}
    (hc : ∀ t, c (Circle.exp (2 * π * t)) = FlatTorus.proj !₂[(γ t).1, (γ t).2]) :
    IsImmersedCurve γ ↔ ContMDiff (𝓡 1) (𝓡 2) ∞ c ∧
      ∀ z, c z ≠ 0 ∧ Injective (mfderiv (𝓡 1) (𝓡 2) c z) := by
  have hsur := isOpenQuotientMap_circleExp.surjective
  have hc' : (fun t => c (Circle.exp (2 * π * t))) = fun t => toTorus (γ t) := funext hc
  have hcc : Continuous c := isOpenQuotientMap_circleExp.isQuotientMap.continuous_iff.2
    ((isCoveringMap_toTorus.continuous.comp hγ).congr fun t => (hc t).symm)
  have hs : ContDiff ℝ ∞ γ ↔ ContMDiff (𝓡 1) (𝓡 2) ∞ c := by
    rw [← contMDiff_iff_contDiff, ← isLocalDiffeomorph_toTorus.contMDiff_comp_iff_left hγ,
      ← (isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').contMDiff_comp_iff hsur]
    exact iff_of_eq (congrArg _ hc'.symm)
  have h0 : IsClosedCurve γ ↔ ∀ z, c z ≠ 0 := by
    refine (isClosedCurve_iff_circleMap hγ).trans ⟨fun ⟨g, hg⟩ z => ?_, fun h =>
      ⟨⟨fun z => ⟨c z, h z⟩, hcc.subtype_mk _⟩, hc⟩⟩
    obtain ⟨t, rfl⟩ := hsur z
    exact ((hc t).trans (hg t).symm).trans_ne (g _).2
  have h1 (h : ContDiff ℝ ∞ γ) (t : ℝ) :
      Injective (mfderiv (𝓡 1) (𝓡 2) c (Circle.exp (2 * π * t))) ↔ deriv γ t ≠ 0 := by
    have h2 := (congrArg (fun f => (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      hc').trans (mfderiv_toTorus_comp (h.differentiable (by simp) t))
    exact (injective_mfderiv_iff ((hs.1 h).mdifferentiable (by simp) _)).trans
      ((iff_of_eq (congrArg (· ≠ 0) h2)).trans planeEquiv.map_eq_zero_iff.not)
  unfold IsImmersedCurve
  rw [h0, hs, forall_and, and_left_comm]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  rw [hsur.forall]
  exact forall_congr' fun t => (h1 (hs.2 h) t).symm

/-- The velocity of a curve on the torus. -/
theorem tangentMap_toTorus_comp {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    tangentMap 𝓘(ℝ, ℝ) (𝓡 2) (fun t => toTorus (γ t)) ⟨t, (1 : ℝ)⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) toTorus ⟨γ t, deriv γ t⟩ := by
  refine (tangentMap_comp_at (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
    (isLocalDiffeomorph_toTorus.mdifferentiable (by simp) _) h.mdifferentiableAt).trans ?_
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) toTorus) (congrArg (Bundle.TotalSpace.mk _) ?_)
  rw [mfderiv_eq_fderiv]
  rfl

/-- **Regular homotopies in the punctured torus.**  Two lifts are regularly homotopic exactly when
the maps of the circle are joined by immersions `C u` that miss the puncture, with velocities that
depend continuously on the time `u` and on the point. -/
theorem isRegularlyHomotopic_iff_circleMap (hγ : Continuous γ) (hγ' : Continuous γ')
    {c c' : Circle → FlatTorus 2}
    (hc : ∀ t, c (Circle.exp (2 * π * t)) = FlatTorus.proj !₂[(γ t).1, (γ t).2])
    (hc' : ∀ t, c' (Circle.exp (2 * π * t)) = FlatTorus.proj !₂[(γ' t).1, (γ' t).2]) :
    IsRegularlyHomotopic γ γ' ↔ ∃ C : I → Circle → FlatTorus 2,
      (∀ u, ContMDiff (𝓡 1) (𝓡 2) ∞ (C u) ∧
        ∀ z, C u z ≠ 0 ∧ Injective (mfderiv (𝓡 1) (𝓡 2) (C u) z)) ∧
      Continuous (fun q : I × ℝ => tangentMap 𝓘(ℝ, ℝ) (𝓡 2)
        (fun t => C q.1 (Circle.exp (2 * π * t))) ⟨q.2, (1 : ℝ)⟩) ∧ C 0 = c ∧ C 1 = c' := by
  have hsur := isOpenQuotientMap_circleExp.surjective
  constructor
  · rintro ⟨F, p, hF, hF', h, rfl, h1⟩
    choose s hs using hsur
    have hC (u : I) (t : ℝ) : toTorus (F u (s (Circle.exp (2 * π * t)))) = toTorus (F u t) := by
      obtain ⟨n, hn⟩ := circleExp_eq_iff.1 (hs (Circle.exp (2 * π * t)))
      obtain ⟨p, hp⟩ := (h u u.2).1.2.1
      refine toTorus_eq_iff.2 ⟨-(n • p), ?_⟩
      rw [hn, apply_add_intCast hp, latticePoint_neg, latticePoint_zsmul, add_neg_cancel_right]
    have hJ : Continuous fun q : I × ℝ => ((q.1 : ℝ), q.2) := by fun_prop
    refine ⟨fun u z => toTorus (F u (s z)), fun u => ?_, ?_, funext fun z => ?_, funext fun z => ?_⟩
    · exact (isImmersedCurve_iff_circleMap (h u u.2).1.1 (hC u)).1 (h u u.2)
    · refine (((isLocalDiffeomorph_toTorus.contMDiff).continuous_tangentMap (by simp)).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
          (Continuous.prodMk (f := fun q : I × ℝ => F q.1 q.2)
            (g := fun q : I × ℝ => deriv (F q.1) q.2) (hF.comp hJ) (hF'.comp hJ)))).congr
              fun q => ?_
      refine (tangentMap_toTorus_comp
        ((h q.1 q.1.2).2.1.differentiable (by simp) q.2)).symm.trans ?_
      exact congrArg (fun f => tangentMap 𝓘(ℝ, ℝ) (𝓡 2) f ⟨q.2, (1 : ℝ)⟩) (funext (hC q.1)).symm
    · exact (hc (s z)).symm.trans (congrArg c (hs z))
    · refine Eq.trans ?_ ((hc' (s z)).symm.trans (congrArg c' (hs z)))
      exact (toTorus_eq_iff.2 ⟨p, h1 _⟩).symm
  · rintro ⟨C, hC, hv, rfl, rfl⟩
    let K : C(I × ℝ, FlatTorus 2) := ⟨fun q => C q.1 (Circle.exp (2 * π * q.2)),
      (FiberBundle.continuous_proj _ _).comp hv⟩
    let F := isCoveringMap_toTorus.liftHomotopy K ⟨γ, hγ⟩ hc
    have hF (q : I × ℝ) : toTorus (F q) = K q :=
      congrFun (isCoveringMap_toTorus.liftHomotopy_lifts K ⟨γ, hγ⟩ hc) q
    have hi (u : I) : IsImmersedCurve fun t => F (u, t) :=
      (isImmersedCurve_iff_circleMap (F.continuous.comp (continuous_const.prodMk continuous_id))
        fun t => (hF (u, t)).symm).2 (hC u)
    have hd : Continuous fun q : I × ℝ => deriv (fun t => F (q.1, t)) q.2 := by
      refine (planeEquiv.symm.continuous.comp
        (FlatTorus.continuous_tangentBundle_snd.comp hv)).congr fun q => ?_
      refine (planeEquiv.symm_apply_eq).2 (Eq.trans ?_
        (mfderiv_toTorus_comp ((hi q.1).2.1.differentiable (by simp) q.2)))
      exact congrArg (fun f => (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f q.2 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
        (funext fun t => (hF (q.1, t)).symm)
    have hI : Continuous fun q : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    obtain ⟨p, hp⟩ := exists_latticePoint_of_toTorus_eq hγ' (hi 1).1.1
      fun t => (hc' t).symm.trans (hF (1, t)).symm
    refine ⟨fun u t => F (projIcc 0 1 zero_le_one u, t), p,
      F.continuous.comp hI, hd.comp hI, fun u _ => hi _, funext fun t => ?_, fun t => ?_⟩
    · simp only [projIcc_left]
      exact isCoveringMap_toTorus.liftHomotopy_zero K ⟨γ, hγ⟩ hc t
    · simp only [projIcc_right]
      exact hp t

end BorderedFloer.PuncturedTorus

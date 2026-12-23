/-
Connections for which the p₁-structure of a framing is parallel near the boundary.
-/
import Canon.Lemmas.Bordism.P1.Framing
import Canon.Lemmas.Bordism.P1.TwistParallel
import Canon.Lemmas.Manifold.VectorFieldThrough

/-!
# Parallel framings

The complexification of a smooth framing is parallel near the boundary for a connection `∇ + i B`
exactly when the framing is parallel near the boundary for `∇`, and `B` vanishes there.

## Main results

* `BordismB.isParallelP1_ofFraming_iff`.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}
  {B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}

/-- The coordinates of a vector in the trivialisation of a framing are its real components. -/
theorem collarValue_ofFraming (hF : IsFraming o τ) (p : EuclideanHalfSpace 1 × M)
    (w : TangentSpace boundingCorners (W.collar p)) :
    collarValue W (P1Lift.ofFraming hF) p w =
      modelCoord (Ring.inverse (collarFrameMap W τ (W.collar p)) w) := by
  have hβ (x : M) (v : EuclideanSpace ℝ (Fin 3)) : (P1Lift.ofFraming hF).toFun x (0, τ x v) =
      (1 : ComplexEnd 3) fun i => (v i : ℂ) := funext fun i =>
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w i : ℂ)) ((τ x).symm_apply_apply v)
  rw [collarValue_eq_twistLift W (g := fun _ => 1) hβ, twistLift, collarLift_collar,
    show extendEnd 1 = 1 by rw [extendEnd, sub_add_cancel]]
  rfl

/-- A sum of a real and an imaginary vector determines the two. -/
theorem modelCoord_eq_add_iff (d a b : BoundingModel) :
    modelCoord d = modelCoord a + Complex.I • modelCoord b ↔ d = a ∧ b = 0 := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h', map_zero, smul_zero, add_zero]⟩
  have h (i : Fin 4) : (boundingBasis.repr d i : ℂ) =
      boundingBasis.repr a i + Complex.I * boundingBasis.repr b i := by
    simpa only [modelCoord_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun h i
  exact ⟨boundingBasis.ext_elem fun i => by simpa using congrArg Complex.re (h i),
    boundingBasis.ext_elem fun i => by simpa using (congrArg Complex.im (h i)).symm⟩

/-- The derivative of the coordinates of a vector field in the trivialisation of a framing. -/
theorem mfderiv_collarValue_ofFraming (hF : IsFraming o τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {s : (q : W.carrier) → TangentSpace boundingCorners q} {p : EuclideanHalfSpace 1 × M}
    (hs : ContMDiffAt boundingCorners boundingCorners.tangent ∞
      (fun q => (⟨q, s q⟩ : TangentBundle boundingCorners W.carrier)) (W.collar p))
    (u : TangentSpace boundingCorners p) :
    mfderiv boundingCorners 𝓘(ℝ, Fin 4 → ℂ)
        (fun q => collarValue W (P1Lift.ofFraming hF) q (s (W.collar q))) p u =
      modelCoord (mvfderiv boundingCorners
        (fun q => Ring.inverse (collarFrameMap W τ q) (s q)) (W.collar p)
        (mfderiv boundingCorners boundingCorners W.collar p u)) := by
  have h := (modelCoord.hasFDerivAt.hasMFDerivAt.comp p
    (((contMDiffAt_frame_inverse W hτ hs).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (W.isLocalDiffeomorph_collar.mdifferentiable (by simp) p).hasMFDerivAt)).mfderiv
  refine (congrArg (fun f => mfderiv boundingCorners 𝓘(ℝ, Fin 4 → ℂ) f p u) (funext fun q =>
    collarValue_ofFraming hF q (s (W.collar q)))).trans (DFunLike.congr_fun h u)

/-- **The complexification of a framing is parallel near the boundary** for the connection `∇ + i B`
exactly when the framing is so for `∇`, and `B` vanishes near the boundary. -/
theorem isParallelP1_ofFraming_iff [CompactSpace M] (hF : IsFraming o τ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ) :
    IsParallelP1 W (P1Lift.ofFraming hF) cov B ↔ IsParallelNearBoundary W τ cov ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < ε → B (W.collar p) = 0 := by
  constructor
  · rintro ⟨ε, hε, h⟩
    have key {s : (q : W.carrier) → TangentSpace boundingCorners q}
        (hs : ContMDiff boundingCorners boundingCorners.tangent ∞
          (fun q => (⟨q, s q⟩ : TangentBundle boundingCorners W.carrier)))
        {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < ε)
        (v : TangentSpace boundingCorners (W.collar p)) :
        cov s (W.collar p) v = collarFrameMap W τ (W.collar p) (mvfderiv boundingCorners
          (fun q => Ring.inverse (collarFrameMap W τ q) (s q)) (W.collar p) v) ∧
        B (W.collar p) v (s (W.collar p)) = 0 := by
      obtain ⟨u, rfl⟩ := ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv
        (by simp)).surjective v
      have h₁ := (mfderiv_collarValue_ofFraming hF hτ (hs _) u).symm.trans ((h s hs p u hp).trans
        (congrArg₂ (fun a b : Fin 4 → ℂ => a + Complex.I • b) (collarValue_ofFraming hF p _)
          (collarValue_ofFraming hF p _)))
      obtain ⟨h₂, h₃⟩ := (modelCoord_eq_add_iff _ _ _).1 h₁
      refine ⟨?_, ?_⟩
      · rw [← collarFrameMap_ringInverse W (τ := τ) (mem_range_self p) (cov s (W.collar p) _)]
        exact congrArg (collarFrameMap W τ (W.collar p)) h₂.symm
      · rw [← collarFrameMap_ringInverse W (τ := τ) (mem_range_self p) (B (W.collar p) _ _)]
        exact (congrArg (collarFrameMap W τ (W.collar p)) h₃).trans (map_zero _)
    refine ⟨⟨ε, hε, fun i s hs p hp => ?_⟩, ε, hε, fun p hp => ?_⟩
    · set σ := cutField W τ ε (boundingBasis i)
      have hσ : ContMDiff boundingCorners boundingCorners.tangent ∞
          (fun q => (⟨q, σ q⟩ : TangentBundle boundingCorners W.carrier)) :=
        contMDiff_cutField W hτ hε _
      have hσF : ∀ᶠ q in 𝓝 (W.collar p), σ q = collarFrameMap W τ q (boundingBasis i) :=
        cutField_eventually_eq W hε (boundingBasis i) hp
      have hsσ : ∀ᶠ q in 𝓝 (W.collar p), s q = σ q := by
        filter_upwards [hσF, collar_lt_mem_nhds W hp] with q hq hq'
        obtain ⟨p', hp', rfl⟩ := hq'
        rw [hq, hs p' hp', collarFrameMap_collar, productFrameMap_boundingBasis]
      have hcov : cov s (W.collar p) = cov σ (W.collar p) := by
        refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq ?_
          ((hσ _).mdifferentiableAt (by simp)) univ_mem hsσ
        refine ((hσ _).mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
        filter_upwards [hsσ] with q hq
        exact congrArg (Bundle.TotalSpace.mk' BoundingModel q) hq
      have hconst : (fun q => Ring.inverse (collarFrameMap W τ q) (σ q)) =ᶠ[𝓝 (W.collar p)]
          fun _ => boundingBasis i := by
        filter_upwards [hσF, collar_lt_mem_nhds W hp] with q hq hq'
        rw [hq]
        exact ringInverse_apply (isUnit_of_bijective
          (bijective_collarFrameMap W τ (image_subset_range _ _ hq'))) _
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hcov, (key hσ hp v).1]
      show collarFrameMap W τ (W.collar p) (mfderiv boundingCorners 𝓘(ℝ, BoundingModel)
        (fun q => Ring.inverse (collarFrameMap W τ q) (σ q)) (W.collar p) v) = 0
      rw [hconst.mfderiv_eq, mfderiv_const]
      exact map_zero _
    · refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
      obtain ⟨s, hs, rfl⟩ := exists_contMDiff_vectorField_apply_eq (W.collar p) w
      exact (key hs hp v).2
  · rintro ⟨⟨δ, hδ, hpar⟩, ε, hε, hB⟩
    refine ⟨min δ ε, lt_min hδ hε, fun s hs p u hp => ?_⟩
    have hb : B (W.collar p) (mfderiv boundingCorners boundingCorners W.collar p u)
        (s (W.collar p)) = 0 := by
      rw [hB p (hp.trans_le (min_le_right _ _))]
      rfl
    refine (mfderiv_collarValue_ofFraming hF hτ (hs _) u).trans (Eq.trans ?_
      (congrArg₂ (fun a b : Fin 4 → ℂ => a + Complex.I • b) (collarValue_ofFraming hF p _)
        (collarValue_ofFraming hF p _)).symm)
    rw [cov_eq_frame W hτ hpar (hp.trans_le (min_le_left _ _)) (hs _), hb]
    exact (modelCoord_eq_add_iff _ _ _).2 ⟨(ringInverse_apply (isUnit_of_bijective
      (bijective_collarFrameMap W τ (mem_range_self p))) _).symm, map_zero _⟩

end BordismB

end

/-
The circles of a pointed diagram carried by a biholomorphism to the surface of another one.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Mathlib.RingTheory.Complex

/-!
# Carried families of circles

Let a biholomorphism between the surfaces of two pointed diagrams carry the basepoints of the
first to those of the second.  It carries the circles of the first diagram to the circles of a
diagram on the surface of the second, with the basepoints of the second, and is a diffeomorphism
of these diagrams.

## Main result

* `FloerAnalysis.exists_carriedFamilies`.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open Isotopy

variable {D D' : PointedDiagram}

/-- A family on the surface of `D'` with one basepoint of another family of basepoints in every
piece is a family for the basepoints of `D'`, when the two sets of basepoints agree. -/
theorem isDiagramFamily_of_range_eq {n k : ℕ} {c : Fin n → Circle → D'.Surface}
    {w : Fin k → D'.Surface} (hd : D'.d = n) (hw : range w = range D'.w)
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hoff : ∀ m, w m ∉ circleSet c)
    (hcomp : ∀ p ∉ circleSet c, ∃! m, w m ∈ connectedComponentIn (circleSet c)ᶜ p) :
    IsDiagramFamily D' fun i => c (Fin.cast hd i) := by
  subst hd
  have hk : ∀ k, ∃ m, w m = D'.w k := fun k => (Set.ext_iff.1 hw (D'.w k)).2 (mem_range_self k)
  choose τ hτ using hk
  refine ⟨hemb, hdis, fun k hk => hoff (τ k) (by rwa [hτ k]), fun p hp => ?_⟩
  obtain ⟨m, hm, huniq⟩ := hcomp p hp
  obtain ⟨k, hkm⟩ := (Set.ext_iff.1 hw (w m)).1 (mem_range_self m)
  refine ⟨k, ?_, fun k' hk' => D'.w_injective ?_⟩
  · show D'.w k ∈ _
    rwa [hkm]
  · rw [hkm, ← hτ k', huniq (τ k') (show w (τ k') ∈ _ by rwa [hτ k'])]

/-- **The carried circles** make a diagram on the surface of `D'` with the basepoints of `D'`, to
which `D` is diffeomorphic. -/
theorem exists_carriedFamilies (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) (hd : D'.d = D.d)
    (hw : e '' range D.w = range D'.w) (z : Set D.Surface) :
    ∃ (hl : IsDiagramFamily D' fun i => e ∘ D.lower (Fin.cast hd i))
      (hu : IsDiagramFamily D' fun i => e ∘ D.upper (Fin.cast hd i))
      (hx : CurveFamily.Crosses (fun i => e ∘ D.lower (Fin.cast hd i))
        fun i => e ∘ D.upper (Fin.cast hd i)),
      D.AreDiffeomorphic z (withCircles hl hu hx) (e '' z) := by
  let f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := fun x => contMDiffAt_iff.2 ⟨e.continuous.continuousAt,
        (contMDiffAt_iff.1 (e.contMDiff x)).2.restrict_scalars ℝ⟩
      contMDiff_invFun := fun x => contMDiffAt_iff.2 ⟨e.symm.continuous.continuousAt,
        (contMDiffAt_iff.1 (e.symm.contMDiff x)).2.restrict_scalars ℝ⟩ }
  have hf : IsOrientationPreservingOn f univ := fun x _ => by
    let A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) e x
    have hA : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) e x A :=
      (e.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
    have hA' : HasFDerivWithinAt (𝕜 := ℂ) (E := ℂ) (F := ℂ)
        (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x e) A (range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) x x) := hA.2
    have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (A.restrictScalars ℝ) :=
      ⟨hA.1, hA'.restrictScalars ℝ⟩
    have hm : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ) = A.restrictScalars ℝ := hR.mfderiv
    have hinj : Injective A := (e.mfderivToContinuousLinearEquiv (by simp) x).injective
    have h1 : A 1 ≠ 0 := fun h => one_ne_zero (hinj (h.trans (map_zero A).symm))
    have hl : (A.restrictScalars ℝ).toLinearMap = Algebra.lmul ℝ ℂ (A 1) :=
      LinearMap.ext fun v => (congrArg A (mul_one v)).symm.trans
        ((map_smul A v (1 : ℂ)).trans (mul_comm v (A 1)))
    have hdet : 0 < (A.restrictScalars ℝ).det := by
      show 0 < LinearMap.det (A.restrictScalars ℝ).toLinearMap
      rw [hl, ← Algebra.norm_apply, Algebra.norm_complex_apply]
      exact Complex.normSq_pos.2 h1
    exact hdet.trans_eq (congrArg (fun B : ℂ →L[ℝ] ℂ => B.det) hm.symm)
  let P := D.pushforward f hf
  have hPw : range P.w = range D'.w := (range_comp f D.w).trans hw
  have hrange : ∀ c : Fin D.d → Circle → D.Surface,
      (range fun i => range (f ∘ c i)) = range (range ∘ fun i => e ∘ c (Fin.cast hd i)) :=
    fun c => ((finCongr hd).surjective.range_comp fun i => range (f ∘ c i)).symm
  refine ⟨isDiagramFamily_of_range_eq hd hPw P.lower_isSmoothEmbedding
      P.lower_disjoint (fun m h => P.w_notMem m (Or.inl h)) P.lower_component,
    isDiagramFamily_of_range_eq hd hPw P.upper_isSmoothEmbedding
      P.upper_disjoint (fun m h => P.w_notMem m (Or.inr h)) P.upper_component,
    fun i j => P.transverse (Fin.cast hd i) (Fin.cast hd j),
    f, ⟨hf, hrange D.lower, hrange D.upper, hw⟩, rfl⟩

end FloerAnalysis

end

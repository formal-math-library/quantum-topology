import Canon.Export.Skein.DiscChange.Statements
import Canon.Lemmas.Export.Skein.ComponentRemoval
import Canon.Lemmas.Export.Skein.CurveInDisc
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# Deleting trivial circles of a diagram: proof

The diagram map of an interval bundle is injective and sends a link framed along the fibres whose
shadow has no double points to the class of this shadow; a circle inside a coordinate disc bounds
a smooth disc, so each deleted circle gives one loop value.

## Main results

* `Export.mk_eq_pow_smul_of_discChange_proved`: the proof.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Skein Skein.Fibred Skein.SurfaceDiagram

-- the instance paths of the statement, which the larger imports would replace
attribute [local instance 10000] chartedSpaceSelf ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot

/-- Deleting circles over discs multiplies the class by one loop value for each.

Route: `Export.boundsSmoothDisk_range_of_subset_disc` shows that a circle inside one of the discs
bounds a smooth disc, so that it is a trivial component of the shadow, and
`Export.skeinModule_mk_eq_pow_smul` removes these components. Departure: the skein relations are
not applied to the components one by one in the bundle; both sides are compared under the diagram
map of Przytycki's theorem, which is injective. -/
theorem mk_eq_pow_smul_of_discChange_proved
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ)
    (L L' : Skein.FramedLink I M) {n n' : ℕ} (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M)
    (_hreg : IsRegularProjection o p L b) (_hreg' : IsRegularProjection o p L' b')
    (hL : IsFibreFramedOver (𝓡∂ 2) p L b) (hL' : IsFibreFramedOver (𝓡∂ 2) p L' b')
    (hcross : IsCrossingFree fun i t => p (b i (t, 0)))
    {d : ℕ} (D : Fin d → Set F)
    (hdel : IsDiscDeletion (𝓡∂ 2) (fun i t => p (b i (t, 0))) (fun i t => p (b' i (t, 0))) D) :
    Skein.SkeinModule.mk o R A L =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (circlesOver (fun i t => p (b i (t, 0))) D).ncard •
        Skein.SkeinModule.mk o R A L' := by
  classical
  have hfib : IsFibred o p := isFibred_of_isIBundleWithZeroSection hE (by simp) hps o
  have hp : IsSmoothlyFibred o p := isSmoothlyFibred_of_isSectioned hfib hps.isSectioned
  obtain ⟨hsm, hb, hLb, himm, hv⟩ := hL
  obtain ⟨-, hb', hLb', himm', hv'⟩ := hL'
  obtain ⟨⟨hdisc, -⟩, hcross', hshadow⟩ := hdel
  -- regular shadows without crossings
  have regular : ∀ {m : ℕ} (c : Fin m → ℝ × ℝ → M) (δ : Fin m → ℝ → F), IsBandFamily I c →
      (∀ i t, p (c i (t, 0)) = δ i t) →
      (∀ i t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (δ i) t)) →
      (∀ i i' t t', δ i t = δ i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k) →
      IsRegularOver o p (fun i u => c i (u, 0)) Set.univ ∧
        crossingSet p (fun i u => c i (u, 0)) = ∅ := by
    intro m c δ hc hδ himm hone
    have hone' : ∀ i i' t t', p (c i (t, 0)) = p (c i' (t', 0)) → i = i' ∧ ∃ k : ℤ, t' = t + k :=
      fun i i' t t' h => hone i i' t t' (by rwa [hδ, hδ] at h)
    refine ⟨⟨fun f ψ hf i t _ hsrc h0 => ?_,
      fun f ψ hf i j t t' _ _ hij hne => absurd (hone' i j t t' hij) hne,
      fun i j k t t' t'' _ hij _ => Or.inl (hone' i j t t' hij)⟩,
      Set.eq_empty_iff_forall_notMem.2 ?_⟩
    · have hδsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (δ i) := by
        rw [show δ i = fun t => p (c i (t, 0)) from funext fun t => (hδ i t).symm]
        exact hsm.comp ((hc.1 i).comp (contMDiff_id.prodMk_space contMDiff_const))
      have hloc := (hp.2 f ψ hf).isLocalDiffeomorphAt (show δ i t ∈ f.source from hδ i t ▸ hsrc)
      have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (f ∘ δ i) t =
          (mfderiv (𝓡∂ 2) (𝓡 2) f (δ i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (δ i) t) :=
        mfderiv_comp t (hloc.mdifferentiableAt (by simp)) (hδsm.mdifferentiableAt (by simp))
      have hinj : Function.Injective (fderiv ℝ (f ∘ δ i) t) := by
        rw [← mfderiv_eq_fderiv, hcomp]
        exact (hloc.mfderivToContinuousLinearEquiv (by simp)).injective.comp (himm i t)
      have h1 : deriv (f ∘ δ i) t = 0 := by
        rw [show f ∘ δ i = fun u => f (p (c i (u, 0))) from funext fun u => by simp [hδ]]
        exact h0
      refine one_ne_zero (α := ℝ) (hinj ?_)
      rw [map_zero, fderiv_apply_one_eq_deriv, h1]
    · rintro y ⟨i, j, t, t', rfl, h2, hne⟩
      exact hne (hone' i j t t' h2.symm)
  have vertical : ∀ {m : ℕ} (c : Fin m → ℝ × ℝ → M), IsBandFamily I c →
      (∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => p (c i (t, u))) 0 = 0) → ∀ i t,
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (c i q)) (t, 0) ((0, 1) : ℝ × ℝ) = 0 := by
    intro m c hc h i t
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (t, u)) 0
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      ((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (c i q)) (t, 0) :=
      (hsm.comp (hc.1 i)).mdifferentiableAt (by simp)
    have h2 := (hd.hasMFDerivAt.comp (0 : ℝ) h1).mfderiv
    exact (DFunLike.congr_fun h2.symm (1 : ℝ)).trans (DFunLike.congr_fun (h i t) (1 : ℝ))
  obtain ⟨hr, h0⟩ := regular b _ hb (fun _ _ => rfl) himm hcross
  obtain ⟨hr', h0'⟩ := regular b' _ hb' (fun _ _ => rfl) himm' hcross'
  refine skeinModule_mk_eq_pow_smul hE hps.isSectioned hfib hb hb' hr h0 hr' h0'
    (vertical b hb hv) (vertical b' hb' hv') hLb hLb' (fun i hi => ?_) (Set.ext fun y => ?_)
  · obtain ⟨j, hj⟩ := hi
    obtain ⟨e, h1, h2, h3, hje⟩ := hdisc j
    exact boundsSmoothDisk_range_of_subset_disc ⟨h1, h2⟩ h3
      (hsm.comp ((hb.1 i).comp (contMDiff_id.prodMk_space contMDiff_const)))
      (fun t => congrArg p (hb.2.1 i t 0)) (himm i) (fun t t' h => (hcross i i t t' h).2)
      (hje ▸ hj)
  · simpa [Set.mem_iUnion] using Set.ext_iff.1 hshadow y

end Export

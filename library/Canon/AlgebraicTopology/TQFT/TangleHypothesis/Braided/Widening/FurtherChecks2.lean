import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Braided
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv


noncomputable section

namespace Manifold.CubeTangleNormalBundle

open Set Topology Bundle
open scoped Manifold ContDiff

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]

theorem isEmbedding_totalSpace_and_range (T : CubeTangle n k M) :
    IsEmbedding (fun q : TotalSpace (EuclideanSpace ℝ (Fin k))
        (EuclideanNormalBundle (modelWithCornersEuclideanQuadrant n) (n + k) T.toFun) =>
      ((q.proj, (Bundle.OrthogonalComplement.inclusion q).2) :
        M × EuclideanSpace ℝ (Fin (n + k)))) ∧
    range (fun q : TotalSpace (EuclideanSpace ℝ (Fin k))
        (EuclideanNormalBundle (modelWithCornersEuclideanQuadrant n) (n + k) T.toFun) =>
      ((q.proj, (Bundle.OrthogonalComplement.inclusion q).2) :
        M × EuclideanSpace ℝ (Fin (n + k)))) =
      {x | x.2 ∈ normalSpace (modelWithCornersEuclideanQuadrant n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun x.1} := by
  let _ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + k)))
      fun y : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) (T.toFun y)) :=
    inferInstanceAs (TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + k)))
      (T.toFun *ᵖ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))))))
  have h1 : IsInducing (Bundle.OrthogonalComplement.inclusion (F' := EuclideanSpace ℝ (Fin k))
      (E := fun y : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) (T.toFun y))
      (F := EuclideanSpace ℝ (Fin (n + k)))
      (S := fun y : M => LinearMap.range (mfderiv (modelWithCornersEuclideanQuadrant n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun y :
          TangentSpace (modelWithCornersEuclideanQuadrant n) y →ₗ[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) (T.toFun y)))) :=
    ⟨rfl⟩
  have h2 := inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin (n + k)))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))) T.toFun
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
  have hg : IsInducing ((fun q : M × EuclideanSpace ℝ (Fin (n + k)) =>
      (q.1, (⟨T.toFun q.1, q.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        (EuclideanSpace ℝ (Fin (n + k)))))) ∘ fun q : TotalSpace (EuclideanSpace ℝ (Fin k))
        (EuclideanNormalBundle (modelWithCornersEuclideanQuadrant n) (n + k) T.toFun) =>
          ((q.proj, (Bundle.OrthogonalComplement.inclusion q).2) :
            M × EuclideanSpace ℝ (Fin (n + k)))) :=
    h2.comp h1
  refine ⟨⟨IsInducing.of_comp ?_ ?_ hg, ?_⟩, ?_⟩
  · exact (continuous_fst.prodMk (continuous_snd.comp (e.continuous.comp continuous_snd))).comp
      hg.continuous
  · exact continuous_fst.prodMk (e.symm.continuous.comp
      ((T.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd))
  · rintro ⟨p, v⟩ ⟨p', v'⟩ h
    have hp : p = p' := congrArg Prod.fst h
    subst hp
    have hv : v = v' := Subtype.ext (congrArg Prod.snd h)
    rw [hv]
  · ext ⟨p, w⟩
    constructor
    · rintro ⟨⟨p', v⟩, h⟩
      obtain ⟨rfl, rfl⟩ := h
      exact v.2
    · intro hw
      exact ⟨⟨p, ⟨w, hw⟩⟩, rfl⟩

theorem finrank_fibre (T : CubeTangle n k M) (p : M) :
    Module.finrank ℝ
      (EuclideanNormalBundle (modelWithCornersEuclideanQuadrant n) (n + k) T.toFun p) = k := by
  have : FiniteDimensional ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) (T.toFun p)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + k))))
  have hA := LinearMap.finrank_range_of_inj (T.mfderiv_injective p)
  have h := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (mfderiv (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p :
        TangentSpace (modelWithCornersEuclideanQuadrant n) p →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) (T.toFun p)))
  rw [hA] at h
  have hn : Module.finrank ℝ (TangentSpace (modelWithCornersEuclideanQuadrant n) p) = n :=
    finrank_euclideanSpace_fin
  have hnk : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) (T.toFun p)) = n + k :=
    finrank_euclideanSpace_fin
  rw [hn, hnk] at h
  change Module.finrank ℝ (LinearMap.range (mfderiv (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p :
        TangentSpace (modelWithCornersEuclideanQuadrant n) p →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) (T.toFun p)))ᗮ = k
  omega

theorem isUnit_adjoint_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (hA : Function.Injective A) :
    IsUnit ((ContinuousLinearMap.adjoint A).comp A) := by
  have hinj : Function.Injective ((ContinuousLinearMap.adjoint A).comp A) := by
    intro x y hxy
    have h0 : (ContinuousLinearMap.adjoint A).comp A (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h2 : @inner ℝ F _ (A (x - y)) (A (x - y)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left A (x - y) (A (x - y))]
      exact (congrArg (fun z => @inner ℝ E _ z (x - y)) h0).trans (inner_zero_left _)
    have h3 : A (x - y) = 0 := inner_self_eq_zero.1 h2
    exact sub_eq_zero.1 (hA (by rw [h3, map_zero]))
  refine ⟨(LinearEquiv.ofInjectiveEndo
    ((ContinuousLinearMap.adjoint A).comp A : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv.toUnit, ?_⟩
  ext x
  rfl

theorem starProjection_eq_of_range_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (hA : Function.Injective A)
    (K : Submodule ℝ F) (hK : LinearMap.range (A : E →ₗ[ℝ] F) = K) (u : F) :
    K.starProjection u =
      A (Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)
        (ContinuousLinearMap.adjoint A u)) := by
  subst hK
  have hG := isUnit_adjoint_comp A hA
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range.2 ⟨_, rfl⟩) ?_
  intro w hw
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hw
  rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_left A z, map_sub]
  have h1 : ContinuousLinearMap.adjoint A (A (Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)
      (ContinuousLinearMap.adjoint A u))) = ContinuousLinearMap.adjoint A u :=
    congrArg (fun L : E →L[ℝ] E => L (ContinuousLinearMap.adjoint A u))
      (Ring.mul_inverse_cancel _ hG)
  rw [h1, sub_self, inner_zero_left]

def differential (T : CubeTangle n k M) (p : M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
  mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p

def tangentImage (T : CubeTangle n k M) (p : M) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))) :=
  LinearMap.range (differential T p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + k)))

theorem mem_tangentImage_orthogonal_iff (T : CubeTangle n k M) (p : M)
    (w : EuclideanSpace ℝ (Fin (n + k))) :
    w ∈ (tangentImage T p)ᗮ ↔ w ∈ normalSpace (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p := by
  simp only [normalSpace, Bundle.orthogonalComplement, tangentImage]
  constructor
  · intro h u hu
    exact h u hu
  · intro h u hu
    exact h u hu

theorem continuous_starProjection_tangentImage (T : CubeTangle n k M) :
    Continuous fun p : M => (tangentImage T p).starProjection := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set e := trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace (modelWithCornersEuclideanQuadrant n) : M → Type _) p₀ with he
  set D : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
    inTangentCoordinates (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) id T.toFun
      (fun p => mfderiv (modelWithCornersEuclideanQuadrant n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p) p₀ with hD
  have hDc : ContinuousAt D p₀ :=
    ((T.contMDiff p₀).mfderiv_const (m := 0) (by simp)).continuousAt
  have hp₀ : p₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ p₀
  have hDp : ∀ p ∈ e.baseSet, ∀ u, D p u = mfderiv (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p (e.symm p u) := by
    intro p hp u
    have hs := Trivialization.symmL_apply (R := ℝ) e hp u
    simp only [hD, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space, id_eq]
    exact congrArg (mfderiv (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p) hs
  have hsymm : ∀ p ∈ e.baseSet, Function.Injective (e.symm p) := by
    intro p hp u u' h
    have h1 := e.apply_mk_symm hp u
    have h2 := e.apply_mk_symm hp u'
    rw [h] at h1
    exact congrArg Prod.snd (h1.symm.trans h2)
  have hDinj : ∀ p ∈ e.baseSet, Function.Injective (D p) := by
    intro p hp u u' h
    rw [hDp p hp, hDp p hp] at h
    exact hsymm p hp (T.mfderiv_injective p h)
  have hDrange : ∀ p ∈ e.baseSet,
      LinearMap.range (D p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + k))) =
        tangentImage T p := by
    intro p hp
    ext w
    simp only [tangentImage, differential, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm p u, (hDp p hp u).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨(e ⟨p, v⟩).2, ?_⟩
      rw [hDp p hp]
      exact congrArg (mfderiv (modelWithCornersEuclideanQuadrant n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p) (e.symm_apply_apply_mk hp v)
  have hadj : Continuous fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) =>
      ContinuousLinearMap.adjoint A :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin (n + k)))).continuous
  have hinv : ContinuousAt
      (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) =>
        Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)) (D p₀) := by
    obtain ⟨u, hu⟩ := isUnit_adjoint_comp (D p₀) (hDinj p₀ hp₀)
    have hi : ContinuousAt Ring.inverse ((ContinuousLinearMap.adjoint (D p₀)).comp (D p₀)) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (x := D p₀)
      (f := fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) =>
        (ContinuousLinearMap.adjoint A).comp A) hi (hadj.clm_comp continuous_id).continuousAt
  have hΦ : ContinuousAt
      (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) =>
        A.comp ((Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)).comp
          (ContinuousLinearMap.adjoint A))) (D p₀) :=
    continuousAt_id.clm_comp (hinv.clm_comp hadj.continuousAt)
  refine (hΦ.comp hDc).congr ?_
  filter_upwards [e.open_baseSet.mem_nhds hp₀] with p hp
  refine ContinuousLinearMap.ext fun w => ?_
  exact (starProjection_eq_of_range_eq (D p) (hDinj p hp) _ (hDrange p hp) w).symm

abbrev QuotientNormalBundle (T : CubeTangle n k M) (p : M) : Type :=
  EuclideanSpace ℝ (Fin (n + k)) ⧸ tangentImage T p

abbrev quotientNormalBundleTopology (T : CubeTangle n k M) :
    TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin k)) (QuotientNormalBundle T)) :=
  TopologicalSpace.coinduced (fun x : M × EuclideanSpace ℝ (Fin (n + k)) =>
    (⟨x.1, Submodule.Quotient.mk x.2⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin k)) (QuotientNormalBundle T))) inferInstance

theorem exists_homeomorph_quotientNormalBundle (T : CubeTangle n k M) :
    ∃ Φ : @Homeomorph (TotalSpace (EuclideanSpace ℝ (Fin k))
        (EuclideanNormalBundle (modelWithCornersEuclideanQuadrant n) (n + k) T.toFun))
      (TotalSpace (EuclideanSpace ℝ (Fin k)) (QuotientNormalBundle T)) _
      (quotientNormalBundleTopology T),
      ∀ q, Φ q = ⟨q.proj, Submodule.Quotient.mk
        ((Bundle.OrthogonalComplement.inclusion q).2 : EuclideanSpace ℝ (Fin (n + k)))⟩ := by
  let _ := quotientNormalBundleTopology T
  have hemb := (isEmbedding_totalSpace_and_range T).1
  have hR := continuous_starProjection_tangentImage T
  have hker : ∀ p : M, tangentImage T p ≤
      LinearMap.ker (LinearMap.id - ((tangentImage T p).starProjection :
        EuclideanSpace ℝ (Fin (n + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + k)))) := by
    intro p u hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.2 hu, sub_self]
  have hval : ∀ (p : M) (x : QuotientNormalBundle T p),
      (tangentImage T p).liftQ _ (hker p) x ∈
        normalSpace (modelWithCornersEuclideanQuadrant n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p := by
    intro p x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (mem_tangentImage_orthogonal_iff T p _).1
      (Submodule.sub_starProjection_mem_orthogonal w)
  refine ⟨{
      toFun := fun q => ⟨q.proj, Submodule.Quotient.mk
        ((Bundle.OrthogonalComplement.inclusion q).2 : EuclideanSpace ℝ (Fin (n + k)))⟩,
      invFun := fun x => ⟨x.proj, ⟨_, hval x.proj x.2⟩⟩,
      left_inv := ?_,
      right_inv := ?_,
      continuous_toFun := ?_,
      continuous_invFun := ?_ }, fun _ => rfl⟩
  · rintro ⟨p, v⟩
    set w : EuclideanSpace ℝ (Fin (n + k)) := v.1 with hw
    have hv : w ∈ (tangentImage T p)ᗮ := (mem_tangentImage_orthogonal_iff T p w).2 v.2
    have h : (⟨_, hval p (Submodule.Quotient.mk w)⟩ :
        EuclideanNormalBundle (modelWithCornersEuclideanQuadrant n) (n + k) T.toFun p) = v := by
      apply Subtype.ext
      change w - (tangentImage T p).starProjection w = w
      rw [(Submodule.starProjection_apply_eq_zero_iff _).2 hv, sub_zero]
    exact congrArg (TotalSpace.mk p) h
  · rintro ⟨p, x⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h : (Submodule.Quotient.mk (w - (tangentImage T p).starProjection w) :
        QuotientNormalBundle T p) = Submodule.Quotient.mk w := by
      rw [Submodule.Quotient.eq, sub_sub_cancel_left]
      exact (tangentImage T p).neg_mem (Submodule.starProjection_apply_mem _ w)
    exact congrArg (TotalSpace.mk p) h
  · exact (continuous_coinduced_rng (f := fun x : M × EuclideanSpace ℝ (Fin (n + k)) =>
      (⟨x.1, Submodule.Quotient.mk x.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin k)) (QuotientNormalBundle T)))).comp hemb.continuous
  · refine continuous_coinduced_dom.2 ?_
    refine hemb.toIsInducing.continuous_iff.2 ?_
    exact continuous_fst.prodMk (continuous_snd.sub ((hR.comp continuous_fst).clm_apply
      continuous_snd))

end Manifold.CubeTangleNormalBundle

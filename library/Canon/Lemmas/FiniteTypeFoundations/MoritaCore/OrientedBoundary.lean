/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.Manifold.BoundarySide
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.OrientedBoundary

/-!
# Surfaces in the oriented boundary of a three-manifold

Let an oriented three-manifold `W` with boundary be embedded in an oriented three-manifold `M`,
preserving orientation, and let `H₁` be its image.  An embedding of a surface in the oriented
boundary of `W` is an orientation preserving embedding in `∂H₁` exactly when it preserves
orientation.

## Main results

* `FiniteTypeFoundations.isBoundaryOrientedEmbedding_iff_preservesAt`
-/

open Module Set Filter Topology
open scoped Manifold ContDiff

namespace FiniteTypeFoundations

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- Where a map preserves orientation, a frame is positive exactly when its image is. -/
theorem orientation_eq_iff_of_preservesAt {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation J N} {f : M → N} {x : M} (hf : o.PreservesAt o' f x)
    (hn : finrank ℝ E = finrank ℝ E') (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
    (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)))
    (h : ∀ i, mfderiv I J f x (b i) = c (Fin.cast hn i)) :
    b.orientation = o.toFun x ↔ c.orientation = o'.toFun (f x) := by
  obtain ⟨A, hA, hAo⟩ := hf
  have hc : c = (b.map A).reindex (finCongr hn) := Basis.eq_of_apply_eq fun i => by
    rw [Basis.reindex_apply, Basis.map_apply, hA]
    exact (h ((finCongr hn).symm i)).symm
  rw [← hAo, hc, Basis.orientation_reindex, Basis.orientation_map]
  exact ((_root_.Orientation.reindex ℝ _ _).injective.comp
    (_root_.Orientation.map _ A).injective).eq_iff.symm

end Frames

/-- If a basis vector has a nonzero coordinate, another vector can take its place. -/
theorem exists_basis_update {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (c : Basis ι ℝ V) (k : ι) {v : V} (hv : c.coord k v ≠ 0) :
    ∃ c' : Basis ι ℝ V, ⇑c' = Function.update c k v := by
  have h : IsUnit (c.det (Function.update c k v)) := by
    rw [Basis.det_update_self]
    exact hv.isUnit
  obtain ⟨h₁, h₂⟩ := (Module.Basis.is_basis_iff_det c).2 h
  exact ⟨Basis.mk h₁ h₂.ge, Basis.coe_mk _ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **Surfaces in an oriented boundary.** Let the oriented three-manifold `W` with boundary be
embedded in `M` by `ι`, preserving orientation, and let the surface `F` be its oriented boundary. An
embedding `k` of a surface `S` in `F` gives an orientation preserving embedding in the boundary of
the image of `W` exactly when it preserves orientation at the interior points of `S`. -/
theorem isBoundaryOrientedEmbedding_iff_preservesAt {o : Manifold.Orientation I S}
    {oF : Manifold.Orientation J F} {oW : Manifold.Orientation (𝓡∂ 3) W}
    {oM : Manifold.Orientation (𝓡 3) M} {ι : W → M} (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι)
    (hιe : IsEmbedding ι) (hιo : oW.Preserves oM ι) {j : F → W} (hj : ContMDiff J (𝓡∂ 3) ∞ j)
    (hjo : oF.IsBoundary j oW) {k : S → F} (hk : ContMDiff I J ∞ k) (hke : IsEmbedding k)
    (hkd : ∀ x, Function.Injective (mfderiv I J k x)) (hE : finrank ℝ E = 2) :
    IsBoundaryOrientedEmbedding o oM (range ι) (ι ∘ j ∘ k) ↔
      ∀ x ∉ I.boundary S, o.PreservesAt oF k x := by
  obtain ⟨-, hje, hjr, hjd, hF, hjF⟩ := hjo
  have h3 : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp [hE]
  have hEF : finrank ℝ E = finrank ℝ E' := by omega
  have hb (y : F) : (𝓡∂ 3).IsBoundaryPoint (j y) := hjr.subset (mem_range_self y)
  have hιd (p : W) : Function.Injective (mfderiv (𝓡∂ 3) (𝓡 3) ι p) := by
    obtain ⟨A, hA, -⟩ := hιo p
    exact fun u v h => A.injective (by rw [hA, hA, h])
  have hjk : ContMDiff I (𝓡∂ 3) ∞ (j ∘ k) := hj.comp hk
  have hd₁ (x : S) : mfderiv I (𝓡∂ 3) (j ∘ k) x =
      (mfderiv J (𝓡∂ 3) j (k x)).comp (mfderiv I J k x) :=
    mfderiv_comp x (hj.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))
  have hd₂ (x : S) : mfderiv I (𝓡 3) (ι ∘ j ∘ k) x =
      (mfderiv (𝓡∂ 3) (𝓡 3) ι (j (k x))).comp (mfderiv I (𝓡∂ 3) (j ∘ k) x) :=
    mfderiv_comp x (hι.mdifferentiableAt (by simp)) (hjk.mdifferentiableAt (by simp))
  have chain (y : F) (b : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J y))
      (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) (j y)))
      (c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (ι (j y))))
      (h₀ : Manifold.IsOutwardPointing (𝓡∂ 3) (j y) (c (Fin.cast hF 0)))
      (h₁ : ∀ i : Fin (finrank ℝ E'), c (Fin.cast hF i.succ) = mfderiv J (𝓡∂ 3) j y (b i))
      (h₂ : ∀ i, mfderiv (𝓡∂ 3) (𝓡 3) ι (j y) (c i) = c' i) :
      b.orientation = oF.toFun y ↔ c'.orientation = oM.toFun (ι (j y)) :=
    (hjF y b c h₀ h₁).trans (orientation_eq_iff_of_preservesAt (hιo _) rfl c c' h₂)
  let ν : EuclideanSpace ℝ (Fin 3) := -EuclideanSpace.single 0 1
  have hν : -ν 0 = 1 := by simp [ν]
  constructor
  · rintro ⟨-, -, -, -, h', h⟩ x hx
    obtain ⟨f, v, hf, hf0, hside, hv, hbc⟩ := h x hx
    have hxi : I.IsInteriorPoint x := (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨b, hbo⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
        b.orientation = o.toFun x :=
      ⟨(show Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) from
        finBasis ℝ E).adjustToOrientation (o.toFun x), Basis.orientation_adjustToOrientation _ _⟩
    have hjkm : MDifferentiableAt I (𝓡∂ 3) (j ∘ k) x := hjk.mdifferentiableAt (by simp)
    obtain ⟨c, hc₀, hcs⟩ := Manifold.exists_basis_isOutwardPointing hjkm hxi (hb (k x))
      (by rw [hd₁]; exact (hjd _).comp (hkd x)) h3 b
    obtain ⟨B, hB, -⟩ := hιo (j (k x))
    let D : TangentSpace (𝓡 3) (ι (j (k x))) →ₗ[ℝ] ℝ :=
      (mfderiv (𝓡 3) 𝓘(ℝ) f (ι (j (k x)))).toLinearMap
    have hD (u : TangentSpace (𝓡∂ 3) (j (k x))) (hu : 0 ≤ @id (EuclideanSpace ℝ (Fin 3)) u 0) :
        D (B u) ≤ 0 :=
      (congrArg D (hB u)).trans_le (Manifold.mfderiv_mfderiv_nonpos
        (hι.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) hf0 hside (hb (k x)) hu)
    have hDs (i : Fin (finrank ℝ E)) : D (B (c (Fin.cast h3 i.succ))) = 0 := by
      have h0 := Manifold.mfderiv_apply_zero_eq_zero hjkm hxi (hb (k x)) (b i)
      rw [← hcs] at h0
      refine (hD _ h0.ge).antisymm (neg_nonpos.1 ?_)
      rw [← map_neg, ← map_neg]
      exact hD _ (neg_nonneg.2 h0.le)
    have hD₀ : 0 ≤ D (B (c (Fin.cast h3 0))) := by
      have h0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc₀).2
      rw [← neg_nonpos, ← map_neg, ← map_neg]
      exact hD _ (neg_nonneg.2 h0.le)
    have hne (i) (hi : i ≠ Fin.cast h3 0) : D (c.map B i) = 0 := by
      obtain ⟨i, rfl⟩ : ∃ i', i = Fin.cast h3 i' := ⟨Fin.cast h3.symm i, rfl⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h => hi (congrArg _ h)
      rw [Basis.map_apply]
      exact hDs i
    have hDv : D v = (c.map B).coord (Fin.cast h3 0) v * D (B (c (Fin.cast h3 0))) := by
      conv_lhs => rw [← (c.map B).sum_repr v]
      rw [map_sum, Finset.sum_eq_single (Fin.cast h3 0)
        (fun i _ hi => by rw [map_smul, hne i hi, smul_zero]) fun h => (h (Finset.mem_univ _)).elim,
        map_smul, smul_eq_mul, Basis.map_apply]
      rfl
    obtain ⟨c', hc'⟩ := exists_basis_update (c.map B) (Fin.cast h3 0) (v := v) fun h0 =>
      hv.ne' (hDv.trans (by rw [h0, zero_mul]))
    have ho : c'.orientation = oM.toFun (ι (j (k x))) := by
      refine (hbc b c' (by rw [hc']; exact Function.update_self _ _ _) fun i => ?_).1 hbo
      rw [hc', hd₂, hd₁]
      refine (Function.update_of_ne (by simp [Fin.ext_iff]) _ _).trans ?_
      rw [Basis.map_apply, hcs, hB, hd₁]
      rfl
    have hv' : 0 < D v := hv
    have ho' : (c.map B).orientation = c'.orientation := by
      refine Basis.orientation_eq_of_forall_ne _ _ (Fin.cast h3 0)
        (fun i hi => by rw [hc', Function.update_of_ne hi]) (-D)
        (fun i hi => by rw [hc', Function.update_of_ne hi, LinearMap.neg_apply, hne i hi, neg_zero])
        ?_ ?_
      · rw [LinearMap.neg_apply, neg_lt_zero, Basis.map_apply]
        refine hD₀.lt_of_ne fun h0 => hv'.ne' ?_
        rw [hDv, ← h0, mul_zero]
      · rw [LinearMap.neg_apply, neg_lt_zero, hc', Function.update_self]
        exact hv'
    have : FiniteDimensional ℝ E' := .of_finrank_pos (by omega)
    let A₀ : E ≃ₗ[ℝ] E' := LinearMap.linearEquivOfInjective
      (show E →L[ℝ] E' from mfderiv I J k x).toLinearMap (hkd x) hEF
    let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (k x) := A₀
    have hA (i : Fin (finrank ℝ E)) :
        mfderiv I J k x (b i) = (b.map A).reindex (finCongr hEF) (Fin.cast hEF i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    refine Manifold.Orientation.preservesAt_of_basis hEF b hbo _ ?_ hA
    refine (chain _ _ c (c.map B) hc₀ (fun i => ?_) fun i => ?_).2 (ho'.trans ho)
    · rw [show (b.map A).reindex (finCongr hEF) i = mfderiv I J k x (b (Fin.cast hEF.symm i)) from
        (hA (Fin.cast hEF.symm i)).symm]
      refine (hcs (Fin.cast hEF.symm i)).trans ?_
      rw [hd₁]
      rfl
    · rw [Basis.map_apply, hB]
  · intro h
    refine ⟨hι.comp hjk, hιe.comp (hje.comp hke), ?_, fun x => ?_, h3, fun x hx => ?_⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨f, hf, hf0, hside, hfd⟩ := Manifold.exists_boundarySide hι hιe (hb (k x)) (hιd _)
      refine ⟨subset_closure (mem_range_self _), fun hi => ?_⟩
      have hm : IsLocalMax f (ι (j (k x))) := by
        filter_upwards [hside, mem_interior_iff_mem_nhds.1 hi] with y hy hy'
        exact (hy.1 hy').trans_eq hf0.symm
      exact one_pos.not_ge (((hfd ν).trans hν).symm.trans_le
        (Manifold.mfderiv_nonpos_of_isLocalMax (hf.mdifferentiableAt (by simp)) hm (by simp)))
    · rw [hd₂, hd₁]
      exact (hιd _).comp ((hjd _).comp (hkd x))
    · obtain ⟨f, hf, hf0, hside, hfd⟩ := Manifold.exists_boundarySide hι hιe (hb (k x)) (hιd _)
      refine ⟨f, mfderiv (𝓡∂ 3) (𝓡 3) ι (j (k x)) ν, hf, hf0, hside, ?_, fun b c hc₀ hcs => ?_⟩
      · exact one_pos.trans_eq ((hfd ν).trans hν).symm
      · obtain ⟨A, hA, -⟩ := h x hx
        obtain ⟨B, hB, -⟩ := hιo (j (k x))
        have hb' (i : Fin (finrank ℝ E)) :
            mfderiv I J k x (b i) = (b.map A).reindex (finCongr hEF) (Fin.cast hEF i) := by
          rw [Basis.reindex_apply, Basis.map_apply, hA]
          rfl
        refine (orientation_eq_iff_of_preservesAt (h x hx) hEF b _ hb').trans
          (chain _ _ (c.map B.symm) c ?_ (fun i => ?_) fun i => ?_)
        · have hc' : (c.map B.symm) (Fin.cast hF 0) = ν := (Basis.map_apply _ _ _).trans
            ((congrArg B.symm (hc₀.trans (hB ν).symm)).trans (B.symm_apply_apply _))
          rw [hc']
          exact (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb _, by linarith⟩
        · rw [show (b.map A).reindex (finCongr hEF) i = mfderiv I J k x (b (Fin.cast hEF.symm i))
            from (hb' (Fin.cast hEF.symm i)).symm, Basis.map_apply, LinearEquiv.symm_apply_eq, hB]
          refine (hcs (Fin.cast hEF.symm i)).trans ?_
          rw [hd₂, hd₁]
          rfl
        · rw [Basis.map_apply, ← hB, B.apply_symm_apply]

end FiniteTypeFoundations

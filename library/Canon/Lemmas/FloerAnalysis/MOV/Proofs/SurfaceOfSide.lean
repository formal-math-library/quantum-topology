/-
The frontier of a side as an oriented Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.FlowDiagram
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceOfSide.Basic
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting

/-!
# The surface of a side

A side is moved by flows from the low side of a node, so the collar of the middle surface is
carried to a product neighbourhood of its frontier. A Riemann surface diffeomorphic to the middle
surface then parametrises the frontier with the normal out of the side last.

## Main results

* `FloerAnalysis.MOV.exists_surface`: the Riemann surface on the frontier.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3}

/-- The middle surface of a node is closed of the genus of the node. -/
theorem isOfType_middle (N : SplittingNode M) :
    Surface.IsOfType N.middle.surface.carrier N.genus 0 0 := by
  have h := N.middle.isHeegaardSplitting 0
  rw [neg_zero] at h
  have hH := Bridge.isHeegaardSplitting_ofOther h
  have hι : IsEmbedding fun p => N.middle.collar (p, (0 : ℝ)) :=
    (Continuous.isClosedEmbedding (N.middle.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
      fun _ _ e => congrArg Prod.fst (N.middle.injective e)).isEmbedding
  have hr : range (fun p => N.middle.collar (p, (0 : ℝ))) =
      N.middle.sideBelow 0 ∩ N.middle.reverse.sideBelow 0 := by
    have hmid : N.middle.sideBelow 0 ∩ N.middle.reverse.sideBelow 0 =
        N.middle.collar '' (univ ×ˢ {0}) := by simpa using N.middle.sideBelow_inter_reverse 0
    rw [hmid]
    ext x
    simp
  obtain ⟨e₁⟩ := hH.nonempty_homeomorph_inter
  obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard N.genus
  exact Surface.isOfType_of_homeomorph_standard
    ((hι.toHomeomorph.trans (Homeomorph.setCongr hr)).trans (e₁.trans e₂))

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- For an orientation preserving collar with the set at the negative heights, the two coordinate
directions of the surface followed by a direction out of the set form a positive frame. -/
theorem isPositiveFrame_of_collar {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {C : S × ℝ → M.carrier} (hC : IsLocalDiffeomorph ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hCo : (oS.prod Diag.lineOrientation).Preserves (Manifold.Orientation.ofOther M.orientation) C)
    {U : Set M.carrier} (hU : ∀ p t, C (p, t) ∈ U ↔ t < 0) (x : S) (v : EuclideanSpace ℝ (Fin 3))
    {h : M.carrier → ℝ} (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (C (x, 0)))
    (hUh : ∀ᶠ y in 𝓝 (C (x, 0)), y ∈ U ↔ h y < 0)
    (hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (C (x, 0)) v) :
    IsPositiveFrame (M.orientation.orient (C (x, 0))) fun i =>
      ![differential 𝓘(ℝ, ℂ) (𝓡 3) (Diag.level C) x 1,
        differential 𝓘(ℝ, ℂ) (𝓡 3) (Diag.level C) x Complex.I, v]
        (Fin.cast finrank_euclideanSpace_fin i) := by
  set A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) C (x, 0) with hA
  have hCd := (hC.mdifferentiable (by simp) ((x, 0) : S × ℝ)).hasMFDerivAt
  have hhor : ∀ a, differential 𝓘(ℝ, ℂ) (𝓡 3) (Diag.level C) x a = A (a, 0) := fun a => by
    have hd : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (Diag.level C) x
        (A.comp ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ))) :=
      hCd.comp x ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) x).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (0 : ℝ) x))
    exact DFunLike.congr_fun hd.mfderiv a
  obtain ⟨⟨a, t⟩, rfl⟩ : ∃ q, A q = v := by
    refine (?_ : Surjective A) v
    rw [hA, ← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC (x, 0)) (by simp)]
    exact ((hC (x, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective
  -- the derivative of `h` along the collar
  set q := extChartAt 𝓘(ℝ, ℂ) x x
  set P : ℂ × ℝ → M.carrier := fun y => C ((extChartAt 𝓘(ℝ, ℂ) x).symm y.1, y.2)
  have hPx : P (q, 0) = C (x, 0) := by simp [P, q]
  set G : ℂ × ℝ → ℝ := fun y => h (P y)
  let dh : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := differential (𝓡 3) 𝓘(ℝ, ℝ) h (C (x, 0))
  set L : ℂ × ℝ →L[ℝ] ℝ := dh.comp A
  have hdG : HasFDerivAt G L (q, 0) := by
    have h1 := (hh.hasMFDerivAt.comp ((x, 0) : S × ℝ) hCd).2
    simp only [writtenInExtChartAt, ModelWithCorners.Boundaryless.range_eq_univ, extChartAt_prod,
      extChartAt_model_space_eq_id] at h1
    exact hasFDerivWithinAt_univ.1 h1
  have hG0 : ∀ᶠ y in 𝓝 (q, (0 : ℝ)), G y < 0 ↔ y.2 < 0 := by
    have hcont : ContinuousAt P (q, 0) :=
      (hC.contMDiff.continuous.continuousAt).comp
        (((continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).comp_of_eq continuousAt_fst rfl).prodMk
          continuousAt_snd)
    exact (hcont.tendsto.eventually (hPx.symm ▸ hUh)).mono fun y hy => hy.symm.trans (hU _ _)
  have hzero : G (q, 0) = 0 := by
    refine le_antisymm ?_ (not_lt.1 fun hn => lt_irrefl (0 : ℝ) (hG0.self_of_nhds.1 hn))
    have ht : Tendsto (fun s : ℝ => (q, s)) (𝓝[<] 0) (𝓝 (q, 0)) :=
      ((Continuous.prodMk_right q).tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (hdG.continuousAt.tendsto.comp ht) ?_
    filter_upwards [ht.eventually hG0, self_mem_nhdsWithin] with s hs hs'
    exact (hs.2 hs').le
  have ha : L (a, 0) = 0 := by
    have hline : HasDerivAt (fun s : ℝ => G (q + s • a, 0)) (L (a, 0)) 0 := by
      have hl : HasDerivAt (fun s : ℝ => (q + s • a, (0 : ℝ))) (a, 0) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q).prodMk
          (hasDerivAt_const 0 (0 : ℝ))).congr_deriv (by simp)
      exact hdG.comp_hasDerivAt_of_eq 0 hl (by simp)
    refine IsLocalMin.hasDerivAt_eq_zero ?_ hline
    have ht : Tendsto (fun s : ℝ => (q + s • a, (0 : ℝ))) (𝓝 0) (𝓝 (q, 0)) :=
      (show Continuous fun s : ℝ => (q + s • a, (0 : ℝ)) by fun_prop).tendsto' 0 _ (by simp)
    filter_upwards [ht.eventually hG0] with s hs
    simpa [hzero] using (not_lt.1 fun hn => lt_irrefl (0 : ℝ) (hs.1 hn))
  have hc : 0 ≤ L (0, 1) := by
    have hline : HasDerivAt (fun s : ℝ => G (q, s)) (L (0, 1)) 0 :=
      hdG.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) q).prodMk (hasDerivAt_id 0))
    refine ge_of_tendsto (hline.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ)
      (s := Iio 0) fun s hs => (mem_Iio.1 hs).ne)) ?_
    have ht : Tendsto (fun s : ℝ => (q, s)) (𝓝[<] 0) (𝓝 (q, 0)) :=
      ((Continuous.prodMk_right q).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hG0, self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field, hzero, sub_zero, sub_zero]
    exact (div_nonneg_of_nonpos (hs.2 hs').le (le_of_lt hs'))
  have ht : 0 < t := by
    have hLv : 0 < L (a, t) := hv
    rw [show ((a, t) : ℂ × ℝ) = (a, 0) + t • (0, 1) by simp, map_add, map_smul, ha, zero_add,
      smul_eq_mul] at hLv
    exact pos_of_mul_pos_left hLv hc
  -- the determinant of the frame
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by rw [hn']; norm_num⟩⟩
  let ox : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := M.orientation.orient (C (x, 0))
  set b : Basis (Fin 3) ℝ (ℂ × ℝ) :=
    (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv with hb
  set B := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr hn'.symm)).adjustToOrientation ox
  have hox : B.orientation = ox := Basis.orientation_adjustToOrientation _ _
  set bM : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := B.reindex (finCongr hn')
  have hpos : 0 < bM.det fun i => A (b i) := by
    obtain ⟨e, he, heo⟩ := hCo (x, 0)
    rw [Diag.prod_orientation_eq hoS (fun _ => rfl) hn (x, 0)] at heo
    have hBM : bM.reindex (finCongr hn'.symm) = B := Basis.eq_of_apply_eq fun i => by simp [bM]
    have h := (Manifold.reindex_map_orientation_eq_iff hn hn' e.finrank_eq b bM e).1
      (heo.trans (by rw [hBM, hox]; rfl))
    exact h.trans_eq (congrArg (fun f : Fin 3 → EuclideanSpace ℝ (Fin 3) => bM.det f)
      (funext fun i => he (b i)))
  refine ⟨B.det, B.det_ne_zero, hox, ?_⟩
  set w : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![A (1, 0), A (Complex.I, 0), A (a, t)]
  have hw : (fun i => ![differential 𝓘(ℝ, ℂ) (𝓡 3) (Diag.level C) x 1,
      differential 𝓘(ℝ, ℂ) (𝓡 3) (Diag.level C) x Complex.I, A (a, t)]
        (Fin.cast finrank_euclideanSpace_fin i)) = w ∘ finCongr hn' := by
    funext i
    simp [w, hhor]
  have hv3 : A (a, t) = a.re • A (1, 0) + a.im • A (Complex.I, 0) + t • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    refine congrArg A (Prod.ext ?_ (by simp))
    simp [Complex.re_add_im]
  have hval : B.det (w ∘ finCongr hn') = t * bM.det fun i => A (b i) := by
    rw [show B.det (w ∘ finCongr hn') = bM.det w by simp [bM, Basis.det_reindex],
      show (fun i => A (b i)) = ![A (1, 0), A (Complex.I, 0), A (0, 1)] by
        funext i; fin_cases i <;> simp [hb, finSumFinEquiv, Fin.addCases],
      Basis.det_apply, Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, w, hv3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [hw, hval]
  exact mul_pos ht hpos

end Frame

/-- The frontier of a set to which a low side is moved by flows is parametrised by a Riemann
surface of the genus of the node, the normal out of the set coming last. -/
theorem exists_surface {N : SplittingNode M} {U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (e : S → M.carrier),
      Surface.IsOfType S N.genus 0 0 ∧ IsEmbedding e ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e ∧ (∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) ∧
      range e = frontier U ∧
      ∀ (x : S) (v : EuclideanSpace ℝ (Fin 3)),
        (∃ h : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (e x) ∧
          (∀ᶠ y in 𝓝 (e x), y ∈ U ↔ h y < 0) ∧
          0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (e x) v) →
        IsPositiveFrame (M.orientation.orient (e x)) fun i =>
          ![differential 𝓘(ℝ, ℂ) (𝓡 3) e x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) e x Complex.I, v]
            (Fin.cast finrank_euclideanSpace_fin i) := by
  obtain ⟨C, hC, hinj, hmem, hr⟩ := exists_collar hU
  have := N.middle.connectedSpace
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar
    (Manifold.Orientation.ofOther N.middle.surface.orientation)
    (Manifold.Orientation.ofOther M.orientation) hC
  obtain ⟨S, i₁, i₂, i₃, i₄, i₅, -, -, oS, Φ, hoS, hS, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure (isOfType_middle N) oX Set.finite_empty
  set C' : S × ℝ → M.carrier := C ∘ Prod.map Φ id with hC'def
  have hC' : IsLocalDiffeomorph ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) ∞ C' :=
    (Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2 hC
  have hP : (oS.prod Diag.lineOrientation).Preserves (oX.prod Diag.lineOrientation)
      (Prod.map Φ id) :=
    fun p => (hΦ p.1).prodMap (Manifold.Orientation.preservesAt_id _ p.2)
      (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id
  have hCo : (oS.prod Diag.lineOrientation).Preserves
      (Manifold.Orientation.ofOther M.orientation) C' := fun p =>
    Manifold.Orientation.PreservesAt.comp (hoX _) (hP p) (hC.mdifferentiable (by simp) _)
      ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) p)
  refine ⟨S, i₁, i₂, i₃, i₅, Diag.level C', hS, ?_, ?_, fun x => ?_, ?_, fun x v hv => ?_⟩
  · exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hC'.contMDiff.continuous
      (hinj.comp (Φ.injective.prodMap injective_id)) hC'.isOpenMap).isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : ℝ))
  · exact hC'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  · have hd : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (Diag.level C') x
        ((mfderiv ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) C' (x, 0)).comp
          ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ))) :=
      HasMFDerivAt.comp (g := C') (f := fun y : S => (y, (0 : ℝ))) x
        (hC'.mdifferentiable (by simp) ((x, 0) : S × ℝ)).hasMFDerivAt
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) x).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (0 : ℝ) x))
    rw [hd.mfderiv]
    refine Injective.comp (g := mfderiv ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) C' (x, 0)) ?_
      fun a b h => congrArg Prod.fst h
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC' (x, 0)) (by simp)]
    exact ((hC' (x, 0)).mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [← hr]
    exact Φ.surjective.range_comp (Diag.level C)
  · obtain ⟨h, hh, hUh, hhv⟩ := hv
    exact isPositiveFrame_of_collar hoS hC' hCo (fun p t => hmem _ t) x v hh hUh hhv

end FloerAnalysis.MOV

end

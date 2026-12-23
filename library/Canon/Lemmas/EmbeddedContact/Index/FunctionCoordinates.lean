/-
Functions as coordinates of the symplectisation of a contact manifold.
-/
import Canon.Lemmas.EmbeddedContact.Index.PositiveFrame
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold.SubmersionChart

/-!
# Functions as coordinates

Let `M` be a contact manifold.  A complex function on `ℝ × M` with a surjective derivative is the
first of two complex coordinates near the point, and these can be chosen positive.

## Main results

* `EmbeddedContact.continuousOn_volume_mfderiv`: volumes of images under derivatives.
* `EmbeddedContact.exists_coordinates`: the coordinates.
-/

open Function Manifold3 Module Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A surjective linear map `G'` from a space of dimension `n + dim F` onto `F` can be completed
by a linear map `π` to `ℝⁿ` to a linear isomorphism `v ↦ (π v, G' v)` onto `ℝⁿ × F`. -/
private theorem exists_continuousLinearEquiv_prod_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}
    (hE : finrank ℝ E = n + finrank ℝ F)
    {G' : E →L[ℝ] F} (hG' : Function.Surjective G') :
    ∃ (π : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F),
      (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) = π.prod G' := by
  set K : Submodule ℝ E := LinearMap.ker (G' : E →ₗ[ℝ] F) with hK
  have hKn : finrank ℝ K = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (G' : E →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.2 hG', finrank_top, ← hK, hE] at h1
    exact Nat.add_left_cancel (h1.trans (Nat.add_comm _ _))
  let ψ : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin n)) (by rw [hKn, finrank_euclideanSpace_fin])
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (ψ : K →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ P
  let T₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × F := π₀.prod (G' : E →ₗ[ℝ] F)
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : π₀ v = 0 := congrArg Prod.fst hv
    have h2 : G' v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ K := h2
    have h3 : P v = ⟨v, hvK⟩ := by
      have := congrArg (fun f : K →ₗ[ℝ] K => f ⟨v, hvK⟩) hP
      exact this
    have h4 : ψ (P v) = 0 := h1
    rw [h3] at h4
    have h5 : (⟨v, hvK⟩ : K) = 0 := ψ.map_eq_zero_iff.1 h4
    exact congrArg Subtype.val h5
  have hfin : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n) × F) := by
    rw [hE, finrank_prod, finrank_euclideanSpace_fin]
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F :=
    (LinearMap.linearEquivOfInjective T₀ hinj hfin).toContinuousLinearEquiv
  refine ⟨LinearMap.toContinuousLinearMap π₀, T, ?_⟩
  ext v
  · rfl
  · rfl

/-- A surjective linear map to the plane is the first component of an equivalence with the plane
squared which is positive for a given form. -/
theorem exists_equiv_fst_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 4) {η : V [⋀^Fin 4]→ₗ[ℝ] ℝ} (hη : η ≠ 0)
    {D : V →L[ℝ] ℂ} (hD : Surjective D) :
    ∃ (C : V →L[ℝ] ℂ) (T : V ≃L[ℝ] ℂ × ℂ), (T : V →L[ℝ] ℂ × ℂ) = D.prod C ∧
      0 < η (T.symm ∘ pairBasis) := by
  obtain ⟨π, T₀, hT₀⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := 2)
    (by rw [hV, Complex.finrank_real_complex]) hD
  let R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let T₁ : V ≃L[ℝ] ℂ × ℂ := (T₀.trans (R.prodCongr (.refl ℝ ℂ))).trans (.prodComm ℝ ℂ ℂ)
  have hT₁ (v : V) : T₁ v = (D v, R (π v)) := by
    have h := DFunLike.congr_fun hT₀ v
    change (((T₀ v).2, R (T₀ v).1) : ℂ × ℂ) = _
    rw [show T₀ v = (π v, D v) from h]
  have h0 : η (T₁.symm ∘ pairBasis) ≠ 0 := by
    have h := (η.map_basis_ne_zero_iff (pairBasis.map T₁.symm.toLinearEquiv)).2 hη
    rwa [Basis.coe_map] at h
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (R : _ →L[ℝ] ℂ) ∘L π,
      T₁.trans ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE),
      ContinuousLinearMap.ext fun v => ?_, ?_⟩
    · change (((T₁ v).1, Complex.conjCLE (T₁ v).2) : ℂ × ℂ) = _
      rw [hT₁]
      rfl
    · have h1 : (T₁.trans ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE)).symm ∘
          pairBasis = update (T₁.symm ∘ pairBasis) 3 (-(T₁.symm ∘ pairBasis) 3) := by
        have h2 (w : ℂ) : Complex.conjCLE.symm w = conj w :=
          (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)
        rw [comp_apply, ← map_neg, pairBasis_eq]
        funext i
        fin_cases i <;> simp [h2]
      rw [h1, η.map_update_neg, update_eq_self]
      exact neg_pos.2 h
  · exact ⟨(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) ∘L π, T₁, ContinuousLinearMap.ext hT₁, h⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The volume of the images of fixed vectors under the derivative of a smooth map is continuous. -/
theorem continuousOn_volume_mfderiv (hα : IsContactForm o α) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Φ : V → ℝ × M} {W : Set V} (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (b : Fin 4 → V) :
    ContinuousOn (fun q => volume α (Φ q).2 fun i =>
      (show V →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ q) (b i)) W := by
  have hc (v : V) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
      (fun q => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, V) V)) W := fun q _ =>
    (Bundle.contMDiffAt_section _).2 (by simpa using! contMDiffAt_const) |>.contMDiffWithinAt
  have h1 v := Manifold.contMDiffOn_mfderiv_apply hW (contMDiff_fst.comp_contMDiffOn hΦ) (hc v)
  have h2 v := Manifold.contMDiffOn_mfderiv_along hW (contMDiff_snd.comp_contMDiffOn hΦ) (hc v)
  have h3 := hα.1.wedgeOne (ContinuousLinearMap.mul ℝ ℝ) hα.1.extDeriv
  refine ContinuousOn.congr (f := fun q => volume α (Φ q).2 fun i =>
    ((show V →L[ℝ] ℝ from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun q => (Φ q).1) q) (b i),
      (show V →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, V) (𝓡 3) (fun q => (Φ q).2) q)
        (b i))) ?_ fun q hq => ?_
  · refine continuousOn_finsetSum _ fun i _ => (continuousOn_const.mul (h1 (b i)).continuousOn).mul
      fun q hq => ?_
    exact (h3.contMDiffAt_along ((contMDiff_snd.comp_contMDiffOn hΦ).contMDiffAt (hW.mem_nhds hq))
      fun j => (h2 (b (i.succAbove j))).contMDiffAt
        (hW.mem_nhds hq)).continuousAt.continuousWithinAt
  · have h4 := (hΦ.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)
    exact congrArg (volume α (Φ q).2) (funext fun i => congrArg
      (fun L : V →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L (b i))
        (mfderiv_prodMk (mdifferentiableAt_fst.comp q h4) (mdifferentiableAt_snd.comp q h4)))

/-- **Functions as coordinates**: a complex function with a surjective derivative is the first of
two complex coordinates which are positive. -/
theorem exists_coordinates (hα : IsContactForm o α) {f : ℝ × M → ℂ} {U : Set (ℝ × M)}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ f U) {p : ℝ × M} (hp : p ∈ U)
    (hs : Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) f p)) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × M) (ℂ × ℂ), p ∈ Θ.source ∧ Θ.source ⊆ U ∧
      (∀ q ∈ Θ.source, (Θ q).1 = f q) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Θ Θ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Θ.symm Θ.target ∧
      ∀ q ∈ Θ.target, 0 < volume α (Θ.symm q).2 fun i =>
        (show ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ.symm q)
            (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] i) := by
  let I := 𝓘(ℝ, ℝ).prod (𝓡 3)
  have hfp := (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  let D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p)
  have hD : mfderiv I 𝓘(ℝ, ℂ) f p = D := by
    rw [hfp.mfderiv, fderivWithin_of_mem_nhds (by simp)]
    rfl
  have hη : (volumeForm α p.2).toAlternatingMap ≠ 0 := fun h => by
    let b : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := finBasisOfFinrankEq ℝ _ (by simp)
    refine (volume_ne_zero_iff hα p.2).2 b.linearIndependent
      ((volumeForm_apply p.2 b).symm.trans ?_)
    exact congrArg (fun η : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ => η b) h
  obtain ⟨C, T, hT, hTη⟩ := exists_equiv_fst_eq (by simp) hη (D := D) (hD ▸ hs)
  let g (q : ℝ × M) : ℂ × ℂ := (f q, C (extChartAt I p q))
  have hU' : IsOpen (U ∩ (extChartAt I p).source) := hU.inter (isOpen_extChartAt_source p)
  have hp' : p ∈ U ∩ (extChartAt I p).source := ⟨hp, mem_extChartAt_source p⟩
  have hg : ContMDiffOn I 𝓘(ℝ, ℂ × ℂ) ∞ g (U ∩ (extChartAt I p).source) :=
    (hf.mono inter_subset_left).prodMk_space (C.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (x := p)).mono fun q hq => by
        rw [← extChartAt_source (I := I)]; exact hq.2))
  have hgT : fderiv ℝ (g ∘ (extChartAt I p).symm) (extChartAt I p p) = T := by
    have h1 : g ∘ (extChartAt I p).symm =ᶠ[𝓝 (extChartAt I p p)]
        fun z => ((f ∘ (extChartAt I p).symm) z, C z) := by
      filter_upwards [extChartAt_target_mem_nhds (I := I) p] with z hz
      simp only [g, comp_apply, (extChartAt I p).right_inv hz]
    have h2 : DifferentiableAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p) :=
      hfp.2.differentiableAt (by simp)
    rw [h1.fderiv_eq, hT]
    exact (h2.hasFDerivAt.prodMk C.hasFDerivAt).fderiv
  obtain ⟨e, hpe, hes, heg, he, he'⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
    hU' hp' hg (by rw [hgT]; exact T.bijective)
  let A (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℂ) I e.symm q
  have hA (w : ℂ × ℂ) : A (e p) w = T.symm w := by
    have h1 : e.symm ∘ g =ᶠ[𝓝 p] id := by
      filter_upwards [e.open_source.mem_nhds hpe] with q hq
      rw [comp_apply, ← heg q hq, e.left_inv hq]
      rfl
    have hgp := (hg.contMDiffAt (hU'.mem_nhds hp')).mdifferentiableAt (by simp)
    have hgm : mfderiv I 𝓘(ℝ, ℂ × ℂ) g p = (T : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ) := by
      rw [hgp.mfderiv, fderivWithin_of_mem_nhds (by simp [I.range_eq_univ])]
      exact hgT
    have h2 := mfderiv_comp (I'' := I) p ((he'.contMDiffAt (e.open_target.mem_nhds
      (heg p hpe ▸ e.map_source hpe))).mdifferentiableAt (by simp)) hgp
    rw [h1.mfderiv_eq, mfderiv_id, hgm] at h2
    have h3 := DFunLike.congr_fun h2 (T.symm w)
    rw [heg p hpe]
    exact (h3.trans (congrArg (A (g p)) (T.apply_symm_apply w))).symm
  have hS := continuousOn_volume_mfderiv hα e.open_target he'
    ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
  have hW := hS.isOpen_inter_preimage e.open_target isOpen_Ioi (t := Ioi 0)
  let e' := e.symm.restrOpen _ hW
  have hep : e p ∈ e'.source := by
    refine ⟨e.map_source hpe, e.map_source hpe, ?_⟩
    show (0 : ℝ) < volume α (e.symm (e p)).2 fun i =>
      A (e p) (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] i)
    rw [e.left_inv hpe, ← volumeForm_apply]
    refine hTη.trans_eq (congrArg (volumeForm α p.2) (funext fun i => ?_))
    rw [hA, comp_apply, pairBasis_eq]
  refine ⟨e'.symm, ?_, fun q hq => (hes hq.1).1.1, fun q hq => ?_, he.mono fun q hq => hq.1,
    he'.mono fun q hq => hq.1, fun q hq => hq.2.2⟩
  · have h := e'.map_source hep
    rwa [show e' (e p) = p from e.left_inv hpe] at h
  · exact congrArg Prod.fst (heg q hq.1)

end EmbeddedContact

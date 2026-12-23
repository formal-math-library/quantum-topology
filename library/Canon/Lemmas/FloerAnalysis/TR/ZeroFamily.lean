/-
Families of zeros of smooth maps between Banach spaces.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Families of zeros

A smooth map of Banach spaces whose derivative at a zero is onto, with finite dimensional kernel,
has a family of zeros there. For almost all members of the family the zeros of a further function
are regular.

## Main result

* `FloerAnalysis.exists_zero_family`
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace FloerAnalysis

/-- **Families of zeros.**  Near a zero where the derivative is onto with kernel of dimension `n`
there is a family of zeros over an open set of `ℝⁿ`.  For almost all small members of the family
the zeros of a further function `f` near a point are regular, if the derivative of `f` is onto for
the vectors of the kernel and the further variable. -/
theorem exists_zero_family {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {O : Set E} (hO : IsOpen O)
    {T : E → L} (hT : ContDiffOn ℝ ∞ T O) {z : E} (hz : z ∈ O) (h0 : T z = 0)
    (hs : Function.Surjective (fderiv ℝ T z)) [FiniteDimensional ℝ (fderiv ℝ T z).ker] :
    ∃ (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (fderiv ℝ T z).ker))))
      (σ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (fderiv ℝ T z).ker)) → E),
      IsOpen B ∧ 0 ∈ B ∧ ContinuousOn σ B ∧ InjOn σ B ∧ σ 0 = z ∧
      (∀ s ∈ B, σ s ∈ O ∧ T (σ s) = 0) ∧
      ∀ {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {N : Set (E × W)}
        {f : E × W → F} {w : W}, IsOpen N → ContDiffOn ℝ ∞ f N → (z, w) ∈ N →
        (∀ v, ∃ e k, fderiv ℝ T z e = 0 ∧ fderiv ℝ f (z, w) (e, k) = v) →
        ∀ᶠ o in (𝓝 0 ⊓ ae volume) ×ˢ 𝓝 w, f (σ o.1, o.2) = 0 →
          Function.Surjective (fderiv ℝ (fun w => f (σ o.1, w)) o.2) := by
  obtain ⟨Φ, hzΦ, hsub, hΦ, hsymm, hfst, hΦz, -⟩ := exists_straightening (r := ∞) (by simp) hO hT hz
    (LinearMap.range_eq_top.2 hs) (Submodule.ClosedComplemented.of_finiteDimensional _)
  rw [h0] at hΦz
  let i : EuclideanSpace ℝ (Fin (Module.finrank ℝ (fderiv ℝ T z).ker)) ≃L[ℝ] (fderiv ℝ T z).ker :=
    .ofFinrankEq finrank_euclideanSpace_fin
  let j s : L × (fderiv ℝ T z).ker := (0, i s)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk i.contDiff
  have hj0 : j 0 = Φ z := by simp [j, hΦz]
  have hB : IsOpen (j ⁻¹' Φ.target) := Φ.open_target.preimage hj.continuous
  have hB0 : 0 ∈ j ⁻¹' Φ.target := mem_preimage.2 (hj0 ▸ Φ.map_source hzΦ)
  have hσ : ContDiffOn ℝ ∞ (Φ.symm ∘ j) (j ⁻¹' Φ.target) := hsymm.comp hj.contDiffOn fun _ h => h
  have hσ0 : Φ.symm (j 0) = z := by rw [hj0, Φ.left_inv hzΦ]
  refine ⟨j ⁻¹' Φ.target, Φ.symm ∘ j, hB, hB0, hσ.continuousOn, fun s hs t ht h => ?_, hσ0,
    fun s hs => ⟨hsub (Φ.map_target hs), ?_⟩, fun {W F} _ _ _ _ _ _ {N f w} hN hf hw hsurj => ?_⟩
  · exact i.injective (congrArg Prod.snd (Φ.symm.injOn hs ht h))
  · exact (hfst _ (Φ.map_target hs)).symm.trans (congrArg Prod.fst (Φ.right_inv hs))
  -- the function of two variables
  let U : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (fderiv ℝ T z).ker)) × W) :=
    ((j ⁻¹' Φ.target) ×ˢ univ) ∩ Prod.map (Φ.symm ∘ j) id ⁻¹' N
  have hm : ContDiffOn ℝ ∞ (Prod.map (Φ.symm ∘ j) (id : W → W)) ((j ⁻¹' Φ.target) ×ˢ univ) :=
    hσ.prodMap contDiffOn_id
  have hU : IsOpen U := hm.continuousOn.isOpen_inter_preimage (hB.prod isOpen_univ) hN
  have hg : ContDiffOn ℝ ∞ (f ∘ Prod.map (Φ.symm ∘ j) id) U :=
    hf.comp (hm.mono inter_subset_left) fun _ h => h.2
  have hU0 : (0, w) ∈ U := ⟨⟨hB0, trivial⟩, show (Φ.symm (j 0), w) ∈ N from hσ0.symm ▸ hw⟩
  have hgs : Function.Surjective (fderiv ℝ (f ∘ Prod.map (Φ.symm ∘ j) id) (0, w)) := fun v => by
    obtain ⟨e, k, he, rfl⟩ := hsurj v
    have h1 := ((hΦ.contDiffAt (Φ.open_source.mem_nhds hzΦ)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hsymm.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hzΦ))).differentiableAt
      (by simp)).hasFDerivAt
    have h3 : (fderiv ℝ Φ z e).1 = 0 := (congrArg (fun A => A e)
      (h1.fst.congr_of_eventuallyEq (f₁ := T) <| eventually_of_mem (Φ.open_source.mem_nhds hzΦ)
        fun x hx => (hfst x hx).symm).fderiv).symm.trans he
    have h4 : fderiv ℝ Φ.symm (Φ z) (fderiv ℝ Φ z e) = e := congrArg (fun A => A e)
      ((h2.comp z h1).unique ((hasFDerivAt_id z).congr_of_eventuallyEq <|
        eventually_of_mem (Φ.open_source.mem_nhds hzΦ) fun x hx => Φ.left_inv hx))
    rw [← hj0] at h2 h4
    have h5 : HasFDerivAt j ((0 : _ →L[ℝ] L).prod (i : _ →L[ℝ] (fderiv ℝ T z).ker)) 0 :=
      (hasFDerivAt_const 0 0).prodMk i.hasFDerivAt
    have h6 : HasFDerivAt f (fderiv ℝ f (z, w)) (Prod.map (Φ.symm ∘ j) id (0, w)) := by
      change HasFDerivAt f _ (Φ.symm (j 0), w)
      rw [hσ0]
      exact ((hf.contDiffAt (hN.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨(i.symm (fderiv ℝ Φ z e).2, k), ?_⟩
    rw [(h6.comp (0, w) ((h2.comp 0 h5).prodMap (0, w) (hasFDerivAt_id w))).fderiv]
    change fderiv ℝ f (z, w) (fderiv ℝ Φ.symm (j 0) (0, i (i.symm (fderiv ℝ Φ z e).2)), k) = _
    rw [i.apply_symm_apply, ← h3]
    exact congrArg (fun e => fderiv ℝ f (z, w) (e, k)) h4
  obtain ⟨N', hN', hw', hNU, hnull⟩ := exists_nhds_null_singular_parameters volume hU hg hU0 hgs
  obtain ⟨V, hV, V', hV', hVN⟩ := mem_nhds_prod_iff.1 (hN'.mem_nhds hw')
  filter_upwards [((eventually_of_mem hV fun _ => id).filter_mono inf_le_left |>.and
    ((measure_eq_zero_iff_ae_notMem.1 hnull).filter_mono inf_le_right)).prod_mk hV'] with o ho h1
  have h2 : o ∈ N' := hVN ⟨ho.1.1, ho.2⟩
  have h3 : HasFDerivAt (f ∘ Prod.map (Φ.symm ∘ j) id)
      (fderiv ℝ (f ∘ Prod.map (Φ.symm ∘ j) id) (o.1, o.2)) (o.1, o.2) :=
    ((hg.contDiffAt (hU.mem_nhds (hNU h2))).differentiableAt (by simp)).hasFDerivAt
  have h4 : fderiv ℝ (fun w => f ((Φ.symm ∘ j) o.1, w)) o.2 = _ :=
    (h3.comp o.2 (hasFDerivAt_prodMk_right o.1 o.2)).fderiv
  by_contra h5
  exact ho.1.2 ⟨o, ⟨h2, h1, h4 ▸ h5⟩, rfl⟩

end FloerAnalysis

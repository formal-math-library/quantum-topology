/-
Products of weakly differentiable maps of the plane with smooth families of linear maps.
-/
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Weak partial derivatives and smooth multipliers

## Main results

* `FloerAnalysis.LP.hasWeakPartial_clm_apply`: the product rule for a smooth family of linear maps
  `Φ` applied to a weakly differentiable map, also as an extension by zero to a larger set when `Φ`
  vanishes outside a closed set meeting its interior only inside the smaller one.
* `FloerAnalysis.LP.hasWeakPartial_strip_turn`: the half turn of the strip about its centre.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The product with a smooth function `φ`.  If `φ` vanishes off a closed set `K` that meets the
interior of a larger set `U'` only inside the interior of `U`, the product is weakly
differentiable on `U'`. -/
theorem hasWeakPartial_smul {U U' K : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (hU' : MeasurableSet U') (hUU' : U ⊆ U') (hK : IsClosed K)
    (hKU : K ∩ interior U' ⊆ interior U) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφK : ∀ x ∉ K, φ x = 0) (hf : LocallyIntegrable f (volume.restrict U))
    (h : HasWeakPartial U v f g) :
    HasWeakPartial U' v (fun x => φ x • f x) (fun x => φ x • g x + fderiv ℝ φ x v • f x) := by
  intro w hw hc hs
  have htφ : tsupport φ ⊆ K :=
    closure_minimal (fun x hx => by_contra fun hn => hx (hφK x hn)) hK
  have hsupp : tsupport (fun x => w x * φ x) ⊆ tsupport w ∩ K := fun x hx =>
    ⟨tsupport_mul_subset_left hx, htφ (tsupport_mul_subset_right hx)⟩
  have hprod : ContDiff ℝ ∞ fun x => w x * φ x := hw.mul hφ
  obtain ⟨h₁, h₂, he⟩ := h _ hprod hc.mul_right
    (hsupp.trans fun x hx => hKU ⟨hx.2, hs hx.1⟩)
  have hder : ∀ x, fderiv ℝ (fun y => w y * φ y) x v =
      fderiv ℝ w x v * φ x + w x * fderiv ℝ φ x v := fun x => by
    rw [fderiv_fun_mul (hw.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hmix : IntegrableOn (fun x => (w x * fderiv ℝ φ x v) • f x) U := by
    exact hf.integrable_smul_left_of_hasCompactSupport
      (hw.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
      hc.mul_right
  have hzero : ∀ (u : ℝ × ℝ → ℝ) (y : ℝ × ℝ → V), tsupport u ⊆ tsupport w →
      ∀ x ∈ U' \ U, u x • (φ x • y x) = 0 ∧ u x • (fderiv ℝ φ x v • y x) = 0 := by
    intro u y hu x hx
    rcases eq_or_ne (u x) 0 with h0 | h0
    · simp [h0]
    have hxK : x ∉ K := fun hxK => hx.2 (interior_subset (hKU ⟨hxK, hs (hu (subset_closure h0))⟩))
    have hev : φ =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy using hφK y hy
    simp [hφK x hxK, hev.fderiv_eq, fderiv_fun_const]
  have hdw : tsupport (fun x => fderiv ℝ w x v) ⊆ tsupport w :=
    tsupport_fderiv_apply_subset ℝ v
  have hU : ∀ {s : ℝ × ℝ → V}, IntegrableOn s U → (∀ x ∈ U' \ U, s x = 0) →
      IntegrableOn s U' := fun h h0 => h.of_forall_sdiff_eq_zero hU' h0
  have e₁ : IntegrableOn (fun x => fderiv ℝ w x v • φ x • f x) U := by
    refine ((h₂.sub hmix).congr (ae_of_all _ fun x => ?_))
    simp only [Pi.sub_apply, hder, add_smul, smul_smul, add_sub_cancel_right]
  have e₂ : IntegrableOn (fun x => w x • (φ x • g x + fderiv ℝ φ x v • f x)) U := by
    refine ((h₁.add hmix).congr (ae_of_all _ fun x => ?_))
    simp only [Pi.add_apply, smul_add, smul_smul]
  have z₁ : ∀ x ∈ U' \ U, w x • (φ x • g x + fderiv ℝ φ x v • f x) = 0 := fun x hx => by
    rw [smul_add, (hzero w g subset_rfl x hx).1, (hzero w f subset_rfl x hx).2, add_zero]
  have z₂ : ∀ x ∈ U' \ U, fderiv ℝ w x v • φ x • f x = 0 :=
    fun x hx => (hzero _ f hdw x hx).1
  refine ⟨hU e₂ z₁, hU e₁ z₂, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU' hUU' z₁,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU' hUU' z₂]
  have a₁ : ∫ x in U, w x • (φ x • g x + fderiv ℝ φ x v • f x) =
      (∫ x in U, (w x * φ x) • g x) + ∫ x in U, (w x * fderiv ℝ φ x v) • f x := by
    rw [← integral_add h₁ hmix]
    simp only [smul_add, smul_smul]
  have a₂ : ∫ x in U, fderiv ℝ w x v • φ x • f x =
      (∫ x in U, fderiv ℝ (fun y => w y * φ y) x v • f x) -
        ∫ x in U, (w x * fderiv ℝ φ x v) • f x := by
    rw [← integral_sub h₂ hmix]
    simp only [hder, add_smul, smul_smul, add_sub_cancel_right]
  rw [a₁, a₂, he]
  abel

/-- The product rule for a smooth family of linear maps, with the extension by zero. -/
theorem hasWeakPartial_clm_apply [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {U U' K : Set (ℝ × ℝ)} {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (hU' : MeasurableSet U') (hUU' : U ⊆ U') (hK : IsClosed K)
    (hKU : K ∩ interior U' ⊆ interior U) {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦK : ∀ x ∉ K, Φ x = 0) (hf : LocallyIntegrable f (volume.restrict U))
    (h : HasWeakPartial U v f g) :
    HasWeakPartial U' v (fun x => Φ x (f x)) (fun x => Φ x (g x) + fderiv ℝ Φ x v (f x)) := by
  set b := Module.finBasis ℝ (V →L[ℝ] W)
  set c : (V →L[ℝ] W) →L[ℝ] (Fin _ → ℝ) := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hexp : ∀ (A : V →L[ℝ] W) (y : V), A y = ∑ i, c A i • b i y := fun A y => by
    have := congrArg (fun L : V →L[ℝ] W => L y) (b.sum_equivFun A)
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply] at this
    exact this.symm
  set F : Fin _ → ℝ × ℝ → W := fun i x => c (Φ x) i • b i (f x) with hF
  set G : Fin _ → ℝ × ℝ → W :=
    fun i x => c (Φ x) i • b i (g x) + c (fderiv ℝ Φ x v) i • b i (f x) with hG
  have hi : ∀ i, HasWeakPartial U' v (F i) (G i) := fun i => by
    set ψ : ℝ × ℝ → ℝ := fun x => c (Φ x) i
    have hL : ∀ x, HasFDerivAt ψ
        (((ContinuousLinearMap.proj i).comp c).comp (fderiv ℝ Φ x)) x := fun x =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp c).hasFDerivAt).comp x
        (hΦ.differentiable (by simp) x).hasFDerivAt
    have key := hasWeakPartial_smul (φ := ψ) hU' hUU' hK hKU
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp c).contDiff.comp hΦ)
      (fun x hx => by simp [ψ, hΦK x hx])
      (fun x => (hf x).imp fun s hs => ⟨hs.1, (b i).integrable_comp hs.2⟩) (h.clm_comp (b i))
    refine key.congr .rfl (ae_of_all _ fun x => ?_)
    simp [hG, (hL x).fderiv]
    rfl
  have hsum : ∀ s : Finset (Fin _), HasWeakPartial U' v (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasWeakPartial_zero U' v
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (hi a).add ih
  refine (hsum Finset.univ).congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simp [hF, Finset.sum_apply, ← hexp]
  · simp [hG, Finset.sum_apply, Finset.sum_add_distrib, ← hexp]

/-- The half turn about the centre of the strip `[0, 1] × ℝ` preserves Lebesgue measure on it. -/
theorem measurePreserving_strip_turn :
    MeasurePreserving (fun p : ℝ × ℝ => ((1, 0) : ℝ × ℝ) - p)
      (volume.restrict (Icc 0 1 ×ˢ univ)) (volume.restrict (Icc 0 1 ×ˢ univ)) := by
  have h : MeasurePreserving (fun p : ℝ × ℝ => ((1, 0) : ℝ × ℝ) - p) volume volume :=
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod
      (Measure.measurePreserving_sub_left volume (0 : ℝ))
  have h' := h.restrict_preimage (s := (Icc 0 1 ×ˢ univ)) (measurableSet_Icc.prod .univ)
  rwa [show (fun p : ℝ × ℝ => ((1, 0) : ℝ × ℝ) - p) ⁻¹' (Icc 0 1 ×ˢ univ) = (Icc 0 1 ×ˢ univ) by
    ext p; simp [and_comm]] at h'

/-- The half turn of the strip changes the sign of weak partial derivatives. -/
theorem hasWeakPartial_strip_turn {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (h : HasWeakPartial (Icc 0 1 ×ˢ univ) v f g) :
    HasWeakPartial (Icc 0 1 ×ˢ univ) v (fun p => f ((1, 0) - p)) (fun p => -g ((1, 0) - p)) := by
  intro w hw hc hs
  set σ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.subLeft ((1, 0) : ℝ × ℝ)
  have hσσ : ∀ p, σ (σ p) = p := fun p => by simp [σ]
  have hsupp : tsupport (fun p => w (σ p)) ⊆ interior (Icc 0 1 ×ˢ univ) := by
    refine (tsupport_comp_subset_preimage w σ.continuous).trans fun p hp => ?_
    have := hs hp
    simp only [σ, interior_prod_eq, interior_Icc, interior_univ, mem_prod, mem_Ioo,
      mem_univ, and_true, Homeomorph.coe_subLeft, Prod.fst_sub] at this ⊢
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  obtain ⟨h₁, h₂, he⟩ := h _ (hw.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph σ) hsupp
  have hd : ∀ p, fderiv ℝ (fun q : ℝ × ℝ => w ((1, 0) - q)) p v =
      -fderiv ℝ w ((1, 0) - p) v := fun p => by
    have h := ((hw.differentiable (by simp) _).hasFDerivAt).comp p
      ((hasFDerivAt_id (𝕜 := ℝ) p).const_sub ((1, 0) : ℝ × ℝ))
    rw [show fderiv ℝ (fun q : ℝ × ℝ => w ((1, 0) - q)) p = _ from h.fderiv]
    simp
  have hmp := measurePreserving_strip_turn
  have hemb : MeasurableEmbedding fun p : ℝ × ℝ => ((1, 0) : ℝ × ℝ) - p := σ.measurableEmbedding
  have i₁ := (hmp.integrable_comp_emb hemb).2 h₁
  have i₂ := (hmp.integrable_comp_emb hemb).2 h₂
  simp only [Function.comp_def, id_eq, hd, sub_sub_cancel, neg_smul, integral_neg,
    neg_neg] at i₁ i₂ he
  refine ⟨?_, ?_, ?_⟩
  · simpa only [smul_neg, IntegrableOn] using i₁.fun_neg
  · simpa only [neg_neg, IntegrableOn] using i₂.fun_neg
  · have t₁ := hmp.integral_comp hemb fun x => w ((1, 0) - x) • g x
    have t₂ := hmp.integral_comp hemb fun x => fderiv ℝ w ((1, 0) - x) v • f x
    simp only [sub_sub_cancel] at t₁ t₂
    simp only [smul_neg, integral_neg]
    rw [t₁, t₂, he]

end FloerAnalysis.LP

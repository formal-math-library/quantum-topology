import Canon.CobordismGeneral.FramedFunctions.Proofs.Adapted
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets
import Canon.Lemmas.CobordismGeneral.FramedFunctions.TieCalculus

/-!
# Jets in changed coordinates

At a critical point the Hessian in new coordinates is the old one on the images under the inverse
of the differential of the change, and the third derivative along a vector is the old one less
three times the Hessian on the vector and the second derivative of the change.  Being in position
reads the third derivative on the diagonal alone.

## Main definitions

* `CobordismGeneral.FramedFunctions.changedJet`: the jet in new coordinates.

## Main results

* `CobordismGeneral.FramedFunctions.IsInPosition.congr_cubic`.
* `CobordismGeneral.FramedFunctions.continuous_changedJet`,
  `continuousAt_changedJet_inverse`: it depends continuously on the data.
* `CobordismGeneral.FramedFunctions.isInPosition_of_change`: a function in changed coordinates has
  this jet, up to cubic terms off the diagonal.
* `CobordismGeneral.FramedFunctions.fderiv_fderiv_comp`: second derivatives of composites.
-/

open Set Filter
open CobordismLow.DimensionTwo.Framed (fderiv_fderiv_comp_of_fderiv_eq_zero)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ}

/-- Position reads the third derivative on the diagonal alone. -/
theorem IsInPosition.congr_cubic {H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
    {T T' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {w : (Fin n → ℝ) →L[ℝ] ℝ}
    {m : ℕ} (h : IsInPosition H T w m) (hT : ∀ u, T' u u u = T u u u) :
    IsInPosition H T' w m :=
  fun j hj ↦ ⟨(h j hj).1, fun u hu hp hk ↦ (hT u).symm ▸ (h j hj).2 u hu hp hk⟩

/-- The jet in coordinates changed by a map whose differential has inverse `E` and whose second
derivative is `B`. -/
def changedJet (z : FlagJet n) (E : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ) : FlagJet n :=
  (z.1.bilinearComp E E,
    (LinearMap.toContinuousLinearMap
      { toFun := fun a ↦ (z.2.1 (E a)).bilinearComp E E -
          (3 : ℝ) • (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin n → ℝ) ℝ
            ((z.1 (E a)).comp E)).comp
            (B.bilinearComp E E)
        map_add' := fun a b ↦ by ext u v; simp; ring
        map_smul' := fun r a ↦ by ext u v; simp; ring }), z.2.2)

/-- The Hessian in changed coordinates. -/
theorem changedJet_fst (z : FlagJet n) (E : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (u v : Fin n → ℝ) :
    (changedJet z E B).1 u v = z.1 (E u) (E v) :=
  rfl

/-- The third derivative in changed coordinates. -/
theorem changedJet_snd (z : FlagJet n) (E : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (a u v : Fin n → ℝ) :
    (changedJet z E B).2.1 a u v =
      z.2.1 (E a) (E u) (E v) - 3 * z.1 (E a) (E (B (E u) (E v))) :=
  rfl

set_option maxSynthPendingDepth 3 in
/-- The jet in changed coordinates depends continuously on jet, differential and second
derivative. -/
theorem continuous_changedJet :
    Continuous fun p : FlagJet n × ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) ×
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ) ↦ changedJet p.1 p.2.1 p.2.2 := by
  refine Continuous.prodMk (continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦ ?_)
    (Continuous.prodMk (continuous_clm_apply.2 fun a ↦ continuous_clm_apply.2 fun u ↦
      continuous_clm_apply.2 fun v ↦ ?_) continuous_fst.snd.snd)
  · change Continuous fun p : FlagJet n × ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) ×
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ) ↦ p.1.1 (p.2.1 u) (p.2.1 v)
    fun_prop
  · change Continuous fun p : FlagJet n × ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) ×
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ) ↦ p.1.2.1 (p.2.1 a) (p.2.1 u) (p.2.1 v) -
      3 * p.1.1 (p.2.1 a) (p.2.1 (p.2.2 (p.2.1 u) (p.2.1 v)))
    fun_prop

set_option maxSynthPendingDepth 3 in
/-- Jets in changed coordinates are continuous where the differential is the identity. -/
theorem continuousAt_changedJet_inverse {Y : Type*} [TopologicalSpace Y] {z : Y → FlagJet n}
    {A : Y → (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {B : Y → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ} {y : Y} (hz : ContinuousAt z y)
    (hA : ContinuousAt A y) (hB : ContinuousAt B y) (h : A y = 1) :
    ContinuousAt (fun y ↦ changedJet (z y) (Ring.inverse (A y)) (B y)) y := by
  have hE : ContinuousAt (fun y ↦ Ring.inverse (A y)) y := by
    refine ContinuousAt.comp (g := Ring.inverse) (f := A) ?_ hA
    rw [h]
    exact NormedRing.inverse_continuousAt 1
  exact ContinuousAt.comp (g := fun q : FlagJet n × ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) ×
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ) ↦ changedJet q.1 q.2.1 q.2.2)
    (f := fun y ↦ (z y, Ring.inverse (A y), B y)) continuous_changedJet.continuousAt
    (hz.prodMk (hE.prodMk hB))

section Change

variable {f g : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → Fin n → ℝ}

/-- The third derivative on the diagonal is the third derivative along a line. -/
theorem iteratedDeriv_three_line_eq (hf : ContDiffAt ℝ 3 f 0) (h₀ : fderiv ℝ f 0 = 0)
    (v : Fin n → ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ f (0 + s • v)) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 v v v := by
  have h := (iteratedDeriv_three_of_change (g := f) (φ := fun x : Fin n → ℝ ↦ x) (e := 0) hf
    contDiffAt_id h₀ v).2
  have h' : fderiv ℝ (fun x : Fin n → ℝ ↦ x) = fun _ ↦ ContinuousLinearMap.id ℝ (Fin n → ℝ) :=
    funext fun x ↦ fderiv_fun_id
  simpa [h'] using h

/-- **Position in changed coordinates.** Let `f` be near zero the function `g` read through a
change `φ` fixing zero.  If the changed jet of `f` is in position, so is the jet of `g`. -/
theorem isInPosition_of_change (hg : ContDiffAt ℝ 3 g 0) (hφ : ContDiffAt ℝ 3 φ 0) (hφ₀ : φ 0 = 0)
    (hf : g ∘ φ =ᶠ[𝓝 0] f) (hcrit : fderiv ℝ f 0 = 0) {E : (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    (hE : ∀ v, fderiv ℝ φ 0 (E v) = v)
    {w : (Fin n → ℝ) →L[ℝ] ℝ} {m : ℕ} {z : FlagJet n}
    (hz : changedJet (fderiv ℝ (fderiv ℝ f) 0, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0, w) E
      (fderiv ℝ (fderiv ℝ φ) 0) = z) (hpos : IsInPosition z.1 z.2.1 w m) :
    fderiv ℝ g 0 = 0 ∧
      IsInPosition (fderiv ℝ (fderiv ℝ g) 0) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0) w m := by
  subst hz
  have hg' : ContDiffAt ℝ 3 g (φ 0) := hφ₀.symm ▸ hg
  have hg₀ : fderiv ℝ g 0 = 0 := by
    ext v
    have h := (hg'.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hφ.differentiableAt (by simp)).hasFDerivAt
    have h₂ := DFunLike.congr_fun (hf.fderiv_eq.symm.trans h.fderiv) (E v)
    rw [hcrit, ContinuousLinearMap.comp_apply, hE, hφ₀] at h₂
    exact h₂.symm
  refine ⟨hg₀, ?_⟩
  have hgφ : fderiv ℝ g (φ 0) = 0 := hφ₀.symm ▸ hg₀
  have h₂ : ∀ a b, fderiv ℝ (fderiv ℝ f) 0 a b =
      fderiv ℝ (fderiv ℝ g) 0 (fderiv ℝ φ 0 a) (fderiv ℝ φ 0 b) := fun a b ↦ by
    rw [← hf.fderiv.fderiv_eq]
    have h := fderiv_fderiv_comp_of_fderiv_eq_zero hg' hφ hgφ a b
    rwa [hφ₀] at h
  have hf3 : ContDiffAt ℝ 3 f 0 := (hg'.comp 0 hφ).congr_of_eventuallyEq hf.symm
  have h₃ : ∀ v, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 v v v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 v) +
        3 * fderiv ℝ (fderiv ℝ g) 0 (fderiv ℝ φ 0 v) (fderiv ℝ (fderiv ℝ φ) 0 v v) := fun v ↦ by
    have hl : Tendsto (fun s : ℝ ↦ 0 + s • v) (𝓝 0) (𝓝 (0 : Fin n → ℝ)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    rw [← iteratedDeriv_three_line_eq hf3 hcrit v,
      ← (show (fun s : ℝ ↦ g (φ (0 + s • v))) =ᶠ[𝓝 0] fun s ↦ f (0 + s • v) from
        hl.eventually hf).iteratedDeriv_eq 3]
    have h := (iteratedDeriv_three_of_change hg' hφ hgφ v).2
    rwa [hφ₀] at h
  have hH : (fderiv ℝ (fderiv ℝ g) 0) = (changedJet
      (fderiv ℝ (fderiv ℝ f) 0, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0, w) E
        (fderiv ℝ (fderiv ℝ φ) 0)).1 := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [changedJet_fst]
    simp [h₂, hE]
  rw [hH]
  refine hpos.congr_cubic fun u ↦ ?_
  rw [changedJet_snd]
  simp only [h₃, h₂, hE]
  ring

end Change

/-- The second derivative of a composite. -/
theorem fderiv_fderiv_comp {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ξ : W → U} {c : V → W} {x : V} (hξ : ContDiffAt ℝ 2 ξ (c x)) (hc : ContDiffAt ℝ 2 c x)
    (a b : V) :
    fderiv ℝ (fderiv ℝ (ξ ∘ c)) x a b =
      fderiv ℝ (fderiv ℝ ξ) (c x) (fderiv ℝ c x a) (fderiv ℝ c x b) +
        fderiv ℝ ξ (c x) (fderiv ℝ (fderiv ℝ c) x a b) := by
  have he : fderiv ℝ (ξ ∘ c) =ᶠ[𝓝 x] fun y ↦ (fderiv ℝ ξ (c y)).comp (fderiv ℝ c y) := by
    filter_upwards [hc.eventually (by simp), hc.continuousAt.eventually (hξ.eventually (by simp))]
      with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have h₁ : HasFDerivAt (fun y ↦ fderiv ℝ ξ (c y))
      ((fderiv ℝ (fderiv ℝ ξ) (c x)).comp (fderiv ℝ c x)) x :=
    ((hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (hc.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) x) x :=
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [he.fderiv_eq, (h₁.clm_comp h₂).fderiv]
  simp [add_comm]

end CobordismGeneral.FramedFunctions

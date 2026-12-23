/-
Changes of frame that are real on the edges multiply the orientations of normal forms by one sign.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate
import Canon.Lemmas.Links5.TurnFieldSign

/-!
# Real changes of frame

A real change is a smooth field of invertible complex linear maps on the strip that is real on the
two edges and tends to one at the two ends.  It carries normal forms to normal forms with the same
ends, and multiplies an orientation of them by one sign.  This sign is multiplicative, and constant
along continuous paths of real changes.

## Main definitions

* `FloerAnalysis.Orientation.IsRealChange`: the real changes.
* `FloerAnalysis.Orientation.HasChangeSign`: the sign by which a change multiplies an orientation.

## Main results

* `FloerAnalysis.Orientation.IsRealChange.exists_hasChangeSign`: there is such a sign.
* `FloerAnalysis.Orientation.HasChangeSign.mul`: it is multiplicative.
* `FloerAnalysis.Orientation.HasChangeSign.of_path`: it is constant along paths of changes.
* `FloerAnalysis.Orientation.IsChange.hasChangeSign`: a change that is one on the edges has the
  sign one.
-/

open Set HeegaardFloer SingularInstanton Links5
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- A change of frame that is real on the edges and tends to one at the two ends. -/
structure IsRealChange (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ M strip
  isUnit : ∀ p ∈ strip, IsUnit (M p)
  commute : ∀ p ∈ strip, Commute (M p) (Gauge.mulI d)
  mem_realVectors : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d, M p v ∈ realVectors d
  endLimit : ∀ σ : ℤˣ, EndLimit M (fun _ => 1) σ

variable {M N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a b : Fin d → ℝ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {η η' : ℤ}

/-- A change that is one on the edges is real there. -/
theorem IsChange.isRealChange (h : IsChange M) : IsRealChange M where
  contDiffOn := h.contDiffOn
  isUnit := h.isUnit
  commute := h.commute
  mem_realVectors p hp hs v hv := by rwa [h.edge p hp hs]
  endLimit := h.endLimit

namespace IsRealChange

/-- The product of two real changes. -/
theorem mul (h : IsRealChange M) (h' : IsRealChange N) : IsRealChange fun p => M p * N p where
  contDiffOn := h.contDiffOn.clm_comp h'.contDiffOn
  isUnit p hp := (h.isUnit p hp).mul (h'.isUnit p hp)
  commute p hp := (h.commute p hp).mul_left (h'.commute p hp)
  mem_realVectors p hp hs v hv := h.mem_realVectors p hp hs _ (h'.mem_realVectors p hp hs v hv)
  endLimit σ := ((h.endLimit σ).mul (h'.endLimit σ)).congr_limit fun _ _ => (mul_one _).symm

/-- The inverse of a real change. -/
theorem inverse (h : IsRealChange M) : IsRealChange fun p => Ring.inverse (M p) where
  contDiffOn := contDiffOn_inverse h.contDiffOn h.isUnit
  isUnit p hp := (h.isUnit p hp).ringInverse
  commute p hp := commute_inverse (h.commute p hp) (h.isUnit p hp)
  mem_realVectors p hp hs _ hv :=
    inverse_mem_realVectors (h.isUnit p hp) (h.mem_realVectors p hp hs) hv
  endLimit σ := ((h.endLimit σ).inverse fun _ _ => isUnit_one).congr_limit fun _ _ => by simp

/-- A real change has bounded derivatives. -/
theorem hasBoundedDeriv (h : IsRealChange M) : HasBoundedDeriv M strip :=
  hasBoundedDeriv_of_endLimits h.contDiffOn (h.endLimit 1) (h.endLimit (-1))

/-- A bound. -/
theorem exists_bound (h : IsRealChange M) : ∃ C, ∀ p ∈ strip, ‖M p‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.hasBoundedDeriv.2 0
  exact ⟨C, fun p hp => by simpa using hC p hp⟩

/-- A bound for the derivatives. -/
theorem exists_bound_fderivWithin (h : IsRealChange M) (v : ℝ × ℝ) :
    ∃ C, ∀ p ∈ strip, ‖fderivWithin ℝ M strip p v‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.hasBoundedDeriv.2 1
  refine ⟨C * ‖v‖, fun p hp => ((fderivWithin ℝ M strip p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))⟩
  have := hC p hp
  rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)] at this

/-- The changed potential has the ends of the old one. -/
theorem isPotential (h : IsRealChange M) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPotential a b S) : IsPotential a b (changePotential M S) := by
  have h0 : ∀ σ : ℤˣ, EndLimit M (zeroRotation d 0) σ := fun σ =>
    (h.endLimit σ).congr_limit fun s _ => zeroRotation_zero s
  simpa [shiftEnd_zero] using
    isPotential_changePotential (n := 0) hS h.contDiffOn h.isUnit (h0 _) (h0 _)

/-- Changed paths of potentials stay continuous. -/
theorem isSupContinuous_changePotential (h : IsRealChange M)
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set ℝ} (hS : IsSupContinuous S K) :
    IsSupContinuous (fun τ => changePotential M (S τ)) K := by
  obtain ⟨C, hC⟩ := h.exists_bound
  obtain ⟨C', hC'⟩ := h.inverse.exists_bound
  intro τ₀ hτ₀ ε hε
  have hk : 0 < ε / ((|C| + 1) * (|C'| + 1)) := by positivity
  filter_upwards [hS τ₀ hτ₀ _ hk] with τ hτ p hp
  calc ‖changePotential M (S τ) p - changePotential M (S τ₀) p‖
      = ‖M p * (S τ p - S τ₀ p) * Ring.inverse (M p)‖ := by
        simp only [changePotential, ← sub_mul, sub_sub_sub_cancel_right, ← mul_sub]
    _ ≤ ‖M p‖ * ‖S τ p - S τ₀ p‖ * ‖Ring.inverse (M p)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (|C| + 1) * (ε / ((|C| + 1) * (|C'| + 1))) * (|C'| + 1) := by
        gcongr
        · exact (hC p hp).trans (by linarith [le_abs_self C])
        · exact hτ p hp
        · exact (hC' p hp).trans (by linarith [le_abs_self C'])
    _ = ε := by field_simp

/-- The change of sections by a real change: right-hand sides are multiplied by `M`. -/
def change (h : IsRealChange M) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
  fieldChange (G := fun p => Ring.inverse (M p)) (H := M) h.inverse.hasBoundedDeriv
    h.hasBoundedDeriv
    (fun _p hp v => ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit _ hp)) v,
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit _ hp)) v⟩)
    fun p hp he v hv => ⟨h.inverse.mem_realVectors p hp he v hv, h.mem_realVectors p hp he v hv⟩

/-- The changed normal form. -/
theorem modelOperator_changePotential (h : IsRealChange M)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : u ∈ stripSections d) : modelOperator (changePotential M S) u =
      h.change.out (modelOperator S (h.change.back u)) := by
  have hb : h.change.back u ∈ stripSections d := h.change.bijOn_back.mapsTo hu
  refine Eq.trans (congrArg _ (funext fun p => ?_))
    ((intertwines_changePotential (S := S) h.contDiffOn h.commute h.isUnit).operator_comp
      (ξ := h.change.back u) (hb.1.2.1.differentiableOn (by simp)))
  show u p = M p (Ring.inverse (M p) (u p))
  by_cases hp : p ∈ strip
  · exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit p hp)) (u p)).symm
  · rw [hu.1.1 p hp, map_zero, map_zero]

/-- Potentials changed by two real changes in turn. -/
theorem changePotential_mul (h : IsRealChange M) (h' : IsRealChange N)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (changePotential M (changePotential N S)) (changePotential (fun p => M p * N p) S) strip :=
  fun _ hp => ((intertwines_changePotential h'.contDiffOn h'.commute h'.isUnit).comp
    (intertwines_changePotential h.contDiffOn h.commute h.isUnit)).eq_changePotential hp
      ((h.mul h').isUnit _ hp)

end IsRealChange

/-- The potentials changed along a path of real changes form a uniformly continuous path. -/
theorem isSupContinuous_changePotential_of_path
    {Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set ℝ}
    (hQ : ∀ σ ∈ K, IsRealChange (Q σ)) (hc : IsSupContinuousC1 Q K)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) :
    IsSupContinuous (fun σ => changePotential (Q σ) S) K := by
  have hI : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖(fun _ : ℝ × ℝ => Gauge.mulI d) p‖ ≤ C :=
    fun _ _ => ⟨_, fun _ _ => le_rfl⟩
  have hb (v : ℝ × ℝ) (σ : ℝ) (hσ : σ ∈ K) := (hQ σ hσ).exists_bound_fderivWithin v
  have hd : IsSupContinuous (fun σ p => dbarField (Q σ) p) K :=
    (hc.2 (1, 0)).add ((isSupContinuous_const _).mul (hc.2 (0, 1)) hI (hb _))
  refine ((hc.1.mul (isSupContinuous_const S) (fun σ hσ => (hQ σ hσ).exists_bound)
    fun _ _ => hS.exists_bound).sub hd).mul
      (hc.1.inverse (fun σ hσ => (hQ σ hσ).isUnit) fun σ hσ => (hQ σ hσ).inverse.exists_bound)
      (fun σ hσ => ?_) fun σ hσ => (hQ σ hσ).inverse.exists_bound
  obtain ⟨C, hC⟩ := (hQ σ hσ).exists_bound
  obtain ⟨C', hC'⟩ := hS.exists_bound
  obtain ⟨C₁, hC₁⟩ := hb (1, 0) σ hσ
  obtain ⟨C₂, hC₂⟩ := hb (0, 1) σ hσ
  refine ⟨|C| * C' + (C₁ + ‖Gauge.mulI d‖ * C₂), fun p hp => (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ((hC p hp).trans (le_abs_self C)) (hC' p hp)
      (norm_nonneg _) (abs_nonneg _))) ((norm_add_le _ _).trans (add_le_add (hC₁ p hp)
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC₂ p hp) (norm_nonneg _))))))⟩

/-- The change `M` multiplies the orientation `sgn` of the normal forms with the ends `a` and `b`
by `η`. -/
def HasChangeSign (a b : Fin d → ℝ)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (η : ℤ) : Prop :=
  ∀ S f, IsPotential a b S → IsModelFraming f S →
    sgn (changePotential M S) (moveBorder M f) = η * sgn S f

section Signs

variable (ha : IsGeneric a) (hb : IsGeneric b)
include ha hb

/-- A real change carries framings to framings. -/
theorem IsRealChange.isModelFraming (h : IsRealChange M)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d} (hS : IsPotential a b S)
    (hf : IsModelFraming f S) : IsModelFraming (moveBorder M f) (changePotential M S) :=
  have hr := (stripModel d).realises a b S ha hb hS
  h.change.isFraming ⟨hr.isLinearMap, fun u hu => hr.mapsTo ⟨u, hu⟩,
    fun _ hu => h.modelOperator_changePotential S hu⟩ hf

/-- The normal forms with given generic ends have framings. -/
theorem exists_isModelFraming : ∃ S f, IsPotential a b S ∧ IsModelFraming f S := by
  obtain ⟨S, hS, -⟩ := exists_static_potential a b
  obtain ⟨f, hf⟩ := (realisation d).exists_framing ((stripModel d).realises a b S ha hb hS)
    ((stripModel d).isFredholm a b S ha hb hS)
  exact ⟨S, f, hS, hf⟩

variable (hs : IsModelSign a b sgn)
include hs

/-- **A real change multiplies an orientation by a sign.** -/
theorem IsRealChange.exists_hasChangeSign (h : IsRealChange M) :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ HasChangeSign a b sgn M η :=
  hs.exists_eq_mul (stripModel d) ha hb <|
    hs.pullback (stripModel d) ha hb h.change (changePotential M) (fun _ hS => h.isPotential hS)
      (fun _ hS => h.isSupContinuous_changePotential hS)
      fun S _ _ hu => h.modelOperator_changePotential S hu

/-- The sign of a change is determined. -/
theorem HasChangeSign.unique (h : HasChangeSign a b sgn M η) (h' : HasChangeSign a b sgn M η') :
    η = η' := by
  obtain ⟨S, f, hS, hf⟩ := exists_isModelFraming ha hb
  refine mul_right_cancel₀ ?_ ((h S f hS hf).symm.trans (h' S f hS hf))
  rcases hs.eq_one_or S f hS hf with e | e <;> simp [e]

/-- Changes that agree on the strip have one sign. -/
theorem HasChangeSign.congr (h : HasChangeSign a b sgn M η) (hM : IsRealChange M)
    (he : EqOn N M strip) : HasChangeSign a b sgn N η := fun S f hS hf => by
  rw [← h S f hS hf, moveBorder_congr hf he]
  exact hs.congr ha hb (hM.isPotential hS) (changePotential_congr he fun _ _ => rfl)
    (hM.isModelFraming ha hb hS hf)

/-- **The sign of a product** is the product of the signs. -/
theorem HasChangeSign.mul (h : HasChangeSign a b sgn M η) (h' : HasChangeSign a b sgn N η')
    (hM : IsRealChange M) (hN : IsRealChange N) :
    HasChangeSign a b sgn (fun p => M p * N p) (η * η') := fun S f hS hf => by
  rw [mul_assoc, ← h' S f hS hf, ← h _ _ (hN.isPotential hS) (hN.isModelFraming ha hb hS hf),
    moveBorder_mul hf hN.isUnit hM.isUnit]
  refine (hs.congr ha hb ((hM.mul hN).isPotential hS) (hM.changePotential_mul hN S)
    ((hM.mul hN).isModelFraming ha hb hS hf)).symm

/-- A change that is one on the edges has the sign one. -/
theorem IsChange.hasChangeSign (h : IsChange M) : HasChangeSign a b sgn M 1 :=
  fun _ _ hS hf => (sgn_change hs ha hb h hS hf).trans (one_mul _).symm

/-- **The sign is constant along paths** of real changes that are continuous with their first
derivatives uniformly on the strip. -/
theorem HasChangeSign.of_path {Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : HasChangeSign a b sgn (Q 0) η) (hQ : ∀ σ ∈ Icc (0 : ℝ) 1, IsRealChange (Q σ))
    (hc : IsSupContinuousC1 Q (Icc 0 1)) : HasChangeSign a b sgn (Q 1) η := fun S f hS hf => by
  refine Eq.trans ?_ (h S f hS hf)
  exact hs.fieldMul_eq ha hb (S := fun τ => changePotential (Q τ) S)
    (G := fun τ p => Ring.inverse (Q τ p)) (H := Q) (fun τ hτ => (hQ τ hτ).isPotential hS)
    (isSupContinuous_changePotential_of_path hQ hc hS)
    (hc.1.inverse (fun τ hτ => (hQ τ hτ).isUnit) fun τ hτ => (hQ τ hτ).inverse.exists_bound)
    hc.1 f hf.1 hf.2.1 fun τ hτ => (hQ τ hτ).isModelFraming ha hb hS hf

end Signs

end FloerAnalysis.Orientation

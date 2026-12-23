import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition

/-!
# Second order jets along fibres

The value and the first two derivatives along the fibre of a map on `E × P → P`, their linearity,
and their dependence on a scalar factor.

## Main definitions

* `HigherBord.fibreJet`, `HigherBord.jetSMul`

## Main results

* `HigherBord.continuousOn_fibreJet`, `HigherBord.fibreJet_smul`, `HigherBord.fibreJet_sum`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P] {f g : E × P → F} {U : Set (E × P)}

/-- The value and the first two derivatives along the fibre. -/
noncomputable def fibreJet (f : E × P → F) (q : E × P) : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) :=
  (f q, fibreDeriv f q, fibreDeriv (fibreDeriv f) q)

/-- The jet of a product with a function, from the two jets. -/
noncomputable def jetSMul (c : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ))
    (v : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) :=
  (c.1 • v.1, c.1 • v.2.1 + ContinuousLinearMap.smulRightL ℝ E F c.2.1 v.1,
    c.1 • v.2.2 + ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] F) c.2.1 v.2.1 +
      ((ContinuousLinearMap.smulRightL ℝ E F c.2.1).comp v.2.1 +
        ((ContinuousLinearMap.smulRightL ℝ E F).flip v.1).comp c.2.2))

/-- The jet of a product depends continuously on the jets of the factors. -/
theorem continuous_jetSMul : Continuous fun x : (ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) ×
    (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) ↦ jetSMul x.1 x.2 := by
  set L := ContinuousLinearMap.smulRightL ℝ E F
  set L' := ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] F)
  refine (continuous_fst.fst.smul continuous_snd.fst).prodMk
    (Continuous.prodMk ?_ ?_)
  · exact (continuous_fst.fst.smul continuous_snd.snd.fst).add
      ((L.continuous.comp continuous_fst.snd.fst).clm_apply continuous_snd.fst)
  · refine ((continuous_fst.fst.smul continuous_snd.snd.snd).add
      ((L'.continuous.comp continuous_fst.snd.fst).clm_apply continuous_snd.snd.fst)).add ?_
    exact ((L.continuous.comp continuous_fst.snd.fst).clm_comp continuous_snd.snd.fst).add
      ((L.flip.continuous.comp continuous_snd.fst).clm_comp continuous_fst.snd.snd)

/-- A vanishing factor gives a vanishing jet. -/
theorem jetSMul_zero_right (c : ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) :
    jetSMul (F := F) c 0 = 0 := by
  exact Prod.ext (by simp [jetSMul]) (Prod.ext (ContinuousLinearMap.ext fun x ↦ by simp [jetSMul])
    (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ by simp [jetSMul]))

/-- A vanishing scalar jet gives a vanishing jet. -/
theorem jetSMul_zero_left (v : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) :
    jetSMul (E := E) 0 v = 0 := by
  exact Prod.ext (by simp [jetSMul]) (Prod.ext (ContinuousLinearMap.ext fun x ↦ by simp [jetSMul])
    (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ by simp [jetSMul]))

/-- The jet of a map smooth along fibres is continuous. -/
theorem continuousOn_fibreJet (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) :
    ContinuousOn (fibreJet f) U :=
  hf.continuousOn.prodMk ((hf.fibreDeriv hU).continuousOn.prodMk
    ((hf.fibreDeriv hU).fibreDeriv hU).continuousOn)

/-- Maps equal near a point have the same jet there. -/
theorem fibreJet_congr (hU : IsOpen U) (h : EqOn f g U) {q : E × P} (hq : q ∈ U) :
    fibreJet f q = fibreJet g q := by
  have h1 : EqOn (fibreDeriv f) (fibreDeriv g) U := fun x hx ↦
    (eventuallyEq_slice_of_eqOn hU h hx).fderiv_eq
  exact Prod.ext (h hq) (Prod.ext (h1 hq) (eventuallyEq_slice_of_eqOn hU h1 hq).fderiv_eq)

/-- The jet of a map vanishing near a point vanishes there. -/
theorem fibreJet_eq_zero (hU : IsOpen U) (h : ∀ x ∈ U, f x = 0) {q : E × P} (hq : q ∈ U) :
    fibreJet f q = 0 := by
  rw [fibreJet_congr (g := fun _ ↦ 0) hU h hq]
  have h1 : fibreDeriv (fun _ : E × P ↦ (0 : F)) = fun _ ↦ 0 := funext fun x ↦ by
    simp [Canon.Bordism.fibreDeriv]
  simp only [fibreJet, h1]
  simp [Canon.Bordism.fibreDeriv]

/-- The jet of a finite sum. -/
theorem fibreJet_sum {ι : Type} (t : Finset ι) (hU : IsOpen U) {g : ι → E × P → F}
    (hg : ∀ i ∈ t, IsSmoothAlongFibres (g i) U) {q : E × P} (hq : q ∈ U) :
    fibreJet (fun x ↦ ∑ i ∈ t, g i x) q = ∑ i ∈ t, fibreJet (g i) q := by
  have h1 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (h : ι → E × P → G),
      (∀ i ∈ t, IsSmoothAlongFibres (h i) U) → ∀ x ∈ U,
        fibreDeriv (fun x ↦ ∑ i ∈ t, h i x) x = ∑ i ∈ t, fibreDeriv (h i) x :=
    fun h hh x hx ↦ (HasFDerivAt.fun_sum fun i hi ↦ (hh i hi).hasFDerivAt hx).fderiv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [fibreJet, Prod.fst_sum]
  · simp only [fibreJet, Prod.snd_sum, Prod.fst_sum]
    exact h1 g hg q hq
  · simp only [fibreJet, Prod.snd_sum]
    refine (eventuallyEq_slice_of_eqOn hU (fun x hx ↦ h1 g hg x hx) hq).fderiv_eq.trans ?_
    exact h1 (fun i ↦ fibreDeriv (g i)) (fun i hi ↦ (hg i hi).fibreDeriv hU) q hq

/-- The jet of a combination with coefficients depending only on the parameter. -/
theorem fibreJet_const_smul {c : P → ℝ} (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    {q : E × P} (hq : q ∈ U) : fibreJet (fun x ↦ c x.2 • f x) q = c q.2 • fibreJet f q := by
  have h1 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (h : E × P → G),
      IsSmoothAlongFibres h U → ∀ x ∈ U,
        fibreDeriv (fun x ↦ c x.2 • h x) x = c x.2 • fibreDeriv h x :=
    fun h hh x hx ↦ ((hh.hasFDerivAt hx).const_smul (c x.2)).fderiv
  exact Prod.ext rfl (Prod.ext (h1 f hf q hq)
    (((eventuallyEq_slice_of_eqOn hU (fun x hx ↦ h1 f hf x hx) hq).fderiv_eq).trans
      (h1 (fibreDeriv f) (hf.fibreDeriv hU) q hq)))

/-- The jet of a difference. -/
theorem fibreJet_sub (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) {q : E × P} (hq : q ∈ U) :
    fibreJet (fun x ↦ f x - g x) q = fibreJet f q - fibreJet g q := by
  have h1 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : E × P → G),
      IsSmoothAlongFibres a U → IsSmoothAlongFibres b U → ∀ x ∈ U,
        fibreDeriv (fun x ↦ a x - b x) x = fibreDeriv a x - fibreDeriv b x :=
    fun a b ha hb x hx ↦ ((ha.hasFDerivAt hx).sub (hb.hasFDerivAt hx)).fderiv
  exact Prod.ext rfl (Prod.ext (h1 f g hf hg q hq)
    (((eventuallyEq_slice_of_eqOn hU (fun x hx ↦ h1 f g hf hg x hx) hq).fderiv_eq).trans
      (h1 _ _ (hf.fibreDeriv hU) (hg.fibreDeriv hU) q hq)))

/-- The jet of a product with a function. -/
theorem fibreJet_smul {c : E × P → ℝ} (hU : IsOpen U) (hc : IsSmoothAlongFibres c U)
    (hf : IsSmoothAlongFibres f U) {q : E × P} (hq : q ∈ U) :
    fibreJet (fun x ↦ c x • f x) q = jetSMul (fibreJet c q) (fibreJet f q) := by
  have h1 : EqOn (fibreDeriv fun x ↦ c x • f x)
      (fun x ↦ c x • fibreDeriv f x +
        ContinuousLinearMap.smulRightL ℝ E F (fibreDeriv c x) (f x)) U := fun x hx ↦
    (((hc.hasFDerivAt hx).smul (hf.hasFDerivAt hx)).congr_fderiv
      (by ext y; simp)).fderiv
  refine Prod.ext rfl (Prod.ext (h1 hq) ?_)
  refine (eventuallyEq_slice_of_eqOn hU h1 hq).fderiv_eq.trans ?_
  have hd := ((hc.hasFDerivAt hq).smul ((hf.fibreDeriv hU).hasFDerivAt hq)).add
    ((((ContinuousLinearMap.smulRightL ℝ E F).hasFDerivAt.comp q.1
      ((hc.fibreDeriv hU).hasFDerivAt hq))).clm_apply (hf.hasFDerivAt hq))
  refine (hd.congr_fderiv ?_).fderiv
  ext y z
  simp [jetSMul, fibreJet]

end HigherBord

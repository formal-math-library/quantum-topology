/-
Lemmas only: almost complex structures for which surfaces with tails are holomorphic.
-/
import Canon.Lemmas.BareCurves.Node.PowerSeries
import Canon.Lemmas.BareCurves.Node.Sheets
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields

/-!
# Sheared structures

In a flat chart a sheet of a surface with tails becomes holomorphic when its tail, a function of the
first coordinate, is added.  So it is holomorphic for the image of the multiplication by `i` under
the shear that subtracts the tail.  This changes the structure over a ring only, where the tail is
cut off, and the structures depend smoothly on the time and the tails.

## Main definition

* `BareCurves.shearedStructures`: the images of the structures under a shear in a flat chart.

## Main results

* `BareCurves.isSmoothFamily_shearedStructures`: they are a smooth family.
* `BareCurves.exists_shearedStructures`: the structures for a surface with tails.

This file contains definitions for lemmas only.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Tails are smooth functions of the series and the point. -/
theorem contDiffAt_cutTail (ε : ℂ) (T : Series × Series) {a : ℂ} (ha : 1 / 2 < ‖a‖) :
    ContDiffAt ℝ ∞ (fun q : (Series × Series) × ℂ => cutTail ε q.1 q.2) (T, a) := by
  have h1 (p : Series × Series →L[ℝ] Series) :
      ContDiffAt ℝ ∞ (fun q : (Series × Series) × ℂ => ε * (p q.1).outer q.2) (T, a) := by
    have h2 : ContDiffAt ℝ ∞ (fun q : Series × ℂ => q.1.outer q.2) (p T, a) :=
      Series.contDiffOn_inner_outer.2.1.contDiffAt
        ((isOpen_univ.prod isClosed_closedBall.isOpen_compl).mem_nhds
          ⟨trivial, by simpa using ha⟩)
    exact contDiffAt_const.mul (h2.comp (T, a)
      ((p.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  refine (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp contDiff_snd))).contDiffAt.smul (contDiffAt_pi.2 fun i => ?_)
  fin_cases i
  · exact contDiffAt_const
  · exact h1 (.fst ℝ Series Series)
  · exact h1 (.snd ℝ Series Series)

/-- Tails have the first coordinate zero, and so have their derivatives. -/
theorem fderiv_cutTail_apply_zero (ε : ℂ) (T : Series × Series) {a : ℂ} (ha : 1 / 2 < ‖a‖) (w : ℂ) :
    fderiv ℝ (cutTail ε T) a w 0 = 0 := by
  have h1 : DifferentiableAt ℝ (cutTail ε T) a :=
    ((contDiffAt_cutTail ε T ha).comp a (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  have h2 := (hasFDerivAt_pi'.1 h1.hasFDerivAt 0).fderiv
  have h3 : (fun x => cutTail ε T x 0) = fun _ => 0 := funext fun x => by simp [cutTail]
  rw [h3, fderiv_fun_const] at h2
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h2).symm

/-- The tail of the zero series has the derivative zero. -/
theorem fderiv_cutTail_zero (ε : ℂ) (a : ℂ) : fderiv ℝ (cutTail ε 0) a = 0 := by
  have h : cutTail ε 0 = fun _ => 0 := funext fun x => funext fun i => by
    fin_cases i <;> simp [cutTail, Series.outer]
  rw [h, fderiv_fun_const, Pi.zero_apply]

/-- Off a ring tails are holomorphic. -/
theorem fderiv_cutTail_I_mul (ε : ℂ) (T : Series × Series) {a : ℂ} (ha : 1 / 2 < ‖a‖)
    (ha' : ‖a‖ ^ 2 ∉ Icc 2 3) (w : ℂ) :
    fderiv ℝ (cutTail ε T) a (Complex.I * w) = Complex.I • fderiv ℝ (cutTail ε T) a w := by
  rcases lt_or_ge (‖a‖ ^ 2) 2 with h | h
  · let f (a : ℂ) : Fin 3 → ℂ := ![0, ε * T.1.outer a, ε * T.2.outer a]
    have h1 : cutTail ε T =ᶠ[𝓝 a] f := by
      filter_upwards [(isOpen_Iio.preimage (continuous_norm.pow 2)).mem_nhds h] with x hx
      rw [cutTail, Real.smoothTransition.one_of_one_le (by linarith [show ‖x‖ ^ 2 < 2 from hx]),
        one_smul]
    have h2 (T : Series) : DifferentiableAt ℂ (fun x => ε * T.outer x) a :=
      ((Series.contDiffOn_inner_outer.2.2 T).2.differentiableAt
        (isClosed_closedBall.isOpen_compl.mem_nhds (by simpa using ha))).const_mul ε
    have h3 : DifferentiableAt ℂ f a := differentiableAt_pi.2 fun i => by
      fin_cases i
      · exact differentiableAt_const _
      · exact h2 T.1
      · exact h2 T.2
    rw [h1.fderiv_eq, h3.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
      ← smul_eq_mul, map_smul]
  · have h1 : cutTail ε T =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [(isOpen_Ioi.preimage (continuous_norm.pow 2)).mem_nhds
        (lt_of_not_ge fun h' => ha' ⟨h, h'⟩)] with x hx
      rw [cutTail, Real.smoothTransition.zero_of_nonpos (by linarith [show 3 < ‖x‖ ^ 2 from hx]),
        zero_smul]
    simp [h1.fderiv_eq]

/-- The derivatives of tails are smooth functions of the series and the point. -/
theorem contDiffAt_fderiv_cutTail (ε : ℂ) {q : (Series × Series) × ℂ} (hq : 1 / 2 < ‖q.2‖) :
    ContDiffAt ℝ ∞ (fun q : (Series × Series) × ℂ => fderiv ℝ (cutTail ε q.1) q.2) q := by
  refine ContDiffAt.fderiv (f := fun (q : (Series × Series) × ℂ) a => cutTail ε q.1 a)
    (n := ∞) ?_ contDiffAt_snd le_rfl
  exact (contDiffAt_cutTail ε q.1 hq).comp (q, q.2)
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

/-- The change of the multiplication by `i` under a shear with the derivative `L`. -/
def shearPart (L : ℂ →L[ℝ] Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  let p : (Fin 3 → ℂ) →L[ℝ] ℂ := .proj 0
  Complex.I • L ∘L p - L ∘L (Complex.I • p)

/-- The change at a vector. -/
theorem shearPart_apply (L : ℂ →L[ℝ] Fin 3 → ℂ) (v : Fin 3 → ℂ) :
    shearPart L v = Complex.I • L (v 0) - L (Complex.I * v 0) :=
  rfl

/-- The change is a smooth function of the derivative. -/
theorem contDiff_shearPart : ContDiff ℝ ∞ shearPart := by
  unfold shearPart
  fun_prop

/-- The sheared multiplication by `i` has the square minus one. -/
theorem smul_add_shearPart {L : ℂ →L[ℝ] Fin 3 → ℂ} (hL : ∀ w, L w 0 = 0) (v : Fin 3 → ℂ) :
    Complex.I • (Complex.I • v + shearPart L v) + shearPart L (Complex.I • v + shearPart L v) =
      -v := by
  have h : (Complex.I • v + shearPart L v) 0 = Complex.I * v 0 := by
    simp [shearPart_apply, hL]
  rw [shearPart_apply L (_ + _), h, shearPart_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    map_neg, smul_add, smul_smul, Complex.I_mul_I, smul_sub, smul_smul, Complex.I_mul_I]
  module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {P M : Type} {i : M → X} {J' : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)}

/-- The structures `J' t`, sheared in the flat chart `φ` with the derivatives `L`. -/
def shearedStructures (J' : ℝ → EndoField E X) (φ : ℝ → X → Fin 3 → ℂ) (t : P → ℝ)
    (L : P × X → ℂ →L[ℝ] Fin 3 → ℂ) (e : P) : EndoField E X := fun x =>
  J' (t e) x + (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (t e)) x).inverse ∘L shearPart (L (e, x)) ∘L
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (t e)) x

/-- Where the derivative is zero the structures are not changed. -/
theorem shearedStructures_of_eq_zero {t : P → ℝ} {L : P × X → ℂ →L[ℝ] Fin 3 → ℂ} {e : P} {x : X}
    (h : L (e, x) = 0) : shearedStructures J' φ t L e x = J' (t e) x := by
  let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (t e)) x
  refine ContinuousLinearMap.ext fun v => ?_
  show structureAt (J' (t e)) x v + d.inverse (shearPart (L (e, x)) (d v)) =
    structureAt (J' (t e)) x v
  rw [h, shearPart_apply, zero_apply, zero_apply, smul_zero, sub_zero, map_zero, add_zero]

variable [FiniteDimensional ℝ E]

/-- The derivatives of the flat coordinates are invertible. -/
theorem isInvertible_mfderiv (hφ : IsFlatChart J' i φ U) (hE : Module.finrank ℝ E = 6) {q : ℝ × X}
    (hq : q ∈ U) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2).IsInvertible := by
  have h : Module.finrank ℝ E = Module.finrank ℝ (Fin 3 → ℂ) := by
    rw [hE, Module.finrank_pi_fintype]
    simp
  let L : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap (hφ.injective_mfderiv q hq)
    h).toContinuousLinearEquiv, rfl⟩

/-- The sheared structures in the flat coordinates. -/
theorem mfderiv_shearedStructures (hφ : IsFlatChart J' i φ U) (hE : Module.finrank ℝ E = 6)
    {t : P → ℝ} {L : P × X → ℂ →L[ℝ] Fin 3 → ℂ} {e : P} {x : X} (h : (t e, x) ∈ U)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (t e)) x
    d (shearedStructures J' φ t L e x v) = Complex.I • d v + shearPart (L (e, x)) (d v) := by
  intro d
  refine (map_add d _ _).trans (congrArg₂ _ (hφ.mfderiv_structure _ h v) ?_)
  exact (isInvertible_mfderiv hφ hE h).self_apply_inverse _

variable [IsManifold 𝓘(ℝ, E) ∞ X] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The change is a smooth field of endomorphisms. -/
theorem contMDiffAt_shear (hφ : IsFlatChart J' i φ U) (hE : Module.finrank ℝ E = 6) {t : P → ℝ}
    (ht : ContDiff ℝ ∞ t) {q₀ : P × X} (hq₀ : (t q₀.1, q₀.2) ∈ U) {L : P × X → ℂ →L[ℝ] Fin 3 → ℂ}
    (hL : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ →L[ℝ] Fin 3 → ℂ) ∞ L q₀) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (t q.1)) q.2).inverse ∘L shearPart (L q) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (t q.1)) q.2)) q₀ := by
  have := FiniteDimensional.complete ℝ E
  refine StatementNotions.OpenModuli.contMDiffAt_conj_mfderiv (f := fun q : P × X => φ (t q.1))
    (g := Prod.snd) (σ := fun q => shearPart (L q)) ?_ contMDiffAt_snd ?_ ?_
  · have h1 : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        fun p : (P × X) × X => (t p.1.1, p.2) :=
      (ht.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).prodMk contMDiff_snd
    exact ContMDiffAt.comp (q₀, q₀.2) (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds hq₀))
      h1.contMDiffAt
  · exact isInvertible_mfderiv hφ hE hq₀
  · refine (contMDiffAt_hom_bundle _).2 ⟨?_, ?_⟩
    · have h1 : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          fun p : P × X => (t p.1, p.2) := (ht.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      have h2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞
          (fun q : P × X => φ (t q.1) q.2) q₀ :=
        (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds hq₀)).comp q₀ h1.contMDiffAt
      exact h2
    · refine (contDiff_shearPart.contMDiff.contMDiffAt.comp q₀ hL).congr_of_eventuallyEq
        (.of_forall fun q => ?_)
      exact inCoordinates_tangent_bundle_core_model_space _ _ _ _ _

/-- The sheared structures are **a smooth family** of almost complex structures. -/
theorem isSmoothFamily_shearedStructures {t₀ : ℝ} (hJ : IsSmoothFamily J' t₀)
    (hφ : IsFlatChart J' i φ U) (hE : Module.finrank ℝ E = 6) {t : P → ℝ} (ht : ContDiff ℝ ∞ t)
    {e₀ : P} (he₀ : t e₀ = t₀) {L : P × X → ℂ →L[ℝ] Fin 3 → ℂ} {C : Set X} (hC : IsClosed C)
    (hL₀ : ∀ e, ∀ x ∉ C, L (e, x) = 0) (hL : ∀ᶠ e in 𝓝 e₀, ∀ x ∈ C, (t e, x) ∈ U ∧
      (∀ w, L (e, x) w 0 = 0) ∧
        ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ →L[ℝ] Fin 3 → ℂ) ∞ L (e, x)) :
    IsSmoothFamily (shearedStructures J' φ t L) e₀ := by
  obtain ⟨O₀, hO₀, hJ₀, hJs⟩ := hJ
  have h1 : ∀ᶠ e in 𝓝 e₀, t e ∈ interior O₀ :=
    ht.continuous.continuousAt.preimage_mem_nhds (he₀ ▸ interior_mem_nhds.2 hO₀)
  obtain ⟨O, hO, hOo, heO⟩ := _root_.mem_nhds_iff.1 (h1.and hL)
  have key : ∀ e ∈ O, ∀ x : X, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (shearedStructures J' φ t L q.1 q.2)) (e, x) := by
    intro e he x
    have h2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : P × X => Bundle.TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (J' (t q.1) q.2)) (e, x) := by
      have h3 : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          fun q : P × X => (t q.1, q.2) := (ht.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      exact ContMDiffAt.comp (e, x) (hJs.contMDiffAt (prod_mem_nhds (mem_interior_iff_mem_nhds.1
        (hO he).1) univ_mem)) h3.contMDiffAt
    by_cases hx : x ∈ C
    · obtain ⟨h3, -, h4⟩ := (hO he).2 x hx
      exact StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun a b => a + b)
        (fun T a b => by simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add])
        (fun T => by fun_prop) h2 (contMDiffAt_shear hφ hE ht h3 h4)
    · refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(hC.isOpen_compl.preimage continuous_snd).mem_nhds hx] with q hq
      rw [shearedStructures_of_eq_zero (hL₀ q.1 q.2 hq)]
  refine ⟨O, hOo.mem_nhds heO, fun e he => ⟨fun x => ?_, fun x => ?_⟩, fun q hq =>
    (key q.1 hq.1 q.2).contMDiffWithinAt⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    by_cases hx : x ∈ C
    · obtain ⟨h3, h4, -⟩ := (hO he).2 x hx
      have h5 := mfderiv_shearedStructures (J' := J') (L := L) hφ hE h3
      exact hφ.injective_mfderiv _ h3 ((h5 _).trans ((congrArg
        (fun w => Complex.I • w + shearPart (L (e, x)) w) (h5 v)).trans
          ((smul_add_shearPart h4 _).trans (map_neg (mfderiv _ _ _ x) v).symm)))
    · rw [shearedStructures_of_eq_zero (hL₀ e x hx)]
      exact congr($((hJ₀ _ (interior_subset (hO he).1)).comp_self x) v)
  · exact (key e he x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

variable [SecondCountableTopology X] {t₀ : ℝ} {n : ℕ} {Ω : Set ℂ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The coordinates take all values in a ball, so the dimension is six. -/
theorem HasSheets.finrank_eq {u : S → X} {κ : Fin n → ℂ → S}
    (h : HasSheets J' i t₀ u φ U Ω κ) : Module.finrank ℝ E = 6 := by
  have h6 : Module.finrank ℝ (Fin 3 → ℂ) = 6 := by
    rw [Module.finrank_pi_fintype]
    simp
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · obtain ⟨x, hx, -⟩ := h.exists_eq 0 (by simp)
    let L : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) x
    exact (LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap)
      (h.isFlatChart.injective_mfderiv _ hx)).trans_eq h6
  · have ho : IsOpen {x | (t₀, x) ∈ U} := h.isFlatChart.isOpen.preimage (by fun_prop)
    have h1 : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ fun x : X => (t₀, x) :=
      contMDiff_const.prodMk contMDiff_id
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) 1 (φ t₀) {x | (t₀, x) ∈ U} :=
      (h.isFlatChart.contMDiffOn.comp h1.contMDiffOn fun _ hx => hx).of_le (by simp)
    have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
    obtain ⟨z, hz, hz'⟩ := (Manifold.dense_compl_image_of_contMDiffOn ho h2
      (hlt.trans_eq h6.symm)).inter_open_nonempty (ball 0 3) isOpen_ball ⟨0, by simp⟩
    obtain ⟨x, hx, rfl⟩ := h.exists_eq z (mem_ball_zero_iff.1 hz).le
    exact hz' ⟨x, hx, rfl⟩

/-- **Almost complex structures for which surfaces with tails are holomorphic.** -/
theorem exists_shearedStructures [T2Space X] {u : BareMap (range i)} (hJ : IsSmoothFamily J' t₀)
    {κ : Fin n → ℂ → u.carrier} (h : HasSheets J' i t₀ u.toFun φ U Ω κ) (ε : Fin n → ℂ) :
    ∃ J'' : ℝ × Series × Series → EndoField E X, IsSmoothFamily J'' (t₀, 0, 0) ∧
      (∀ᶠ t in 𝓝 t₀, J'' (t, 0, 0) = J' t) ∧
      ∃ Γ : Set (u.carrier × X), IsOpen Γ ∧ (∀ p, (p, u.toFun p) ∈ Γ) ∧
        ∀ᶠ e in 𝓝 (t₀, 0, 0), ∀ q ∈ Γ,
          ((∀ k, ∀ a ∈ Ω, 1 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 → q.1 ≠ κ k a) → J'' e q.2 = J' e.1 q.2) ∧
          ∀ k, ∀ a ∈ Ω, 1 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 → q.1 = κ k a → (e.1, q.2) ∈ U ∧ ∀ v,
            let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ e.1) q.2
            let L : ℂ →L[ℝ] Fin 3 → ℂ := fderiv ℝ (cutTail (ε k) e.2) (φ e.1 q.2 0)
            d (structureAt (J'' e) q.2 v) =
              Complex.I • d v + Complex.I • L (d v 0) - L (Complex.I * d v 0) := by
  have hE := h.finrank_eq
  have hφ := h.isFlatChart
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have hu := u.continuous_toFun
  -- the rings of the sheets
  have hΩ {A : Set ℂ} (hA : IsClosed A) {R : ℝ} (hR : R < 2) (hAR : ∀ a ∈ A, ‖a‖ ≤ R) :
      IsCompact (Ω ∩ A) := by
    rcases h.domain with rfl | rfl
    · have h1 : halfDisc 2 ∩ A = closedBall 0 R ∩ ({a | 0 ≤ a.im} ∩ A) := by
        ext a
        simp only [halfDisc, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
        exact ⟨fun h => ⟨hAR a h.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1.trans_lt hR⟩, h.2.2⟩⟩
      rw [h1]
      exact (isCompact_closedBall _ _).inter_right
        ((isClosed_le continuous_const Complex.continuous_im).inter hA)
    · have h1 : ball 0 2 ∩ A = closedBall 0 R ∩ A := by
        ext a
        simp only [mem_inter_iff, mem_ball_zero_iff, mem_closedBall_zero_iff]
        exact ⟨fun h => ⟨hAR a h.2, h.2⟩, fun h => ⟨h.1.trans_lt hR, h.2⟩⟩
      rw [h1]
      exact (isCompact_closedBall _ _).inter_right hA
  let K (k : Fin n) : Set u.carrier := κ k '' (Ω ∩ {a | 2 ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ 3})
  let F (k : Fin n) : Set u.carrier := κ k '' (Ω ∩ {a | 1 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4})
  let G (k : Fin n) : Set u.carrier := κ k '' (Ω ∩ {a | 1 < ‖a‖ ∧ ‖a‖ < 7 / 4})
  have hK (k) : IsCompact (K k) := by
    refine (hΩ ?_ (R := 7 / 4) (by norm_num) fun a ha => ?_).image_of_continuousOn
      ((h.contMDiffOn k).continuousOn.mono inter_subset_left)
    · exact (isClosed_le continuous_const (continuous_norm.pow 2)).inter
        (isClosed_le (continuous_norm.pow 2) continuous_const)
    · exact abs_le_of_sq_le_sq' (by linarith [ha.2]) (by norm_num) |>.2
  have hF (k) : IsClosed (F k) := by
    refine ((hΩ ?_ (R := 7 / 4) (by norm_num) fun a ha => ha.2).image_of_continuousOn
      ((h.contMDiffOn k).continuousOn.mono inter_subset_left)).isClosed
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hG (k) : IsOpen (G k) := by
    have h1 : G k = (fun a : Ω => κ k a) '' {a | 1 < ‖(a : ℂ)‖ ∧ ‖(a : ℂ)‖ < 7 / 4} := by
      ext p
      exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha.1⟩, ha.2, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ⟨a.2, ha⟩, h⟩⟩
    rw [h1]
    exact (h.isOpenEmbedding k).isOpenMap _
      ((isOpen_Ioo (a := 1) (b := 7 / 4)).preimage (continuous_norm.comp continuous_subtype_val))
  have hKG (k) : K k ⊆ G k := by
    refine image_mono (inter_subset_inter_right _ fun a ha => ⟨?_, ?_⟩)
    · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) (by linarith [ha.1])
    · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith [ha.2])
  have hGF (k) : G k ⊆ F k := image_mono (inter_subset_inter_right _ fun a ha => ⟨ha.1.le, ha.2.le⟩)
  have hdisj (k l) (hkl : k ≠ l) : Disjoint (F k) (F l) :=
    (h.disjoint k l hkl).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  -- functions with support near the rings
  let U' : Set (ℝ × X) := U ∩ {q | 1 / 2 < ‖φ q.1 q.2 0‖}
  have hφc : ContinuousOn (fun q : ℝ × X => φ q.1 q.2 0) U :=
    (continuous_apply 0).comp_continuousOn hφ.contMDiffOn.continuousOn
  have hU' : IsOpen U' := hφc.norm.isOpen_inter_preimage hφ.isOpen isOpen_Ioi
  let W (k : Fin n) : Set X := {x | (t₀, x) ∈ U'} ∩ (u.toFun '' (G k)ᶜ)ᶜ
  have hW (k) : IsOpen (W k) := (hU'.preimage (by fun_prop)).inter
    ((hG k).isClosed_compl.isCompact.image hu).isClosed.isOpen_compl
  have hKW (k) : u.toFun '' K k ⊆ W k := by
    rintro _ ⟨_, ⟨a, ⟨ha, ha'⟩, rfl⟩, rfl⟩
    have h1 : 1 < ‖a‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) (by linarith [ha'.1])
    refine ⟨⟨(h.mem k a ha).1, ?_⟩, ?_⟩
    · show 1 / 2 < ‖φ t₀ (u.toFun (κ k a)) 0‖
      rw [h.apply_zero k a ha]
      linarith
    · rintro ⟨x, hx, hxa⟩
      rw [h.eq_of_eq k a ha (norm_pos_iff.1 (by linarith)) x hxa] at hx
      exact hx (hKG k ⟨a, ⟨ha, ha'⟩, rfl⟩)
  choose C hC hKC hCW using fun k => exists_compact_between ((hK k).image hu) (hW k) (hKW k)
  choose χ hχ using fun k => exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E)
    (n := ⊤) ((hK k).image hu).isClosed (hKC k)
  have hCG (k) (p : u.carrier) (hp : u.toFun p ∈ C k) : p ∈ G k :=
    not_not.1 fun hp' => (hCW k hp).2 ⟨p, hp', rfl⟩
  let L (q : (ℝ × Series × Series) × X) : ℂ →L[ℝ] Fin 3 → ℂ :=
    ∑ k, χ k q.2 • fderiv ℝ (cutTail (ε k) q.1.2) (φ q.1.1 q.2 0)
  have hL₀ (e : ℝ × Series × Series) (x) (hx : x ∉ ⋃ k, C k) : L (e, x) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [(hχ k).2.1 x fun h => hx (mem_iUnion.2 ⟨k, h⟩)]
      exact ContinuousLinearMap.ext fun v => zero_smul ℝ (fderiv ℝ _ _ v)
  refine ⟨shearedStructures J' φ Prod.fst L, isSmoothFamily_shearedStructures hJ hφ hE contDiff_fst
    rfl (isClosed_iUnion_of_finite fun k => (hC k).isClosed) hL₀ ?_, ?_, ?_⟩
  · have h1 : ∀ᶠ e : ℝ × Series × Series in 𝓝 (t₀, 0, 0), ∀ x ∈ ⋃ k, C k, (e.1, x) ∈ U' := by
      refine (isCompact_iUnion hC).eventually_forall_of_forall_eventually fun x hx => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact (hU'.preimage (f := fun z : (ℝ × Series × Series) × X => (z.1.1, z.2))
        (by fun_prop)).mem_nhds (hCW k hk).1
    filter_upwards [h1] with e he x hx
    refine ⟨(he x hx).1, fun w => ?_, ?_⟩
    · refine Finset.sum_induction _ (fun A : ℂ →L[ℝ] Fin 3 → ℂ => A w 0 = 0)
        (fun A B hA hB => (congrArg₂ (· + ·) hA hB).trans (add_zero 0)) rfl fun k _ => ?_
      exact (congrArg (χ k x • ·) (fderiv_cutTail_apply_zero (ε k) e.2 (he x hx).2 w)).trans
        (smul_zero _)
    · refine contMDiffAt_finsetSum fun k _ => ?_
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ × Series × Series).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞
          (fun q : (ℝ × Series × Series) × X => φ q.1.1 q.2 0) (e, x) := by
        have h3 : ContMDiff (𝓘(ℝ, ℝ × Series × Series).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
            fun q : (ℝ × Series × Series) × X => (q.1.1, q.2) :=
          (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
        have h4 := (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds (he x hx).1)).comp (e, x)
          h3.contMDiffAt
        exact contMDiffAt_pi_space.1 h4 0
      have h3 := (contDiffAt_fderiv_cutTail (ε k) (q := (e.2, φ e.1 x 0))
        (he x hx).2).contMDiffAt.comp (e, x)
          ((contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk_space h2)
      exact (((χ k).contMDiff.comp contMDiff_snd).contMDiffAt.smul h3).congr_of_eventuallyEq
        (.of_forall fun q => ContinuousLinearMap.ext fun v => rfl)
  · refine .of_forall fun t => funext fun x => shearedStructures_of_eq_zero
      (Finset.sum_eq_zero fun k _ => ?_)
    rw [show ((0, 0) : Series × Series) = 0 from rfl, fderiv_cutTail_zero]
    exact ContinuousLinearMap.ext fun v => smul_zero (χ k x)
  · have key (p : u.carrier) : ∀ᶠ r : (ℝ × Series × Series) × u.carrier × X in
        𝓝 ((t₀, 0, 0), p, u.toFun p),
        ((∀ k, ∀ a ∈ Ω, 1 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 → r.2.1 ≠ κ k a) →
          shearedStructures J' φ Prod.fst L r.1 r.2.2 = J' r.1.1 r.2.2) ∧
        ∀ k, ∀ a ∈ Ω, 1 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 → r.2.1 = κ k a → (r.1.1, r.2.2) ∈ U ∧ ∀ v,
          let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ r.1.1) r.2.2
          let L' : ℂ →L[ℝ] Fin 3 → ℂ := fderiv ℝ (cutTail (ε k) r.1.2) (φ r.1.1 r.2.2 0)
          d (structureAt (shearedStructures J' φ Prod.fst L r.1) r.2.2 v) =
            Complex.I • d v + Complex.I • L' (d v 0) - L' (Complex.I * d v 0) := by
      have hχp (k) (hp : p ∉ G k) : ∀ᶠ r : (ℝ × Series × Series) × u.carrier × X in
          𝓝 ((t₀, 0, 0), p, u.toFun p), χ k r.2.2 = 0 := by
        filter_upwards [((hC k).isClosed.isOpen_compl.preimage (f := fun r :
          (ℝ × Series × Series) × u.carrier × X => r.2.2) (by fun_prop)).mem_nhds
            fun h => hp (hCG k p h)] with r hr
        exact (hχ k).2.1 _ hr
      refine Filter.Eventually.and ?_ (eventually_all.2 fun k => ?_)
      · have h1 : ∀ᶠ r : (ℝ × Series × Series) × u.carrier × X in
            𝓝 ((t₀, 0, 0), p, u.toFun p), ∀ k, r.2.1 ∈ G k ∨ χ k r.2.2 = 0 := by
          refine eventually_all.2 fun k => ?_
          by_cases hp : p ∈ G k
          · filter_upwards [((hG k).preimage (f := fun r :
              (ℝ × Series × Series) × u.carrier × X => r.2.1) (by fun_prop)).mem_nhds hp] with r hr
            exact .inl hr
          · exact (hχp k hp).mono fun r hr => .inr hr
        filter_upwards [h1] with r hr hr'
        refine shearedStructures_of_eq_zero (Finset.sum_eq_zero fun k _ => ?_)
        rcases hr k with ⟨a, ha, hak⟩ | h2
        · exact absurd hak.symm (hr' k a ha.1 ha.2.1.le ha.2.2.le)
        · rw [h2]
          exact ContinuousLinearMap.ext fun v => zero_smul ℝ (fderiv ℝ _ _ v)
      · by_cases hp : p ∈ F k
        · obtain ⟨a₀, ⟨ha₀, ha₀'⟩, rfl⟩ := hp
          let x₀ := u.toFun (κ k a₀)
          have hx₀ : φ t₀ x₀ 0 = a₀ := h.apply_zero k a₀ ha₀
          have hx₀' : (t₀, x₀) ∈ U' := ⟨(h.mem k a₀ ha₀).1, by
            show 1 / 2 < ‖φ t₀ x₀ 0‖
            rw [hx₀]
            linarith [ha₀'.1]⟩
          have hc : Continuous fun r : (ℝ × Series × Series) × u.carrier × X => (r.1.1, r.2.2) := by
            fun_prop
          have h1 := (hU'.preimage hc).mem_nhds (x := ((t₀, 0, 0), κ k a₀, x₀)) hx₀'
          -- the other sheets do not matter
          have h2 : ∀ᶠ r : (ℝ × Series × Series) × u.carrier × X in
              𝓝 ((t₀, 0, 0), κ k a₀, x₀), ∀ j, j ≠ k → χ j r.2.2 = 0 :=
            eventually_all.2 fun j => by
              by_cases hj : j = k
              · exact .of_forall fun _ h => absurd hj h
              · refine (hχp j fun h3 => ?_).mono fun _ h _ => h
                exact disjoint_left.1 (hdisj j k hj) (hGF j h3) ⟨a₀, ⟨ha₀, ha₀'⟩, rfl⟩
          have h3 : ∀ᶠ r : (ℝ × Series × Series) × u.carrier × X in
              𝓝 ((t₀, 0, 0), κ k a₀, x₀), χ k r.2.2 = 1 ∨ ‖φ r.1.1 r.2.2 0‖ ^ 2 ∉ Icc 2 3 := by
            by_cases ha : ‖a₀‖ ^ 2 ∈ Icc 2 3
            · have h4 : ∀ᶠ x in 𝓝 x₀, χ k x = 1 := eventually_nhdsSet_iff_forall.1 (hχ k).1 x₀
                ⟨_, ⟨a₀, ⟨ha₀, ha⟩, rfl⟩, rfl⟩
              exact (((continuous_snd.comp continuous_snd).tendsto
                ((t₀, 0, 0), κ k a₀, x₀)).eventually h4).mono fun r hr => .inl hr
            · have h4 : ContinuousAt (fun q : ℝ × X => ‖φ q.1 q.2 0‖ ^ 2) (t₀, x₀) :=
                ((hφc.continuousAt (hφ.isOpen.mem_nhds hx₀'.1)).norm).pow 2
              have h5 : ∀ᶠ q : ℝ × X in 𝓝 (t₀, x₀), ‖φ q.1 q.2 0‖ ^ 2 ∉ Icc 2 3 :=
                h4.eventually (isClosed_Icc.isOpen_compl.mem_nhds (by
                  show ‖φ t₀ x₀ 0‖ ^ 2 ∈ (Icc 2 3)ᶜ
                  rw [hx₀]
                  exact ha))
              exact ((hc.tendsto ((t₀, 0, 0), κ k a₀, x₀)).eventually h5).mono fun r hr => .inr hr
          filter_upwards [h1, h2, h3] with r hr hr2 hr3 a ha ha1 ha2 hra
          refine ⟨hr.1, fun v => ?_⟩
          intro d L'
          have h4 : L (r.1, r.2.2) = χ k r.2.2 • L' := Finset.sum_eq_single k (fun j _ hj => by
            rw [hr2 j hj]
            exact ContinuousLinearMap.ext fun v => zero_smul ℝ (fderiv ℝ _ _ v)) (by simp)
          have h5 : shearPart (L (r.1, r.2.2)) (d v) =
              Complex.I • L' (d v 0) - L' (Complex.I * d v 0) := by
            rw [h4, shearPart_apply]
            rcases hr3 with h6 | h6
            · rw [h6]
              exact congrArg₂ (fun w w' => Complex.I • w - w') (one_smul ℝ _) (one_smul ℝ _)
            · have h7 := fderiv_cutTail_I_mul (ε k) r.1.2 hr.2 h6 (d v 0)
              refine Eq.trans ?_ (sub_eq_zero.2 h7.symm).symm
              refine sub_eq_zero.2 ((smul_comm Complex.I (χ k r.2.2) (L' (d v 0))).trans ?_)
              exact congrArg (χ k r.2.2 • ·) h7.symm
          refine (mfderiv_shearedStructures hφ hE hr.1 v).trans ?_
          rw [add_sub_assoc]
          exact congrArg (Complex.I • d v + ·) h5
        · filter_upwards [((hF k).isOpen_compl.preimage (f := fun r :
            (ℝ × Series × Series) × u.carrier × X => r.2.1) (by fun_prop)).mem_nhds hp]
            with r hr a ha ha1 ha2 hra
          exact absurd ⟨a, ⟨ha, ha1, ha2⟩, hra.symm⟩ hr
    obtain ⟨O, Γ, hO, hΓ, hO', hΓ', hsub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := ((t₀, 0, 0) : ℝ × Series × Series)))
      (isCompact_range (f := fun p => (p, u.toFun p)) (continuous_id.prodMk hu)) isOpen_interior
      (by
        rintro ⟨_, _⟩ ⟨rfl, p, rfl⟩
        exact mem_interior_iff_mem_nhds.2 (key p))
    refine ⟨Γ, hΓ, fun p => hΓ' ⟨p, rfl⟩, ?_⟩
    filter_upwards [hO.mem_nhds (hO' rfl)] with e he q hq
    have h1 := interior_subset (hsub (mk_mem_prod he hq))
    exact h1

end BareCurves

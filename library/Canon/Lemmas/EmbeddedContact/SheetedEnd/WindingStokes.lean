/-
Stokes' theorem for the windings of the values of a holomorphic curve near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingIntegral
import Canon.Lemmas.EmbeddedContact.SheetedEnd.AngleForm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SheetedStokes

/-!
# Stokes' theorem for windings

Near a closed orbit a holomorphic curve is a function with several values. The values turn round
each other and round the orbit. The differentials of the arguments of the differences, cut off where
the values are close to each other, have exterior derivatives that are nearly positive, so by
Stokes' theorem the windings grow with the height.

The orbit is added to the values with the index `none`.

## Main results

* `EmbeddedContact.Ends.IsSheetedOn.exists_sheets_orbit`: sheets near a point.
* `EmbeddedContact.Ends.IsFibredTube.exists_integral_le_winding`: Stokes' theorem.
-/

open Complex Filter Topology Function MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {S : Set ℝ} {s₁ s₂ : ℝ} {n : ℕ}
  {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- The cylinder over the orbit is complex. -/
theorem IsTubeStructure.isComplexSlope_zero (hK : IsTubeStructure K) (θ : ℝ) :
    IsComplexSlope K (θ, 0) 0 := fun v => by
  refine ⟨(-v.2, v.1), ?_⟩
  have h1 : K (θ, 0) (0, 1, 0) = -(1, 0, 0) := by rw [← hK.apply_height, hK.apply_apply]
  have h2 : ((v.1, v.2, 0) : ℝ × ℝ × ℂ) = v.1 • (1, 0, 0) + v.2 • (0, 1, 0) := by ext <;> simp
  rw [zero_apply, zero_apply, h2, map_add, map_smul, map_smul, hK.apply_height, h1]
  ext <;> simp

/-- Near a point where the values are different they and the orbit are smooth sheets. -/
theorem IsSheetedOn.exists_sheets_orbit (hK : IsTubeStructure K) (h : IsSheetedOn K S y y')
    {P : Finset (Option (Fin n) × Option (Fin n))}
    (hP : ∀ (σ : Equiv.Perm (Fin n)) q, q ∈ P ↔ (q.1.map σ, q.2.map σ) ∈ P) {x : ℝ × ℝ}
    (hx : x.1 ∈ S) (hi : Injective (y x)) : ∃ f : Option (Fin n) → ℝ × ℝ → ℂ,
      (∀ i, ContDiffAt ℝ ∞ (f i) x ∧ IsComplexSlope K (x.2, f i x) (fderiv ℝ (f i) x)) ∧
      (∀ r, 0 ≤ r → (∀ i, ‖y x i‖ ≤ r) → ∀ i, ‖f i x‖ ≤ r) ∧
      (fun x => ∏ q ∈ P, (q.1.elim 0 (y x) - q.2.elim 0 (y x))) =ᶠ[𝓝 x]
        (fun x => ∏ q ∈ P, (f q.1 x - f q.2 x)) ∧
      ∀ {E : Type} [AddCommMonoid E] (A : ℂ → ℂ → (ℝ × ℝ →L[ℝ] ℂ) → (ℝ × ℝ →L[ℝ] ℂ) → E),
        (fun x => ∑ q ∈ P, A (q.1.elim 0 (y x)) (q.2.elim 0 (y x)) (q.1.elim 0 (y' x))
          (q.2.elim 0 (y' x))) =ᶠ[𝓝 x]
        (fun x => ∑ q ∈ P, A (f q.1 x) (f q.2 x) (fderiv ℝ (f q.1) x) (fderiv ℝ (f q.2) x)) := by
  obtain ⟨f, hf, -, hL, hΦ⟩ := h.exists_localSheets hx hi
  let F (i : Option (Fin n)) : ℝ × ℝ → ℂ := i.elim (fun _ => 0) f
  have hF (i : Option (Fin n)) (x : ℝ × ℝ) : F i x = i.elim 0 fun i => f i x := by
    cases i <;> rfl
  have hF' (i : Option (Fin n)) (x : ℝ × ℝ) :
      fderiv ℝ (F i) x = i.elim 0 fun i => fderiv ℝ (f i) x := by
    cases i
    · exact congrFun (fderiv_fun_const (0 : ℂ)) x
    · rfl
  have hσ {E : Type} [Zero E] (σ : Equiv.Perm (Fin n)) (v : Fin n → E) (i : Option (Fin n)) :
      i.elim 0 (v ∘ σ) = (i.map σ).elim 0 v := by
    cases i <;> rfl
  refine ⟨F, fun i => ?_, fun r hr hy i => ?_, ?_, fun A => ?_⟩
  · cases i with
    | none =>
      refine ⟨contDiffAt_const, ?_⟩
      rw [hF', hF]
      exact hK.isComplexSlope_zero _
    | some i => exact ⟨hf i, hL i⟩
  · cases i with
    | none => simpa [hF] using hr
    | some i =>
      have h1 := (hΦ (fun v _ _ => ∀ i, ‖v i‖ ≤ r) fun σ v w => funext fun _ =>
        propext (σ.surjective.forall (p := fun i => ‖v i‖ ≤ r)).symm).self_of_nhds
      exact h1.mp hy i
  · refine (hΦ (fun v _ _ => ∏ q ∈ P, (q.1.elim 0 v - q.2.elim 0 v)) fun σ v w => funext fun _ =>
      ?_).trans (.of_forall fun x => ?_)
    · simp only [hσ]
      exact Finset.prod_equiv (σ.optionCongr.prodCongr σ.optionCongr) (hP σ) fun q _ => rfl
    · simp only [hF]
  · refine (hΦ (fun v w _ => ∑ q ∈ P, A (q.1.elim 0 v) (q.2.elim 0 v) (q.1.elim 0 w)
      (q.2.elim 0 w)) fun σ v w => funext fun _ => ?_).trans (.of_forall fun x => ?_)
    · simp only [hσ]
      exact Finset.sum_equiv (σ.optionCongr.prodCongr σ.optionCongr) (hP σ) fun q _ => rfl
    · simp only [hF, hF']

/-- **Stokes' theorem** for the windings of the differences of the values. -/
theorem IsFibredTube.exists_integral_le_winding (hK : IsFibredTube K) {r : ℝ} (hr0 : 0 ≤ r) :
    ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∀ {S : Set ℝ} {s₁ s₂ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
      {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}, IsSheetedOn K S y y' → IsOpen S → Icc s₁ s₂ ⊆ S →
      s₁ ≤ s₂ → (∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → ∀ i, ‖y x i‖ ≤ r) →
      ∀ {P : Finset (Option (Fin n) × Option (Fin n))},
      (∀ (σ : Equiv.Perm (Fin n)) q, q ∈ P ↔ (q.1.map σ, q.2.map σ) ∈ P) → ∀ {R : ℝ},
      (∀ t, ∀ q ∈ P, -R ≤ Real.log ‖q.1.elim 0 (y (s₁, t)) - q.2.elim 0 (y (s₁, t))‖ ∧
        -R ≤ Real.log ‖q.1.elim 0 (y (s₂, t)) - q.2.elim 0 (y (s₂, t))‖) → ∀ {W₁ W₂ : ℤ},
      HasWinding (fun t => ∏ q ∈ P, (q.1.elim 0 (y (s₁, t)) - q.2.elim 0 (y (s₁, t)))) 1 W₁ →
      HasWinding (fun t => ∏ q ∈ P, (q.1.elim 0 (y (s₂, t)) - q.2.elim 0 (y (s₂, t)))) 1 W₂ →
      ∀ {T : ℝ}, 0 < T → ∀ {g : ℝ × ℝ → ℝ}, (∀ s t, g (s, t + 1) = g (s, t)) →
      IntegrableOn g (Icc s₁ s₂ ×ˢ Icc 0 1) →
      (∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → Injective (y x) → g x ≤ ∑ q ∈ P,
        T⁻¹ * deriv Real.smoothTransition
          (1 + (Real.log ‖q.1.elim 0 (y x) - q.2.elim 0 (y x)‖ + R) / T) *
          (c * (‖q.1.elim 0 (y' x) - q.2.elim 0 (y' x)‖ /
            ‖q.1.elim 0 (y x) - q.2.elim 0 (y x)‖) ^ 2 - C * (1 + ‖q.2.elim 0 (y' x)‖) ^ 2)) →
      ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x ≤ 2 * Real.pi * (W₂ - W₁) := by
  obtain ⟨C, c, hC, hc, hβ⟩ := hK.exists_angleForm r
  refine ⟨C, c, hC, hc, fun {S s₁ s₂ n y y'} h hS hs h12 hr {P} hP {R} hR {W₁ W₂} h₁ h₂ {T} hT {g}
    hg hgi hgd => ?_⟩
  let β (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := ∑ q ∈ P, angleForm R T (q.1.elim 0 (y x))
    (q.2.elim 0 (y x)) (q.1.elim 0 (y' x)) (q.2.elim 0 (y' x))
  have hβ1 (x : ℝ × ℝ) (hx : x.1 ∈ S) (hi : Injective (y x)) : ContDiffAt ℝ 1 β x := by
    obtain ⟨f, hf, hfr, -, hfA⟩ := h.exists_sheets_orbit hK.toIsTubeStructure hP hx hi
    obtain ⟨C', c', -, -, h'⟩ := hK.exists_angleForm (∑ i, ‖y x i‖)
    have h1 := hfr _ (by positivity) fun i => Finset.single_le_sum (f := fun i => ‖y x i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hfA (angleForm R T))
    exact ContDiffAt.sum fun q _ =>
      (h' (hf q.1).1 (hf q.2).1 (h1 q.1) (h1 q.2) (hf q.1).2 (hf q.2).2 hT).1
  have hβ2 (x : ℝ × ℝ) (hx : x.1 ∈ S) :
      ∃ C, ∀ᶠ x' in 𝓝[≠] x, ‖β x'‖ ≤ C * (1 + ∑ i, ‖y' x' i‖) := by
    refine ⟨P.card * (Real.exp (R + T) * 2), .of_forall fun x' => ?_⟩
    have h1 (i : Option (Fin n)) : ‖i.elim 0 (y' x')‖ ≤ 1 + ∑ i, ‖y' x' i‖ := by
      cases i with
      | none => simpa using by positivity
      | some i =>
        exact (Finset.single_le_sum (f := fun i => ‖y' x' i‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    refine (norm_sum_le _ _).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun q _ => (norm_angleForm_le hT _ _ _ _).trans ?_
    rw [mul_assoc, two_mul]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (h1 _) (h1 _))
  have hβ3 {s : ℝ} {W : ℤ} (hs : s ∈ S)
      (hR : ∀ t, ∀ q ∈ P, -R ≤ Real.log ‖q.1.elim 0 (y (s, t)) - q.2.elim 0 (y (s, t))‖)
      (hW : HasWinding (fun t => ∏ q ∈ P, (q.1.elim 0 (y (s, t)) - q.2.elim 0 (y (s, t)))) 1 W) :
      ∫ t in (0 : ℝ)..1, β (s, t) (0, 1) = 2 * Real.pi * W := by
    refine hW.integral_eq (N := {t | ¬Injective (y (s, t))}) ?_ (continuousAt_integral_slice
      (b := ((max n 1 : ℕ) : ℝ)⁻¹) (by positivity) (Nat.cast_inv_le_one _) fun t =>
        (h.exists_norm_le_rpow hS hβ1 hβ2 (s, t) hs).imp fun C hC => hC.mono fun x hx =>
          ⟨hx.1.continuousAt, hx.2⟩).1 fun t ht => ?_
    · have h1 := h.countable_singular.preimage_of_injOn (f := fun t => (s, t))
        (Prod.mk_right_injective s).injOn
      exact h1.mono fun t ht => show s ∈ S ∧ ¬Injective (y (s, t)) from ⟨hs, ht⟩
    obtain ⟨f, hf, -, hfP, hfA⟩ := h.exists_sheets_orbit hK.toIsTubeStructure hP (x := (s, t)) hs
      (not_not.1 ht)
    have h0 : ∀ q ∈ P, f q.1 (s, t) - f q.2 (s, t) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 fun h0 => hW.1 t (hfP.self_of_nhds.trans h0)
    have hd (i : Option (Fin n)) : HasDerivAt (fun t => f i (s, t))
        (fderiv ℝ (f i) (s, t) (0, 1)) t :=
      (((hf i).1.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    refine ⟨∑ q ∈ P, (fderiv ℝ (f q.1) (s, t) - fderiv ℝ (f q.2) (s, t)) (0, 1) /
      (f q.1 (s, t) - f q.2 (s, t)), ?_, ?_⟩
    · have h1 := HasDerivAt.fun_finsetProd (u := P) fun q _ => (hd q.1).sub (hd q.2)
      refine (h1.congr_of_eventuallyEq
        ((Continuous.prodMk_right s).continuousAt.eventually hfP)).congr_deriv ?_
      refine Eq.trans ?_ (congrArg (· * _) hfP.self_of_nhds).symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      change (∏ q ∈ P.erase q, (f q.1 (s, t) - f q.2 (s, t))) * _ =
        (∏ q ∈ P, (f q.1 (s, t) - f q.2 (s, t))) * _
      rw [← Finset.mul_prod_erase P _ hq, sub_apply, mul_comm (f q.1 (s, t) - f q.2 (s, t)),
        mul_assoc, mul_div_cancel₀ _ (h0 q hq)]
    · have h1 : β (s, t) = ∑ q ∈ P, imCLM.comp ((q.1.elim 0 (y (s, t)) - q.2.elim 0 (y (s, t)))⁻¹ •
          (q.1.elim 0 (y' (s, t)) - q.2.elim 0 (y' (s, t)))) :=
        Finset.sum_congr rfl fun q hq => angleForm_of_le hT (hR t q hq) _ _
      have h2 := (hfA fun z z' L L' => imCLM.comp ((z - z')⁻¹ • (L - L'))).self_of_nhds
      beta_reduce at h2
      rw [h1, h2]
      simp [div_eq_inv_mul]
  refine (h.integral_le_sub (β := β) hS hs h12 (fun s t => ⟨?_, hg s t⟩) hβ1 hβ2 hgi
    fun x hx hi => (hgd x hx hi).trans ?_).trans_eq ?_
  · simp only [β, h.map_add_one s t]
  · obtain ⟨f, hf, hfr, -, hfA⟩ := h.exists_sheets_orbit hK.toIsTubeStructure hP (hs hx) hi
    have h1 := hfr r hr0 (hr x hx)
    have h2 (q : Option (Fin n) × Option (Fin n)) :=
      hβ (hf q.1).1 (hf q.2).1 (h1 q.1) (h1 q.2) (hf q.1).2 (hf q.2).2 (R := R) hT
    have h3 := (hfA (angleForm R T)).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum fun q _ => (h2 q).1.differentiableAt one_ne_zero] at h3
    have h4 := (hfA fun z z' L L' => T⁻¹ * deriv Real.smoothTransition
      (1 + (Real.log ‖z - z'‖ + R) / T) * (c * (‖L - L'‖ / ‖z - z'‖) ^ 2 -
        C * (1 + ‖L'‖) ^ 2)).self_of_nhds
    refine (le_of_eq h4).trans ((Finset.sum_le_sum fun q _ => (h2 q).2).trans_eq ?_)
    rw [h3]
    simp only [sum_apply, Finset.sum_sub_distrib]
  · rw [hβ3 (hs (left_mem_Icc.2 h12)) (fun t q hq => (hR t q hq).1) h₁,
      hβ3 (hs (right_mem_Icc.2 h12)) (fun t q hq => (hR t q hq).2) h₂, mul_sub]

end EmbeddedContact.Ends

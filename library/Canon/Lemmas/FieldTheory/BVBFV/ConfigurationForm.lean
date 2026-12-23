/-
First properties of forms of top degree on configurations and of their integrals.
-/
import Canon.FieldTheory.BVBFV.ConfigurationIntegral

/-!
# Forms of top degree on configurations

Sums of forms of top degree on configurations and their multiples by functions are such forms.  The
integral of an integrable form is the sum over the products of charts; it is homogeneous, and a sum
with an integrable summand is integrable exactly if the other summand is.

## Main results

* `Supplements.IsConfigurationForm.sum`, `Supplements.IsConfigurationForm.mul`
* `Supplements.configurationIntegral_eq_finsum`: the integral of an integrable form.
* `Supplements.configurationIntegral_const_mul`: the integral is homogeneous.
* `Supplements.isConfigurationIntegrable_add_iff`
* `Supplements.isConfigurationIntegrable_of_eq_zero`: forms of degree zero are integrable.
-/

open Function MeasureTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

open BVBFV

variable {n k m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type*}

section Form

variable {F G : (Fin k → M) → (Fin m → N) →
  (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

/-- Only the values at configurations of distinct points, those of `M` in the interior, matter for
being a form. -/
theorem IsConfigurationForm.congr (hF : IsConfigurationForm F)
    (h : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∀ w, G x y w = F x y w) : IsConfigurationForm G := fun x y hx hy hi =>
  (hF x y hx hy hi).imp fun _ hΩ w => (h x y hx hy hi w).trans (hΩ w)

/-- The sum of two forms is a form. -/
theorem IsConfigurationForm.add (hF : IsConfigurationForm F) (hG : IsConfigurationForm G) :
    IsConfigurationForm fun x y w => F x y w + G x y w := fun x y hx hy hi => by
  obtain ⟨Ω, hΩ⟩ := hF x y hx hy hi
  obtain ⟨Ω', hΩ'⟩ := hG x y hx hy hi
  exact ⟨Ω + Ω', fun w => congrArg₂ (· + ·) (hΩ w) (hΩ' w)⟩

/-- A function of the configuration times a form is a form. -/
theorem IsConfigurationForm.mul (hF : IsConfigurationForm F)
    (g : (Fin k → M) → (Fin m → N) → ℂ) :
    IsConfigurationForm fun x y w => g x y * F x y w := fun x y hx hy hi => by
  obtain ⟨Ω, hΩ⟩ := hF x y hx hy hi
  exact ⟨g x y • Ω, fun w => congrArg (g x y * ·) (hΩ w)⟩

/-- A finite sum of forms is a form. -/
theorem IsConfigurationForm.sum {J : Type*} {s : Finset J} {H : J → (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hH : ∀ j ∈ s, IsConfigurationForm (H j)) :
    IsConfigurationForm fun x y w => ∑ j ∈ s, H j x y w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ _ _ => ⟨0, fun _ => Finset.sum_empty⟩
  | insert a s ha h =>
    simp only [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add (h fun b hb => hH b (Finset.mem_insert_of_mem hb))

/-- In degree zero all values are those of a form. -/
theorem isConfigurationForm_of_eq_zero (h : k * (n + 1) + m * n = 0) : IsConfigurationForm F :=
  fun x y _ _ _ =>
    have : IsEmpty (Fin (k * (n + 1) + m * n)) := h ▸ Fin.isEmpty
    ⟨AlternatingMap.constOfIsEmpty ℝ _ _ (F x y isEmptyElim), fun _ =>
      congrArg (F x y) (Subsingleton.elim _ _)⟩

end Form

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {F F' : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

/-- The integral of an integrable form is the sum of its integrals in the products of charts. -/
theorem configurationIntegral_eq_finsum (hF : IsConfigurationIntegrable oM oN F) :
    configurationIntegral oM oN F = ∑ᶠ ce : (Fin k → M) × (Fin m → N),
      ∫ u in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 u :=
  if_pos hF

/-- The integrals of two forms, both or none of them integrable, are related as their sums over the
products of charts. -/
theorem configurationIntegral_eq_mul {k' m' : ℕ} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M']
    [CompactSpace M'] {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
    [IsManifold (𝓡 n) ∞ N'] [T2Space N'] [CompactSpace N']
    {oM' : Manifold.Orientation (𝓡∂ (n + 1)) M'} {oN' : Manifold.Orientation (𝓡 n) N'}
    {G : (Fin k' → M') → (Fin m' → N') →
      (Fin (k' * (n + 1) + m' * n) → ConfigurationVector n k' m') → ℂ} (a : ℂ)
    (h : IsConfigurationIntegrable oM oN F ↔ IsConfigurationIntegrable oM' oN' G)
    (ha : ∑ᶠ ce : (Fin k → M) × (Fin m → N),
        ∫ u in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 u =
      a * ∑ᶠ ce : (Fin k' → M') × (Fin m' → N'),
        ∫ u in configurationTarget ce.1 ce.2, configurationIntegrand oM' oN' G ce.1 ce.2 u) :
    configurationIntegral oM oN F = a * configurationIntegral oM' oN' G := by
  by_cases hF : IsConfigurationIntegrable oM oN F
  · rw [configurationIntegral_eq_finsum hF, configurationIntegral_eq_finsum (h.1 hF), ha]
  · rw [configurationIntegral, if_neg hF, configurationIntegral, if_neg (h.not.1 hF), mul_zero]

/-- Integrability and the integral of a form are those of its weighted coefficients up to null
sets. -/
theorem configurationIntegral_congr_integrand (h : IsConfigurationForm F ↔ IsConfigurationForm F')
    (hae : ∀ c e, configurationIntegrand oM oN F c e =ᵐ[volume.restrict (configurationTarget c e)]
      configurationIntegrand oM oN F' c e) :
    (IsConfigurationIntegrable oM oN F ↔ IsConfigurationIntegrable oM oN F') ∧
      configurationIntegral oM oN F = configurationIntegral oM oN F' := by
  have hi : IsConfigurationIntegrable oM oN F ↔ IsConfigurationIntegrable oM oN F' :=
    and_congr h (forall₂_congr fun c e => integrable_congr (hae c e))
  refine ⟨hi, (configurationIntegral_eq_mul 1 hi ?_).trans (one_mul _)⟩
  rw [one_mul]
  exact finsum_congr fun ce => integral_congr_ae (hae ce.1 ce.2)

/-- The integrand of a multiple. -/
theorem configurationIntegrand_const_mul (a : ℂ) (c : Fin k → M) (e : Fin m → N) :
    configurationIntegrand oM oN (fun x y w => a * F x y w) c e =
      fun u => a * configurationIntegrand oM oN F c e u := funext fun _ => mul_left_comm ..

/-- The integrand of a sum. -/
theorem configurationIntegrand_add (c : Fin k → M) (e : Fin m → N) :
    configurationIntegrand oM oN (fun x y w => F x y w + F' x y w) c e =
      fun u => configurationIntegrand oM oN F c e u + configurationIntegrand oM oN F' c e u :=
  funext fun _ => mul_add ..

/-- A multiple of an integrable form is integrable. -/
theorem isConfigurationIntegrable_const_mul (a : ℂ) (hF : IsConfigurationIntegrable oM oN F) :
    IsConfigurationIntegrable oM oN fun x y w => a * F x y w :=
  ⟨hF.1.mul fun _ _ => a, fun c e => by
    rw [configurationIntegrand_const_mul]
    exact (hF.2 c e).const_mul a⟩

/-- The form zero is integrable. -/
theorem isConfigurationIntegrable_zero :
    IsConfigurationIntegrable oM oN fun (_ : Fin k → M) (_ : Fin m → N) _ => (0 : ℂ) :=
  ⟨fun _ _ _ _ _ => ⟨0, fun _ => rfl⟩, fun _ _ =>
    integrableOn_zero.congr_fun_ae (Filter.Eventually.of_forall fun _ => (mul_zero _).symm)⟩

/-- The integral of the form zero is zero. -/
theorem configurationIntegral_zero :
    configurationIntegral oM oN (fun (_ : Fin k → M) (_ : Fin m → N) _ => (0 : ℂ)) = 0 := by
  rw [configurationIntegral_eq_finsum isConfigurationIntegrable_zero]
  exact finsum_eq_zero_of_forall_eq_zero fun _ => by
    simp only [configurationIntegrand, mul_zero, integral_zero]

/-- The integral is zero if the values vanish at all configurations of distinct points. -/
theorem configurationIntegral_eq_zero
    (h : ∀ x y, Injective x → Injective y → ∀ w, F x y w = 0) :
    configurationIntegral oM oN F = 0 := by
  by_cases hF : IsConfigurationIntegrable oM oN F
  · rw [configurationIntegral_eq_finsum hF]
    exact finsum_eq_zero_of_forall_eq_zero fun ce => setIntegral_eq_zero_of_forall_eq_zero
      fun u hu => mul_eq_zero_of_right _ (h _ _ hu.2.2.1 hu.2.2.2 _)
  · exact if_neg hF

/-- **The integral is homogeneous.** -/
theorem configurationIntegral_const_mul (a : ℂ)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) :
    configurationIntegral oM oN (fun x y w => a * F x y w) = a * configurationIntegral oM oN F := by
  by_cases hF : IsConfigurationIntegrable oM oN F
  · rw [configurationIntegral_eq_finsum hF,
      configurationIntegral_eq_finsum (isConfigurationIntegrable_const_mul a hF), ← smul_eq_mul a,
      smul_finsum]
    refine finsum_congr fun ce => ?_
    rw [configurationIntegrand_const_mul, integral_const_mul, smul_eq_mul]
  · rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_mul]
      exact configurationIntegral_zero
    · have h : ¬IsConfigurationIntegrable oM oN fun x y w => a * F x y w := fun h => hF <| by
        simpa only [inv_mul_cancel_left₀ ha] using isConfigurationIntegrable_const_mul a⁻¹ h
      rw [configurationIntegral, if_neg h, configurationIntegral, if_neg hF, mul_zero]

/-- A sum with an integrable summand is integrable exactly if the other summand is. -/
theorem isConfigurationIntegrable_add_iff (hF' : IsConfigurationIntegrable oM oN F') :
    IsConfigurationIntegrable oM oN (fun x y w => F x y w + F' x y w) ↔
      IsConfigurationIntegrable oM oN F := by
  refine and_congr ⟨fun h => ?_, fun h => h.add hF'.1⟩ (forall₂_congr fun c e => ?_)
  · refine (h.add (hF'.1.mul fun _ _ => -1)).congr fun x y _ _ _ w => ?_
    ring
  · rw [configurationIntegrand_add]
    exact integrable_add_iff_integrable_left (hF'.2 c e)

/-- **Forms of degree zero** are integrable. -/
theorem isConfigurationIntegrable_of_eq_zero (h : k * (n + 1) + m * n = 0)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) :
    IsConfigurationIntegrable oM oN F := by
  refine ⟨isConfigurationForm_of_eq_zero h, fun c e => ?_⟩
  have hs : Subsingleton (ConfigurationVector n k m) := by
    obtain ⟨hk, hm⟩ := Nat.add_eq_zero_iff.1 h
    obtain rfl := (Nat.mul_eq_zero.1 hk).resolve_right n.succ_ne_zero
    rcases Nat.mul_eq_zero.1 hm with rfl | rfl <;> infer_instance
  have h₀ : configurationIntegrand oM oN F c e = fun _ => configurationIntegrand oM oN F c e 0 :=
    funext fun _ => congrArg _ (Subsingleton.elim _ _)
  have : (volume : Measure (ConfigurationVector n k m)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure ..
  rw [h₀]
  exact integrableOn_const (measure_lt_top _ _).ne

end Supplements

end

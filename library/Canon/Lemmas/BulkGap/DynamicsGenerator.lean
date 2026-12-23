/-
The dynamics of a short-range interaction by its generator on local elements.
-/
import Canon.Lemmas.BulkGap.Dynamics
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The generator of the dynamics

The dynamics of a bounded interaction of short range is the strongly continuous one-parameter group
of automorphisms whose generator takes a local element `a` to `i ∑ [Φ Y, a]`, the sum over the terms
that meet the sites of `a`.

## Main results

* `ComparisonTheorems.BulkGap.isDynamics_iff_hasDerivAt`: the dynamics by its generator.
-/

open Filter Topology Quantum.Lattice
open scoped Nat

namespace ComparisonTheorems.BulkGap

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Φ : ∀ X : Finset V, VolumeOp d X} {N : ℕ}
  {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The commutators of a local element with the Hamiltonians converge to the sum of those with the
terms. -/
theorem tendsto_commutator (hι : IsQuasiLocalAlgebra d ι) (hΦ : IsShortRange Φ N) (X : Finset V)
    (a : VolumeOp d X) :
    Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 (∑ᶠ Y, (ι Y (Φ Y) * ι X a - ι X a * ι Y (Φ Y)))) := by
  obtain ⟨U, hU⟩ := hΦ.exists_range X
  have h0 : ∀ Y, Y ∉ U.powerset → ι Y (Φ Y) * ι X a - ι X a * ι Y (Φ Y) = 0 := fun Y hY => by
    by_cases hd : Disjoint Y X
    · exact sub_eq_zero.2 (hι.commute_apply hd _ _).eq
    · rw [hU Y hd fun h => hY (Finset.mem_powerset.2 h), map_zero, zero_mul, mul_zero, sub_self]
  rw [finsum_eq_sum_of_support_subset (s := U.powerset) _ fun Y hY =>
    by_contra fun h => hY (h0 Y h)]
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop U).mono fun Λ hΛ => ?_)
  dsimp only
  rw [hι.apply_volumeHamiltonian, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_subset (Finset.powerset_mono.2 hΛ) fun Y _ hY => h0 Y hY

section Group

variable {σ τ : ℝ → (A ≃⋆ₐ[ℂ] A)}

/-- A group of automorphisms is the identity at time `0`. -/
theorem apply_zero_of_add (hσ : ∀ s t a, σ (s + t) a = σ s (σ t a)) (a : A) : σ 0 a = a :=
  EquivLike.injective (σ 0) (by rw [← hσ, add_zero])

/-- The derivative of an orbit of a group of automorphisms, from that at time `0`. -/
theorem hasDerivAt_of_zero (hσ : ∀ s t a, σ (s + t) a = σ s (σ t a)) {a b : A}
    (h : HasDerivAt (fun t => σ t a) (Complex.I • b) 0) (t : ℝ) :
    HasDerivAt (fun t => σ t a) (Complex.I • σ t b) t := by
  have h0 : HasDerivAt (fun t => σ t a) (Complex.I • b) (t - t) := by rwa [sub_self]
  have h1 := ((σ t : A →+ A).toRealLinearMap
    (StarAlgEquiv.isometry (σ t)).continuous).hasFDerivAt.comp_hasDerivAt t (h0.comp_sub_const t t)
  rw [← map_smul]
  refine h1.congr_of_eventuallyEq (.of_forall fun s => ?_)
  show σ s a = σ t (σ (s - t) a)
  rw [← hσ, add_sub_cancel]

/-- Two groups of automorphisms with the same iterated derivatives at time `0` agree up to the
terms of the exponential series. -/
theorem norm_sub_le_of_hasDerivAt (hσ : ∀ s t a, σ (s + t) a = σ s (σ t a))
    (hτ : ∀ s t a, τ (s + t) a = τ s (τ t a)) {c : ℕ → A}
    (hσc : ∀ n, HasDerivAt (fun t => σ t (c n)) (Complex.I • c (n + 1)) 0)
    (hτc : ∀ n, HasDerivAt (fun t => τ t (c n)) (Complex.I • c (n + 1)) 0) (m n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ‖σ t (c n) - τ t (c n)‖ ≤ 2 * ‖c (n + m)‖ * (t ^ m / m !) := by
  induction m generalizing n t with
  | zero =>
    refine (norm_sub_le _ _).trans_eq ?_
    rw [(StarAlgEquiv.isometry (σ t)).norm_map_of_map_zero (map_zero _),
      (StarAlgEquiv.isometry (τ t)).norm_map_of_map_zero (map_zero _)]
    simp [two_mul]
  | succ m ih =>
    have hd : ∀ s, HasDerivAt (fun s => σ s (c n) - τ s (c n))
        (Complex.I • σ s (c (n + 1)) - Complex.I • τ s (c (n + 1))) s := fun s =>
      (hasDerivAt_of_zero hσ (hσc n) s).sub (hasDerivAt_of_zero hτ (hτc n) s)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (B := fun s => 2 * ‖c (n + (m + 1))‖ * (s ^ (m + 1) / (m + 1)!))
      (B' := fun s => 2 * ‖c (n + (m + 1))‖ * (s ^ m / m !))
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
      ?_ (fun s => ?_) (fun s hs => ?_) ⟨ht, le_rfl⟩
    · simp [apply_zero_of_add hσ, apply_zero_of_add hτ]
    · refine (((hasDerivAt_pow (m + 1) s).div_const _).const_mul _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    · rw [← smul_sub, norm_smul, Complex.norm_I, one_mul, ← add_assoc, add_right_comm]
      exact ih (n + 1) hs.1

end Group

/-- **The dynamics by its generator.** Let the terms of the interaction be self-adjoint, of bounded
norm and on boundedly many sites, and let boundedly many meet each site. Then its dynamics is the
strongly continuous one-parameter group of automorphisms whose generator is `a ↦ i ∑ [Φ Y, a]` on
the local elements. -/
theorem isDynamics_iff_hasDerivAt (hι : IsQuasiLocalAlgebra d ι) (hsa : ∀ X, IsSelfAdjoint (Φ X))
    {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) (hcard : ∀ X, Φ X ≠ 0 → X.card ≤ N)
    (hmeet : ∀ x, {X | x ∈ X ∧ Φ X ≠ 0}.encard ≤ N) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} :
    IsDynamics ι Φ τ ↔ (∀ s t a, τ (s + t) a = τ s (τ t a)) ∧ (∀ a, Continuous fun t => τ t a) ∧
      ∀ X (a : VolumeOp d X), HasDerivAt (fun t => τ t (ι X a))
        (Complex.I • ∑ᶠ Y, (ι Y (Φ Y) * ι X a - ι X a * ι Y (Φ Y))) 0 := by
  have hΦ : IsShortRange Φ N := ⟨hcard, fun x S hS => by
    exact_mod_cast (Set.encard_coe_eq_coe_finsetCard S).symm.trans_le
      ((Set.encard_le_encard fun X hX => hS X hX).trans (hmeet x))⟩
  have hder : ∀ {ρ : ℝ → (A ≃⋆ₐ[ℂ] A)}, IsDynamics ι Φ ρ → ∀ X (a : VolumeOp d X),
      HasDerivAt (fun t => ρ t (ι X a))
        (Complex.I • ∑ᶠ Y, (ι Y (Φ Y) * ι X a - ι X a * ι Y (Φ Y))) 0 := fun h X a =>
    (analyticOnNhd_dynamics h hΦ hM (tendsto_commutator hι hΦ X a)).2
  refine ⟨fun h => ⟨h.apply_add, h.continuous, hder h⟩, fun ⟨hadd, _, hτ⟩ => ?_⟩
  obtain ⟨σ, hσ, -⟩ := existsUnique_isDynamics hι hΦ hsa hM
  obtain ⟨r, hr, hsum⟩ := exists_forall_hasSum hσ hΦ hM
  suffices h : ∀ t a, τ t a = σ t a by
    rwa [show τ = σ from funext fun t => StarAlgEquiv.ext (h t)]
  have hpos : ∀ t, 0 ≤ t → t < r → ∀ a, τ t a = σ t a := fun t ht htr a => by
    refine congrFun (Continuous.ext_on hι.dense_localRange (StarAlgEquiv.isometry (τ t)).continuous
      (StarAlgEquiv.isometry (σ t)).continuous fun a ha => ?_) a
    obtain ⟨X, ha⟩ := Set.mem_iUnion.1 ha
    obtain ⟨c, h0, hc⟩ := exists_iterates hι hΦ ha
    have hcd : ∀ {ρ : ℝ → (A ≃⋆ₐ[ℂ] A)}, (∀ X (a : VolumeOp d X), HasDerivAt (fun t => ρ t (ι X a))
        (Complex.I • ∑ᶠ Y, (ι Y (Φ Y) * ι X a - ι X a * ι Y (Φ Y))) 0) →
        ∀ n, HasDerivAt (fun t => ρ t (c n)) (Complex.I • c (n + 1)) 0 := fun {ρ} h n => by
      obtain ⟨⟨Y, b, hb⟩, hn⟩ := hc n
      replace hb : ι Y b = c n := hb
      have h1 : ∑ᶠ Z, (ι Z (Φ Z) * ι Y b - ι Y b * ι Z (Φ Z)) = c (n + 1) :=
        tendsto_nhds_unique (tendsto_commutator hι hΦ Y b) <| tendsto_const_nhds.congr' <|
          hn.mono fun Λ hΛ => by rw [← hΛ, ← hb, commutatorMap_apply]
      exact h1 ▸ hb ▸ h Y b
    have h1 := (hsum t (by rwa [abs_of_nonneg ht]) X a ha c h0 fun n => (hc n).2).summable
    have h2 : Tendsto (fun m => 2 * ‖c (0 + m)‖ * (t ^ m / m !)) atTop (𝓝 0) := by
      rw [show (𝓝 (0 : ℝ)) = 𝓝 (2 * ‖(0 : A)‖) by simp]
      refine (h1.tendsto_atTop_zero.norm.const_mul 2).congr fun m => ?_
      rw [norm_smul, zero_add]
      simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg ht]
      ring
    have h3 := ge_of_tendsto' h2 fun m =>
      norm_sub_le_of_hasDerivAt hadd hσ.apply_add (hcd hτ) (hcd (hder hσ)) m 0 ht
    rw [← h0]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  refine forall_of_short hr (fun t ht a => ?_) fun s t hs ht a => by rw [hadd, hσ.apply_add, ht, hs]
  rcases le_total 0 t with h | h
  · exact hpos t h (by rwa [abs_of_nonneg h] at ht) a
  · refine EquivLike.injective (τ (-t)) ?_
    rw [← hadd, hpos (-t) (neg_nonneg.2 h) (by rwa [abs_of_nonpos h] at ht), ← hσ.apply_add,
      neg_add_cancel, apply_zero_of_add hadd, apply_zero_of_add hσ.apply_add]

end ComparisonTheorems.BulkGap

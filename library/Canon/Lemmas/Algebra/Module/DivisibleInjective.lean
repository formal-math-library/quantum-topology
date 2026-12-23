import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Divisible elements of injective modules

## Main result

* `Module.Injective.exists_smul_eq`
-/

universe u v

/-- **Torsion elements of an injective module are divisible.**  An element `x` killed by an ideal is
a multiple `a • y` of an element killed by the ideal, up to elements killed by a power of `a`. -/
theorem Module.Injective.exists_smul_eq {A : Type u} {J : Type v} [CommRing A] [IsNoetherianRing A]
    [Small.{v} A] [AddCommGroup J] [Module A J] [Module.Injective A J] {I : Ideal A} {x : J}
    (hx : ∀ b ∈ I, b • x = 0) (a : A) :
    ∃ y : J, (∀ b ∈ I, b • y = 0) ∧ ∃ c : ℕ, a ^ c • a • y = a ^ c • x := by
  let φ (c : ℕ) : A →ₗ[A] A ⧸ I := I.mkQ ∘ₗ LinearMap.toSpanSingleton A A (a ^ c)
  have hφ (c : ℕ) (b : A) : b ∈ LinearMap.ker (φ c) ↔ b * a ^ c ∈ I :=
    Submodule.Quotient.mk_eq_zero I
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing A›
    ⟨fun c => LinearMap.ker (φ c), monotone_nat_of_le_succ fun c b hb => (hφ _ b).2 (by
      rw [pow_succ, ← mul_assoc]
      exact I.mul_mem_right a ((hφ _ b).1 hb))⟩
  have hg : LinearMap.ker (φ (c + 1)) ≤ LinearMap.ker (LinearMap.toSpanSingleton A J (a ^ c • x)) :=
    fun b hb => (smul_smul b _ x).trans (hx _ ((hφ c b).1 ((hc _ c.le_succ).ge hb)))
  obtain ⟨h, hh⟩ := (Module.Baer.of_injective ‹_›).extension_property
    ((LinearMap.ker (φ (c + 1))).liftQ (φ (c + 1)) le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker (φ (c + 1))).liftQ _ hg)
  have h1 (b : A) : b • h (I.mkQ 1) = h (I.mkQ b) := by
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨h (I.mkQ 1), fun b hb => ?_, c, ?_⟩
  · exact (h1 b).trans ((congrArg h ((Submodule.Quotient.mk_eq_zero I).2 hb)).trans (map_zero h))
  · rw [smul_smul, ← pow_succ, h1]
    simpa [φ] using LinearMap.congr_fun hh (Submodule.Quotient.mk 1)

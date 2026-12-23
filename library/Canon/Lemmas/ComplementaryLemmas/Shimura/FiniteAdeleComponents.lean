import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# The components of a finite adele of the rational numbers

The finite adeles of `ℚ` are the families of `ℓ`-adic numbers of which almost all members are
integral.
-/

noncomputable section

open Filter IsDedekindDomain Rat.HeightOneSpectrum

namespace ComplementaryLemmas.FiniteAdeles

/-- The component in `ℚ_ℓ` of a finite adele. -/
def component (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : FiniteAdeleRing ℤ ℚ →+* ℚ_[ℓ] :=
  RingHom.comp (Padic.adicCompletionEquiv ℤ ⟨ℓ, hℓ.out⟩).symm.toAlgEquiv.toRingHom
    (RestrictedProduct.evalRingHom _ _)

theorem component_apply (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (y : FiniteAdeleRing ℤ ℚ) : component ℓ y =
    (Padic.adicCompletionEquiv ℤ ⟨ℓ, hℓ.out⟩).symm (y (primesEquiv.symm ⟨ℓ, hℓ.out⟩)) :=
  rfl

/-- A finite adele is determined by its components. -/
theorem ext_component {y z : FiniteAdeleRing ℤ ℚ}
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], component ℓ y = component ℓ z) : y = z := by
  refine RestrictedProduct.ext _ _ fun v => ?_
  obtain ⟨p, rfl⟩ := primesEquiv.symm.surjective v
  have : Fact p.1.Prime := ⟨p.2⟩
  have hp := h p.1
  rw [component_apply, component_apply] at hp
  exact (Padic.adicCompletionEquiv ℤ p).symm.injective hp

/-- The integers of `ℚ_ℓ` correspond to those of the completion of `ℚ` at `ℓ`. -/
theorem norm_le_one_iff (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (x : ℚ_[ℓ]) :
    ‖x‖ ≤ 1 ↔ Padic.adicCompletionEquiv ℤ ⟨ℓ, hℓ.out⟩ x ∈
      ((primesEquiv (R := ℤ)).symm ⟨ℓ, hℓ.out⟩).adicCompletionIntegers ℚ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ ⟨ℓ, hℓ.out⟩ ⟨x, h⟩ ▸ Subtype.property _
  · obtain ⟨z, hz⟩ := EquivLike.surjective (PadicInt.adicCompletionIntegersEquiv ℤ ⟨ℓ, hℓ.out⟩)
      ⟨_, h⟩
    have h2 := (PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ ⟨ℓ, hℓ.out⟩ z).symm.trans
      (congrArg Subtype.val hz)
    rw [← (Padic.adicCompletionEquiv ℤ ⟨ℓ, hℓ.out⟩).injective h2]
    exact PadicInt.norm_le_one _

/-- A property of almost all height one primes of `ℤ` is one of almost all prime numbers. -/
theorem eventually_primes {P : HeightOneSpectrum ℤ → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ ℓ : ℕ in cofinite, ∀ hℓ : ℓ.Prime, P (primesEquiv.symm ⟨ℓ, hℓ⟩) := by
  refine (h.image fun v => (primesEquiv v).1).subset fun ℓ hℓ => ?_
  obtain ⟨hp, h⟩ := not_forall.1 hℓ
  exact ⟨_, h, congrArg Subtype.val (primesEquiv.apply_symm_apply _)⟩

/-- Almost all components of a finite adele are integral. -/
theorem eventually_norm_component_le_one (y : FiniteAdeleRing ℤ ℚ) :
    ∀ᶠ ℓ : ℕ in cofinite, ∀ [Fact ℓ.Prime], ‖component ℓ y‖ ≤ 1 := by
  refine (eventually_primes y.2).mono fun ℓ h hℓ => ?_
  rw [norm_le_one_iff, component_apply, ContinuousAlgEquiv.apply_symm_apply]
  exact h hℓ.out

/-- A family over `α` in almost all sets `A (e a)`, as a family over `β ≃ α`. -/
theorem exists_forall_apply_eq {α β : Type*} (e : α ≃ β) {P : β → Type*} (A : ∀ b, Set (P b))
    (f : ∀ a, P (e a)) (h : ∀ᶠ a in cofinite, f a ∈ A (e a)) :
    ∃ g : ∀ b, P b, (∀ᶠ b in cofinite, g b ∈ A b) ∧ ∀ a, g (e a) = f a := by
  have hf (a : α) : e.piCongrLeft P f (e a) = f a := e.piCongrLeft_apply_apply P f a
  refine ⟨e.piCongrLeft P f, (h.image e).subset fun b hb => ?_, hf⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  exact ⟨a, fun h' => hb (by rwa [Set.mem_ofPred_eq, hf]), rfl⟩

/-- A family `x_ℓ ∈ ℚ_ℓ` of which almost all members are integral comes from a finite adele. -/
theorem exists_component_eq (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℚ_[ℓ])
    (hx : ∀ᶠ ℓ : ℕ in cofinite, ∀ [Fact ℓ.Prime], ‖x ℓ‖ ≤ 1) :
    ∃ y, ∀ (ℓ : ℕ) [Fact ℓ.Prime], component ℓ y = x ℓ := by
  have hp (ℓ : Nat.Primes) : Fact ℓ.1.Prime := ⟨ℓ.2⟩
  have hx' : ∀ᶠ ℓ : Nat.Primes in cofinite, Padic.adicCompletionEquiv ℤ ℓ (x ℓ) ∈
      ((primesEquiv (R := ℤ)).symm ℓ).adicCompletionIntegers ℚ :=
    (Subtype.val_injective.tendsto_cofinite.eventually hx).mono fun (ℓ : Nat.Primes) h =>
      (norm_le_one_iff ℓ (x ℓ)).1 h
  obtain ⟨f, h, hf⟩ := exists_forall_apply_eq (primesEquiv (R := ℤ)).symm
    (P := fun v => v.adicCompletion ℚ) (fun v => v.adicCompletionIntegers ℚ) _ hx'
  let y : FiniteAdeleRing ℤ ℚ := ⟨f, h⟩
  have hy (v : HeightOneSpectrum ℤ) : y v = f v := rfl
  refine ⟨y, fun ℓ hℓ => ?_⟩
  rw [component_apply, hy, hf ⟨ℓ, hℓ.out⟩, ContinuousAlgEquiv.symm_apply_apply]

end ComplementaryLemmas.FiniteAdeles

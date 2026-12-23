/-
Multiplicative signs of classes of disks that come from signs of the common points.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass

/-!
# Signs of the common points

A sign of the classes of Whitney disks that is multiplied under juxtaposition and is one on every
class from a common point to itself comes from signs of the common points.

## Main results

* `FloerAnalysis.Orientation.exists_generatorSigns`
-/

open Set HeegaardFloer

namespace FloerAnalysis.Orientation

/-- **Signs of the common points.**  If each class of disks has a sign `ε` with `H φ ε`, only one,
these signs multiply and are one on every class from a point to itself, then they are products of
signs of the two ends. -/
theorem exists_generatorSigns {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X}
    {H : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄, WhitneyClass Tα Tβ (x : X) y → ℤˣ → Prop}
    (hinv : ∀ x y : ↥(Tα ∩ Tβ), Nonempty (WhitneyClass Tα Tβ (x : X) y) →
      Nonempty (WhitneyClass Tα Tβ (y : X) x))
    (hex : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y), ∃ ε : ℤˣ, H φ ε)
    (huniq : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y) (ε ε' : ℤˣ),
      H φ ε → H φ ε' → ε = ε')
    (hmul : ∀ ⦃x y z : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα Tβ (y : X) z) (ε ε' : ℤˣ), H φ ε → H φ' ε' →
        H (x := x) (y := z) (juxtapose φ φ') (ε * ε'))
    (hper : ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) x), H (x := x) (y := x) φ 1) :
    ∃ f : ↥(Tα ∩ Tβ) → ℤˣ, ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y),
      H φ (f x * f y) := by
  classical
  -- the classes between two points have one sign
  have hone : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ ψ : WhitneyClass Tα Tβ (x : X) y) (ε : ℤˣ),
      H φ ε → H ψ ε := fun x y φ ψ ε hε => by
    obtain ⟨η⟩ := hinv x y ⟨φ⟩
    obtain ⟨e, he⟩ := hex (x := y) (y := x) η
    obtain ⟨ε', hε'⟩ := hex ψ
    have h1 := huniq _ _ _ (hmul φ η _ _ hε he) (hper _)
    have h2 := huniq _ _ _ (hmul ψ η _ _ hε' he) (hper _)
    rwa [mul_right_cancel (h1.trans h2.symm)]
  let s : Setoid ↥(Tα ∩ Tβ) := ⟨fun x y => Nonempty (WhitneyClass Tα Tβ (x : X) y) ∨ x = y, by
    refine ⟨fun _ => Or.inr rfl, fun h => h.imp (hinv _ _) Eq.symm, fun {u v w} h h' => ?_⟩
    rcases h with ⟨⟨φ⟩⟩ | rfl
    · rcases h' with ⟨⟨φ'⟩⟩ | rfl
      exacts [Or.inl ⟨juxtapose φ φ'⟩, Or.inl ⟨φ⟩]
    · exact h'⟩
  let root : ↥(Tα ∩ Tβ) → ↥(Tα ∩ Tβ) := fun x => (Quotient.mk s x).out
  let f : ↥(Tα ∩ Tβ) → ℤˣ := fun x =>
    if h : Nonempty (WhitneyClass Tα Tβ (root x : X) x) then (hex h.some).choose else 1
  have hf : ∀ x (φ : WhitneyClass Tα Tβ (root x : X) x), H (x := root x) φ (f x) := fun x φ => by
    have h : Nonempty (WhitneyClass Tα Tβ (root x : X) x) := ⟨φ⟩
    rw [show f x = _ from dif_pos h]
    exact hone _ _ _ (hex h.some).choose_spec
  refine ⟨f, fun x y φ => ?_⟩
  have hxy : root x = root y :=
    congrArg Quotient.out (Quotient.sound (s := s) (Or.inl ⟨φ⟩))
  obtain ⟨ψ⟩ : Nonempty (WhitneyClass Tα Tβ (root x : X) x) := by
    rcases Quotient.mk_out (s := s) x with h | h
    · exact h
    · obtain ⟨η⟩ := hinv _ _ ⟨φ⟩
      rw [show root x = x from h]
      exact ⟨juxtapose φ η⟩
  obtain ⟨ε, hε⟩ := hex φ
  have h1 := hmul ψ φ _ _ (hf x ψ) hε
  have h2 : H (x := root x) (juxtapose ψ φ) (f y) := by
    revert ψ
    rw [hxy]
    exact fun ψ _ => hf y _
  rwa [← huniq _ _ _ h1 h2, ← mul_assoc, Int.units_mul_self, one_mul]

end FloerAnalysis.Orientation

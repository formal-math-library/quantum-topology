/-
Lemmas only: a character of the classes of discs that is one on loops comes from signs of the
generators.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters

/-!
# Characters that are one on loops

A sign of the classes of discs between two tori that multiplies under juxtaposition and is one on
every class from a generator to itself is the product of signs of the two generators.

## Main results

* `FarFloer.Signs.exists_signs_of_loops`: the signs of the generators.
-/

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S}
  {χ : ∀ ⦃x y : ↥(torus a ∩ torus b)⦄,
    WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → ℤˣ}

/-- **A character that is one on loops** is the product of signs of the two generators. -/
theorem exists_signs_of_loops
    (hχ : ∀ ⦃x y z : ↥(torus a ∩ torus b)⦄
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hloop : ∀ (x : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x),
      χ (x := x) (y := x) φ = 1) :
    ∃ μ : ↥(torus a ∩ torus b) → ℤˣ, ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y),
      χ (x := x) (y := y) φ = μ x * μ y := by
  have key : ∀ x₀ : ↥(torus a ∩ torus b), ∃ k : ↥(torus a ∩ torus b) → ℤˣ,
      ∀ (x y : ↥(torus a ∩ torus b))
        (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y),
        joinedSetoid a b x₀ x → χ (x := x) (y := y) φ = k x * k y := fun x₀ => by
    obtain ⟨A, g, -, hA, hG⟩ := exists_loop_sign hχ (U := ∅) x₀ fun φ _ _ _ => hloop x₀ φ
    obtain ⟨k, hk⟩ := hG (fun _ => 1) (fun _ _ => (one_mul 1).symm) fun f => by
      obtain ⟨φ, _, _, _, h⟩ := hA f
      exact (hloop x₀ φ).symm.trans h
    refine ⟨k, fun x y φ hx => ?_⟩
    obtain ⟨F, hF⟩ := exists_isDomain φ
    rw [hk x y φ F hx hF, mul_one]
  choose k hk using key
  let st := joinedSetoid a b
  refine ⟨fun x => k (Quotient.mk st x).out x, fun x y φ => ?_⟩
  have hxy : Quotient.mk st x = Quotient.mk st y := Quotient.sound (s := st) ⟨φ⟩
  show _ = k _ x * k (Quotient.mk st y).out y
  rw [← hxy]
  exact hk _ x y φ (Quotient.mk_out (s := st) x)

end FarFloer.Signs

end

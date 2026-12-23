import Canon.Anyon.MeasurementOnly.Charge.Sanity
import Canon.Anyon.MeasurementOnly.Layout.Row
import Canon.Lemmas.Anyon.FibonacciVacuum
import Canon.Lemmas.Anyon.PointedModel
import Canon.Lemmas.FusionMat.FibonacciModular

/-!
# Tests for the charges of four anyons in a row

The row has a pair `ā`, `a` between two anyons of charge `a`, and its places are those of four
anyons in convex position, counted from one anyon earlier. In the pointed model with four charges,
where the generator is not its own conjugate, only the second anyon forms pairs that can come from
the vacuum. The source's Fibonacci anyon is self-dual, so the four charges are all `τ`.
-/

namespace Anyon.RowSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The charges of the row are `a, ā, a, a`. -/
theorem rowCharges_values (p : UnitaryDual a) :
    rowCharges p 0 = a ∧ rowCharges p 1 = p.dual ∧ rowCharges p 2 = a ∧ rowCharges p 3 = a :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- They are the charges of a layout with one pair `ā`, `a` between two computational anyons. -/
theorem rowCharges_layout (p : UnitaryDual a) :
    List.ofFn (rowCharges p) =
      allCharges [.anyon ‹Simple a›, .pairDualFirst ‹Simple a› p, .anyon ‹Simple a›] := by
  simp [List.ofFn_succ, rowCharges, fourCharges, allCharges]

/-- The place `k` in the row is the place `k - 1` in the cyclic order that starts at `ā`. -/
theorem rowCharges_cyclic (p : UnitaryDual a) (k : Fin 4) :
    rowCharges p k = fourCharges p (k - 1) := by
  fin_cases k <;> rfl

/-- In the labels of four anyons whose third one has the place of `ā`: the charges of the points
`p₁, p₂, p₃, p₄` are `a, a, ā, a`, in whatever order they stand. -/
theorem rowCharges_points (p : UnitaryDual a) (e : Equiv.Perm (Fin 4)) (he : e 2 = 1) :
    (fun i => rowCharges p (e i)) = ![a, a, p.dual, a] := by
  have h : ∀ i, i ≠ 2 → rowCharges p (e i) = a := fun i hi => by
    have h' : e i ≠ 1 := fun h => hi (e.injective (h.trans he.symm))
    revert h'
    generalize e i = k
    fin_cases k <;> simp [rowCharges, fourCharges]
  funext i; fin_cases i
  exacts [h 0 (by decide), h 1 (by decide), congrArg (rowCharges p) he, h 3 (by decide)]

end General

section Model

open PointedModel

/-- Two of the four anyons can be created from the vacuum exactly when one of them is the second:
the conjugate charge is there and nowhere else. -/
theorem pointedModel_rowCharges_vacuum : ∀ i j : Fin 4, i ≠ j →
    ((∃ f : 𝟙_ A4 ⟶ rowCharges (lineDual g₁) i ⊗ rowCharges (lineDual g₁) j, f ≠ 0) ↔
      i = 1 ∨ j = 1) := by
  have hab : ∀ u v : Z4, (∃ f : 𝟙_ A4 ⟶ δ u ⊗ δ v, f ≠ 0) ↔ u * v = 1 := fun u v => by
    refine ⟨fun ⟨f, hf⟩ => by_contra fun h => hf ?_, fun h => ⟨create u v h, fun h0 => ?_⟩⟩
    · exact VecG.hom_ext fun r k => VecG.mat_eq_zero _ fun h' => h h'.symm
    · let := uniqueUnit
      let := uniqueLine u
      let := uniqueLine v
      let := uniqueTensor (δ u) (δ v)
      have hv := val_create u v h
      rw [h0] at hv
      simp [val] at hv
  have hc : ∀ k : Fin 4, rowCharges (lineDual g₁) k = δ (![g₁, g₁⁻¹, g₁, g₁] k) := fun k => by
    fin_cases k <;> rfl
  intro i j hij
  rw [hc i, hc j, hab]
  revert hij
  fin_cases i <;> fin_cases j <;> decide

end Model

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- The Fibonacci anyon `τ` is self-dual, so all four anyons carry `τ`, the conjugate one also,
and none of them is the vacuum. -/
theorem fibonacci_rowCharges :
    ∃ p : UnitaryDual (Fib.obj complexDatum 1),
      ∀ i, Nonempty (rowCharges p i ≅ Fib.obj complexDatum 1) ∧
        IsEmpty (rowCharges p i ≅ 𝟙_ (Fib complexDatum)) := by
  obtain ⟨p⟩ := ChargeSanity.nonempty_unitaryDual (Fib.obj complexDatum 1)
  let e : p.dual ≅ Fib.obj complexDatum 1 := rightDualIso (ChargeSanity.pairing p)
    ((Fib.realization complexDatum).exactPairing (Fib.realization_isUnital complexDatum) 1 1 _
      (Fib.zigzag complexDatum 1).1 (Fib.zigzag complexDatum 1).2)
  have hc : ∀ i, Nonempty (rowCharges p i ≅ Fib.obj complexDatum 1) := fun i => by
    fin_cases i
    exacts [⟨Iso.refl _⟩, ⟨e⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩]
  refine ⟨p, fun i => ⟨hc i, ⟨fun u => ?_⟩⟩⟩
  have := IsFusion.simple_unit ℂ (Fib complexDatum)
  obtain ⟨v⟩ := hc i
  exact Fib.tau_ne_unit (Quotient.sound ⟨u.symm ≪≫ v⟩)

end Fibonacci

end Anyon.RowSanity

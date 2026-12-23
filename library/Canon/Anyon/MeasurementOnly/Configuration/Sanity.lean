import Canon.Anyon.MeasurementOnly.Charge.Sanity
import Canon.Anyon.MeasurementOnly.Configuration
import Canon.Lemmas.Anyon.FibonacciVacuum
import Canon.Lemmas.Anyon.PointedModel
import Canon.Lemmas.FusionMat.FibonacciModular

/-!
# Tests for the charges of configurations

A layout keeps the order of its anyons and puts the two charges of a pair side by side, in either
order. Any charge has its pairs, also one that is not self-dual, such as the generator of the
pointed model with four charges, whose four anyons carry the conjugate charge at the first
position: only with the anyon there does another form a pair that can come from the vacuum.
The source's Fibonacci anyon is self-dual, so its four charges are all `τ`.
-/

namespace Anyon.ConfigurationSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The charges of a layout with a pair between two computational anyons. -/
theorem layout_charges (p : UnitaryDual a) (b c : C) [hb : Simple b] [hc : Simple c] :
    computationalCharges [.anyon hb, .pair ‹Simple a› p, .anyon hc] = [b, c] ∧
      allCharges [.anyon hb, .pair ‹Simple a› p, .anyon hc] = [b, a, p.dual, c] ∧
      ancillaryCharges [.anyon hb, .pair ‹Simple a› p, .anyon hc] = [a] ∧
      allCharges [.pairDualFirst ‹Simple a› p, .anyon hc] = [p.dual, a, c] ∧
      ancillaryCharges [.pairDualFirst ‹Simple a› p] = [a] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A layout consists of anyons of definite charge: every charge at a point of it is simple. -/
theorem simple_of_mem_charges : ∀ (l : List (Slot C)),
    (∀ x ∈ computationalCharges l, Simple x) ∧ ∀ x ∈ ancillaryCharges l, Simple x
  | [] => ⟨by simp [computationalCharges], by simp [ancillaryCharges]⟩
  | .anyon hx :: l => ⟨List.forall_mem_cons.2 ⟨hx, (simple_of_mem_charges l).1⟩,
      (simple_of_mem_charges l).2⟩
  | .pair hx _ :: l => ⟨(simple_of_mem_charges l).1,
      List.forall_mem_cons.2 ⟨hx, (simple_of_mem_charges l).2⟩⟩
  | .pairDualFirst hx _ :: l => ⟨(simple_of_mem_charges l).1,
      List.forall_mem_cons.2 ⟨hx, (simple_of_mem_charges l).2⟩⟩

/-- The first of the four charges is dual to the other three. -/
theorem fourCharges_values (p : UnitaryDual a) :
    fourCharges p 0 = p.dual ∧ fourCharges p 1 = a ∧ fourCharges p 2 = a ∧
      fourCharges p 3 = a :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In the labels of the four anyons, whatever their order on the arc: `p₃`, the source's anyon
`2`, has charge `ā`, and the three others `a`. -/
theorem fourCharges_labels (p : UnitaryDual a) (e : Equiv.Perm (Fin 4)) (he : e 2 = 0) :
    fourCharges p (e 2) = p.dual ∧ ∀ i, i ≠ 2 → fourCharges p (e i) = a := by
  refine ⟨by rw [he]; rfl, fun i hi => ?_⟩
  exact if_neg fun h => hi (e.injective (h.trans he.symm))

/-- In the source's order `1 2 3 4` of the anyons, read from `2`, the pair `2 3` stands at the
first two places, with the charges `ā`, `a` of its ket, and `4`, `1` follow with charge `a`. -/
theorem fourCharges_pair (p : UnitaryDual a) :
    List.ofFn (fourCharges p) = allCharges [.pairDualFirst ‹Simple a› p] ++ [a, a] := by
  simp [List.ofFn_succ, fourCharges, allCharges]

/-- The source's family `a, ā, a, a` of its anyons `1`, `2`, `3`, `4`: its anyon `k + 1` has the
charge of the position `k - 1` modulo `4`. -/
theorem fourCharges_source (p : UnitaryDual a) :
    (fun k => fourCharges p (k - 1)) = ![a, p.dual, a, a] := by
  funext k; fin_cases k <;> rfl

/-- For every arrangement, the family of the points `p₁, p₂, p₃, p₄` is `a, a, ā, a`. -/
theorem fourCharges_points (p : UnitaryDual a) (e : Equiv.Perm (Fin 4)) (he : e 2 = 0) :
    (fun i => fourCharges p (e i)) = ![a, a, p.dual, a] := by
  have h := fourCharges_labels p e he
  funext i; fin_cases i
  exacts [h.2 0 (by decide), h.2 1 (by decide), h.1, h.2 3 (by decide)]

end General

section Model

open PointedModel

/-- The generator, which is not self-dual, has a pair with its conjugate in either order. -/
theorem pointedModel_slot :
    (∃ s : Slot A4, allCharges [s] = [δ g₁, δ g₁⁻¹]) ∧
      ∃ s : Slot A4, allCharges [s] = [δ g₁⁻¹, δ g₁] :=
  ⟨⟨.pair inferInstance (lineDual g₁), rfl⟩, ⟨.pairDualFirst inferInstance (lineDual g₁), rfl⟩⟩

/-- The conjugate charge is at the first place and the generator at the last. -/
theorem pointedModel_fourCharges_values :
    fourCharges (lineDual g₁) 0 = δ g₁⁻¹ ∧ fourCharges (lineDual g₁) 3 = δ g₁ :=
  ⟨rfl, rfl⟩

/-- Two of the four anyons can be created from the vacuum exactly when one of them is at the
first position: the conjugate charge is there and nowhere else. -/
theorem pointedModel_fourCharges_vacuum : ∀ i j : Fin 4, i ≠ j →
    ((∃ f : 𝟙_ A4 ⟶ fourCharges (lineDual g₁) i ⊗ fourCharges (lineDual g₁) j, f ≠ 0) ↔
      i = 0 ∨ j = 0) := by
  have hab : ∀ u v : Z4, (∃ f : 𝟙_ A4 ⟶ δ u ⊗ δ v, f ≠ 0) ↔ u * v = 1 := fun u v => by
    refine ⟨fun ⟨f, hf⟩ => by_contra fun h => hf ?_, fun h => ⟨create u v h, fun h0 => ?_⟩⟩
    · exact VecG.hom_ext fun r k => VecG.mat_eq_zero _ fun h' => h h'.symm
    · letI := uniqueUnit
      letI := uniqueLine u
      letI := uniqueLine v
      letI := uniqueTensor (δ u) (δ v)
      have hv := val_create u v h
      rw [h0] at hv
      simp [val] at hv
  have hc : ∀ k : Fin 4, fourCharges (lineDual g₁) k = δ (![g₁⁻¹, g₁, g₁, g₁] k) := fun k => by
    fin_cases k <;> rfl
  intro i j hij
  rw [hc i, hc j, hab]
  revert hij
  fin_cases i <;> fin_cases j <;> decide

/-- With no position named: one anyon forms with each other one a pair that can come from the
vacuum, and no two of the other three do, so one charge is conjugate and three are equal. -/
theorem pointedModel_fourCharges_oneConjugate :
    ∃ k : Fin 4, ∀ i j : Fin 4, i ≠ j →
      ((∃ f : 𝟙_ A4 ⟶ fourCharges (lineDual g₁) i ⊗ fourCharges (lineDual g₁) j, f ≠ 0) ↔
        i = k ∨ j = k) :=
  ⟨0, pointedModel_fourCharges_vacuum⟩

/-- In the numbering of the source its anyon `2` has the conjugate charge. -/
theorem pointedModel_fourCharges_source :
    (fun k => fourCharges (lineDual g₁) (k - 1)) = ![δ g₁, δ g₁⁻¹, δ g₁, δ g₁] :=
  fourCharges_source (lineDual g₁)

end Model

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- The Fibonacci anyon `τ` is self-dual, so all four anyons carry `τ`, the conjugate one also,
and none of them is the vacuum. -/
theorem fibonacci_fourCharges :
    ∃ p : UnitaryDual (Fib.obj complexDatum 1),
      ∀ i, Nonempty (fourCharges p i ≅ Fib.obj complexDatum 1) ∧
        IsEmpty (fourCharges p i ≅ 𝟙_ (Fib complexDatum)) := by
  obtain ⟨p⟩ := ChargeSanity.nonempty_unitaryDual (Fib.obj complexDatum 1)
  let e : p.dual ≅ Fib.obj complexDatum 1 := rightDualIso (ChargeSanity.pairing p)
    ((Fib.realization complexDatum).exactPairing (Fib.realization_isUnital complexDatum) 1 1 _
      (Fib.zigzag complexDatum 1).1 (Fib.zigzag complexDatum 1).2)
  have hc : ∀ i, Nonempty (fourCharges p i ≅ Fib.obj complexDatum 1) := fun i => by
    fin_cases i
    exacts [⟨e⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩]
  refine ⟨p, fun i => ⟨hc i, ⟨fun u => ?_⟩⟩⟩
  have := IsFusion.simple_unit ℂ (Fib complexDatum)
  obtain ⟨v⟩ := hc i
  exact Fib.tau_ne_unit (Quotient.sound ⟨u.symm ≪≫ v⟩)

end Fibonacci

end Anyon.ConfigurationSanity

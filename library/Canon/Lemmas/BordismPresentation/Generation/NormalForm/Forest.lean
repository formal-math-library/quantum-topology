/-
States built without multiplications and counits, the normal form of the states of a commutative
Frobenius object.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.Laws

/-!
# Forests of a commutative Frobenius object

A *forest* is a state of a tensor power of a commutative Frobenius object built from the empty
state by units, comultiplications, handles, closed components and exchanges of strands.  Forests
are stable under multiplication and counit of the first strands, so every state built by the
structure maps is a forest, and every such scalar is a product of closed components
`η ≫ handle^h ≫ ε`.

## Main definitions

* `NormalForm.IsForest`, `NormalForm.IsGenerated`: forests, and the morphisms between tensor
  powers built from the structure maps and the exchanges.
* `NormalForm.closedProd`: a product of closed components.

## Main results

* `NormalForm.IsGenerated.comp_isForest`: forests are stable under the generated morphisms.
* `NormalForm.IsGenerated.exists_eq_closedProd`: a generated scalar is a product of closed
  components.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace BordismPresentation.NormalForm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : C)
  [FrobeniusObj A]

open BraidRep (tensorPow)

attribute [-simp] BraidRep.tensorPow_succ BraidRep.tensorPow_zero

/-- The composite of `h` handles on the first strand. -/
def handlePowFront (n : ℕ) : ℕ → (tensorPow A (n + 1) ⟶ tensorPow A (n + 1))
  | 0 => 𝟙 _
  | h + 1 => handleFront A n ≫ handlePowFront n h

/-- The closed component with `h` handles. -/
def closedComponent (h : ℕ) : tensorPow A 0 ⟶ tensorPow A 0 :=
  unitFront A 0 ≫ handlePowFront A 0 h ≫ counitFront A 0

/-- The product of the closed components with the numbers of handles of a list. -/
def closedProd : List ℕ → (tensorPow A 0 ⟶ tensorPow A 0)
  | [] => 𝟙 _
  | h :: hs => closedComponent A h ≫ closedProd hs

omit [SymmetricCategory C] in
/-- Handles at the front pass a morphism of the other strands. -/
@[reassoc]
theorem handlePowFront_natural {n m : ℕ} (g : tensorPow A n ⟶ tensorPow A m) : ∀ h : ℕ,
    handlePowFront A n h ≫ up A g = up A g ≫ handlePowFront A m h
  | 0 => by simp [handlePowFront]
  | h + 1 => by
    simp only [handlePowFront, Category.assoc]
    rw [handlePowFront_natural g h, handleFront_natural_assoc]

omit [SymmetricCategory C] in
/-- Handles on the first strand of a comultiplication may be moved before it. -/
@[reassoc]
theorem comulFront_handlePowFront (n : ℕ) : ∀ h : ℕ,
    comulFront A n ≫ handlePowFront A (n + 1) h = handlePowFront A n h ≫ comulFront A n
  | 0 => by simp [handlePowFront]
  | h + 1 => by
    simp only [handlePowFront, Category.assoc]
    rw [comulFront_handleFront_assoc, comulFront_handlePowFront n h]

/-- The composite of `h` handles `Δ ≫ μ`. -/
def handlePow : ℕ → (A ⟶ A)
  | 0 => 𝟙 A
  | h + 1 => (Δ[A] ≫ μ[A]) ≫ handlePow h

omit [SymmetricCategory C] in
/-- A handle on a single strand. -/
theorem handleFront_zero :
    handleFront A 0 = (ρ_ A).hom ≫ (Δ[A] ≫ μ[A]) ≫ (ρ_ A).inv := by
  change (Δ[A] ▷ 𝟙_ C ≫ (α_ A A (𝟙_ C)).hom) ≫ (α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ 𝟙_ C = _
  monoidal

omit [SymmetricCategory C] in
/-- The composite of handles on a single strand. -/
theorem handlePowFront_zero : ∀ h : ℕ,
    handlePowFront A 0 h = (ρ_ A).hom ≫ handlePow A h ≫ (ρ_ A).inv
  | 0 => ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (ρ_ A).hom_inv_id).symm
  | h + 1 => by
    change handleFront A 0 ≫ handlePowFront A 0 h =
      (ρ_ A).hom ≫ ((Δ[A] ≫ μ[A]) ≫ handlePow A h) ≫ (ρ_ A).inv
    rw [handleFront_zero, handlePowFront_zero h]
    change ((ρ_ A).hom ≫ (Δ[A] ≫ μ[A]) ≫ (ρ_ A).inv) ≫
      (ρ_ A).hom ≫ handlePow A h ≫ (ρ_ A).inv = _
    simp

omit [SymmetricCategory C] in
/-- A closed component is the unit, the handles and the counit. -/
theorem closedComponent_eq (h : ℕ) :
    closedComponent A h = η[A] ≫ handlePow A h ≫ ε[A] := by
  rw [closedComponent, handlePowFront_zero]
  change ((λ_ (𝟙_ C)).inv ≫ η[A] ▷ 𝟙_ C) ≫ ((ρ_ A).hom ≫ handlePow A h ≫ (ρ_ A).inv) ≫
    (ε[A] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) = _
  monoidal

/-- The forests: states built from the empty state by units, comultiplications, handles, closed
components and exchanges. -/
inductive IsForest : ∀ {n : ℕ}, (tensorPow A 0 ⟶ tensorPow A n) → Prop
  | empty : IsForest (𝟙 (tensorPow A 0))
  | unit {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A n} : IsForest x → IsForest (x ≫ unitFront A n)
  | comul {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 1)} : IsForest x → IsForest (x ≫
      comulFront A n)
  | handle {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 1)} : IsForest x → IsForest (x ≫
      handleFront A n)
  | closed {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A n} (h : ℕ) :
      IsForest x → IsForest (closedComponent A h ≫ x)
  | perm {n m : ℕ} {x : tensorPow A 0 ⟶ tensorPow A n} {g : tensorPow A n ⟶ tensorPow A m} :
      IsForest x → IsStrandPerm A g → IsForest (x ≫ g)

/-- The morphisms built from exchanges and the structure maps on the first strands. -/
inductive IsGenerated : ∀ {n m : ℕ}, (tensorPow A n ⟶ tensorPow A m) → Prop
  | perm {n m : ℕ} {g : tensorPow A n ⟶ tensorPow A m} : IsStrandPerm A g → IsGenerated g
  | unit (n : ℕ) : IsGenerated (unitFront A n)
  | counit (n : ℕ) : IsGenerated (counitFront A n)
  | mul (n : ℕ) : IsGenerated (mulFront A n)
  | comul (n : ℕ) : IsGenerated (comulFront A n)
  | comp {n m l : ℕ} {g : tensorPow A n ⟶ tensorPow A m} {h : tensorPow A m ⟶ tensorPow A l} :
      IsGenerated g → IsGenerated h → IsGenerated (g ≫ h)

variable {A}

/-- A generated morphism on all strands but the first is generated. -/
theorem IsGenerated.lift {n m : ℕ} {g : tensorPow A n ⟶ tensorPow A m} (hg : IsGenerated A g) :
    IsGenerated A (up A g) := by
  induction hg with
  | perm h => exact .perm h.lift
  | unit n =>
    rw [up_unitFront_eq]
    exact (IsGenerated.unit _).comp (.perm (.swap n))
  | counit n =>
    rw [counitFront_slide]
    exact (IsGenerated.perm (.swap n)).comp (.counit _)
  | mul n =>
    rw [up_mulFront_eq]
    exact (IsGenerated.perm (.swap _)).comp
      ((IsGenerated.perm (IsStrandPerm.swap n).lift).comp
        ((IsGenerated.mul _).comp (.perm (.swap n))))
  | comul n =>
    rw [up_comulFront_eq]
    exact (IsGenerated.perm (.swap n)).comp ((IsGenerated.comul _).comp
      ((IsGenerated.perm (IsStrandPerm.swap n).lift).comp (.perm (.swap _))))
  | comp _ _ ih₁ ih₂ =>
    rw [up_comp]
    exact ih₁.comp ih₂

/-- A forest followed by a unit on the second strand is a forest. -/
theorem IsForest.up_unit {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 1)} (hx : IsForest A x) :
    IsForest A (x ≫ up A (unitFront A n)) := by
  rw [up_unitFront_eq, ← Category.assoc]
  exact hx.unit.perm (.swap n)

/-- A forest followed by a comultiplication of the second strand is a forest. -/
theorem IsForest.up_comul {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 2)} (hx : IsForest A x) :
    IsForest A (x ≫ up A (comulFront A n)) := by
  rw [up_comulFront_eq]
  simp only [← Category.assoc]
  exact (((hx.perm (.swap n)).comul).perm (IsStrandPerm.swap n).lift).perm (.swap _)

/-- A forest followed by a handle on the second strand is a forest. -/
theorem IsForest.up_handle {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 2)} (hx : IsForest A x) :
    IsForest A (x ≫ up A (handleFront A n)) := by
  rw [up_handleFront_eq]
  simp only [← Category.assoc]
  exact ((hx.perm (.swap n)).handle).perm (.swap n)

variable [IsCommComonObj A]

/-- A forest followed by some handles and a counit on one of its strands is a forest. -/
theorem IsForest.comp_handlePow_counit_toFront {N : ℕ} {x : tensorPow A 0 ⟶ tensorPow A N} (hx :
    IsForest A x) :
    ∀ (n : ℕ) (hN : N = n + 1) (i : Fin (n + 1)) (h : ℕ),
      IsForest A (x ≫ eqToHom (congrArg (BraidRep.tensorPow A) hN) ≫ toFront A i ≫
        handlePowFront A n h ≫ counitFront A n) := by
  induction hx with
  | empty => intro n hN; exact absurd hN (Nat.succ_ne_zero n).symm
  | @unit m x hx ih =>
    intro n hN i h
    obtain rfl : m = n := Nat.succ_injective hN
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    induction i using Fin.cases with
    | zero =>
      rw [toFront_zero, Category.id_comp, ← unitFront_natural_assoc,
        ← handlePowFront_natural_assoc, ← counitFront_natural]
      have e : closedComponent A h ≫ x =
          unitFront A 0 ≫ handlePowFront A 0 h ≫ counitFront A 0 ≫ x := by
        simp only [closedComponent, Category.assoc]
      rw [← e]
      exact hx.closed h
    | succ i =>
      cases m with
      | zero => exact i.elim0
      | succ k =>
        rw [unitFront_toFront_succ_assoc, ← handlePowFront_natural_assoc,
          ← counitFront_natural]
        simpa using (ih k rfl i h).unit
  | @comul m x hx ih =>
    intro n hN i h
    obtain rfl : m + 1 = n := Nat.succ_injective hN
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    have e₀ : IsForest A (x ≫ comulFront A m ≫ handlePowFront A (m + 1) h ≫
        counitFront A (m + 1)) := by
      rw [comulFront_handlePowFront_assoc, comulFront_counitFront, Category.comp_id]
      clear ih
      induction h generalizing x with
      | zero => simpa [handlePowFront] using hx
      | succ h ih => simpa [handlePowFront] using ih hx.handle
    induction i using Fin.cases with
    | zero => simpa using e₀
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        rw [toFront_succ, toFront_zero, up_id, Category.id_comp, comulFront_swapFront_assoc]
        exact e₀
      | succ i =>
        cases m with
        | zero => exact i.elim0
        | succ k =>
          rw [comulFront_toFront_succ_succ_assoc, ← handlePowFront_natural_assoc,
            ← counitFront_natural]
          simpa using (ih k.succ rfl i.succ h).comul
  | @handle m x hx ih =>
    intro n hN i h
    obtain rfl : m = n := Nat.succ_injective hN
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    induction i using Fin.cases with
    | zero => simpa [handlePowFront] using ih m rfl 0 (h + 1)
    | succ i =>
      cases m with
      | zero => exact i.elim0
      | succ k =>
        rw [handleFront_toFront_succ_assoc, ← handlePowFront_natural_assoc, ← counitFront_natural]
        simpa using (ih (k + 1) rfl i.succ h).handle
  | closed h' hx ih =>
    intro n hN i h
    rw [Category.assoc]
    exact (ih n hN i h).closed h'
  | @perm m l x g hx hg ih =>
    intro n hN i h
    subst hN
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨n, (hg.eq_count A).1⟩
    obtain ⟨j, g', hg', e⟩ := hg.exists_toFront A i
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [reassoc_of% e, ← handlePowFront_natural_assoc, ← counitFront_natural]
    simpa using (ih m rfl j h).perm hg'

/-- A forest followed by a counit is a forest. -/
theorem IsForest.comp_counit {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 1)} (hx : IsForest A x) :
    IsForest A (x ≫ counitFront A n) := by
  simpa [handlePowFront] using hx.comp_handlePow_counit_toFront n rfl 0 0

/-- A forest followed by the multiplication of two of its strands is a forest. -/
theorem IsForest.comp_mul_toFront {N : ℕ} {x : tensorPow A 0 ⟶ tensorPow A N} (hx : IsForest A x) :
    ∀ (n : ℕ) (hN : N = n + 2) (i : Fin (n + 2)) (j : Fin (n + 1)),
      IsForest A (x ≫ eqToHom (congrArg (BraidRep.tensorPow A) hN) ≫ toFront A i ≫
        up A (toFront A j) ≫ mulFront A n) := by
  induction hx with
  | empty => intro n hN; exact absurd hN (Nat.succ_ne_zero _).symm
  | @unit m x hx ih =>
    intro n hN i j
    obtain rfl : m = n + 1 := Nat.succ_injective hN
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    induction i using Fin.cases with
    | zero =>
      rw [toFront_zero, Category.id_comp, unitFront_natural_assoc, unitFront_mulFront,
        Category.comp_id]
      exact hx.perm (isStrandPerm_toFront A j)
    | succ i =>
      rw [unitFront_toFront_succ_assoc]
      induction j using Fin.cases with
      | zero =>
        rw [toFront_zero, up_id, Category.id_comp, up_unitFront_mulFront, Category.comp_id]
        exact hx.perm (isStrandPerm_toFront A i)
      | succ j =>
        cases n with
        | zero => exact j.elim0
        | succ k =>
          rw [← up_comp_assoc, unitFront_toFront_succ, up_comp, Category.assoc,
            ← mulFront_natural]
          simpa using (ih k rfl i j).up_unit
  | @comul m x hx ih =>
    intro n hN i j
    obtain rfl : m = n := Nat.succ_injective (Nat.succ_injective hN)
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    have base : ∀ j : Fin (m + 1),
        IsForest A (x ≫ comulFront A m ≫ up A (toFront A j) ≫ mulFront A m) := by
      intro j
      induction j using Fin.cases with
      | zero =>
        rw [toFront_zero, up_id, Category.id_comp]
        exact hx.handle
      | succ j =>
        cases m with
        | zero => exact j.elim0
        | succ k =>
          rw [toFront_succ, up_comp, Category.assoc, comulFront_natural_assoc,
            comulFront_up_swapFront_mulFront]
          have h0 := ((ih k rfl 0 j).comul).perm (.swap k)
          simpa using h0
    induction i using Fin.cases with
    | zero => simpa using base j
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        rw [toFront_succ, toFront_zero, up_id, Category.id_comp, comulFront_swapFront_assoc]
        exact base j
      | succ i =>
        cases m with
        | zero => exact i.elim0
        | succ k =>
          rw [comulFront_toFront_succ_succ_assoc]
          have first : IsForest A (x ≫ toFront A i.succ ≫ up A (comulFront A k) ≫
              mulFront A (k + 1)) := by
            rw [up_comulFront_mulFront]
            simpa using (ih k rfl i.succ 0).comul
          induction j using Fin.cases with
          | zero =>
            rw [toFront_zero, up_id, Category.id_comp]
            exact first
          | succ j =>
            induction j using Fin.cases with
            | zero =>
              rw [toFront_succ A (0 : Fin (k + 1)), toFront_zero, up_id, Category.id_comp,
                ← up_comp_assoc, comulFront_swapFront]
              exact first
            | succ j =>
              cases k with
              | zero => exact j.elim0
              | succ l =>
                rw [← up_comp_assoc, comulFront_toFront_succ_succ, up_comp, Category.assoc,
                  ← mulFront_natural]
                simpa using (ih (l + 1) rfl i.succ j.succ).up_comul
  | @handle m x hx ih =>
    intro n hN i j
    obtain rfl : m = n + 1 := Nat.succ_injective hN
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    induction i using Fin.cases with
    | zero =>
      rw [toFront_zero, Category.id_comp, handleFront_natural_assoc, handleFront_mulFront]
      simpa using (ih n rfl 0 j).handle
    | succ i =>
      rw [handleFront_toFront_succ_assoc]
      induction j using Fin.cases with
      | zero =>
        rw [toFront_zero, up_id, Category.id_comp, up_handleFront_mulFront]
        simpa using (ih n rfl i.succ 0).handle
      | succ j =>
        cases n with
        | zero => exact j.elim0
        | succ k =>
          rw [← up_comp_assoc, handleFront_toFront_succ, up_comp, Category.assoc,
            ← mulFront_natural]
          simpa using (ih (k + 1) rfl i.succ j.succ).up_handle
  | closed h' hx ih =>
    intro n hN i j
    rw [Category.assoc]
    exact (ih n hN i j).closed h'
  | @perm m l x g hx hg ih =>
    intro n hN i j
    subst hN
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨n, (hg.eq_count A).1⟩
    obtain ⟨i', g', hg', e⟩ := hg.exists_toFront A i
    obtain ⟨j', g'', hg'', e'⟩ := hg'.exists_toFront A j
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [reassoc_of% e, ← up_comp_assoc, e', up_comp, Category.assoc, ← mulFront_natural]
    simpa [Category.assoc] using (ih m rfl i' j').perm hg''.lift

/-- A forest followed by a multiplication is a forest. -/
theorem IsForest.comp_mul {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A (n + 2)} (hx : IsForest A x) :
    IsForest A (x ≫ mulFront A n) := by
  simpa using hx.comp_mul_toFront n rfl 0 0

/-- Forests are stable under the generated morphisms. -/
theorem IsGenerated.comp_isForest {n m : ℕ} {g : tensorPow A n ⟶ tensorPow A m} (hg :
    IsGenerated A g) :
    ∀ {x : tensorPow A 0 ⟶ tensorPow A n}, IsForest A x → IsForest A (x ≫ g) := by
  induction hg with
  | perm h => exact fun hx => hx.perm h
  | unit n => exact fun hx => hx.unit
  | counit n => exact fun hx => hx.comp_counit
  | mul n => exact fun hx => hx.comp_mul
  | comul n => exact fun hx => hx.comul
  | comp _ _ ih₁ ih₂ =>
    intro x hx
    rw [← Category.assoc]
    exact ih₂ (ih₁ hx)

omit [IsCommComonObj A] in
/-- A forest without strands is a product of closed components. -/
theorem IsForest.exists_eq_closedProd {n : ℕ} {x : tensorPow A 0 ⟶ tensorPow A n} (hx :
    IsForest A x) (hn : n = 0) :
    ∃ hs : List ℕ, x ≫ eqToHom (congrArg (BraidRep.tensorPow A) hn) = closedProd A hs := by
  induction hx with
  | empty => exact ⟨[], by simp [closedProd]⟩
  | unit _ _ => exact absurd hn (Nat.succ_ne_zero _)
  | comul _ _ => exact absurd hn (Nat.succ_ne_zero _)
  | handle _ _ => exact absurd hn (Nat.succ_ne_zero _)
  | closed h _ ih =>
    obtain ⟨hs, e⟩ := ih hn
    exact ⟨h :: hs, by rw [Category.assoc, e]; rfl⟩
  | @perm m l x g hx hg ih =>
    subst hn
    obtain rfl : m = 0 := (hg.eq_count A).1
    obtain rfl := hg.eq_id_zero A
    simpa using ih rfl

/-- A generated scalar is a product of closed components. -/
theorem IsGenerated.exists_eq_closedProd {g : tensorPow A 0 ⟶ tensorPow A 0} (hg :
    IsGenerated A g) :
    ∃ hs : List ℕ, g = closedProd A hs := by
  obtain ⟨hs, e⟩ := (hg.comp_isForest IsForest.empty).exists_eq_closedProd rfl
  exact ⟨hs, by simpa using e⟩

end BordismPresentation.NormalForm

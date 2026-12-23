/-
Idempotents that absorb the staircase followed by the crossing of a block.
-/
import Canon.KacMoody.DividedPower
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Canon.Lemmas.KacMoody.DividedPowerClasses

/-!
# Classes of idempotents that absorb the staircase followed by the crossing

On the word of `m` parallel strands of one colour an idempotent that absorbs, and is absorbed
by, the staircase of dots followed by the crossing of all the strands (with the sign of the
block) cuts out a summand of the class of the divided power.

## Main statements

* `KacMoody.classOfIdem_eq_divIdem_of_absorb`: the class without the grading.
* `KacMoody.classOfShiftedIdem_eq_divIdem_of_absorb`: the class with the grading.
-/

namespace KacMoody

universe u v w w'
open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (Q : I → I → MvPolynomial (Fin 2) k) (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (hQ0 : ∀ i, Q i i = 0)
  {ε : ℤˣ} {i : I} {m : ℕ} {lam mu : X}
  {hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, m)] = mu}

include hR hQ0 in
/-- The staircase followed by the crossing, with the sign of the block, factors through the
idempotent of Khovanov and Lauda and back. -/
theorem exists_factor_of_absorb {E : PreCell k (Letter I) (Gen I X Ex)}
    (hE : E ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
      (plainWord [(ε, i, m)]) (plainWord [(ε, i, m)]))
    (h₁ : E * ((if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] [])) - E ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (List.replicate m (ε, i)) (List.replicate m (ε, i)))
    (h₂ : ((if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] [])) * E -
        (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] []) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (List.replicate m (ε, i)) (List.replicate m (ε, i))) :
    let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
      divHom [(ε, i, m)] lam mu hw
    let S := cell f f (stairDots k α lam ε i m [] []) (stairDots_mem_cells_single ε i m lam)
    let L := cell f f (longCross k α lam ε i m [] []) (longCross_mem_cells_single ε i m lam)
    let σ : k := if ε = 1 then 1 else (-1) ^ m.choose 2
    cell f f E hE ≫ (σ • S) ≫ L = cell f f E hE ∧
      ((σ • S) ≫ L) ≫ cell f f E hE = (σ • S) ≫ L ∧
      ((σ • S) ≫ L) ≫ (σ • S) ≫ L = (σ • S) ≫ L ∧
      L ≫ (σ • S) = KacMoody.divIdem [(ε, i, m)] lam mu hw := by
  intro f S L σ
  have hσ : σ * σ = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [σ, ← mul_pow]
  have hx : plainWord [(ε, i, m)] = List.replicate m (ε, i) := by simp [plainWord]
  rw [← hx] at h₁ h₂
  have hd : (σ • S) ≫ L = cell f f (σ • (stairDots k α lam ε i m [] [] *
      longCross k α lam ε i m [] [])) (Submodule.smul_mem _ σ (mul_mem_cells
        (stairDots_mem_cells_single ε i m lam) (longCross_mem_cells_single ε i m lam))) := by
    exact cell_congr (smul_mul_assoc _ _ _)
  have hLSL : L ≫ S ≫ L = σ • L := long_comp_stair_comp_long Q hR ε i (hQ0 i) m lam mu hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact (cell_comp_cell _ _).trans (cell_eq_cell_iff.2 h₁)
  · rw [hd]
    exact (cell_comp_cell _ _).trans (cell_eq_cell_iff.2 h₂)
  · simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hLSL, smul_smul]
    rw [hσ, mul_one]
  · rw [Linear.comp_smul, divIdem_single]

include hR hQ0 in
/-- An idempotent that absorbs the staircase followed by the crossing cuts out a summand of the
class of the divided power. -/
theorem classOfIdem_eq_divIdem_of_absorb
    (f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu)
    (hf : f.1 = List.replicate m (ε, i))
    {E : PreCell k (Letter I) (Gen I X Ex)}
    (hE : E ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam f.1 f.1)
    (h₁ : E * ((if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] [])) - E ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (List.replicate m (ε, i)) (List.replicate m (ε, i)))
    (h₂ : ((if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] [])) * E -
        (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] []) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (List.replicate m (ε, i)) (List.replicate m (ε, i)))
    (he : cell f f E hE ≫ cell f f E hE = cell f f E hE) :
    SplitGrothendieck.classOfIdem f (cell f f E hE) he =
      SplitGrothendieck.classOfIdem (divHom [(ε, i, m)] lam mu hw)
        (KacMoody.divIdem [(ε, i, m)] lam mu hw)
        (KacMoody.divIdem_comp_self Q hR hQ0 [(ε, i, m)] lam mu hw) := by
  obtain rfl : f = divHom [(ε, i, m)] lam mu hw :=
    Subtype.ext (hf.trans (by simp [divHom, plainWord, homMk]))
  obtain ⟨h1, h2, h3, h4⟩ := exists_factor_of_absorb Q hR hQ0 hE h₁ h₂
  exact (SplitGrothendieck.classOfIdem_eq_of_factor he h3 _ _ h1 h2).trans
    (SplitGrothendieck.classOfIdem_eq_of_factor h3 _ _ _ rfl h4)

include hR hQ0 in
/-- An idempotent of degree zero that absorbs the staircase followed by the crossing cuts out,
shifted by the `m (m - 1) d_i / 2` of the divided power, a summand of its class. -/
theorem classOfShiftedIdem_eq_divIdem_of_absorb (C : QuantumGroup.CartanDatum I)
    {h : I → X →+ ℤ} (exDeg : Ex → ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ lam x y, ∀ ρ ∈ R lam x y, ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam x y → ∃ r : ℤ, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) r)
    (f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu)
    (hf : f.1 = List.replicate m (ε, i))
    {E : PreCell k (Letter I) (Gen I X Ex)}
    (hE : E ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam f.1 f.1)
    (h₁ : E * ((if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] [])) - E ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (List.replicate m (ε, i)) (List.replicate m (ε, i)))
    (h₂ : ((if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] [])) * E -
        (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
          (stairDots k α lam ε i m [] [] * longCross k α lam ε i m [] []) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        (List.replicate m (ε, i)) (List.replicate m (ε, i)))
    (t : ℤ) (ht : t = (C.d i : ℤ) * (m.choose 2 : ℤ)) :
    letI := grading (Gen.deg C h exDeg) hRh
    ∀ (he : cell f f E hE ≫ cell f f E hE = cell f f E hE)
      (hdeg : cell f f E hE ∈ Grading.deg f f 0),
      SplitGrothendieck.classOfShiftedIdem f t (cell f f E hE) he hdeg =
        SplitGrothendieck.classOfShiftedIdem (divHom [(ε, i, m)] lam mu hw)
          (divShift C [(ε, i, m)]) (KacMoody.divIdem [(ε, i, m)] lam mu hw)
          (KacMoody.divIdem_comp_self Q hR hQ0 [(ε, i, m)] lam mu hw)
          (divIdem_mem_grading_deg C exDeg hα hRh [(ε, i, m)] lam mu hw) := by
  let _ := grading (Gen.deg C h exDeg) hRh
  intro he hdeg
  obtain rfl : f = divHom [(ε, i, m)] lam mu hw :=
    Subtype.ext (hf.trans (by simp [divHom, plainWord, homMk]))
  obtain ⟨h1, h2, h3, h4⟩ := exists_factor_of_absorb Q hR hQ0 hE h₁ h₂
  let f' : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(ε, i, m)] lam mu hw
  have hS : (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) • cell f' f'
        (stairDots k α lam ε i m [] []) (stairDots_mem_cells_single ε i m lam) ∈
      Grading.deg _ _ (t - divShift C [(ε, i, m)]) :=
    Grading.mem_of_eq (show (m.choose 2 : ℤ) * (2 * (C.d i : ℤ)) = _ by
        rw [ht]; simp [divShift]; ring)
      (mk_mem_grading_deg _ _ _ (Submodule.smul_mem _ _
        (stairDots_mem_homogeneousPart C exDeg hα lam ε i m [] [])))
  have hL : cell f' f'
        (longCross k α lam ε i m [] []) (longCross_mem_cells_single ε i m lam) ∈
      Grading.deg _ _ (divShift C [(ε, i, m)] - t) :=
    Grading.mem_of_eq (show (m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ))) = _ by
        rw [ht]; simp [divShift]; ring)
      (mk_mem_grading_deg _ _ _ (longCross_mem_homogeneousPart C exDeg hα lam ε i m [] []))
  have hd := Grading.mem_of_eq (show t - divShift C [(ε, i, m)] + (divShift C [(ε, i, m)] - t) = 0
    by ring) (Grading.comp_mem hS hL)
  exact (classOfShiftedIdem_eq_of_comp_eq t t he hdeg h3 hd _ _
      (Grading.mem_of_eq (sub_self t).symm hdeg) (Grading.mem_of_eq
          (sub_self t).symm hd) h1 h2).trans
    (classOfShiftedIdem_eq_of_comp_eq t (divShift C [(ε, i, m)]) h3 hd _ _ _ _ hS hL rfl h4)

end KacMoody

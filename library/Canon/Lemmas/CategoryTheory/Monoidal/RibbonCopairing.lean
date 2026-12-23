/-
Consequences of the axioms of a ribbon element of a braided Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Crossing

/-!
# The copairing of a ribbon element

For a central invertible element fixed by the antipode, of counit one, whose coproduct gives a
pair obeying the law of the right leg, that pair obeys the law of the left leg and both counit
laws, and it is also the pair that the inverse element gives with the antipode on its right leg.

## Main results

* `CategoryTheory.RibbonCopairing.comul_left`, `counit_left`, `counit_right`.
* `CategoryTheory.RibbonCopairing.eq_antipode_form`: the second formula for the pair.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.RibbonCopairing

open BPHopfObj HandleCalculus.BP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Points

variable {Y : C} [MonObj Y]

/-- Multiplication by an element from the left. -/
def mulL (p : 𝟙_ C ⟶ Y) : Y ⟶ Y := (λ_ Y).inv ≫ p ▷ Y ≫ μ[Y]

/-- Multiplication by an element from the right. -/
def mulR (p : 𝟙_ C ⟶ Y) : Y ⟶ Y := (ρ_ Y).inv ≫ Y ◁ p ≫ μ[Y]

/-- The product of two elements. -/
def pmul (p q : 𝟙_ C ⟶ Y) : 𝟙_ C ⟶ Y := (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q) ≫ μ[Y]

omit [BraidedCategory C] in
theorem comp_mulR (p q : 𝟙_ C ⟶ Y) : p ≫ mulR q = pmul p q := by
  rw [mulR, pmul, tensorHom_def p q, rightUnitor_inv_naturality_assoc]
  simp [unitors_inv_equal]

omit [BraidedCategory C] in
theorem comp_mulL (p q : 𝟙_ C ⟶ Y) : q ≫ mulL p = pmul p q := by
  rw [mulL, pmul, tensorHom_def' p q, leftUnitor_inv_naturality_assoc]
  simp

omit [BraidedCategory C] in
theorem one_mulR : mulR (η[Y]) = 𝟙 Y := by simp [mulR]

omit [BraidedCategory C] in
theorem one_mulL : mulL (η[Y]) = 𝟙 Y := by simp [mulL]

omit [BraidedCategory C] in
theorem mulR_mulR (p q : 𝟙_ C ⟶ Y) : mulR p ≫ mulR q = mulR (pmul p q) := by
  calc _ = 𝟙 _ ⊗≫ Y ◁ p ⊗≫ (μ[Y] ▷ (𝟙_ C) ≫ Y ◁ q) ⊗≫ μ[Y] := by
        simp only [mulR]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ p ⊗≫ (Y ⊗ Y) ◁ q ≫ μ[Y] ▷ Y ≫ μ[Y] := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]; simp only [mulR, pmul, tensorHom_def p q]; monoidal

omit [BraidedCategory C] in
theorem mulL_mulL (p q : 𝟙_ C ⟶ Y) : mulL p ≫ mulL q = mulL (pmul q p) := by
  calc _ = 𝟙 _ ⊗≫ p ▷ Y ⊗≫ ((𝟙_ C) ◁ μ[Y] ≫ q ▷ Y) ⊗≫ μ[Y] := by
        simp only [mulL]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ Y ⊗≫ q ▷ (Y ⊗ Y) ≫ Y ◁ μ[Y] ≫ μ[Y] := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [MonObj.mul_assoc_flip]; simp only [mulL, pmul, tensorHom_def' q p]; monoidal

omit [BraidedCategory C] in
theorem pmul_assoc (p q r : 𝟙_ C ⟶ Y) : pmul (pmul p q) r = pmul p (pmul q r) := by
  rw [← comp_mulR, ← comp_mulR, ← comp_mulR p (pmul q r), Category.assoc, mulR_mulR]

omit [BraidedCategory C] in
theorem pmul_one (p : 𝟙_ C ⟶ Y) : pmul p η[Y] = p := by
  rw [← comp_mulR, one_mulR, Category.comp_id]

omit [BraidedCategory C] in
theorem one_pmul (p : 𝟙_ C ⟶ Y) : pmul η[Y] p = p := by
  rw [← comp_mulL, one_mulL, Category.comp_id]

omit [BraidedCategory C] in
/-- A two-sided inverse of a central element is central. -/
theorem central_inverse {p q : 𝟙_ C ⟶ Y} (hc : mulL p = mulR p)
    (h₁ : pmul p q = η[Y]) : mulL q = mulR q := by
  calc mulL q = mulL q ≫ mulR (pmul p q) := by rw [h₁, one_mulR, Category.comp_id]
    _ = mulL (pmul p q) ≫ mulR q := by
        rw [← mulR_mulR, ← hc, ← Category.assoc, mulL_mulL]
    _ = mulR q := by rw [h₁, one_mulL, Category.id_comp]

end Points

section Pairs

variable {X : C} [MonObj X]

/-- The pair of two elements. -/
def pair (p q : 𝟙_ C ⟶ X) : 𝟙_ C ⟶ X ⊗ X := (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q)

theorem mulL_pair (p q : 𝟙_ C ⟶ X) : mulL (pair p q) = (mulL p ⊗ₘ mulL q) := by
  have h := tensorμ_natural p q (𝟙 X) (𝟙 X)
  rw [id_tensorHom_id, tensorHom_id] at h
  simp only [mulL, pair, MonObj.tensorObj.mul_def, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h, tensorHom_id, tensorHom_id, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom]
  have e : (λ_ (X ⊗ X)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (X ⊗ X) ≫ tensorμ (𝟙_ C) (𝟙_ C) X X =
      ((λ_ X).inv ⊗ₘ (λ_ X).inv) := by
    rw [← cancel_mono ((λ_ X).hom ⊗ₘ (λ_ X).hom), tensorHom_comp_tensorHom, Iso.inv_hom_id,
      id_tensorHom_id]
    simp only [Category.assoc, leftUnitor_monoidal]
    simp [tensorμ, braiding_tensorUnit_left, braiding_tensorUnit_right]
  rw [← reassoc_of% e]

theorem mulR_pair (p q : 𝟙_ C ⟶ X) : mulR (pair p q) = (mulR p ⊗ₘ mulR q) := by
  have h := tensorμ_natural (𝟙 X) (𝟙 X) p q
  rw [id_tensorHom_id, id_tensorHom] at h
  simp only [mulR, pair, MonObj.tensorObj.mul_def, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [reassoc_of% h, id_tensorHom, id_tensorHom, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom]
  have e : (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ (λ_ (𝟙_ C)).inv ≫ tensorμ X X (𝟙_ C) (𝟙_ C) =
      ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) := by
    rw [← cancel_mono ((ρ_ X).hom ⊗ₘ (ρ_ X).hom), tensorHom_comp_tensorHom, Iso.inv_hom_id,
      id_tensorHom_id]
    simp only [Category.assoc, rightUnitor_monoidal]
    simp [tensorμ, braiding_tensorUnit_left, braiding_tensorUnit_right]
  rw [← reassoc_of% e]

end Pairs

section Monodromy

variable {X : C} [MonObj X]

omit [BraidedCategory C] in
theorem monodromy_comp (p q : 𝟙_ C ⟶ X ⊗ X) :
    monodromy p ≫ monodromy q = monodromy (p ≫ monodromy q) := by
  rw [show monodromy p = insertCopairing p ≫ (μ[X] ⊗ₘ μ[X]) from rfl, Category.assoc,
    mul_monodromy]
  simp only [monodromy, insertCopairing]
  monoidal

omit [BraidedCategory C] in
theorem monodromy_one : monodromy (pair η[X] η[X]) = 𝟙 (X ⊗ X) := by
  calc _ = 𝟙 _ ⊗≫ ((X ◁ η[X] ≫ μ[X]) ⊗ₘ (η[X] ▷ X ≫ μ[X])) := by
        simp only [monodromy, insertCopairing, pair, tensorHom_def η[X] η[X],
          tensorHom_def (X ◁ η[X] ≫ μ[X]), tensorHom_def μ[X]]
        calc _ = 𝟙 _ ⊗≫ X ◁ η[X] ▷ (𝟙_ C ⊗ X) ⊗≫
              ((X ⊗ X) ◁ (η[X] ▷ X) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [MonObj.mul_one, MonObj.one_mul]; monoidal

omit [BraidedCategory C] in
theorem one_monodromy (q : 𝟙_ C ⟶ X ⊗ X) : pair η[X] η[X] ≫ monodromy q = q := by
  calc _ = 𝟙 _ ⊗≫ q ⊗≫ ((η[X] ▷ X ≫ μ[X]) ⊗ₘ (X ◁ η[X] ≫ μ[X])) := by
        simp only [monodromy, pair]
        rw [Category.assoc, reassoc_of% (tensorHom_insertCopairing η[X] η[X] q)]
        rw [← tensorHom_comp_tensorHom]
        simp only [tensorHom_def]
        monoidal
    _ = _ := by rw [MonObj.mul_one, MonObj.one_mul]; monoidal

end Monodromy

section Hopf

variable {X : C} [HopfObj X]

theorem comul_pmul (p q : 𝟙_ C ⟶ X) :
    pmul p q ≫ Δ[X] = pmul (p ≫ Δ[X]) (q ≫ Δ[X]) := by
  simp only [pmul, MonObj.tensorObj.mul_def, Category.assoc, BimonObj.mul_comul]
  rw [tensorHom_comp_tensorHom_assoc]

theorem pmul_counit (p q : 𝟙_ C ⟶ X) (hq : q ≫ ε[X] = 𝟙 _) :
    pmul p q ≫ ε[X] = p ≫ ε[X] := by
  simp only [pmul, Category.assoc, Bimon.mul_counit]
  rw [tensorHom_comp_tensorHom_assoc, hq, tensorHom_id, unitors_equal, rightUnitor_naturality,
    unitors_inv_equal, Iso.inv_hom_id_assoc]

theorem mulL_counit (p : 𝟙_ C ⟶ X) (hp : p ≫ ε[X] = 𝟙 _) : mulL p ≫ ε[X] = ε[X] := by
  simp only [mulL, Category.assoc, Bimon.mul_counit]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hp, Category.id_comp, id_tensorHom]
  simp

theorem mulL_antipode (p : 𝟙_ C ⟶ X) :
    mulL p ≫ 𝒮[X] = 𝒮[X] ≫ mulR (p ≫ 𝒮[X]) := by
  simp only [mulL, mulR, Category.assoc, HopfObj.mul_antipode]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    BraidedCategory.braiding_naturality_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, tensorHom_def', Category.assoc]
  simp [braiding_tensorUnit_left]

/-- Slide: the antipode turns a product of pairs into one pair inside the other. -/
theorem pmul_antipode (p q : 𝟙_ C ⟶ X ⊗ X) :
    pmul p q ≫ X ◁ 𝒮[X] = (p ≫ X ◁ 𝒮[X]) ≫ monodromy (q ≫ X ◁ 𝒮[X]) := by
  have hm : μ[X] ≫ 𝒮[X] = (β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] := by
    rw [HopfObj.mul_antipode, BraidedCategory.braiding_naturality_assoc]
  calc _ = 𝟙 _ ⊗≫ (p ⊗ₘ q) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (μ[X] ⊗ₘ (μ[X] ≫ 𝒮[X])) := by
        simp only [pmul, MonObj.tensorObj.mul_def, tensorμ, tensorHom_def μ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ p ⊗≫ (X ◁ (X ◁ q ≫ (β_ X (X ⊗ X)).hom)) ⊗≫
        (μ[X] ⊗ₘ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X])) := by
        rw [hm, BraidedCategory.braiding_tensor_right_hom, tensorHom_def p q,
          tensorHom_def μ[X], tensorHom_def μ[X]]
        calc _ = 𝟙 _ ⊗≫ p ⊗≫ (X ⊗ X) ◁ q ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ (β_ X X).hom) ⊗≫
                X ◁ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_naturality_right]
        simp only [monodromy, insertCopairing, braiding_tensorUnit_right, Category.assoc]
        symm
        calc _ = 𝟙 _ ⊗≫ p ⊗≫ (X ◁ 𝒮[X] ≫ ((ρ_ X).inv ≫ X ◁ (q ≫ X ◁ 𝒮[X]) ≫
              (α_ X X X).inv) ▷ X) ⊗≫ (μ[X] ⊗ₘ μ[X]) := by monoidal
          _ = 𝟙 _ ⊗≫ p ⊗≫ X ◁ q ▷ X ⊗≫
              ((X ⊗ X) ◁ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by
            rw [whisker_exchange, tensorHom_def μ[X], tensorHom_def 𝒮[X]]
            monoidal
          _ = _ := by
            rw [whisker_exchange, tensorHom_def μ[X]]
            monoidal

variable {w : 𝟙_ C ⟶ X ⊗ X} {v v' : 𝟙_ C ⟶ X}

/-- The counit of the inverse element is one. -/
theorem inverse_counit (h₂ : pmul v' v = η[X]) (he : v ≫ ε[X] = 𝟙 _) : v' ≫ ε[X] = 𝟙 _ := by
  rw [← pmul_counit v' v he, h₂, BimonObj.one_counit]

/-- The antipode fixes the inverse element. -/
theorem inverse_antipode (h₁ : pmul v v' = η[X]) (hs : v ≫ 𝒮[X] = v) :
    v' ≫ 𝒮[X] = v' := by
  have h : pmul (v' ≫ 𝒮[X]) v = η[X] := by
    have e := congrArg (· ≫ 𝒮[X]) (comp_mulL v v')
    rw [Category.assoc, mulL_antipode, hs, h₁, HopfObj.one_antipode, ← Category.assoc,
      comp_mulR] at e
    exact e
  calc v' ≫ 𝒮[X] = pmul (v' ≫ 𝒮[X]) (pmul v v') := by rw [h₁, pmul_one]
    _ = v' := by rw [← pmul_assoc, h, one_pmul]

variable (hc : mulL v = mulR v) (h₁ : pmul v v' = η[X]) (h₂ : pmul v' v = η[X])
  (he : v ≫ ε[X] = 𝟙 _) (hs : v ≫ 𝒮[X] = v)
  (h5 : w = v ≫ Δ[X] ≫ (mulL v' ⊗ₘ mulR v'))
  (h6 : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))

include hc h₁ h₂ he h5 in
/-- The counit on the right leg gives the unit. -/
theorem counit_right : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X] := by
  rw [h5, ← central_inverse hc h₁]
  simp only [Category.assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    mulL_counit v' (inverse_counit h₂ he), tensorHom_def', Category.assoc,
    ComonObj.comul_counit_assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc, comp_mulL, h₂]

include hc h₁ h₂ he h5 in
/-- The counit on the left leg gives the unit. -/
theorem counit_left : w ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X] := by
  rw [h5, ← central_inverse hc h₁]
  simp only [Category.assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    mulL_counit v' (inverse_counit h₂ he), tensorHom_def, Category.assoc,
    ComonObj.counit_comul_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc, comp_mulL, h₂]

include hc h₁ hs h5 in
/-- Reversal with the antipode on both legs fixes the pair. -/
theorem reversal : w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = w := by
  have hc' := central_inverse hc h₁
  have hS : mulL v' ≫ 𝒮[X] = 𝒮[X] ≫ mulL v' := by
    rw [mulL_antipode, inverse_antipode h₁ hs, hc']
  rw [h5, ← hc']
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hS]
  rw [← tensorHom_comp_tensorHom, Category.assoc, BraidedCategory.braiding_naturality,
    BraidedCategory.braiding_naturality_assoc, ← reassoc_of% (HopfObj.antipode_comul X),
    reassoc_of% hs]

include hc h₁ hs h5 h6 in
/-- The law of the left leg. -/
theorem comul_left : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
    w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
      (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X] :=
  comul_left_of_reversal w h6 (reversal hc h₁ hs h5)

include hc h₁ h₂ he hs h5 h6 in
/-- The inverse element gives the same pair by the formula with the antipode on the right leg. -/
theorem eq_antipode_form : v' ≫ Δ[X] ≫ X ◁ 𝒮[X] ≫ (mulL v ⊗ₘ mulR v) = w := by
  have hc' := central_inverse hc h₁
  have hS : mulR v ≫ 𝒮[X] = 𝒮[X] ≫ mulR v := by rw [← hc, mulL_antipode, hs, hc]
  let W := v' ≫ Δ[X] ≫ mulL (pair v v)
  have hσ : W ≫ X ◁ 𝒮[X] = v' ≫ Δ[X] ≫ X ◁ 𝒮[X] ≫ (mulL v ⊗ₘ mulR v) := by
    simp only [W, mulL_pair, Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, hc, hS]
  have hp : mulL (pair v v) = mulR (pair v v) := by rw [mulL_pair, mulR_pair, hc]
  have hpp : pmul (pair v' v') (pair v v) = pair η[X] η[X] := by
    rw [← comp_mulR, mulR_pair, pair, Category.assoc, tensorHom_comp_tensorHom, comp_mulR, h₂]
    rfl
  have hw : w = pmul (pair v' v') (v ≫ Δ[X]) := by
    rw [h5, ← comp_mulL, mulL_pair, ← hc', Category.assoc]
  have hunit : (pair η[X] η[X]) = η[X ⊗ X] := by simp [pair, MonObj.tensorObj.one_def]
  have hwW : pmul w W = pair η[X] η[X] := by
    have hW : W = pmul (v' ≫ Δ[X]) (pair v v) := by
      simp only [W]
      rw [hp, ← Category.assoc, comp_mulR]
    rw [hw, hW, pmul_assoc, ← pmul_assoc (v ≫ Δ[X]), ← comul_pmul, h₁, Bimon.one_comul,
      ← pair, hunit, one_pmul, hpp, hunit]
  have hright : (w ≫ X ◁ 𝒮[X]) ≫ monodromy (W ≫ X ◁ 𝒮[X]) = pair η[X] η[X] := by
    rw [← pmul_antipode, hwW, pair, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, HopfObj.one_antipode]
  have hleft : w ≫ monodromy (w ≫ X ◁ 𝒮[X]) = pair η[X] η[X] := by
    have h := congrArg (· ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X])) h6
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
    rw [HopfObj.antipode_left, MonoidalCategory.whiskerLeft_comp] at h
    calc _ = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X) ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X]) := by
          simp only [monodromy, insertCopairing, tensorHom_def μ[X]]
          calc _ = w ≫ 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫
                ((X ⊗ X) ◁ (𝒮[X] ▷ X) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by monoidal
            _ = _ := by rw [whisker_exchange]; monoidal
      _ = w ≫ X ◁ ε[X] ≫ X ◁ η[X] := h.symm
      _ = (w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ η[X] := by simp
      _ = _ := by
          rw [counit_right hc h₁ h₂ he h5, pair, tensorHom_def]
          monoidal
  rw [← hσ]
  calc W ≫ X ◁ 𝒮[X] = pair η[X] η[X] ≫ monodromy (W ≫ X ◁ 𝒮[X]) := (one_monodromy _).symm
    _ = (w ≫ monodromy (w ≫ X ◁ 𝒮[X])) ≫ monodromy (W ≫ X ◁ 𝒮[X]) := by rw [hleft]
    _ = w ≫ monodromy (pair η[X] η[X]) := by rw [Category.assoc, monodromy_comp, hright]
    _ = w := by rw [monodromy_one, Category.comp_id]

end Hopf

end CategoryTheory.RibbonCopairing

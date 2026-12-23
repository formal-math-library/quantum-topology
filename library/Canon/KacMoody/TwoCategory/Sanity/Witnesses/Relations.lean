/-
Consequences of the relations between dots, crossings, cups and caps, for the tests of the two
2-categories.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.KLR.FlipVertical
import Canon.Lemmas.KacMoody.CalcInv
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

namespace KacMoody.Sanity

universe u v w w'

open CategoryTheory PresentedBicategory Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Core

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- A common relation holds in every 2-category whose relations contain the common ones. -/
theorem coreRel_mem_ideal {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X Ex)} (hρ : ρ ∈ coreRel k α Q lam x y) :
    ρ ∈ ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam x y :=
  mem_ideal_of_mem (hR _ _ _ hρ) (coreRel_subset_cells Q lam x y hρ)

/-- First triangle identity in a 2-category whose relations contain the common ones. -/
theorem left_triangle {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam : X) :
    leftZigzag (Presented.unit i lam) (Presented.counit i lam) =
      (λ_ (Presented.E i lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg
          regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (lam + α i))).hom ≫ (ρ_ _).inv
            := by
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
  simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, associator_hom_eq_cell,
    leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, cell_eq_cell_iff]
  have h := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i)]) (y := [(1, i)])
    (ρ := gen k α lam [(1, i)] (Gen.unit i) [] * gen k α lam [] (Gen.counit i) [(1, i)] - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))
  simpa [gen, wordAct, Presented.E] using h

/-- Second triangle identity in a 2-category whose relations contain the common ones. -/
theorem right_triangle {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam : X) :
    rightZigzag (Presented.unit i lam) (Presented.counit i lam) =
      (ρ_ (Presented.F i lam : (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk lam)).hom ≫ (λ_ _).inv := by
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom]
  simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, associator_inv_eq_cell,
    leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, cell_eq_cell_iff]
  have h := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam + α i) (x := [(-1, i)]) (y := [(-1, i)])
    (ρ := gen k α (lam + α i) [] (Gen.unit i) [(-1, i)] *
      gen k α (lam + α i) [(-1, i)] (Gen.counit i) [] - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl, rfl⟩))))))))
  simpa [gen, wordAct, Presented.F] using h

/-- A dot on the strand `E_i` slides through a crossing with a strand `E_j` of another
colour. -/
theorem dot_comp_cross {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i j : I) (hij : i ≠ j) (lam : X) :
    (Presented.E j lam ◁ Presented.dot i (lam + α j)) ≫ Presented.cross i j lam =
      (Presented.cross i j lam : (_ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) ≫
        ((Presented.dot i lam ▷ Presented.E j (lam + α i)) ▷ eqToHom _) := by
  simp only [Presented.dot_eq_cell, Presented.cross_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, cell_eq_cell_iff]
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, j)]) (y := [(1, j), (1, i)])
    (ρ := gen k α lam [] (Gen.dot i) [(1, j)] * gen k α lam [] (Gen.cross i j) [] -
      gen k α lam [] (Gen.cross i j) [] * gen k α lam [(1, j)] (Gen.dot i) [])
    (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))
  simpa [gen, wordAct, Presented.E] using hmem

/-- A dot on the strand `E_j` slides through a crossing with a strand `E_i` of another colour
that passes over it from the left: the other strand of `dot_comp_cross`. -/
theorem dot_comp_cross' {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i j : I) (hij : i ≠ j) (lam : X) :
    (Presented.dot j lam ▷ Presented.E i (lam + α j)) ≫ Presented.cross i j lam =
      (Presented.cross i j lam : (_ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) ≫
        ((Presented.E i lam ◁ Presented.dot j (lam + α i)) ▷ eqToHom _) := by
  simp only [Presented.dot_eq_cell, Presented.cross_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, cell_eq_cell_iff]
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, j)]) (y := [(1, j), (1, i)])
    (ρ := gen k α lam [(1, i)] (Gen.dot j) [] * gen k α lam [] (Gen.cross i j) [] -
      gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.dot j) [(1, i)])
    (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))
  simpa [gen, wordAct, Presented.E] using hmem

/-- The nil Hecke relation: for two strands of the same colour `i`, a dot on the left strand
before the crossing minus a dot on the right strand after the crossing is the identity (read
through the right unitor, which removes the identity 1-morphism at the end of the target of the
crossing). -/
theorem dot_comp_cross_self {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam : X) :
    ((Presented.E i lam ◁ Presented.dot i (lam + α i)) ≫ Presented.cross i i lam -
      (Presented.cross i i lam : (_ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) ≫
        ((Presented.dot i lam ▷ Presented.E i (lam + α i)) ▷ eqToHom _)) ≫ (ρ_ _).hom = 𝟙 _ := by
  simp only [Presented.dot_eq_cell, Presented.cross_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, rightUnitor_hom_eq_cell, id_eq_cell]
  erw [← cell_sub, cell_comp_cell, cell_eq_cell_iff]
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, i)]) (y := [(1, i), (1, i)])
    (ρ := gen k α lam [] (Gen.dot i) [(1, i)] * gen k α lam [] (Gen.cross i i) [] -
      gen k α lam [] (Gen.cross i i) [] * gen k α lam [(1, i)] (Gen.dot i) [] - 1)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
  simpa [gen, wordAct, Presented.E] using hmem

/-- The nil Hecke relation: for two strands of the same colour `i`, a dot on the right strand
before the crossing minus a dot on the left strand after the crossing is minus the identity. -/
theorem dot_comp_cross_self' {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam : X) :
    ((Presented.dot i lam ▷ Presented.E i (lam + α i)) ≫ Presented.cross i i lam -
      (Presented.cross i i lam : (_ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) ≫
        ((Presented.E i lam ◁ Presented.dot i (lam + α i)) ▷ eqToHom _)) ≫ (ρ_ _).hom = -𝟙 _ := by
  simp only [Presented.dot_eq_cell, Presented.cross_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, rightUnitor_hom_eq_cell, id_eq_cell, eq_neg_iff_add_eq_zero]
  erw [← cell_sub, cell_comp_cell, ← cell_add, cell_eq_zero_iff]
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, i)]) (y := [(1, i), (1, i)])
    (ρ := gen k α lam [(1, i)] (Gen.dot i) [] * gen k α lam [] (Gen.cross i i) [] -
      gen k α lam [] (Gen.cross i i) [] * gen k α lam [] (Gen.dot i) [(1, i)] + 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
  simpa [gen, wordAct, Presented.E] using hmem

/-- The square of a crossing of two strands of the same colour `i` is zero when `Q i i = 0`. -/
theorem cross_comp_cross_self {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (hQ : Q i i = 0) (lam : X) :
    (Presented.cross i i lam : (_ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
        (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) ≫ (ρ_ _).hom ≫ Presented.cross i i lam =
      0 := by
  simp only [Presented.cross_eq_cell, rightUnitor_hom_eq_cell]
  erw [cell_comp_cell, cell_eq_zero_iff]
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, i)]) (y := [(1, i), (1, i)])
    (Or.inl ⟨i, i, rfl, rfl, rfl⟩)
  simpa [gen, wordAct, Presented.E, hQ, KLRAlgebra.evalTwo] using hmem

/-- The dot on the strand `E_i` and the dot on the strand `E_j` of `E_i E_j 1_λ` commute. -/
theorem commute_dot_dot (i j : I) (lam : X) :
    Commute (End.of (Presented.E j lam ◁ Presented.dot i (lam + α j) :
      (Presented.E j lam ≫ Presented.E i (lam + α j) : (PresentedBicategory.mk lam :
          PresentedBicategory k
        (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _))
      (End.of (Presented.dot j lam ▷ Presented.E i (lam + α j))) :=
  (whisker_exchange (Presented.dot j lam) (Presented.dot i (lam + α j))).symm

/-- The quadratic relation, (1) of Rouquier with `s = j`, `t = i`: the crossing `τ_ij` followed
by the crossing `τ_ji` is the polynomial `Q j i` in the dot on the strand `E_j` (first variable)
and the dot on the strand `E_i` (second variable), as an endomorphism of `E_i E_j 1_λ`. The
product in the ring of endomorphisms is that of two commuting elements. -/
theorem cross_comp_cross {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i j : I) (lam : X) :
    (Presented.cross i j lam : (_ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
        (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) ≫
        (Presented.cross j i lam ▷ eqToHom _) ≫
        eqToHom (show ((Presented.E j lam ≫ Presented.E i (lam + α j)) ≫ eqToHom _) ≫ eqToHom _ =
          Presented.E j lam ≫ Presented.E i (lam + α j) from Subtype.ext (by simp)) =
      ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        (End.of (Presented.dot j lam ▷ Presented.E i (lam + α j)) ^ m 0 *
          End.of (Presented.E j lam ◁ Presented.dot i (lam + α j)) ^ m 1) := by
  have hc := commute_dot_dot (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    i j lam
  simp only [(hc.symm.pow_pow _ _).eq, End.mul_def]
  simp only [Presented.dot_eq_cell, Presented.cross_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_pow, cell_comp_cell, eqToHom_eq_cell]
  rw [sum_smul_cell, cell_eq_cell_iff]
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, j)]) (y := [(1, i), (1, j)])
    (ρ := gen k α lam [] (Gen.cross i j) [] * gen k α lam [] (Gen.cross j i) [] -
      KLRAlgebra.evalTwo (Q j i) 1 (gen k α lam [(1, i)] (Gen.dot j) [])
        (gen k α lam [] (Gen.dot i) [(1, j)]))
    (Or.inl ⟨i, j, rfl, rfl, rfl⟩)
  simpa [gen, wordAct, Presented.E, KLRAlgebra.evalTwo] using hmem

/-- The quadratic relation for a matrix with `Q_ij(u, v) = Q_ji(v, u)`, as the sources take it:
the crossing `τ_ij` followed by the crossing `τ_ji` is also the polynomial `Q i j` in the dot on
the strand `E_i` (first variable) and the dot on the strand `E_j` (second variable). -/
theorem cross_comp_cross_of_symm {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
    (hQ : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (i j : I)
    (lam : X) :
    (Presented.cross i j lam : (_ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
        (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) ≫
        (Presented.cross j i lam ▷ eqToHom _) ≫
        eqToHom (show ((Presented.E j lam ≫ Presented.E i (lam + α j)) ≫ eqToHom _) ≫ eqToHom _ =
          Presented.E j lam ≫ Presented.E i (lam + α j) from Subtype.ext (by simp)) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        (End.of (Presented.E j lam ◁ Presented.dot i (lam + α j)) ^ m 0 *
          End.of (Presented.dot j lam ▷ Presented.E i (lam + α j)) ^ m 1) := by
  have hc := commute_dot_dot (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    i j lam
  have e := KLRAlgebra.evalTwo_rename_swap (Q j i) 1 hc
  rw [← hQ i j] at e
  simp only [KLRAlgebra.evalTwo, one_mul] at e
  rw [cross_comp_cross hR]
  exact e.symm

/-- The 1-morphism `E_i E_j E_l 1_λ`: `E_l 1_λ` followed by `E_j` and then by `E_i`, brought to
the weight `μ = λ + α_l + α_j + α_i` by the identity 1-morphism of this equality. The target is
named, so that the six orders of three strands over `λ` are parallel 1-morphisms. -/
abbrev threeStrands (regEx : Ex → X) (domEx codEx : Ex → List (Letter I))
    (R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex)))
    (i j l : I) (lam mu : X) (hw : lam + α l + α j + α i = mu) :
    (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
  Presented.E l lam ≫ Presented.E j (lam + α l) ≫ Presented.E i (lam + α l + α j) ≫
    eqToHom (congrArg PresentedBicategory.mk hw)

/-- A 2-morphism `τ` from `E_i E_j 1_{λ + α_l}` to `E_j E_i 1_{λ + α_l}`, such as the crossing
`τ_ij`, placed on the first two strands of `E_i E_j E_l 1_λ`, the strand `E_l` standing on its
right: the 2-morphism `τ E_l` from `E_i E_j E_l 1_λ` to `E_j E_i E_l 1_λ`. -/
noncomputable def onFstSnd {i j l : I} {lam mu : X}
    (τ : (Presented.E j (lam + α l) ≫ Presented.E i (lam + α l + α j) :
        (PresentedBicategory.mk (lam + α l) : PresentedBicategory k (act α) (Gen.reg regEx)
          (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶
      (Presented.E i (lam + α l) ≫ Presented.E j (lam + α l + α i)) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm (lam + α l) (α i) (α j))))
    (hw : lam + α l + α j + α i = mu) :
    threeStrands regEx domEx codEx R i j l lam mu hw ⟶
      threeStrands regEx domEx codEx R j i l lam mu
        ((add_right_comm (lam + α l) (α i) (α j)).trans hw) :=
  eqToHom (by exact Subtype.ext (by simp)) ≫
    (Presented.E l lam ◁ (τ ▷ eqToHom (congrArg PresentedBicategory.mk hw))) ≫
    eqToHom (by exact Subtype.ext (by simp [Presented.E]))

/-- A 2-morphism `τ` from `E_j E_l 1_λ` to `E_l E_j 1_λ`, such as the crossing `τ_jl`, placed on
the last two strands of `E_i E_j E_l 1_λ`, the strand `E_i` standing on its left: the
2-morphism `E_i τ` from `E_i E_j E_l 1_λ` to `E_i E_l E_j 1_λ`. -/
noncomputable def onSndThd {i j l : I} {lam mu : X}
    (τ : (Presented.E l lam ≫ Presented.E j (lam + α l) :
        (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
          (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶
      (Presented.E j lam ≫ Presented.E l (lam + α j)) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α j) (α l))))
    (hw : lam + α l + α j + α i = mu) :
    threeStrands regEx domEx codEx R i j l lam mu hw ⟶
      threeStrands regEx domEx codEx R i l j lam mu
        ((congrArg (· + α i) (add_right_comm lam (α j) (α l))).trans hw) :=
  eqToHom (by exact Subtype.ext (by simp)) ≫
    (τ ▷ (Presented.E i (lam + α l + α j) ≫ eqToHom (congrArg PresentedBicategory.mk hw))) ≫
    eqToHom (by exact Subtype.ext (by simp [Presented.E]))

/-- A 2-endomorphism `x` of `E_i 1_{λ + α_l + α_j}`, such as the dot, placed on the first strand
of `E_i E_j E_l 1_λ`: the 2-endomorphism `x E_j E_l`. -/
noncomputable def onFst {i j l : I} {lam mu : X}
    (x : (Presented.E i (lam + α l + α j) : (PresentedBicategory.mk (lam + α l + α j) :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶
      Presented.E i (lam + α l + α j))
    (hw : lam + α l + α j + α i = mu) :
    threeStrands regEx domEx codEx R i j l lam mu hw ⟶
      threeStrands regEx domEx codEx R i j l lam mu hw :=
  Presented.E l lam ◁ (Presented.E j (lam + α l) ◁
    (x ▷ eqToHom (congrArg PresentedBicategory.mk hw)))

/-- A 2-endomorphism `x` of `E_j 1_{λ + α_l}`, such as the dot, placed on the second strand of
`E_i E_j E_l 1_λ`: the 2-endomorphism `E_i x E_l`. -/
noncomputable def onSnd {i j l : I} {lam mu : X}
    (x : (Presented.E j (lam + α l) : (PresentedBicategory.mk (lam + α l) :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶
      Presented.E j (lam + α l))
    (hw : lam + α l + α j + α i = mu) :
    threeStrands regEx domEx codEx R i j l lam mu hw ⟶
      threeStrands regEx domEx codEx R i j l lam mu hw :=
  Presented.E l lam ◁ (x ▷ (Presented.E i (lam + α l + α j) ≫
    eqToHom (congrArg PresentedBicategory.mk hw)))

/-- A 2-endomorphism `x` of `E_l 1_λ`, such as the dot, placed on the third strand of
`E_i E_j E_l 1_λ`: the 2-endomorphism `E_i E_j x`. -/
noncomputable def onThd {i j l : I} {lam mu : X}
    (x : (Presented.E l lam : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶
      Presented.E l lam)
    (hw : lam + α l + α j + α i = mu) :
    threeStrands regEx domEx codEx R i j l lam mu hw ⟶
      threeStrands regEx domEx codEx R i j l lam mu hw :=
  x ▷ (Presented.E j (lam + α l) ≫ Presented.E i (lam + α l + α j) ≫
    eqToHom (congrArg PresentedBicategory.mk hw))

/-- The braid relation (2) when `i ≠ l`, in a 2-category whose relations contain the common
ones: the two ways of crossing the three strands of `E_i E_j E_l 1_λ` agree,
`τ_ij E_l ; E_j τ_il ; τ_jl E_i = E_i τ_jl ; τ_il E_j ; E_l τ_ij` as 2-morphisms to
`E_l E_j E_i 1_λ`. -/
theorem cross_braid {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i j l : I) (hil : i ≠ l) (lam mu : X)
    (hw : lam + α l + α j + α i = mu) :
    onFstSnd (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
          (Presented.cross i j (lam + α l)) hw ≫
        onSndThd (Presented.cross i l lam) _ ≫ onFstSnd (Presented.cross j l (lam + α i)) _ =
      onSndThd (Presented.cross j l lam) hw ≫ onFstSnd (Presented.cross i l (lam + α j)) _ ≫
        onSndThd (Presented.cross i j lam) _ := by
  simp only [onFstSnd, onSndThd, Presented.cross_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, eqToHom_eq_cell]
  refine cell_eq_cell_iff.2 ?_
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, j), (1, l)]) (y := [(1, l), (1, j), (1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩))))))
  simpa [gen, wordAct, Presented.E, mul_assoc] using hmem

/-- The braid relation (2) on `E_i E_j E_i 1_λ`, in a 2-category whose relations contain the
common ones: the two ways of crossing the three strands differ by
`(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)`, to which the monomial `c u^p v^q` of `Q i j`
contributes `c` times the sum over `a < p` of `x₁^a ; x₃^(p - 1 - a) ; x₂^q`. Here `x₁`, `x₂`,
`x₃` are the dots on the first, second and third strand. -/
theorem cross_braid_sub {Q : I → I → MvPolynomial (Fin 2) k}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i j : I) (lam mu : X)
    (hw : lam + α i + α j + α i = mu) :
    onFstSnd (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
          (Presented.cross i j (lam + α i)) hw ≫
        onSndThd (Presented.cross i i lam) _ ≫ onFstSnd (Presented.cross j i (lam + α i)) _ -
      onSndThd (Presented.cross j i lam) hw ≫ onFstSnd (Presented.cross i i (lam + α j)) _ ≫
        onSndThd (Presented.cross i j lam) _ =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ a ∈ Finset.range (m 0),
        (End.of (onFst (Presented.dot i (lam + α i + α j)) hw) ^ a) ≫
          (End.of (onThd (Presented.dot i lam) hw) ^ (m 0 - 1 - a)) ≫
            (End.of (onSnd (Presented.dot j (lam + α i)) hw) ^ m 1) := by
  have hmem := coreRel_mem_ideal (regEx := regEx) (domEx := domEx) (codEx := codEx) hR
    (lam := lam) (x := [(1, i), (1, j), (1, i)]) (y := [(1, i), (1, j), (1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))))
  simp only [onFstSnd, onSndThd, onFst, onSnd, onThd, Presented.cross_eq_cell,
    Presented.dot_eq_cell, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, eqToHom_eq_cell,
    cell_pow, ← cell_sub]
  have key : ∀ {ι : Type} (s : Finset ι) {f g : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu}
      (p : ι → PreCell k (Letter I) (Gen I X Ex))
      (hp : ∀ a, p a ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        f.1 g.1),
      ∑ a ∈ s, cell f g (p a) (hp a) =
        cell f g (∑ a ∈ s, p a) (Submodule.sum_mem _ fun a _ => hp a) := fun s f g p hp => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, ← cell_add]
      exact cell_congr (Finset.sum_insert hi).symm
  simp only [key, ← cell_smul]
  refine cell_eq_cell_iff.2 ?_
  simpa [gen, wordAct, Presented.E, KLRAlgebra.divDiff, mul_assoc] using hmem

/-- The sideways crossing `σ_ij` from `E_i F_j 1_{λ + α_j}` to `F_j E_i 1_{λ + α_j}`, in the
language of the bicategory: a unit of colour `j` on the left, then the crossing `τ_ji` in the
middle, then a counit of colour `j` on the right. The identity 1-morphism of the equality
`λ + α_j + α_i = λ + α_i + α_j` in its target comes from the target of the crossing. -/
noncomputable def sideways (i j : I) (lam : X) :
    (Presented.F j lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam + α j) :
        PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (lam + α i)) ⟶
      (Presented.E i (lam + α j) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α j) (α i)))) ≫
        Presented.F j (lam + α i) :=
  (ρ_ _).inv ≫ (_ ◁ Presented.unit j (lam + α i)) ⊗≫
    (Presented.F j lam ◁ Presented.cross j i lam ▷ Presented.F j (lam + α i)) ⊗≫
    (Presented.counit j lam ▷ _) ≫ (λ_ _).hom

/-- The sideways crossing is the class of the diagram `KacMoody.sigma` that enters the
relations. -/
theorem sideways_eq_cell (i j : I) (lam : X) :
    (sideways i j lam : (Presented.F j lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam + α j)
        :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) =
      cell _ _ (sigma k α (lam + α j) i j)
        (by
          have h := sigma_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
            (codEx := codEx) (lam + α j) i j
          simpa [Presented.E, Presented.F] using h) := by
  simp only [sideways, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, id_whiskerRight,
    Category.id_comp, Bicategory.whiskerLeft_comp, Category.assoc]
  simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, Presented.cross_eq_cell,
    associator_hom_eq_cell, associator_inv_eq_cell, leftUnitor_hom_eq_cell,
    rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine cell_congr ?_
  simp [sigma, gen, wordAct, act, Presented.E, Presented.F, mul_assoc]

/-- The sideways crossing `σ_ii` from `E_i F_i 1_{λ + α_i}` to `F_i E_i 1_{λ + α_i}`, with its
target written as `E_i 1_{λ + α_i}` followed by `F_i 1_{λ + α_i}`: for equal colours the identity
1-morphism in the target of `sideways` is that of the equality
`λ + α_i + α_i = λ + α_i + α_i`, and the two composites are the same 1-morphism. -/
noncomputable abbrev sidewaysSelf (i : I) (lam : X) :
    (Presented.F i lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam + α i) :
        PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk (lam + α i)) ⟶
      Presented.E i (lam + α i) ≫ Presented.F i (lam + α i) :=
  sideways i i lam

/-- The sideways crossing of equal colours is the class of the diagram `KacMoody.sigma`. -/
theorem sidewaysSelf_eq_cell (i : I) (lam : X) :
    (sidewaysSelf i lam : (Presented.F i lam ≫ Presented.E i lam : (PresentedBicategory.mk
        (lam + α i) :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ _) ⟶ _) =
      cell _ _ (sigma k α (lam + α i) i i)
        (by
          have h := sigma_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
            (codEx := codEx) (lam + α i) i i
          simpa [Presented.E, Presented.F] using h) :=
  sideways_eq_cell i i lam

end Core

section Left

variable {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- A relation of Khovanov and Lauda holds in every 2-category whose relations contain them. -/
theorem extendedRel_mem_ideal (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) {lam : X}
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ extendedRel k α h c lam x y) :
    ρ ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam x y :=
  mem_ideal_of_mem (hR _ _ _ hρ) (extendedRel_subset_cells h c lam x y hρ)

/-- The clockwise bubble without dots in a region `μ = λ + α_i` with `⟨h_i, μ⟩ = 1` is the
scalar `c μ i`, in a 2-category whose relations contain those of Khovanov and Lauda. -/
theorem lunit_comp_counit (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I)
    (lam : X) (hd : h i (lam + α i) = 1) :
    (Presented.lunit i lam ≫ Presented.counit i lam :
      𝟙 (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom)
        (Gen.cod leftCod) R) ⟶ 𝟙 _) = (c (lam + α i) i : k) • 𝟙 _ := by
  have hmem := extendedRel_mem_ideal hR (lam := lam + α i) (x := []) (y := [])
    (ρ := bubbleCW k α (lam + α i) i 0 - algebraMap k _ (c (lam + α i) i : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, 0, by simp [hd], rfl, rfl, rfl⟩))))))
  simp only [Presented.lunit_eq_cell, Presented.counit_eq_cell, id_eq_cell, cell_comp_cell,
    ← cell_smul, cell_eq_cell_iff]
  simpa [bubbleCW, Algebra.algebraMap_eq_smul_one] using hmem

/-- The counterclockwise bubble without dots in a region `λ` with `⟨h_i, λ⟩ = -1` is the
inverse of the scalar `c λ i`, in a 2-category whose relations contain those of Khovanov and
Lauda. -/
theorem unit_comp_lcounit (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I)
    (lam : X) (hd : h i lam = -1) :
    (Presented.unit i lam ≫ Presented.lcounit i lam :
      𝟙 (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom
          leftDom)
        (Gen.cod leftCod) R) ⟶ 𝟙 _) = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 _ := by
  have hmem := extendedRel_mem_ideal hR (lam := lam) (x := []) (y := [])
    (ρ := bubbleCCW k α lam i 0 - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, 0, by simp [hd], rfl, rfl, rfl⟩))))))))
  simp only [Presented.unit_eq_cell, Presented.lcounit_eq_cell, id_eq_cell, cell_comp_cell,
    ← cell_smul, cell_eq_cell_iff]
  simpa [bubbleCCW, Algebra.algebraMap_eq_smul_one] using hmem

/-- First triangle identity of the second duality. -/
theorem left_triangle' (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X) :
    leftZigzag (Presented.lunit i lam) (Presented.lcounit i lam) =
      (λ_ (Presented.F i lam : (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
          (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk lam)).hom ≫ (ρ_ _).inv := by
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
  simp only [Presented.lunit_eq_cell, Presented.lcounit_eq_cell, associator_hom_eq_cell,
    leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, cell_eq_cell_iff]
  have hmem := extendedRel_mem_ideal hR (lam := lam + α i) (x := [(-1, i)]) (y := [(-1, i)])
    (ρ := gen k α (lam + α i) [(-1, i)] (Gen.lunit i) [] *
      gen k α (lam + α i) [] (Gen.lcounit i) [(-1, i)] - 1)
    (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
  simpa [gen, wordAct, Presented.F] using hmem

/-- Second triangle identity of the second duality. -/
theorem right_triangle' (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I)
    (lam : X) :
    rightZigzag (Presented.lunit i lam) (Presented.lcounit i lam) =
      (ρ_ (Presented.E i lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg
          leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk (lam + α i))).hom ≫ (λ_
            _).inv := by
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom]
  simp only [Presented.lunit_eq_cell, Presented.lcounit_eq_cell, associator_inv_eq_cell,
    leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, whiskerLeft_cell, cell_whiskerRight,
    cell_comp_cell, cell_eq_cell_iff]
  have hmem := extendedRel_mem_ideal hR (lam := lam) (x := [(1, i)]) (y := [(1, i)])
    (ρ := gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1)
    (Or.inl ⟨i, rfl, rfl, rfl⟩)
  simpa [gen, wordAct, Presented.E] using hmem

/-- In a 2-category whose relations contain those of Khovanov and Lauda, the sideways crossing
`σ_ij` of two different colours is invertible (its inverse is the class of `σ'_ij`). -/
theorem isIso_sideways_of_extendedRel (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y)
    (i j : I) (hij : i ≠ j) (lam : X) :
    IsIso (sideways i j lam : (Presented.F j lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam
        + α j) :
      PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶
        _) ⟶ _) := by
  refine ⟨cell _ _ (sigma' k α (lam + α j) i j) (by
    have h1 := sigma'_mem_cells (k := k) (α := α) (lam + α j) i j
    simpa [Presented.E, Presented.F] using h1), ?_, ?_⟩
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have h1 := extendedRel_mem_ideal hR (lam := lam + α j) (x := [(1, i), (-1, j)])
      (y := [(1, i), (-1, j)]) (ρ := sigma k α (lam + α j) i j * sigma' k α (lam + α j) i j - 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))
    simpa [Presented.E, Presented.F] using h1
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have h1 := extendedRel_mem_ideal hR (lam := lam + α j) (x := [(-1, j), (1, i)])
      (y := [(-1, j), (1, i)]) (ρ := sigma' k α (lam + α j) i j * sigma k α (lam + α j) i j - 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))))
    simpa [Presented.E, Presented.F] using h1

/-- In a 2-category whose relations contain those of Khovanov and Lauda, the sideways crossing
`σ_ii` at a weight `μ` with `⟨h_i, μ⟩ = 0` is invertible (its inverse is minus the class of
`σ'_ii`). -/
theorem isIso_sideways_self_of_extendedRel (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y)
    (i : I) (lam : X) (hd : h i (lam + α i) = 0) :
    IsIso (sideways i i lam : (Presented.F i lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam
        + α i) :
      PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶
        _) ⟶ _) := by
  refine ⟨cell _ _ (-sigma' k α (lam + α i) i i) (by
    have h1 := neg_mem (sigma'_mem_cells (k := k) (α := α) (lam + α i) i i)
    simpa [Presented.E, Presented.F] using h1), ?_, ?_⟩
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have h1 := extendedRel_mem_ideal hR (lam := lam + α i) (x := [(1, i), (-1, i)])
      (y := [(1, i), (-1, i)]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))))
    simp only [hd, Int.toNat_zero, Finset.range_zero, Finset.sum_empty, sub_zero] at h1
    have h2 : sigma k α (lam + α i) i i * -sigma' k α (lam + α i) i i - 1 =
        -(1 + sigma k α (lam + α i) i i * sigma' k α (lam + α i) i i) := by
      rw [mul_neg]; abel
    have h3 := neg_mem h1
    rw [← h2] at h3
    simpa [Presented.E, Presented.F] using h3
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have h1 := extendedRel_mem_ideal hR (lam := lam + α i) (x := [(-1, i), (1, i)])
      (y := [(-1, i), (1, i)]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩))))))))))))))
    simp only [hd, neg_zero, Int.toNat_zero, Finset.range_zero, Finset.sum_empty, sub_zero] at h1
    have h2 : -sigma' k α (lam + α i) i i * sigma k α (lam + α i) i i - 1 =
        -(1 + sigma' k α (lam + α i) i i * sigma k α (lam + α i) i i) := by
      rw [neg_mul]; abel
    have h3 := neg_mem h1
    rw [← h2] at h3
    simpa [Presented.E, Presented.F] using h3

/-- In a 2-category whose relations contain those of Khovanov and Lauda, at a weight `μ` with
`⟨h_i, μ⟩ = 1` the identity of `E_i F_i 1_μ` is the sum of `σ_ii ; ψ` and of the counit `ε`
followed by the unit `η'` of the second duality and divided by the bubble parameter, for a
left inverse `ψ` of `σ_ii` (minus the class of `σ'_ii`). -/
theorem exists_sideways_decomposition_of_extendedRel
    (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X)
    (hd : h i (lam + α i) = 1) :
    ∃ ψ : ((Presented.E i (lam + α i) ≫
          eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α i)))) ≫
          Presented.F i (lam + α i) : (PresentedBicategory.mk (lam + α i) : PresentedBicategory k
              (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk (lam + α
            i)) ⟶
        Presented.F i lam ≫ Presented.E i lam,
      sideways i i lam ≫ ψ + (((c (lam + α i) i)⁻¹ : kˣ) : k) •
          (Presented.counit i lam ≫ Presented.lunit i lam) = 𝟙 _ ∧
        ψ ≫ sideways i i lam = 𝟙 _ := by
  refine ⟨cell _ _ (-sigma' k α (lam + α i) i i) (by
    have h1 := neg_mem (sigma'_mem_cells (k := k) (α := α) (lam + α i) i i)
    simpa [Presented.E, Presented.F] using h1), ?_, ?_⟩
  · rw [sideways_eq_cell, Presented.counit_eq_cell, Presented.lunit_eq_cell, cell_comp_cell,
      cell_comp_cell, ← cell_smul, ← cell_add, id_eq_cell, cell_eq_cell_iff]
    have h1 := extendedRel_mem_ideal hR (lam := lam + α i) (x := [(1, i), (-1, i)])
      (y := [(1, i), (-1, i)]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))))
    have hb : ccwBubble k α h c (lam + α i) i 0 =
        algebraMap k _ (((c (lam + α i) i)⁻¹ : kˣ) : k) := by
      simp [ccwBubble, invSeries, hd]
    simp only [hd, Int.toNat_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.sub_self, pow_zero, one_mul, mul_one, hb] at h1
    have h2 : sigma k α (lam + α i) i i * -sigma' k α (lam + α i) i i +
        (((c (lam + α i) i)⁻¹ : kˣ) : k) • (gen k α (lam + α i) [] (Gen.counit i) [] *
          gen k α (lam + α i) [] (Gen.lunit i) []) - 1 =
        -(1 + sigma k α (lam + α i) i i * sigma' k α (lam + α i) i i -
          gen k α (lam + α i) [] (Gen.counit i) [] *
            algebraMap k _ (((c (lam + α i) i)⁻¹ : kˣ) : k) *
            gen k α (lam + α i) [] (Gen.lunit i) []) := by
      rw [mul_neg, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      abel
    have h3 := neg_mem h1
    rw [← h2] at h3
    simpa [Presented.E, Presented.F] using h3
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have h1 := extendedRel_mem_ideal hR (lam := lam + α i) (x := [(-1, i), (1, i)])
      (y := [(-1, i), (1, i)]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩))))))))))))))
    have hneg : (-1 : ℤ).toNat = 0 := rfl
    simp only [hd, hneg, Finset.range_zero, Finset.sum_empty, sub_zero] at h1
    have h2 : -sigma' k α (lam + α i) i i * sigma k α (lam + α i) i i - 1 =
        -(1 + sigma' k α (lam + α i) i i * sigma k α (lam + α i) i i) := by
      rw [neg_mul]; abel
    have h3 := neg_mem h1
    rw [← h2] at h3
    simpa [Presented.E, Presented.F] using h3

/-- Cyclicity of the dot, in a 2-category whose relations contain those of Khovanov and Lauda:
the two endomorphisms of `F_i 1_{λ + α_i}` obtained from the dot on `E_i 1_λ` by means of the
unit and counit of the first duality and by means of those of the second duality agree. -/
theorem dot_cyclic (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X) :
    (ρ_ (Presented.F i lam : (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
        (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk lam)).inv ≫
        Presented.F i lam ◁ Presented.unit i lam ≫
        Presented.F i lam ◁ Presented.dot i lam ▷ Presented.F i lam ⊗≫
        Presented.counit i lam ▷ Presented.F i lam ≫ (λ_ _).hom =
      (λ_ _).inv ≫ Presented.lunit i lam ▷ Presented.F i lam ≫
        (Presented.F i lam ◁ Presented.dot i lam) ▷ Presented.F i lam ⊗≫
        Presented.F i lam ◁ Presented.lcounit i lam ≫ (ρ_ _).hom := by
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, id_whiskerRight, Category.id_comp,
    Category.assoc]
  simp only [Presented.unit_eq_cell, Presented.counit_eq_cell, Presented.lunit_eq_cell,
    Presented.lcounit_eq_cell, Presented.dot_eq_cell,
    associator_hom_eq_cell, associator_inv_eq_cell, leftUnitor_hom_eq_cell,
    leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell,
    rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight, cell_comp_cell,
    cell_eq_cell_iff]
  have h1 := extendedRel_mem_ideal hR (lam := lam + α i) (x := [(-1, i)]) (y := [(-1, i)])
    (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
  simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1

/-- The 1-morphism `F_i F_j 1_ν` ending at the weight `λ`, where `ν = λ + α_i + α_j`: `F_j 1_ν`
followed by `F_i`, started at `ν` by the identity 1-morphism of this equality. The source is
named, so that `F_i F_j 1_ν` and `F_j F_i 1_ν` are parallel 1-morphisms. -/
abbrev twoDown (R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X))))
    (i j : I) (lam nu : X) (hw : lam + α i + α j = nu) :
    (PresentedBicategory.mk nu : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk lam :=
  eqToHom (congrArg PresentedBicategory.mk hw.symm) ≫ Presented.F j (lam + α i) ≫
    Presented.F i lam

/-- The mate under the first duality of a 2-morphism `τ` from `E_i E_j 1_λ` to `E_j E_i 1_λ`,
such as the crossing `τ_ij`: the 2-morphism from `F_i F_j 1_ν` to `F_j F_i 1_ν`, with
`ν = λ + α_i + α_j`, that puts the units `η_j` and then `η_i` on the left of `F_i F_j`, applies
`τ` in the middle, and closes with the counits `ε_i` and then `ε_j`. The 2-category is strict:
between these steps stand the identity 2-morphisms of equalities of 1-morphisms. -/
noncomputable def rightMate {i j : I} {lam nu : X}
    (τ : (Presented.E j lam ≫ Presented.E i (lam + α j) :
        (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _) ⟶
      (Presented.E i lam ≫ Presented.E j (lam + α i)) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α j))))
    (hw : lam + α i + α j = nu) :
    twoDown R i j lam nu hw ⟶ twoDown R j i lam nu ((add_right_comm lam (α j) (α i)).trans hw) :=
  eqToHom (by exact Subtype.ext (by simp)) ≫
    (twoDown R i j lam nu hw ◁ Presented.unit j lam) ≫
    eqToHom (by exact Subtype.ext (by simp)) ≫
    ((twoDown R i j lam nu hw ≫ Presented.E j lam) ◁ Presented.unit i (lam + α j) ▷
      Presented.F j lam) ≫
    eqToHom (by exact Subtype.ext (by simp)) ≫
    (twoDown R i j lam nu hw ◁ τ ▷ (Presented.F i (lam + α j) ≫ Presented.F j lam)) ≫
    eqToHom (by exact Subtype.ext (by simp)) ≫
    ((eqToHom (congrArg PresentedBicategory.mk hw.symm) ≫ Presented.F j (lam + α i)) ◁
      Presented.counit i lam ▷ (Presented.E j (lam + α i) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α j))) ≫
        Presented.F i (lam + α j) ≫ Presented.F j lam)) ≫
    eqToHom (by exact Subtype.ext (by simp)) ≫
    (eqToHom (congrArg PresentedBicategory.mk hw.symm) ◁ Presented.counit j (lam + α i) ▷
      (eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α j))) ≫
        Presented.F i (lam + α j) ≫ Presented.F j lam)) ≫
    eqToHom (by exact Subtype.ext (by simp))

/-- The mate under the second duality of a 2-morphism `τ` from `E_i E_j 1_λ` to `E_j E_i 1_λ`,
such as the crossing `τ_ij`: the 2-morphism from `F_i F_j 1_ν` to `F_j F_i 1_ν`, with
`ν = λ + α_i + α_j`, that puts the units `η'_i` and then `η'_j` on the right of `F_i F_j`,
applies `τ` in the middle, and closes with the counits `ε'_j` and then `ε'_i`, with identity
2-morphisms of equalities of 1-morphisms between these steps as in `rightMate`. -/
noncomputable def leftMate {i j : I} {lam nu : X}
    (τ : (Presented.E j lam ≫ Presented.E i (lam + α j) :
        (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _) ⟶
      (Presented.E i lam ≫ Presented.E j (lam + α i)) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α j))))
    (hw : lam + α i + α j = nu) :
    twoDown R i j lam nu hw ⟶ twoDown R j i lam nu ((add_right_comm lam (α j) (α i)).trans hw) :=
  eqToHom (by exact Subtype.ext (by simp)) ≫
    (eqToHom (congrArg PresentedBicategory.mk ((add_right_comm lam (α j) (α i)).trans hw).symm) ◁
      Presented.lunit i (lam + α j) ▷
        (eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α j) (α i))) ≫
          Presented.F j (lam + α i) ≫ Presented.F i lam)) ≫
    eqToHom (by exact Subtype.ext (by simp)) ≫
    ((eqToHom (congrArg PresentedBicategory.mk ((add_right_comm lam (α j) (α i)).trans hw).symm) ≫
        Presented.F i (lam + α j)) ◁ Presented.lunit j lam ▷
      (Presented.E i (lam + α j) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α j) (α i))) ≫
          Presented.F j (lam + α i) ≫ Presented.F i lam)) ≫
    eqToHom (by exact Subtype.ext (by simp)) ≫
    (twoDown R j i lam nu ((add_right_comm lam (α j) (α i)).trans hw) ◁ τ ▷
      (eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α j) (α i))) ≫
        Presented.F j (lam + α i) ≫ Presented.F i lam)) ≫
    eqToHom (by exact Subtype.ext (by simp [Presented.E, Presented.F])) ≫
    ((twoDown R j i lam nu ((add_right_comm lam (α j) (α i)).trans hw) ≫ Presented.E i lam) ◁
      Presented.lcounit j (lam + α i) ▷ Presented.F i lam) ≫
    eqToHom (by exact Subtype.ext (by simp)) ≫
    (twoDown R j i lam nu ((add_right_comm lam (α j) (α i)).trans hw) ◁ Presented.lcounit i lam) ≫
    eqToHom (by exact Subtype.ext (by simp))

/-- Cyclicity of the crossing, in a 2-category whose relations contain those of Khovanov and
Lauda: the two 2-morphisms from `F_i F_j 1_ν` to `F_j F_i 1_ν` obtained from the crossing `τ_ij`
on `E_i E_j 1_λ`, by means of the units and counits of the first duality and by means of those
of the second duality, agree. -/
theorem cross_cyclic (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i j : I)
    (lam nu : X) (hw : lam + α i + α j = nu) :
    rightMate (R := R) (Presented.cross i j lam) hw = leftMate (Presented.cross i j lam) hw := by
  subst hw
  simp only [rightMate, leftMate, Presented.unit_eq_cell, Presented.counit_eq_cell,
    Presented.lunit_eq_cell, Presented.lcounit_eq_cell, Presented.cross_eq_cell,
    whiskerLeft_cell, cell_whiskerRight, cell_comp_cell, eqToHom_eq_cell, cell_eq_cell_iff]
  have h1 := extendedRel_mem_ideal hR (lam := lam + α i + α j) (x := [(-1, i), (-1, j)])
    (y := [(-1, j), (-1, i)]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩))))
  have e1 : lam + α i + α j + -α i = lam + α j := by abel
  have e2 : lam + α j + α i = lam + α i + α j := add_right_comm lam (α j) (α i)
  simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc, e1, e2] using h1

/-- The clockwise bubble with `m` dots in a region `μ = λ + α_i` is zero when
`m < ⟨h_i, μ⟩ - 1`, in a 2-category whose relations contain those of Khovanov and Lauda: the
unit `η'`, then `m` dots on the strand `E_i`, then the counit `ε`. -/
theorem lunit_comp_dot_pow_comp_counit_eq_zero
    (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) < h i (lam + α i) - 1) :
    (Presented.lunit i lam ≫ Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ m) ≫
        Presented.counit i lam :
      𝟙 (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ 𝟙 _) = 0 := by
  have hmem := extendedRel_mem_ideal hR (lam := lam + α i) (x := []) (y := [])
    (ρ := bubbleCW k α (lam + α i) i m)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hd, rfl, rfl, rfl⟩)))))
  simp only [Presented.lunit_eq_cell, Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow,
    whiskerLeft_cell, cell_comp_cell, cell_eq_zero_iff]
  simpa [bubbleCW, gen, wordAct, act, Presented.F, mul_assoc] using hmem

/-- The clockwise bubble with `m = ⟨h_i, μ⟩ - 1` dots in a region `μ = λ + α_i` is the scalar
`c μ i`, in a 2-category whose relations contain those of Khovanov and Lauda. -/
theorem lunit_comp_dot_pow_comp_counit
    (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) = h i (lam + α i) - 1) :
    (Presented.lunit i lam ≫ Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ m) ≫
        Presented.counit i lam :
      𝟙 (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ 𝟙 _) = (c (lam + α i) i : k) • 𝟙 _ := by
  have hmem := extendedRel_mem_ideal hR (lam := lam + α i) (x := []) (y := [])
    (ρ := bubbleCW k α (lam + α i) i m - algebraMap k _ (c (lam + α i) i : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hd, rfl, rfl, rfl⟩))))))
  simp only [Presented.lunit_eq_cell, Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow,
    whiskerLeft_cell, id_eq_cell, cell_comp_cell, ← cell_smul, cell_eq_cell_iff]
  simpa [bubbleCW, gen, wordAct, act, Presented.F, mul_assoc, Algebra.algebraMap_eq_smul_one]
    using hmem

/-- The counterclockwise bubble with `m` dots in a region `λ` is zero when
`m < -⟨h_i, λ⟩ - 1`, in a 2-category whose relations contain those of Khovanov and Lauda: the
unit `η`, then `m` dots on the strand `E_i`, then the counit `ε'`. -/
theorem unit_comp_dot_pow_comp_lcounit_eq_zero
    (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) < -h i lam - 1) :
    (Presented.unit i lam ≫ (End.of (Presented.dot i lam) ^ m) ▷ Presented.F i lam ≫
        Presented.lcounit i lam :
      𝟙 (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ 𝟙 _) = 0 := by
  have hmem := extendedRel_mem_ideal hR (lam := lam) (x := []) (y := [])
    (ρ := bubbleCCW k α lam i m)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hd, rfl, rfl, rfl⟩)))))))
  simp only [Presented.unit_eq_cell, Presented.lcounit_eq_cell, Presented.dot_eq_cell, cell_pow,
    cell_whiskerRight, cell_comp_cell, cell_eq_zero_iff]
  simpa [bubbleCCW, gen, wordAct, act, Presented.F, mul_assoc] using hmem

/-- The counterclockwise bubble with `m = -⟨h_i, λ⟩ - 1` dots in a region `λ` is the inverse of
the scalar `c λ i`, in a 2-category whose relations contain those of Khovanov and Lauda. -/
theorem unit_comp_dot_pow_comp_lcounit
    (hR : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y) (i : I) (lam : X) (m : ℕ)
    (hd : (m : ℤ) = -h i lam - 1) :
    (Presented.unit i lam ≫ (End.of (Presented.dot i lam) ^ m) ▷ Presented.F i lam ≫
        Presented.lcounit i lam :
      𝟙 (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ 𝟙 _) = (((c lam i)⁻¹ : kˣ) : k) • 𝟙 _ := by
  have hmem := extendedRel_mem_ideal hR (lam := lam) (x := []) (y := [])
    (ρ := bubbleCCW k α lam i m - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, m, hd, rfl, rfl, rfl⟩))))))))
  simp only [Presented.unit_eq_cell, Presented.lcounit_eq_cell, Presented.dot_eq_cell, cell_pow,
    cell_whiskerRight, id_eq_cell, cell_comp_cell, ← cell_smul, cell_eq_cell_iff]
  simpa [bubbleCCW, gen, wordAct, act, Presented.F, mul_assoc, Algebra.algebraMap_eq_smul_one]
    using hmem

end Left

section Powers

/-- Whiskering on the left commutes with the powers of an endomorphism of a 1-morphism. -/
theorem whiskerLeft_pow {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b) {g : b ⟶ c}
    (η : g ⟶ g) (n : ℕ) :
    f ◁ (End.of η ^ n) = End.of (f ◁ η) ^ n := by
  induction n with
  | zero => exact Bicategory.whiskerLeft_id f g
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Bicategory.whiskerLeft_comp, ih]

end Powers

section Inverse

variable {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- The counit `ε_{i,μ}` has a right inverse when `⟨h_i, μ⟩ > 0`, in a 2-category whose
relations contain the inversion relations of Rouquier: the entry `φ_0` of the inverse of
`ρ_{i,μ}`. -/
theorem exists_comp_counit_eq_id (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i : I)
    (lam : X) (hd : 0 < h i (lam + α i)) :
    ∃ φ : 𝟙 (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶ Presented.F i lam ≫ Presented.E i lam,
      φ ≫ Presented.counit i lam = 𝟙 _ := by
  have hn : 0 < (h i (lam + α i)).toNat := by omega
  refine ⟨cell _ _ (phi k h (lam + α i) i ⟨0, hn⟩)
    (id (phi_mem_cells h (lam + α i) i ⟨0, hn⟩)), ?_⟩
  rw [Presented.counit_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
  have hmem : phi k h (lam + α i) i ⟨0, hn⟩ *
      gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ ((⟨0, hn⟩ : Fin _) : ℕ) *
      gen k α (lam + α i) [] (Gen.counit i) [] - 1 ∈ invRel k α h (lam + α i) [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, ⟨0, hn⟩, rfl, rfl, rfl⟩)))))))
  have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa using h1

/-- The unit `η_{i,λ}` has a left inverse when `⟨h_i, λ⟩ < 0`, in a 2-category whose relations
contain the inversion relations of Rouquier: the entry `χ_0` of the inverse of `ρ_{i,λ}`. -/
theorem exists_unit_comp_eq_id (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i : I)
    (lam : X) (hd : h i lam < 0) :
    ∃ χ : (Presented.E i lam ≫ Presented.F i lam : (PresentedBicategory.mk lam : PresentedBicategory
        k (act α)
        (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶ PresentedBicategory.mk
            lam) ⟶ 𝟙 _,
      Presented.unit i lam ≫ χ = 𝟙 _ := by
  have hn : 0 < (-h i lam).toNat := by omega
  refine ⟨cell _ _ (chi k h lam i ⟨0, hn⟩) (id (chi_mem_cells h lam i ⟨0, hn⟩)), ?_⟩
  rw [Presented.unit_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
  have hmem : gen k α lam [] (Gen.unit i) [] *
      gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((⟨0, hn⟩ : Fin _) : ℕ) * chi k h lam i ⟨0, hn⟩ - 1 ∈
      invRel k α h lam [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, ⟨0, hn⟩, rfl, rfl, rfl⟩))))))))))
  have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa using h1

/-- In a 2-category whose relations contain the inversion relations of Rouquier, the sideways
crossing `σ_ij` of two different colours is invertible. -/
theorem isIso_sideways_of_invRel (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i j : I)
    (hij : i ≠ j) (lam : X) :
    IsIso (sideways i j lam : (Presented.F j lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam
        + α j) :
      PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R) ⟶ _) ⟶ _) := by
  refine ⟨cell _ _ (psi k h (lam + α j) i j) (by
    have h1 := psi_mem_cells (k := k) (α := α) h (lam + α j) i j
    simpa [Presented.E, Presented.F] using h1), ?_, ?_⟩
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have hmem : sigma k α (lam + α j) i j * psi k h (lam + α j) i j - 1 ∈
        invRel k α h (lam + α j) [(1, i), (-1, j)] [(1, i), (-1, j)] :=
      Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have hmem : psi k h (lam + α j) i j * sigma k α (lam + α j) i j - 1 ∈
        invRel k α h (lam + α j) [(-1, j), (1, i)] [(-1, j), (1, i)] :=
      Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1

/-- In a 2-category whose relations contain the inversion relations of Rouquier, the sideways
crossing `σ_ii` at a weight `μ` with `⟨h_i, μ⟩ = 0` is invertible: there `ρ_{i,μ} = σ_ii`. -/
theorem isIso_sideways_self_of_invRel (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i : I)
    (lam : X) (hd : h i (lam + α i) = 0) :
    IsIso (sideways i i lam : (Presented.F i lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam
        + α i) :
      PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R) ⟶ _) ⟶ _) := by
  have hN : (h i (lam + α i)).toNat = 0 := by omega
  have hN' : (-h i (lam + α i)).toNat = 0 := by omega
  have : IsEmpty (Fin (h i (lam + α i)).toNat) := by rw [hN]; infer_instance
  have : IsEmpty (Fin (-h i (lam + α i)).toNat) := by rw [hN']; infer_instance
  refine ⟨cell _ _ (psi k h (lam + α i) i i) (by
    have h1 := psi_mem_cells (k := k) (α := α) h (lam + α i) i i
    simpa [Presented.E, Presented.F] using h1), ?_, ?_⟩
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have hmem : sigma k α (lam + α i) i i * psi k h (lam + α i) i i +
        ∑ n : Fin (h i (lam + α i)).toNat,
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
            gen k α (lam + α i) [] (Gen.counit i) [] * phi k h (lam + α i) i n - 1 ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have hmem : psi k h (lam + α i) i i * sigma k α (lam + α i) i i +
        ∑ n : Fin (-h i (lam + α i)).toNat, chi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h (lam + α i) [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1

/-- In a 2-category whose relations contain the inversion relations of Rouquier, at a weight
`μ` with `⟨h_i, μ⟩ = 1` the pair `(σ_ii, ε_i)` from `E_i F_i 1_μ` to `F_i E_i 1_μ` and `1_μ` is
inverse to a pair `(ψ, φ)`: the 1-morphism `E_i F_i 1_μ` is the sum of `F_i E_i 1_μ` and `1_μ`. -/
theorem exists_sideways_decomposition_of_invRel
    [HasInvRel α h R] (i : I) (lam : X)
    (hd : h i (lam + α i) = 1) :
    ∃ (ψ : ((Presented.E i (lam + α i) ≫
          eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α i)))) ≫
          Presented.F i (lam + α i) : (PresentedBicategory.mk (lam + α i) : PresentedBicategory k
              (act α)
        (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶ PresentedBicategory.mk
            (lam + α i)) ⟶
        Presented.F i lam ≫ Presented.E i lam)
      (φ : 𝟙 _ ⟶ Presented.F i lam ≫ Presented.E i lam),
      sideways i i lam ≫ ψ + Presented.counit i lam ≫ φ = 𝟙 _ ∧
        ψ ≫ sideways i i lam = 𝟙 _ ∧ ψ ≫ Presented.counit i lam = 0 ∧
        φ ≫ sideways i i lam = 0 ∧ φ ≫ Presented.counit i lam = 𝟙 _ := by
  have hN : (h i (lam + α i)).toNat = 1 := by omega
  have hN' : (-h i (lam + α i)).toNat = 0 := by omega
  have : IsEmpty (Fin (-h i (lam + α i)).toNat) := by rw [hN']; infer_instance
  have h0 : 0 < (h i (lam + α i)).toNat := by omega
  have huniq : ∀ n : Fin (h i (lam + α i)).toNat, n = ⟨0, h0⟩ := fun n => Fin.ext (by
    have := n.2
    simp only at *
    omega)
  refine ⟨cell _ _ (psi k h (lam + α i) i i) (by
    have h1 := psi_mem_cells (k := k) (α := α) h (lam + α i) i i
    simpa [Presented.E, Presented.F] using h1),
    cell _ _ (phi k h (lam + α i) i ⟨0, h0⟩) (by
    have h1 := phi_mem_cells (k := k) (α := α) h (lam + α i) i ⟨0, h0⟩
    simpa [Presented.E, Presented.F] using h1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [sideways_eq_cell, Presented.counit_eq_cell, cell_comp_cell, cell_comp_cell, ← cell_add,
      id_eq_cell, cell_eq_cell_iff]
    have hmem : sigma k α (lam + α i) i i * psi k h (lam + α i) i i +
        ∑ n : Fin (h i (lam + α i)).toNat,
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
            gen k α (lam + α i) [] (Gen.counit i) [] * phi k h (lam + α i) i n - 1 ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    rw [Fintype.sum_eq_single ⟨0, h0⟩ (fun n hn => absurd (huniq n) hn)] at h1
    simpa [Presented.E, Presented.F] using h1
  · rw [sideways_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have hmem : psi k h (lam + α i) i i * sigma k α (lam + α i) i i +
        ∑ n : Fin (-h i (lam + α i)).toNat, chi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h (lam + α i) [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1
  · rw [Presented.counit_eq_cell, cell_comp_cell, cell_eq_zero_iff]
    have hmem : psi k h (lam + α i) i i *
        gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ ((⟨0, h0⟩ : Fin _) : ℕ) *
        gen k α (lam + α i) [] (Gen.counit i) [] ∈
        invRel k α h (lam + α i) [(-1, i), (1, i)] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨0, h0⟩, rfl, rfl, rfl⟩))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1
  · rw [sideways_eq_cell, cell_comp_cell, cell_eq_zero_iff]
    have hmem : phi k h (lam + α i) i ⟨0, h0⟩ * sigma k α (lam + α i) i i ∈
        invRel k α h (lam + α i) [] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨0, h0⟩, rfl, rfl, rfl⟩)))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1
  · rw [Presented.counit_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    have hmem : phi k h (lam + α i) i ⟨0, h0⟩ *
        gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ ((⟨0, h0⟩ : Fin _) : ℕ) *
        gen k α (lam + α i) [] (Gen.counit i) [] - 1 ∈ invRel k α h (lam + α i) [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, ⟨0, h0⟩, rfl, rfl, rfl⟩)))))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simpa using h1

/-- In a 2-category whose relations contain the inversion relations of Rouquier, at every weight
`μ = λ + α_i` the entries `φ_n` (`n < ⟨h_i, μ⟩`) of the inverse of `ρ_{i,μ}` are dual to the
entries `x^m ; ε` of `ρ_{i,μ}`, with `m` dots on the strand `E_i`: `φ_n ; x^m ; ε` is the
identity of `1_μ` when `m = n` and zero when `m ≠ n`, and `φ_n ; σ_ii = 0`. -/
theorem exists_comp_dot_pow_comp_counit_eq_ite
    [HasInvRel α h R] (i : I) (lam : X) :
    ∃ φ : Fin (h i (lam + α i)).toNat →
        (𝟙 (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
          (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶
          Presented.F i lam ≫ Presented.E i lam),
      (∀ m n : Fin (h i (lam + α i)).toNat,
        φ n ≫ Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ (m : ℕ)) ≫
          Presented.counit i lam = if m = n then 𝟙 _ else 0) ∧
      ∀ n, φ n ≫ sideways i i lam = 0 := by
  refine ⟨fun n => cell _ _ (phi k h (lam + α i) i n)
    (id (phi_mem_cells h (lam + α i) i n)), fun m n => ?_, fun n => ?_⟩
  · by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl]
      have hmem : phi k h (lam + α i) i m *
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
          gen k α (lam + α i) [] (Gen.counit i) [] - 1 ∈ invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, rfl, rfl, rfl⟩)))))))
      have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
        (invRel_subset_cells h _ _ _ hmem)
      simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
        id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
    · rw [if_neg hmn]
      have hmem : phi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
          gen k α (lam + α i) [] (Gen.counit i) [] ∈ invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))
      have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
        (invRel_subset_cells h _ _ _ hmem)
      simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
        cell_comp_cell, cell_eq_zero_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
  · rw [sideways_eq_cell, cell_comp_cell, cell_eq_zero_iff]
    have hmem : phi k h (lam + α i) i n * sigma k α (lam + α i) i i ∈
        invRel k α h (lam + α i) [] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩)))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simpa [Presented.E, Presented.F] using h1

/-- A sum of classes of spans of diagrams is the class of the sum. -/
theorem sum_cell {X : Type*} {L : Type*} {G : Type*} {k : Type*} [CommRing k]
    {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k act reg dom cod R} {ι : Type*} (s : Finset ι) {f g : a ⟶ b}
    (p : ι → PreCell k L G) (hp : ∀ i, p i ∈ cells k act reg dom cod a.as f.1 g.1) :
    ∑ i ∈ s, cell f g (p i) (hp i) =
      cell f g (∑ i ∈ s, p i) (Submodule.sum_mem _ fun i _ => hp i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← cell_add]
    refine cell_congr ?_
    exact (Finset.sum_insert (f := p) hi).symm

/-- The mirror statement at a weight `λ`: in a 2-category whose relations contain the inversion
relations of Rouquier, the entries `χ_n` (`n < -⟨h_i, λ⟩`) of the inverse of `ρ_{i,λ}` are dual
to the entries `η ; x^m` of `ρ_{i,λ}`, with `m` dots on the strand `E_i`: `η ; x^m ; χ_n` is the
identity of `1_λ` when `m = n` and zero when `m ≠ n`. -/
theorem exists_unit_comp_dot_pow_comp_eq_ite
    [HasInvRel α h R] (i : I) (lam : X) :
    ∃ χ : Fin (-h i lam).toNat →
        ((Presented.E i lam ≫ Presented.F i lam : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
            (Gen.cod (invCod h)) R) ⟶ PresentedBicategory.mk lam) ⟶ 𝟙 _),
      ∀ m n : Fin (-h i lam).toNat,
        Presented.unit i lam ≫ (End.of (Presented.dot i lam) ^ (m : ℕ)) ▷ Presented.F i lam ≫
          χ n = if m = n then 𝟙 _ else 0 := by
  refine ⟨fun n => cell _ _ (chi k h lam i n) (id (chi_mem_cells h lam i n)), fun m n => ?_⟩
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl]
    have hmem : gen k α lam [] (Gen.unit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h lam i m - 1 ∈
        invRel k α h lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, m, rfl, rfl, rfl⟩))))))))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
      id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
  · rw [if_neg hmn]
    have hmem : gen k α lam [] (Gen.unit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h lam i n ∈
        invRel k α h lam [] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
      cell_comp_cell, cell_eq_zero_iff]
    simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1

/-- The inverse of `ρ_{i,μ}` on the side of `F_i E_i 1_μ`, at every weight `μ = λ + α_i`: in a
2-category whose relations contain the inversion relations of Rouquier, the entries `ψ` and
`χ_n` (`n < -⟨h_i, μ⟩`) satisfy `ψ ; σ_ii + ∑_n χ_n ; η ; x^n = 1` on `F_i E_i 1_μ`, the sum over
all `n < -⟨h_i, μ⟩` with `n` dots on the strand `E_i`, together with `σ_ii ; χ_n = 0`,
`η ; x^n ; ψ = 0` and `η ; x^m ; χ_n = δ_mn`, and `σ_ii ; ψ = 1` when `⟨h_i, μ⟩ ≤ 0`. So for
`⟨h_i, μ⟩ ≤ 0` the column `(ψ, χ_n)` is a two-sided inverse of the row
`ρ_{i,μ} = (σ_ii, η ; x^n)`. -/
theorem exists_comp_sideways_add_sum_comp_unit_comp_dot_pow
    [HasInvRel α h R] (i : I) (lam : X) :
    ∃ (ψ : (Presented.E i (lam + α i) ≫ Presented.F i (lam + α i) :
          (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
            (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶
            PresentedBicategory.mk (lam + α i)) ⟶
        Presented.F i lam ≫ Presented.E i lam)
      (χ : Fin (-h i (lam + α i)).toNat →
        (Presented.E i (lam + α i) ≫ Presented.F i (lam + α i) ⟶ 𝟙 _)),
      ψ ≫ sidewaysSelf i lam + ∑ n : Fin (-h i (lam + α i)).toNat,
            χ n ≫ Presented.unit i (lam + α i) ≫
              (End.of (Presented.dot i (lam + α i)) ^ (n : ℕ)) ▷ Presented.F i (lam + α i) =
          𝟙 _ ∧
        (h i (lam + α i) ≤ 0 → sidewaysSelf i lam ≫ ψ = 𝟙 _) ∧
        (∀ n, sidewaysSelf i lam ≫ χ n = 0) ∧
        (∀ n : Fin (-h i (lam + α i)).toNat, Presented.unit i (lam + α i) ≫
          (End.of (Presented.dot i (lam + α i)) ^ (n : ℕ)) ▷ Presented.F i (lam + α i) ≫ ψ =
            0) ∧
        ∀ m n : Fin (-h i (lam + α i)).toNat, Presented.unit i (lam + α i) ≫
          (End.of (Presented.dot i (lam + α i)) ^ (m : ℕ)) ▷ Presented.F i (lam + α i) ≫ χ n =
            if m = n then 𝟙 _ else 0 := by
  refine ⟨cell _ _ (psi k h (lam + α i) i i) (by
    have h1 := psi_mem_cells (k := k) (α := α) h (lam + α i) i i
    simpa [Presented.E, Presented.F] using h1),
    fun n => cell _ _ (chi k h (lam + α i) i n) (id (chi_mem_cells h (lam + α i) i n)),
    ?_, fun hd => ?_, fun n => ?_, fun n => ?_, fun m n => ?_⟩
  · have hmem : psi k h (lam + α i) i i * sigma k α (lam + α i) i i +
        ∑ n : Fin (-h i (lam + α i)).toNat, chi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h (lam + α i) [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simp only [sidewaysSelf_eq_cell, Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow,
      cell_whiskerRight, cell_comp_cell, sum_cell, ← cell_add, id_eq_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1
  · have hN : (h i (lam + α i)).toNat = 0 := by omega
    have : IsEmpty (Fin (h i (lam + α i)).toNat) := by rw [hN]; infer_instance
    have hmem : sigma k α (lam + α i) i i * psi k h (lam + α i) i i +
        ∑ n : Fin (h i (lam + α i)).toNat,
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
            gen k α (lam + α i) [] (Gen.counit i) [] * phi k h (lam + α i) i n - 1 ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    rw [sidewaysSelf_eq_cell, cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    simpa [Presented.E, Presented.F] using h1
  · have hmem : sigma k α (lam + α i) i i * chi k h (lam + α i) i n ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, n, rfl, rfl, rfl⟩))))))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    rw [sidewaysSelf_eq_cell, cell_comp_cell, cell_eq_zero_iff]
    simpa [Presented.E, Presented.F] using h1
  · have hmem : gen k α (lam + α i) [] (Gen.unit i) [] *
        gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) * psi k h (lam + α i) i i ∈
        invRel k α h (lam + α i) [] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, n, rfl, rfl, rfl⟩)))))))))
    have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
      (invRel_subset_cells h _ _ _ hmem)
    simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
      cell_comp_cell, cell_eq_zero_iff]
    simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1
  · by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl]
      have hmem : gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h (lam + α i) i m - 1 ∈
          invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨i, m, rfl, rfl, rfl⟩))))))))))
      have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
        (invRel_subset_cells h _ _ _ hmem)
      simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
        id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
    · rw [if_neg hmn]
      have hmem : gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h (lam + α i) i n ∈
          invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))))))
      have h1 := mem_ideal_of_mem (HasInvRel.sub (R := R) _ _ _ hmem)
        (invRel_subset_cells h _ _ _ hmem)
      simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
        cell_comp_cell, cell_eq_zero_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1

/-- In a 2-category whose relations contain the inversion relations of Rouquier, at a weight
`μ` with `⟨h_i, μ⟩ = -1` the pair `(σ_ii, η_i)` from `E_i F_i 1_μ` and `1_μ` to `F_i E_i 1_μ` is
inverse to a pair `(ψ, χ)`: the 1-morphism `F_i E_i 1_μ` is the sum of `E_i F_i 1_μ` and
`1_μ`. -/
theorem exists_sideways_decomposition_of_invRel_neg
    [HasInvRel α h R] (i : I) (lam : X)
    (hd : h i (lam + α i) = -1) :
    ∃ (ψ : (Presented.E i (lam + α i) ≫ Presented.F i (lam + α i) :
          (PresentedBicategory.mk (lam + α i) : PresentedBicategory k (act α)
            (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶
            PresentedBicategory.mk (lam + α i)) ⟶
        Presented.F i lam ≫ Presented.E i lam)
      (χ : Presented.E i (lam + α i) ≫ Presented.F i (lam + α i) ⟶ 𝟙 _),
      ψ ≫ sidewaysSelf i lam + χ ≫ Presented.unit i (lam + α i) = 𝟙 _ ∧
        sidewaysSelf i lam ≫ ψ = 𝟙 _ ∧ sidewaysSelf i lam ≫ χ = 0 ∧
        Presented.unit i (lam + α i) ≫ ψ = 0 ∧ Presented.unit i (lam + α i) ≫ χ = 𝟙 _ := by
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5⟩ :=
    exists_comp_sideways_add_sum_comp_unit_comp_dot_pow (α := α) (R := R) i lam
  have h0 : 0 < (-h i (lam + α i)).toNat := by omega
  have huniq : ∀ n : Fin (-h i (lam + α i)).toNat, n = ⟨0, h0⟩ := fun n => Fin.ext (by
    have := n.2
    simp only at *
    omega)
  refine ⟨ψ, χ ⟨0, h0⟩, ?_, h2 (by omega), h3 _, ?_, ?_⟩
  · rw [Fintype.sum_eq_single ⟨0, h0⟩ (fun n hn => absurd (huniq n) hn)] at h1
    simpa using h1
  · simpa using h4 ⟨0, h0⟩
  · simpa using h5 ⟨0, h0⟩ ⟨0, h0⟩

/-- In a 2-category whose relations contain the inversion relations of Rouquier, at every weight
`μ = λ + α_i` the entries `ψ` and `φ_n` (`n < ⟨h_i, μ⟩`) of the inverse of `ρ_{i,μ}` recover the
identity of `E_i F_i 1_μ`: `σ_ii ; ψ + ∑_n x^n ; ε ; φ_n = 1`, the sum over all `n < ⟨h_i, μ⟩`
with `n` dots on the strand `E_i`, for the same `φ_n` that are dual to the `x^m ; ε`. -/
theorem exists_sideways_comp_add_sum_dot_pow_comp_counit_comp
    (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i : I) (lam : X) :
    ∃ (ψ : ((Presented.E i (lam + α i) ≫
          eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α i)))) ≫
          Presented.F i (lam + α i) : (PresentedBicategory.mk (lam + α i) : PresentedBicategory k
              (act α)
        (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R) ⟶ PresentedBicategory.mk
            (lam + α i)) ⟶
        Presented.F i lam ≫ Presented.E i lam)
      (φ : Fin (h i (lam + α i)).toNat → (𝟙 _ ⟶ Presented.F i lam ≫ Presented.E i lam)),
      sideways i i lam ≫ ψ + ∑ n : Fin (h i (lam + α i)).toNat,
          Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ (n : ℕ)) ≫
            Presented.counit i lam ≫ φ n = 𝟙 _ ∧
        ∀ m n : Fin (h i (lam + α i)).toNat,
          φ n ≫ Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ (m : ℕ)) ≫
            Presented.counit i lam = if m = n then 𝟙 _ else 0 := by
  refine ⟨cell _ _ (psi k h (lam + α i) i i) (by
    have h1 := psi_mem_cells (k := k) (α := α) h (lam + α i) i i
    simpa [Presented.E, Presented.F] using h1),
    fun n => cell _ _ (phi k h (lam + α i) i n) (by
    have h1 := phi_mem_cells (k := k) (α := α) h (lam + α i) i n
    simpa [Presented.E, Presented.F] using h1), ?_, fun m n => ?_⟩
  · have hmem : sigma k α (lam + α i) i i * psi k h (lam + α i) i i +
        ∑ n : Fin (h i (lam + α i)).toNat,
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
            gen k α (lam + α i) [] (Gen.counit i) [] * phi k h (lam + α i) i n - 1 ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simp only [sideways_eq_cell, Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow,
      whiskerLeft_cell, cell_comp_cell, sum_cell, ← cell_add, id_eq_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1
  · by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl]
      have hmem : phi k h (lam + α i) i m *
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
          gen k α (lam + α i) [] (Gen.counit i) [] - 1 ∈ invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, rfl, rfl, rfl⟩)))))))
      have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
      simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
        id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
    · rw [if_neg hmn]
      have hmem : phi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
          gen k α (lam + α i) [] (Gen.counit i) [] ∈ invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))
      have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
      simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
        cell_comp_cell, cell_eq_zero_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1

end Inverse

end KacMoody.Sanity

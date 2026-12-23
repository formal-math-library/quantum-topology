/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Pivotal.FoldAdjunction
import Canon.CategoryTheory.Bicategory.Pivotal.SphericalTrace.Sanity
import Canon.Lemmas.Bicategory.GradedFold

/-!
# Tests for the crotch, the saddle, the birth and the death of a circle

* In every pivotal 2-category the saddle and the death of a circle are the unit and the counit of
  an adjunction `e_A ⊣ i_{A#}`, and the birth of a circle and the crotch are the unit and the
  counit of an adjunction `i_{A#} ⊣ e_A`. The four are the entries of `foldCells V A`, in the
  order crotch, saddle, birth, death; `foldCells.saddle V A` and its three companions name them.
* A circle that is born and then dies is the right planar trace of the identity of the fold
  `e_A`, which is the back 2-spherical trace of the identity of `𝟙 A`; a saddle followed by a
  crotch is the left planar trace of the identity of `e_A`.
* In `GradedFold.pivMon` the objects are the elements of `ℤ/4`, the fold `e_x` of the object `x`
  is the 1-morphism `x` and `i_x` is `-x`; the 2-morphisms are scalars of `𝔽₅` and compose by
  multiplication. With `χ(g) = 2 ^ g`, the saddle and the crotch of `x` are `χ(x)`, the birth and
  the death of a circle are `χ(-x)`. At the object `1` these are `2`, `2`, `3`, `3`, and a circle
  that is born and dies, as well as a saddle followed by a crotch, is `4 = -1`, not `1`.
* In `SignDeloop.pivotal` and in `DRCopairingExample.pivMonZ4` the folds are identity 1-morphisms
  and the four 2-morphisms are identities: their values are `0` in the first, where 2-morphisms
  compose by addition in `ℤ/3`, and `1` in the second, where they compose by multiplication in
  `𝔽₅`. In the first, the 2-morphism `1` of the type of the saddle is not the unit of an adjunction
  whose counit is the death of a circle.
-/

namespace CategoryTheory.Bicategory.FoldAdjunctionSanity

open CategoryTheory Bicategory MonoidalPivotal
open scoped CategoryTheory.Prod

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- An adjunction `f ⊣ g` is an adjunction `f ⊣ g'` for every 1-morphism `g'` equal to `g`, with
the unit and the counit carried along the equality. -/
theorem exists_adjunction_of_eq {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g)
    (h : g = g') :
    ∃ adj' : f ⊣ g', adj'.unit = adj.unit ≫ eqToHom (congrArg (f ≫ ·) h) ∧
      adj'.counit = eqToHom (congrArg (· ≫ f) h.symm) ≫ adj.counit := by
  subst h
  exact ⟨adj, by simp, by simp⟩

/-- The right planar trace of the identity of a 1-morphism `f` with chosen adjoint `g`: the unit
of the chosen adjunction of `g` followed by the counit of the chosen adjunction of `f`. -/
theorem rightTrace_id_eq (P : PlanarPivotal B) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (h : P.dual f = g) (h' : P.dual g = f) :
    P.rightTrace (𝟙 f) = ((P.adj g).unit ≫ eqToHom (congrArg (g ≫ ·) h')) ≫
      (eqToHom (congrArg (· ≫ f) h.symm) ≫ (P.adj f).counit) := by
  subst h
  simp [PlanarPivotal.rightTrace]

/-- The left planar trace of the identity of a 1-morphism `f` with chosen adjoint `g`: the unit
of the chosen adjunction of `f` followed by the counit of the chosen adjunction of `g`. -/
theorem leftTrace_id_eq (P : PlanarPivotal B) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (h : P.dual f = g) (h' : P.dual g = f) :
    P.leftTrace (𝟙 f) = ((P.adj f).unit ≫ eqToHom (congrArg (f ≫ ·) h)) ≫
      (eqToHom (congrArg (· ≫ g) h'.symm) ≫ (P.adj g).counit) := by
  subst h
  simp [PlanarPivotal.leftTrace]

variable [Bicategory.Strict B] {M : MonoidalBicategory B}
  {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}
  (V : MonoidalPivotal B M hG) (A : B)

/-- The fold `i_{A#}` is the one used in the tests of the 2-spherical traces. -/
theorem unfoldDual_eq : SphericalTraceSanity.unfoldDual V A = V.unfoldDual A :=
  rfl

/-- The saddle and the death of a circle, the second entry of the first pair and the second entry
of the second pair, are the unit and the counit of an adjunction `e_A ⊣ i_{A#}`. -/
theorem exists_adjunction_fold_unfoldDual :
    ∃ adj : V.fold A ⊣ V.unfoldDual A,
      adj.unit = (V.foldCells A).1.2 ∧ adj.counit = (V.foldCells A).2.2 :=
  exists_adjunction_of_eq (V.adj (V.fold A)) (V.dual_fold A)

/-- The birth of a circle and the crotch, the first entry of the second pair and the first entry
of the first pair, are the unit and the counit of an adjunction `i_{A#} ⊣ e_A`. -/
theorem exists_adjunction_unfoldDual_fold :
    ∃ adj : V.unfoldDual A ⊣ V.fold A,
      adj.unit = (V.foldCells A).2.1 ∧ adj.counit = (V.foldCells A).1.1 :=
  exists_adjunction_of_eq (V.adj (V.unfoldDual A)) (V.dual_unfoldDual A)

/-- The zigzag identities of the saddle and the death of a circle. -/
theorem zigzag_saddle_death :
    leftZigzag (foldCells.saddle V A) (foldCells.death V A) = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag (foldCells.saddle V A) (foldCells.death V A) = (ρ_ _).hom ≫ (λ_ _).inv := by
  obtain ⟨adj, h₁, h₂⟩ := exists_adjunction_fold_unfoldDual V A
  rw [show foldCells.saddle V A = adj.unit from h₁.symm,
    show foldCells.death V A = adj.counit from h₂.symm]
  exact ⟨adj.left_triangle, adj.right_triangle⟩

/-- The zigzag identities of the birth of a circle and the crotch. -/
theorem zigzag_birth_crotch :
    leftZigzag (foldCells.birth V A) (foldCells.crotch V A) = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag (foldCells.birth V A) (foldCells.crotch V A) = (ρ_ _).hom ≫ (λ_ _).inv := by
  obtain ⟨adj, h₁, h₂⟩ := exists_adjunction_unfoldDual_fold V A
  rw [show foldCells.birth V A = adj.unit from h₁.symm,
    show foldCells.crotch V A = adj.counit from h₂.symm]
  exact ⟨adj.left_triangle, adj.right_triangle⟩

/-- A circle that is born and then dies is the right planar trace of the identity 2-morphism of
the fold `e_A`. -/
theorem rightTrace_id_fold :
    V.rightTrace (𝟙 (V.fold A)) = foldCells.birth V A ≫ foldCells.death V A :=
  rightTrace_id_eq V.toPlanarPivotal (V.dual_fold A) (V.dual_unfoldDual A)

/-- A saddle followed by a crotch is the left planar trace of the identity 2-morphism of the fold
`e_A`. -/
theorem leftTrace_id_fold :
    V.leftTrace (𝟙 (V.fold A)) = foldCells.saddle V A ≫ foldCells.crotch V A :=
  leftTrace_id_eq V.toPlanarPivotal (V.dual_fold A) (V.dual_unfoldDual A)

/-- A circle that is born and then dies is the back 2-spherical trace of the identity 2-morphism
of the identity 1-morphism of `A`. -/
theorem backTrace_id_id :
    V.backTrace (𝟙 (𝟙 A)) = (V.foldCells A).2.1 ≫ (V.foldCells A).2.2 := by
  have h : M.tensor.map (𝟙 A ×ₘ 𝟙 (V.pair A).right) ≫ V.fold A = V.fold A := by
    rw [show M.tensor.map (𝟙 A ×ₘ 𝟙 (V.pair A).right) = M.tensorHom (𝟙 A) (𝟙 (V.pair A).right)
      from rfl, PivotalTwist.tensorHom_id_id (hG := hG), Bicategory.Strict.id_comp]
  rw [show (V.foldCells A).2.1 ≫ (V.foldCells A).2.2 = foldCells.birth V A ≫ foldCells.death V A
    from rfl, ← rightTrace_id_fold, MonoidalPivotal.backTrace,
    show (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 (V.pair A).right)) = 𝟙 (𝟙 A ×ₘ 𝟙 (V.pair A).right) from rfl,
    PrelaxFunctor.map₂_id, id_whiskerRight]
  exact congrArg (fun g => V.rightTrace (𝟙 g)) h

end General

section GradedFold

open DRCopairingExample GradedFold

/-- In `GradedFold.pivMon` the fold `e_x` of the object `x` is the 1-morphism `x` and the fold
`i_x` of its dual, which is `x` again, is the 1-morphism `-x`. -/
theorem c_fold_gradedFold : ∀ x : Cell1,
    (pivMon.fold ⟨x⟩).c = x ∧ (pivMon.unfoldDual ⟨x⟩).c = -x := by
  decide

/-- In `GradedFold.pivMon` the saddle and the crotch of the object `x` are the scalar `χ(x)`, the
birth and the death of a circle at `x` are `χ(-x)`. -/
theorem val_gradedFold : ∀ x : Cell1,
    (foldCells.saddle pivMon ⟨x⟩).val = chi x ∧ (foldCells.death pivMon ⟨x⟩).val = chi (-x) ∧
      (foldCells.birth pivMon ⟨x⟩).val = chi (-x) ∧ (foldCells.crotch pivMon ⟨x⟩).val = chi x := by
  decide

/-- At the object `1` of `GradedFold.pivMon` the crotch, the saddle, the birth of a circle and the
death of a circle are `2`, `2`, `3` and `3`. -/
theorem val_foldCells_gradedFold_one :
    ((pivMon.foldCells ⟨1⟩).1.1.val, (pivMon.foldCells ⟨1⟩).1.2.val,
      (pivMon.foldCells ⟨1⟩).2.1.val, (pivMon.foldCells ⟨1⟩).2.2.val) = (2, 2, 3, 3) := by
  decide

/-- At the object `1` of `GradedFold.pivMon` the saddle is `2`. -/
theorem val_saddle_gradedFold_one : (foldCells.saddle pivMon ⟨1⟩).val = 2 := by
  decide

/-- At the object `1` of `GradedFold.pivMon` the death of a circle is `3`. -/
theorem val_death_gradedFold_one : (foldCells.death pivMon ⟨1⟩).val = 3 := by
  decide

/-- At the object `1` of `GradedFold.pivMon` the birth of a circle is `3`. -/
theorem val_birth_gradedFold_one : (foldCells.birth pivMon ⟨1⟩).val = 3 := by
  decide

/-- At the object `1` of `GradedFold.pivMon` the crotch is `2`. -/
theorem val_crotch_gradedFold_one : (foldCells.crotch pivMon ⟨1⟩).val = 2 := by
  decide

/-- At the object `1` of `GradedFold.pivMon` a circle that is born and then dies is the scalar
`4 = -1`, and so is a saddle followed by a crotch: neither adjunction of the folds is an
equivalence with these units and counits. -/
theorem val_circle_gradedFold_one :
    (foldCells.birth pivMon ⟨1⟩ ≫ foldCells.death pivMon ⟨1⟩).val = 4 ∧
      (foldCells.saddle pivMon ⟨1⟩ ≫ foldCells.crotch pivMon ⟨1⟩).val = 4 := by
  decide

/-- At the object `2` of `GradedFold.pivMon` all four 2-morphisms are `4 = -1`, and a circle that
is born and then dies is `1`. -/
theorem val_gradedFold_two :
    (foldCells.saddle pivMon ⟨2⟩).val = 4 ∧ (foldCells.death pivMon ⟨2⟩).val = 4 ∧
      (foldCells.birth pivMon ⟨2⟩).val = 4 ∧ (foldCells.crotch pivMon ⟨2⟩).val = 4 ∧
      (foldCells.birth pivMon ⟨2⟩ ≫ foldCells.death pivMon ⟨2⟩).val = 1 := by
  decide

end GradedFold

section Sign

open DiscDeloop SignDeloop

/-- In `SignDeloop.pivotal` the saddle, the death of a circle, the birth of a circle and the
crotch of every object have value `0`: they are identity 2-morphisms. -/
theorem val_sign : ∀ x : ZMod 2,
    val (ZMod 3) (foldCells.saddle pivotal (⟨x⟩ : Obj)) = 0 ∧
      val (ZMod 3) (foldCells.death pivotal (⟨x⟩ : Obj)) = 0 ∧
      val (ZMod 3) (foldCells.birth pivotal (⟨x⟩ : Obj)) = 0 ∧
      val (ZMod 3) (foldCells.crotch pivotal (⟨x⟩ : Obj)) = 0 := by
  decide

/-- In `SignDeloop.pivotal` a circle at the object `1` that is born and then dies has value
`0`. -/
theorem val_birth_death_sign :
    val (ZMod 3) (foldCells.birth pivotal one ≫ foldCells.death pivotal one) = 0 := by
  decide

/-- The 2-morphism `1` from the identity of `1 □ 1#` to `i_{1#} ∘ e_1` is not the saddle. -/
theorem cell_one_ne_saddle :
    (cell 1 : 𝟙 _ ⟶ pivotal.fold one ≫ pivotal.unfoldDual one) ≠ foldCells.saddle pivotal one :=
  fun h => absurd (congrArg (val (ZMod 3)) h) (by decide)

/-- The 2-morphism `1` of the type of the saddle does not satisfy the zigzag identity with the
death of a circle. -/
theorem leftZigzag_cell_one_death :
    leftZigzag (cell 1 : 𝟙 _ ⟶ pivotal.fold one ≫ pivotal.unfoldDual one)
        (foldCells.death pivotal one) ≠
      (λ_ _).hom ≫ (ρ_ _).inv :=
  fun h => absurd (congrArg (val (ZMod 3)) h) (by decide)

/-- The 2-morphism `2` of the type of the crotch does not satisfy the zigzag identity with the
birth of a circle. -/
theorem leftZigzag_birth_cell_two :
    leftZigzag (foldCells.birth pivotal one)
        (cell 2 : pivotal.fold one ≫ pivotal.unfoldDual one ⟶ 𝟙 _) ≠
      (λ_ _).hom ≫ (ρ_ _).inv :=
  fun h => absurd (congrArg (val (ZMod 3)) h) (by decide)

end Sign

section GradedLines

open DRCopairingExample

/-- In `pivMonZ4` the saddle, the death of a circle, the birth of a circle and the crotch have
value `1`: they are identity 2-morphisms. -/
theorem val_z4 :
    (foldCells.saddle pivMonZ4 Pt.star).val = 1 ∧ (foldCells.death pivMonZ4 Pt.star).val = 1 ∧
      (foldCells.birth pivMonZ4 Pt.star).val = 1 ∧ (foldCells.crotch pivMonZ4 Pt.star).val = 1 := by
  decide

/-- In `pivMonZ4` a circle that is born and then dies is the identity 2-morphism of the identity
1-morphism of the unit object. -/
theorem birth_death_z4 :
    foldCells.birth pivMonZ4 Pt.star ≫ foldCells.death pivMonZ4 Pt.star = 𝟙 _ :=
  Cell2.ext (by decide)

end GradedLines

end CategoryTheory.Bicategory.FoldAdjunctionSanity

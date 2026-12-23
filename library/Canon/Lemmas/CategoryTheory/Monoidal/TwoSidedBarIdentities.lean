import Canon.AlgebraicTopology.SimplicialObject.Bar

/-!
# The simplicial identities of the two-sided bar construction

For a monoid object `G` of a monoidal category, a right `G`-object `Y` and a left `G`-object
`X`, let `d q i : Y ⊗ G^{⊗ (q + 1)} ⊗ X ⟶ Y ⊗ G^{⊗ q} ⊗ X`, for `i : Fin (q + 2)`, be maps of
which the `0`-th is the right action of the first copy of `G` on `Y` and the `(i + 1)`-st is
the `i`-th face `barTailFace G X q i` of `G^{⊗ (q + 1)} ⊗ X` behind `Y`, and let
`s q j : Y ⊗ G^{⊗ q} ⊗ X ⟶ Y ⊗ G^{⊗ (q + 1)} ⊗ X`, for `j : Fin (q + 1)`, be the `j`-th
degeneracy `barTailDegeneracy G X q j` of `G^{⊗ q} ⊗ X` behind `Y`. These maps satisfy the
simplicial identities: the theorems `MonObj.barFace_comp_barFace_of_eq`,
`MonObj.barDegeneracy_comp_barFace_of_le_of_eq`, `MonObj.barDegeneracy_comp_barFace_castSucc_of_eq`,
`MonObj.barDegeneracy_comp_barFace_succ_of_eq`, `MonObj.barDegeneracy_comp_barFace_of_gt_of_eq`
and `MonObj.barDegeneracy_comp_barDegeneracy_of_eq`. They follow from the associativity and unit
laws of `G` and of its two actions, by induction on the number of copies of `G`: the faces of
`G^{⊗ (q + 1)} ⊗ X` are those of the same kind on the right `G`-object `G` itself. Within this
file the maps are the private `barFaceAux Y G X` and `barDegeneracyAux Y G X`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y G X : C) [MonObj G] [ModObj G X]

/-- The maps `Y ⊗ G^{⊗ (q + 1)} ⊗ X ⟶ Y ⊗ G^{⊗ q} ⊗ X` of this file, for `i : Fin (q + 2)`: the
`0`-th lets the first copy of `G` act on `Y` from the right, and the `(i + 1)`-st is the `i`-th
face `barTailFace G X q i` of `G^{⊗ (q + 1)} ⊗ X` behind `Y`. -/
private def barFaceAux [RightModObj G Y] (q : ℕ) (i : Fin (q + 2)) :
    Y ⊗ barTail G X (q + 1) ⟶ Y ⊗ barTail G X q :=
  Fin.cases ((α_ Y G _).inv ≫ RightModObj.smul ▷ _) (fun i => Y ◁ barTailFace G X q i) i

/-- The maps `Y ⊗ G^{⊗ q} ⊗ X ⟶ Y ⊗ G^{⊗ (q + 1)} ⊗ X` of this file, for `j : Fin (q + 1)`: the
`j`-th degeneracy `barTailDegeneracy G X q j` of `G^{⊗ q} ⊗ X` behind `Y`. -/
private def barDegeneracyAux (q : ℕ) (j : Fin (q + 1)) :
    Y ⊗ barTail G X q ⟶ Y ⊗ barTail G X (q + 1) :=
  Y ◁ barTailDegeneracy G X q j

/-- A monoid object is a right object over itself, by its multiplication. -/
abbrev regularRightModObj : RightModObj G G where
  smul := μ
  smul_one := MonObj.mul_one G
  smul_mul := MonObj.mul_assoc_flip G

attribute [local instance] regularRightModObj

/-- The face `0` of the two-sided bar construction is the right action on `Y`. -/
private theorem barFaceAux_zero [RightModObj G Y] (q : ℕ) :
    barFaceAux Y G X q 0 = (α_ Y G _).inv ≫ RightModObj.smul ▷ _ := rfl

/-- The face `i + 1` of the two-sided bar construction is the `i`-th face of
`G^{⊗ (q + 1)} ⊗ X`. -/
private theorem barFaceAux_succ [RightModObj G Y] (q : ℕ) (i : Fin (q + 1)) :
    barFaceAux Y G X q i.succ = Y ◁ barTailFace G X q i := rfl

/-- The face `0` of `G^{⊗ (k + 2)} ⊗ X` multiplies the first two copies of `G`. -/
theorem barTailFace_succ_zero (k : ℕ) :
    barTailFace G X (k + 1) 0 = (α_ G G (barTail G X k)).inv ≫ μ ▷ barTail G X k := rfl

/-- The face `i + 1` of `G^{⊗ (k + 2)} ⊗ X` is the `i`-th face of `G^{⊗ (k + 1)} ⊗ X` behind
the first copy of `G`. -/
theorem barTailFace_succ_succ (k : ℕ) (i : Fin (k + 1)) :
    barTailFace G X (k + 1) i.succ = G ◁ barTailFace G X k i := by
  obtain ⟨i, hi⟩ := i
  rfl

/-- The only face of `G ⊗ X` is the action of `G` on `X`. -/
theorem barTailFace_zero_zero : barTailFace G X 0 0 = γ[G, X] := rfl

omit [ModObj G X] in
/-- The degeneracy `0` of `G^{⊗ k} ⊗ X` inserts the unit of `G` in front. -/
theorem barTailDegeneracy_zero (k : ℕ) :
    barTailDegeneracy G X k 0 = (λ_ (barTail G X k)).inv ≫ η ▷ barTail G X k := by
  cases k <;> rfl

omit [ModObj G X] in
/-- The degeneracy `j + 1` of `G^{⊗ (k + 1)} ⊗ X` is the `j`-th degeneracy of `G^{⊗ k} ⊗ X`
behind the first copy of `G`. -/
theorem barTailDegeneracy_succ_succ (k : ℕ) (j : Fin (k + 1)) :
    barTailDegeneracy G X (k + 1) j.succ = G ◁ barTailDegeneracy G X k j := by
  obtain ⟨j, hj⟩ := j
  rfl

/-- The faces of `G^{⊗ (k + 2)} ⊗ X` are the faces of the two-sided bar construction on the
right `G`-object `G`. -/
private theorem barTailFace_succ_eq_barFaceAux (k : ℕ) (i : Fin (k + 2)) :
    barTailFace G X (k + 1) i = barFaceAux G G X k i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact barTailFace_succ_succ G X k i

/-- The identity `d_i d_{j + 1} = d_j d_i` for `i ≤ j` of the two-sided bar construction, given
the same identity for the faces of `G^{⊗ (q + 2)} ⊗ X`. -/
private theorem barFaceAux_comp_barFaceAux_of [RightModObj G Y] (q : ℕ)
    (hT : ∀ i j : Fin (q + 1), i ≤ j → barTailFace G X (q + 1) j.succ ≫ barTailFace G X q i =
      barTailFace G X (q + 1) i.castSucc ≫ barTailFace G X q j)
    (i j : Fin (q + 2)) (h : i ≤ j) :
    barFaceAux Y G X (q + 1) j.succ ≫ barFaceAux Y G X q i =
      barFaceAux Y G X (q + 1) i.castSucc ≫ barFaceAux Y G X q j := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, barFaceAux_succ, barFaceAux_zero, barFaceAux_zero]
      erw [barTailFace_succ_zero]
      dsimp only [barTail]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, RightModObj.smul_mul]
      simp [pentagon_inv_assoc]
    | succ j =>
      change Y ◁ G ◁ barTailFace G X q j ≫ (α_ Y G (barTail G X q)).inv ≫
          RightModObj.smul ▷ barTail G X q = ((α_ Y G (barTail G X (q + 1))).inv ≫
          RightModObj.smul ▷ barTail G X (q + 1)) ≫ Y ◁ barTailFace G X q j
      rw [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
    | succ j =>
      rw [← Fin.succ_castSucc, barFaceAux_succ, barFaceAux_succ, barFaceAux_succ,
        barFaceAux_succ]
      erw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        hT i j (Fin.succ_le_succ_iff.mp h)]

/-- The identity `d_i d_{j + 1} = d_j d_i` for `i ≤ j` of the faces of `G^{⊗ (k + 2)} ⊗ X`. -/
theorem barTailFace_comp_barTailFace : ∀ (k : ℕ) (i j : Fin (k + 1)), i ≤ j →
    barTailFace G X (k + 1) j.succ ≫ barTailFace G X k i =
      barTailFace G X (k + 1) i.castSucc ≫ barTailFace G X k j
  | 0, i, j, _ => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    erw [barTailFace_succ_succ, Fin.castSucc_zero, barTailFace_succ_zero, barTailFace_zero_zero]
    dsimp only [barTail]
    simp only [Category.assoc]
    exact ModObj.mul_smul_self_flip (M := G) X
  | m + 1, i, j, h => by
    erw [barTailFace_succ_eq_barFaceAux, barTailFace_succ_eq_barFaceAux,
      barTailFace_succ_eq_barFaceAux, barTailFace_succ_eq_barFaceAux]
    exact barFaceAux_comp_barFaceAux_of G G X m (barTailFace_comp_barTailFace m) i j h

/-- The identity `d_i d_{j + 1} = d_j d_i` for `i ≤ j` of the two-sided bar construction. -/
private theorem barFaceAux_comp_barFaceAux [RightModObj G Y] (q : ℕ) (i j : Fin (q + 2))
    (h : i ≤ j) :
    barFaceAux Y G X (q + 1) j.succ ≫ barFaceAux Y G X q i =
      barFaceAux Y G X (q + 1) i.castSucc ≫ barFaceAux Y G X q j :=
  barFaceAux_comp_barFaceAux_of Y G X q (barTailFace_comp_barTailFace G X q) i j h

/-- The identity `d_i s_i = 𝟙` of `G^{⊗ (k + 1)} ⊗ X`. -/
theorem barTailDegeneracy_comp_barTailFace : ∀ (k : ℕ) (i : Fin (k + 1)),
    barTailDegeneracy G X k i ≫ barTailFace G X k i = 𝟙 _
  | 0, i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    erw [barTailDegeneracy_zero, barTailFace_zero_zero]
    dsimp only [barTail]
    simp
  | m + 1, i => by
    cases i using Fin.cases with
    | zero =>
      erw [barTailDegeneracy_zero, barTailFace_succ_zero]
      dsimp only [barTail]
      simp only [Category.assoc]
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
      simp
    | succ i =>
      erw [barTailDegeneracy_succ_succ, barTailFace_succ_succ,
        ← MonoidalCategory.whiskerLeft_comp, barTailDegeneracy_comp_barTailFace m i,
        MonoidalCategory.whiskerLeft_id]
      rfl

/-- The identity `d_i s_i = 𝟙` of the two-sided bar construction, for all right `G`-objects at
once, as its proof is an induction in which the right `G`-object changes. -/
private theorem barDegeneracyAux_comp_barFaceAux_castSucc_aux :
    ∀ (Z : C) [RightModObj G Z] (q : ℕ) (i : Fin (q + 1)),
    barDegeneracyAux Z G X q i ≫ barFaceAux Z G X q i.castSucc = 𝟙 _
  | Y, _, q, i => by
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, barFaceAux_zero, barDegeneracyAux]
      erw [barTailDegeneracy_zero]
      dsimp only [barTail]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, RightModObj.smul_one]
      simp
    | succ i =>
      match q, i with
      | m + 1, i =>
        rw [← Fin.succ_castSucc, barFaceAux_succ, barDegeneracyAux]
        erw [← MonoidalCategory.whiskerLeft_comp, barTailDegeneracy_succ_succ,
          barTailFace_succ_eq_barFaceAux,
          barDegeneracyAux_comp_barFaceAux_castSucc_aux G m i,
          MonoidalCategory.whiskerLeft_id]

/-- The identity `d_i s_i = 𝟙` of the two-sided bar construction. -/
private theorem barDegeneracyAux_comp_barFaceAux_castSucc [RightModObj G Y] (q : ℕ)
    (i : Fin (q + 1)) :
    barDegeneracyAux Y G X q i ≫ barFaceAux Y G X q i.castSucc = 𝟙 _ :=
  barDegeneracyAux_comp_barFaceAux_castSucc_aux G X Y q i

/-- The identity `d_{i + 1} s_i = 𝟙` of the two-sided bar construction. -/
private theorem barDegeneracyAux_comp_barFaceAux_succ [RightModObj G Y] (q : ℕ)
    (i : Fin (q + 1)) :
    barDegeneracyAux Y G X q i ≫ barFaceAux Y G X q i.succ = 𝟙 _ := by
  rw [barFaceAux_succ, barDegeneracyAux]
  erw [← MonoidalCategory.whiskerLeft_comp, barTailDegeneracy_comp_barTailFace,
    MonoidalCategory.whiskerLeft_id]

/-- The identity `d_{i + 1} s_j = s_j d_i` for `j ≤ i` of `G^{⊗ (k + 1)} ⊗ X`. -/
theorem barTailDegeneracy_comp_barTailFace_of_le : ∀ (k : ℕ) (i j : Fin (k + 1)), j ≤ i →
    barTailDegeneracy G X (k + 1) j.castSucc ≫ barTailFace G X (k + 1) i.succ =
      barTailFace G X k i ≫ barTailDegeneracy G X k j
  | k, i, j, h => by
    cases j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero]
      erw [barTailDegeneracy_zero, barTailDegeneracy_zero, barTailFace_succ_succ]
      change ((λ_ (barTail G X (k + 1))).inv ≫ η ▷ barTail G X (k + 1)) ≫
          G ◁ barTailFace G X k i =
        barTailFace G X k i ≫ (λ_ (barTail G X k)).inv ≫ η ▷ barTail G X k
      rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
    | succ j =>
      match k, i, j with
      | m + 1, i, j =>
        cases i using Fin.cases with
        | zero => exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero j)
        | succ i =>
          rw [← Fin.succ_castSucc]
          erw [barTailDegeneracy_succ_succ, barTailFace_succ_succ, barTailFace_succ_succ,
            barTailDegeneracy_succ_succ,
            ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
            barTailDegeneracy_comp_barTailFace_of_le m i j (Fin.succ_le_succ_iff.mp h)]

/-- The identity `d_{i + 1} s_j = s_j d_i` for `j < i` of the two-sided bar construction. -/
private theorem barDegeneracyAux_comp_barFaceAux_of_gt [RightModObj G Y] (q : ℕ)
    (i : Fin (q + 2)) (j : Fin (q + 1)) (h : j.castSucc < i) :
    barDegeneracyAux Y G X (q + 1) j.castSucc ≫ barFaceAux Y G X (q + 1) i.succ =
      barFaceAux Y G X q i ≫ barDegeneracyAux Y G X q j := by
  cases i using Fin.cases with
  | zero => exact absurd h (Fin.not_lt_zero _)
  | succ i =>
    rw [barFaceAux_succ, barFaceAux_succ, barDegeneracyAux, barDegeneracyAux]
    erw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      barTailDegeneracy_comp_barTailFace_of_le G X q i j (Fin.castSucc_lt_succ_iff.mp h)]

/-- The identity `d_i s_{j + 1} = s_j d_i` for `i ≤ j` of the two-sided bar construction, for
all right `G`-objects at once, as its proof is an induction in which the right `G`-object
changes. -/
private theorem barDegeneracyAux_comp_barFaceAux_of_le_aux :
    ∀ (Z : C) [RightModObj G Z] (q : ℕ) (i : Fin (q + 2)) (j : Fin (q + 1)), i ≤ j.castSucc →
    barDegeneracyAux Z G X (q + 1) j.succ ≫ barFaceAux Z G X (q + 1) i.castSucc =
      barFaceAux Z G X q i ≫ barDegeneracyAux Z G X q j
  | Y, _, q, i, j, h => by
    cases i using Fin.cases with
    | zero =>
      change Y ◁ G ◁ barTailDegeneracy G X q j ≫ (α_ Y G (barTail G X (q + 1))).inv ≫
          RightModObj.smul ▷ barTail G X (q + 1) = ((α_ Y G (barTail G X q)).inv ≫
          RightModObj.smul ▷ barTail G X q) ≫ Y ◁ barTailDegeneracy G X q j
      rw [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]
    | succ i =>
      match q, i, j with
      | 0, i, j =>
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
      | m + 1, i, j =>
        cases j using Fin.cases with
        | zero => exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
        | succ j =>
          rw [← Fin.succ_castSucc, barFaceAux_succ, barFaceAux_succ,
            barDegeneracyAux, barDegeneracyAux]
          erw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
            barTailDegeneracy_succ_succ, barTailDegeneracy_succ_succ,
            barTailFace_succ_eq_barFaceAux, barTailFace_succ_eq_barFaceAux,
            barDegeneracyAux_comp_barFaceAux_of_le_aux G m i j
              (by simpa [Fin.le_def] using h)]
          rfl

/-- The identity `d_i s_{j + 1} = s_j d_i` for `i ≤ j` of the two-sided bar construction. -/
private theorem barDegeneracyAux_comp_barFaceAux_of_le [RightModObj G Y] (q : ℕ)
    (i : Fin (q + 2)) (j : Fin (q + 1)) (h : i ≤ j.castSucc) :
    barDegeneracyAux Y G X (q + 1) j.succ ≫ barFaceAux Y G X (q + 1) i.castSucc =
      barFaceAux Y G X q i ≫ barDegeneracyAux Y G X q j :=
  barDegeneracyAux_comp_barFaceAux_of_le_aux G X Y q i j h

omit [ModObj G X] in
/-- The identity `s_i s_j = s_{j + 1} s_i` for `i ≤ j` of `G^{⊗ k} ⊗ X`. -/
theorem barTailDegeneracy_comp_barTailDegeneracy : ∀ (k : ℕ) (i j : Fin (k + 1)), i ≤ j →
    barTailDegeneracy G X k j ≫ barTailDegeneracy G X (k + 1) i.castSucc =
      barTailDegeneracy G X k i ≫ barTailDegeneracy G X (k + 1) j.succ
  | k, i, j, h => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero]
        erw [barTailDegeneracy_zero, barTailDegeneracy_zero, barTailDegeneracy_succ_succ,
          barTailDegeneracy_zero]
        change ((λ_ (barTail G X k)).inv ≫ η ▷ barTail G X k) ≫
            (λ_ (G ⊗ barTail G X k)).inv ≫ η ▷ (G ⊗ barTail G X k) =
          ((λ_ (barTail G X k)).inv ≫ η ▷ barTail G X k) ≫
            G ◁ ((λ_ (barTail G X k)).inv ≫ η ▷ barTail G X k)
        rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange,
          MonoidalCategory.whiskerLeft_comp]
        monoidal
      | succ j =>
        match k, j with
        | m + 1, j =>
          rw [Fin.castSucc_zero]
          erw [barTailDegeneracy_succ_succ, barTailDegeneracy_zero, barTailDegeneracy_zero,
            barTailDegeneracy_succ_succ, barTailDegeneracy_succ_succ]
          dsimp only [barTail]
          simp only [Category.assoc]
          rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
      | succ j =>
        match k, i, j with
        | m + 1, i, j =>
          rw [← Fin.succ_castSucc]
          erw [barTailDegeneracy_succ_succ, barTailDegeneracy_succ_succ,
            barTailDegeneracy_succ_succ, barTailDegeneracy_succ_succ,
            ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
            barTailDegeneracy_comp_barTailDegeneracy m i j (Fin.succ_le_succ_iff.mp h)]

omit [ModObj G X] in
/-- The identity `s_i s_j = s_{j + 1} s_i` for `i ≤ j` of the two-sided bar construction. -/
private theorem barDegeneracyAux_comp_barDegeneracyAux (q : ℕ) (i j : Fin (q + 1))
    (h : i ≤ j) :
    barDegeneracyAux Y G X q j ≫ barDegeneracyAux Y G X (q + 1) i.castSucc =
      barDegeneracyAux Y G X q i ≫ barDegeneracyAux Y G X (q + 1) j.succ := by
  rw [barDegeneracyAux, barDegeneracyAux, barDegeneracyAux, barDegeneracyAux,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    barTailDegeneracy_comp_barTailDegeneracy G X q i j h]

section OfEq

variable [RightModObj G Y]
  (d : ∀ q : ℕ, Fin (q + 2) → (Y ⊗ barTail G X (q + 1) ⟶ Y ⊗ barTail G X q))
  (s : ∀ q : ℕ, Fin (q + 1) → (Y ⊗ barTail G X q ⟶ Y ⊗ barTail G X (q + 1)))

/-- Maps `d q i` of which the `0`-th is the right action on `Y` and the `(i + 1)`-st is the
`i`-th face of `G^{⊗ (q + 1)} ⊗ X` behind `Y` are the maps `barFaceAux Y G X`. -/
private theorem eq_barFaceAux
    (hd₀ : ∀ q, d q 0 = (α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q)
    (hd : ∀ q (i : Fin (q + 1)), d q i.succ = Y ◁ barTailFace G X q i) :
    d = barFaceAux Y G X := by
  funext q i
  cases i using Fin.cases with
  | zero => exact hd₀ q
  | succ i => exact hd q i

omit [ModObj G X] [RightModObj G Y] in
/-- Maps `s q j` that are the degeneracies of `G^{⊗ q} ⊗ X` behind `Y` are the maps
`barDegeneracyAux Y G X`. -/
private theorem eq_barDegeneracyAux
    (hs : ∀ q (j : Fin (q + 1)), s q j = Y ◁ barTailDegeneracy G X q j) :
    s = barDegeneracyAux Y G X := by
  funext q j
  exact hs q j

/-- The identity `d_i d_{j + 1} = d_j d_i` for `i ≤ j`, for maps `d q i` of which the `0`-th is
the right action of the first copy of `G` on `Y` and the `(i + 1)`-st is the `i`-th face of
`G^{⊗ (q + 1)} ⊗ X` behind `Y`. -/
theorem barFace_comp_barFace_of_eq
    (hd₀ : ∀ q, d q 0 = (α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q)
    (hd : ∀ q (i : Fin (q + 1)), d q i.succ = Y ◁ barTailFace G X q i)
    (q : ℕ) (i j : Fin (q + 2)) (h : i ≤ j) :
    d (q + 1) j.succ ≫ d q i = d (q + 1) i.castSucc ≫ d q j := by
  obtain rfl := eq_barFaceAux Y G X d hd₀ hd
  exact barFaceAux_comp_barFaceAux Y G X q i j h

/-- The identity `d_i s_{j + 1} = s_j d_i` for `i ≤ j`, for such maps `d q i` and for the maps
`s q j` that are the degeneracies of `G^{⊗ q} ⊗ X` behind `Y`. -/
theorem barDegeneracy_comp_barFace_of_le_of_eq
    (hd₀ : ∀ q, d q 0 = (α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q)
    (hd : ∀ q (i : Fin (q + 1)), d q i.succ = Y ◁ barTailFace G X q i)
    (hs : ∀ q (j : Fin (q + 1)), s q j = Y ◁ barTailDegeneracy G X q j)
    (q : ℕ) (i : Fin (q + 2)) (j : Fin (q + 1)) (h : i ≤ j.castSucc) :
    s (q + 1) j.succ ≫ d (q + 1) i.castSucc = d q i ≫ s q j := by
  obtain rfl := eq_barFaceAux Y G X d hd₀ hd
  obtain rfl := eq_barDegeneracyAux Y G X s hs
  exact barDegeneracyAux_comp_barFaceAux_of_le Y G X q i j h

/-- The identity `d_i s_i = 𝟙`, for such maps `d q i` and `s q j`. -/
theorem barDegeneracy_comp_barFace_castSucc_of_eq
    (hd₀ : ∀ q, d q 0 = (α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q)
    (hd : ∀ q (i : Fin (q + 1)), d q i.succ = Y ◁ barTailFace G X q i)
    (hs : ∀ q (j : Fin (q + 1)), s q j = Y ◁ barTailDegeneracy G X q j)
    (q : ℕ) (i : Fin (q + 1)) :
    s q i ≫ d q i.castSucc = 𝟙 _ := by
  obtain rfl := eq_barFaceAux Y G X d hd₀ hd
  obtain rfl := eq_barDegeneracyAux Y G X s hs
  exact barDegeneracyAux_comp_barFaceAux_castSucc Y G X q i

/-- The identity `d_{i + 1} s_i = 𝟙`, for such maps `d q i` and `s q j`. -/
theorem barDegeneracy_comp_barFace_succ_of_eq
    (hd₀ : ∀ q, d q 0 = (α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q)
    (hd : ∀ q (i : Fin (q + 1)), d q i.succ = Y ◁ barTailFace G X q i)
    (hs : ∀ q (j : Fin (q + 1)), s q j = Y ◁ barTailDegeneracy G X q j)
    (q : ℕ) (i : Fin (q + 1)) :
    s q i ≫ d q i.succ = 𝟙 _ := by
  obtain rfl := eq_barFaceAux Y G X d hd₀ hd
  obtain rfl := eq_barDegeneracyAux Y G X s hs
  exact barDegeneracyAux_comp_barFaceAux_succ Y G X q i

/-- The identity `d_{i + 1} s_j = s_j d_i` for `j < i`, for such maps `d q i` and `s q j`. -/
theorem barDegeneracy_comp_barFace_of_gt_of_eq
    (hd₀ : ∀ q, d q 0 = (α_ Y G (barTail G X q)).inv ≫ RightModObj.smul ▷ barTail G X q)
    (hd : ∀ q (i : Fin (q + 1)), d q i.succ = Y ◁ barTailFace G X q i)
    (hs : ∀ q (j : Fin (q + 1)), s q j = Y ◁ barTailDegeneracy G X q j)
    (q : ℕ) (i : Fin (q + 2)) (j : Fin (q + 1)) (h : j.castSucc < i) :
    s (q + 1) j.castSucc ≫ d (q + 1) i.succ = d q i ≫ s q j := by
  obtain rfl := eq_barFaceAux Y G X d hd₀ hd
  obtain rfl := eq_barDegeneracyAux Y G X s hs
  exact barDegeneracyAux_comp_barFaceAux_of_gt Y G X q i j h

omit [ModObj G X] [RightModObj G Y] in
/-- The identity `s_i s_j = s_{j + 1} s_i` for `i ≤ j`, for maps `s q j` that are the
degeneracies of `G^{⊗ q} ⊗ X` behind `Y`. -/
theorem barDegeneracy_comp_barDegeneracy_of_eq
    (hs : ∀ q (j : Fin (q + 1)), s q j = Y ◁ barTailDegeneracy G X q j)
    (q : ℕ) (i j : Fin (q + 1)) (h : i ≤ j) :
    s q j ≫ s (q + 1) i.castSucc = s q i ≫ s (q + 1) j.succ := by
  obtain rfl := eq_barDegeneracyAux Y G X s hs
  exact barDegeneracyAux_comp_barDegeneracyAux Y G X q i j h

end OfEq

end CategoryTheory.MonObj

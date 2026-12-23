import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Spine

/-!
# Points of a collage over chains of at most four elements

The cells of a collage over the steps of a chain of two, three or four elements are those of a
point, and morphisms between such cells are those of a morphism of points.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.chainPair`, `ComparisonTheorems.TCPresentation.chainTriple` and
  `ComparisonTheorems.TCPresentation.chainQuadruple`: the chains of two, three and four elements.
* `ComparisonTheorems.TCPresentation.isEquivalence_cellFunctor`: points over a chain of two elements are
  cells.
-/

universe w

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation

section Chains

variable {Q : Type} [Preorder Q] {a b c d : Q}

/-- The chain of two elements. -/
def chainPair (h : a ≤ b) : Fin 2 →o Q where
  toFun := ![a, b]
  monotone' := Fin.monotone_iff_le_succ.2 fun t => by fin_cases t; exact h

/-- The chain of three elements. -/
def chainTriple (h : a ≤ b) (h' : b ≤ c) : Fin 3 →o Q where
  toFun := ![a, b, c]
  monotone' := Fin.monotone_iff_le_succ.2 fun t => by
    fin_cases t
    exacts [h, h']

/-- The chain of four elements. -/
def chainQuadruple (h : a ≤ b) (h' : b ≤ c) (h'' : c ≤ d) : Fin 4 →o Q where
  toFun := ![a, b, c, d]
  monotone' := Fin.monotone_iff_le_succ.2 fun t => by
    fin_cases t
    exacts [h, h', h'']

/-- Every monotone map from two elements is a chain of two elements. -/
theorem exists_eq_chainPair (s : Fin 2 →o Q) : ∃ (a b : Q) (h : a ≤ b), s = chainPair h :=
  ⟨_, _, s.monotone (zero_le_one (α := Fin 2)),
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)⟩

/-- The first two of three indices are in order. -/
theorem zero_le_one_three : (0 : Fin 3) ≤ 1 := by decide

/-- The last two of three indices are in order. -/
theorem one_le_two_three : (1 : Fin 3) ≤ 2 := by decide

/-- The first two of four indices are in order. -/
theorem zero_le_one_four : (0 : Fin 4) ≤ 1 := by decide

/-- The middle two of four indices are in order. -/
theorem one_le_two_four : (1 : Fin 4) ≤ 2 := by decide

/-- The last two of four indices are in order. -/
theorem two_le_three_four : (2 : Fin 4) ≤ 3 := by decide

/-- Every monotone map from three elements is a chain of three elements. -/
theorem exists_eq_chainTriple (s : Fin 3 →o Q) :
    ∃ (a b c : Q) (h : a ≤ b) (h' : b ≤ c), s = chainTriple h h' :=
  ⟨_, _, _, s.monotone zero_le_one_three, s.monotone one_le_two_three,
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)⟩

end Chains

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B : Collage k P}

/-- A cell over the step of a chain of two elements is that of a point. -/
theorem exists_cell_eq (y : Fin 2 →o P)
    (X : B.Cell (y 0) (y 1) (y.monotone (zero_le_one (α := Fin 2)))) :
    ∃ e : CollagePoint (B.restrict y), e.cell 0 1 zero_le_one = X := by
  obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict y) (Fin.cons X Fin.elim0)
  exact ⟨e, congrFun he 0⟩

/-- Cells over the steps of a chain of three elements are those of a point. -/
theorem exists_cell_eq₂ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    (Y : B.Cell j l h') : ∃ e : CollagePoint (B.restrict (chainTriple h h')),
      e.cell 0 1 zero_le_one_three = X ∧ e.cell 1 2 one_le_two_three = Y := by
  obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict (chainTriple h h'))
    (Fin.cons X (Fin.cons Y Fin.elim0))
  exact ⟨e, congrFun he 0, congrFun he 1⟩

/-- Cells over the steps of a chain of four elements are those of a point. -/
theorem exists_cell_eq₃ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : B.Cell i j h) (Y : B.Cell j l h') (Z : B.Cell l p h'') :
    ∃ e : CollagePoint (B.restrict (chainQuadruple h h' h'')), e.cell 0 1 zero_le_one_four = X ∧
      e.cell 1 2 one_le_two_four = Y ∧ e.cell 2 3 two_le_three_four = Z := by
  obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict (chainQuadruple h h' h''))
    (Fin.cons X (Fin.cons Y (Fin.cons Z Fin.elim0)))
  exact ⟨e, congrFun he 0, congrFun he 1, congrFun he 2⟩

/-- A morphism between cells over the step of a chain of two elements is that of a morphism of
points. -/
theorem exists_app_eq {y : Fin 2 →o P} (e e' : CollagePoint (B.restrict y))
    (f : e.cell 0 1 zero_le_one ⟶ e'.cell 0 1 zero_le_one) :
    ∃ u : e ⟶ e', u.app 0 1 zero_le_one = f := by
  obtain ⟨u, hu⟩ := (spine (B.restrict y)).map_surjective
    (show (spine (B.restrict y)).obj e ⟶ (spine (B.restrict y)).obj e' from Fin.cons f Fin.rec0)
  exact ⟨u, congrFun hu 0⟩

/-- Morphisms between cells over the steps of a chain of three elements are those of a morphism of
points. -/
theorem exists_app_eq₂ {y : Fin 3 →o P} (e e' : CollagePoint (B.restrict y))
    (f : e.cell 0 1 zero_le_one_three ⟶ e'.cell 0 1 zero_le_one_three)
    (g : e.cell 1 2 one_le_two_three ⟶ e'.cell 1 2 one_le_two_three) :
    ∃ u : e ⟶ e', u.app 0 1 zero_le_one_three = f ∧ u.app 1 2 one_le_two_three = g := by
  obtain ⟨u, hu⟩ := (spine (B.restrict y)).map_surjective
    (show (spine (B.restrict y)).obj e ⟶ (spine (B.restrict y)).obj e' from
      Fin.cons f (Fin.cons g Fin.rec0))
  exact ⟨u, congrFun hu 0, congrFun hu 1⟩

/-- There are points over each element. -/
theorem exists_point (B : Collage k P) (i : P) :
    Nonempty (CollagePoint (B.restrict (OrderHom.const (Fin 1) i))) :=
  let ⟨e, _⟩ := exists_spine_eq (B := B.restrict (OrderHom.const (Fin 1) i)) Fin.rec0
  ⟨e⟩

/-- There are morphisms between any two points over an element. -/
theorem exists_hom {i : P} (e e' : CollagePoint (B.restrict (OrderHom.const (Fin 1) i))) :
    Nonempty (e ⟶ e') :=
  let ⟨u, _⟩ := (spine (B.restrict (OrderHom.const (Fin 1) i))).map_surjective
    (show (spine (B.restrict (OrderHom.const (Fin 1) i))).obj e ⟶
      (spine (B.restrict (OrderHom.const (Fin 1) i))).obj e' from Fin.rec0)
  ⟨u⟩

/-- Points over a chain of two elements are cells. -/
theorem isEquivalence_cellFunctor (B : Collage k P) (y : Fin 2 →o P) :
    (cellFunctor (B.restrict y) 0 1 zero_le_one).IsEquivalence where
  faithful := ⟨fun {e e'} u v h => (spine (B.restrict y)).map_injective
    (funext fun t => by
      obtain rfl : t = 0 := Subsingleton.elim _ _
      exact h)⟩
  full := ⟨fun {e e'} f => exists_app_eq e e' f⟩
  essSurj := ⟨fun X => let ⟨e, he⟩ := exists_cell_eq y X; ⟨e, ⟨eqToIso he⟩⟩⟩

end ComparisonTheorems.TCPresentation

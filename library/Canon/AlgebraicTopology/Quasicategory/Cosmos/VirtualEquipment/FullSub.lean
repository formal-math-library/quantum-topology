import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment

universe w v u

namespace CategoryTheory

namespace VirtualDoubleCategory

section General

variable {C : Type u} [Category.{v} C] {Hor : C → C → Type w}
  {Cell : ∀ {a b c d : C}, HorPath Hor a b → (a ⟶ c) → (b ⟶ d) → Hor c d → Type w}

/-- Appending a cell to two rows that agree up to a change of their horizontal source gives rows
that agree up to the same change.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.snoc_heq {a b b' c d d' : C} {S S' : HorPath Hor a b} (hS : S = S')
    {P : HorPath Hor b b'} {T T' : HorPath Hor c d} (hT : T = T') {F : Hor d d'} {f : a ⟶ c}
    {g : b ⟶ d} {h : b' ⟶ d'} {ρ : Row Cell S f g T} {ρ' : Row Cell S' f g T'} (hρ : HEq ρ ρ')
    (α : Cell P g h F) : HEq (ρ.snoc α) (ρ'.snoc α) := by
  subst hS hT
  cases eq_of_heq hρ
  rfl

/-- Concatenation of rows respects changes of the horizontal sources and targets of both rows.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.append_heq {a b c d b' d' : C} {S₁ S₂ : HorPath Hor a b} {T₁ T₂ : HorPath Hor c d}
    {f : a ⟶ c} {g : b ⟶ d} {ρ₁ : Row Cell S₁ f g T₁} {ρ₂ : Row Cell S₂ f g T₂} (hS : S₁ = S₂)
    (hT : T₁ = T₂) (h : HEq ρ₁ ρ₂) {S₁' S₂' : HorPath Hor b b'} {T₁' T₂' : HorPath Hor d d'}
    {k : b' ⟶ d'} {ρ₁' : Row Cell S₁' g k T₁'} {ρ₂' : Row Cell S₂' g k T₂'} (hS' : S₁' = S₂')
    (hT' : T₁' = T₂') (h' : HEq ρ₁' ρ₂') : HEq (ρ₁.append ρ₁') (ρ₂.append ρ₂') := by
  subst hS hT hS' hT'
  cases eq_of_heq h
  cases eq_of_heq h'
  rfl

/-- Appending a row that ends in a cell `α` is appending the shorter row and then `α`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.append_snoc_heq {a b c d b' d' b'' d'' : C} {S : HorPath Hor a b}
    {T : HorPath Hor c d} {f : a ⟶ c} {g : b ⟶ d} (ρ : Row Cell S f g T) {S' : HorPath Hor b b'}
    {T' : HorPath Hor d d'} {h : b' ⟶ d'} (ρ' : Row Cell S' g h T') {P : HorPath Hor b' b''}
    {F : Hor d' d''} {k : b'' ⟶ d''} (α : Cell P h k F) :
    HEq (ρ.append (ρ'.snoc α)) ((ρ.append ρ').snoc α) := by
  rw [Row.append.eq_2]
  exact eqRec_heq_iff.2 HEq.rfl

/-- Flattening a row of rows respects a change of the row below and of the horizontal sources.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.flatten_heq {a b c d : C} {S S' : HorPath Hor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath Hor c d} {ρ : Row Cell S f g T} {ρ' : Row Cell S' f g T} {a' b' : C}
    {R R' : HorPath Hor a' b'} {k : a' ⟶ a} {l : b' ⟶ b} (hS : S = S') (hρ : HEq ρ ρ')
    (hR : R = R') {σ : Rows ρ R k l} {σ' : Rows ρ' R' k l} (h : HEq σ σ') :
    HEq σ.flatten σ'.flatten := by
  subst hS hR
  cases eq_of_heq hρ
  cases eq_of_heq h
  rfl

/-- Composing along a row of rows respects a change of the row below and of the sources.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.map_heq (comp : ∀ {a b c d c' d' : C} {S : HorPath Hor a b} {T : HorPath Hor c d}
      {k : a ⟶ c} {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : Hor c' d'},
      Cell T f g G → Row Cell S k l T → Cell S (k ≫ f) (l ≫ g) G)
    {a b c d : C} {S S' : HorPath Hor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath Hor c d} {ρ : Row Cell S f g T} {ρ' : Row Cell S' f g T} {a' b' : C}
    {R R' : HorPath Hor a' b'} {k : a' ⟶ a} {l : b' ⟶ b} (hS : S = S') (hρ : HEq ρ ρ')
    (hR : R = R') {σ : Rows ρ R k l} {σ' : Rows ρ' R' k l} (h : HEq σ σ') :
    HEq (σ.map comp) (σ'.map comp) := by
  subst hS hR
  cases eq_of_heq hρ
  cases eq_of_heq h
  rfl

/-- Transport of a row of rows along a change of the row below it and of its horizontal source.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def Rows.castRow {a b c d : C} {S S' : HorPath Hor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath Hor c d} {ρ : Row Cell S f g T} {ρ' : Row Cell S' f g T} {a' b' : C}
    {R R' : HorPath Hor a' b'} {k : a' ⟶ a} {l : b' ⟶ b} (hS : S = S') (hρ : HEq ρ ρ')
    (hR : R = R') (σ : Rows ρ R k l) : Rows ρ' R' k l := by
  subst hS hR
  exact cast (congrArg (fun x => Rows x R k l) (eq_of_heq hρ)) σ

/-- The transported row of rows is the same row of rows, up to the change of its indices.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.castRow_heq {a b c d : C} {S S' : HorPath Hor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath Hor c d} {ρ : Row Cell S f g T} {ρ' : Row Cell S' f g T} {a' b' : C}
    {R R' : HorPath Hor a' b'} {k : a' ⟶ a} {l : b' ⟶ b} (hS : S = S') (hρ : HEq ρ ρ')
    (hR : R = R') (σ : Rows ρ R k l) : HEq (Rows.castRow hS hρ hR σ) σ := by
  subst hS hR
  exact cast_heq _ _

end General

variable {C : Type u} [Category.{v} C] (D : VirtualDoubleCategory.{w} C)

/-- `D.comp` respects changes of the source of the outer cell and of the row.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem comp_heq {a b c d c' d' : C} {S S' : HorPath D.Hor a b} {T T' : HorPath D.Hor c d}
    {k : a ⟶ c} {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : D.Hor c' d'} (hS : S = S')
    (hT : T = T') {γ : D.Cell T f g G} {γ' : D.Cell T' f g G} (hγ : HEq γ γ')
    {ρ : Row D.Cell S k l T} {ρ' : Row D.Cell S' k l T'} (hρ : HEq ρ ρ') :
    HEq (D.comp γ ρ) (D.comp γ' ρ') := by
  subst hS hT
  cases eq_of_heq hγ
  cases eq_of_heq hρ
  rfl

/-- The horizontal arrows `a ⇸ b` of `D` that lie in the class `W`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
abbrev FullSubHor (W : ∀ ⦃a b : C⦄, D.Hor a b → Prop) (a b : C) : Type w :=
  {E : D.Hor a b // W E}

variable {D} {W : ∀ ⦃a b : C⦄, D.Hor a b → Prop}

/-- The underlying compatible sequence of horizontal arrows of `D` of a compatible sequence of
arrows of the class `W` (same arrows, same order).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def forgetPath {a : C} : ∀ {b : C}, HorPath (FullSubHor D W) a b → HorPath D.Hor a b
  | _, .nil => .nil
  | _, .cons P E => (forgetPath P).cons (Subtype.val E)

/-- `forgetPath` turns concatenation into concatenation.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem forgetPath_comp {a b : C} (P : HorPath (FullSubHor D W) a b) :
    ∀ {c : C} (Q : HorPath (FullSubHor D W) b c),
      forgetPath (P.comp Q) = (forgetPath P).comp (forgetPath Q)
  | _, .nil => rfl
  | _, .cons Q E => congrArg (fun X => Quiver.Path.cons (V := HorQuiver D.Hor) X
      (show FullSubHor D W _ _ from E).1) (forgetPath_comp P Q)

variable (D W) in
/-- The cells of the full sub-virtual double category: all cells of `D` between the underlying
arrows.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
abbrev FullSubCell {a b c d : C} (P : HorPath (FullSubHor D W) a b) (f : a ⟶ c) (g : b ⟶ d)
    (F : FullSubHor D W c d) : Type w :=
  D.Cell (forgetPath P) f g F.1

/-- The underlying row of cells of `D` of a row of cells between arrows of the class `W`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def Row.forgetSub : ∀ {a b c d : C} {S : HorPath (FullSubHor D W) a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath (FullSubHor D W) c d}, Row (FullSubCell D W) S f g T →
      Row D.Cell (forgetPath S) f g (forgetPath T) :=
  fun ρ => match ρ with
  | .nil f => .nil f
  | .snoc (S := S) (P := P) ρ α =>
    cast (congrArg (fun X => Row D.Cell X _ _ _) (forgetPath_comp S P).symm)
      ((Row.forgetSub ρ).snoc α)

/-- The underlying row of a row ending in `α` is the underlying row of the shorter one, then `α`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.forgetSub_snoc_heq {a b b' c d d' : C} {S : HorPath (FullSubHor D W) a b}
    {P : HorPath (FullSubHor D W) b b'} {T : HorPath (FullSubHor D W) c d}
    {F : FullSubHor D W d d'} {f : a ⟶ c} {g : b ⟶ d} {h : b' ⟶ d'}
    (ρ : Row (FullSubCell D W) S f g T) (α : FullSubCell D W P g h F) :
    HEq (Row.forgetSub (ρ.snoc α)) ((Row.forgetSub ρ).snoc (Cell := D.Cell) α) :=
  cast_heq _ _

/-- `Row.forgetSub` respects a change of the horizontal source.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.forgetSub_heq {a b c d : C} {S S' : HorPath (FullSubHor D W) a b} {f : a ⟶ c}
    {g : b ⟶ d} {T : HorPath (FullSubHor D W) c d} (hS : S = S')
    {ρ : Row (FullSubCell D W) S f g T} {ρ' : Row (FullSubCell D W) S' f g T} (h : HEq ρ ρ') :
    HEq (Row.forgetSub ρ) (Row.forgetSub ρ') := by
  subst hS
  cases eq_of_heq h
  rfl

/-- The underlying row of a concatenation is the concatenation of the underlying rows.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.forgetSub_append {a b c d : C} {S : HorPath (FullSubHor D W) a b}
    {T : HorPath (FullSubHor D W) c d} {f : a ⟶ c} {g : b ⟶ d}
    (ρ : Row (FullSubCell D W) S f g T) :
    ∀ {b' d' : C} {S' : HorPath (FullSubHor D W) b b'} {T' : HorPath (FullSubHor D W) d d'}
      {h : b' ⟶ d'} (ρ' : Row (FullSubCell D W) S' g h T'),
      HEq (Row.forgetSub (ρ.append ρ')) ((Row.forgetSub ρ).append (Row.forgetSub ρ'))
  | _, _, _, _, _, .nil _ => HEq.rfl
  | _, _, _, _, _, .snoc (S := S') (P := P) ρ' α => by
    refine (Row.forgetSub_heq (Quiver.Path.comp_assoc S S' P).symm
      (Row.append_snoc_heq ρ ρ' α)).trans ?_
    refine (Row.forgetSub_snoc_heq (ρ.append ρ') α).trans ?_
    refine (Row.snoc_heq (forgetPath_comp S S') (forgetPath_comp T _)
      (Row.forgetSub_append ρ ρ') α).trans ?_
    refine (Row.append_snoc_heq (Row.forgetSub ρ) (Row.forgetSub ρ') (Cell := D.Cell)
      α).symm.trans ?_
    exact Row.append_heq rfl rfl HEq.rfl (forgetPath_comp S' P).symm rfl
      (Row.forgetSub_snoc_heq ρ' α).symm

/-- The underlying row of the identity row on `P` is the identity row on the underlying sequence.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.forgetSub_id {a : C} : ∀ {b : C} (P : HorPath (FullSubHor D W) a b),
    Row.forgetSub (Row.id (Cell := FullSubCell D W) (fun F => D.id F.1) P) =
      Row.id D.id (forgetPath P)
  | _, .nil => rfl
  | _, .cons P F => by
    refine eq_of_heq ((Row.forgetSub_snoc_heq
      (Row.id (Cell := FullSubCell D W) (fun F => D.id F.1) P)
      (show FullSubCell D W (.cons .nil F) (𝟙 _) (𝟙 _) F from D.id F.1)).trans ?_)
    exact Row.snoc_heq rfl rfl (heq_of_eq (Row.forgetSub_id P)) (D.id F.1)

/-- The underlying rows of a row of rows over a row of cells between arrows of `W`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def Rows.forgetSub : ∀ {a b c d : C} {S : HorPath (FullSubHor D W) a b} {f : a ⟶ c}
    {g : b ⟶ d} {T : HorPath (FullSubHor D W) c d} {ρ : Row (FullSubCell D W) S f g T}
    {a' b' : C} {R : HorPath (FullSubHor D W) a' b'} {k : a' ⟶ a} {l : b' ⟶ b},
    Rows ρ R k l → Rows (Row.forgetSub ρ) (forgetPath R) k l :=
  fun σ => match σ with
  | .nil k => .nil k
  | .snoc (S := S) (P := P) (ρ := ρ) (β := β) (R := R) (R' := R') σ τ =>
    Rows.castRow (forgetPath_comp S P).symm (Row.forgetSub_snoc_heq ρ β).symm
      (forgetPath_comp R R').symm ((Rows.forgetSub σ).snoc (Row.forgetSub τ))

/-- The underlying row of a flattened row of rows is the flattening of the underlying rows.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.forgetSub_flatten : ∀ {a b c d : C} {S : HorPath (FullSubHor D W) a b}
    {f : a ⟶ c} {g : b ⟶ d} {T : HorPath (FullSubHor D W) c d}
    {ρ : Row (FullSubCell D W) S f g T} {a' b' : C} {R : HorPath (FullSubHor D W) a' b'}
    {k : a' ⟶ a} {l : b' ⟶ b} (σ : Rows ρ R k l),
    Row.forgetSub σ.flatten = (Rows.forgetSub σ).flatten
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .snoc (S := S) (P := P) (ρ := ρ) (β := β)
      (R := R) (R' := R') σ τ => by
    refine eq_of_heq ((Row.forgetSub_append σ.flatten τ).trans ?_)
    refine (heq_of_eq (congrArg (fun x => Row.append x (Row.forgetSub τ))
      (Rows.forgetSub_flatten σ))).trans ?_
    exact (Rows.flatten_heq (forgetPath_comp S P).symm (Row.forgetSub_snoc_heq ρ β).symm
      (forgetPath_comp R R').symm (Rows.castRow_heq _ _ _
        ((Rows.forgetSub σ).snoc (Row.forgetSub τ))).symm)

/-- The underlying row of a row composed along a row of rows is the composite, in `D`, along the
underlying rows.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.forgetSub_map : ∀ {a b c d : C} {S : HorPath (FullSubHor D W) a b}
    {f : a ⟶ c} {g : b ⟶ d} {T : HorPath (FullSubHor D W) c d}
    {ρ : Row (FullSubCell D W) S f g T} {a' b' : C} {R : HorPath (FullSubHor D W) a' b'}
    {k : a' ⟶ a} {l : b' ⟶ b} (σ : Rows ρ R k l),
    Row.forgetSub (Rows.map (Cell := FullSubCell D W) (fun γ ρ => D.comp γ (Row.forgetSub ρ)) σ) =
      (Rows.forgetSub σ).map D.comp
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .snoc (S := S) (P := P) (ρ := ρ) (β := β)
      (R := R) (R' := R') σ τ => by
    refine eq_of_heq ((Row.forgetSub_snoc_heq _ _).trans ?_)
    refine (Row.snoc_heq rfl rfl (heq_of_eq (Rows.forgetSub_map σ)) _).trans ?_
    exact (Rows.map_heq D.comp (forgetPath_comp S P).symm (Row.forgetSub_snoc_heq ρ β).symm
      (forgetPath_comp R R').symm (Rows.castRow_heq _ _ _
        ((Rows.forgetSub σ).snoc (Row.forgetSub τ))).symm)

variable (D W) in
/-- The full sub-virtual double category of `D` on a class `W` of horizontal arrows: the objects
and vertical arrows of `D`, the horizontal arrows of `W`, and as cells `P ⇒ F` over `f`, `g` all
cells of `D` from the underlying sequence of `P` to `F`, composed and with identities as in `D`.
No closure of `W` is assumed: composites in `D` of arrows of `W` need not lie in `W`, and then the
sequence may have no composite here; when they do lie in `W` they stay composites
(`isComposite_fullSub`). Riehl–Verity take a horizontal bicategory on a class of composable
modules; this is the virtual double category over which its data are chosen.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.4.12.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.1.9; Kawase, Double categories of profunctors, arXiv:2504.11099, Definition 2.10.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def fullSub : VirtualDoubleCategory.{w} C where
  Hor := FullSubHor D W
  Cell := FullSubCell D W
  comp γ ρ := D.comp γ (Row.forgetSub ρ)
  id F := D.id F.1
  id_comp := fun {_ _ _ _ P _ f _} α =>
    (comp_heq D (forgetPath_comp .nil P) rfl HEq.rfl
      (Row.forgetSub_snoc_heq (Row.nil f) α)).trans (D.id_comp α)
  comp_id := fun {_ _ _ _ P _ _ _} α =>
    (heq_of_eq (congrArg (D.comp α) (Row.forgetSub_id P))).trans (D.comp_id α)
  assoc := fun {_ _ _ _ _ _ _ _ _ _ _ _ _} γ ρ {_ _ _ _ _} σ =>
    (heq_of_eq (congrArg (D.comp (D.comp γ (Row.forgetSub ρ))) (Rows.forgetSub_flatten σ))).trans
      ((D.assoc γ (Row.forgetSub ρ) (Rows.forgetSub σ)).trans
        (heq_of_eq (congrArg (D.comp γ) (Rows.forgetSub_map σ)).symm))

/-- A cell of `D` exhibiting `E` (an arrow of `W`) as a composite in `D` of a sequence of arrows
of `W` exhibits it as a composite in the full sub-virtual double category on `W`: composites
restrict. So chosen units and binary composites of `D` that lie in `W` are chosen units and
binary composites of `D.fullSub W`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.1.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.3.2; Observation 4.3.5; Arkor, McDermott, The formal theory of
relative monads, arXiv:2302.14014, 2.1.1; Kawase, Double categories of profunctors,
arXiv:2504.11099, Definition 2.10.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem isComposite_fullSub {a b : C} {Es : HorPath (FullSubHor D W) a b}
    {E : FullSubHor D W a b} (μ : D.GlobularCell (forgetPath Es) E.1) (hμ : D.IsComposite μ) :
    (D.fullSub W).IsComposite (Es := Es) (E := E) μ := by
  intro x y x' y' S T H f g α
  have pS : forgetPath ((S.comp Es).comp T) =
      ((forgetPath S).comp (forgetPath Es)).comp (forgetPath T) :=
    (forgetPath_comp (S.comp Es) T).trans
      (congrArg (fun X => X.comp (forgetPath T)) (forgetPath_comp S Es))
  have pS₁ : forgetPath ((S.comp (.cons .nil E)).comp T) =
      ((forgetPath S).comp (.cons .nil E.1)).comp (forgetPath T) :=
    (forgetPath_comp (S.comp (.cons .nil E)) T).trans
      (congrArg (fun X => X.comp (forgetPath T)) (forgetPath_comp S (.cons .nil E)))
  have pR : forgetPath ((S.comp (Quiver.Path.comp .nil Es)).comp T) =
      ((forgetPath S).comp (Quiver.Path.comp .nil (forgetPath Es))).comp (forgetPath T) :=
    (forgetPath_comp (S.comp (Quiver.Path.comp .nil Es)) T).trans
      (congrArg (fun X => X.comp (forgetPath T))
        ((forgetPath_comp S (Quiver.Path.comp .nil Es)).trans
          (congrArg (fun X => (forgetPath S).comp X) (forgetPath_comp .nil Es))))
  have key : HEq (Row.forgetSub (((Row.id (Cell := FullSubCell D W) (fun F => D.id F.1) S).append
      ((Row.nil (𝟙 a)).snoc (Cell := FullSubCell D W) μ)).append
        (Row.id (Cell := FullSubCell D W) (fun F => D.id F.1) T)))
      (((Row.id D.id (forgetPath S)).append ((Row.nil (𝟙 a)).snoc μ)).append
        (Row.id D.id (forgetPath T))) := by
    have k₁ : HEq (Row.forgetSub ((Row.id (Cell := FullSubCell D W) (fun F => D.id F.1) S).append
        ((Row.nil (𝟙 a)).snoc (Cell := FullSubCell D W) μ)))
        ((Row.id D.id (forgetPath S)).append ((Row.nil (𝟙 a)).snoc μ)) :=
      (Row.forgetSub_append _ _).trans (Row.append_heq rfl rfl (heq_of_eq (Row.forgetSub_id S))
        (forgetPath_comp .nil Es) rfl (Row.forgetSub_snoc_heq (Row.nil (𝟙 a)) μ))
    exact (Row.forgetSub_append _ _).trans (Row.append_heq
      ((forgetPath_comp S (Quiver.Path.comp .nil Es)).trans
        (congrArg (fun X => (forgetPath S).comp X) (forgetPath_comp .nil Es)))
      (forgetPath_comp S (.cons .nil E)) k₁ rfl rfl (heq_of_eq (Row.forgetSub_id T)))
  obtain ⟨β, hβ, huniq⟩ := hμ (forgetPath S) (forgetPath T)
    (cast (congrArg (fun P => D.Cell P f g H.1) pS) α)
  refine ⟨cast (congrArg (fun P => D.Cell P f g H.1) pS₁.symm) β, ?_, fun β' hβ' => ?_⟩
  · exact ((comp_heq D pR pS₁ (cast_heq _ _) key).trans hβ).trans (cast_heq _ _)
  · have e := huniq (cast (congrArg (fun P => D.Cell P f g H.1) pS₁) β')
      (((comp_heq D pR.symm pS₁.symm (cast_heq _ β') key.symm).trans
        (show HEq (D.comp β' _) α from hβ')).trans (cast_heq _ _).symm)
    exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq e).trans (cast_heq _ _).symm))

/-- The chosen unit `U a` of `D`, when it lies in the class `W`, as a chosen unit (composite of the
empty sequence) of the full sub-virtual double category on `W`: same arrow, same nullary cell.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def Composite.restrictUnit {a : C} (c : D.Composite (.nil : HorPath D.Hor a a)) (hc : W c.obj) :
    (D.fullSub W).Composite (.nil : HorPath (FullSubHor D W) a a) where
  obj := ⟨c.obj, hc⟩
  cell := c.cell
  isComposite := isComposite_fullSub (Es := .nil) (E := ⟨c.obj, hc⟩) c.cell c.isComposite

/-- A chosen composite `E₁ ⊗ E₂` of `D` of two arrows of `W`, when it lies in `W`, as a chosen
composite of the full sub-virtual double category on `W`: same arrow, same binary cell.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Observation 4.1.9; Riehl, Verity, Infinity category theory from scratch,
Definition 4.3.3; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def Composite.restrictBinary {a b c : C} {E₁ : FullSubHor D W a b} {E₂ : FullSubHor D W b c}
    (m : D.Composite (.cons (.cons .nil E₁.1) E₂.1)) (hm : W m.obj) :
    (D.fullSub W).Composite (.cons (.cons .nil E₁) E₂ : HorPath (FullSubHor D W) a c) where
  obj := ⟨m.obj, hm⟩
  cell := m.cell
  isComposite := isComposite_fullSub (Es := .cons (.cons .nil E₁) E₂) (E := ⟨m.obj, hm⟩) m.cell
    m.isComposite

/-- `D.comp` respects changes of all indices of the outer cell and of the row.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem comp_heq_vert {a b c d c' d' : C} {S S' : HorPath D.Hor a b} {T T' : HorPath D.Hor c d}
    {k k' : a ⟶ c} {l l' : b ⟶ d} {f f' : c ⟶ c'} {g g' : d ⟶ d'} {G : D.Hor c' d'}
    (hS : S = S') (hT : T = T') (hk : k = k') (hl : l = l') (hf : f = f') (hg : g = g')
    {γ : D.Cell T f g G} {γ' : D.Cell T' f' g' G} (hγ : HEq γ γ')
    {ρ : Row D.Cell S k l T} {ρ' : Row D.Cell S' k' l' T'} (hρ : HEq ρ ρ') :
    HEq (D.comp γ ρ) (D.comp γ' ρ') := by
  subst hS hT hk hl hf hg
  cases eq_of_heq hγ
  cases eq_of_heq hρ
  rfl

/-- A one-cell row respects changes of the vertical arrows and of the cell.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.nil_snoc_heq {a b c d : C} {P P' : HorPath D.Hor a b} {F : D.Hor c d}
    {k k' : a ⟶ c} {l l' : b ⟶ d} (hP : P = P') (hk : k = k') (hl : l = l')
    {α : D.Cell P k l F} {α' : D.Cell P' k' l' F} (h : HEq α α') :
    HEq ((Row.nil k).snoc α) ((Row.nil k').snoc α') := by
  subst hP hk hl
  cases eq_of_heq h
  rfl

variable {a b : C} {Es : HorPath D.Hor a b}

/-- The row `(id_∅, μ, id_∅)` of the universal property of a composite, with empty contexts, is
the one-cell row `μ`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.emptyContextRow_heq {E : D.Hor a b} (μ : D.GlobularCell Es E) :
    HEq (((Row.id D.id (.nil : HorPath D.Hor a a)).append ((Row.nil (𝟙 a)).snoc μ)).append
      (Row.id D.id (.nil : HorPath D.Hor b b))) ((Row.nil (𝟙 a)).snoc μ) :=
  Row.append_snoc_heq (Row.nil (𝟙 a)) (Row.nil (𝟙 a)) μ

/-- The comparison cell `E ⇒ E'` between two composites `μ : Es ⇒ E`, `μ' : Es ⇒ E'` of the same
sequence: the horizontal composite (Definition 8.3.16) of the identity row on `Es`, i.e. the
unique globular cell `θ` with `θ ∘ μ = μ'`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable def Composite.compare (c c' : D.Composite Es) :
    D.GlobularCell (.cons .nil c.obj) c'.obj :=
  D.hcomp c c' (Row.id D.id Es)

/-- The comparison cell satisfies `compare c c' ∘ μ = μ'`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.compare_spec (c c' : D.Composite Es) :
    HEq (D.comp (c.compare c') ((Row.nil (𝟙 a)).snoc c.cell)) c'.cell := by
  have h := Classical.choose_spec (c.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]; exact (congrArg (fun P => D.Cell P (𝟙 a) (𝟙 b) c'.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es).symm)) (D.comp c'.cell (Row.id D.id Es))))
  refine (comp_heq D (Quiver.Path.nil_comp (V := HorQuiver D.Hor) _).symm rfl HEq.rfl
    (Composite.emptyContextRow_heq c.cell).symm).trans ?_
  exact (h.1.trans (cast_heq _ _)).trans (D.comp_id c'.cell)

/-- The comparison cell is the only globular cell `θ` with `θ ∘ μ = μ'`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.compare_unique (c c' : D.Composite Es)
    (θ : D.GlobularCell (.cons .nil c.obj) c'.obj)
    (h : HEq (D.comp θ ((Row.nil (𝟙 a)).snoc c.cell)) c'.cell) : θ = c.compare c' := by
  have h' := Classical.choose_spec (c.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]; exact (congrArg (fun P => D.Cell P (𝟙 a) (𝟙 b) c'.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es).symm)) (D.comp c'.cell (Row.id D.id Es))))
  refine h'.2 θ ?_
  refine (comp_heq D (Quiver.Path.nil_comp (V := HorQuiver D.Hor) _) rfl HEq.rfl
    (Composite.emptyContextRow_heq c.cell)).trans ?_
  exact (h.trans (D.comp_id c'.cell).symm).trans (cast_heq _ _).symm

/-- The comparison of a composite with itself is the identity cell.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.compare_self (c : D.Composite Es) : c.compare c = D.id c.obj :=
  (Composite.compare_unique c c _ (D.id_comp c.cell)).symm

/-- Comparisons compose: `compare c' c'' ∘ compare c c' = compare c c''`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Composite.compare_comp (c c' c'' : D.Composite Es) :
    HEq (D.comp (c'.compare c'') ((Row.nil (𝟙 a)).snoc (c.compare c'))) (c.compare c'') := by
  let θ : D.GlobularCell (.cons .nil c.obj) c''.obj := cast (by
    rw [Category.comp_id, Category.comp_id]; rfl) (D.comp (c'.compare c'') ((Row.nil (𝟙 a)).snoc
      (c.compare c')))
  let σ : Rows ((Row.nil (𝟙 a)).snoc (c.compare c'))
      (Quiver.Path.comp .nil (Quiver.Path.comp .nil Es)) (𝟙 a) (𝟙 b) :=
    (Rows.nil (f := 𝟙 a) (𝟙 a)).snoc ((Row.nil (𝟙 a)).snoc c.cell)
  have hθ : HEq (D.comp θ ((Row.nil (𝟙 a)).snoc c.cell)) c''.cell := by
    refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp (V := HorQuiver D.Hor) _).symm rfl rfl rfl
      (Category.comp_id (𝟙 a)).symm (Category.comp_id (𝟙 b)).symm (cast_heq _ _)
      (Row.append_snoc_heq (Row.nil (𝟙 a)) (Row.nil (𝟙 a)) c.cell).symm).trans ?_
    refine (D.assoc (c'.compare c'') ((Row.nil (𝟙 a)).snoc (c.compare c')) σ).trans ?_
    refine (comp_heq_vert (D := D) (Quiver.Path.nil_comp (V := HorQuiver D.Hor) _) rfl
      (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)) rfl rfl HEq.rfl
      (Row.nil_snoc_heq (D := D) (Quiver.Path.nil_comp (V := HorQuiver D.Hor) _)
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b))
        (Composite.compare_spec c c'))).trans ?_
    exact Composite.compare_spec c' c''
  exact (cast_heq _ _).symm.trans (heq_of_eq (Composite.compare_unique c c'' θ hθ))

/-- Two composites of one compatible sequence are isomorphic 1-cells of the horizontal
bicategory data: the comparison cells are inverse 2-cells (uniqueness of composites up to a
globular isomorphism, Observation 8.3.2; the usual vertical isomorphism with identity
vertical boundaries).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, 8.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable def HorizontalBicategoryData.compositeIso
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q : D.HorizontalBicategoryData U M} {Fs : HorPath D.Hor p.as q.as}
    (c c' : D.Composite Fs) : (show p ⟶ q from c.obj) ≅ (show p ⟶ q from c'.obj) where
  hom := c.compare c'
  inv := c'.compare c
  hom_inv_id := eq_of_heq ((cast_heq _ _).trans
    ((Composite.compare_comp c c' c).trans (heq_of_eq (Composite.compare_self c))))
  inv_hom_id := eq_of_heq ((cast_heq _ _).trans
    ((Composite.compare_comp c' c c').trans (heq_of_eq (Composite.compare_self c'))))

/-- The pasting equality (8.3.17) of the horizontal composite, with empty contexts:
`(α₁ ∗ ⋯ ∗ αₙ) ∘ μ_E = μ_F ∘ (α₁, …, αₙ)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem hcomp_pasting {x y z w : C} {Xs : HorPath D.Hor x y} {Ys : HorPath D.Hor z w}
    {f : x ⟶ z} {g : y ⟶ w} (cE : D.Composite Xs) (cF : D.Composite Ys)
    (αs : Row D.Cell Xs f g Ys) :
    HEq (D.comp (D.hcomp cE cF αs) ((Row.nil (𝟙 x)).snoc cE.cell)) (D.comp cF.cell αs) := by
  have h := Classical.choose_spec (cE.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]
    exact (congrArg (fun P => D.Cell P f g cF.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Xs).symm)) (D.comp cF.cell αs)))
  refine (comp_heq D (Quiver.Path.nil_comp (V := HorQuiver D.Hor) _).symm rfl HEq.rfl
    (Composite.emptyContextRow_heq cE.cell).symm).trans ?_
  exact h.1.trans (cast_heq _ _)

/-- The horizontal composite is the only cell satisfying the pasting equality (8.3.17).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem eq_hcomp_of_pasting {x y z w : C} {Xs : HorPath D.Hor x y} {Ys : HorPath D.Hor z w}
    {f : x ⟶ z} {g : y ⟶ w} (cE : D.Composite Xs) (cF : D.Composite Ys)
    (αs : Row D.Cell Xs f g Ys) (θ : D.Cell (.cons .nil cE.obj) f g cF.obj)
    (h : HEq (D.comp θ ((Row.nil (𝟙 x)).snoc cE.cell)) (D.comp cF.cell αs)) :
    θ = D.hcomp cE cF αs := by
  have h' := Classical.choose_spec (cE.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]
    exact (congrArg (fun P => D.Cell P f g cF.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Xs).symm)) (D.comp cF.cell αs)))
  refine h'.2 θ ?_
  refine (comp_heq D (Quiver.Path.nil_comp (V := HorQuiver D.Hor) _) rfl HEq.rfl
    (Composite.emptyContextRow_heq cE.cell)).trans ?_
  exact h.trans (cast_heq _ _).symm

/-- A two-cell row respects changes of its three vertical arrows and of its two cells.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.pair_heq {x y z x' y' z' : C} {P : HorPath D.Hor x y} {Q : HorPath D.Hor y z}
    {F : D.Hor x' y'} {G : D.Hor y' z'} {k k' : x ⟶ x'} {l l' : y ⟶ y'} {m m' : z ⟶ z'}
    (hk : k = k') (hl : l = l') (hm : m = m') {α : D.Cell P k l F} {α' : D.Cell P k' l' F}
    {β : D.Cell Q l m G} {β' : D.Cell Q l' m' G} (hα : HEq α α') (hβ : HEq β β') :
    HEq (((Row.nil k).snoc α).snoc β) (((Row.nil k').snoc α').snoc β') := by
  subst hk hl hm
  cases eq_of_heq hα
  cases eq_of_heq hβ
  rfl

/-- Left whiskering preserves vertical composition of 2-cells: `F ◁ (η ≫ θ) = F ◁ η ≫ F ◁ θ`
(Mathlib's `Bicategory.whiskerLeft_comp`), from the uniqueness of horizontal composites.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerLeft_comp
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} (F : p ⟶ q) {G H I : q ⟶ r} (η : G ⟶ H)
    (θ : H ⟶ I) :
    HorizontalBicategoryData.whiskerLeft F (η ≫ θ) =
      HorizontalBicategoryData.whiskerLeft F η ≫ HorizontalBicategoryData.whiskerLeft F θ := by
  let wη := HorizontalBicategoryData.whiskerLeft F η
  let wθ := HorizontalBicategoryData.whiskerLeft F θ
  let rowη : Row D.Cell (.cons (.cons .nil F) G) (𝟙 p.as) (𝟙 r.as) (.cons (.cons .nil F) H) :=
    ((Row.nil (𝟙 p.as)).snoc (D.id F)).snoc η
  let rowθ : Row D.Cell (.cons (.cons .nil F) H) (𝟙 p.as) (𝟙 r.as) (.cons (.cons .nil F) I) :=
    ((Row.nil (𝟙 p.as)).snoc (D.id F)).snoc θ
  let σ : Rows ((Row.nil (𝟙 p.as)).snoc wη)
      (Quiver.Path.comp .nil (Quiver.Path.comp .nil (.cons (.cons .nil F) G)))
      (𝟙 p.as) (𝟙 r.as) :=
    (Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ((Row.nil (𝟙 p.as)).snoc (M F G).cell)
  let σ' : Rows ((Row.nil (𝟙 p.as)).snoc (M F H).cell)
      (Quiver.Path.comp .nil (.cons (.cons .nil F) G)) (𝟙 p.as) (𝟙 r.as) :=
    (Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc rowη
  let σ'' : Rows rowθ (Quiver.Path.comp (Quiver.Path.comp .nil (.cons .nil F)) (.cons .nil G))
      (𝟙 p.as) (𝟙 r.as) :=
    ((Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ((Row.nil (𝟙 p.as)).snoc (D.id F))).snoc
      ((Row.nil (𝟙 q.as)).snoc η)
  have hσ' : HEq σ'.flatten rowη :=
    (Row.append_snoc_heq (Row.nil (𝟙 p.as)) ((Row.nil (𝟙 p.as)).snoc (D.id F)) η).trans
      (Row.snoc_heq rfl rfl (Row.append_snoc_heq (Row.nil (𝟙 p.as)) (Row.nil (𝟙 p.as))
        (D.id F)) η)
  have hσ'' : HEq σ''.flatten rowη :=
    (Row.append_snoc_heq ((Row.nil (𝟙 p.as)).append ((Row.nil (𝟙 p.as)).snoc (D.id F)))
      (Row.nil (𝟙 q.as)) η).trans
      (Row.snoc_heq rfl rfl (Row.append_snoc_heq (Row.nil (𝟙 p.as)) (Row.nil (𝟙 p.as))
        (D.id F)) η)
  refine (eq_hcomp_of_pasting (M F G) (M F I)
    (((Row.nil (𝟙 p.as)).snoc (D.id F)).snoc (η ≫ θ)) (wη ≫ wθ) ?_).symm
  refine (comp_heq_vert (D := D) rfl rfl rfl rfl (Category.comp_id (𝟙 p.as)).symm
    (Category.comp_id (𝟙 r.as)).symm (cast_heq _ _)
    (Row.append_snoc_heq (Row.nil (𝟙 p.as)) (Row.nil (𝟙 p.as)) (M F G).cell).symm).trans ?_
  refine (D.assoc wθ ((Row.nil (𝟙 p.as)).snoc wη) σ).trans ?_
  refine (comp_heq_vert (D := D) rfl rfl rfl rfl rfl rfl HEq.rfl
    (Row.nil_snoc_heq (D := D) rfl rfl rfl (hcomp_pasting (M F G) (M F H) rowη))).trans ?_
  refine (D.assoc wθ ((Row.nil (𝟙 p.as)).snoc (M F H).cell) σ').symm.trans ?_
  refine (comp_heq_vert (D := D) rfl rfl rfl rfl rfl rfl (hcomp_pasting (M F H) (M F I) rowθ)
    (hσ'.trans hσ''.symm)).trans ?_
  refine (D.assoc (M F I).cell rowθ σ'').trans ?_
  exact comp_heq_vert (D := D) rfl rfl (Category.comp_id (𝟙 p.as)) (Category.comp_id (𝟙 r.as))
    rfl rfl HEq.rfl (Row.pair_heq (D := D) (Category.comp_id (𝟙 p.as))
      (Category.comp_id (𝟙 q.as)) (Category.comp_id (𝟙 r.as)) (D.id_comp (D.id F))
      (cast_heq _ _).symm)

/-- Right whiskering preserves vertical composition of 2-cells: `(η ≫ θ) ▷ H = η ▷ H ≫ θ ▷ H`
(Mathlib's `Bicategory.comp_whiskerRight`), from the uniqueness of horizontal composites.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.comp_whiskerRight
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} {F G I : p ⟶ q} (η : F ⟶ G) (θ : G ⟶ I)
    (H : q ⟶ r) :
    HorizontalBicategoryData.whiskerRight (η ≫ θ) H =
      HorizontalBicategoryData.whiskerRight η H ≫ HorizontalBicategoryData.whiskerRight θ H := by
  let wη := HorizontalBicategoryData.whiskerRight η H
  let wθ := HorizontalBicategoryData.whiskerRight θ H
  let rowη : Row D.Cell (.cons (.cons .nil F) H) (𝟙 p.as) (𝟙 r.as) (.cons (.cons .nil G) H) :=
    ((Row.nil (𝟙 p.as)).snoc η).snoc (D.id H)
  let rowθ : Row D.Cell (.cons (.cons .nil G) H) (𝟙 p.as) (𝟙 r.as) (.cons (.cons .nil I) H) :=
    ((Row.nil (𝟙 p.as)).snoc θ).snoc (D.id H)
  let σ : Rows ((Row.nil (𝟙 p.as)).snoc wη)
      (Quiver.Path.comp .nil (Quiver.Path.comp .nil (.cons (.cons .nil F) H)))
      (𝟙 p.as) (𝟙 r.as) :=
    (Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ((Row.nil (𝟙 p.as)).snoc (M F H).cell)
  let σ' : Rows ((Row.nil (𝟙 p.as)).snoc (M G H).cell)
      (Quiver.Path.comp .nil (.cons (.cons .nil F) H)) (𝟙 p.as) (𝟙 r.as) :=
    (Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc rowη
  let σ'' : Rows rowθ (Quiver.Path.comp (Quiver.Path.comp .nil (.cons .nil F)) (.cons .nil H))
      (𝟙 p.as) (𝟙 r.as) :=
    ((Rows.nil (f := 𝟙 p.as) (𝟙 p.as)).snoc ((Row.nil (𝟙 p.as)).snoc η)).snoc
      ((Row.nil (𝟙 q.as)).snoc (D.id H))
  have hσ' : HEq σ'.flatten rowη :=
    (Row.append_snoc_heq (Row.nil (𝟙 p.as)) ((Row.nil (𝟙 p.as)).snoc η) (D.id H)).trans
      (Row.snoc_heq rfl rfl (Row.append_snoc_heq (Row.nil (𝟙 p.as)) (Row.nil (𝟙 p.as)) η)
        (D.id H))
  have hσ'' : HEq σ''.flatten rowη :=
    (Row.append_snoc_heq ((Row.nil (𝟙 p.as)).append ((Row.nil (𝟙 p.as)).snoc η))
      (Row.nil (𝟙 q.as)) (D.id H)).trans
      (Row.snoc_heq rfl rfl (Row.append_snoc_heq (Row.nil (𝟙 p.as)) (Row.nil (𝟙 p.as)) η)
        (D.id H))
  refine (eq_hcomp_of_pasting (M F H) (M I H)
    (((Row.nil (𝟙 p.as)).snoc (η ≫ θ)).snoc (D.id H)) (wη ≫ wθ) ?_).symm
  refine (comp_heq_vert (D := D) rfl rfl rfl rfl (Category.comp_id (𝟙 p.as)).symm
    (Category.comp_id (𝟙 r.as)).symm (cast_heq _ _)
    (Row.append_snoc_heq (Row.nil (𝟙 p.as)) (Row.nil (𝟙 p.as)) (M F H).cell).symm).trans ?_
  refine (D.assoc wθ ((Row.nil (𝟙 p.as)).snoc wη) σ).trans ?_
  refine (comp_heq_vert (D := D) rfl rfl rfl rfl rfl rfl HEq.rfl
    (Row.nil_snoc_heq (D := D) rfl rfl rfl (hcomp_pasting (M F H) (M G H) rowη))).trans ?_
  refine (D.assoc wθ ((Row.nil (𝟙 p.as)).snoc (M G H).cell) σ').symm.trans ?_
  refine (comp_heq_vert (D := D) rfl rfl rfl rfl rfl rfl (hcomp_pasting (M G H) (M I H) rowθ)
    (hσ'.trans hσ''.symm)).trans ?_
  refine (D.assoc (M I H).cell rowθ σ'').trans ?_
  exact comp_heq_vert (D := D) rfl rfl (Category.comp_id (𝟙 p.as)) (Category.comp_id (𝟙 r.as))
    rfl rfl HEq.rfl (Row.pair_heq (D := D) (Category.comp_id (𝟙 p.as))
      (Category.comp_id (𝟙 q.as)) (Category.comp_id (𝟙 r.as)) (cast_heq _ _).symm
      (D.id_comp (D.id H)))

/-- Vertical composition of horizontal composites of two-cell rows is the horizontal composite of
the vertically composed cells: `(β₁ ∗ β₂) ∘ (α₁ ∗ α₂) = (β₁ ∘ α₁) ∗ (β₂ ∘ α₂)` for globular cells
(the interchange law of Definition 8.3.16), with `γᵢ` any cells equal to `βᵢ ∘ αᵢ`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem hcomp_pair_comp_hcomp_pair {x y z : C} {A₁ B₁ C₁ : D.Hor x y} {A₂ B₂ C₂ : D.Hor y z}
    (c₁ : D.Composite (.cons (.cons .nil A₁) A₂)) (c₂ : D.Composite (.cons (.cons .nil B₁) B₂))
    (c₃ : D.Composite (.cons (.cons .nil C₁) C₂)) (α₁ : D.GlobularCell (.cons .nil A₁) B₁)
    (α₂ : D.GlobularCell (.cons .nil A₂) B₂) (β₁ : D.GlobularCell (.cons .nil B₁) C₁)
    (β₂ : D.GlobularCell (.cons .nil B₂) C₂) (γ₁ : D.GlobularCell (.cons .nil A₁) C₁)
    (γ₂ : D.GlobularCell (.cons .nil A₂) C₂)
    (h₁ : HEq (D.comp β₁ ((Row.nil (𝟙 x)).snoc α₁)) γ₁)
    (h₂ : HEq (D.comp β₂ ((Row.nil (𝟙 y)).snoc α₂)) γ₂) :
    HEq (D.comp (D.hcomp c₂ c₃ (((Row.nil (𝟙 x)).snoc β₁).snoc β₂))
      ((Row.nil (𝟙 x)).snoc (D.hcomp c₁ c₂ (((Row.nil (𝟙 x)).snoc α₁).snoc α₂))))
      (D.hcomp c₁ c₃ (((Row.nil (𝟙 x)).snoc γ₁).snoc γ₂)) := by
  let wα := D.hcomp c₁ c₂ (((Row.nil (𝟙 x)).snoc α₁).snoc α₂)
  let wβ := D.hcomp c₂ c₃ (((Row.nil (𝟙 x)).snoc β₁).snoc β₂)
  let rowα : Row D.Cell (.cons (.cons .nil A₁) A₂) (𝟙 x) (𝟙 z) (.cons (.cons .nil B₁) B₂) :=
    ((Row.nil (𝟙 x)).snoc α₁).snoc α₂
  let rowβ : Row D.Cell (.cons (.cons .nil B₁) B₂) (𝟙 x) (𝟙 z) (.cons (.cons .nil C₁) C₂) :=
    ((Row.nil (𝟙 x)).snoc β₁).snoc β₂
  let θ : D.GlobularCell (.cons .nil c₁.obj) c₃.obj := cast (by
    rw [Category.comp_id, Category.comp_id]; rfl) (D.comp wβ ((Row.nil (𝟙 x)).snoc wα))
  let σ : Rows ((Row.nil (𝟙 x)).snoc wα)
      (Quiver.Path.comp .nil (Quiver.Path.comp .nil (.cons (.cons .nil A₁) A₂))) (𝟙 x) (𝟙 z) :=
    (Rows.nil (f := 𝟙 x) (𝟙 x)).snoc ((Row.nil (𝟙 x)).snoc c₁.cell)
  let σ' : Rows ((Row.nil (𝟙 x)).snoc c₂.cell)
      (Quiver.Path.comp .nil (.cons (.cons .nil A₁) A₂)) (𝟙 x) (𝟙 z) :=
    (Rows.nil (f := 𝟙 x) (𝟙 x)).snoc rowα
  let σ'' : Rows rowβ (Quiver.Path.comp (Quiver.Path.comp .nil (.cons .nil A₁)) (.cons .nil A₂))
      (𝟙 x) (𝟙 z) :=
    ((Rows.nil (f := 𝟙 x) (𝟙 x)).snoc ((Row.nil (𝟙 x)).snoc α₁)).snoc
      ((Row.nil (𝟙 y)).snoc α₂)
  have hσ' : HEq σ'.flatten rowα :=
    (Row.append_snoc_heq (Row.nil (𝟙 x)) ((Row.nil (𝟙 x)).snoc α₁) α₂).trans
      (Row.snoc_heq rfl rfl (Row.append_snoc_heq (Row.nil (𝟙 x)) (Row.nil (𝟙 x)) α₁) α₂)
  have hσ'' : HEq σ''.flatten rowα :=
    (Row.append_snoc_heq ((Row.nil (𝟙 x)).append ((Row.nil (𝟙 x)).snoc α₁))
      (Row.nil (𝟙 y)) α₂).trans
      (Row.snoc_heq rfl rfl (Row.append_snoc_heq (Row.nil (𝟙 x)) (Row.nil (𝟙 x)) α₁) α₂)
  have key : θ = D.hcomp c₁ c₃ (((Row.nil (𝟙 x)).snoc γ₁).snoc γ₂) := by
    refine eq_hcomp_of_pasting c₁ c₃ _ θ ?_
    refine (comp_heq_vert (D := D) rfl rfl rfl rfl (Category.comp_id (𝟙 x)).symm
      (Category.comp_id (𝟙 z)).symm (cast_heq _ _)
      (Row.append_snoc_heq (Row.nil (𝟙 x)) (Row.nil (𝟙 x)) c₁.cell).symm).trans ?_
    refine (D.assoc wβ ((Row.nil (𝟙 x)).snoc wα) σ).trans ?_
    refine (comp_heq_vert (D := D) rfl rfl rfl rfl rfl rfl HEq.rfl
      (Row.nil_snoc_heq (D := D) rfl rfl rfl (hcomp_pasting c₁ c₂ rowα))).trans ?_
    refine (D.assoc wβ ((Row.nil (𝟙 x)).snoc c₂.cell) σ').symm.trans ?_
    refine (comp_heq_vert (D := D) rfl rfl rfl rfl rfl rfl (hcomp_pasting c₂ c₃ rowβ)
      (hσ'.trans hσ''.symm)).trans ?_
    refine (D.assoc c₃.cell rowβ σ'').trans ?_
    exact comp_heq_vert (D := D) rfl rfl (Category.comp_id (𝟙 x)) (Category.comp_id (𝟙 z))
      rfl rfl HEq.rfl (Row.pair_heq (D := D) (Category.comp_id (𝟙 x))
        (Category.comp_id (𝟙 y)) (Category.comp_id (𝟙 z)) h₁ h₂)
  exact (cast_heq _ _).symm.trans (heq_of_eq key)

/-- The interchange law of whiskering, `F ◁ θ ≫ η ▷ I = η ▷ H ≫ G ◁ θ` (Mathlib's
`Bicategory.whisker_exchange`): both sides are the horizontal composite of the row `(η, θ)`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whisker_exchange
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} {F G : p ⟶ q} {H I : q ⟶ r} (η : F ⟶ G)
    (θ : H ⟶ I) :
    HorizontalBicategoryData.whiskerLeft F θ ≫ HorizontalBicategoryData.whiskerRight η I =
      HorizontalBicategoryData.whiskerRight η H ≫ HorizontalBicategoryData.whiskerLeft G θ := by
  have h₁ := hcomp_pair_comp_hcomp_pair (M F H) (M F I) (M G I) (D.id F) θ η (D.id I) η θ
    (D.comp_id η) (D.id_comp θ)
  have h₂ := hcomp_pair_comp_hcomp_pair (M F H) (M G H) (M G I) η (D.id H) (D.id G) θ η θ
    (D.id_comp η) (D.comp_id θ)
  exact eq_of_heq (((cast_heq _ _).trans h₁).trans (((cast_heq _ _).trans h₂).symm))

/-- Appending a cell respects changes of the horizontal source and of all vertical arrows.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.snoc_heq_vert {x y y' u v v' : C} {S S' : HorPath D.Hor x y}
    {P : HorPath D.Hor y y'} {T : HorPath D.Hor u v} {F : D.Hor v v'} {f f' : x ⟶ u}
    {g g' : y ⟶ v} {h h' : y' ⟶ v'} (hS : S = S') (hf : f = f') (hg : g = g') (hh : h = h')
    {ρ : Row D.Cell S f g T} {ρ' : Row D.Cell S' f' g' T} (hρ : HEq ρ ρ')
    {α : D.Cell P g h F} {α' : D.Cell P g' h' F} (hα : HEq α α') :
    HEq (ρ.snoc α) (ρ'.snoc α') := by
  subst hS hf hg hh
  cases eq_of_heq hρ
  cases eq_of_heq hα
  rfl

/-- Concatenation of rows is associative, up to the change of horizontal sources and targets.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.append_assoc_heq {x y z u v w : C} {S₁ : HorPath D.Hor x y}
    {T₁ : HorPath D.Hor u v} {k : x ⟶ u} {l : y ⟶ v} (ρ₁ : Row D.Cell S₁ k l T₁)
    {z' : C} {S₂ : HorPath D.Hor y z} {T₂ : HorPath D.Hor v z'} {m : z ⟶ z'}
    (ρ₂ : Row D.Cell S₂ l m T₂) : ∀ {w' : C} {S₃ : HorPath D.Hor z w} {T₃ : HorPath D.Hor z' w'}
      {n : w ⟶ w'} (ρ₃ : Row D.Cell S₃ m n T₃),
      HEq ((ρ₁.append ρ₂).append ρ₃) (ρ₁.append (ρ₂.append ρ₃))
  | _, _, _, _, .nil _ => HEq.rfl
  | _, _, _, _, .snoc (S := S₃) (P := P) (T := T₃) ρ₃ α => by
    refine (Row.append_snoc_heq _ ρ₃ α).trans ?_
    refine (Row.snoc_heq (Quiver.Path.comp_assoc S₁ S₂ S₃) (Quiver.Path.comp_assoc T₁ T₂ T₃)
      (Row.append_assoc_heq ρ₁ ρ₂ ρ₃) α).trans ?_
    refine (Row.append_snoc_heq ρ₁ (ρ₂.append ρ₃) α).symm.trans ?_
    exact Row.append_heq rfl rfl HEq.rfl (Quiver.Path.comp_assoc S₂ S₃ P) rfl
      (Row.append_snoc_heq ρ₂ ρ₃ α).symm

/-- The concatenation of identity rows is the identity row of the concatenation.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.id_append_id {x y : C} (P : HorPath D.Hor x y) :
    ∀ {z : C} (Q : HorPath D.Hor y z),
      (Row.id D.id P).append (Row.id D.id Q) = Row.id D.id (P.comp Q)
  | _, .nil => rfl
  | _, .cons Q F => by
    have ih := Row.id_append_id P Q
    show _ = Row.snoc (Row.id D.id (P.comp Q)) _
    exact congrArg (Row.snoc · _) ih

/-- A row of rows over an identity row, each row the identity cell: it flattens to the identity
row, and composing along it gives the identity row back (up to the vertical arrows `𝟙 ≫ 𝟙`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.exists_idRows {x : C} : ∀ {y : C} (P : HorPath D.Hor x y),
    ∃ σ : Rows (Row.id D.id P) P (𝟙 x) (𝟙 y),
      σ.flatten = Row.id D.id P ∧ HEq (σ.map D.comp) (Row.id D.id P)
  | _, .nil => ⟨Rows.nil (f := 𝟙 x) (𝟙 x), rfl, by
      show HEq (Row.nil (Cell := D.Cell) (𝟙 x ≫ 𝟙 x)) (Row.nil (𝟙 x))
      rw [Category.comp_id]⟩
  | _, .cons P F => by
    obtain ⟨σ, hf, hm⟩ := Rows.exists_idRows P
    refine ⟨σ.snoc ((Row.nil (𝟙 _)).snoc (D.id F)), ?_, ?_⟩
    · refine eq_of_heq ?_
      show HEq (σ.flatten.append ((Row.nil (𝟙 _)).snoc (D.id F))) _
      rw [hf]
      exact Row.append_snoc_heq (Row.id D.id P) (Row.nil (𝟙 _)) (D.id F)
    · show HEq ((σ.map D.comp).snoc (D.comp (D.id F) ((Row.nil (𝟙 _)).snoc (D.id F)))) _
      exact Row.snoc_heq_vert rfl (Category.comp_id (𝟙 x)) (Category.comp_id _)
        (Category.comp_id _) hm (D.id_comp (D.id F))

/-- Rows of rows over two adjacent rows concatenate to a row of rows over the concatenated row;
it flattens to the concatenation of the flattenings, and composing along it gives the
concatenation of the composites.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Rows.exists_append {x y u v : C} {S₁ : HorPath D.Hor x y} {T₁ : HorPath D.Hor u v}
    {f₁ : x ⟶ u} {g₁ : y ⟶ v} {ρ₁ : Row D.Cell S₁ f₁ g₁ T₁} {x' y' : C}
    {R₁ : HorPath D.Hor x' y'} {k : x' ⟶ x} {l : y' ⟶ y} (σ₁ : Rows ρ₁ R₁ k l) :
    ∀ {z w z' : C} {S₂ : HorPath D.Hor y z} {T₂ : HorPath D.Hor v w} {h₂ : z ⟶ w}
      {ρ₂ : Row D.Cell S₂ g₁ h₂ T₂} {R₂ : HorPath D.Hor y' z'} {m : z' ⟶ z}
      (σ₂ : Rows ρ₂ R₂ l m),
      ∃ σ : Rows (ρ₁.append ρ₂) (R₁.comp R₂) k m,
        HEq σ.flatten (σ₁.flatten.append σ₂.flatten) ∧
          HEq (σ.map D.comp) ((σ₁.map D.comp).append (σ₂.map D.comp))
  | _, _, _, _, _, _, _, _, _, .nil _ => ⟨σ₁, HEq.rfl, HEq.rfl⟩
  | _, _, _, _, _, _, _, _, _, .snoc (S := S₂) (P := P) (ρ := ρ₂) (β := β) (R := R₂)
      (R' := R') σ₂ τ => by
    obtain ⟨σ₀, hf, hm⟩ := Rows.exists_append σ₁ σ₂
    have hS := Quiver.Path.comp_assoc S₁ S₂ P
    have hρ := (Row.append_snoc_heq ρ₁ ρ₂ β).symm
    have hR := Quiver.Path.comp_assoc R₁ R₂ R'
    refine ⟨Rows.castRow hS hρ hR (σ₀.snoc τ), ?_, ?_⟩
    · refine (Rows.flatten_heq hS hρ hR (Rows.castRow_heq hS hρ hR (σ₀.snoc τ)).symm).symm.trans ?_
      refine (Row.append_heq rfl rfl hf rfl rfl HEq.rfl).trans ?_
      exact Row.append_assoc_heq σ₁.flatten σ₂.flatten τ
    · refine (Rows.map_heq D.comp hS hρ hR
        (Rows.castRow_heq hS hρ hR (σ₀.snoc τ)).symm).symm.trans ?_
      refine (Row.snoc_heq rfl rfl hm _).trans ?_
      exact (Row.append_snoc_heq (σ₁.map D.comp) (σ₂.map D.comp) _).symm

/-- Concatenating after an empty row changes nothing, up to the change of indices.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.nil_append_heq {x u : C} (k : x ⟶ u) : ∀ {y v : C} {S : HorPath D.Hor x y}
    {T : HorPath D.Hor u v} {l : y ⟶ v} (ρ : Row D.Cell S k l T),
    HEq ((Row.nil k).append ρ) ρ
  | _, _, _, _, _, .nil _ => HEq.rfl
  | _, _, _, _, _, .snoc (S := S) (T := T) ρ α =>
    (Row.append_snoc_heq (Row.nil k) ρ α).trans
      (Row.snoc_heq (Quiver.Path.nil_comp S) (Quiver.Path.nil_comp T) (Row.nil_append_heq k ρ) α)

/-- Concatenation of rows respects changes of all indices of both rows.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 4.1.6; Loregian, Coend calculus, arXiv:1501.02503; Arkor, McDermott,
The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem Row.append_heq_vert {x y u v y' v' : C} {S₁ S₂ : HorPath D.Hor x y}
    {T₁ T₂ : HorPath D.Hor u v} {f f' : x ⟶ u} {g g' : y ⟶ v} (hS : S₁ = S₂) (hT : T₁ = T₂)
    (hf : f = f') (hg : g = g') {ρ₁ : Row D.Cell S₁ f g T₁} {ρ₂ : Row D.Cell S₂ f' g' T₂}
    (h : HEq ρ₁ ρ₂) {S₁' S₂' : HorPath D.Hor y y'} {T₁' T₂' : HorPath D.Hor v v'}
    {k k' : y' ⟶ v'} (hS' : S₁' = S₂') (hT' : T₁' = T₂') (hk : k = k')
    {ρ₁' : Row D.Cell S₁' g k T₁'} {ρ₂' : Row D.Cell S₂' g' k' T₂'} (h' : HEq ρ₁' ρ₂') :
    HEq (ρ₁.append ρ₁') (ρ₂.append ρ₂') := by
  subst hS hT hf hg hS' hT' hk
  cases eq_of_heq h
  cases eq_of_heq h'
  rfl

/-- Lemma 8.3.3 (i), for `E₁ E₂ ⇒ E₁₂` and `E₁₂ E₃ ⇒ E`: if `μ₁ : E₁ ⨰ E₂ ⇒ E₁₂` and
`μ : E₁₂ ⨰ E₃ ⇒ E` exhibit composites, then `μ ∘ (μ₁, id_{E₃}) : E₁ ⨰ E₂ ⨰ E₃ ⇒ E` exhibits `E`
as a composite of `E₁, E₂, E₃`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem isComposite_comp_left {x₀ x₁ x₂ x₃ : C} {E₁ : D.Hor x₀ x₁} {E₂ : D.Hor x₁ x₂}
    {E₃ : D.Hor x₂ x₃} {E₁₂ : D.Hor x₀ x₂} {E : D.Hor x₀ x₃}
    {μ₁ : D.GlobularCell (.cons (.cons .nil E₁) E₂) E₁₂} (hμ₁ : D.IsComposite μ₁)
    {μ : D.GlobularCell (.cons (.cons .nil E₁₂) E₃) E} (hμ : D.IsComposite μ) :
    D.IsComposite (cast (by rw [Category.comp_id, Category.comp_id]; rfl)
      (D.comp μ (((Row.nil (𝟙 x₀)).snoc μ₁).snoc (D.id E₃))) :
        D.GlobularCell (.cons (.cons (.cons .nil E₁) E₂) E₃) E) := by
  intro y₀ y₁ y₀' y₁' S T H f g α
  let P₁₂ : HorPath D.Hor x₀ x₂ := .cons (.cons .nil E₁) E₂
  let P₃ : HorPath D.Hor x₂ x₃ := .cons .nil E₃
  let ρμ : Row D.Cell (P₁₂.comp P₃) (𝟙 x₀) (𝟙 x₃) (.cons (.cons .nil E₁₂) E₃) :=
    ((Row.nil (𝟙 x₀)).snoc μ₁).snoc (D.id E₃)
  have e₁ : (S.comp (P₁₂.comp P₃)).comp T = (S.comp P₁₂).comp (P₃.comp T) :=
    (congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S P₁₂ P₃).symm).trans
      (Quiver.Path.comp_assoc (S.comp P₁₂) P₃ T)
  have e₂ : (S.comp (.cons .nil E₁₂)).comp (P₃.comp T) =
      (S.comp ((Quiver.Path.cons .nil E₁₂).comp P₃)).comp T :=
    (Quiver.Path.comp_assoc (S.comp (.cons .nil E₁₂)) P₃ T).symm.trans
      (congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S (.cons .nil E₁₂) P₃))
  obtain ⟨β₁, hβ₁, hu₁⟩ := hμ₁ S (P₃.comp T) (cast (congrArg (fun P => D.Cell P f g H) e₁) α)
  obtain ⟨β, hβ, hu⟩ := hμ S T (cast (congrArg (fun P => D.Cell P f g H) e₂) β₁)
  obtain ⟨σS, hSf, hSm⟩ := Rows.exists_idRows S
  obtain ⟨σT, hTf, hTm⟩ := Rows.exists_idRows T
  let σμ : Rows ((Row.nil (𝟙 x₀)).snoc μ) (Quiver.Path.comp .nil (P₁₂.comp P₃)) (𝟙 x₀)
      (𝟙 x₃) :=
    (Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc ρμ
  obtain ⟨σ₁, h1f, h1m⟩ := Rows.exists_append σS σμ
  obtain ⟨σ, hf, hm⟩ := Rows.exists_append σ₁ σT
  have F1 : HEq σ.flatten (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ₁)).append
      (Row.id D.id (P₃.comp T))) := by
    refine hf.trans ?_
    refine (Row.append_heq rfl rfl h1f rfl rfl (heq_of_eq hTf)).trans ?_
    refine (Row.append_heq (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (Row.append_heq rfl rfl (heq_of_eq hSf) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _)
        (Row.nil_append_heq (𝟙 x₀) ρμ)) rfl rfl HEq.rfl).trans ?_
    refine HEq.symm ?_
    refine (Row.append_heq rfl rfl HEq.rfl rfl rfl
      (heq_of_eq (Row.id_append_id P₃ T).symm)).trans ?_
    refine (Row.append_assoc_heq _ _ _).symm.trans ?_
    refine Row.append_heq (Quiver.Path.comp_assoc S _ P₃) (Quiver.Path.comp_assoc S _ P₃) ?_
      rfl rfl HEq.rfl
    refine (Row.append_assoc_heq _ _ _).trans ?_
    exact Row.append_heq rfl rfl HEq.rfl rfl rfl
      (Row.append_snoc_heq ((Row.nil (𝟙 x₀)).snoc μ₁) (Row.nil (𝟙 x₂)) (D.id E₃))
  have F2 : HEq (σ.map D.comp) (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
      (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
        D.GlobularCell (.cons (.cons (.cons .nil E₁) E₂) E₃) E))).append (Row.id D.id T)) := by
    refine hm.trans ?_
    refine Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) ?_ rfl rfl
      (Category.comp_id _) hTm
    refine h1m.trans ?_
    exact Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) hSm rfl rfl
      (Category.comp_id _) (Row.nil_snoc_heq (D := D) rfl (Category.comp_id _)
        (Category.comp_id _) (cast_heq _ _).symm)
  have chain : ∀ β' : D.Cell ((S.comp (.cons .nil E)).comp T) f g H,
      HEq (D.comp (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append
        (Row.id D.id T))) σ.flatten)
        (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
          (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
            D.GlobularCell (.cons (.cons (.cons .nil E₁) E₂) E₃) E))).append
          (Row.id D.id T))) := fun β' =>
    (D.assoc β' _ σ).trans (comp_heq_vert (D := D) rfl rfl (Category.comp_id _)
      (Category.comp_id _) rfl rfl HEq.rfl F2)
  refine ⟨β, ?_, fun β' hβ' => ?_⟩
  · refine (chain β).symm.trans ?_
    refine (comp_heq_vert (D := D) e₁ e₂.symm rfl rfl (Category.id_comp f) (Category.id_comp g)
      (hβ.trans (cast_heq _ _)) F1).trans ?_
    exact hβ₁.trans (cast_heq _ _)
  · have hγ : HEq (D.comp (cast (congrArg (fun P => D.Cell P f g H) e₂.symm)
        (cast (by rw [Category.id_comp, Category.id_comp]; rfl) (D.comp β'
          (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append (Row.id D.id T))) :
            D.Cell ((S.comp ((Quiver.Path.cons .nil E₁₂).comp P₃)).comp T) f g H))
        (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ₁)).append (Row.id D.id (P₃.comp T))))
        (cast (congrArg (fun P => D.Cell P f g H) e₁) α) := by
      refine (comp_heq_vert (D := D) e₁.symm e₂ rfl rfl (Category.id_comp f).symm
        (Category.id_comp g).symm ((cast_heq _ _).trans (cast_heq _ _)) F1.symm).trans ?_
      exact ((chain β').trans hβ').trans (cast_heq _ _).symm
    have e := hu₁ _ hγ
    refine hu β' ?_
    exact (((cast_heq _ _).symm.trans (cast_heq _ _).symm).trans (heq_of_eq e)).trans
      (cast_heq _ _).symm

/-- Lemma 8.3.3 (i), for `E₂ E₃ ⇒ E₂₃` and `E₁ E₂₃ ⇒ E`: if `μ₂ : E₂ ⨰ E₃ ⇒ E₂₃` and
`μ : E₁ ⨰ E₂₃ ⇒ E` exhibit composites, then `μ ∘ (id_{E₁}, μ₂) : E₁ ⨰ E₂ ⨰ E₃ ⇒ E` exhibits `E`
as a composite of `E₁, E₂, E₃`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem isComposite_comp_right {x₀ x₁ x₂ x₃ : C} {E₁ : D.Hor x₀ x₁} {E₂ : D.Hor x₁ x₂}
    {E₃ : D.Hor x₂ x₃} {E₂₃ : D.Hor x₁ x₃} {E : D.Hor x₀ x₃}
    {μ₂ : D.GlobularCell (.cons (.cons .nil E₂) E₃) E₂₃} (hμ₂ : D.IsComposite μ₂)
    {μ : D.GlobularCell (.cons (.cons .nil E₁) E₂₃) E} (hμ : D.IsComposite μ) :
    D.IsComposite (cast (by rw [Category.comp_id, Category.comp_id]; rfl)
      (D.comp μ (((Row.nil (𝟙 x₀)).snoc (D.id E₁)).snoc μ₂)) :
        D.GlobularCell (.cons (.cons (.cons .nil E₁) E₂) E₃) E) := by
  intro y₀ y₁ y₀' y₁' S T H f g α
  let P₁ : HorPath D.Hor x₀ x₁ := .cons .nil E₁
  let P₂₃ : HorPath D.Hor x₁ x₃ := .cons (.cons .nil E₂) E₃
  let ρμ : Row D.Cell (P₁.comp P₂₃) (𝟙 x₀) (𝟙 x₃) (.cons (.cons .nil E₁) E₂₃) :=
    ((Row.nil (𝟙 x₀)).snoc (D.id E₁)).snoc μ₂
  have e₁ : (S.comp (P₁.comp P₂₃)).comp T = ((S.comp P₁).comp P₂₃).comp T :=
    congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S P₁ P₂₃).symm
  have e₂ : ((S.comp P₁).comp (.cons .nil E₂₃)).comp T =
      (S.comp (P₁.comp (.cons .nil E₂₃))).comp T :=
    congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S P₁ (.cons .nil E₂₃))
  obtain ⟨β₂, hβ₂, hu₂⟩ := hμ₂ (S.comp P₁) T (cast (congrArg (fun P => D.Cell P f g H) e₁) α)
  obtain ⟨β, hβ, hu⟩ := hμ S T (cast (congrArg (fun P => D.Cell P f g H) e₂) β₂)
  obtain ⟨σS, hSf, hSm⟩ := Rows.exists_idRows S
  obtain ⟨σT, hTf, hTm⟩ := Rows.exists_idRows T
  let σμ : Rows ((Row.nil (𝟙 x₀)).snoc μ) (Quiver.Path.comp .nil (P₁.comp P₂₃)) (𝟙 x₀)
      (𝟙 x₃) :=
    (Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc ρμ
  obtain ⟨σ₁, h1f, h1m⟩ := Rows.exists_append σS σμ
  obtain ⟨σ, hf, hm⟩ := Rows.exists_append σ₁ σT
  have F1 : HEq σ.flatten (((Row.id D.id (S.comp P₁)).append ((Row.nil (𝟙 x₁)).snoc μ₂)).append
      (Row.id D.id T)) := by
    refine hf.trans ?_
    refine (Row.append_heq rfl rfl h1f rfl rfl (heq_of_eq hTf)).trans ?_
    refine (Row.append_heq (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (Row.append_heq rfl rfl (heq_of_eq hSf) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _)
        (Row.nil_append_heq (𝟙 x₀) ρμ)) rfl rfl HEq.rfl).trans ?_
    refine HEq.symm ?_
    refine (Row.append_heq rfl rfl (Row.append_heq rfl rfl
      (heq_of_eq (Row.id_append_id S P₁).symm) rfl rfl HEq.rfl) rfl rfl HEq.rfl).trans ?_
    refine Row.append_heq (Quiver.Path.comp_assoc S P₁ _) (Quiver.Path.comp_assoc S P₁ _) ?_
      rfl rfl HEq.rfl
    refine (Row.append_assoc_heq _ _ _).trans ?_
    exact Row.append_heq rfl rfl HEq.rfl rfl rfl
      (Row.append_snoc_heq (Row.id D.id P₁) (Row.nil (𝟙 x₁)) μ₂)
  have F2 : HEq (σ.map D.comp) (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
      (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
        D.GlobularCell (.cons (.cons (.cons .nil E₁) E₂) E₃) E))).append (Row.id D.id T)) := by
    refine hm.trans ?_
    refine Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) ?_ rfl rfl
      (Category.comp_id _) hTm
    refine h1m.trans ?_
    exact Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) hSm rfl rfl
      (Category.comp_id _) (Row.nil_snoc_heq (D := D) rfl (Category.comp_id _)
        (Category.comp_id _) (cast_heq _ _).symm)
  have chain : ∀ β' : D.Cell ((S.comp (.cons .nil E)).comp T) f g H,
      HEq (D.comp (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append
        (Row.id D.id T))) σ.flatten)
        (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
          (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
            D.GlobularCell (.cons (.cons (.cons .nil E₁) E₂) E₃) E))).append
          (Row.id D.id T))) := fun β' =>
    (D.assoc β' _ σ).trans (comp_heq_vert (D := D) rfl rfl (Category.comp_id _)
      (Category.comp_id _) rfl rfl HEq.rfl F2)
  refine ⟨β, ?_, fun β' hβ' => ?_⟩
  · refine (chain β).symm.trans ?_
    refine (comp_heq_vert (D := D) e₁ e₂.symm rfl rfl (Category.id_comp f) (Category.id_comp g)
      (hβ.trans (cast_heq _ _)) F1).trans ?_
    exact hβ₂.trans (cast_heq _ _)
  · have hγ : HEq (D.comp (cast (congrArg (fun P => D.Cell P f g H) e₂.symm)
        (cast (by rw [Category.id_comp, Category.id_comp]; rfl) (D.comp β'
          (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append (Row.id D.id T))) :
            D.Cell ((S.comp (P₁.comp (.cons .nil E₂₃))).comp T) f g H))
        (((Row.id D.id (S.comp P₁)).append ((Row.nil (𝟙 x₁)).snoc μ₂)).append (Row.id D.id T)))
        (cast (congrArg (fun P => D.Cell P f g H) e₁) α) := by
      refine (comp_heq_vert (D := D) e₁.symm e₂ rfl rfl (Category.id_comp f).symm
        (Category.id_comp g).symm ((cast_heq _ _).trans (cast_heq _ _)) F1.symm).trans ?_
      exact ((chain β').trans hβ').trans (cast_heq _ _).symm
    have e := hu₂ _ hγ
    refine hu β' ?_
    exact (((cast_heq _ _).symm.trans (cast_heq _ _).symm).trans (heq_of_eq e)).trans
      (cast_heq _ _).symm

/-- The associator `(F ≫ G) ≫ H ≅ F ≫ (G ≫ H)` of the horizontal bicategory data: both
`(F ⊗ G) ⊗ H` and `F ⊗ (G ⊗ H)` are composites of the sequence `F, G, H` (Lemma 8.3.3), and two
composites of one sequence are isomorphic by their comparison cells (Observation 8.3.2).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable def HorizontalBicategoryData.associator
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r s : D.HorizontalBicategoryData U M} (F : p ⟶ q) (G : q ⟶ r) (H : r ⟶ s) :
    (F ≫ G) ≫ H ≅ F ≫ (G ≫ H) :=
  HorizontalBicategoryData.compositeIso (Fs := .cons (.cons (.cons .nil F) G) H)
    ⟨(M (M F G).obj H).obj, _, isComposite_comp_left (M F G).isComposite (M _ H).isComposite⟩
    ⟨(M F (M G H).obj).obj, _, isComposite_comp_right (M G H).isComposite (M F _).isComposite⟩

/-- The identity cell exhibits `F` as the composite of the one-term sequence `F`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2; Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1.1.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem isComposite_id {x y : C} (F : D.Hor x y) : D.IsComposite (D.id F) := by
  intro x' y' x'' y'' S T H f g α
  have hrow := (congrArg (fun r => Row.append r (Row.id D.id T))
    (Row.id_append_id S (.cons .nil F))).trans (Row.id_append_id _ T)
  refine ⟨α, (heq_of_eq (congrArg (D.comp α) hrow)).trans (D.comp_id α), fun β hβ => ?_⟩
  exact eq_of_heq
    ((D.comp_id β).symm.trans ((heq_of_eq (congrArg (D.comp β) hrow)).symm.trans hβ))

/-- Lemma 8.3.3 (i), for a nullary composite on the left: if `ι : ∅ ⇒ U` and `μ : U ⨰ E₃ ⇒ E`
exhibit composites, then `μ ∘ (ι, id_{E₃}) : E₃ ⇒ E` exhibits `E` as a composite of `E₃`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem isComposite_unit_left {x₀ x₃ : C} {E₃ : D.Hor x₀ x₃} {U₀ : D.Hor x₀ x₀}
    {E : D.Hor x₀ x₃} {ι : D.GlobularCell .nil U₀} (hι : D.IsComposite ι)
    {μ : D.GlobularCell (.cons (.cons .nil U₀) E₃) E} (hμ : D.IsComposite μ) :
    D.IsComposite (cast (by rw [Category.comp_id, Category.comp_id]; rfl)
      (D.comp μ (((Row.nil (𝟙 x₀)).snoc ι).snoc (D.id E₃))) :
        D.GlobularCell (.cons .nil E₃) E) := by
  intro y₀ y₁ y₀' y₁' S T H f g α
  let P₁₂ : HorPath D.Hor x₀ x₀ := .nil
  let P₃ : HorPath D.Hor x₀ x₃ := .cons .nil E₃
  let ρμ : Row D.Cell (P₁₂.comp P₃) (𝟙 x₀) (𝟙 x₃) (.cons (.cons .nil U₀) E₃) :=
    ((Row.nil (𝟙 x₀)).snoc ι).snoc (D.id E₃)
  have e₁ : (S.comp (P₁₂.comp P₃)).comp T = (S.comp P₁₂).comp (P₃.comp T) :=
    (congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S P₁₂ P₃).symm).trans
      (Quiver.Path.comp_assoc (S.comp P₁₂) P₃ T)
  have e₂ : (S.comp (.cons .nil U₀)).comp (P₃.comp T) =
      (S.comp ((Quiver.Path.cons .nil U₀).comp P₃)).comp T :=
    (Quiver.Path.comp_assoc (S.comp (.cons .nil U₀)) P₃ T).symm.trans
      (congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S (.cons .nil U₀) P₃))
  obtain ⟨β₁, hβ₁, hu₁⟩ := hι S (P₃.comp T) (cast (congrArg (fun P => D.Cell P f g H) e₁) α)
  obtain ⟨β, hβ, hu⟩ := hμ S T (cast (congrArg (fun P => D.Cell P f g H) e₂) β₁)
  obtain ⟨σS, hSf, hSm⟩ := Rows.exists_idRows S
  obtain ⟨σT, hTf, hTm⟩ := Rows.exists_idRows T
  let σμ : Rows ((Row.nil (𝟙 x₀)).snoc μ) (Quiver.Path.comp .nil (P₁₂.comp P₃)) (𝟙 x₀)
      (𝟙 x₃) :=
    (Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc ρμ
  obtain ⟨σ₁, h1f, h1m⟩ := Rows.exists_append σS σμ
  obtain ⟨σ, hf, hm⟩ := Rows.exists_append σ₁ σT
  have F1 : HEq σ.flatten (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc ι)).append
      (Row.id D.id (P₃.comp T))) := by
    refine hf.trans ?_
    refine (Row.append_heq rfl rfl h1f rfl rfl (heq_of_eq hTf)).trans ?_
    refine (Row.append_heq (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (Row.append_heq rfl rfl (heq_of_eq hSf) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _)
        (Row.nil_append_heq (𝟙 x₀) ρμ)) rfl rfl HEq.rfl).trans ?_
    refine HEq.symm ?_
    refine (Row.append_heq rfl rfl HEq.rfl rfl rfl
      (heq_of_eq (Row.id_append_id P₃ T).symm)).trans ?_
    refine (Row.append_assoc_heq _ _ _).symm.trans ?_
    refine Row.append_heq (Quiver.Path.comp_assoc S _ P₃) (Quiver.Path.comp_assoc S _ P₃) ?_
      rfl rfl HEq.rfl
    refine (Row.append_assoc_heq _ _ _).trans ?_
    exact Row.append_heq rfl rfl HEq.rfl rfl rfl
      (Row.append_snoc_heq ((Row.nil (𝟙 x₀)).snoc ι) (Row.nil (𝟙 x₀)) (D.id E₃))
  have F2 : HEq (σ.map D.comp) (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
      (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
        D.GlobularCell (.cons .nil E₃) E))).append (Row.id D.id T)) := by
    refine hm.trans ?_
    refine Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) ?_ rfl rfl
      (Category.comp_id _) hTm
    refine h1m.trans ?_
    exact Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) hSm rfl rfl
      (Category.comp_id _) (Row.nil_snoc_heq (D := D) rfl (Category.comp_id _)
        (Category.comp_id _) (cast_heq _ _).symm)
  have chain : ∀ β' : D.Cell ((S.comp (.cons .nil E)).comp T) f g H,
      HEq (D.comp (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append
        (Row.id D.id T))) σ.flatten)
        (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
          (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
            D.GlobularCell (.cons .nil E₃) E))).append (Row.id D.id T))) := fun β' =>
    (D.assoc β' _ σ).trans (comp_heq_vert (D := D) rfl rfl (Category.comp_id _)
      (Category.comp_id _) rfl rfl HEq.rfl F2)
  refine ⟨β, ?_, fun β' hβ' => ?_⟩
  · refine (chain β).symm.trans ?_
    refine (comp_heq_vert (D := D) e₁ e₂.symm rfl rfl (Category.id_comp f) (Category.id_comp g)
      (hβ.trans (cast_heq _ _)) F1).trans ?_
    exact hβ₁.trans (cast_heq _ _)
  · have hγ : HEq (D.comp (cast (congrArg (fun P => D.Cell P f g H) e₂.symm)
        (cast (by rw [Category.id_comp, Category.id_comp]; rfl) (D.comp β'
          (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append (Row.id D.id T))) :
            D.Cell ((S.comp ((Quiver.Path.cons .nil U₀).comp P₃)).comp T) f g H))
        (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc ι)).append (Row.id D.id (P₃.comp T))))
        (cast (congrArg (fun P => D.Cell P f g H) e₁) α) := by
      refine (comp_heq_vert (D := D) e₁.symm e₂ rfl rfl (Category.id_comp f).symm
        (Category.id_comp g).symm ((cast_heq _ _).trans (cast_heq _ _)) F1.symm).trans ?_
      exact ((chain β').trans hβ').trans (cast_heq _ _).symm
    have e := hu₁ _ hγ
    refine hu β' ?_
    exact (((cast_heq _ _).symm.trans (cast_heq _ _).symm).trans (heq_of_eq e)).trans
      (cast_heq _ _).symm

/-- Lemma 8.3.3 (i), for a nullary composite on the right: if `ι : ∅ ⇒ U` and `μ : E₁ ⨰ U ⇒ E`
exhibit composites, then `μ ∘ (id_{E₁}, ι) : E₁ ⇒ E` exhibits `E` as a composite of `E₁`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem isComposite_unit_right {x₀ x₁ : C} {E₁ : D.Hor x₀ x₁} {U₀ : D.Hor x₁ x₁}
    {E : D.Hor x₀ x₁} {ι : D.GlobularCell .nil U₀} (hι : D.IsComposite ι)
    {μ : D.GlobularCell (.cons (.cons .nil E₁) U₀) E} (hμ : D.IsComposite μ) :
    D.IsComposite (cast (by rw [Category.comp_id, Category.comp_id]; rfl)
      (D.comp μ (((Row.nil (𝟙 x₀)).snoc (D.id E₁)).snoc ι)) :
        D.GlobularCell (.cons .nil E₁) E) := by
  intro y₀ y₁ y₀' y₁' S T H f g α
  let P₁ : HorPath D.Hor x₀ x₁ := .cons .nil E₁
  let P₂₃ : HorPath D.Hor x₁ x₁ := .nil
  let ρμ : Row D.Cell (P₁.comp P₂₃) (𝟙 x₀) (𝟙 x₁) (.cons (.cons .nil E₁) U₀) :=
    ((Row.nil (𝟙 x₀)).snoc (D.id E₁)).snoc ι
  have e₁ : (S.comp (P₁.comp P₂₃)).comp T = ((S.comp P₁).comp P₂₃).comp T :=
    congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S P₁ P₂₃).symm
  have e₂ : ((S.comp P₁).comp (.cons .nil U₀)).comp T =
      (S.comp (P₁.comp (.cons .nil U₀))).comp T :=
    congrArg (fun X => X.comp T) (Quiver.Path.comp_assoc S P₁ (.cons .nil U₀))
  obtain ⟨β₂, hβ₂, hu₂⟩ := hι (S.comp P₁) T (cast (congrArg (fun P => D.Cell P f g H) e₁) α)
  obtain ⟨β, hβ, hu⟩ := hμ S T (cast (congrArg (fun P => D.Cell P f g H) e₂) β₂)
  obtain ⟨σS, hSf, hSm⟩ := Rows.exists_idRows S
  obtain ⟨σT, hTf, hTm⟩ := Rows.exists_idRows T
  let σμ : Rows ((Row.nil (𝟙 x₀)).snoc μ) (Quiver.Path.comp .nil (P₁.comp P₂₃)) (𝟙 x₀)
      (𝟙 x₁) :=
    (Rows.nil (f := 𝟙 x₀) (𝟙 x₀)).snoc ρμ
  obtain ⟨σ₁, h1f, h1m⟩ := Rows.exists_append σS σμ
  obtain ⟨σ, hf, hm⟩ := Rows.exists_append σ₁ σT
  have F1 : HEq σ.flatten (((Row.id D.id (S.comp P₁)).append ((Row.nil (𝟙 x₁)).snoc ι)).append
      (Row.id D.id T)) := by
    refine hf.trans ?_
    refine (Row.append_heq rfl rfl h1f rfl rfl (heq_of_eq hTf)).trans ?_
    refine (Row.append_heq (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (congrArg (fun X => S.comp X) (Quiver.Path.nil_comp _))
      (Row.append_heq rfl rfl (heq_of_eq hSf) (Quiver.Path.nil_comp _) (Quiver.Path.nil_comp _)
        (Row.nil_append_heq (𝟙 x₀) ρμ)) rfl rfl HEq.rfl).trans ?_
    refine HEq.symm ?_
    refine (Row.append_heq rfl rfl (Row.append_heq rfl rfl
      (heq_of_eq (Row.id_append_id S P₁).symm) rfl rfl HEq.rfl) rfl rfl HEq.rfl).trans ?_
    refine Row.append_heq (Quiver.Path.comp_assoc S P₁ _) (Quiver.Path.comp_assoc S P₁ _) ?_
      rfl rfl HEq.rfl
    refine (Row.append_assoc_heq _ _ _).trans ?_
    exact Row.append_heq rfl rfl HEq.rfl rfl rfl
      (Row.append_snoc_heq (Row.id D.id P₁) (Row.nil (𝟙 x₁)) ι)
  have F2 : HEq (σ.map D.comp) (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
      (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
        D.GlobularCell (.cons .nil E₁) E))).append (Row.id D.id T)) := by
    refine hm.trans ?_
    refine Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) ?_ rfl rfl
      (Category.comp_id _) hTm
    refine h1m.trans ?_
    exact Row.append_heq_vert rfl rfl (Category.comp_id _) (Category.comp_id _) hSm rfl rfl
      (Category.comp_id _) (Row.nil_snoc_heq (D := D) rfl (Category.comp_id _)
        (Category.comp_id _) (cast_heq _ _).symm)
  have chain : ∀ β' : D.Cell ((S.comp (.cons .nil E)).comp T) f g H,
      HEq (D.comp (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append
        (Row.id D.id T))) σ.flatten)
        (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc
          (cast (by rw [Category.comp_id, Category.comp_id]; rfl) (D.comp μ ρμ) :
            D.GlobularCell (.cons .nil E₁) E))).append (Row.id D.id T))) := fun β' =>
    (D.assoc β' _ σ).trans (comp_heq_vert (D := D) rfl rfl (Category.comp_id _)
      (Category.comp_id _) rfl rfl HEq.rfl F2)
  refine ⟨β, ?_, fun β' hβ' => ?_⟩
  · refine (chain β).symm.trans ?_
    refine (comp_heq_vert (D := D) e₁ e₂.symm rfl rfl (Category.id_comp f) (Category.id_comp g)
      (hβ.trans (cast_heq _ _)) F1).trans ?_
    exact hβ₂.trans (cast_heq _ _)
  · have hγ : HEq (D.comp (cast (congrArg (fun P => D.Cell P f g H) e₂.symm)
        (cast (by rw [Category.id_comp, Category.id_comp]; rfl) (D.comp β'
          (((Row.id D.id S).append ((Row.nil (𝟙 x₀)).snoc μ)).append (Row.id D.id T))) :
            D.Cell ((S.comp (P₁.comp (.cons .nil U₀))).comp T) f g H))
        (((Row.id D.id (S.comp P₁)).append ((Row.nil (𝟙 x₁)).snoc ι)).append (Row.id D.id T)))
        (cast (congrArg (fun P => D.Cell P f g H) e₁) α) := by
      refine (comp_heq_vert (D := D) e₁.symm e₂ rfl rfl (Category.id_comp f).symm
        (Category.id_comp g).symm ((cast_heq _ _).trans (cast_heq _ _)) F1.symm).trans ?_
      exact ((chain β').trans hβ').trans (cast_heq _ _).symm
    have e := hu₂ _ hγ
    refine hu β' ?_
    exact (((cast_heq _ _).symm.trans (cast_heq _ _).symm).trans (heq_of_eq e)).trans
      (cast_heq _ _).symm

/-- The left unitor `𝟙 p ≫ F ≅ F`: `U ⊗ F` and `F` are both composites of the one-term sequence
`F` (Lemma 8.3.3 with the nullary composite `U`; the identity cell), hence isomorphic.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable def HorizontalBicategoryData.leftUnitor
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q : D.HorizontalBicategoryData U M} (F : p ⟶ q) : 𝟙 p ≫ F ≅ F :=
  HorizontalBicategoryData.compositeIso (Fs := .cons .nil F)
    ⟨(M (U p.as).obj F).obj, _, isComposite_unit_left (U p.as).isComposite (M _ F).isComposite⟩
    ⟨F, D.id F, isComposite_id F⟩

/-- The right unitor `F ≫ 𝟙 q ≅ F`: `F ⊗ U` and `F` are both composites of the one-term sequence
`F`, hence isomorphic.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma 8.3.3.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable def HorizontalBicategoryData.rightUnitor
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q : D.HorizontalBicategoryData U M} (F : p ⟶ q) : F ≫ 𝟙 q ≅ F :=
  HorizontalBicategoryData.compositeIso (Fs := .cons .nil F)
    ⟨(M F (U q.as).obj).obj, _, isComposite_unit_right (U q.as).isComposite (M F _).isComposite⟩
    ⟨F, D.id F, isComposite_id F⟩

/-- Left whiskering of an identity 2-cell is the identity (Mathlib's `Bicategory.whiskerLeft_id`):
the horizontal composite of the identity row against one composite is its comparison with
itself.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.whiskerLeft_id
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} (F : p ⟶ q) (G : q ⟶ r) :
    HorizontalBicategoryData.whiskerLeft F (𝟙 G) = 𝟙 (F ≫ G) :=
  Composite.compare_self (M F G)

/-- Right whiskering of an identity 2-cell is the identity (Mathlib's
`Bicategory.id_whiskerRight`).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem HorizontalBicategoryData.id_whiskerRight
    {U : ∀ x : C, D.Composite (.nil : HorPath D.Hor x x)}
    {M : ∀ {x y z : C} (E₁ : D.Hor x y) (E₂ : D.Hor y z), D.Composite (.cons (.cons .nil E₁) E₂)}
    {p q r : D.HorizontalBicategoryData U M} (F : p ⟶ q) (G : q ⟶ r) :
    HorizontalBicategoryData.whiskerRight (𝟙 F) G = 𝟙 (F ≫ G) :=
  Composite.compare_self (M F G)

end VirtualDoubleCategory

end CategoryTheory

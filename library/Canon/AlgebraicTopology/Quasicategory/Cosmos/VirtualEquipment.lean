import Canon.AlgebraicTopology.Quasicategory.Cosmos.Module
import Mathlib.Combinatorics.Quiver.Path

universe w v u

open CategoryTheory Limits SimplicialCategory HomotopicalAlgebra InfinityCosmos

namespace CategoryTheory

namespace VirtualDoubleCategory

variable {C : Type u} [Category.{v} C]

/-- The objects of `C` as vertices of the quiver `Hor` of horizontal arrows (a synonym, so that
its `Quiver` instance does not clash with the vertical arrows).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
def HorQuiver (_Hor : C → C → Type w) : Type u := C

/-- The horizontal arrows are the arrows of `HorQuiver Hor`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
instance (Hor : C → C → Type w) : Quiver (HorQuiver Hor) := ⟨Hor⟩

/-- A compatible sequence `a = a₀ ⇸ a₁ ⇸ ⋯ ⇸ aₙ = b` of horizontal arrows, `n ≥ 0`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
abbrev HorPath (Hor : C → C → Type w) (a b : C) : Type (max u w) :=
  Quiver.Path (V := HorQuiver Hor) a b

variable {Hor : C → C → Type w}

/-- A row of cells `αᵢ : Pᵢ ⇒ Fᵢ`, adjacent ones sharing a vertical arrow: `Row Cell S f g T` has
horizontal sources concatenating to `S`, targets `T`, outer vertical arrows `f`, `g`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
inductive Row (Cell : ∀ {a b c d : C}, HorPath Hor a b → (a ⟶ c) → (b ⟶ d) → Hor c d → Type w) :
    ∀ {a b c d : C}, HorPath Hor a b → (a ⟶ c) → (b ⟶ d) → HorPath Hor c d → Type (max u v w) where
  | nil {a c : C} (f : a ⟶ c) : Row Cell .nil f f .nil
  | snoc {a b b' c d d' : C} {S : HorPath Hor a b} {P : HorPath Hor b b'} {T : HorPath Hor c d}
      {F : Hor d d'} {f : a ⟶ c} {g : b ⟶ d} {h : b' ⟶ d'} :
      Row Cell S f g T → Cell P g h F → Row Cell (S.comp P) f h (T.cons F)

variable {Cell : ∀ {a b c d : C}, HorPath Hor a b → (a ⟶ c) → (b ⟶ d) → Hor c d → Type w}

/-- Concatenation of rows.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
def Row.append {a b c d : C} {S : HorPath Hor a b} {T : HorPath Hor c d} {f : a ⟶ c} {g : b ⟶ d}
    (ρ : Row Cell S f g T) : ∀ {b' d' : C} {S' : HorPath Hor b b'} {T' : HorPath Hor d d'}
      {h : b' ⟶ d'}, Row Cell S' g h T' → Row Cell (S.comp S') f h (T.comp T') :=
  fun ρ' => match ρ' with
  | .nil _ => ρ
  | .snoc ρ' α => Quiver.Path.comp_assoc (V := HorQuiver Hor) _ _ _ ▸ (ρ.append ρ').snoc α

/-- The row of identity cells on a compatible sequence `P`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
def Row.id (id : ∀ {a b : C} (F : Hor a b), Cell (.cons .nil F) (𝟙 a) (𝟙 b) F) :
    ∀ {a b : C} (P : HorPath Hor a b), Row Cell P (𝟙 a) (𝟙 b) P :=
  fun P => match P with
  | .nil => .nil _
  | .cons P F => (Row.id id P).snoc (id F)

/-- A row of rows over a row `ρ`: for each cell `βᵢ : Pᵢ ⇒ Fᵢ` of `ρ` a row `τᵢ` with target `Pᵢ`,
adjacent ones sharing a vertical arrow; their sources concatenate to `R`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
inductive Rows : ∀ {a b c d : C} {S : HorPath Hor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath Hor c d}, Row Cell S f g T →
      ∀ {a' b' : C}, HorPath Hor a' b' → (a' ⟶ a) → (b' ⟶ b) → Type (max u v w) where
  | nil {a a' c : C} {f : a ⟶ c} (k : a' ⟶ a) : Rows (Row.nil f) .nil k k
  | snoc {a b b' c d d' a' e e' : C} {S : HorPath Hor a b} {P : HorPath Hor b b'}
      {T : HorPath Hor c d} {F : Hor d d'} {f : a ⟶ c} {g : b ⟶ d} {h : b' ⟶ d'}
      {ρ : Row Cell S f g T} {β : Cell P g h F} {R : HorPath Hor a' e} {R' : HorPath Hor e e'}
      {k : a' ⟶ a} {l : e ⟶ b} {m : e' ⟶ b'} :
      Rows ρ R k l → Row Cell R' l m P → Rows (ρ.snoc β) (R.comp R') k m

/-- The concatenation of the rows of a row of rows over `ρ`: a row with target the source of `ρ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
def Rows.flatten : ∀ {a b c d : C} {S : HorPath Hor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath Hor c d} {ρ : Row Cell S f g T} {a' b' : C} {R : HorPath Hor a' b'}
    {k : a' ⟶ a} {l : b' ⟶ b}, Rows ρ R k l → Row Cell R k l S :=
  fun σ => match σ with
  | .nil k => .nil k
  | .snoc σ τ => σ.flatten.append τ

/-- Composing each cell `βᵢ` of `ρ` with its row `τᵢ`, by a given composition law.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
def Rows.map (comp : ∀ {a b c d c' d' : C} {S : HorPath Hor a b} {T : HorPath Hor c d}
      {k : a ⟶ c} {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : Hor c' d'},
      Cell T f g G → Row Cell S k l T → Cell S (k ≫ f) (l ≫ g) G) :
    ∀ {a b c d : C} {S : HorPath Hor a b} {f : a ⟶ c} {g : b ⟶ d} {T : HorPath Hor c d}
      {ρ : Row Cell S f g T} {a' b' : C} {R : HorPath Hor a' b'} {k : a' ⟶ a} {l : b' ⟶ b},
      Rows ρ R k l → Row Cell R (k ≫ f) (l ≫ g) T :=
  fun σ => match σ with
  | .nil k => .nil (k ≫ _)
  | .snoc (β := β) σ τ => (σ.map comp).snoc (comp β τ)

end VirtualDoubleCategory

open VirtualDoubleCategory in
/-- A virtual double category (fc-multicategory): a category `C` of objects and vertical arrows,
horizontal arrows `Hor a b`, cells `Cell P f g F` from a compatible sequence `P : a ⇸ ⋯ ⇸ b`
(`n ≥ 0`) to `F : c ⇸ d` over `f : a ⟶ c`, `g : b ⟶ d`, a composite of a cell with a row of cells
on its source, identity cells, associative and unital (stated as `HEq`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.3.2.
Catalogue: ht-def-virtual-double-category. -/
structure VirtualDoubleCategory (C : Type u) [Category.{v} C] where
  /-- Horizontal arrows `a ⇸ b`. -/
  Hor : C → C → Type w
  /-- Cells `P ⇒ F` over vertical arrows `f`, `g`. -/
  Cell : ∀ {a b c d : C}, HorPath Hor a b → (a ⟶ c) → (b ⟶ d) → Hor c d → Type w
  /-- The composite `γ ∘ (β₁, …, βₙ)`. -/
  comp : ∀ {a b c d c' d' : C} {S : HorPath Hor a b} {T : HorPath Hor c d} {k : a ⟶ c}
    {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : Hor c' d'},
    Cell T f g G → Row Cell S k l T → Cell S (k ≫ f) (l ≫ g) G
  /-- The identity cell `id_F`. -/
  id : ∀ {a b : C} (F : Hor a b), Cell (.cons .nil F) (𝟙 a) (𝟙 b) F
  id_comp : ∀ {a b c d : C} {P : HorPath Hor a b} {F : Hor c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell P f g F), HEq (comp (id F) ((Row.nil f).snoc α)) α
  comp_id : ∀ {a b c d : C} {P : HorPath Hor a b} {F : Hor c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell P f g F), HEq (comp α (Row.id id P)) α
  assoc : ∀ {a b c d c' d' : C} {S : HorPath Hor a b} {T : HorPath Hor c d} {k : a ⟶ c}
    {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : Hor c' d'} (γ : Cell T f g G)
    (ρ : Row Cell S k l T) {a' b' : C} {R : HorPath Hor a' b'} {m : a' ⟶ a} {n : b' ⟶ b}
    (σ : Rows ρ R m n), HEq (comp (comp γ ρ) σ.flatten) (comp γ (σ.map comp))

namespace VirtualDoubleCategory

variable {C : Type u} [Category.{v} C] (D : VirtualDoubleCategory.{w} C)

/-- In-line cells `μ : E₁ ⨰ ⋯ ⨰ Eₙ ⇒ E`: cells whose vertical boundaries are identities (the
unlabelled identity-boundary unary cell being `D.id E`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Notation 4.3.1, Definition 4.1.11; Shulman, Framed bicategories and monoidal fibrations,
arXiv:0706.1286.
Catalogue: ht-not-streamlined-notational-conventions-for-virtual-equipment-dia. -/
abbrev GlobularCell {a b : C} (Es : HorPath D.Hor a b) (E : D.Hor a b) : Type w :=
  D.Cell Es (𝟙 a) (𝟙 b) E

/-- A unary cell `ρ : E' ⇒ E` over `fa`, `fb` is cartesian: every cell `α : P ⇒ E` over `f ≫ fa`,
`g ≫ fb` factors uniquely as `ρ ∘ β` with `β : P ⇒ E'` over `f`, `g` (Proposition 8.2.1).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.2.5.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5, Proposition 4.2.2; Arkor–McDermott, The formal theory of relative monads,
arXiv:2302.14014, Definition 2.7; Kawase, Double categories of profunctors, arXiv:2504.11099.
Catalogue: ht-def-virtual-equipment. -/
abbrev IsCartesian {a b a' b' : C} {E : D.Hor a b} {E' : D.Hor a' b'} {fa : a' ⟶ a} {fb : b' ⟶ b}
    (ρ : D.Cell (.cons .nil E') fa fb E) : Prop :=
  ∀ {x y : C} {P : HorPath D.Hor x y} {f : x ⟶ a'} {g : y ⟶ b'} (α : D.Cell P (f ≫ fa) (g ≫ fb) E),
    ∃! β : D.Cell P f g E', HEq (D.comp ρ ((Row.nil f).snoc β)) α

/-- `μ : E₁ ⨰ ⋯ ⨰ Eₙ ⇒ E` exhibits `E` as a composite of `Es` (is cocartesian): every cell with
source `S, Es, T` factors uniquely as `β ∘ (id_S, μ, id_T)` with `β` of source `S, E, T`. For `Es`
empty this is the nullary cocartesian cell of a unit (Proposition 8.2.4).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2; Kawase, Double categories of profunctors, arXiv:2504.11099, Definition 2.27.
Catalogue: ht-def-composite-tensor-product-of-profunctors-in-a-virtual-equipme. -/
abbrev IsComposite {a b : C} {Es : HorPath D.Hor a b} {E : D.Hor a b} (μ : D.GlobularCell Es E) :
    Prop :=
  ∀ {x y x' y' : C} (S : HorPath D.Hor x a) (T : HorPath D.Hor b y) {H : D.Hor x' y'}
    {f : x ⟶ x'} {g : y ⟶ y'} (α : D.Cell ((S.comp Es).comp T) f g H),
    ∃! β : D.Cell ((S.comp (.cons .nil E)).comp T) f g H, HEq (D.comp β
      (((Row.id D.id S).append ((Row.nil (𝟙 a)).snoc μ)).append (Row.id D.id T))) α

/-- A virtual equipment: every horizontal arrow `E : a ⇸ b` has, along any `fa : a' ⟶ a`,
`fb : b' ⟶ b`, a restriction `E(fb, fa) : a' ⇸ b'` with a cartesian cell, and every object has a
unit `a ⇸ a` with a nullary cocartesian cell.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.2.5.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.2.5, Proposition 4.2.2; Arkor–McDermott, The formal theory of relative monads,
arXiv:2302.14014, Definition 2.7; Kawase, Double categories of profunctors, arXiv:2504.11099.
Catalogue: ht-def-virtual-equipment. -/
structure IsVirtualEquipment : Prop where
  restriction : ∀ {a b a' b' : C} (E : D.Hor a b) (fa : a' ⟶ a) (fb : b' ⟶ b),
    ∃ (E' : D.Hor a' b') (ρ : D.Cell (.cons .nil E') fa fb E), D.IsCartesian ρ
  unit : ∀ a : C, ∃ (U : D.Hor a a) (ι : D.GlobularCell .nil U), D.IsComposite ι

/-- A composite of the compatible sequence `Es`: a horizontal arrow with a cocartesian cell.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.3.2; Kawase, Double categories of profunctors, arXiv:2504.11099, Definition 2.27.
Catalogue: ht-def-composite-tensor-product-of-profunctors-in-a-virtual-equipme. -/
structure Composite {a b : C} (Es : HorPath D.Hor a b) where
  /-- The composite `E`. -/
  obj : D.Hor a b
  /-- The cocartesian cell `E₁ ⨰ ⋯ ⨰ Eₙ ⇒ E`. -/
  cell : D.GlobularCell Es obj
  isComposite : D.IsComposite cell

/-- `E₁ ⊗ E₂`: the codomain of a (chosen) cocartesian cell `E₁ ⨰ E₂ ⇒ E₁ ⊗ E₂`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 248.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
§4.3, prose after Definition 4.3.2.
Catalogue: ht-not-tensor-product-notation-for-profunctor-composition. -/
noncomputable def tensor {a b c : C} (E₁ : D.Hor a b) (E₂ : D.Hor b c)
    (h : Nonempty (D.Composite (.cons (.cons .nil E₁) E₂))) : D.Hor a c :=
  h.some.obj

/-- The horizontal composite `α₁ ∗ ⋯ ∗ αₙ : E ⇒ F` of a row `αs` from `Es` to `Fs` with chosen
composites `E`, `F`: the unique cell with `(α₁ ∗ ⋯ ∗ αₙ) ∘ μ_E = μ_F ∘ αs` (8.3.17).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868.
Catalogue: ht-def-horizontal-composition-of-unary-cells. -/
noncomputable def hcomp {a b c d : C} {Es : HorPath D.Hor a b} {Fs : HorPath D.Hor c d}
    {f : a ⟶ c} {g : b ⟶ d} (cE : D.Composite Es) (cF : D.Composite Fs)
    (αs : Row D.Cell Es f g Fs) : D.Cell (.cons .nil cE.obj) f g cF.obj :=
  Classical.choose (cE.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]
    exact (congrArg (fun P => D.Cell P f g cF.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es).symm)) (D.comp cF.cell αs)))

/-- Congruence of `D.comp` in the one cell of a one-cell row, across a change of its vertical
boundary (used for the category laws of the 2-cells of `HorizontalBicategoryData`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-def-virtual-double-category. -/
private theorem comp_snoc_heq {a b c d c' d' : C} {P : HorPath D.Hor a b} {F : D.Hor c d}
    {f : c ⟶ c'} {g : d ⟶ d'} {G : D.Hor c' d'} (γ : D.Cell (.cons .nil F) f g G)
    {k k' : a ⟶ c} {l l' : b ⟶ d} (hk : k = k') (hl : l = l') (α : D.Cell P k l F)
    (α' : D.Cell P k' l' F) (h : HEq α α') :
    HEq (D.comp γ ((Row.nil k).snoc α)) (D.comp γ ((Row.nil k').snoc α')) := by
  subst hk hl
  cases eq_of_heq h
  rfl

/-- Congruence of `D.comp` in the outer cell, across a change of its vertical boundary.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.1.8.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.6; Riehl–Verity, Infinity category theory from scratch, Definition 4.3.3;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014.
Catalogue: ht-def-virtual-double-category. -/
private theorem comp_heq_of_heq {a b c d c' d' : C} {S : HorPath D.Hor a b} {T : HorPath D.Hor c d}
    {k : a ⟶ c} {l : b ⟶ d} {G : D.Hor c' d'} {f f' : c ⟶ c'} {g g' : d ⟶ d'} (hf : f = f')
    (hg : g = g') (γ : D.Cell T f g G) (γ' : D.Cell T f' g' G) (h : HEq γ γ')
    (ρ : Row D.Cell S k l T) : HEq (D.comp γ ρ) (D.comp γ' ρ) := by
  subst hf hg
  cases eq_of_heq h
  rfl

/-- The horizontal bicategory data of `D` on chosen units `U a : a ⇸ a` (composites of the empty
sequence) and chosen binary composites `M E₁ E₂ = E₁ ⊗ E₂`: objects of `D`, 1-cells the horizontal
arrows, 2-cells the globular unary cells.
All horizontal arrows of `D` are assumed composable: `M` asks a composite of every composable pair
of `D.Hor`. In `𝕄od(𝒦)` not all horizontally composable modules can be composed (Definition 8.4.12),
so there `D` is to be taken a full sub-virtual double category on a class of modules that contains
the chosen units and is closed under the chosen binary composites; the various
horizontal bicategories are the choices of `D`, `U`, `M`.
Not claimed: that sub-virtual double category is not constructed here.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
structure HorizontalBicategoryData (U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a))
    (M : ∀ {a b c : C} (E₁ : D.Hor a b) (E₂ : D.Hor b c), D.Composite (.cons (.cons .nil E₁) E₂))
    where
  /-- The underlying object. -/
  as : C

variable {D} {U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a)}
  {M : ∀ {a b c : C} (E₁ : D.Hor a b) (E₂ : D.Hor b c), D.Composite (.cons (.cons .nil E₁) E₂)}

/-- The 1-cells are the horizontal arrows; the identity 1-cell of `a` is the chosen unit `U a`
and the composite `E₁ ≫ E₂` is the chosen composite `E₁ ⊗ E₂` (first `E₁`, then `E₂`). This is
the 1-cell data only: a horizontal arrow `a ⇸ b` is a 1-cell `a ⟶ b`, composed in path order, and
every horizontal arrow of `D` is a 1-cell, so all of them are assumed composable (through `M`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
instance : CategoryStruct.{w} (D.HorizontalBicategoryData U M) where
  Hom a b := D.Hor a.as b.as
  id a := (U a.as).obj
  comp E₁ E₂ := (M E₁ E₂).obj

/-- The 2-cells `F ⟶ G` are the unary cells `F ⇒ G` with identity vertical boundaries, composed
(`α ≫ β = β ∘ α`) in `D`; the category laws are the unit and associativity laws of `D`. A later
`Bicategory` instance takes this one as its `homCategory` (its default `by infer_instance`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
instance homCategory (a b : D.HorizontalBicategoryData U M) : Category.{w} (a ⟶ b) where
  Hom F G := D.GlobularCell (.cons .nil F) G
  id F := D.id F
  comp α β := cast (by rw [Category.comp_id, Category.comp_id]; rfl)
    (D.comp β ((Row.nil (𝟙 a.as)).snoc α))
  id_comp α := eq_of_heq ((cast_heq _ _).trans (D.comp_id α))
  comp_id α := eq_of_heq ((cast_heq _ _).trans (D.id_comp α))
  assoc {F G H I} α β γ := by
    apply eq_of_heq
    refine (cast_heq _ _).trans (((comp_snoc_heq D γ (Category.comp_id _).symm
      (Category.comp_id _).symm _ _ (cast_heq _ _)).trans
      (D.assoc γ ((Row.nil (𝟙 a.as)).snoc β)
        ((Rows.nil (𝟙 a.as)).snoc ((Row.nil (𝟙 a.as)).snoc α))).symm).trans
      ((comp_heq_of_heq D (Category.comp_id _) (Category.comp_id _) _ _ (cast_heq _ _).symm
        _).trans (cast_heq _ _).symm))

/-- Left whiskering `F ◁ η : F ⊗ G ⟶ F ⊗ H`: the horizontal composite (Definition 8.3.16) of the
row `(id_F, η)` against the chosen composites.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable def HorizontalBicategoryData.whiskerLeft {a b c : D.HorizontalBicategoryData U M}
    (F : a ⟶ b) {G H : b ⟶ c} (η : G ⟶ H) : F ≫ G ⟶ F ≫ H :=
  D.hcomp (M F G) (M F H) (((Row.nil (𝟙 a.as)).snoc (D.id F)).snoc η)

/-- Right whiskering `η ▷ H : F ⊗ H ⟶ G ⊗ H`: the horizontal composite of the row `(η, id_H)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.3.19.
See more: Kawase, Double categories of profunctors, arXiv:2504.11099, Notation 2.37.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.16.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
noncomputable def HorizontalBicategoryData.whiskerRight {a b c : D.HorizontalBicategoryData U M}
    {F G : a ⟶ b} (η : F ⟶ G) (H : b ⟶ c) : F ≫ H ⟶ G ≫ H :=
  D.hcomp (M F H) (M G H) (((Row.nil (𝟙 a.as)).snoc η).snoc (D.id H))

end VirtualDoubleCategory

namespace InfinityCosmos

variable {K : Type u} [Category.{v} K] [SimplicialCategory K] [CategoryWithFibrations K]
  [HasBinaryProducts K]

/-- A module `A ←q– E –p→ B` (over the product `A ⨯ B`), as a horizontal arrow `A ⇸ B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.5.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.8, Definition 4.1.11; Riehl–Verity, On the construction of limits and colimits in
∞-categories, arXiv:1808.09835.
Catalogue: ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
structure ModuleSpan (A B : K) where
  /-- The total ∞-category `E`. -/
  obj : K
  /-- The leg `q : E ↠ A`. -/
  q : obj ⟶ A
  /-- The leg `p : E ↠ B`. -/
  p : obj ⟶ B
  isModule : IsModule (prodIsProd A B) q p

/-- `A₀ ←q– P –p→ Aₙ` is the composite two-sided fibration `E₁ ⨰ ⋯ ⨰ Eₙ` of a compatible
sequence of modules: iterated (enriched) pullbacks; for `n = 0` the identity span of `A₀`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Notation 4.3.1, Definition 4.1.11; Shulman, Framed bicategories and monoidal fibrations,
arXiv:0706.1286.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.5.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.8; Definition 4.1.11.
Catalogue: ht-not-streamlined-notational-conventions-for-virtual-equipment-dia,
ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
inductive IsPullbackComposite :
    ∀ {A B : K}, VirtualDoubleCategory.HorPath (ModuleSpan (K := K)) A B →
      ∀ {P : K}, (P ⟶ A) → (P ⟶ B) → Prop where
  | nil (A : K) : IsPullbackComposite .nil (𝟙 A) (𝟙 A)
  | snoc {A B B' P Q : K} {Es : VirtualDoubleCategory.HorPath ModuleSpan A B} {q : P ⟶ A}
      {p : P ⟶ B} (E : ModuleSpan B B') {π₁ : Q ⟶ P} {π₂ : Q ⟶ E.obj} (w : π₁ ≫ p = π₂ ≫ E.q) :
      IsPullbackComposite Es q p → IsEnrichedLimit (PullbackCone.mk π₁ π₂ w) →
      IsPullbackComposite (Es.cons E) (π₁ ≫ q) (π₂ ≫ E.p)

/-- `L` with projections `ℓ₁, ℓ₂, ℓ₃` is the pullback composite `F ×_A Z ×_B G` of three spans,
formed as two successive enriched pullbacks.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.5.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.8; Definition 4.1.11.
Catalogue: ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
def IsTriplePullback {A B F Z G L : K} (pF : F ⟶ A) (qZ : Z ⟶ A) (pZ : Z ⟶ B) (qG : G ⟶ B)
    (ℓ₁ : L ⟶ F) (ℓ₂ : L ⟶ Z) (ℓ₃ : L ⟶ G) : Prop :=
  ∃ (M : K) (u : M ⟶ F) (v : M ⟶ Z) (w : u ≫ pF = v ≫ qZ) (t : L ⟶ M)
    (w' : t ≫ v ≫ pZ = ℓ₃ ≫ qG), IsEnrichedLimit (PullbackCone.mk u v w) ∧
      IsEnrichedLimit (PullbackCone.mk t ℓ₃ w') ∧ t ≫ u = ℓ₁ ∧ t ≫ v = ℓ₂

/-- `m : E₁ ⨰ ⋯ ⨰ Eₙ ⟶ E` over `A × B` exhibits the module `E` as a strong composite of `Es`: for
all compatible `Fs : X ⇸ A`, `Gs : B ⇸ Y` (composites `F`, `G`) and modules `H : X ⇸ Y`,
precomposition with `F ⨰ m ⨰ G` is an equivalence `Fun_{X×Y}(F⨰E⨰G, H) ≃ Fun_{X×Y}(F⨰Es⨰G, H)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.3.5.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Observation 4.3.8; Definition 4.1.11.
Catalogue: ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
def IsStrongComposite {A B P : K} (Es : VirtualDoubleCategory.HorPath ModuleSpan A B)
    (q : P ⟶ A) (p : P ⟶ B) (E : ModuleSpan A B) (m : P ⟶ E.obj) : Prop :=
  IsPullbackComposite Es q p ∧ m ≫ E.q = q ∧ m ≫ E.p = p ∧
  ∀ {X Y F G L₁ L₂ : K} (Fs : VirtualDoubleCategory.HorPath ModuleSpan X A)
    (Gs : VirtualDoubleCategory.HorPath ModuleSpan B Y) (H : ModuleSpan X Y) {qF : F ⟶ X}
    {pF : F ⟶ A} {qG : G ⟶ B} {pG : G ⟶ Y} {ℓ₁ : L₁ ⟶ F} {ℓP : L₁ ⟶ P} {ℓ₃ : L₁ ⟶ G}
    {ℓ₁' : L₂ ⟶ F} {ℓE : L₂ ⟶ E.obj} {ℓ₃' : L₂ ⟶ G} (k : L₁ ⟶ L₂),
    IsPullbackComposite Fs qF pF → IsPullbackComposite Gs qG pG →
    IsTriplePullback pF q p qG ℓ₁ ℓP ℓ₃ → IsTriplePullback pF E.q E.p qG ℓ₁' ℓE ℓ₃' →
    k ≫ ℓ₁' = ℓ₁ → k ≫ ℓE = ℓP ≫ m → k ≫ ℓ₃' = ℓ₃ →
    ∃ φ : (twoSidedIsofibFunSpace (prodIsProd X Y) (Over.mk (prod.lift (ℓ₁' ≫ qF) (ℓ₃' ≫ pG)))
        (Over.mk (prod.lift H.q H.p)) : SSet.{v}) ⟶ (twoSidedIsofibFunSpace (prodIsProd X Y)
          (Over.mk (prod.lift (ℓ₁ ≫ qF) (ℓ₃ ≫ pG))) (Over.mk (prod.lift H.q H.p)) : SSet.{v}),
      φ ≫ SSet.Subcomplex.ι _ = SSet.Subcomplex.ι _ ≫ eHomWhiskerRight SSet k H.obj ∧
        IsHoEquivalence (C := SSet.{v}) φ

/-- `Hom_A : A ⇸ A`: the arrow ∞-category `A ←p₁– A^𝟚 –p₀→ A` regarded as a module from `A` to `A`
(contravariant variable on the left), so that its restriction along `g`, `f` is `Hom_A(f, g)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 244.
See more: Riehl–Verity, Infinity category theory from scratch, Example 4.1.3.
Catalogue: ht-not-notation-hom-a-for-the-arrow-category-regarded-as-a-module. -/
noncomputable abbrev ArrowObject.homModule {A : K} (P : ArrowObject A) : WalkingSpan ⥤ K :=
  span P.cod P.dom

end InfinityCosmos

end CategoryTheory

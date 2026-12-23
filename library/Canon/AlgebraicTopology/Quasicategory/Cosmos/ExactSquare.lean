import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment
import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension

universe w v u

open CategoryTheory

namespace CategoryTheory.VirtualDoubleCategory

variable {C : Type u} [Category.{v} C] (D : VirtualDoubleCategory.{w} C)

/-- The left representation `Hom_B(f, B) : b ⇸ a` of `f : a ⟶ b`: a restriction of the unit
`U : b ⇸ b` along `𝟙 b` and `f`, i.e. a horizontal arrow with a cartesian cell over `𝟙 b`, `f`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §8.4.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-representable-profunctor-of-a-functor. -/
structure LeftRepresentation {a b : C} (U : D.Composite (.nil : HorPath D.Hor b b))
    (f : a ⟶ b) where
  /-- The module `Hom_B(f, B)`. -/
  obj : D.Hor b a
  /-- The cell `Hom_B(f, B) ⇒ Hom_B` over `𝟙 b`, `f`. -/
  cell : D.Cell (.cons .nil obj) (𝟙 b) f U.obj
  isCartesian : D.IsCartesian cell

/-- The right representation `Hom_B(B, f) : a ⇸ b` of `f : a ⟶ b`: a restriction of the unit
`U : b ⇸ b` along `f` and `𝟙 b`, i.e. a horizontal arrow with a cartesian cell over `f`, `𝟙 b`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §8.4.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-representable-profunctor-of-a-functor. -/
structure RightRepresentation {a b : C} (U : D.Composite (.nil : HorPath D.Hor b b))
    (f : a ⟶ b) where
  /-- The module `Hom_B(B, f)`. -/
  obj : D.Hor a b
  /-- The cell `Hom_B(B, f) ⇒ Hom_B` over `f`, `𝟙 b`. -/
  cell : D.Cell (.cons .nil obj) f (𝟙 b) U.obj
  isCartesian : D.IsCartesian cell

variable {D}

/-- `e` is the identity element `id_f` of `Hom_B(f, B)`: a nullary cell over `f`, `𝟙 a` whose
composite with the cartesian cell is the unit cell of `U` restricted along `f`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §8.4.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-representable-profunctor-of-a-functor. -/
def LeftRepresentation.IsUnitElement {a b : C} {U : D.Composite (.nil : HorPath D.Hor b b)}
    {f : a ⟶ b} (L : D.LeftRepresentation U f)
    (e : D.Cell (.nil : HorPath D.Hor a a) f (𝟙 a) L.obj) : Prop :=
  HEq (D.comp L.cell ((Row.nil f).snoc e)) (D.comp U.cell (Row.nil f))

/-- `e` is the identity element `id_f` of `Hom_B(B, f)`: a nullary cell over `𝟙 a`, `f` whose
composite with the cartesian cell is the unit cell of `U` restricted along `f`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §8.4.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-con-representable-profunctor-of-a-functor. -/
def RightRepresentation.IsUnitElement {a b : C} {U : D.Composite (.nil : HorPath D.Hor b b)}
    {f : a ⟶ b} (R : D.RightRepresentation U f)
    (e : D.Cell (.nil : HorPath D.Hor a a) (𝟙 a) f R.obj) : Prop :=
  HEq (D.comp R.cell ((Row.nil (𝟙 a)).snoc e)) (D.comp U.cell (Row.nil f))

/-- `ν : K ⨰ R ⇒ F` exhibits `R : b ⇸ c` as a right extension of `F : a ⇸ c` along `K : a ⇸ b`:
every cell `K ⨰ E₁ ⨰ ⋯ ⨰ Eₙ ⇒ F` (`n ≥ 0`) factors uniquely as `ν ∘ (id_K, μ)`,
`μ : E₁ ⨰ ⋯ ⨰ Eₙ ⇒ R`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.1.2.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 4.4.1 (right lifting: dual,
used in Proposition 4.4.5(ii)); Arkor–McDermott, The formal theory of relative monads,
arXiv:2302.14014.
Catalogue: ht-def-kan-extension-3. -/
def IsRightExtension {a b c : C} {K : D.Hor a b} {F : D.Hor a c} {R : D.Hor b c}
    (ν : D.GlobularCell (.cons (.cons .nil K) R) F) : Prop :=
  ∀ (Es : HorPath D.Hor b c) (θ : D.GlobularCell ((.cons .nil K : HorPath D.Hor a b).comp Es) F),
    ∃! μ : D.GlobularCell Es R, HEq (D.comp ν (((Row.nil (𝟙 a)).snoc (D.id K)).snoc μ)) θ

/-- `ε : L ⨰ H ⇒ F` exhibits `L : a ⇸ b` as a right lifting of `F : a ⇸ c` through `H : b ⇸ c`:
every cell `E₁ ⨰ ⋯ ⨰ Eₙ ⨰ H ⇒ F` (`n ≥ 0`) factors uniquely as `ε ∘ (μ, id_H)`,
`μ : E₁ ⨰ ⋯ ⨰ Eₙ ⇒ L`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.1.2.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 4.4.1 (right lifting: dual,
used in Proposition 4.4.5(ii)); Arkor–McDermott, The formal theory of relative monads,
arXiv:2302.14014.
Catalogue: ht-def-kan-extension-3. -/
def IsRightLifting {a b c : C} {H : D.Hor b c} {F : D.Hor a c} {L : D.Hor a b}
    (ε : D.GlobularCell (.cons (.cons .nil L) H) F) : Prop :=
  ∀ (Es : HorPath D.Hor a b) (θ : D.GlobularCell (Es.cons H) F),
    ∃! μ : D.GlobularCell Es L, HEq (D.comp ε (((Row.nil (𝟙 a)).snoc μ).snoc (D.id H))) θ

variable (D)

/-- The covariant embedding `hK → Mod(K)`: identity on objects, `f ↦ Hom_B(B, f)`, and a 2-cell
`α : f ⇒ g` to the cell `Hom_B(B, f) ⇒ Hom_B(B, g)` sending the identity element `id_f` to `α`
(Proposition 8.4.11). The 2-cell action is carried with its law: its existence is Prop. 8.4.11.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.4.12.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Remark 4.4.12 with Lemma 4.4.11; Riehl–Verity, Infinity category theory from scratch.
Catalogue: ht-def-the-covariant-and-contravariant-embeddings. -/
structure CovariantEmbedding (U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a)) where
  /-- `f ↦ Hom_B(B, f)`. -/
  rep : ∀ {a b : C} (f : a ⟶ b), D.RightRepresentation (U b) f
  /-- The action on 2-cells. -/
  map₂ : ∀ {a b : C} {f g : a ⟶ b}, D.Cell (.nil : HorPath D.Hor a a) g f (U b).obj →
    D.GlobularCell (.cons .nil (rep f).obj) (rep g).obj
  map₂_spec : ∀ {a b : C} {f g : a ⟶ b} (α : D.Cell (.nil : HorPath D.Hor a a) g f (U b).obj),
    ∃ e : D.Cell (.nil : HorPath D.Hor a a) (𝟙 a) f (rep f).obj, (rep f).IsUnitElement e ∧
      HEq (D.comp (rep g).cell ((Row.nil _).snoc (D.comp (map₂ α) ((Row.nil (𝟙 a)).snoc e)))) α

/-- The contravariant embedding `hK^coop → Mod(K)`: identity on objects, `f ↦ Hom_B(f, B)`, and a
2-cell `α : f ⇒ g` to the cell `Hom_B(g, B) ⇒ Hom_B(f, B)` sending the identity element `id_g` to
`α` (Proposition 8.4.11). The 2-cell action is carried with its law, as for the covariant one.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 8.4.12.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Remark 4.4.12 with Lemma 4.4.11; Riehl–Verity, Infinity category theory from scratch.
Catalogue: ht-def-the-covariant-and-contravariant-embeddings. -/
structure ContravariantEmbedding (U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a)) where
  /-- `f ↦ Hom_B(f, B)`. -/
  rep : ∀ {a b : C} (f : a ⟶ b), D.LeftRepresentation (U b) f
  /-- The action on 2-cells. -/
  map₂ : ∀ {a b : C} {f g : a ⟶ b}, D.Cell (.nil : HorPath D.Hor a a) g f (U b).obj →
    D.GlobularCell (.cons .nil (rep g).obj) (rep f).obj
  map₂_spec : ∀ {a b : C} {f g : a ⟶ b} (α : D.Cell (.nil : HorPath D.Hor a a) g f (U b).obj),
    ∃ e : D.Cell (.nil : HorPath D.Hor a a) g (𝟙 a) (rep g).obj, (rep g).IsUnitElement e ∧
      HEq (D.comp (rep f).cell ((Row.nil _).snoc (D.comp (map₂ α) ((Row.nil g).snoc e)))) α

/-- The vertical embedding `hK → Mod(K)` on 2-cells: `α : f ⇒ g` goes to the unique unary cell
`Hom_A ⇒ Hom_B` over `g`, `f` whose composite with the unit cell of `Hom_A` is `α` (the third
bijection of Proposition 8.4.11); on objects and 1-cells it is the identity.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark 8.4.13.
See more: Riehl–Verity, Infinity category theory from scratch, Lemma 4.3.13 (middle cell).
Catalogue: ht-con-the-vertical-embedding-of-the-homotopy-2-category-into-modul. -/
noncomputable def verticalMap₂ (U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a)) {a b : C}
    {f g : a ⟶ b} (α : D.Cell (.nil : HorPath D.Hor a a) g f (U b).obj) :
    D.Cell (.cons .nil (U a).obj) g f (U b).obj :=
  Classical.choose ((U a).isComposite .nil .nil α).exists

/-- The square `α : h ≫ f ⇒ k ≫ g` (`k : d ⟶ c`, `h : d ⟶ b`, `g : c ⟶ a`, `f : b ⟶ a`) is exact:
`ρ` exhibits `H` as the comma module `Hom_A(f, g)`, and the cell
`ν : Hom_C(k, C) ⨰ Hom_B(B, h) ⇒ Hom_A(f, g)` corresponding to `α` (it sends the pair of identity
elements to `α`, Lemma 8.1.16) exhibits `Hom_A(f, g)` as the composite `Hom_C(k, C) ⊗ Hom_B(B, h)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.2.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 5.1.1.
Catalogue: ht-def-exact-square. -/
def IsExactSquare (U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a)) {a b c d : C}
    {f : b ⟶ a} {g : c ⟶ a} {h : d ⟶ b} {k : d ⟶ c} (Lk : D.LeftRepresentation (U c) k)
    (Rh : D.RightRepresentation (U b) h) {H : D.Hor c b} (ρ : D.Cell (.cons .nil H) g f (U a).obj)
    (α : D.Cell (.nil : HorPath D.Hor d d) (k ≫ g) (h ≫ f) (U a).obj) : Prop :=
  D.IsCartesian ρ ∧ ∃ (ν : D.GlobularCell (.cons (.cons .nil Lk.obj) Rh.obj) H)
    (ek : D.Cell (.nil : HorPath D.Hor d d) k (𝟙 d) Lk.obj)
    (eh : D.Cell (.nil : HorPath D.Hor d d) (𝟙 d) h Rh.obj), Lk.IsUnitElement ek ∧
    Rh.IsUnitElement eh ∧
    HEq (D.comp ρ ((Row.nil _).snoc (D.comp ν (((Row.nil k).snoc ek).snoc eh)))) α ∧
    D.IsComposite ν

end CategoryTheory.VirtualDoubleCategory

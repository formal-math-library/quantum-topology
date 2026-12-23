import Canon.AlgebraicTopology.Quasicategory.Cosmos.Arrow
import Canon.CategoryTheory.TwoCategory.Mates
import Mathlib.CategoryTheory.Bicategory.EqToHom
/-!
# Representations of functors in an ∞-cosmos and fibered adjunctions

The left and right representations of a functor in an ∞-cosmos, the strict slices of a strict
2-category, and adjunctions in such a slice: fibered adjunctions, initial and terminal elements over
a base, and the adjoints of the composition of arrows.
-/

universe w v u

open CategoryTheory Limits HomotopicalAlgebra Bicategory

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `(E, ⌜φ⌝, q₁, q₀)` is the left representation `Hom_B(f, B)` of `f : A ⟶ B`: the comma of the
cospan `B --𝟙--> B <--f-- A`, with `q₁ : E ⟶ B`, `q₀ : E ⟶ A` (the left comma cone over `f`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.5.1.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020), §3.3,
opening paragraph; Etingof et al., Introduction to representation theory, arXiv:0901.0827.
Catalogue: ht-def-left-and-right-representations-of-a-functor. -/
def IsLeftRepresentation {A B E : C} (P : ArrowObject B) (f : A ⟶ B) (φ : E ⟶ P.obj)
    (q₁ : E ⟶ B) (q₀ : E ⟶ A) : Prop :=
  IsComma P f (𝟙 B) φ q₁ q₀

/-- `(E, ⌜φ⌝, q₁, q₀)` is the right representation `Hom_B(B, f)` of `f : A ⟶ B`: the comma of the
cospan `A --f--> B <--𝟙-- B`, with `q₁ : E ⟶ A`, `q₀ : E ⟶ B` (the right comma cone over `f`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.5.1.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020), §3.3,
opening paragraph; Etingof et al., Introduction to representation theory, arXiv:0901.0827.
Catalogue: ht-def-left-and-right-representations-of-a-functor. -/
def IsRightRepresentation {A B E : C} (P : ArrowObject B) (f : A ⟶ B) (φ : E ⟶ P.obj)
    (q₁ : E ⟶ A) (q₀ : E ⟶ B) : Prop :=
  IsComma P (𝟙 B) f φ q₁ q₀

variable [CategoryWithFibrations C]

/-- The comma `Hom_A(f, g) ↠ D × B` of `D --g--> A <--f-- B` is left representable: for some
`ℓ : B ⟶ D` it is fibered equivalent over `D × B` to a left representation `Hom_D(ℓ, D)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.5.2.
See more: Riehl, Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-def-left-and-right-representable-comma-categories. -/
def IsLeftRepresentable {A B D E : C} (P : ArrowObject A) (f : B ⟶ A) (g : D ⟶ A)
    (φ : E ⟶ P.obj) (q₁ : E ⟶ D) (q₀ : E ⟶ B) {c : BinaryFan D B} (hc : IsLimit c) : Prop :=
  IsComma P f g φ q₁ q₀ ∧ ∃ (ℓ : B ⟶ D) (Q : ArrowObject D) (E' : C) (φ' : E' ⟶ Q.obj)
    (q₁' : E' ⟶ D) (q₀' : E' ⟶ B) (e : E ⟶ E'), IsLeftRepresentation Q ℓ φ' q₁' q₀' ∧
      IsFiberedEquivalence (hc.lift (BinaryFan.mk q₁ q₀)) (hc.lift (BinaryFan.mk q₁' q₀')) e

/-- The comma `Hom_A(f, g) ↠ D × B` of `D --g--> A <--f-- B` is right representable: for some
`r : D ⟶ B` it is fibered equivalent over `D × B` to a right representation `Hom_B(B, r)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.5.2.
See more: Riehl, Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-def-left-and-right-representable-comma-categories. -/
def IsRightRepresentable {A B D E : C} (P : ArrowObject A) (f : B ⟶ A) (g : D ⟶ A)
    (φ : E ⟶ P.obj) (q₁ : E ⟶ D) (q₀ : E ⟶ B) {c : BinaryFan D B} (hc : IsLimit c) : Prop :=
  IsComma P f g φ q₁ q₀ ∧ ∃ (r : D ⟶ B) (Q : ArrowObject B) (E' : C) (φ' : E' ⟶ Q.obj)
    (q₁' : E' ⟶ D) (q₀' : E' ⟶ B) (e : E ⟶ E'), IsRightRepresentation Q r φ' q₁' q₀' ∧
      IsFiberedEquivalence (hc.lift (BinaryFan.mk q₁ q₀)) (hc.lift (BinaryFan.mk q₁' q₀')) e

end CategoryTheory.InfinityCosmos

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- An object of the strict slice of a strict 2-category (the homotopy 2-category) over `c`:
a 1-cell `hom : dom ⟶ c`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 91.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
3.5.1; Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
2.2.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
structure StrictSlice (c : B) where
  /-- The domain `X` of the functor `X → C`. -/
  dom : B
  /-- The functor `X → C`. -/
  hom : dom ⟶ c

namespace StrictSlice

variable {c : B}

/-- A 1-cell of the strict slice: a 1-cell between the domains making the triangle over `c`
commute strictly.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 91.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
3.5.1; Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
2.2.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
@[ext] structure Hom (x y : StrictSlice c) where
  /-- The underlying 1-cell. -/
  map : x.dom ⟶ y.dom
  w : map ≫ y.hom = x.hom

/-- A 2-cell of the strict slice: a 2-cell between the underlying 1-cells whose whiskering by the
structure map to `c` is an identity.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 91.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
3.5.1; Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
2.2.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
@[ext] structure Hom₂ {x y : StrictSlice c} (f g : Hom x y) where
  /-- The underlying 2-cell. -/
  cell : f.map ⟶ g.map
  w : cell ▷ y.hom = eqToHom (f.w.trans g.w.symm)

/-- Identities and composition of 1-cells of the strict slice are those of `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 91.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
3.5.1; Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
2.2.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
instance categoryStruct : CategoryStruct (StrictSlice c) where
  Hom := Hom
  id x := ⟨𝟙 x.dom, Strict.id_comp _⟩
  comp f g := ⟨f.map ≫ g.map, by rw [Strict.assoc, g.w, f.w]⟩

/-- The hom-categories of the strict slice: 2-cells over `c`, composed vertically.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 91.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
3.5.1; Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
2.2.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
instance homCategory (x y : StrictSlice c) : Category (x ⟶ y) where
  Hom := Hom₂
  id f := ⟨𝟙 f.map, by simp only [id_whiskerRight, eqToHom_refl]⟩
  comp η θ := ⟨η.cell ≫ θ.cell, by simp only [comp_whiskerRight, η.w, θ.w, eqToHom_trans]⟩
  id_comp η := Hom₂.ext (Category.id_comp η.cell)
  comp_id η := Hom₂.ext (Category.comp_id η.cell)
  assoc η θ ι := Hom₂.ext (Category.assoc η.cell θ.cell ι.cell)

/-- The strict slice 2-category over `c`: whiskering and the (identity) coherence cells are those
of `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 91.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
3.5.1; Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
2.2.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
instance bicategory : Bicategory (StrictSlice c) where
  whiskerLeft f g h η := Hom₂.mk (f := f ≫ g) (g := f ≫ h) (f.map ◁ Hom₂.cell η) (by
    rw [whisker_assoc, Hom₂.w η]
    simp only [Strict.associator_eqToIso, eqToIso.hom, whiskerLeft_eqToHom, eqToIso.inv,
      eqToHom_trans])
  whiskerRight {_ _ _} {f g} η h := Hom₂.mk (f := f ≫ h) (g := g ≫ h) (Hom₂.cell η ▷ h.map) (by
    rw [whiskerRight_comp_symm, whiskerRight_congr h.w, Hom₂.w η]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToHom_trans, eqToIso.inv])
  associator f g h := ⟨Hom₂.mk (f := (f ≫ g) ≫ h) (g := f ≫ g ≫ h) (α_ f.map g.map h.map).hom
      (by simp only [Strict.associator_eqToIso, eqToIso.hom, eqToHom_whiskerRight]),
    Hom₂.mk (f := f ≫ g ≫ h) (g := (f ≫ g) ≫ h) (α_ f.map g.map h.map).inv
      (by simp only [Strict.associator_eqToIso, eqToIso.inv, eqToHom_whiskerRight]),
    Hom₂.ext (Iso.hom_inv_id _), Hom₂.ext (Iso.inv_hom_id _)⟩
  leftUnitor f := ⟨Hom₂.mk (f := 𝟙 _ ≫ f) (g := f) (λ_ f.map).hom
      (by simp only [Strict.leftUnitor_eqToIso, eqToIso.hom, eqToHom_whiskerRight]),
    Hom₂.mk (f := f) (g := 𝟙 _ ≫ f) (λ_ f.map).inv
      (by simp only [Strict.leftUnitor_eqToIso, eqToIso.inv, eqToHom_whiskerRight]),
    Hom₂.ext (Iso.hom_inv_id _), Hom₂.ext (Iso.inv_hom_id _)⟩
  rightUnitor f := ⟨Hom₂.mk (f := f ≫ 𝟙 _) (g := f) (ρ_ f.map).hom
      (by simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_whiskerRight]),
    Hom₂.mk (f := f) (g := f ≫ 𝟙 _) (ρ_ f.map).inv
      (by simp only [Strict.rightUnitor_eqToIso, eqToIso.inv, eqToHom_whiskerRight]),
    Hom₂.ext (Iso.hom_inv_id _), Hom₂.ext (Iso.inv_hom_id _)⟩
  whiskerLeft_id f g := Hom₂.ext (whiskerLeft_id f.map g.map)
  whiskerLeft_comp f _ _ _ η θ := Hom₂.ext (whiskerLeft_comp f.map (Hom₂.cell η) (Hom₂.cell θ))
  id_whiskerLeft η := Hom₂.ext (id_whiskerLeft (Hom₂.cell η))
  comp_whiskerLeft f g _ _ η := Hom₂.ext (comp_whiskerLeft f.map g.map (Hom₂.cell η))
  id_whiskerRight f g := Hom₂.ext (id_whiskerRight f.map g.map)
  comp_whiskerRight η θ i := Hom₂.ext (comp_whiskerRight (Hom₂.cell η) (Hom₂.cell θ) i.map)
  whiskerRight_id η := Hom₂.ext (whiskerRight_id (Hom₂.cell η))
  whiskerRight_comp η g h := Hom₂.ext (whiskerRight_comp (Hom₂.cell η) g.map h.map)
  whisker_assoc f _ _ η h := Hom₂.ext (whisker_assoc f.map (Hom₂.cell η) h.map)
  whisker_exchange η θ := Hom₂.ext (whisker_exchange (Hom₂.cell η) (Hom₂.cell θ))
  pentagon f g h i := Hom₂.ext (pentagon f.map g.map h.map i.map)
  triangle f g := Hom₂.ext (triangle f.map g.map)

end StrictSlice

/-- A fibered adjunction `f ⊣_c u` between isofibrations `x.hom : E ↠ c` and `y.hom : F ↠ c`: an
adjunction in the strict slice over `c`, i.e. with unit and counit lying over `c`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.6.5.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460, Definition 2.2.5.
Catalogue: ht-def-fibered-adjunction. -/
structure FiberedAdjunction {c : B} {x y : StrictSlice c} (f : x ⟶ y) (u : y ⟶ x)
    extends Adjunction f u where
  isIsofibration_dom : IsIsofibration x.hom
  isIsofibration_cod : IsIsofibration y.hom

namespace StrictSlice

variable {c : B}

/-- The identity `id_c : c → c`, the terminal object of the strict slice over `c`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.6.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Example 4.2.2.
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
abbrev base (c : B) : StrictSlice c := ⟨c, 𝟙 c⟩

/-- The unique 1-cell from `p : E → c` to `id_c` over `c`, namely `p` itself.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.6.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Example 4.2.2.
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
def toBase (x : StrictSlice c) : Hom x (base c) := ⟨x.hom, Strict.comp_id _⟩

/-- `p : E ↠ c` admits an initial element over `c`: a fibered left adjoint `i ⊣_c p`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.6.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Example 4.2.2.
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
def HasInitialElementOver (x : StrictSlice c) : Prop :=
  ∃ i : base c ⟶ x, Nonempty (FiberedAdjunction i x.toBase)

/-- `p : E ↠ c` admits a terminal element over `c`: a fibered right adjoint `p ⊣_c t`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.6.8.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Example 4.2.2.
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
def HasTerminalElementOver (x : StrictSlice c) : Prop :=
  ∃ t : base c ⟶ x, Nonempty (FiberedAdjunction x.toBase t)

end StrictSlice

/-- The fibered adjoint triple `(−, id_dom(−)) ⊣ ∘ ⊣ (id_cod(−), −)` over `c = A × A` (with
projections `pr₁, pr₂`) between `A^𝟚` (`dom`, `cod`, generic 2-cell `κ`, `e = (cod, dom)`) and
composable pairs `A^𝟚 ×_A A^𝟚` (`(π₁, π₂) = (g, f)`, `e₂ = (cod g, dom f)`); `ident` is `id_(−)`.
The middle functor `comp` is the composition functor of Lemma 2.1.14: `comp ◁ κ` is the vertical
composite of `π₂ ◁ κ` and `π₁ ◁ κ` (`comp_cell`).
Auxiliary: the objects `arr`, `arr₂`, `c` carry no arrow-object, pullback or product property
here; `CompositionFiberedAdjointsOfArrow` of `Representation.Comma` adds them.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 3.6.13.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Example 4.5.8
(auxiliary; the standard notion is CompositionFiberedAdjointsOfArrow).
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
structure CompositionFiberedAdjoints {a arr arr₂ c : B} (dom cod : arr ⟶ a) (κ : dom ⟶ cod)
    (π₁ π₂ : arr₂ ⟶ arr) (pr₁ pr₂ : c ⟶ a) (e : arr ⟶ c) (e₂ : arr₂ ⟶ c) where
  composable : π₁ ≫ dom = π₂ ≫ cod
  e_fst : e ≫ pr₁ = cod
  e_snd : e ≫ pr₂ = dom
  e₂_fst : e₂ ≫ pr₁ = π₁ ≫ cod
  e₂_snd : e₂ ≫ pr₂ = π₂ ≫ dom
  /-- The identity-arrow functor `id_(−) : A → A^𝟚`. -/
  ident : a ⟶ arr
  ident_dom : ident ≫ dom = 𝟙 a
  ident_cod : ident ≫ cod = 𝟙 a
  ident_cell : ident ◁ κ = eqToHom (ident_dom.trans ident_cod.symm)
  /-- The functor `(−, id_dom(−))`. -/
  left : StrictSlice.Hom (⟨arr, e⟩ : StrictSlice c) ⟨arr₂, e₂⟩
  left_fst : left.map ≫ π₁ = 𝟙 arr
  left_snd : left.map ≫ π₂ = dom ≫ ident
  /-- The composition functor `∘`. -/
  comp : StrictSlice.Hom (⟨arr₂, e₂⟩ : StrictSlice c) ⟨arr, e⟩
  comp_dom : comp.map ≫ dom = π₂ ≫ dom
  comp_cod : comp.map ≫ cod = π₁ ≫ cod
  /-- `comp ◁ κ` is the composite `(g ◁ κ) ∘ (f ◁ κ)` of a composable pair `(g, f)`. -/
  comp_cell : comp.map ◁ κ = eqToHom comp_dom ≫ π₂ ◁ κ ≫ eqToHom composable.symm ≫ π₁ ◁ κ ≫
    eqToHom comp_cod.symm
  /-- The functor `(id_cod(−), −)`. -/
  right : StrictSlice.Hom (⟨arr, e⟩ : StrictSlice c) ⟨arr₂, e₂⟩
  right_fst : right.map ≫ π₁ = cod ≫ ident
  right_snd : right.map ≫ π₂ = 𝟙 arr
  /-- The fibered adjunction `(−, id_dom(−)) ⊣ ∘`. -/
  adjLeft : FiberedAdjunction left comp
  /-- The fibered adjunction `∘ ⊣ (id_cod(−), −)`. -/
  adjRight : FiberedAdjunction comp right

variable {a b : B} {f : b ⟶ a} {u : a ⟶ b}

/-- `t` is the transposing functor `⌜ε·f(−)⌝ : Hom_B(B, u) → Hom_A(f, A)` from a right comma cone
`φ : q₀ ⟶ q₁ ≫ u` over `u` to a left comma cone `ψ : r₀ ≫ f ⟶ r₁` over `f`: `t` commutes with
the legs and `ψ` whiskered by `t` is the transpose `ε·f(φ)` of `φ`, which is Mathlib's
`adj.homEquiv₂.symm φ`.
Auxiliary: the cones `φ`, `ψ` are arbitrary here; `Adjunction.IsCommaTransposingFunctor` of
`Representation.Comma` asks that they be the comma cones `Hom_B(B, u)` and `Hom_A(f, A)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 4.1.2.
See more: Riehl, Verity, Infinity category theory from scratch, Proposition 3.3.2 (auxiliary; the
standard notion is Adjunction.IsCommaTransposingFunctor).
Catalogue: ht-def-adjoint-transposition. -/
def Adjunction.IsTransposingFunctor (adj : f ⊣ u) {e e' : B} {q₁ : e ⟶ a} {q₀ : e ⟶ b}
    (φ : q₀ ⟶ q₁ ≫ u) {r₁ : e' ⟶ a} {r₀ : e' ⟶ b} (ψ : r₀ ≫ f ⟶ r₁) (t : e ⟶ e') : Prop :=
  ∃ (h₁ : t ≫ r₁ = q₁) (h₀ : t ≫ r₀ = q₀),
    (α_ t r₀ f).hom ≫ t ◁ ψ = eqToHom (by rw [h₀]) ≫ adj.homEquiv₂.symm φ ≫ eqToHom h₁.symm

end CategoryTheory.Bicategory

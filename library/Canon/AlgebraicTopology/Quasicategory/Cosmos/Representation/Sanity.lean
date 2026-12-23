import Canon.AlgebraicTopology.Quasicategory.Cosmos.Representation
import Canon.Models.ArrowCompositionAdjoints

universe w v u

open CategoryTheory Limits CartesianMonoidalCategory SimplicialCategory
  HomotopicalAlgebra InfinityCosmos Bicategory

namespace RepresentationSanity

section Cosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `Arrow.mk` of an `eqToHom` is `Arrow.mk` of an identity. -/
theorem arrow_mk_eqToHom {D : Type*} [Category D] {x y : D} (h : x = y) :
    Arrow.mk (eqToHom h) = Arrow.mk (𝟙 y) := by
  subst h
  rfl

/-- The identity of an isofibration `p : E ↠ B` is a fibered equivalence. -/
theorem isFiberedEquivalence_id [CategoryWithFibrations C] {E B : C} (p : E ⟶ B)
    (hp : Fibration p) : IsFiberedEquivalence p p (𝟙 E) :=
  ⟨hp, hp, Category.id_comp p, 𝟙 E, Category.id_comp p,
    ⟨eqToIso (congrArg hoHom (Category.comp_id _)), by
      rw [IsFiberedTwoCell, eqToIso.hom, eqToHom_map]; exact arrow_mk_eqToHom _⟩,
    ⟨eqToIso (congrArg hoHom (Category.comp_id _)), by
      rw [IsFiberedTwoCell, eqToIso.hom, eqToHom_map]; exact arrow_mk_eqToHom _⟩⟩

/-- For `f = 𝟙 A` the left representation `Hom_A(𝟙, A)` is the arrow ∞-category `A^𝟚`.
Catalogue: ht-def-left-and-right-representations-of-a-functor. -/
theorem isLeftRepresentation_id {A : C} (P : ArrowObject A) :
    IsLeftRepresentation P (𝟙 A) (𝟙 P.obj) P.cod P.dom := by
  intro X
  simp only [eHomWhiskerLeft_id, MonoidalCategory.id_tensorHom_id]
  exact IsPullback.of_id_fst

/-- For `f = 𝟙 A` the right representation `Hom_A(A, 𝟙)` is the arrow ∞-category `A^𝟚`.
Catalogue: ht-def-left-and-right-representations-of-a-functor. -/
theorem isRightRepresentation_id {A : C} (P : ArrowObject A) :
    IsRightRepresentation P (𝟙 A) (𝟙 P.obj) P.cod P.dom := by
  intro X
  simp only [eHomWhiskerLeft_id, MonoidalCategory.id_tensorHom_id]
  exact IsPullback.of_id_fst

/-- Characterisation: a left representation is a comma, not just a cone: maps into `Fun(X, E)`
are determined by their components along `⌜φ⌝`, `q₁` and `q₀`.
Catalogue: ht-def-left-and-right-representations-of-a-functor. -/
theorem IsLeftRepresentation.hom_ext {A B E : C} {P : ArrowObject B} {f : A ⟶ B}
    {φ : E ⟶ P.obj} {q₁ : E ⟶ B} {q₀ : E ⟶ A} (h : IsLeftRepresentation P f φ q₁ q₀) (X : C)
    {Y : SSet.{v}} {k l : Y ⟶ sHom X E}
    (hφ : k ≫ eHomWhiskerLeft SSet X φ = l ≫ eHomWhiskerLeft SSet X φ)
    (h₁ : k ≫ eHomWhiskerLeft SSet X q₁ = l ≫ eHomWhiskerLeft SSet X q₁)
    (h₀ : k ≫ eHomWhiskerLeft SSet X q₀ = l ≫ eHomWhiskerLeft SSet X q₀) : k = l :=
  (h X).hom_ext hφ (by simp only [comp_lift, h₁, h₀])

/-- Degenerate case: with no isofibrations no comma is left representable (a fibered equivalence
lives between isofibrations). Catalogue: ht-def-left-and-right-representable-comma-categories. -/
theorem not_isLeftRepresentable_of_fibrations_eq_bot [CategoryWithFibrations C]
    (hC : fibrations C = ⊥) {A B D E : C} (P : ArrowObject A) (f : B ⟶ A) (g : D ⟶ A)
    (φ : E ⟶ P.obj) (q₁ : E ⟶ D) (q₀ : E ⟶ B) {c : BinaryFan D B} (hc : IsLimit c) :
    ¬ IsLeftRepresentable P f g φ q₁ q₀ hc := by
  rintro ⟨-, ℓ, Q, E', φ', q₁', q₀', e, -, hp, -⟩
  have := hp.mem
  rw [hC] at this
  exact this

/-- Degenerate case: with no isofibrations no comma is right representable.
Catalogue: ht-def-left-and-right-representable-comma-categories. -/
theorem not_isRightRepresentable_of_fibrations_eq_bot [CategoryWithFibrations C]
    (hC : fibrations C = ⊥) {A B D E : C} (P : ArrowObject A) (f : B ⟶ A) (g : D ⟶ A)
    (φ : E ⟶ P.obj) (q₁ : E ⟶ D) (q₀ : E ⟶ B) {c : BinaryFan D B} (hc : IsLimit c) :
    ¬ IsRightRepresentable P f g φ q₁ q₀ hc := by
  rintro ⟨-, r, Q, E', φ', q₁', q₀', e, -, hp, -⟩
  have := hp.mem
  rw [hC] at this
  exact this

/-- Characterisation: a left representation `Hom_D(ℓ, D) ↠ D × B` (an isofibration) is itself a
left representable comma, via the identity. Catalogue:
ht-def-left-and-right-representable-comma-categories. -/
theorem IsLeftRepresentation.isLeftRepresentable [CategoryWithFibrations C] {B D E : C}
    {Q : ArrowObject D} {ℓ : B ⟶ D} {φ : E ⟶ Q.obj} {q₁ : E ⟶ D} {q₀ : E ⟶ B}
    (h : IsLeftRepresentation Q ℓ φ q₁ q₀) {c : BinaryFan D B} (hc : IsLimit c)
    (hp : Fibration (hc.lift (BinaryFan.mk q₁ q₀))) :
    IsLeftRepresentable Q ℓ (𝟙 D) φ q₁ q₀ hc :=
  ⟨h, ℓ, Q, E, φ, q₁, q₀, 𝟙 E, h, isFiberedEquivalence_id _ hp⟩

end Cosmos

section TwoCategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- In a strict bicategory, an identity 1-cell is a (2-categorical) isofibration. -/
theorem isIsofibration_id (c : B) : IsIsofibration (𝟙 c) := by
  intro z y x α
  refine ⟨x, eqToIso (Strict.comp_id y).symm ≪≫ α, Strict.comp_id x, ?_⟩
  simp only [Iso.trans_hom, eqToIso.hom, whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
    Category.comp_id]

/-- Characterisation: `id_c` is terminal on 1-cells: a 1-cell into it over `c` is determined,
since its triangle commutes strictly.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
theorem subsingleton_hom_base {c : B} (x : StrictSlice c) :
    Subsingleton (x ⟶ StrictSlice.base c) :=
  ⟨fun f g => StrictSlice.Hom.ext
    ((Strict.comp_id f.map).symm.trans ((f.w.trans g.w.symm).trans (Strict.comp_id g.map)))⟩

/-- Characterisation: 2-cells of the strict slice lie over `c`, so between 1-cells
`id_c ⟶ id_c` there is at most one.
Catalogue: ht-def-strict-slice-of-the-homotopy-2-category-over-an-object. -/
theorem subsingleton_hom₂_base (c : B) (f g : StrictSlice.base c ⟶ StrictSlice.base c) :
    Subsingleton (f ⟶ g) :=
  ⟨fun η θ => StrictSlice.Hom₂.ext ((Bicategory.whiskerRight_iff (StrictSlice.Hom₂.cell η)
    (StrictSlice.Hom₂.cell θ)).1 ((StrictSlice.Hom₂.w η).trans (StrictSlice.Hom₂.w θ).symm))⟩

/-- Degenerate case: the identity of an isofibration over `c` is a fibered adjunction.
Catalogue: ht-def-fibered-adjunction. -/
theorem nonempty_fiberedAdjunction_id {c : B} (x : StrictSlice c) (hx : IsIsofibration x.hom) :
    Nonempty (FiberedAdjunction (𝟙 x) (𝟙 x)) :=
  ⟨⟨Bicategory.Adjunction.id x, hx, hx⟩⟩

/-- Characterisation: a fibered adjunction `f ⊣_c u` has an underlying adjunction `f ⊣ u` in `B`
with the same unit and counit (the forgetful 2-functor from the strict slice).
Catalogue: ht-def-fibered-adjunction. -/
theorem FiberedAdjunction.nonempty_adjunction_map {c : B} {x y : StrictSlice c} {f : x ⟶ y}
    {u : y ⟶ x} (adj : FiberedAdjunction f u) : Nonempty (f.map ⊣ u.map) :=
  ⟨⟨StrictSlice.Hom₂.cell adj.unit, StrictSlice.Hom₂.cell adj.counit,
    congrArg StrictSlice.Hom₂.cell adj.left_triangle,
    congrArg StrictSlice.Hom₂.cell adj.right_triangle⟩⟩

/-- Degenerate case: `id_c` admits an initial element over `c` (itself).
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
theorem hasInitialElementOver_base (c : B) : (StrictSlice.base c).HasInitialElementOver :=
  ⟨𝟙 _, ⟨⟨Bicategory.Adjunction.id _, isIsofibration_id c, isIsofibration_id c⟩⟩⟩

/-- Degenerate case: `id_c` admits a terminal element over `c` (itself).
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
theorem hasTerminalElementOver_base (c : B) : (StrictSlice.base c).HasTerminalElementOver :=
  ⟨𝟙 _, ⟨⟨Bicategory.Adjunction.id _, isIsofibration_id c, isIsofibration_id c⟩⟩⟩

/-- Characterisation (Lemma 3.6.9, easy direction): a terminal element `p ⊣_c t` over `c` has
invertible counit `pt ⇒ id_c`, so `t` is a right adjoint right inverse of `p`.
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
theorem HasTerminalElementOver.exists_isIso_counit {c : B} {x : StrictSlice c}
    (h : x.HasTerminalElementOver) : ∃ (t : StrictSlice.base c ⟶ x)
      (adj : FiberedAdjunction x.toBase t), IsIso (StrictSlice.Hom₂.cell adj.counit) := by
  obtain ⟨t, ⟨adj⟩⟩ := h
  let ι := StrictSlice.Hom₂.mk (f := 𝟙 (StrictSlice.base c)) (g := t ≫ x.toBase)
    (eqToHom t.w.symm) (eqToHom_whiskerRight _ _)
  exact ⟨t, adj, ⟨⟨StrictSlice.Hom₂.cell ι,
    congrArg StrictSlice.Hom₂.cell ((subsingleton_hom₂_base c _ _).elim (adj.counit ≫ ι) (𝟙 _)),
    congrArg StrictSlice.Hom₂.cell ((subsingleton_hom₂_base c _ _).elim (ι ≫ adj.counit) (𝟙 _))⟩⟩⟩

/-- Characterisation (dual): an initial element `i ⊣_c p` over `c` has invertible unit
`id_c ⇒ pi`, so `i` is a left adjoint right inverse of `p`.
Catalogue: ht-def-initial-element-terminal-element-over-a-base. -/
theorem HasInitialElementOver.exists_isIso_unit {c : B} {x : StrictSlice c}
    (h : x.HasInitialElementOver) : ∃ (i : StrictSlice.base c ⟶ x)
      (adj : FiberedAdjunction i x.toBase), IsIso (StrictSlice.Hom₂.cell adj.unit) := by
  obtain ⟨i, ⟨adj⟩⟩ := h
  let ι := StrictSlice.Hom₂.mk (f := i ≫ x.toBase) (g := 𝟙 (StrictSlice.base c))
    (eqToHom i.w) (eqToHom_whiskerRight _ _)
  exact ⟨i, adj, ⟨⟨StrictSlice.Hom₂.cell ι,
    congrArg StrictSlice.Hom₂.cell ((subsingleton_hom₂_base c _ _).elim (adj.unit ≫ ι) (𝟙 _)),
    congrArg StrictSlice.Hom₂.cell ((subsingleton_hom₂_base c _ _).elim (ι ≫ adj.unit) (𝟙 _))⟩⟩⟩

variable {a arr arr₂ c : B} {dom cod : arr ⟶ a} {κ : dom ⟶ cod} {π₁ π₂ : arr₂ ⟶ arr}
  {pr₁ pr₂ : c ⟶ a} {e : arr ⟶ c} {e₂ : arr₂ ⟶ c}

/-- In a strict bicategory, whiskering by `f` and then by `g` is whiskering by `k = f ≫ g`, up to
the transports along `f ≫ g = k`. -/
theorem whiskerLeft_whiskerLeft_of_comp_eq {x y z w : B} {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z}
    (hk : f ≫ g = k) {p q : z ⟶ w} (η : p ⟶ q) :
    f ◁ g ◁ η = eqToHom (by rw [← hk, Strict.assoc]) ≫ k ◁ η ≫
      eqToHom (by rw [← hk, Strict.assoc]) := by
  subst hk
  simp only [comp_whiskerLeft, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

/-- Characterisation (composition with an identity, Lemma 2.1.14): the composite `f ∘ id_dom f`
of `(−, id_dom(−))` followed by `∘` is the given arrow: `(−, id_dom(−)) ◁ ∘ ◁ κ` is `κ`, up to the
transports along the leg equations. Uses `comp_cell`, `left_fst`, `left_snd` and `ident_cell`.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
theorem CompositionFiberedAdjoints.left_whiskerLeft_comp_whiskerLeft
    (D : CompositionFiberedAdjoints dom cod κ π₁ π₂ pr₁ pr₂ e e₂) :
    ∃ (h : D.left.map ≫ D.comp.map ≫ dom = dom) (h' : D.left.map ≫ D.comp.map ≫ cod = cod),
      D.left.map ◁ D.comp.map ◁ κ = eqToHom h ≫ κ ≫ eqToHom h'.symm := by
  refine ⟨by rw [D.comp_dom, ← Strict.assoc, D.left_snd, Strict.assoc, D.ident_dom,
      Strict.comp_id], by rw [D.comp_cod, ← Strict.assoc, D.left_fst, Strict.id_comp], ?_⟩
  rw [D.comp_cell]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom]
  rw [whiskerLeft_whiskerLeft_of_comp_eq D.left_snd, whiskerLeft_whiskerLeft_of_comp_eq D.left_fst]
  simp only [comp_whiskerLeft, D.ident_cell, id_whiskerLeft, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- Exclusion: there is no such triple over non-composable projections (`π₁ ≫ dom ≠ π₂ ≫ cod`),
nor when `e = (cod, dom)` is not an isofibration.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
theorem CompositionFiberedAdjoints.isEmpty_of_not_composable_or_not_isIsofibration
    (h : π₁ ≫ dom ≠ π₂ ≫ cod ∨ ¬ IsIsofibration e) :
    IsEmpty (CompositionFiberedAdjoints dom cod κ π₁ π₂ pr₁ pr₂ e e₂) :=
  ⟨fun D => h.elim (· D.composable) (· D.adjLeft.isIsofibration_dom)⟩

/-- Degenerate case: for an object with only identity arrows (`A^𝟚 = A`, `κ` the identity) the
triple is `id ⊣ id ⊣ id`.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
theorem nonempty_compositionFiberedAdjoints_id (a : B) :
    Nonempty (CompositionFiberedAdjoints (𝟙 a) (𝟙 a) (𝟙 (𝟙 a)) (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)
      (𝟙 a)) :=
  ⟨{ composable := rfl
     e_fst := Strict.id_comp _
     e_snd := Strict.id_comp _
     e₂_fst := rfl
     e₂_snd := rfl
     ident := 𝟙 a
     ident_dom := Strict.id_comp _
     ident_cod := Strict.id_comp _
     ident_cell := by simp only [whiskerLeft_id, eqToHom_refl]
     left := ⟨𝟙 a, Strict.id_comp _⟩
     left_fst := Strict.id_comp _
     left_snd := rfl
     comp := ⟨𝟙 a, Strict.id_comp _⟩
     comp_dom := rfl
     comp_cod := rfl
     comp_cell := by simp only [whiskerLeft_id, eqToHom_refl, Category.comp_id]
     right := ⟨𝟙 a, Strict.id_comp _⟩
     right_fst := rfl
     right_snd := Strict.id_comp _
     adjLeft := ⟨Bicategory.Adjunction.id _, isIsofibration_id a, isIsofibration_id a⟩
     adjRight := ⟨Bicategory.Adjunction.id _, isIsofibration_id a, isIsofibration_id a⟩ }⟩

variable {b : B} {f : b ⟶ a} {u : a ⟶ b}

/-- The transpose `ε·f(𝟙)` (Mathlib's `homEquiv₂.symm`) of an identity 2-cell
`𝟙 : tu ⇒ tu` is the counit component `εt`.
Catalogue: ht-def-adjoint-transposition. -/
theorem transpose_id (adj : f ⊣ u) {x : B} (t : x ⟶ a) :
    adj.homEquiv₂.symm (𝟙 (t ≫ u)) = (α_ t u f).hom ≫ t ◁ adj.counit ≫ (ρ_ t).hom := by
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply, Bicategory.id_whiskerRight, Category.id_comp]

/-- Degenerate case: across the identity adjunction `𝟙 a ⊣ 𝟙 a` the transpose of `χ` is `χ` up to
unitors. Catalogue: ht-def-adjoint-transposition. -/
theorem transpose_adjunctionId {x : B} {s t : x ⟶ a} (χ : s ⟶ t ≫ 𝟙 a) :
    (Bicategory.Adjunction.id a).homEquiv₂.symm χ = (ρ_ s).hom ≫ χ ≫ (ρ_ t).hom := by
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply]
  dsimp only [Bicategory.Adjunction.id]
  bicategory

/-- Characterisation: with the transpose `ε·f(φ)` itself as the left comma cone, the identity is a
transposing functor. Catalogue: ht-def-adjoint-transposition. -/
theorem isTransposingFunctor_id (adj : f ⊣ u) {x : B} {q₁ : x ⟶ a} {q₀ : x ⟶ b}
    (φ : q₀ ⟶ q₁ ≫ u) : adj.IsTransposingFunctor φ (adj.homEquiv₂.symm φ) (𝟙 x) := by
  refine ⟨Strict.id_comp _, Strict.id_comp _, ?_⟩
  simp only [Strict.associator_eqToIso, eqToIso.hom, id_whiskerLeft, Strict.leftUnitor_eqToIso,
    eqToIso.inv, eqToHom_trans_assoc]

/-- A transposing functor applied to the identity cone `𝟙 : q₁u ⇒ q₁u` represents the
counit component `εq₁`. Catalogue: ht-def-adjoint-transposition. -/
theorem IsTransposingFunctor.represents_counit (adj : f ⊣ u) {x x' : B} {q₁ : x ⟶ a}
    {r₁ : x' ⟶ a} {r₀ : x' ⟶ b} {ψ : r₀ ≫ f ⟶ r₁} {t : x ⟶ x'}
    (h : adj.IsTransposingFunctor (𝟙 (q₁ ≫ u)) ψ t) :
    ∃ (h₁ : t ≫ r₁ = q₁) (h₀ : t ≫ r₀ = q₁ ≫ u), (α_ t r₀ f).hom ≫ t ◁ ψ =
      eqToHom (by rw [h₀]) ≫ ((α_ q₁ u f).hom ≫ q₁ ◁ adj.counit ≫ (ρ_ q₁).hom) ≫
        eqToHom h₁.symm := by
  obtain ⟨h₁, h₀, h⟩ := h
  exact ⟨h₁, h₀, by rw [h, transpose_id]⟩

end TwoCategory

end RepresentationSanity

namespace RepresentationSanity

open ComposableArrows ArrowCompositionAdjoints

section ArrowComposition

variable (A : Type) [Category.{0} A]

/-- The arrow category `e = (cod, dom) : A^𝟚 ↠ A × A` as an object of the strict slice of `Cat`
over `A × A`. -/
def arrowOver : StrictSlice (sq A) := ⟨arr A, eC A⟩

/-- The composable pairs `e₂ = (cod g, dom f) : A^𝟚 ×_A A^𝟚 ↠ A × A` as an object of the strict
slice of `Cat` over `A × A`. -/
def pairsOver : StrictSlice (sq A) := ⟨arr₂ A, e₂C A⟩

/-- `(−, id_dom(−))` as a 1-cell of the strict slice over `A × A`. -/
def leftHom : arrowOver A ⟶ pairsOver A := StrictSlice.Hom.mk (leftF A).toCatHom rfl

/-- The composition functor `∘` as a 1-cell of the strict slice over `A × A`. -/
def compHom : pairsOver A ⟶ arrowOver A := StrictSlice.Hom.mk (compF A).toCatHom rfl

/-- `(id_cod(−), −)` as a 1-cell of the strict slice over `A × A`. -/
def rightHom : arrowOver A ⟶ pairsOver A := StrictSlice.Hom.mk (rightF A).toCatHom rfl

/-- The unit `f ⟶ f ∘ id_{dom f}` of `(−, id_dom(−)) ⊣ ∘`, a 2-cell of the strict slice: its
components `(id, id)` lie over `A × A`. -/
def unitLeft : StrictSlice.Hom₂ (x := arrowOver A) (y := arrowOver A)
    (𝟙 (arrowOver A) : arrowOver A ⟶ arrowOver A)
    (leftHom A ≫ compHom A : arrowOver A ⟶ arrowOver A) :=
  ⟨(adjLF A).toCat.unit, by
    ext f
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((eF A).obj f) _).symm⟩

/-- The counit `(g ∘ f, id) ⟶ (g, f)` of `(−, id_dom(−)) ⊣ ∘` in the strict slice. -/
def counitLeft : StrictSlice.Hom₂ (x := pairsOver A) (y := pairsOver A)
    (compHom A ≫ leftHom A : pairsOver A ⟶ pairsOver A)
    (𝟙 (pairsOver A) : pairsOver A ⟶ pairsOver A) :=
  ⟨(adjLF A).toCat.counit, by
    ext F
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((e₂F A).obj F) _).symm⟩

/-- The unit `(g, f) ⟶ (id, g ∘ f)` of `∘ ⊣ (id_cod(−), −)` in the strict slice. -/
def unitRight : StrictSlice.Hom₂ (x := pairsOver A) (y := pairsOver A)
    (𝟙 (pairsOver A) : pairsOver A ⟶ pairsOver A)
    (compHom A ≫ rightHom A : pairsOver A ⟶ pairsOver A) :=
  ⟨(adjRF A).toCat.unit, by
    ext F
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((e₂F A).obj F) _).symm⟩

/-- The counit `id_{cod f} ∘ f ⟶ f` of `∘ ⊣ (id_cod(−), −)` in the strict slice. -/
def counitRight : StrictSlice.Hom₂ (x := arrowOver A) (y := arrowOver A)
    (rightHom A ≫ compHom A : arrowOver A ⟶ arrowOver A)
    (𝟙 (arrowOver A) : arrowOver A ⟶ arrowOver A) :=
  ⟨(adjRF A).toCat.counit, by
    ext f
    rw [Cat.eqToHom_app]
    exact (eqToHom_refl (C := A × A) ((eF A).obj f) _).symm⟩

/-- The fibered adjunction `(−, id_dom(−)) ⊣_{A×A} ∘` (Example 3.6.13). -/
def fiberedAdjLeft : FiberedAdjunction (leftHom A) (compHom A) where
  unit := unitLeft A
  counit := counitLeft A
  left_triangle := StrictSlice.Hom₂.ext (adjLF A).toCat.left_triangle
  right_triangle := StrictSlice.Hom₂.ext (adjLF A).toCat.right_triangle
  isIsofibration_dom := isIsofibration_e A
  isIsofibration_cod := isIsofibration_e₂ A

/-- The fibered adjunction `∘ ⊣_{A×A} (id_cod(−), −)` (Example 3.6.13). -/
def fiberedAdjRight : FiberedAdjunction (compHom A) (rightHom A) where
  unit := unitRight A
  counit := counitRight A
  left_triangle := StrictSlice.Hom₂.ext (adjRF A).toCat.left_triangle
  right_triangle := StrictSlice.Hom₂.ext (adjRF A).toCat.right_triangle
  isIsofibration_dom := isIsofibration_e₂ A
  isIsofibration_cod := isIsofibration_e A

/-- The fibered adjoint triple `(−, id_dom(−)) ⊣ ∘ ⊣ (id_cod(−), −)` over `A × A` of
Example 3.6.13, in `Cat`. -/
def compositionFiberedAdjoints :
    CompositionFiberedAdjoints (domF A).toCatHom (codF A).toCatHom (κF A).toCatHom₂
      (π₁F A).toCatHom (π₂F A).toCatHom (CategoryTheory.Prod.fst A A).toCatHom
      (CategoryTheory.Prod.snd A A).toCatHom (eC A) (e₂C A) where
  composable := rfl
  e_fst := rfl
  e_snd := rfl
  e₂_fst := rfl
  e₂_snd := rfl
  ident := (identF A).toCatHom
  ident_dom := rfl
  ident_cod := rfl
  ident_cell := by ext x; rw [Cat.eqToHom_app]; exact (eqToHom_refl _ _).symm
  left := leftHom A
  left_fst := rfl
  left_snd := rfl
  comp := compHom A
  comp_dom := rfl
  comp_cod := rfl
  comp_cell := by
    ext F
    change F.map' 0 2 = 𝟙 _ ≫ F.map' 0 1 ≫ 𝟙 _ ≫ F.map' 1 2 ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact map'_comp F 0 1 2
  right := rightHom A
  right_fst := rfl
  right_snd := rfl
  adjLeft := fiberedAdjLeft A
  adjRight := fiberedAdjRight A

end ArrowComposition

/-- The arrow category `ℕ^𝟚 ↠ ℕ × ℕ` of the poset `ω`, an object of the strict slice of `Cat` over
`ℕ × ℕ`. -/
def arrowOverNat : StrictSlice (sq ℕ) := arrowOver ℕ

/-- The functor `(−, id_dom(−)) : ℕ^𝟚 → ℕ^𝟚 ×_ℕ ℕ^𝟚`, a 1-cell of the strict slice over `ℕ × ℕ`. -/
def leftHomNat : StrictSlice.Hom (arrowOver ℕ) (pairsOver ℕ) := leftHom ℕ

/-- The unit `f ⟶ f ∘ id_{dom f}` of `(−, id_dom(−)) ⊣ ∘` for `A = ω`. -/
def unitLeftNat : StrictSlice.Hom₂ (x := arrowOver ℕ) (y := arrowOver ℕ)
    (𝟙 (arrowOver ℕ) : arrowOver ℕ ⟶ arrowOver ℕ)
    (leftHom ℕ ≫ compHom ℕ : arrowOver ℕ ⟶ arrowOver ℕ) :=
  unitLeft ℕ

/-- The counit `(g ∘ f, id) ⟶ (g, f)` of `(−, id_dom(−)) ⊣ ∘` for `A = ω`. -/
def counitLeftNat : StrictSlice.Hom₂ (x := pairsOver ℕ) (y := pairsOver ℕ)
    (compHom ℕ ≫ leftHom ℕ : pairsOver ℕ ⟶ pairsOver ℕ)
    (𝟙 (pairsOver ℕ) : pairsOver ℕ ⟶ pairsOver ℕ) :=
  counitLeft ℕ

/-- The fibered adjunction `(−, id_dom(−)) ⊣_{ℕ×ℕ} ∘` for the poset `ω`. -/
def fiberedAdjLeftNat : FiberedAdjunction (leftHom ℕ) (compHom ℕ) := fiberedAdjLeft ℕ

/-- The fibered adjoint triple `(−, id_dom(−)) ⊣ ∘ ⊣ (id_cod(−), −)` over `ℕ × ℕ` for the
poset `ω`. -/
def compFibAdjNat :
    CompositionFiberedAdjoints (domF ℕ).toCatHom (codF ℕ).toCatHom (κF ℕ).toCatHom₂
      (π₁F ℕ).toCatHom (π₂F ℕ).toCatHom (CategoryTheory.Prod.fst ℕ ℕ).toCatHom
      (CategoryTheory.Prod.snd ℕ ℕ).toCatHom (eC ℕ) (e₂C ℕ) :=
  compositionFiberedAdjoints ℕ

/-- Over the thin base `ℕ × ℕ` the clause of a 2-cell of the strict slice is empty: every 2-cell
between the underlying functors whiskers to an identity. -/
theorem thin_base_hom₂_w {x y : StrictSlice (sq ℕ)} (f g : x ⟶ y) (η : f.map ⟶ g.map) :
    η ▷ y.hom = eqToHom (f.w.trans g.w.symm) := by
  ext
  exact Prod.ext (Subsingleton.elim (α := (_ : ℕ) ⟶ _) _ _)
    (Subsingleton.elim (α := (_ : ℕ) ⟶ _) _ _)

/-- Riehl–Verity, *Elements of ∞-Category Theory*, §3.6, Example 3.6.13, printed p. 97, and
§3.5, footnote 6, printed p. 91.
The arrow category of `A = SingleObj (ZMod 3)`, over `A × A` by `(cod, dom)`. -/
def arrowOverMod3 : StrictSlice (sq M3) := arrowOver M3

/-- Riehl–Verity, *Elements of ∞-Category Theory*, §3.5, footnote 6, printed p. 91
(pdf p. 105).
The functor `(−, id_dom(−)) : f ↦ (f, id_{dom f})` of Example 3.6.13 for
`A = SingleObj (ZMod 3)`, a 1-cell of the strict slice over `A × A`. -/
def leftHomMod3 : StrictSlice.Hom (arrowOver M3) (pairsOver M3) := leftHom M3

/-- Riehl–Verity, *Elements of ∞-Category Theory*, §3.5, footnote 6, printed p. 91
(pdf p. 105), and §2.1, printed p. 46 (pdf p. 60).
The counit `(g ∘ f, id) ⟶ (g, f)` of `(−, id_dom(−)) ⊣ ∘` for `A = SingleObj (ZMod 3)`, a 2-cell
of the strict slice over `A × A`, from `compHom ≫ leftHom` to the identity 1-cell on the object of
pairs. -/
def counitLeftMod3 : StrictSlice.Hom₂ (x := pairsOver M3) (y := pairsOver M3)
    (compHom M3 ≫ leftHom M3 : pairsOver M3 ⟶ pairsOver M3)
    (𝟙 (pairsOver M3) : pairsOver M3 ⟶ pairsOver M3) :=
  counitLeft M3

/-- Riehl–Verity, *Elements of ∞-Category Theory*, §3.6, Definition 3.6.5, printed p. 94
(pdf p. 108), which defines fibered adjunctions.
The fibered adjunction `(−, id_dom(−)) ⊣_{A×A} ∘` of Example 3.6.13 for `A = SingleObj (ZMod 3)`,
between the isofibrations `(cod, dom)` and `(cod g, dom f)`. -/
def fiberedAdjLeftMod3 : FiberedAdjunction (leftHom M3) (compHom M3) := fiberedAdjLeft M3

/-- Riehl–Verity, *Elements of ∞-Category Theory*, §3.6, Example 3.6.13, printed p. 97
(pdf p. 111).
The fibered adjoint triple
`(−, id_dom(−)) ⊣ ∘ ⊣ (id_cod(−), −)` over `A × A` for `A = SingleObj (ZMod 3)`, carried on
`ComposableArrows A 2` (the source's `A^𝟛`); its isomorphism with the strict pullback is not
formalized. `comp_dom`, `comp_cod` follow from `comp.w` and the base equations in general, so
these clauses are redundant (argued, not formalized). -/
def compFibAdjMod3 :
    CompositionFiberedAdjoints (domF M3).toCatHom (codF M3).toCatHom (κF M3).toCatHom₂
      (π₁F M3).toCatHom (π₂F M3).toCatHom (CategoryTheory.Prod.fst M3 M3).toCatHom
      (CategoryTheory.Prod.snd M3 M3).toCatHom (eC M3) (e₂C M3) :=
  compositionFiberedAdjoints M3

/-- Identification (all four by `rfl`; not evidence): the structure map of `arrowOverMod3` sends
an arrow `f` to `(cod f, dom f)`, the 1-cell `leftHomMod3` sends `f` to the pair
`(f, id_{dom f})`, the composition functor sends a pair `(g, f)` to `g ∘ f`, and the counit at
`(g, f)` is the component of `counitL`; all four hold by unfolding. -/
theorem mod3_identification (f : Arrow M3) (F : ComposableArrows M3 2) :
    arrowOverMod3.hom.toFunctor.obj f = (f.right, f.left) ∧
      leftHomMod3.map.toFunctor.obj f = mk₂ (𝟙 f.left) f.hom ∧
      (compHom M3).map.toFunctor.obj F = Arrow.mk (F.map' 0 2) ∧
      (StrictSlice.Hom₂.cell counitLeftMod3).toNatTrans.app F = (counitL M3).app F :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Restates the field `w` of the three 1-cells (true of any `StrictSlice.Hom`); recorded for
reference.
The three 1-cells over `A × A` commute strictly with the maps to the base. -/
theorem mod3_commute_with_endpoints :
    (leftHom M3).map ≫ (pairsOver M3).hom = (arrowOver M3).hom ∧
      (compHom M3).map ≫ (arrowOver M3).hom = (pairsOver M3).hom ∧
      (rightHom M3).map ≫ (pairsOver M3).hom = (arrowOver M3).hom :=
  ⟨(leftHom M3).w, (compHom M3).w, (rightHom M3).w⟩

/-- The notation of Definition 3.6.5 (not a theorem; the first result is Lemma 3.6.6, printed
p. 94), Riehl–Verity, printed p. 94 (pdf p. 108): the underlying functors of a fibered
adjunction form an adjunction.
An instance of `FiberedAdjunction.nonempty_adjunction_map`, true of any fibered adjunction;
recorded for reference. -/
theorem mod3_adjoint_in_Cat : Nonempty ((leftHom M3).map ⊣ (compHom M3).map) :=
  FiberedAdjunction.nonempty_adjunction_map fiberedAdjLeftMod3

/-- Separation from the identity fibered adjunction on record (`nonempty_fiberedAdjunction_id`,
whose counit is invertible): the counit of `fiberedAdjLeftMod3` is not invertible, its component
at the pair `(1, 0)` having middle component the non-invertible arrow `0`. -/
theorem not_isIso_counitLeftMod3 : ¬ IsIso (StrictSlice.Hom₂.cell counitLeftMod3) := by
  intro h
  exact not_isIso_counitL_app
    (Iso.isIso_hom ((Cat.Hom.toNatIso (asIso (StrictSlice.Hom₂.cell counitLeftMod3))).app
      pairZero))

/-- Separation from the identity triple on record (`nonempty_compositionFiberedAdjoints_id`, where
`κ` is an identity): the parameter `κ` in the type of `compFibAdjMod3` (a statement about the
index, not the term) is not invertible. -/
theorem not_isIso_κ_mod3 : ¬ IsIso (κF M3).toCatHom₂ := by
  intro h
  exact not_isIso_κF_app
    (Iso.isIso_hom ((Cat.Hom.toNatIso (asIso (κF M3).toCatHom₂)).app (Arrow.mk (arrowOf 0))))

/-- Separation of the 1-cell `leftHomMod3` from an identity or an inverse of `∘`: the composite
`∘ ≫ (−, id_dom(−))` is not the identity 1-cell of `pairsOver`. -/
theorem compHom_comp_leftHom_ne_id_mod3 : compHom M3 ≫ leftHomMod3 ≠ 𝟙 (pairsOver M3) := by
  intro h
  have h' := congrArg (fun k : pairsOver M3 ⟶ pairsOver M3 =>
    (show ZMod 3 from (k.map.toFunctor.obj pairZero).map' 0 1)) h
  exact absurd h' (by decide)

/-- Over `SingleObj (ZMod 3) × SingleObj (ZMod 3)` the clause of `StrictSlice.Hom₂` is in earnest
(unlike over `ℕ × ℕ`, see `thin_base_hom₂_w`): the automorphism `twoArrow` of the identity 1-cell
of `A^𝟚` does not whisker to an identity over the base. -/
theorem mod3_hom₂_clause_in_earnest :
    ¬ ∀ η : (𝟙 (arrowOver M3) : arrowOver M3 ⟶ arrowOver M3).map ⟶
      (𝟙 (arrowOver M3) : arrowOver M3 ⟶ arrowOver M3).map,
      η ▷ (arrowOver M3).hom = eqToHom ((𝟙 (arrowOver M3) : arrowOver M3 ⟶ arrowOver M3).w.trans
        (𝟙 (arrowOver M3) : arrowOver M3 ⟶ arrowOver M3).w.symm) := by
  intro h
  have h₁ := congrArg (fun θ => θ.toNatTrans.app (Arrow.mk (arrowOf 1)))
    (h (show _ from twoArrow.toCatHom₂))
  simp only [eqToHom_refl] at h₁
  exact eF_map_twoArrow_ne_id _ h₁

/-- Over `SingleObj (ZMod 3) × SingleObj (ZMod 3)` the isofibration clauses of
`FiberedAdjunction` are in earnest: the object `(⋆, ⋆)` of the strict slice, from the one-point
category, is not an isofibration (its automorphism `(2, 2)` does not lift). -/
theorem mod3_isIsofibration_clause_in_earnest :
    ¬ IsIsofibration (⟨Cat.of (Discrete PUnit.{1}), pointC⟩ : StrictSlice (sq M3)).hom :=
  not_isIsofibration_pointC

/-- At the term `arrowOverMod3`: its structure map `(cod, dom)` is an isofibration, while the
object `(⋆, ⋆)` of the same strict slice is not one. -/
theorem mod3_arrowOver_isIsofibration_separation :
    IsIsofibration arrowOverMod3.hom ∧
      ¬ IsIsofibration (⟨Cat.of (Discrete PUnit.{1}), pointC⟩ : StrictSlice (sq M3)).hom :=
  ⟨isIsofibration_e M3, not_isIsofibration_pointC⟩

/-- Separation of `arrowOverMod3` from the identity object `base c`: its structure map is not
injective on objects, sending the distinct arrows `0` and `1` to the one object `(⋆, ⋆)`. -/
theorem mod3_arrowOver_hom_not_injective :
    Arrow.mk (arrowOf 0) ≠ Arrow.mk (arrowOf 1) ∧
      arrowOverMod3.hom.toFunctor.obj (Arrow.mk (arrowOf 0)) =
        arrowOverMod3.hom.toFunctor.obj (Arrow.mk (arrowOf 1)) :=
  ⟨fun h => absurd (congrArg (fun a : Arrow M3 => (show ZMod 3 from a.hom)) h) (by decide), rfl⟩

/-- First theorem at the term: `f ∘ id_dom f = f`, so the unit of the left fibered adjunction of
`compFibAdjMod3` is invertible; its counit is not (`not_isIso_counitLeftMod3`). -/
theorem mod3_unit_isIso_counit_not :
    IsIso (StrictSlice.Hom₂.cell compFibAdjMod3.adjLeft.unit) ∧
      ¬ IsIso (StrictSlice.Hom₂.cell compFibAdjMod3.adjLeft.counit) := by
  refine ⟨?_, not_isIso_counitLeftMod3⟩
  have hf : ∀ f : Arrow M3, IsIso ((unitL M3).app f) := fun f =>
    @Arrow.isIso_of_isIso_left_of_isIso_right _ _ _ _ ((unitL M3).app f)
      (show IsIso (𝟙 f.left) from inferInstance) (show IsIso (𝟙 f.right) from inferInstance)
  have : IsIso (unitL M3) := NatIso.isIso_of_isIso_app _
  exact (Cat.Hom.isoMk (asIso (unitL M3))).isIso_hom

/-- At the term, the right fibered adjunction of `compFibAdjMod3`: `id_cod f ∘ f = f`, so its
counit is invertible; its unit is not, its component at the pair `(0, 1)` having middle
component the non-invertible arrow `0`. -/
theorem mod3_adjRight_counit_isIso_unit_not :
    IsIso (StrictSlice.Hom₂.cell compFibAdjMod3.adjRight.counit) ∧
      ¬ IsIso (StrictSlice.Hom₂.cell compFibAdjMod3.adjRight.unit) := by
  refine ⟨?_, fun h => ?_⟩
  · have hf : ∀ f : Arrow M3, IsIso ((counitR M3).app f) := fun f =>
      @Arrow.isIso_of_isIso_left_of_isIso_right _ _ _ _ ((counitR M3).app f)
        (show IsIso (𝟙 f.left) from inferInstance) (show IsIso (𝟙 f.right) from inferInstance)
    have : IsIso (counitR M3) := NatIso.isIso_of_isIso_app _
    exact (Cat.Hom.isoMk (asIso (counitR M3))).isIso_hom
  · have h₁ : IsIso ((unitR M3).app (mk₂ (arrowOf 1) (arrowOf 0))) :=
      Iso.isIso_hom ((Cat.Hom.toNatIso
        (asIso (StrictSlice.Hom₂.cell compFibAdjMod3.adjRight.unit))).app _)
    exact not_isIso_zero
      (NatIso.isIso_app_of_isIso ((unitR M3).app (mk₂ (arrowOf 1) (arrowOf 0))) 1)

/-- At the term `leftHomMod3`: `f ∘ id_dom f = f` on the nose, so `∘` is a retraction of
`(−, id_dom(−))` in the strict slice (beside `compHom_comp_leftHom_ne_id_mod3`: not its
inverse). -/
theorem mod3_leftHom_comp_compHom_eq_id : leftHomMod3 ≫ compHom M3 = 𝟙 (arrowOver M3) := by
  refine StrictSlice.Hom.ext ?_
  have hobj : ∀ f : Arrow M3, (𝟭 (Arrow M3)).obj f = (leftF M3 ⋙ compF M3).obj f := fun f => by
    change f = Arrow.mk (𝟙 f.left ≫ f.hom)
    rw [Category.id_comp]
    rfl
  have hf : ∀ f : Arrow M3, IsIso ((unitL M3).app f) := fun f =>
    @Arrow.isIso_of_isIso_left_of_isIso_right _ _ _ _ ((unitL M3).app f)
      (show IsIso (𝟙 f.left) from inferInstance) (show IsIso (𝟙 f.right) from inferInstance)
  have : IsIso (unitL M3) := NatIso.isIso_of_isIso_app _
  exact (congrArg Functor.toCatHom (Functor.ext_of_iso (asIso (unitL M3)) hobj (fun f =>
    Arrow.hom_ext _ _ (by rw [Arrow.eqToHom_left]; exact (eqToHom_refl _ _).symm)
      (by rw [Arrow.eqToHom_right]; exact (eqToHom_refl _ _).symm)))).symm

/-- At the term `counitLeftMod3`: a 2-cell of the strict slice from `∘ ≫ (−, id_dom(−))` to the
identity of `pairsOver M3` is unique. Lying over `A × A` fixes its outer components, and
naturality then fixes its middle one. -/
theorem mod3_subsingleton_counit :
    Subsingleton (compHom M3 ≫ leftHom M3 ⟶ 𝟙 (pairsOver M3)) := by
  refine ⟨fun η θ => StrictSlice.Hom₂.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun F => ?_)))⟩
  have hη := congrArg (fun t => t.toNatTrans.app F) (StrictSlice.Hom₂.w η)
  have hθ := congrArg (fun t => t.toNatTrans.app F) (StrictSlice.Hom₂.w θ)
  simp only [Cat.eqToHom_app] at hη hθ
  have h0 : app' ((StrictSlice.Hom₂.cell η).toNatTrans.app F) 0 =
      app' ((StrictSlice.Hom₂.cell θ).toNatTrans.app F) 0 :=
    (congrArg Prod.snd hη).trans (congrArg Prod.snd hθ).symm
  have h2 : app' ((StrictSlice.Hom₂.cell η).toNatTrans.app F) 2 =
      app' ((StrictSlice.Hom₂.cell θ).toNatTrans.app F) 2 :=
    (congrArg Prod.fst hη).trans (congrArg Prod.fst hθ).symm
  have key : ∀ φ : mk₂ (𝟙 _) (F.map' 0 2) ⟶ F, app' φ 1 = app' φ 0 ≫ F.map' 0 1 := fun φ =>
    (Category.id_comp _).symm.trans (φ.naturality (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))
  refine hom_ext₂ h0 ?_ h2
  exact (key _).trans ((congrArg (· ≫ F.map' 0 1) h0).trans (key _).symm)

/-- Multiplication by the central invertible arrow `2` at all three objects, a natural
automorphism of the identity functor of the composable pairs of `SingleObj (ZMod 3)`. -/
def twoPair : 𝟭 (ComposableArrows M3 2) ⟶ 𝟭 (ComposableArrows M3 2) where
  app F := homMk₂ (arrowOf 2) (arrowOf 2) (arrowOf 2)
    (by change (2 : ZMod 3) * _ = _ * 2; exact mul_comm _ _)
    (by change (2 : ZMod 3) * _ = _ * 2; exact mul_comm _ _)
  naturality _ _ φ := hom_ext₂
    (show (2 : ZMod 3) * (show ZMod 3 from app' φ 0) = (show ZMod 3 from app' φ 0) * 2 from
      mul_comm _ _)
    (show (2 : ZMod 3) * (show ZMod 3 from app' φ 1) = (show ZMod 3 from app' φ 1) * 2 from
      mul_comm _ _)
    (show (2 : ZMod 3) * (show ZMod 3 from app' φ 2) = (show ZMod 3 from app' φ 2) * 2 from
      mul_comm _ _)

/-- At the hom of `counitLeftMod3` the clause of `StrictSlice.Hom₂` is in earnest: the counit
followed by `twoPair` is a 2-cell in `Cat` between the same 1-cells that does not whisker to an
identity over `A × A`. -/
theorem mod3_counit_clause_in_earnest :
    ¬ ∀ η : (compHom M3 ≫ leftHom M3 : pairsOver M3 ⟶ pairsOver M3).map ⟶
      (𝟙 (pairsOver M3) : pairsOver M3 ⟶ pairsOver M3).map,
      η ▷ (pairsOver M3).hom = eqToHom ((compHom M3 ≫ leftHom M3).w.trans
        (𝟙 (pairsOver M3) : pairsOver M3 ⟶ pairsOver M3).w.symm) := by
  intro h
  have h₁ := congrArg (fun θ => θ.toNatTrans.app pairZero)
    (h (show _ from (counitL M3 ≫ twoPair).toCatHom₂))
  have h₂ : (2 : ZMod 3) = 1 := congrArg (fun p : ZMod 3 × ZMod 3 => p.1) h₁
  exact absurd h₂ (by decide)

/-- The functor sending every composable pair of `SingleObj (ZMod 3)` to the arrow `0`, and a
morphism of pairs to its outer components. -/
def zeroArrowF : ComposableArrows M3 2 ⥤ Arrow M3 where
  obj _ := Arrow.mk (arrowOf 0)
  map φ := Arrow.homMk (app' φ 0) (app' φ 2)
    (by change (0 : ZMod 3) * _ = _ * 0; rw [mul_zero, zero_mul])
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Over `SingleObj (ZMod 3) × SingleObj (ZMod 3)` the clause `comp_cell` of
`CompositionFiberedAdjoints` is in earnest: the functor `zeroArrowF` lies over `A × A` and meets
`comp_dom` and `comp_cod`, but its cell at the pair `(1, 1)` is `0`, not the composite `1`. -/
theorem mod3_comp_cell_clause_in_earnest :
    ∃ (k : pairsOver M3 ⟶ arrowOver M3)
      (hd : k.map ≫ (domF M3).toCatHom = (π₂F M3).toCatHom ≫ (domF M3).toCatHom)
      (hc : k.map ≫ (codF M3).toCatHom = (π₁F M3).toCatHom ≫ (codF M3).toCatHom),
      k.map ◁ (κF M3).toCatHom₂ ≠ eqToHom hd ≫ (π₂F M3).toCatHom ◁ (κF M3).toCatHom₂ ≫
        eqToHom compFibAdjMod3.composable.symm ≫ (π₁F M3).toCatHom ◁ (κF M3).toCatHom₂ ≫
          eqToHom hc.symm := by
  refine ⟨StrictSlice.Hom.mk zeroArrowF.toCatHom rfl, rfl, rfl, fun h => ?_⟩
  have h₁ := congrArg (fun θ => (show ZMod 3 from
    θ.toNatTrans.app (mk₂ (arrowOf 1) (arrowOf 1)))) h
  exact absurd h₁ (by decide)

/-- Over `SingleObj (ZMod 3) × SingleObj (ZMod 3)` the clause of `StrictSlice.Hom` can fail: a
constant functor does not commute with the endpoint maps. -/
theorem mod3_hom_clause_in_earnest :
    ((Functor.const (Arrow M3)).obj pairZero).toCatHom ≫ (pairsOver M3).hom ≠
      (arrowOver M3).hom := by
  intro h
  have h₁ := Functor.congr_hom (congrArg Cat.Hom.toFunctor h)
    (twoArrow.app (Arrow.mk (arrowOf 1)))
  have h₂ : (1 : ZMod 3) = 2 := congrArg (fun p : ZMod 3 × ZMod 3 => p.1) h₁
  exact absurd h₂ (by decide)

end RepresentationSanity


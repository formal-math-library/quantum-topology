import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.SameCell

/-!
# The axioms (C2)–(C6) in a Gray monoid

For a tensor with identity associator and unitors and cubical composition cells
(`GrayTensorLaws`, the part of the definition of a Gray monoid that is used), the one-sided
tensors
`L_A = A ⊗ -`, `R_A = - ⊗ A` are strict 2-functors which are associative and unital, and the
composition cells of the tensor give an interchanger satisfying (C3)–(C6): the data form a
`SemistrictMonoidal` 2-category (`GrayTensorLaws.toSemistrictMonoidal`).
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- A pseudofunctor sends 2-cells which agree up to transports to such 2-cells. -/
theorem SameCell.map₂ {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
    (F : A ⥤ᵖ B) {a b : A} {f g f' g' : a ⟶ b} {η : f ⟶ g} {θ : f' ⟶ g'}
    (e : SameCell η θ) : SameCell (F.map₂ η) (F.map₂ θ) := by
  obtain ⟨rfl, rfl, rfl⟩ := e; simpa using SameCell.refl _

/-- Transports in a product are pairs of transports. -/
theorem SameCell.prodMk {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
    {a a' : A} {b b' : B} {f g f' g' : a ⟶ a'} {p q p' q' : b ⟶ b'} {η : f ⟶ g} {θ : f' ⟶ g'}
    {ζ : p ⟶ q} {ξ : p' ⟶ q'} (e : SameCell η θ) (e' : SameCell ζ ξ) :
    SameCell (f := f ×ₘ p) (g := g ×ₘ q) (f' := f' ×ₘ p') (g' := g' ×ₘ q') (η ×ₘ ζ) (θ ×ₘ ξ) := by
  obtain ⟨rfl, rfl, rfl⟩ := e; obtain ⟨rfl, rfl, rfl⟩ := e'
  simpa using SameCell.refl _

variable {M : Type u} [Bicategory.{w, v} M]

/-- A pair of transports is a transport. -/
theorem exists_prod_eqToHom {A : Type u₁} [Bicategory.{w₁, v₁} A] {a a' : A} {b b' : M}
    {f g : a ⟶ a'} {p q : b ⟶ b'} {η : f ⟶ g} {ζ : p ⟶ q} (e : ∃ e, η = eqToHom e)
    (e' : ∃ e, ζ = eqToHom e) :
    ∃ e, ((η ×ₘ ζ) : (f ×ₘ p) ⟶ (g ×ₘ q)) = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := e; obtain ⟨rfl, rfl⟩ := e'; exact ⟨rfl, rfl⟩

/-- A pseudofunctor sends transports to transports. -/
theorem exists_map₂_eqToHom {A : Type u₁} [Bicategory.{w₁, v₁} A] (F : A ⥤ᵖ M) {a b : A}
    {f g : a ⟶ b} {η : f ⟶ g} (e : ∃ e, η = eqToHom e) : ∃ e, F.map₂ η = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := e; exact ⟨rfl, F.map₂_id f⟩

/-- Two functors into hom-categories with equal ends agree when they do on objects and
morphisms. -/
theorem functor_heq {C : Type*} [Category C] {a a' b b' : M} (ha : a = a') (hb : b = b')
    {F : C ⥤ (a ⟶ b)} {G : C ⥤ (a' ⟶ b')} (ho : ∀ X, HEq (F.obj X) (G.obj X))
    (hm : ∀ {X Y : C} (k : X ⟶ Y), HEq (F.map k) (G.map k)) : HEq F G := by
  subst ha hb
  exact heq_of_eq (Functor.hext (fun X => eq_of_heq (ho X)) fun _ _ k => hm k)

/-- A composite of transports is a transport. -/
theorem exists_comp_eqToHom {a b : M} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (e : ∃ e, η = eqToHom e) (e' : ∃ e, θ = eqToHom e) : ∃ e, η ≫ θ = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := e; obtain ⟨rfl, rfl⟩ := e'; exact ⟨rfl, Category.id_comp _⟩

variable [Bicategory.Strict M]

/-- Composing with a transport of objects changes a 1-cell only up to transport. -/
theorem heq_of_comp_eqToHom_eq {a a' b b' : M} (ha : a = a') (hb : b = b') {f : a ⟶ b}
    {g : a' ⟶ b'} (e : f ≫ eqToHom hb = eqToHom ha ≫ g) : HEq f g := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp] at e
  exact heq_of_eq e

/-- A square of 2-cells with transports on the other two sides identifies them. -/
theorem heq_of_naturality {a a' b b' : M} (ha : a = a') (hb : b = b') {f f₁ : a ⟶ b}
    {g g₁ : a' ⟶ b'} {η : f ⟶ f₁} {θ : g ⟶ g₁} {p : a ⟶ a'} {q : b ⟶ b'}
    (hp : p = eqToHom ha) (hq : q = eqToHom hb) {i : f ≫ q ≅ p ≫ g} {j : f₁ ≫ q ≅ p ≫ g₁}
    (hi : ∃ e, i = eqToIso e) (hj : ∃ e, j = eqToIso e)
    (h : η ▷ q ≫ j.hom = i.hom ≫ p ◁ θ) : HEq η θ := by
  subst ha hb hp hq
  obtain ⟨e, rfl⟩ := hi; obtain ⟨e', rfl⟩ := hj
  simp only [eqToHom_refl] at h
  have h₂ : SameCell (η ▷ 𝟙 b ≫ eqToHom e') (eqToHom e ≫ 𝟙 a ◁ θ) := h ▸ SameCell.refl _
  exact ((SameCell.whiskerRight_id η).symm.trans ((SameCell.eqToHom_right _ _).symm.trans
    (h₂.trans ((SameCell.eqToHom_left _ _).trans (SameCell.id_whiskerLeft θ))))).heq

/-- In the composition law of a transformation whose components and naturality cells are
transports, the two composition cells agree. -/
theorem heq_comp_cell {a a' b b' c c' : M} (ha : a = a') (hb : b = b') {p : a ⟶ a'} {q : b ⟶ b'}
    {r : c ⟶ c'} (hp : p = eqToHom ha) (hq : q = eqToHom hb) {hc : c = c'} (hr : r = eqToHom hc)
    {F : a ⟶ b} {F₁ : a ⟶ c} {F₂ : c ⟶ b} {G : a' ⟶ b'} {G₁ : a' ⟶ c'} {G₂ : c' ⟶ b'}
    {μ : F ≅ F₁ ≫ F₂} {ν : G ≅ G₁ ≫ G₂} {i : F ≫ q ⟶ p ≫ G} {i₁ : F₁ ≫ r ⟶ p ≫ G₁}
    {i₂ : F₂ ≫ q ⟶ r ≫ G₂} (hi : ∃ e, i = eqToHom e) (hi₁ : ∃ e, i₁ = eqToHom e)
    (hi₂ : ∃ e, i₂ = eqToHom e)
    (h : i ≫ p ◁ ν.hom = μ.hom ▷ q ≫ (α_ _ _ _).hom ≫ F₁ ◁ i₂ ≫ (α_ _ _ _).inv ≫ i₁ ▷ G₂ ≫
      (α_ _ _ _).hom) : HEq μ.inv ν.inv := by
  subst ha hb hc hp hq hr
  obtain ⟨e, rfl⟩ := hi; obtain ⟨e₁, rfl⟩ := hi₁; obtain ⟨e₂, rfl⟩ := hi₂
  have hr := SameCell.comp_isId (η := μ.hom ▷ eqToHom rfl) (exists_comp_eqToHom
    (SameCell.associator_hom F₁ F₂ _) (exists_comp_eqToHom (η := F₁ ◁ eqToHom e₂)
    ⟨_, whiskerLeft_eqToHom _ _⟩ (exists_comp_eqToHom (SameCell.associator_inv F₁ _ G₂)
    (exists_comp_eqToHom (η := eqToHom e₁ ▷ G₂) ⟨_, eqToHom_whiskerRight _ _⟩
    (SameCell.associator_hom _ G₁ G₂)))))
  have h₂ : SameCell (eqToHom e ≫ eqToHom rfl ◁ ν.hom) (μ.hom ▷ eqToHom rfl) :=
    (h.symm ▸ SameCell.refl _ : SameCell _ _).trans hr
  exact ((SameCell.whiskerRight_id μ.hom).symm.trans (h₂.symm.trans
    ((SameCell.eqToHom_left _ _).trans (SameCell.id_whiskerLeft ν.hom)))).inv.heq

/-- The tensor `α ⊗ β` of two 2-cells. -/
abbrev TensorAssociator.cell (S : TensorAssociator M) {a a' b b' : M} {f f' : a ⟶ a'}
    {g g' : b ⟶ b'} (α : f ⟶ f') (β : g ⟶ g') : S.tensorHom f g ⟶ S.tensorHom f' g' :=
  S.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (α ×ₘ β)

/-- The laws of the tensor, associator and unitors of a Gray monoid that give (C2)–(C6): identity
components and naturality cells of the associator and the unitors, and cubical composition
cells. -/
structure GrayTensorLaws (S : TensorAssociator M) (U : TensorUnit S) : Prop where
  tensorObj_assoc (A B C : M) : S.tensorObj (S.tensorObj A B) C = S.tensorObj A (S.tensorObj B C)
  tensorObj_unit_left (A : M) : S.tensorObj U.unit A = A
  tensorObj_unit_right (A : M) : S.tensorObj A U.unit = A
  assocApp (A B C : M) : S.assocApp A B C = eqToHom (tensorObj_assoc A B C)
  assocNat {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ∃ e, S.assocNat f g h = eqToIso e
  lApp (A : M) : U.lApp A = eqToHom (tensorObj_unit_left A)
  rApp (A : M) : U.rApp A = eqToHom (tensorObj_unit_right A)
  lNat {A A' : M} (f : A ⟶ A') : ∃ e, U.lNat f = eqToIso e
  rNat {A A' : M} (f : A ⟶ A') : ∃ e, U.rNat f = eqToIso e
  isCubical : (∀ x, ∃ e, S.tensor.mapId x = eqToIso e) ∧
    (∀ {a a' b b' b'' : M} (f : a ⟶ a') (g₁ : b ⟶ b') (g₂ : b' ⟶ b''),
      ∃ e, S.tensor.mapComp (f ×ₘ g₁) (𝟙 a' ×ₘ g₂) = eqToIso e) ∧
    (∀ {a a' a'' b b' : M} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'') (g : b ⟶ b'),
      ∃ e, S.tensor.mapComp (f₁ ×ₘ 𝟙 b) (f₂ ×ₘ g) = eqToIso e)

variable {S : TensorAssociator M} {U : TensorUnit S}

namespace GrayTensorLaws

variable (h : GrayTensorLaws S U)
include h

/-- The unit constraint of the tensor is a transport. -/
theorem mapId_isId (a b : M) : ∃ e, (S.tensor.mapId (a, b)).hom = eqToHom e := by
  obtain ⟨e, he⟩ := h.isCubical.1 (a, b); exact ⟨e, by rw [he]; rfl⟩

/-- Cubicality, the second 1-cell of the first variable an identity. -/
theorem mapComp_isId_left {a a' b b' b'' : M} (f : a ⟶ a') (g₁ : b ⟶ b') (g₂ : b' ⟶ b'') :
    ∃ e, (S.tensor.mapComp (f ×ₘ g₁) (𝟙 a' ×ₘ g₂)).hom = eqToHom e := by
  obtain ⟨e, he⟩ := h.isCubical.2.1 f g₁ g₂; exact ⟨e, by rw [he]; rfl⟩

/-- Cubicality, the first 1-cell of the second variable an identity. -/
theorem mapComp_isId_right {a a' a'' b b' : M} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'') (g : b ⟶ b') :
    ∃ e, (S.tensor.mapComp (f₁ ×ₘ 𝟙 b) (f₂ ×ₘ g)).hom = eqToHom e := by
  obtain ⟨e, he⟩ := h.isCubical.2.2 f₁ f₂ g; exact ⟨e, by rw [he]; rfl⟩

/-- `(f ⊗ g) ⊗ k = f ⊗ (g ⊗ k)` on 1-cells. -/
theorem tensorHom_assoc {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b') (k : c ⟶ c') :
    HEq (S.tensorHom (S.tensorHom f g) k) (S.tensorHom f (S.tensorHom g k)) := by
  obtain ⟨e, -⟩ := h.assocNat f g k
  simp only [h.assocApp] at e
  exact heq_of_comp_eqToHom_eq _ _ e

/-- `(α ⊗ β) ⊗ γ = α ⊗ (β ⊗ γ)` on 2-cells. -/
theorem map₂_assoc {a a' b b' c c' : M} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {k k' : c ⟶ c'}
    (α : f ⟶ f') (β : g ⟶ g') (γ : k ⟶ k') :
    HEq (S.cell (S.cell α β) γ) (S.cell α (S.cell β γ)) :=
  heq_of_naturality (h.tensorObj_assoc a b c) (h.tensorObj_assoc a' b' c') (h.assocApp a b c)
    (h.assocApp a' b' c') (h.assocNat f g k) (h.assocNat f' g' k')
    (S.associator.hom.naturality_naturality (f := (f ×ₘ g) ×ₘ k) (g := (f' ×ₘ g') ×ₘ k')
      (Prod.mkHom (X₁ := f ×ₘ g) (X₂ := f' ×ₘ g') (α ×ₘ β) γ))

/-- `1_I ⊗ f = f` on 1-cells. -/
theorem tensorHom_unit_left {a a' : M} (f : a ⟶ a') : HEq (S.tensorHom (𝟙 U.unit) f) f := by
  obtain ⟨e, -⟩ := h.lNat f
  simp only [h.lApp] at e
  exact heq_of_comp_eqToHom_eq _ _ e

/-- `f ⊗ 1_I = f` on 1-cells. -/
theorem tensorHom_unit_right {a a' : M} (f : a ⟶ a') : HEq (S.tensorHom f (𝟙 U.unit)) f := by
  obtain ⟨e, -⟩ := h.rNat f
  simp only [h.rApp] at e
  exact heq_of_comp_eqToHom_eq _ _ e

/-- `1 ⊗ α = α` on 2-cells. -/
theorem map₂_unit_left {a a' : M} {f f' : a ⟶ a'} (α : f ⟶ f') :
    HEq (S.cell (𝟙 (𝟙 U.unit)) α) α :=
  heq_of_naturality (h.tensorObj_unit_left a) (h.tensorObj_unit_left a') (h.lApp a) (h.lApp a')
    (h.lNat f) (h.lNat f') (U.leftUnitor.hom.naturality_naturality α)

/-- `α ⊗ 1 = α` on 2-cells. -/
theorem map₂_unit_right {a a' : M} {f f' : a ⟶ a'} (α : f ⟶ f') :
    HEq (S.cell α (𝟙 (𝟙 U.unit))) α :=
  heq_of_naturality (h.tensorObj_unit_right a) (h.tensorObj_unit_right a') (h.rApp a) (h.rApp a')
    (h.rNat f) (h.rNat f') (U.rightUnitor.hom.naturality_naturality α)

/-- The composition cells of `(- ⊗ -) ⊗ -` and `- ⊗ (- ⊗ -)` agree. -/
theorem mapComp_assoc {a a' a'' : (M × M) × M} (x : a ⟶ a') (y : a' ⟶ a'') :
    HEq ((tensorLeftAssoc S.tensor).mapComp x y).inv
      ((tensorRightAssoc S.tensor).mapComp x y).inv := by
  have isNat : ∀ {b b' : (M × M) × M} (z : b ⟶ b'),
      ∃ e, (S.associator.hom.naturality z).hom = eqToHom e := fun z => by
    obtain ⟨e, he⟩ := h.assocNat z.1.1 z.1.2 z.2
    exact ⟨e, (congrArg Iso.hom he :)⟩
  have app (b : (M × M) × M) :
      S.associator.hom.app b = eqToHom (h.tensorObj_assoc b.1.1 b.1.2 b.2) :=
    h.assocApp b.1.1 b.1.2 b.2
  exact heq_comp_cell (h.tensorObj_assoc _ _ _) (h.tensorObj_assoc _ _ _) (app a) (app a'')
    (app a') (isNat (x ≫ y)) (isNat x) (isNat y)
    (S.associator.hom.naturality_comp x y)

omit h [Bicategory.Strict M] in
/-- The composition cell of `(- ⊗ -) ⊗ -`. -/
theorem leftAssoc_mapComp {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : M} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂)
    (k : c₁ ⟶ c₂) (f' : a₂ ⟶ a₃) (g' : b₂ ⟶ b₃) (k' : c₂ ⟶ c₃) :
    ((tensorLeftAssoc S.tensor).mapComp ((f ×ₘ g) ×ₘ k) ((f' ×ₘ g') ×ₘ k')).hom =
      S.cell (S.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom (𝟙 (k ≫ k')) ≫
        (S.tensor.mapComp (S.tensorHom f g ×ₘ k) (S.tensorHom f' g' ×ₘ k')).hom := rfl

omit h [Bicategory.Strict M] in
/-- The composition cell of `- ⊗ (- ⊗ -)`, up to transport. -/
theorem rightAssoc_mapComp {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : M} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂)
    (k : c₁ ⟶ c₂) (f' : a₂ ⟶ a₃) (g' : b₂ ⟶ b₃) (k' : c₂ ⟶ c₃) :
    SameCell ((tensorRightAssoc S.tensor).mapComp ((f ×ₘ g) ×ₘ k) ((f' ×ₘ g') ×ₘ k')).hom
      (S.cell (𝟙 (f ≫ f')) (S.tensor.mapComp (g ×ₘ k) (g' ×ₘ k')).hom ≫
        (S.tensor.mapComp (f ×ₘ S.tensorHom g k) (f' ×ₘ S.tensorHom g' k')).hom) :=
  SameCell.isId_comp (exists_map₂_eqToHom _ (exists_map₂_eqToHom _ ⟨rfl, rfl⟩))

/-- `1 ⊗ 1 = 1`. -/
theorem tensorHom_id (a b : M) : S.tensorHom (𝟙 a) (𝟙 b) = 𝟙 (S.tensorObj a b) := by
  obtain ⟨e, -⟩ := h.isCubical.1 (a, b); exact e

omit h [Bicategory.Strict M] in
/-- Composition cells at equal 1-cells agree. -/
theorem sameCell_mapComp {a b c : M × M} {x x' : a ⟶ b} {y y' : b ⟶ c} (hx : x = x')
    (hy : y = y') :
    SameCell (S.tensor.mapComp x y).hom (S.tensor.mapComp x' y').hom := by
  subst hx hy; exact .refl _

omit h [Bicategory.Strict M] in
/-- A transport beside a 2-cell. -/
theorem sameCell_cell {a a' b b' : M} {f f' : a ⟶ a'} {g g' p p' : b ⟶ b'} {α : f ⟶ f'}
    {β : g ⟶ g'} {β' : p ⟶ p'} {q q' : a ⟶ a'} {α' : q ⟶ q'} (e : SameCell α α')
    (e' : SameCell β β') : SameCell (S.cell α β) (S.cell α' β') :=
  (SameCell.prodMk e e').map₂ S.tensor

/-- The first part of (C6): the composition cell at `(A ⊗ g, k)` is `A ⊗` that at `(g, k)`. -/
theorem mapComp_tensorLeft (A : M) {X X' Y Y' : M} (g : X ⟶ X') (k : Y ⟶ Y') :
    HEq (S.tensor.mapComp (𝟙 (S.tensorObj A X) ×ₘ k) (S.tensorHom (𝟙 A) g ×ₘ 𝟙 Y')).inv
      (S.cell (𝟙 (𝟙 A)) (S.tensor.mapComp (𝟙 X ×ₘ k) (g ×ₘ 𝟙 Y')).inv) := by
  have hl : SameCell
      (S.tensor.mapComp (𝟙 (S.tensorObj A X) ×ₘ k) (S.tensorHom (𝟙 A) g ×ₘ 𝟙 Y')).hom
      ((tensorLeftAssoc S.tensor).mapComp ((𝟙 A ×ₘ 𝟙 X) ×ₘ k) ((𝟙 A ×ₘ g) ×ₘ 𝟙 Y')).hom := by
    rw [leftAssoc_mapComp]
    exact (sameCell_mapComp (congrArg (· ×ₘ k) (h.tensorHom_id A X).symm) rfl).trans
      (SameCell.isId_comp (exists_map₂_eqToHom _
        (exists_prod_eqToHom (h.mapComp_isId_left _ _ _) ⟨rfl, rfl⟩))).symm
  have hr : SameCell
      ((tensorRightAssoc S.tensor).mapComp ((𝟙 A ×ₘ 𝟙 X) ×ₘ k) ((𝟙 A ×ₘ g) ×ₘ 𝟙 Y')).hom
      (S.cell (𝟙 (𝟙 A)) (S.tensor.mapComp (𝟙 X ×ₘ k) (g ×ₘ 𝟙 Y')).hom) :=
    (rightAssoc_mapComp _ _ _ _ _ _).trans ((SameCell.comp_isId
      (h.mapComp_isId_left _ _ _)).trans (sameCell_cell (SameCell.id_congr
        (Bicategory.Strict.id_comp _)) (.refl _)))
  exact hl.inv.heq.trans ((h.mapComp_assoc _ _).trans (SameCell.inv
    (j := S.tensorHomIso (Iso.refl (𝟙 A)) (S.tensor.mapComp (𝟙 X ×ₘ k) (g ×ₘ 𝟙 Y'))) hr).heq)

/-- The second part of (C6): the composition cell at `(f ⊗ X, k)` is that at `(f, X ⊗ k)`. -/
theorem mapComp_tensorRight_tensorLeft (X : M) {A A' Y Y' : M} (f : A ⟶ A') (k : Y ⟶ Y') :
    HEq (S.tensor.mapComp (𝟙 (S.tensorObj A X) ×ₘ k) (S.tensorHom f (𝟙 X) ×ₘ 𝟙 Y')).inv
      (S.tensor.mapComp (𝟙 A ×ₘ S.tensorHom (𝟙 X) k)
        (f ×ₘ 𝟙 (S.tensorObj X Y'))).inv := by
  have hl : SameCell
      (S.tensor.mapComp (𝟙 (S.tensorObj A X) ×ₘ k) (S.tensorHom f (𝟙 X) ×ₘ 𝟙 Y')).hom
      ((tensorLeftAssoc S.tensor).mapComp ((𝟙 A ×ₘ 𝟙 X) ×ₘ k) ((f ×ₘ 𝟙 X) ×ₘ 𝟙 Y')).hom := by
    rw [leftAssoc_mapComp]
    exact (sameCell_mapComp (congrArg (· ×ₘ k) (h.tensorHom_id A X).symm) rfl).trans
      (SameCell.isId_comp (exists_map₂_eqToHom _
        (exists_prod_eqToHom (h.mapComp_isId_right _ _ _) ⟨rfl, rfl⟩))).symm
  have hr : SameCell
      ((tensorRightAssoc S.tensor).mapComp ((𝟙 A ×ₘ 𝟙 X) ×ₘ k) ((f ×ₘ 𝟙 X) ×ₘ 𝟙 Y')).hom
      (S.tensor.mapComp (𝟙 A ×ₘ S.tensorHom (𝟙 X) k) (f ×ₘ 𝟙 (S.tensorObj X Y'))).hom :=
    (rightAssoc_mapComp _ _ _ _ _ _).trans ((SameCell.isId_comp (exists_map₂_eqToHom _
      (exists_prod_eqToHom ⟨rfl, rfl⟩ (h.mapComp_isId_left _ _ _)))).trans
        (sameCell_mapComp rfl (congrArg (f ×ₘ ·) (h.tensorHom_id X Y'))))
  exact hl.inv.heq.trans ((h.mapComp_assoc _ _).trans hr.inv.heq)

/-- The third part of (C6): the composition cell at `(f, g ⊗ C)` is that at `(f, g)`, `⊗ C`. -/
theorem mapComp_tensorRight (C : M) {A A' X X' : M} (f : A ⟶ A') (g : X ⟶ X') :
    HEq (S.tensor.mapComp (𝟙 A ×ₘ S.tensorHom g (𝟙 C)) (f ×ₘ 𝟙 (S.tensorObj X' C))).inv
      (S.cell (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')).inv (𝟙 (𝟙 C))) := by
  have hl : SameCell
      ((tensorLeftAssoc S.tensor).mapComp ((𝟙 A ×ₘ g) ×ₘ 𝟙 C) ((f ×ₘ 𝟙 X') ×ₘ 𝟙 C)).hom
      (S.cell (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')).hom (𝟙 (𝟙 C))) := by
    rw [leftAssoc_mapComp]
    exact (SameCell.comp_isId (h.mapComp_isId_right _ _ _)).trans (sameCell_cell (.refl _)
      (SameCell.id_congr (Bicategory.Strict.id_comp _)))
  have hr : SameCell
      ((tensorRightAssoc S.tensor).mapComp ((𝟙 A ×ₘ g) ×ₘ 𝟙 C) ((f ×ₘ 𝟙 X') ×ₘ 𝟙 C)).hom
      (S.tensor.mapComp (𝟙 A ×ₘ S.tensorHom g (𝟙 C)) (f ×ₘ 𝟙 (S.tensorObj X' C))).hom :=
    (rightAssoc_mapComp _ _ _ _ _ _).trans ((SameCell.isId_comp (exists_map₂_eqToHom _
      (exists_prod_eqToHom ⟨rfl, rfl⟩ (h.mapComp_isId_right _ _ _)))).trans
        (sameCell_mapComp rfl (congrArg (f ×ₘ ·) (h.tensorHom_id X' C))))
  exact hr.inv.heq.symm.trans ((h.mapComp_assoc _ _).symm.trans (SameCell.inv
    (j := S.tensorHomIso (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')) (Iso.refl (𝟙 C))) hl).heq)

omit h [Bicategory.Strict M] in
/-- The left tensor product `L_A` on the category of 1-cells from `X` to `Y`. -/
@[simps] def leftFunctor (S : TensorAssociator M) (A : M) {X Y : M} :
    (X ⟶ Y) ⥤ (S.tensorObj A X ⟶ S.tensorObj A Y) where
  obj f := S.tensorHom (𝟙 A) f
  map β := S.cell (𝟙 (𝟙 A)) β
  map_id f := S.tensor.map₂_id _
  map_comp β β' := by
    rw [← S.tensor.map₂_comp]
    exact ((SameCell.prodMk (SameCell.comp_isId ⟨rfl, rfl⟩).symm (.refl _)).map₂ S.tensor).eq

omit h [Bicategory.Strict M] in
/-- The right tensor product `R_A` on the category of 1-cells from `X` to `Y`. -/
@[simps] def rightFunctor (S : TensorAssociator M) (A : M) {X Y : M} :
    (X ⟶ Y) ⥤ (S.tensorObj X A ⟶ S.tensorObj Y A) where
  obj f := S.tensorHom f (𝟙 A)
  map β := S.cell β (𝟙 (𝟙 A))
  map_id f := S.tensor.map₂_id _
  map_comp β β' := by
    rw [← S.tensor.map₂_comp]
    exact ((SameCell.prodMk (.refl _) (SameCell.comp_isId ⟨rfl, rfl⟩).symm).map₂ S.tensor).eq

/-- `L_A` preserves composition of 1-cells. -/
theorem leftFunctor_comp (A : M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.tensorHom (𝟙 A) (f ≫ g) = S.tensorHom (𝟙 A) f ≫ S.tensorHom (𝟙 A) g :=
  (congrArg (fun t => S.tensorHom t (f ≫ g)) (Bicategory.Strict.id_comp (𝟙 A)).symm).trans
    (h.mapComp_isId_left (𝟙 A) f g).1

/-- `R_A` preserves composition of 1-cells. -/
theorem rightFunctor_comp (A : M) {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.tensorHom (f ≫ g) (𝟙 A) = S.tensorHom f (𝟙 A) ≫ S.tensorHom g (𝟙 A) :=
  (congrArg (fun t => S.tensorHom (f ≫ g) t) (Bicategory.Strict.id_comp (𝟙 A)).symm).trans
    (h.mapComp_isId_right f g (𝟙 A)).1

/-- The interchanger `(1 ⊗ g) ≫ (f ⊗ 1) ≅ (f ⊗ 1) ≫ (1 ⊗ g)`. -/
def interchanger {A A' X X' : M} (f : A ⟶ A') (g : X ⟶ X') :
    S.tensorHom (𝟙 A) g ≫ S.tensorHom f (𝟙 X') ≅ S.tensorHom f (𝟙 X) ≫ S.tensorHom (𝟙 A') g :=
  (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')).symm ≪≫
    eqToIso (congrArg S.tensor.map (Prod.ext
      ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm)
      ((Bicategory.Strict.comp_id g).trans (Bicategory.Strict.id_comp g).symm))) ≪≫
    S.tensor.mapComp (f ×ₘ 𝟙 X) (𝟙 A' ×ₘ g)

/-- The interchanger is the inverse of a composition cell of the tensor, up to transport. -/
theorem interchanger_sameCell {A A' X X' : M} (f : A ⟶ A') (g : X ⟶ X') :
    SameCell (interchanger (S := S) f g).hom (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')).inv :=
  SameCell.comp_isId (exists_comp_eqToHom ⟨congrArg S.tensor.map (Prod.ext
      ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm)
      ((Bicategory.Strict.comp_id g).trans (Bicategory.Strict.id_comp g).symm)), rfl⟩
    (h.mapComp_isId_right _ _ _))

omit h [Bicategory.Strict M] in
/-- The associativity of the composition cells of the tensor, solved for the outer two. -/
theorem mapComp_triple {a b c d : M × M} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) :
    (S.tensor.mapComp (x ≫ y) z).hom ≫ (S.tensor.mapComp x y).hom ▷ S.tensor.map z ≫
        (α_ _ _ _).hom ≫ S.tensor.map x ◁ (S.tensor.mapComp y z).inv =
      S.tensor.map₂ (α_ x y z).hom ≫ (S.tensor.mapComp x (y ≫ z)).hom := by
  rw [S.tensor.map₂_associator]; simp

omit h in
/-- An associator of a pair is a transport. -/
theorem map₂_associator_isId {a b c d : M × M} (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d) :
    ∃ e, S.tensor.map₂ (α_ x y z).hom = eqToHom e :=
  exists_map₂_eqToHom _ (exists_prod_eqToHom
    (SameCell.associator_hom x.1 y.1 z.1) (SameCell.associator_hom x.2 y.2 z.2))

omit h [Bicategory.Strict M] in
/-- A transport of the boundary of a 2-cell, as conjugation. -/
theorem eq_conj {a b : M} {f g f' g' : a ⟶ b} {η : f ⟶ g} {θ : f' ⟶ g'} (e : SameCell η θ)
    (p : f = f') (q : g' = g) : η = eqToHom p ≫ θ ≫ eqToHom q := by
  subst p q; simpa using e.eq

/-- (C4) in the first variable. -/
theorem interchanger_comp_left {A A' A'' X X' : M} (f : A ⟶ A') (f' : A' ⟶ A'') (g : X ⟶ X') :
    SameCell (interchanger (S := S) (f ≫ f') g).hom
      ((interchanger (S := S) f g).hom ▷ S.tensorHom f' (𝟙 X') ≫ (α_ _ _ _).hom ≫
        S.tensorHom f (𝟙 X) ◁ (interchanger (S := S) f' g).hom) := by
  let M₁ := S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')
  let M₂ := S.tensor.mapComp (𝟙 A' ×ₘ g) (f' ×ₘ 𝟙 X')
  have t₁ : SameCell (S.tensor.mapComp (𝟙 A ×ₘ g) ((f ×ₘ 𝟙 X') ≫ (f' ×ₘ 𝟙 X'))).hom
      ((S.tensor.mapComp ((𝟙 A ×ₘ g) ≫ (f ×ₘ 𝟙 X')) (f' ×ₘ 𝟙 X')).hom ≫
        M₁.hom ▷ S.tensorHom f' (𝟙 X')) :=
    (SameCell.isId_comp (map₂_associator_isId _ _ _)).symm.trans
      ((SameCell.of_eq (mapComp_triple (S := S) _ _ _).symm).trans
        ((SameCell.of_eq (Category.assoc _ _ _).symm).trans (SameCell.comp_isId
          (exists_comp_eqToHom (SameCell.associator_hom _ _ _)
            (exists_whiskerLeft_eqToHom _ (exists_inv_eqToHom
              (h.mapComp_isId_right _ _ _)))))))
  have t₂ : SameCell (S.tensor.mapComp ((f ×ₘ 𝟙 X) ≫ (𝟙 A' ×ₘ g)) (f' ×ₘ 𝟙 X')).hom
      (S.tensorHom f (𝟙 X) ◁ M₂.hom) := by
    obtain ⟨e₁, e₂⟩ := exists_comp_eqToHom
      (map₂_associator_isId (S := S) (f ×ₘ 𝟙 X) (𝟙 A' ×ₘ g) (f' ×ₘ 𝟙 X'))
      (h.mapComp_isId_right f ((𝟙 A') ≫ f') (g ≫ 𝟙 X'))
    exact SameCell.of_comp_inv_isId (i := whiskerLeftIso _ M₂)
      (exists_comp_eqToHom (exists_whiskerRight_eqToHom _ (h.mapComp_isId_right f (𝟙 A') g))
        (SameCell.associator_hom _ _ _))
      ⟨e₁, (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        ((mapComp_triple (S := S) (f ×ₘ 𝟙 X) (𝟙 A' ×ₘ g) (f' ×ₘ 𝟙 X')).trans e₂)⟩
  have ex : (𝟙 A ×ₘ g) ≫ (f ×ₘ 𝟙 X') = (f ×ₘ 𝟙 X) ≫ (𝟙 A' ×ₘ g) :=
    Prod.ext ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm)
      ((Bicategory.Strict.comp_id g).trans (Bicategory.Strict.id_comp g).symm)
  have t₃ := (sameCell_mapComp (S := S) ex (rfl : (f' ×ₘ 𝟙 X') = _)).trans t₂
  obtain ⟨p, q, -⟩ := id t₃
  let J := whiskerLeftIso (S.tensorHom f (𝟙 X)) M₂ ≪≫ eqToIso q.symm ≪≫
    whiskerRightIso M₁ (S.tensorHom f' (𝟙 X'))
  have ey : ((f ≫ f') ×ₘ 𝟙 X') = (f ×ₘ 𝟙 X') ≫ (f' ×ₘ 𝟙 X') :=
    congrArg ((f ≫ f') ×ₘ ·) (Bicategory.Strict.id_comp (𝟙 X')).symm
  have hJ : SameCell (S.tensor.mapComp (𝟙 A ×ₘ g) ((f ≫ f') ×ₘ 𝟙 X')).hom J.hom :=
    (sameCell_mapComp rfl ey).trans (t₁.trans
      (((t₃.trans (SameCell.eqToHom_right _ q.symm).symm).comp (.refl _)).trans
        (SameCell.of_eq (Category.assoc _ _ _))))
  refine (h.interchanger_sameCell _ _).trans (hJ.inv.trans ?_)
  simp only [J, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.inv]
  exact ((SameCell.comp_isId ⟨_, rfl⟩).trans ((SameCell.whiskerRight rfl
    (h.interchanger_sameCell f g).symm).trans
      (SameCell.comp_isId (SameCell.associator_hom _ _ _)).symm)).comp
        (SameCell.whiskerLeft rfl (h.interchanger_sameCell f' g).symm) |>.trans
    (SameCell.of_eq (Category.assoc _ _ _))

/-- (C4) in the second variable. -/
theorem interchanger_comp_right {A A' X X' X'' : M} (f : A ⟶ A') (g : X ⟶ X') (g' : X' ⟶ X'') :
    SameCell (interchanger (S := S) f (g ≫ g')).hom
      (S.tensorHom (𝟙 A) g ◁ (interchanger (S := S) f g').hom ≫ (α_ _ _ _).inv ≫
        (interchanger (S := S) f g).hom ▷ S.tensorHom (𝟙 A') g') := by
  let M₁ := S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')
  let M₂ := S.tensor.mapComp (𝟙 A ×ₘ g') (f ×ₘ 𝟙 X'')
  have t₁ : SameCell ((S.tensor.mapComp ((𝟙 A ×ₘ g) ≫ (𝟙 A ×ₘ g')) (f ×ₘ 𝟙 X'')).hom ≫
        (S.tensor.mapComp (𝟙 A ×ₘ g) (𝟙 A ×ₘ g')).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          S.tensorHom (𝟙 A) g ◁ M₂.inv)
      (S.tensor.mapComp (𝟙 A ×ₘ g) ((𝟙 A ×ₘ g') ≫ (f ×ₘ 𝟙 X''))).hom :=
    (SameCell.of_eq (mapComp_triple (S := S) _ _ _)).trans
      (SameCell.isId_comp (map₂_associator_isId _ _ _))
  have t₂ : SameCell (S.tensor.mapComp (𝟙 A ×ₘ g) ((f ×ₘ 𝟙 X') ≫ (𝟙 A' ×ₘ g'))).hom
      (M₁.hom ▷ S.tensorHom (𝟙 A') g') :=
    (SameCell.isId_comp (map₂_associator_isId _ _ _)).symm.trans
      ((SameCell.of_eq (mapComp_triple (S := S) _ _ _).symm).trans
        ((SameCell.isId_comp (h.mapComp_isId_left _ _ _)).trans
          (SameCell.comp_isId (exists_comp_eqToHom (SameCell.associator_hom _ _ _)
            (exists_whiskerLeft_eqToHom _ (exists_inv_eqToHom
              (h.mapComp_isId_right _ _ _)))))))
  have ex : (𝟙 A ×ₘ g') ≫ (f ×ₘ 𝟙 X'') = (f ×ₘ 𝟙 X') ≫ (𝟙 A' ×ₘ g') :=
    Prod.ext ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm)
      ((Bicategory.Strict.comp_id g').trans (Bicategory.Strict.id_comp g').symm)
  have t₃ := t₁.trans ((sameCell_mapComp rfl ex).trans t₂)
  obtain ⟨p, q, -⟩ := id t₃
  let J := whiskerRightIso M₁ (S.tensorHom (𝟙 A') g') ≪≫ eqToIso q.symm ≪≫
    whiskerLeftIso (S.tensorHom (𝟙 A) g) M₂
  have ey : (𝟙 A ×ₘ (g ≫ g')) = (𝟙 A ×ₘ g) ≫ (𝟙 A ×ₘ g') :=
    congrArg (· ×ₘ (g ≫ g')) (Bicategory.Strict.id_comp (𝟙 A)).symm
  have hJ : SameCell (S.tensor.mapComp (𝟙 A ×ₘ (g ≫ g')) (f ×ₘ 𝟙 X'')).hom J.hom := by
    refine (sameCell_mapComp ey rfl).trans
      ((SameCell.comp_isId (exists_comp_eqToHom (exists_whiskerRight_eqToHom (S.tensorHom f (𝟙 X''))
        (h.mapComp_isId_left (𝟙 A) g g')) (SameCell.associator_hom _ _ _))).symm.trans ?_)
    have e := (t₃.trans (SameCell.eqToHom_right _ q.symm).symm).comp
      (SameCell.refl (S.tensorHom (𝟙 A) g ◁ M₂.hom))
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at e
    exact e
  refine (h.interchanger_sameCell _ _).trans (hJ.inv.trans ?_)
  simp only [J, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.inv]
  exact ((SameCell.comp_isId ⟨_, rfl⟩).trans ((SameCell.whiskerLeft rfl
    (h.interchanger_sameCell f g').symm).trans
      (SameCell.comp_isId (SameCell.associator_inv _ _ _)).symm)).comp
        (SameCell.whiskerRight rfl (h.interchanger_sameCell f g).symm) |>.trans
    (SameCell.of_eq (Category.assoc _ _ _))

/-- (C5) in the first variable. -/
theorem interchanger_naturality_left {A A' X X' : M} {f f' : A ⟶ A'} (α : f ⟶ f') (g : X ⟶ X') :
    S.tensorHom (𝟙 A) g ◁ S.cell α (𝟙 (𝟙 X')) ≫ (interchanger (S := S) f' g).hom =
      (interchanger (S := S) f g).hom ≫ S.cell α (𝟙 (𝟙 X)) ▷ S.tensorHom (𝟙 A') g := by
  let β : (f ×ₘ 𝟙 X') ⟶ (f' ×ₘ 𝟙 X') := α ×ₘ 𝟙 (𝟙 X')
  let β' : (f ×ₘ 𝟙 X) ⟶ (f' ×ₘ 𝟙 X) := α ×ₘ 𝟙 (𝟙 X)
  have wr : SameCell (S.tensor.map₂ (β' ▷ (𝟙 A' ×ₘ g)))
      (S.cell α (𝟙 (𝟙 X)) ▷ S.tensorHom (𝟙 A') g) := by
    rw [S.tensor.map₂_whisker_right]
    exact (SameCell.isId_comp (h.mapComp_isId_right _ _ _)).trans
      (SameCell.comp_isId (exists_inv_eqToHom (h.mapComp_isId_right _ _ _)))
  have args : SameCell ((𝟙 A ×ₘ g) ◁ β) (β' ▷ (𝟙 A' ×ₘ g)) :=
    SameCell.prodMk ((SameCell.id_whiskerLeft α).trans (SameCell.whiskerRight_id α).symm)
      ((SameCell.of_eq (Bicategory.whiskerLeft_id _ _)).trans ((SameCell.id_congr
        ((Bicategory.Strict.comp_id g).trans (Bicategory.Strict.id_comp g).symm)).trans
          (SameCell.of_eq (Bicategory.id_whiskerRight _ _).symm)))
  have key : SameCell (S.tensorHom (𝟙 A) g ◁ S.cell α (𝟙 (𝟙 X')) ≫
        (S.tensor.mapComp (𝟙 A ×ₘ g) (f' ×ₘ 𝟙 X')).inv)
      ((interchanger (S := S) f g).hom ≫ S.cell α (𝟙 (𝟙 X)) ▷ S.tensorHom (𝟙 A') g) := by
    have e : S.tensorHom (𝟙 A) g ◁ S.cell α (𝟙 (𝟙 X')) ≫
        (S.tensor.mapComp (𝟙 A ×ₘ g) (f' ×ₘ 𝟙 X')).inv =
      (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')).inv ≫ S.tensor.map₂ ((𝟙 A ×ₘ g) ◁ β) := by
      rw [S.tensor.map₂_whisker_left, Iso.inv_hom_id_assoc]
    rw [e]
    exact (h.interchanger_sameCell f g).symm.comp ((args.map₂ S.tensor).trans wr)
  exact (((SameCell.refl _).comp (h.interchanger_sameCell f' g)).trans key).eq

/-- (C5) in the second variable. -/
theorem interchanger_naturality_right {A A' X X' : M} (f : A ⟶ A') {g g' : X ⟶ X'} (β : g ⟶ g') :
    S.cell (𝟙 (𝟙 A)) β ▷ S.tensorHom f (𝟙 X') ≫ (interchanger (S := S) f g').hom =
      (interchanger (S := S) f g).hom ≫ S.tensorHom f (𝟙 X) ◁ S.cell (𝟙 (𝟙 A')) β := by
  let γ : (𝟙 A ×ₘ g) ⟶ (𝟙 A ×ₘ g') := 𝟙 (𝟙 A) ×ₘ β
  let γ' : (𝟙 A' ×ₘ g) ⟶ (𝟙 A' ×ₘ g') := 𝟙 (𝟙 A') ×ₘ β
  have wl : SameCell (S.tensor.map₂ ((f ×ₘ 𝟙 X) ◁ γ'))
      (S.tensorHom f (𝟙 X) ◁ S.cell (𝟙 (𝟙 A')) β) := by
    rw [S.tensor.map₂_whisker_left]
    exact (SameCell.isId_comp (h.mapComp_isId_right _ _ _)).trans
      (SameCell.comp_isId (exists_inv_eqToHom (h.mapComp_isId_right _ _ _)))
  have args : SameCell (γ ▷ (f ×ₘ 𝟙 X')) ((f ×ₘ 𝟙 X) ◁ γ') :=
    SameCell.prodMk ((SameCell.of_eq (Bicategory.id_whiskerRight _ _)).trans ((SameCell.id_congr
      ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm)).trans
        (SameCell.of_eq (Bicategory.whiskerLeft_id _ _).symm)))
      ((SameCell.whiskerRight_id β).trans (SameCell.id_whiskerLeft β).symm)
  have key : SameCell (S.cell (𝟙 (𝟙 A)) β ▷ S.tensorHom f (𝟙 X') ≫
        (S.tensor.mapComp (𝟙 A ×ₘ g') (f ×ₘ 𝟙 X')).inv)
      ((interchanger (S := S) f g).hom ≫ S.tensorHom f (𝟙 X) ◁ S.cell (𝟙 (𝟙 A')) β) := by
    have e : S.cell (𝟙 (𝟙 A)) β ▷ S.tensorHom f (𝟙 X') ≫
        (S.tensor.mapComp (𝟙 A ×ₘ g') (f ×ₘ 𝟙 X')).inv =
      (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')).inv ≫ S.tensor.map₂ (γ ▷ (f ×ₘ 𝟙 X')) := by
      rw [S.tensor.map₂_whisker_right, Iso.inv_hom_id_assoc]
    rw [e]
    exact (h.interchanger_sameCell f g).symm.comp ((args.map₂ S.tensor).trans wl)
  exact (((SameCell.refl _).comp (h.interchanger_sameCell f g')).trans key).eq

/-- `L_A` preserves whiskering. -/
theorem leftFunctor_whisker (A : M) {X Y Z : M} (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    SameCell (S.cell (𝟙 (𝟙 A)) (f ◁ β)) (S.tensorHom (𝟙 A) f ◁ S.cell (𝟙 (𝟙 A)) β) := by
  have e := S.tensor.map₂_whisker_left (𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ g) (h := 𝟙 A ×ₘ g')
    (Prod.mkHom (X₁ := 𝟙 A) (X₂ := 𝟙 A) (𝟙 (𝟙 A)) β)
  refine (sameCell_cell ((SameCell.id_congr (Bicategory.Strict.id_comp (𝟙 A)).symm).trans
    (SameCell.of_eq (Bicategory.whiskerLeft_id (𝟙 A) (𝟙 A)).symm)) (.refl _)).trans
      ((SameCell.of_eq e).trans ((SameCell.isId_comp (h.mapComp_isId_left _ _ _)).trans
        (SameCell.comp_isId (exists_inv_eqToHom (h.mapComp_isId_left _ _ _)))))

/-- `L_A` preserves whiskering on the other side. -/
theorem leftFunctor_whiskerRight (A : M) {X Y Z : M} {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    SameCell (S.cell (𝟙 (𝟙 A)) (α ▷ g)) (S.cell (𝟙 (𝟙 A)) α ▷ S.tensorHom (𝟙 A) g) := by
  have e := S.tensor.map₂_whisker_right (f := 𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ f')
    (Prod.mkHom (X₁ := 𝟙 A) (X₂ := 𝟙 A) (𝟙 (𝟙 A)) α) (𝟙 A ×ₘ g)
  refine (sameCell_cell ((SameCell.id_congr (Bicategory.Strict.id_comp (𝟙 A)).symm).trans
    (SameCell.of_eq (Bicategory.id_whiskerRight (𝟙 A) (𝟙 A)).symm)) (.refl _)).trans
      ((SameCell.of_eq e).trans ((SameCell.isId_comp (h.mapComp_isId_left _ _ _)).trans
        (SameCell.comp_isId (exists_inv_eqToHom (h.mapComp_isId_left _ _ _)))))

/-- `R_A` preserves whiskering. -/
theorem rightFunctor_whisker (A : M) {X Y Z : M} (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    SameCell (S.cell (f ◁ β) (𝟙 (𝟙 A))) (S.tensorHom f (𝟙 A) ◁ S.cell β (𝟙 (𝟙 A))) := by
  have e := S.tensor.map₂_whisker_left (f ×ₘ 𝟙 A) (g := g ×ₘ 𝟙 A) (h := g' ×ₘ 𝟙 A)
    (Prod.mkHom (Y₁ := 𝟙 A) (Y₂ := 𝟙 A) β (𝟙 (𝟙 A)))
  refine (sameCell_cell (.refl _) ((SameCell.id_congr (Bicategory.Strict.id_comp (𝟙 A)).symm).trans
    (SameCell.of_eq (Bicategory.whiskerLeft_id (𝟙 A) (𝟙 A)).symm))).trans
      ((SameCell.of_eq e).trans ((SameCell.isId_comp (h.mapComp_isId_right _ _ _)).trans
        (SameCell.comp_isId (exists_inv_eqToHom (h.mapComp_isId_right _ _ _)))))

/-- `R_A` preserves whiskering on the other side. -/
theorem rightFunctor_whiskerRight (A : M) {X Y Z : M} {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    SameCell (S.cell (α ▷ g) (𝟙 (𝟙 A))) (S.cell α (𝟙 (𝟙 A)) ▷ S.tensorHom g (𝟙 A)) := by
  have e := S.tensor.map₂_whisker_right (f := f ×ₘ 𝟙 A) (g := f' ×ₘ 𝟙 A)
    (Prod.mkHom (Y₁ := 𝟙 A) (Y₂ := 𝟙 A) α (𝟙 (𝟙 A))) (g ×ₘ 𝟙 A)
  refine (sameCell_cell (.refl _) ((SameCell.id_congr (Bicategory.Strict.id_comp (𝟙 A)).symm).trans
    (SameCell.of_eq (Bicategory.id_whiskerRight (𝟙 A) (𝟙 A)).symm))).trans
      ((SameCell.of_eq e).trans ((SameCell.isId_comp (h.mapComp_isId_right _ _ _)).trans
        (SameCell.comp_isId (exists_inv_eqToHom (h.mapComp_isId_right _ _ _)))))

/-- The interchanger with an identity is an identity. -/
theorem interchanger_id_left (A : M) {X X' : M} (g : X ⟶ X') :
    ∃ e, (interchanger (S := S) (𝟙 A) g).hom = eqToHom e :=
  exists_comp_eqToHom (exists_inv_eqToHom (h.mapComp_isId_left _ _ _))
    (exists_comp_eqToHom ⟨congrArg S.tensor.map (Prod.ext rfl
      ((Bicategory.Strict.comp_id g).trans (Bicategory.Strict.id_comp g).symm)), rfl⟩
      (h.mapComp_isId_right _ _ _))

/-- The interchanger with an identity is an identity. -/
theorem interchanger_id_right {A A' : M} (f : A ⟶ A') (X : M) :
    ∃ e, (interchanger (S := S) f (𝟙 X)).hom = eqToHom e :=
  exists_comp_eqToHom (exists_inv_eqToHom (h.mapComp_isId_right _ _ _))
    (exists_comp_eqToHom ⟨congrArg S.tensor.map (Prod.ext
      ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm) rfl), rfl⟩
      (h.mapComp_isId_right _ _ _))

omit h [Bicategory.Strict M] in
/-- Tensors of 1-cells equal up to transports of their ends. -/
theorem tensorHom_heq {a a' b b' c c' d d' : M} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d} {g' : c' ⟶ d'} (e : HEq f f')
    (e' : HEq g g') : HEq (S.tensorHom f g) (S.tensorHom f' g') := by
  subst ha hb hc hd; cases e; cases e'; rfl

/-- A Gray monoid is a semistrict monoidal 2-category: (D1)–(C6). -/
def toSemistrictMonoidal : SemistrictMonoidal M where
  tensorObj := S.tensorObj
  tensorUnit := U.unit
  tensorLeft := leftFunctor S
  tensorRight := rightFunctor S
  tensorLeft_id A X := h.tensorHom_id A X
  tensorLeft_comp A _ _ _ f g := h.leftFunctor_comp A f g
  tensorLeft_whiskerLeft A _ _ _ f _ _ β := eq_conj (h.leftFunctor_whisker A f β) _ _
  tensorLeft_whiskerRight A _ _ _ _ _ α g := eq_conj (h.leftFunctor_whiskerRight A α g) _ _
  tensorRight_id A X := h.tensorHom_id X A
  tensorRight_comp A _ _ _ f g := h.rightFunctor_comp A f g
  tensorRight_whiskerLeft A _ _ _ f _ _ β := eq_conj (h.rightFunctor_whisker A f β) _ _
  tensorRight_whiskerRight A _ _ _ _ _ α g := eq_conj (h.rightFunctor_whiskerRight A α g) _ _
  tensorObj_unit_left := h.tensorObj_unit_left
  tensorObj_unit_right := h.tensorObj_unit_right
  tensorObj_assoc := h.tensorObj_assoc
  tensorLeft_unit X Y := functor_heq (h.tensorObj_unit_left X) (h.tensorObj_unit_left Y)
    (fun f => h.tensorHom_unit_left f) fun k => h.map₂_unit_left k
  tensorRight_unit X Y := functor_heq (h.tensorObj_unit_right X) (h.tensorObj_unit_right Y)
    (fun f => h.tensorHom_unit_right f) fun k => h.map₂_unit_right k
  tensorLeft_tensorLeft A A' X Y :=
    functor_heq (h.tensorObj_assoc A A' X).symm (h.tensorObj_assoc A A' Y).symm
      (fun f => (h.tensorHom_assoc (𝟙 A) (𝟙 A') f).symm.trans
        (heq_of_eq (congrArg (S.tensorHom · f) (h.tensorHom_id A A'))))
      fun k => (h.map₂_assoc (𝟙 (𝟙 A)) (𝟙 (𝟙 A')) k).symm.trans
        (sameCell_cell ((SameCell.of_eq (S.tensor.map₂_id _)).trans
          (SameCell.id_congr (h.tensorHom_id A A'))) (.refl k)).heq
  tensorRight_tensorRight A A' X Y :=
    functor_heq (h.tensorObj_assoc X A A') (h.tensorObj_assoc Y A A')
      (fun f => (h.tensorHom_assoc f (𝟙 A) (𝟙 A')).trans
        (heq_of_eq (congrArg (S.tensorHom f) (h.tensorHom_id A A'))))
      fun k => (h.map₂_assoc k (𝟙 (𝟙 A)) (𝟙 (𝟙 A'))).trans
        (sameCell_cell (.refl k) ((SameCell.of_eq (S.tensor.map₂_id _)).trans
          (SameCell.id_congr (h.tensorHom_id A A')))).heq
  tensorLeft_tensorRight A A' X Y :=
    functor_heq (h.tensorObj_assoc A X A').symm (h.tensorObj_assoc A Y A').symm
      (fun f => (h.tensorHom_assoc (𝟙 A) f (𝟙 A')).symm)
      fun k => (h.map₂_assoc (𝟙 (𝟙 A)) k (𝟙 (𝟙 A'))).symm
  interchange := interchanger
  interchange_id_left A _ _ g := (h.interchanger_id_left A g).2
  interchange_id_right f X := (h.interchanger_id_right f X).2
  interchange_comp_left f f' g := by
    refine SameCell.eq ((h.interchanger_comp_left f f' g).trans ?_)
    refine SameCell.symm ((SameCell.eqToHom_left _ _).trans
      ((SameCell.isId_comp (SameCell.associator_inv _ _ _)).trans ?_))
    exact (SameCell.refl _).comp ((SameCell.refl _).comp (SameCell.comp_isId
      (exists_comp_eqToHom (SameCell.associator_inv _ _ _) ⟨_, rfl⟩)))
  interchange_comp_right f g g' := by
    refine SameCell.eq ((h.interchanger_comp_right f g g').trans ?_)
    refine SameCell.symm ((SameCell.eqToHom_left _ _).trans
      ((SameCell.isId_comp (SameCell.associator_hom _ _ _)).trans ?_))
    exact (SameCell.refl _).comp ((SameCell.refl _).comp (SameCell.comp_isId
      (exists_comp_eqToHom (SameCell.associator_hom _ _ _) ⟨_, rfl⟩)))
  interchange_naturality_left α g := h.interchanger_naturality_left α g
  interchange_naturality_right f _ _ β := h.interchanger_naturality_right f β
  interchange_tensorLeft A _ _ _ _ g k :=
    (h.interchanger_sameCell _ k).heq.trans ((h.mapComp_tensorLeft A g k).trans
      (sameCell_cell (.refl _) (h.interchanger_sameCell g k).symm).heq)
  interchange_tensorRight_tensorLeft X _ _ _ _ f k :=
    (h.interchanger_sameCell _ k).heq.trans ((h.mapComp_tensorRight_tensorLeft X f k).trans
      (h.interchanger_sameCell f _).symm.heq)
  interchange_tensorRight C _ _ _ _ f g :=
    (h.interchanger_sameCell f _).heq.trans ((h.mapComp_tensorRight C f g).trans
      (sameCell_cell (h.interchanger_sameCell f g).symm (.refl _)).heq)

end GrayTensorLaws

end CategoryTheory.Bicategory

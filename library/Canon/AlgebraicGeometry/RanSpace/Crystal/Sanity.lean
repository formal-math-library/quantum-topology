import Canon.AlgebraicGeometry.RanSpace.Crystal
import Canon.AlgebraicGeometry.Prestack.DerivedScheme
import Canon.CategoryTheory.Presentable.DGCategory.Totalization
import Canon.Lemmas.ComplementaryLemmas.ModuleAction.Equivalence
import Canon.Lemmas.ComplementaryLemmas.ModuleAction.VectorSpaces
import Canon.Lemmas.ComplementaryLemmas.UnitalCrystal
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

universe v v₁ v₂ u u₁ u₂ w

open CategoryTheory Opposite MonoidalCategory

noncomputable section

namespace CategoryTheory

section Initial

variable {J : Type u₁} [Category.{v₁} J] {F : J ⥤ Cat.{v₂, u₂}}

/-- The transition maps of a lax section along equal arrows differ by `eqToHom`. -/
theorem LaxSection.map_eq_of_eq (s : LaxSection F) {j j' : J} {χ χ' : j ⟶ j'} (h : χ = χ') :
    s.map χ = eqToHom (by rw [h]) ≫ s.map χ' := by
  subst h; simp only [eqToHom_refl, Category.id_comp]

/-- `F(ψ)(F(φ)(g)) = F(χ)(g)` up to `eqToHom` when `φ ≫ ψ = χ`. -/
theorem map_map_eq_of_comp_eq {a b c : J} (φ : a ⟶ b) (ψ : b ⟶ c) (χ : a ⟶ c) (h : φ ≫ ψ = χ)
    {x y : F.obj a} (g : x ⟶ y) :
    (F.map ψ).toFunctor.map ((F.map φ).toFunctor.map g) =
      eqToHom (by rw [← h, F.map_comp]; rfl) ≫ (F.map χ).toFunctor.map g ≫
        eqToHom (by rw [← h, F.map_comp]; rfl) := by
  subst h
  rw [Functor.congr_hom (congrArg Cat.Hom.toFunctor (F.map_comp φ ψ)) g]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id, Cat.Hom.comp_toFunctor, Functor.comp_map]

/-- A morphism of lax sections with invertible components is an isomorphism. -/
def LaxSection.isoMk {s s' : LaxSection F} (τ : s ⟶ s') [∀ j, IsIso (τ.app j)] : s ≅ s' where
  hom := τ
  inv := ⟨fun j => inv (τ.app j), fun {j j'} φ => by
    rw [← cancel_epi ((F.map φ).toFunctor.map (τ.app j)), ← Category.assoc, ← τ.naturality,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, ← Functor.map_comp_assoc,
      IsIso.hom_inv_id, Functor.map_id, Category.id_comp]⟩
  hom_inv_id := LaxSection.Hom.ext (funext fun j => IsIso.hom_inv_id (τ.app j))
  inv_hom_id := LaxSection.Hom.ext (funext fun j => IsIso.inv_hom_id (τ.app j))

/-- Evaluation at `t`. -/
def LaxSection.evalInitial (P : ObjectProperty (LaxSection F)) (t : J) :
    P.FullSubcategory ⥤ F.obj t where
  obj s := s.obj.obj t
  map τ := τ.hom.app t

variable {t : J} (ht : Limits.IsInitial t)

/-- The section `j ↦ F(t → j)(c)` induced by `c ∈ F(t)`, `t` initial. -/
def LaxSection.ofInitial (c : F.obj t) : LaxSection F where
  obj j := (F.map (ht.to j)).toFunctor.obj c
  map {j j'} φ := eqToHom (by
    change (F.map (ht.to j) ≫ F.map φ).toFunctor.obj c = _
    rw [← F.map_comp, ht.hom_ext (ht.to j ≫ φ) (ht.to j')])
  map_id _ := rfl
  map_comp _ _ := by simp only [eqToHom_map, eqToHom_trans]

/-- `F(t → −)(g)` as a morphism of the induced sections. -/
def LaxSection.ofInitialMap {c c' : F.obj t} (g : c ⟶ c') :
    LaxSection.ofInitial ht c ⟶ LaxSection.ofInitial ht c' :=
  ⟨fun j => (F.map (ht.to j)).toFunctor.map g, fun {j j'} φ => by
    dsimp only [LaxSection.ofInitial]
    rw [map_map_eq_of_comp_eq (ht.to j) φ (ht.to j') (ht.hom_ext _ _) g]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩

/-- The transitions `F(t → j)(c_t) → c_j` of a section as a morphism of sections. -/
def LaxSection.homOfInitial (s : LaxSection F) : LaxSection.ofInitial ht (s.obj t) ⟶ s :=
  ⟨fun j => s.map (ht.to j), fun {j j'} ψ => by
    have h := s.map_comp (ht.to j) ψ
    rw [s.map_eq_of_eq (ht.hom_ext (ht.to j ≫ ψ) (ht.to j'))] at h
    dsimp only [LaxSection.ofInitial]
    rw [← cancel_epi (eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor,
      Functor.comp_obj] : (F.map (ht.to j ≫ ψ)).toFunctor.obj (s.obj t) =
        (F.map ψ).toFunctor.obj ((F.map (ht.to j)).toFunctor.obj (s.obj t)))), ← h]
    simp only [eqToHom_trans_assoc]⟩

/-- A section invertible along the arrows out of `t` is the section induced by its value at `t`. -/
def LaxSection.isoOfInitial (s : LaxSection F) [hs : ∀ j, IsIso (s.map (ht.to j))] :
    LaxSection.ofInitial ht (s.obj t) ≅ s :=
  have : ∀ j, IsIso ((LaxSection.homOfInitial ht s).app j) := hs
  LaxSection.isoMk (LaxSection.homOfInitial ht s)

variable (P : ObjectProperty (LaxSection F))

/-- Sections in `P` over an index category with an initial object `t` are the objects of
`F(t)`, when `P`-sections are invertible along the arrows out of `t` and `P` contains the
induced sections. -/
theorem LaxSection.evalInitial_isEquivalence
    (hP : ∀ s : P.FullSubcategory, ∀ j, IsIso (s.obj.map (ht.to j)))
    (hP' : ∀ c, P (LaxSection.ofInitial ht c)) : (LaxSection.evalInitial P t).IsEquivalence := by
  have hid : ht.to t = 𝟙 t := ht.hom_ext _ _
  have faithful : (LaxSection.evalInitial P t).Faithful := ⟨fun {s s'} τ₁ τ₂ h => by
    apply ObjectProperty.hom_ext
    apply LaxSection.Hom.ext
    funext j
    rw [← cancel_epi (s.obj.map (ht.to j)), τ₁.hom.naturality, τ₂.hom.naturality]
    change τ₁.hom.app t = τ₂.hom.app t at h
    rw [h]⟩
  have full : (LaxSection.evalInitial P t).Full :=
    ⟨fun {s s'} (g : s.obj.obj t ⟶ s'.obj.obj t) => by
    have := hP s; have := hP s'
    refine ⟨⟨(LaxSection.isoOfInitial ht s.obj).inv ≫ LaxSection.ofInitialMap ht g ≫
      (LaxSection.isoOfInitial ht s'.obj).hom⟩, ?_⟩
    show (LaxSection.isoOfInitial ht s.obj).inv.app t ≫ (F.map (ht.to t)).toFunctor.map g ≫
      s'.obj.map (ht.to t) = g
    rw [← cancel_epi (s.obj.map (ht.to t)), ← Category.assoc,
      show s.obj.map (ht.to t) ≫
        (LaxSection.isoOfInitial ht s.obj).inv.app t = 𝟙 _ from
        congrArg (fun τ => LaxSection.Hom.app τ t) (LaxSection.isoOfInitial ht s.obj).hom_inv_id]
    erw [Category.id_comp]
    change (F.map (ht.to t)).toFunctor.map g ≫ s'.obj.map (ht.to t) = s.obj.map (ht.to t) ≫ g
    rw [s.obj.map_eq_of_eq hid, s'.obj.map_eq_of_eq hid, s.obj.map_id, s'.obj.map_id,
      Functor.congr_hom (congrArg Cat.Hom.toFunctor (congrArg F.map hid)) g,
      Functor.congr_hom (congrArg Cat.Hom.toFunctor (F.map_id t)) g]
    simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc, Cat.Hom.id_toFunctor,
      Functor.id_map, eqToHom_refl, Category.comp_id]⟩
  have essSurj : (LaxSection.evalInitial P t).EssSurj := ⟨fun c =>
    ⟨⟨LaxSection.ofInitial ht c, hP' c⟩, ⟨eqToIso (by
      change (F.map (ht.to t)).toFunctor.obj c = c
      rw [hid, F.map_id]; rfl)⟩⟩⟩
  exact { faithful := faithful, full := full, essSurj := essSurj }

end Initial

end CategoryTheory

namespace AlgebraicGeometry

section Crystal
open ComplementaryLemmas.ModuleAction

variable {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}) {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]

/-- Pulling a crystal back along `𝟙 Y` returns its categories `C(S, y)` and transitions. -/
theorem CrystalOfCategories.pullback_id_cat (C : CrystalOfCategories D Y) :
    ((CrystalOfCategories.pullback D (𝟙 Y)).obj C).cat = C.cat := by
  change Grothendieck.map (𝟙 Y) ⋙ C.cat = C.cat
  rw [Grothendieck.map_id_eq, Functor.id_comp]

/-- Pulling a crystal back along `𝟙 Y` returns its `D-mod(S)`-actions. -/
theorem CrystalOfCategories.pullback_id_act (C : CrystalOfCategories D Y) (i : Grothendieck Y) :
    ((CrystalOfCategories.pullback D (𝟙 Y)).obj C).act i = C.act i := rfl

/-- `(f ≫ g)^* C` and `f^* (g^* C)` carry the same `D-mod(S)`-actions. -/
theorem CrystalOfCategories.pullback_comp_act {Y₁ Y₂ Y₃ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (f : Y₁ ⟶ Y₂)
    (g : Y₂ ⟶ Y₃) (C : CrystalOfCategories D Y₃) (i : Grothendieck Y₁) :
    ((CrystalOfCategories.pullback D (f ≫ g)).obj C).act i =
      ((CrystalOfCategories.pullback D f).obj ((CrystalOfCategories.pullback D g).obj C)).act i :=
  rfl

/-- `f^* D_{Y₂} = D_{Y₁}`, the unit crystal pulls back to the unit
crystal (with its action by `⊗` and its linearity by the tensorators of the `!`-pullbacks). -/
theorem CrystalOfCategories.pullback_unit [IsCocompletePresheaf D]
    {Y₁ Y₂ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (f : Y₁ ⟶ Y₂) :
    (CrystalOfCategories.pullback D f).obj (CrystalOfCategories.unit D Y₂) =
      CrystalOfCategories.unit D Y₁ :=
  rfl

/-- In the unit crystal `D_Y`, `D-mod(S)` acts on `C(S, y) = D-mod(S)` by the tensor product. -/
theorem CrystalOfCategories.unit_act [IsCocompletePresheaf D] (i : Grothendieck Y)
    (M c : D.obj i.base) :
    (leftActionFunctor ((CrystalOfCategories.unit D Y).act i)).obj (M, c) = M ⊗ c :=
  rfl

/-- The functor out of an empty category. -/
def isEmptyFunctor {C E : Type*} [Category C] [Category E] [IsEmpty C] : C ⥤ E where
  obj i := isEmptyElim i
  map {i} _ _ := isEmptyElim i
  map_id i := isEmptyElim i
  map_comp {i} _ _ _ _ := isEmptyElim i

/-- Degenerate case: over the empty categorical prestack `CrystCat(∅)` has exactly one object. -/
theorem CrystalOfCategories.subsingleton_of_isEmpty (h : ∀ S, IsEmpty (Y.obj S)) :
    Subsingleton (CrystalOfCategories D Y) ∧ Nonempty (CrystalOfCategories D Y) := by
  have : IsEmpty (Grothendieck Y) := ⟨fun i => (h i.base).false i.fiber⟩
  refine ⟨⟨fun C C' => CrystalOfCategories.ext_of_heq (C := C) (C' := C')
    (CategoryTheory.Functor.ext (F := C.cat) (G := C'.cat) (fun i => isEmptyElim i)
      fun i => isEmptyElim i)
    (fun i => isEmptyElim i)
    fun i => isEmptyElim i⟩, ⟨?_⟩⟩
  exact { cat := isEmptyFunctor (C := Grothendieck Y) (E := Cat.{v₂, u₂})
          act := fun i => isEmptyElim i
          actMap := fun {i} => isEmptyElim i
          isCocomplete := fun i => isEmptyElim i
          isLinear := fun {i} => isEmptyElim i
          actMap_comp := fun {i} => isEmptyElim i
          isBaseChange := fun {i} => isEmptyElim i }

/-- `CrystCat(f)(D_{Y₂}) = D_{Y₁}`: the unit crystal through the functor `CrystCat(−)`. -/
theorem crystCatFunctor_map_unit [IsCocompletePresheaf D] {Y₁ Y₂ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
    (f : Y₁ ⟶ Y₂) :
    ((crystCatFunctor D).map f.op).toFunctor.obj (CrystalOfCategories.unit D Y₂) =
      CrystalOfCategories.unit D Y₁ :=
  rfl

/-- The linearity isomorphism along an identity is the identity. -/
theorem CrystalOfCategories.actMap_id (C : CrystalOfCategories D Y) (i : Grothendieck Y)
    (M : D.obj i.base) (c : C.cat.obj i) :
    (lineator (C.actMap (𝟙 i)) M c).hom = eqToHom (by
      rw [Grothendieck.id_base, D.map_id, C.cat.map_id]; rfl) := by
  have key {M' : D.obj i.base} {c' : C.cat.obj i} (hM : M' = M) (hc : c' = c) :
      (lineator (C.actMap (𝟙 i)) M' c').hom = eqToHom (by rw [hM, hc]) ≫
        (lineator (C.actMap (𝟙 i)) M c).hom ≫ eqToHom (by rw [hM, hc]) := by
    subst hM hc; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hM : (D.map (𝟙 i : i ⟶ i).base).toFunctor.obj M = M := by
    rw [Grothendieck.id_base, D.map_id]; rfl
  have hc : (C.cat.map (𝟙 i)).toFunctor.obj c = c := by rw [C.cat.map_id]; rfl
  have h := C.actMap_eq (𝟙 i) (𝟙 i) (𝟙 i) (Category.comp_id _).symm M c
  rw [key hM hc, Functor.congr_hom (congrArg Cat.Hom.toFunctor (C.cat.map_id i))] at h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id, Cat.Hom.id_toFunctor, Functor.id_map] at h
  rw [← Category.assoc, eq_comm, ← IsIso.eq_comp_inv, IsIso.hom_inv_id] at h
  rwa [← IsIso.eq_comp_inv, Category.id_comp, inv_eqToHom] at h

end Crystal

section Section

open ComplementaryLemmas.ModuleAction MonoidalLeftAction
open Functor.LaxMonoidal (μ)

variable {𝒜 : Type u} [Category.{v} 𝒜] {D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}} {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]
  (C : CrystalOfCategories D Y) (s : StrictGlobalSections C.cat)

/-- `φ^! M · c_j ≅ φ^! M · C(φ)(c_i) ≅ C(φ)(M · c_i)`. -/
def CrystalOfCategories.sectionNat {i j : Grothendieck Y} (φ : i ⟶ j) (M : D.obj i.base) :
    let _ := C.act i
    let _ := C.act j
    (D.map φ.base).toFunctor.obj M ⊙ₗ s.obj.obj j ≅
      (C.cat.map φ).toFunctor.obj (M ⊙ₗ s.obj.obj i) :=
  let _ := C.act j
  have := s.property φ
  ((actionLeft (C.cat.obj j) ((D.map φ.base).toFunctor.obj M)).mapIso
    (asIso (s.obj.map φ))).symm ≪≫ lineator (C.actMap φ) M (s.obj.obj i)

theorem CrystalOfCategories.sectionNat_eq {i j : Grothendieck Y} (φ : i ⟶ j) (M : D.obj i.base) :
    let _ := C.act j
    (D.map φ.base).toFunctor.obj M ⊴ₗ s.obj.map φ ≫ (C.sectionNat s φ M).hom =
      (lineator (C.actMap φ) M (s.obj.obj i)).hom := by
  let _ := C.act j
  have := s.property φ
  exact ((actionLeft (C.cat.obj j) ((D.map φ.base).toFunctor.obj M)).mapIso
    (asIso (s.obj.map φ))).hom_inv_id_assoc _

theorem CrystalOfCategories.sectionNat_naturality {i j : Grothendieck Y} (φ : i ⟶ j)
    {M N : D.obj i.base} (f : M ⟶ N) :
    let _ := C.act i
    let _ := C.act j
    (D.map φ.base).toFunctor.map f ⊵ₗ s.obj.obj j ≫ (C.sectionNat s φ N).hom =
      (C.sectionNat s φ M).hom ≫ (C.cat.map φ).toFunctor.map (f ⊵ₗ s.obj.obj i) := by
  let _ := C.act i
  let _ := C.act j
  have := s.property φ
  have h1 : (D.map φ.base).toFunctor.map f ⊵ₗ (C.cat.map φ).toFunctor.obj (s.obj.obj i) ≫
      (lineator (C.actMap φ) N (s.obj.obj i)).hom =
    (lineator (C.actMap φ) M (s.obj.obj i)).hom ≫
      (C.cat.map φ).toFunctor.map (f ⊵ₗ s.obj.obj i) :=
    lineator_naturality_left (C.actMap φ) f _
  change (D.map φ.base).toFunctor.map f ⊵ₗ s.obj.obj j ≫ (C.sectionNat s φ N).hom =
    (C.sectionNat s φ M).hom ≫ (C.cat.map φ).toFunctor.map (f ⊵ₗ s.obj.obj i)
  rw [← cancel_epi ((D.map φ.base).toFunctor.obj M ⊴ₗ s.obj.map φ), ← Category.assoc,
    action_exchange, Category.assoc, C.sectionNat_eq, h1, ← C.sectionNat_eq s φ M,
    Category.assoc]

theorem CrystalOfCategories.sectionNat_comp {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k)
    (M : D.obj i.base) :
    (C.sectionNat s (φ ≫ ψ) M).hom = eqToHom (by
        rw [Grothendieck.comp_base, D.map_comp]; rfl) ≫
      (C.sectionNat s ψ ((D.map φ.base).toFunctor.obj M)).hom ≫
        (C.cat.map ψ).toFunctor.map (C.sectionNat s φ M).hom ≫ eqToHom (by
          rw [C.cat.map_comp]; rfl) := by
  let _ := C.act i
  let _ := C.act j
  let _ := C.act k
  have := s.property (φ ≫ ψ)
  have key {X X' : D.obj k.base} (h : X = X') {c c' : C.cat.obj k} (g : c ⟶ c') {Z : C.cat.obj k}
      (r : X' ⊙ₗ c' ⟶ Z) : X ⊴ₗ g ≫ eqToHom (by rw [h]) ≫ r =
        eqToHom (by rw [h]) ≫ X' ⊴ₗ g ≫ r := by
    subst h; simp only [eqToHom_refl, Category.id_comp]
  have key' (X : D.obj k.base) {c c' : C.cat.obj k} (h : c = c') :
      X ⊴ₗ eqToHom h = eqToHom (by rw [h]) := by
    subst h; simp only [eqToHom_refl, actionHomRight_id]
  have hM : (D.map (φ ≫ ψ).base).toFunctor.obj M =
      (D.map ψ.base).toFunctor.obj ((D.map φ.base).toFunctor.obj M) := by
    rw [Grothendieck.comp_base, D.map_comp]; rfl
  have h1 : (D.map ψ.base).toFunctor.obj ((D.map φ.base).toFunctor.obj M) ⊴ₗ
      (C.cat.map ψ).toFunctor.map (s.obj.map φ) ≫
        (lineator (C.actMap ψ) ((D.map φ.base).toFunctor.obj M) (s.obj.obj j)).hom =
    (lineator (C.actMap ψ) ((D.map φ.base).toFunctor.obj M) _).hom ≫
      (C.cat.map ψ).toFunctor.map ((D.map φ.base).toFunctor.obj M ⊴ₗ s.obj.map φ) :=
    lineator_naturality_right (C.actMap ψ) _ _
  have h2 := C.sectionNat_eq s ψ ((D.map φ.base).toFunctor.obj M)
  have h3 := congrArg (C.cat.map ψ).toFunctor.map (C.sectionNat_eq s φ M)
  rw [Functor.map_comp] at h3
  rw [← cancel_epi ((D.map (φ ≫ ψ).base).toFunctor.obj M ⊴ₗ s.obj.map (φ ≫ ψ)),
    C.sectionNat_eq, C.actMap_comp, key hM, s.obj.map_comp, actionHomRight_comp,
    actionHomRight_comp, Category.assoc, Category.assoc, reassoc_of% h2, reassoc_of% h1,
    reassoc_of% h3, key']
  simp only [eqToHom_trans_assoc]

theorem CrystalOfCategories.sectionNat_tensor {i j : Grothendieck Y} (φ : i ⟶ j)
    (M N : D.obj i.base) :
    let _ := C.act i
    let _ := C.act j
    (D.map φ.base).toFunctor.obj M ⊴ₗ (C.sectionNat s φ N).hom ≫
        (lineator (C.actMap φ) M (N ⊙ₗ s.obj.obj i)).hom ≫
          (C.cat.map φ).toFunctor.map (αₗ M N (s.obj.obj i)).inv =
      ((αₗ ((D.map φ.base).toFunctor.obj M) ((D.map φ.base).toFunctor.obj N) (s.obj.obj j)).inv ≫
        μ (D.map φ.base).toFunctor M N ⊵ₗ s.obj.obj j) ≫ (C.sectionNat s φ (M ⊗ N)).hom := by
  let _ := C.act i
  let _ := C.act j
  have := s.property φ
  have h1 : μ (D.map φ.base).toFunctor M N ⊵ₗ (C.cat.map φ).toFunctor.obj (s.obj.obj i) ≫
      (lineator (C.actMap φ) (M ⊗ N) (s.obj.obj i)).hom ≫
        (C.cat.map φ).toFunctor.map (αₗ M N (s.obj.obj i)).hom =
    (αₗ ((D.map φ.base).toFunctor.obj M) ((D.map φ.base).toFunctor.obj N) _).hom ≫
      (D.map φ.base).toFunctor.obj M ⊴ₗ (lineator (C.actMap φ) N (s.obj.obj i)).hom ≫
        (lineator (C.actMap φ) M (N ⊙ₗ s.obj.obj i)).hom := (C.isLinear φ).assoc M N (s.obj.obj i)
  have h2 := C.sectionNat_eq s φ (M ⊗ N)
  have h3 := congrArg ((D.map φ.base).toFunctor.obj M ⊴ₗ ·) (C.sectionNat_eq s φ N)
  have h4 : (D.map φ.base).toFunctor.obj M ⊴ₗ (D.map φ.base).toFunctor.obj N ⊴ₗ s.obj.map φ ≫
      (αₗ _ _ (s.obj.obj j)).inv = (αₗ _ _ _).inv ≫
        ((D.map φ.base).toFunctor.obj M ⊗ (D.map φ.base).toFunctor.obj N) ⊴ₗ s.obj.map φ := by
    rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
  rw [actionHomRight_comp] at h3
  change (D.map φ.base).toFunctor.obj M ⊴ₗ (C.sectionNat s φ N).hom ≫
        (lineator (C.actMap φ) M (N ⊙ₗ s.obj.obj i)).hom ≫
          (C.cat.map φ).toFunctor.map (αₗ M N (s.obj.obj i)).inv =
      ((αₗ ((D.map φ.base).toFunctor.obj M) ((D.map φ.base).toFunctor.obj N) (s.obj.obj j)).inv ≫
        μ (D.map φ.base).toFunctor M N ⊵ₗ s.obj.obj j) ≫ (C.sectionNat s φ (M ⊗ N)).hom
  rw [← cancel_epi ((D.map φ.base).toFunctor.obj M ⊴ₗ (D.map φ.base).toFunctor.obj N ⊴ₗ
      s.obj.map φ), reassoc_of% h3, Category.assoc, reassoc_of% h4, action_exchange_assoc, h2,
    ← cancel_mono ((C.cat.map φ).toFunctor.map (αₗ M N (s.obj.obj i)).hom), Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, h1, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

variable [IsCocompletePresheaf D]

/-- For a section `c` of the crystal `C` with invertible maps, `M ↦ M · c_{S,y}` is a functor of
crystals `D_Y → C`. -/
def CrystalOfCategories.ofSection : CrystalOfCategories.unit D Y ⟶ C where
  app i :=
    let _ := C.act i
    actionRight (C := D.obj i.base) (s.obj.obj i)
  appAct i := freeLineator (C.act i) (s.obj.obj i)
  nat {i j} φ :=
    let _ := C.act i
    let _ := C.act j
    NatIso.ofComponents (C.sectionNat s φ) (C.sectionNat_naturality s φ)
  isLinear i := isLinear_freeLineator (C.act i) (C.isCocomplete i) (s.obj.obj i)
  nat_comp φ ψ M := C.sectionNat_comp s φ ψ M
  isLinearMap φ M N := C.sectionNat_tensor s φ M N

/-- Every section `c` of `C` with invertible maps is the image of the unit under a functor of
crystals `D_Y → C`. -/
theorem CrystalOfCategories.exists_hom_unit :
    ∃ Φ : CrystalOfCategories.unit D Y ⟶ C, ∀ i : Grothendieck Y,
      Nonempty ((Φ.app i).obj (𝟙_ (D.obj i.base)) ≅ s.obj.obj i) :=
  ⟨C.ofSection s, fun i => let _ := C.act i; ⟨λₗ (s.obj.obj i)⟩⟩

end Section

section LaxSections

variable {𝒜 : Type u} [Category.{v} 𝒜]

/-- `(𝟙 Y)^!` is the identity on the components of a lax global section ... -/
theorem LaxGlobalSections.pullback_id_obj {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
    (F : Grothendieck Y ⥤ Cat.{v₂, u₂}) (s : LaxGlobalSections F) (i : Grothendieck Y) :
    ((LaxGlobalSections.pullback (𝟙 Y) F).obj s).obj.obj i = s.obj.obj i :=
  rfl

/-- ... and on its transition maps. -/
theorem LaxGlobalSections.pullback_id_map {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
    (F : Grothendieck Y ⥤ Cat.{v₂, u₂}) (s : LaxGlobalSections F) {i j : Grothendieck Y}
    (φ : i ⟶ j) : HEq (((LaxGlobalSections.pullback (𝟙 Y) F).obj s).obj.map φ) (s.obj.map φ) :=
  s.obj.map_heq (grothendieckMap_id_map φ)

/-- `(f ≫ g)^!` and `f^! ∘ g^!` agree on the components of a lax global section ... -/
theorem LaxGlobalSections.pullback_comp_obj {Y₁ Y₂ Y₃ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (f : Y₁ ⟶ Y₂)
    (g : Y₂ ⟶ Y₃) (F : Grothendieck Y₃ ⥤ Cat.{v₂, u₂}) (s : LaxGlobalSections F)
    (i : Grothendieck Y₁) :
    ((LaxGlobalSections.pullback (f ≫ g) F).obj s).obj.obj i =
      ((LaxGlobalSections.pullback f (Grothendieck.map g ⋙ F)).obj
        ((LaxGlobalSections.pullback g F).obj s)).obj.obj i :=
  rfl

/-- ... and on its transition maps. -/
theorem LaxGlobalSections.pullback_comp_map {Y₁ Y₂ Y₃ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (f : Y₁ ⟶ Y₂)
    (g : Y₂ ⟶ Y₃) (F : Grothendieck Y₃ ⥤ Cat.{v₂, u₂}) (s : LaxGlobalSections F)
    {i j : Grothendieck Y₁} (φ : i ⟶ j) :
    HEq (((LaxGlobalSections.pullback (f ≫ g) F).obj s).obj.map φ)
      (((LaxGlobalSections.pullback f (Grothendieck.map g ⋙ F)).obj
        ((LaxGlobalSections.pullback g F).obj s)).obj.map φ) :=
  s.obj.map_heq (grothendieckMap_comp_map f g φ)

/-- A discrete category has at most one arrow between two objects. -/
theorem discrete_hom_ext {T : Type*} {a b : Discrete T} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim _ _

/-- Every arrow of a discrete category is invertible. -/
theorem isIso_of_discrete {T : Type*} {a b : Discrete T} (f : a ⟶ b) : IsIso f :=
  ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom f).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- If `S` represents the prestack in sets `Y`, its universal point is initial in `∫Y`. -/
def representableInitial {Y : 𝒜ᵒᵖ ⥤ Type w} {S : 𝒜} (h : Y.RepresentableBy S) :
    Limits.IsInitial (⟨op S, ⟨h.homEquiv (𝟙 S)⟩⟩ : Grothendieck (Y ⋙ typeToCat)) :=
  Limits.IsInitial.ofUniqueHom
    (fun j => ⟨(h.homEquiv.symm j.fiber.as).op, Discrete.eqToHom (by
      change Y.map (h.homEquiv.symm j.fiber.as).op _ = j.fiber.as
      rw [← h.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply])⟩)
    fun j ψ => Grothendieck.ext _ _
      (Quiver.Hom.unop_inj (h.homEquiv.injective (by
        have e : Y.map ψ.base.unop.op (h.homEquiv (𝟙 S)) = j.fiber.as := Discrete.eq_of_hom ψ.fiber
        rw [← h.homEquiv_comp, Category.comp_id] at e
        exact e.trans (h.homEquiv.apply_symm_apply _).symm)))
      (discrete_hom_ext (T := Y.obj j.base) _ _)

/-- For the prestack `Y` represented by `S`, with universal point `y`, `Γ_lax(Y, C) ≃ C(S, y)`. -/
theorem laxSections_representable {Y : 𝒜ᵒᵖ ⥤ Type w} {S : 𝒜} (h : Y.RepresentableBy S)
    (F : Grothendieck (Y ⋙ typeToCat) ⥤ Cat.{v₂, u₂}) :
    Nonempty (LaxGlobalSections F ≌ F.obj ⟨op S, ⟨h.homEquiv (𝟙 S)⟩⟩) := by
  have := LaxSection.evalInitial_isEquivalence (representableInitial h) (laxSections F)
    (fun s j => s.property _ (isIso_of_discrete (T := Y.obj j.base) _))
    fun c _ _ φ _ => by dsimp only [LaxSection.ofInitial]; infer_instance
  exact ⟨(LaxSection.evalInitial (laxSections F) _).asEquivalence⟩

/-- A prestack on `Bool` with a single point over each affine. -/
abbrev ptOverBool : Boolᵒᵖ ⥤ Cat := (Functor.const _).obj (Cat.of (Discrete PUnit))

/-- The constant crystal `Bool` (as a poset category) over `∫ ptOverBool`. -/
abbrev boolOverPt : Grothendieck ptOverBool ⥤ Cat := (Functor.const _).obj (Cat.of Bool)

lemma bnot_le_bnot {a b : Bool} (h : b ≤ a) : (!a) ≤ !b := by
  revert h; cases a <;> cases b <;> decide

/-- A section whose transition along the pure pullback `(true, ∗) → (false, ∗)` is
`false ⟶ true`, not invertible. -/
def badSection : LaxSection boolOverPt where
  obj j := !j.base.unop
  map {j j'} φ :=
    (homOfLE (bnot_le_bnot φ.base.unop.le) : ((!j.base.unop : Bool) ⟶ !j'.base.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pure pullback `(true, ∗) ⟶ (false, ∗)` in `∫ ptOverBool`. -/
def purePullback : (⟨op true, ⟨⟨⟩⟩⟩ : Grothendieck ptOverBool) ⟶ ⟨op false, ⟨⟨⟩⟩⟩ where
  base := (homOfLE (by decide : false ≤ true)).op
  fiber := 𝟙 _

lemma not_isIso_false_true (f : (false : Bool) ⟶ true) : ¬ IsIso f := by
  intro h
  exact absurd (inv f).le (by decide)

/-- Non-instance: a section that is not invertible along a pure pullback is not in `Γ_lax`. -/
theorem badSection_not_lax : ¬ laxSections boolOverPt badSection := by
  intro h
  exact not_isIso_false_true _
    (h purePullback ⟨⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩⟩)

/-- The prestack on a point whose category of points is the poset `Bool`. -/
abbrev boolOverUnit : (Discrete PUnit)ᵒᵖ ⥤ Cat := (Functor.const _).obj (Cat.of Bool)

/-- The constant crystal `Bool` over `∫ boolOverUnit`. -/
abbrev boolOverBool : Grothendieck boolOverUnit ⥤ Cat := (Functor.const _).obj (Cat.of Bool)

/-- The tautological section `(S, y) ↦ y`: lax along the arrow `false ⟶ true` of `Y(S)`. -/
def tautSection : LaxSection boolOverBool where
  obj j := j.fiber
  map φ := φ.fiber
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The arrow `false ⟶ true` of `Y(pt)`, an arrow of `∫ boolOverUnit` with identity base. -/
def fiberArrow : (⟨op ⟨⟨⟩⟩, false⟩ : Grothendieck boolOverUnit) ⟶ ⟨op ⟨⟨⟩⟩, true⟩ :=
  ⟨𝟙 _, (homOfLE (by decide : false ≤ true) : (false : Bool) ⟶ true)⟩

/-- The tautological section is lax (invertible along pure pullbacks) ... -/
theorem tautSection_lax : laxSections boolOverBool tautSection := by
  intro _ _ φ hφ
  exact hφ

/-- ... but not strict: `Γ_lax ≠ Γ_strict` when `Y(S)` is not a groupoid. -/
theorem tautSection_not_strict : ¬ LaxSection.isStrict boolOverBool tautSection := by
  intro h
  exact not_isIso_false_true _ (h fiberArrow)

end LaxSections

section DMod

variable {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂})

/-- The point prestack `S ↦ pt`. -/
abbrev ptPrestack : 𝒜ᵒᵖ ⥤ Cat.{u₁, u₁} := (Functor.const _).obj (Cat.of (Discrete PUnit))

/-- `(T, ∗)` is initial in `∫ pt` for `T` terminal among the test affines. -/
def ptInitial {T : 𝒜} (hT : Limits.IsTerminal T) :
    Limits.IsInitial (⟨op T, ⟨⟨⟩⟩⟩ : Grothendieck (ptPrestack (𝒜 := 𝒜) : 𝒜ᵒᵖ ⥤ Cat.{u₁, u₁})) :=
  Limits.IsInitial.ofUniqueHom (fun j => ⟨(hT.from j.base.unop).op, Discrete.eqToHom rfl⟩)
    fun _ _ => Grothendieck.ext _ _ (Quiver.Hom.unop_inj (hT.hom_ext _ _))
      (discrete_hom_ext (T := PUnit) _ _)

/-- For an affine `S`, `D-mod` of the prestack that `S` represents is the given `D-mod(S)`. -/
theorem dmod_representable {Y : 𝒜ᵒᵖ ⥤ Type w} {S : 𝒜} (h : Y.RepresentableBy S) :
    Nonempty (DMod D (Y ⋙ typeToCat) ≌ D.obj (op S)) :=
  laxSections_representable h (Grothendieck.forget (Y ⋙ typeToCat) ⋙ D)

/-- `D-mod(pt) ≃ D-mod(Spec k)`, `Spec k = T` terminal; evaluation at `(T, ∗)` is an equivalence. -/
theorem dmod_pt {T : 𝒜} (hT : Limits.IsTerminal T) :
    Nonempty (DMod D (ptPrestack (𝒜 := 𝒜) : 𝒜ᵒᵖ ⥤ Cat.{u₁, u₁}) ≌ D.obj (op T)) := by
  let F := Grothendieck.forget (ptPrestack (𝒜 := 𝒜) : 𝒜ᵒᵖ ⥤ Cat.{u₁, u₁}) ⋙ D
  have := LaxSection.evalInitial_isEquivalence (F := F) (ptInitial hT) (laxSections F)
    (fun s _ => s.property _ (isIso_of_discrete (T := PUnit) _))
    fun c _ _ _ _ => by dsimp only [LaxSection.ofInitial]; infer_instance
  exact ⟨(LaxSection.evalInitial (laxSections F) ⟨op T, ⟨⟨⟩⟩⟩).asEquivalence⟩

/-- If every arrow of every `Y(S)` is invertible (`Y` is a prestack in groupoids), all the maps of
an object of `D-mod(Y)` are isomorphisms: `D-mod(Y)` is the limit of the `D-mod(S)`. -/
theorem dmod_isStrict_of_isIso {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
    (h : ∀ ⦃S : 𝒜ᵒᵖ⦄ ⦃y₁ y₂ : Y.obj S⦄ (α : y₁ ⟶ y₂), IsIso α) (s : DMod D Y) :
    LaxSection.isStrict (Grothendieck.forget Y ⋙ D) s.obj :=
  fun _ _ φ => s.property φ (h φ.fiber)

/-- Degenerate case: `D-mod(∅) = 0` has exactly one object. -/
theorem dmod_subsingleton_of_isEmpty {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (h : ∀ S, IsEmpty (Y.obj S)) :
    Subsingleton (DMod D Y) ∧ Nonempty (DMod D Y) := by
  have : IsEmpty (Grothendieck Y) := ⟨fun i => (h i.base).false i.fiber⟩
  exact ⟨⟨fun s s' => ObjectProperty.FullSubcategory.ext <| LaxSection.ext_of_heq
      (funext fun i => isEmptyElim i) fun i => isEmptyElim i⟩,
    ⟨⟨⟨fun i => isEmptyElim i, fun {i} => isEmptyElim i, fun i => isEmptyElim i,
      fun {i} => isEmptyElim i⟩, fun {i} => isEmptyElim i⟩⟩⟩

/-- `D-mod` with `D-mod(pt) = Bool` (a poset category) on the poset-valued prestack `boolOverUnit`.
-/
abbrev constBool : (Discrete PUnit)ᵒᵖ ⥤ Cat := (Functor.const _).obj (Cat.of Bool)

/-- The map `F_{S,y₁} → F_{S,y₂}` of an object of `D-mod(Y)` along an arrow `y₁ → y₂` of `Y(S)`
need not be invertible: for `D-mod(pt) = Bool` and `Y(pt) = [false ≤ true]`, the family `y ↦ y` is
an object of `D-mod(Y)`. -/
theorem exists_dmod_not_isIso :
    ∃ s : DMod constBool boolOverUnit, ¬ IsIso (s.obj.map fiberArrow) :=
  ⟨⟨tautSection, tautSection_lax⟩, not_isIso_false_true _⟩

end DMod

section Fiber

variable {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}) {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal] {𝒱 : Type*} [Category 𝒱]

/-- `(𝟙 Y)^!` is faithful on lax global sections. -/
theorem laxPullback_id_faithful (F : Grothendieck Y ⥤ Cat.{v₂, u₂}) :
    (LaxGlobalSections.pullback (𝟙 Y) F).Faithful :=
  ⟨fun {_ _} τ₁ τ₂ h => by
    apply ObjectProperty.hom_ext
    apply LaxSection.Hom.ext
    funext i
    exact congrArg (fun τ => τ.hom.app i) h⟩

/-- `(𝟙 Y)^!` is full on lax global sections. -/
theorem laxPullback_id_full (F : Grothendieck Y ⥤ Cat.{v₂, u₂}) :
    (LaxGlobalSections.pullback (𝟙 Y) F).Full :=
  ⟨fun {s s'} g => ⟨⟨⟨fun i => g.hom.app i, fun {i j} φ => by
    have h := g.hom.naturality φ
    change s.obj.map ((Grothendieck.map (𝟙 Y)).map φ) ≫ _ =
      (F.map ((Grothendieck.map (𝟙 Y)).map φ)).toFunctor.map _ ≫
        s'.obj.map ((Grothendieck.map (𝟙 Y)).map φ) at h
    rwa [grothendieckMap_id_map] at h⟩⟩, rfl⟩⟩

/-- Degenerate case `x = 𝟙 Y`: `F_x ∘ x^! ≅ F∫`, the fibre functor at the identity recovers the
integrated functor. -/
theorem CrystalOfCategories.fiberFunctorAt_id (C : CrystalOfCategories D Y)
    [(LaxGlobalSections.pullback (𝟙 Y) C.cat).IsRightAdjoint]
    (Φ : LaxGlobalSections C.cat ⥤ 𝒱) :
    Nonempty (LaxGlobalSections.pullback (𝟙 Y) C.cat ⋙
      CrystalOfCategories.fiberFunctorAt D (𝟙 Y) C Φ ≅ Φ) := by
  have := laxPullback_id_faithful C.cat
  have := laxPullback_id_full C.cat
  exact ⟨Functor.isoWhiskerRight
    (asIso (Adjunction.ofIsRightAdjoint (LaxGlobalSections.pullback (𝟙 Y) C.cat)).counit) Φ ≪≫
      Φ.leftUnitor⟩

end Fiber

section Toy

theorem toy_gc_left : GaloisConnection (fun p : Prop => {b : Bool | b = true ∧ p})
    (fun s : Set Bool => true ∈ s) :=
  fun _ _ => ⟨fun h hp => h ⟨rfl, hp⟩, fun h b hb => by obtain ⟨rfl, hp⟩ := hb; exact h hp⟩

theorem toy_gc_right : GaloisConnection (fun s : Set Bool => true ∈ s)
    (fun p : Prop => {b : Bool | b = true → p}) :=
  fun _ _ => ⟨fun h _ hb hbt => h (hbt ▸ hb), fun h hs => h hs rfl⟩

/-- The toy restriction `s ↦ (true ∈ s)`. -/
abbrev toyRestrict : Set Bool ⥤ Prop := toy_gc_left.monotone_u.functor

/-- The toy integration `s ↦ (false ∈ s)`. -/
abbrev toyFalse : Set Bool ⥤ Prop :=
  (show Monotone fun s : Set Bool => false ∈ s from fun _ _ h hx => h hx).functor

instance : toyRestrict.IsRightAdjoint := ⟨_, ⟨toy_gc_left.adjunction⟩⟩

instance : toyRestrict.IsLeftAdjoint := ⟨_, ⟨toy_gc_right.adjunction⟩⟩

theorem toyRestrict_leftAdjoint_le (p : Prop) :
    toyRestrict.leftAdjoint.obj p ≤ ({true} : Set Bool) :=
  leOfHom (((Adjunction.ofIsRightAdjoint toyRestrict).homEquiv p {true}).symm
    (homOfLE fun _ => Set.mem_singleton true))

/-- `F_x = F∫ ∘ x_!` uses the left adjoint `x_!`: in the toy, `F_x(p) = (false ∈ x_! p)` is false
(it would be true for the right adjoint `x_*`). -/
theorem fiberFunctor_toy (p : Prop) : ¬ (fiberFunctor toyRestrict toyFalse).obj p :=
  fun h => absurd (toyRestrict_leftAdjoint_le p h) (by decide)

end Toy

/-- `F_x ≅ F∫ ∘ L` for every left adjoint `L` of `x^!`. -/
theorem fiberFunctor_iso {𝒞x 𝒞 𝒢 : Type*} [Category 𝒞x] [Category 𝒞] [Category 𝒢]
    (r : 𝒞 ⥤ 𝒞x) [r.IsRightAdjoint] (F : 𝒞 ⥤ 𝒢) (L : 𝒞x ⥤ 𝒞) (adj : L ⊣ r) :
    Nonempty (fiberFunctor r F ≅ L ⋙ F) :=
  ⟨Functor.isoWhiskerRight ((Adjunction.ofIsRightAdjoint r).leftAdjointUniq adj) F⟩

/-- Degenerate case `x = id`: the fibre functor is `F∫` itself. -/
theorem fiberFunctor_id {𝒞 𝒢 : Type*} [Category 𝒞] [Category 𝒢] (F : 𝒞 ⥤ 𝒢) :
    Nonempty (fiberFunctor (𝟭 𝒞) F ≅ F) :=
  ⟨Functor.isoWhiskerRight ((Adjunction.ofIsRightAdjoint (𝟭 𝒞)).leftAdjointUniq Adjunction.id) F
    ≪≫ F.leftUnitor⟩

end AlgebraicGeometry

namespace AlgebraicGeometry.TwoPtCrystal

open ComplementaryLemmas.ModuleAction ComplementaryLemmas.UnitalCrystal Limits

/-- `D-mod(S) = Vect_ℚ^S` on discrete test spaces `S`, with `!`-restriction. -/
abbrev vectFam : (Type)ᵒᵖ ⥤ Cat.{0, 1} := fam (ModuleCat.{0} ℚ)

/-- Vector spaces over discrete test spaces have colimits, preserved by `⊗` and by `!`-restriction.
-/
instance : IsCocompletePresheaf vectFam where
  isCocomplete S :=
    { hasColimits := hasColimits_pi (ModuleCat.{0} ℚ) S.unop
      preservesColimits_actionLeft M :=
        inferInstanceAs (PreservesColimits (tensorLeft (show S.unop → ModuleCat.{0} ℚ from M)))
      preservesColimits_actionRight M :=
        inferInstanceAs (PreservesColimits (tensorRight (show S.unop → ModuleCat.{0} ℚ from M))) }
  preservesColimits f := preservesColimits_restrictFam (ModuleCat.{0} ℚ) f.unop
  μ_comp _ _ _ _ := rfl

/-- `Ran^untl(pt ⊔ pt)`. -/
abbrev ranTwo : (Type)ᵒᵖ ⥤ Cat.{0, 0} := ran (Fin 2)

/-- The unit crystal `D_Y` on `Y = Ran^untl(pt ⊔ pt)`: `C(S, y) = Vect_ℚ^S` acting on itself by
the pointwise tensor product. -/
def unitCrystal : CrystalOfCategories vectFam ranTwo :=
  CrystalOfCategories.unit vectFam ranTwo

/-- `V ↦ V ⊗ ω_Y`, the constant family `V` as a section of `D_Y`, identity transitions. -/
def constSection (V : ModuleCat.{0} ℚ) : LaxSection unitCrystal.cat where
  obj i := show i.base.unop → ModuleCat.{0} ℚ from fun _ => V
  map _ := 𝟙 _
  map_id _ := (eqToHom_refl _ _).symm
  map_comp _ _ := by simp only; rfl

/-- The dualizing section `ω_Y` of the unit crystal `D_Y` on `Y = Ran^untl(pt ⊔ pt)`: the constant
family `ℚ` over every `(S, y)`, with identity transitions. -/
def omega : LaxSection unitCrystal.cat := constSection (ModuleCat.of ℚ ℚ)

/-- Multiplication by `2` on the dualizing section `ω_Y` of `D_Y` on `Ran^untl(pt ⊔ pt)`. -/
def omegaTwo : LaxSection.Hom omega omega where
  app i := show (fun _ : i.base.unop => ModuleCat.of ℚ ℚ) ⟶ fun _ => ModuleCat.of ℚ ℚ from
    fun _ => (2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)
  naturality _ := by
    simp only [omega, constSection]
    rfl

/-- Non-degeneracy: `ω_Y` is strict and lies in `Γ_lax(Y, D_Y)`. -/
theorem omega_isStrict : LaxSection.isStrict _ omega :=
  fun _ _ _ => inferInstanceAs (IsIso (𝟙 _))

/-- Non-degeneracy: `ω_Y` at every point `(S, y)`, `s ∈ S`, is the line `ℚ`, non-zero. -/
theorem omega_obj_nontrivial (j : Grothendieck ranTwo) (s : j.base.unop) :
    Nontrivial ((show j.base.unop → ModuleCat.{0} ℚ from omega.obj j) s) :=
  inferInstanceAs (Nontrivial ℚ)

/-- Non-degeneracy: multiplication by `2` on `ω_Y` is not the identity. -/
theorem omegaTwo_ne_id (j : Grothendieck ranTwo) (s : j.base.unop) :
    (show ∀ _ : j.base.unop, _ ⟶ _ from omegaTwo.app j) s ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun g => ModuleCat.Hom.hom g (1 : ℚ)) h
  change ModuleCat.Hom.hom ((2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)) 1 = (1 : ℚ) at this
  norm_num at this

/-- Non-degeneracy: `Ran^untl(pt ⊔ pt)(pt)` has the non-invertible arrow `{a} ⊆ {a, b}`. -/
theorem ranTwo_not_groupoid : ¬ IsIso inclusion.fiber :=
  fun h => value_single_ne_value_pair (value_eq inclusion h ())

end AlgebraicGeometry.TwoPtCrystal

namespace ComplementaryLemmas.UnitalCrystal

open AlgebraicGeometry ModuleAction TwoPtCrystal Limits

/-- A unital crystal of categories on the unital Ran space of a set `T`, for a set `G` of labels:
`C(S, y)` consists of the families of vector spaces over the pairs of a point `s ∈ S` and a
labelling of `y(s)` by `G`, and an inclusion `y ⊆ y'` acts by the restriction of labellings. -/
def crystal (T G : Type) [Nonempty G] : CrystalOfCategories vectFam (ran T) where
  cat := cat G (ModuleCat.{0} ℚ)
  act i := act G (ModuleCat.{0} ℚ) i
  actMap φ := Iso.refl _
  isCocomplete i := isCocomplete_famAct (isCocomplete_moduleCat ℚ) fun s => value i s → G
  isLinear {i j} φ := isLinear_restrictFam (X := fun s => value i s → G)
    (X' := fun s => value j s → G) φ.base.unop fun s g t => g ⟨t, value_subset φ s t.2⟩
  actMap_comp {_ _ k} φ ψ A V := by
    let W : Labelling G k → ModuleCat.{0} ℚ := fun z =>
      (A : _ → ModuleCat.{0} ℚ) (φ.base.unop (ψ.base.unop z.1)) ⊗
        (V : _ → ModuleCat.{0} ℚ) (restrict G φ (restrict G ψ z))
    change 𝟙 W = 𝟙 W ≫ 𝟙 W ≫ 𝟙 W ≫ 𝟙 W
    simp only [Category.comp_id]
  isBaseChange {i j} φ hφ := by
    have h {S S' : Type} (v : S → Set T) (v' : S' → Set T) (f : S' → S)
        (hf : ∀ s, v (f s) ⊆ v' s) (hf' : ∀ s, v (f s) = v' s) :
        ModuleAction.IsBaseChange (restrictFam (ModuleCat.{0} ℚ) f) (famAct _ fun s => v s → G)
          (famAct _ fun s => v' s → G)
          (restrictFam _ fun z => ⟨f z.1, fun t => z.2 ⟨t, hf _ t.2⟩⟩) (Iso.refl _) := by
      obtain rfl : (fun s => v (f s)) = v' := funext hf'
      exact isBaseChange_restrictFam (isCocomplete_moduleCat ℚ) f
    exact h (value i) (value j) φ.base.unop (value_subset φ) (value_eq φ hφ)

/-- The functor `C(S, y₁) → C(S, y₂)` of a crystal along an arrow `y₁ → y₂` of `Y(S)` need not be an
equivalence: on the unital Ran space of two points, with two labels, the one along `{a} ⊆ {a, b}`
contains `V ↦ (V, V)`. -/
theorem exists_not_isEquivalence :
    ∃ C : CrystalOfCategories vectFam ranTwo, ¬ (C.cat.map inclusion).toFunctor.IsEquivalence :=
  ⟨crystal _ Bool, not_isEquivalence_map Bool _ inclusion () value_single_ne_value_pair
    (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ PUnit) ⟨fun e => one_ne_zero
      (e.toLinearEquiv.injective (Subsingleton.elim _ _) : (1 : ℚ) = 0)⟩⟩

/-- The D-module of the polynomials in the variables `y(s)` on the unital Ran space of a set. -/
def polyDMod (T : Type) : DMod vectFam (ran T) :=
  ⟨{ obj := poly
     map := polyMap
     map_id := polyMap_id
     map_comp φ ψ := (polyMap_comp φ ψ).trans (Category.id_comp _).symm },
    fun _ _ φ hφ => isIso_polyMap φ hφ⟩

/-- The map `F_{S,y₁} → F_{S,y₂}` of a D-module along an arrow `y₁ → y₂` of `Y(S)` need not be
invertible: the inclusion of the polynomials in one variable into those in two is not. -/
theorem not_isIso_polyDMod : ¬ IsIso ((polyDMod (Fin 2)).obj.map inclusion) :=
  not_isIso_polyMap inclusion () value_single_ne_value_pair

end ComplementaryLemmas.UnitalCrystal

namespace ComplementaryLemmas.CrystalExamples

open AlgebraicGeometry ModuleAction

variable {𝒜 : Type u} [Category.{v} 𝒜] {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}

/-- Base change: if `D-mod(S') = D-mod(S)` for `f : S' → S`, then `C(S', f^*y) = C(S, y)`. -/
theorem isEquivalence_map_of_constVect (C : CrystalOfCategories (constVect 𝒜) Y)
    {i j : Grothendieck Y} (φ : i ⟶ j) (hφ : IsIso φ.fiber) :
    (C.cat.map φ).toFunctor.IsEquivalence :=
  IsBaseChange.isEquivalence (C.isCocomplete i) (C.isBaseChange φ hφ)

variable (Y)

/-- The constant crystal with a codiscrete category with two objects as value, on which all vector
spaces act by `f`. -/
def codiscreteCrystal (f : ULift.{1} Bool → ULift.{1} Bool) :
    CrystalOfCategories (constVect 𝒜) Y where
  cat := (Functor.const _).obj (Cat.of (Codiscrete (ULift.{1} Bool)))
  act _ := codiscreteAction f
  actMap _ := Iso.refl _
  isCocomplete _ := isCocomplete_codiscreteAction f
  isLinear _ := ⟨preservesColimits_codiscrete _, fun _ => rfl, fun _ _ _ => rfl⟩
  actMap_comp _ _ _ _ := rfl
  isBaseChange _ _ := isBaseChange_id (isCocomplete_codiscreteAction f)

/-- A functor of crystals need not commute with the actions strictly. -/
theorem nonempty_codiscreteCrystal_hom (f g : ULift.{1} Bool → ULift.{1} Bool) :
    Nonempty (codiscreteCrystal Y f ⟶ codiscreteCrystal Y g) :=
  ⟨{ app _ := 𝟭 _
     appAct _ := Codiscrete.natIso
     nat _ := Codiscrete.natIso
     isLinear _ := ⟨preservesColimits_codiscrete _, fun _ => rfl, fun _ _ _ => rfl⟩
     nat_comp _ _ _ := rfl
     isLinearMap _ _ _ := rfl }⟩

end ComplementaryLemmas.CrystalExamples

namespace AlgebraicGeometry.Prestack

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- `(pr_small, pr_big) : Ran⊆ → Ran × Ran` is the inclusion of the pairs `x₁ ⊆ x₂`. -/
theorem lift_ranSubsetSmall_ranSubsetBig :
    CartesianMonoidalCategory.lift (ranSubsetSmall p) (ranSubsetBig p) = (ranSubset p).ι := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [ranSubsetSmall, ranSubsetBig, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd]

/-- `pr_small(x₁ ⊆ x₂) ⊆ pr_big(x₁ ⊆ x₂)`. -/
theorem ranSubsetSmall_subset_ranSubsetBig (S : (AffineOver B)ᵒᵖ)
    (q : (ranSubset p).toFunctor.obj S) :
    ((ranSubsetSmall p).app S q).1 ⊆ ((ranSubsetBig p).app S q).1 :=
  q.2

/-- `pr_small ∘ diag = id_Ran`. -/
theorem ranDiag_ranSubsetSmall : ranDiag p ≫ ranSubsetSmall p = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- `pr_big ∘ diag = id_Ran`. -/
theorem ranDiag_ranSubsetBig : ranDiag p ≫ ranSubsetBig p = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- `union ∘ (pr_small, pr_big) = pr_big`. -/
theorem lift_ranSubsetSmall_ranSubsetBig_ranUnion :
    CartesianMonoidalCategory.lift (ranSubsetSmall p) (ranSubsetBig p) ≫ ranUnion p =
      ranSubsetBig p :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q =>
    Subtype.ext (Set.union_eq_right.mpr q.2))

/-- Non-instance: the reversed pair `(x₂, x₁)` of a point `x₁ ⊆ x₂` of `Ran⊆` lies in `Ran⊆` only
when `x₁ = x₂`; a strictly nested pair reversed is not in `Ran⊆`. -/
theorem swap_mem_ranSubset_iff (S : (AffineOver B)ᵒᵖ) (q : (ranSubset p).toFunctor.obj S) :
    (((ranSubsetBig p).app S q, (ranSubsetSmall p).app S q) :
        (ran p).obj S × (ran p).obj S) ∈ (ranSubset p).obj S ↔
      (ranSubsetSmall p).app S q = (ranSubsetBig p).app S q :=
  ⟨fun h => Subtype.ext (Set.Subset.antisymm q.2 h), fun h => by
    change ((ranSubsetBig p).app S q).1 ⊆ ((ranSubsetSmall p).app S q).1
    exact h ▸ subset_rfl⟩

end AlgebraicGeometry.Prestack

namespace CategoryTheory

section Agreement

variable {J : Type u₁} [Category.{v₁} J] (F : J ⥤ Cat.{v₂, u₂})

/-- A lax section of `F` as one of `F.toPseudofunctor'`. -/
def LaxSection.toPseudo : LaxSection F ⥤ Pseudofunctor.LaxSection F.toPseudofunctor' where
  obj s :=
    { obj := s.obj
      map := fun φ => s.map φ
      map_id := fun j => by
        rw [s.map_id]
        simp only [Functor.toPseudofunctor'_mapId, eqToIso.hom, Cat.Hom₂.eqToHom_toNatTrans,
          eqToHom_app]
        rfl
      map_comp := fun φ ψ => by
        rw [s.map_comp]
        simp only [Functor.toPseudofunctor'_mapComp, eqToIso.hom, Cat.Hom₂.eqToHom_toNatTrans,
          eqToHom_app]
        rfl }
  map τ := ⟨τ.app, τ.naturality⟩

/-- A lax section of `F.toPseudofunctor'` as one of `F`. -/
def LaxSection.ofPseudo : Pseudofunctor.LaxSection F.toPseudofunctor' ⥤ LaxSection F where
  obj s :=
    { obj := s.obj
      map := fun φ => s.map φ
      map_id := fun j => by
        rw [s.map_id]
        simp only [Functor.toPseudofunctor'_mapId, eqToIso.hom, Cat.Hom₂.eqToHom_toNatTrans]
        exact eqToHom_app _ _
      map_comp := fun φ ψ => by
        rw [s.map_comp]
        simp only [Functor.toPseudofunctor'_mapComp, eqToIso.hom, Cat.Hom₂.eqToHom_toNatTrans]
        exact congrArg (· ≫ _) (eqToHom_app _ _) }
  map τ := ⟨τ.app, τ.naturality⟩

/-- The two lax-section categories agree. -/
def LaxSection.pseudoEquiv : LaxSection F ≌ Pseudofunctor.LaxSection F.toPseudofunctor' :=
  Equivalence.mk (LaxSection.toPseudo F) (LaxSection.ofPseudo F)
  (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    LaxSection.Hom.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
  (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    Pseudofunctor.LaxSection.Hom.ext
      (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Lax sections of `F` are those of the library's `F.toPseudofunctor'`. -/
theorem laxSection_agree : Nonempty (LaxSection F ≌ Pseudofunctor.LaxSection F.toPseudofunctor') :=
  ⟨LaxSection.pseudoEquiv F⟩

/-- `Γ_strict` is the library's `Tot F.toPseudofunctor'`. -/
theorem strictSections_agree :
    Nonempty ((LaxSection.isStrict F).FullSubcategory ≌ Pseudofunctor.Tot F.toPseudofunctor') :=
  ⟨Equivalence.mk
    ((Pseudofunctor.LaxSection.isCartesian _).lift
      ((LaxSection.isStrict F).ι ⋙ LaxSection.toPseudo F) fun s => s.property)
    ((LaxSection.isStrict F).lift
      ((Pseudofunctor.LaxSection.isCartesian _).ι ⋙ LaxSection.ofPseudo F) fun s => s.property)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => ObjectProperty.hom_ext _ <|
      LaxSection.Hom.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => ObjectProperty.hom_ext _ <|
      Pseudofunctor.LaxSection.Hom.ext
        (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))⟩

end Agreement

end CategoryTheory

namespace AlgebraicGeometry

namespace DModPresheafLimit

/-- A discrete category has at most one arrow between two objects. -/
theorem dhom_ext {T : Type*} {a b : Discrete T} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim _ _

variable {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}) (Y : 𝒜ᵒᵖ ⥤ Type w)

/-- The point `(S, y)` of `∫ Y`. -/
abbrev pt (S : 𝒜) (y : Y.obj (op S)) : Grothendieck (Y ⋙ typeToCat) := ⟨op S, ⟨y⟩⟩

variable {Y} in
/-- The arrow `(S, y) ⟶ (T, z)` over `f : T ⟶ S` with `f^* y = z`. -/
def arr {S T : 𝒜} (f : T ⟶ S) (y : Y.obj (op S)) (z : Y.obj (op T)) (h : Y.map f.op y = z) :
    pt Y S y ⟶ pt Y T z :=
  ⟨f.op, Discrete.eqToHom h⟩

variable {D Y}

/-- The maps of an object of `D-mod(Y)`, for `Y` a prestack in sets, are invertible. -/
theorem isIso_map (s : DMod D (Y ⋙ typeToCat)) {i j : Grothendieck (Y ⋙ typeToCat)} (a : i ⟶ j) :
    IsIso (s.obj.map a) :=
  s.property a (isIso_of_discrete (T := Y.obj j.base) _)

theorem map_arr_congr (s : LaxSection (Grothendieck.forget (Y ⋙ typeToCat) ⋙ D)) {S T : 𝒜}
    {f f' : T ⟶ S} (hf : f = f') (y : Y.obj (op S)) {z z' : Y.obj (op T)} (hz : z = z')
    (h : Y.map f.op y = z) (h' : Y.map f'.op y = z') :
    s.map (arr f' y z' h') = eqToHom (by subst hf; rfl) ≫ s.map (arr f y z h) ≫
      eqToHom (by subst hz; rfl) := by
  subst hf hz
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

variable (D) in
theorem map_comp_obj {a b c : 𝒜ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (M : D.obj a) :
    (D.map (f ≫ g)).toFunctor.obj M = (D.map g).toFunctor.obj ((D.map f).toFunctor.obj M) := by
  rw [D.map_comp]; rfl

theorem mapComp'_hom_app {a b c : 𝒜ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c)
    (h : f.toLoc ≫ g.toLoc = fg.toLoc) (M : D.obj a) :
    (D.toPseudofunctor'.mapComp' f.toLoc g.toLoc fg.toLoc h).hom.toNatTrans.app M =
      eqToHom (by
        obtain rfl : f ≫ g = fg := congrArg Discrete.as h
        exact map_comp_obj D f g M) := by
  obtain rfl : f ≫ g = fg := congrArg Discrete.as h
  have e := Pseudofunctor.mapComp'_eq_mapComp D.toPseudofunctor' f.toLoc g.toLoc
  change (D.toPseudofunctor'.mapComp' f.toLoc g.toLoc (f.toLoc ≫ g.toLoc) rfl).hom.toNatTrans.app
    (show D.toPseudofunctor'.obj ⟨a⟩ from M) = _
  rw [e]
  simp only [Functor.toPseudofunctor'_mapComp, eqToIso.hom, Cat.eqToHom_app]
  rfl

theorem mapComp'_inv_app {a b c : 𝒜ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c)
    (h : f.toLoc ≫ g.toLoc = fg.toLoc) (M : D.obj a) :
    (D.toPseudofunctor'.mapComp' f.toLoc g.toLoc fg.toLoc h).inv.toNatTrans.app M =
      eqToHom (by
        obtain rfl : f ≫ g = fg := congrArg Discrete.as h
        exact (map_comp_obj D f g M).symm) := by
  obtain rfl : f ≫ g = fg := congrArg Discrete.as h
  have e := Pseudofunctor.mapComp'_eq_mapComp D.toPseudofunctor' f.toLoc g.toLoc
  change (D.toPseudofunctor'.mapComp' f.toLoc g.toLoc (f.toLoc ≫ g.toLoc) rfl).inv.toNatTrans.app
    (show D.toPseudofunctor'.obj ⟨a⟩ from M) = _
  rw [e]
  simp only [Functor.toPseudofunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
  rfl

theorem pullHom_eq {T S₁ S₂ : 𝒜} {M₁ : D.obj (op S₁)} {M₂ : D.obj (op S₂)} {f₁ : T ⟶ S₁}
    {f₂ : T ⟶ S₂}
    (φ : (D.map f₁.op).toFunctor.obj M₁ ⟶ (D.map f₂.op).toFunctor.obj M₂) {T' : 𝒜}
    (g : T' ⟶ T) (gf₁ : T' ⟶ S₁) (gf₂ : T' ⟶ S₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := D.toPseudofunctor') φ g gf₁ gf₂
      hgf₁ hgf₂ =
      eqToHom (by subst hgf₁; exact map_comp_obj D f₁.op g.op M₁) ≫
        (D.map g.op).toFunctor.map φ ≫
        eqToHom (by subst hgf₂; exact (map_comp_obj D f₂.op g.op M₂).symm) := by
  subst hgf₁ hgf₂
  exact congrArg₂ (fun a b => a ≫ _ ≫ b) (mapComp'_hom_app _ _ _ _ _)
    (mapComp'_inv_app _ _ _ _ _)

theorem map_arr_comp (s : LaxSection (Grothendieck.forget (Y ⋙ typeToCat) ⋙ D)) {S T T' : 𝒜}
    (f : T ⟶ S) (g : T' ⟶ T) (y : Y.obj (op S)) (z : Y.obj (op T)) (w : Y.obj (op T'))
    (h : Y.map f.op y = z) (h' : Y.map g.op z = w) (h'' : Y.map (g ≫ f).op y = w) :
    s.map (arr (g ≫ f) y w h'') = eqToHom (map_comp_obj D f.op g.op _) ≫
      (D.map g.op).toFunctor.map (s.map (arr f y z h)) ≫ s.map (arr g z w h') := by
  have e : arr (g ≫ f) y w h'' = arr f y z h ≫ arr g z w h' :=
    Grothendieck.ext _ _ rfl (dhom_ext (T := Y.obj (op T')) _ _)
  rw [LaxSection.map_eq_of_eq s e, s.map_comp]
  simp only [eqToHom_trans_assoc]
  rfl

variable (D Y) in
/-- The transition isomorphism `f^* s(S, y) ≅ s(T, z)` of a strict section. -/
def mapIso (s : DMod D (Y ⋙ typeToCat)) {S T : 𝒜} (f : T ⟶ S) (y : Y.obj (op S))
    (z : Y.obj (op T)) (h : Y.map f.op y = z) :
    (D.map f.op).toFunctor.obj (s.obj.obj (pt Y S y)) ≅ s.obj.obj (pt Y T z) :=
  @asIso _ _ _ _ (s.obj.map (arr f y z h)) (isIso_map s _)

set_option backward.isDefEq.respectTransparency false in
theorem pullHom_aux (s : DMod D (Y ⋙ typeToCat)) {T' T S₁ S₂ : 𝒜} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂)
    (g : T' ⟶ T) (y₁ : Y.obj (op S₁)) (y₂ : Y.obj (op S₂)) (h : Y.map f₁.op y₁ = Y.map f₂.op y₂)
    (h' : Y.map (g ≫ f₁).op y₁ = Y.map (g ≫ f₂).op y₂) :
    eqToHom (map_comp_obj D f₁.op g.op _) ≫ (D.map g.op).toFunctor.map
      ((mapIso D Y s f₁ y₁ _ rfl).hom ≫ (mapIso D Y s f₂ y₂ _ h.symm).inv) ≫
        eqToHom (map_comp_obj D f₂.op g.op _).symm =
      (mapIso D Y s (g ≫ f₁) y₁ _ rfl).hom ≫ (mapIso D Y s (g ≫ f₂) y₂ _ h'.symm).inv := by
  have hz : Y.map g.op (Y.map f₁.op y₁) = Y.map (g ≫ f₁).op y₁ := by
    rw [op_comp, Functor.map_comp_apply]
  have key := map_arr_comp s.obj f₁ g y₁ _ _ rfl hz
  have key₂ := map_arr_comp s.obj f₂ g y₂ _ _ h.symm hz
  have : IsIso (s.obj.map (arr g _ _ hz)) := isIso_map s _
  symm
  rw [Iso.comp_inv_eq]
  simp only [mapIso, asIso_hom, asIso_inv]
  rw [key, key₂]
  simp only [Functor.map_comp, Category.assoc, Functor.map_inv, IsIso.inv_hom_id_assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem homComp_aux (s : DMod D (Y ⋙ typeToCat)) {T S₁ S₂ S₃ : 𝒜} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂)
    (f₃ : T ⟶ S₃) (y₁ : Y.obj (op S₁)) (y₂ : Y.obj (op S₂)) (y₃ : Y.obj (op S₃))
    (h₁₂ : Y.map f₁.op y₁ = Y.map f₂.op y₂) (h₂₃ : Y.map f₂.op y₂ = Y.map f₃.op y₃) :
    ((mapIso D Y s f₁ y₁ _ rfl).hom ≫ (mapIso D Y s f₂ y₂ _ h₁₂.symm).inv) ≫
      ((mapIso D Y s f₂ y₂ _ rfl).hom ≫ (mapIso D Y s f₃ y₃ _ h₂₃.symm).inv) =
      (mapIso D Y s f₁ y₁ _ rfl).hom ≫ (mapIso D Y s f₃ y₃ _ (h₁₂.trans h₂₃).symm).inv := by
  have e₂ := map_arr_congr s.obj rfl y₂ h₁₂.symm rfl h₁₂.symm
  have e₃ := map_arr_congr s.obj rfl y₃ h₁₂.symm h₂₃.symm (h₁₂.trans h₂₃).symm
  have : IsIso (s.obj.map (arr f₂ y₂ _ (rfl : Y.map f₂.op y₂ = _))) := isIso_map s _
  have : IsIso (s.obj.map (arr f₃ y₃ _ h₂₃.symm)) := isIso_map s _
  simp only [mapIso, asIso_hom, asIso_inv]
  simp only [e₂, e₃, IsIso.inv_comp, inv_eqToHom, Category.assoc, eqToHom_refl, Category.id_comp,
    IsIso.inv_hom_id_assoc]

variable (D Y) in
def toLimitObj (s : DMod D (Y ⋙ typeToCat)) : D.toPseudofunctor'.PresheafLimit Y where
  obj S y := s.obj.obj (pt Y S y)
  hom _ _ _ f₁ f₂ y₁ y₂ h := (mapIso D Y s f₁ y₁ _ rfl).hom ≫ (mapIso D Y s f₂ y₂ _ h.symm).inv
  pullHom_hom T' T S₁ S₂ g f₁ f₂ gf₁ gf₂ hgf₁ hgf₂ y₁ y₂ h h' := by
    refine (pullHom_eq (D := D) _ g gf₁ gf₂ hgf₁ hgf₂).trans ?_
    subst hgf₁ hgf₂
    exact pullHom_aux s f₁ f₂ g y₁ y₂ h h'
  hom_self T S f y := (mapIso D Y s f y _ rfl).hom_inv_id
  hom_comp T S₁ S₂ S₃ f₁ f₂ f₃ y₁ y₂ y₃ h₁₂ h₂₃ := homComp_aux s f₁ f₂ f₃ y₁ y₂ y₃ h₁₂ h₂₃

set_option backward.isDefEq.respectTransparency false in
theorem toLimit_comm {s s' : DMod D (Y ⋙ typeToCat)} (τ : s ⟶ s') {T S₁ S₂ : 𝒜} (f₁ : T ⟶ S₁)
    (f₂ : T ⟶ S₂) (y₁ : Y.obj (op S₁)) (y₂ : Y.obj (op S₂))
    (h : Y.map f₁.op y₁ = Y.map f₂.op y₂) :
    (D.map f₁.op).toFunctor.map (τ.hom.app (pt Y S₁ y₁)) ≫
      ((mapIso D Y s' f₁ y₁ _ rfl).hom ≫ (mapIso D Y s' f₂ y₂ _ h.symm).inv) =
    ((mapIso D Y s f₁ y₁ _ rfl).hom ≫ (mapIso D Y s f₂ y₂ _ h.symm).inv) ≫
      (D.map f₂.op).toFunctor.map (τ.hom.app (pt Y S₂ y₂)) := by
  have n₁ : s.obj.map (arr f₁ y₁ _ rfl) ≫ τ.hom.app _ =
      (D.map f₁.op).toFunctor.map (τ.hom.app (pt Y S₁ y₁)) ≫ s'.obj.map (arr f₁ y₁ _ rfl) :=
    τ.hom.naturality _
  have n₂ : s.obj.map (arr f₂ y₂ _ h.symm) ≫ τ.hom.app _ =
      (D.map f₂.op).toFunctor.map (τ.hom.app (pt Y S₂ y₂)) ≫ s'.obj.map (arr f₂ y₂ _ h.symm) :=
    τ.hom.naturality _
  simp only [mapIso, asIso_hom, asIso_inv, Category.assoc]
  have : IsIso (s.obj.map (arr f₂ y₂ _ h.symm)) := isIso_map s _
  have : IsIso (s'.obj.map (arr f₂ y₂ _ h.symm)) := isIso_map s' _
  rw [← reassoc_of% n₁]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, ← n₂, IsIso.inv_hom_id_assoc]

variable (D Y) in
/-- `D-mod(Y) ⥤ D(Y)`. -/
def toLimit : DMod D (Y ⋙ typeToCat) ⥤ D.toPseudofunctor'.PresheafLimit Y where
  obj := toLimitObj D Y
  map τ :=
    { hom S y := τ.hom.app (pt Y S y)
      comm _ _ _ f₁ f₂ y₁ y₂ h := toLimit_comm τ f₁ f₂ y₁ y₂ h }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (D) in
theorem map_id_obj (S : 𝒜ᵒᵖ) (M : D.obj S) : (D.map (𝟙 S)).toFunctor.obj M = M := by
  rw [D.map_id]; rfl

theorem hfib {i j : Grothendieck (Y ⋙ typeToCat)} (a : i ⟶ j) :
    Y.map a.base.unop.op i.fiber.as = Y.map (𝟙 j.base.unop).op j.fiber.as := by
  rw [op_id, Functor.map_id_apply]
  exact Discrete.eq_of_hom a.fiber

variable (D Y) in
/-- The transition map of the section attached to `M : D(Y)`. -/
def ofLimitMap (M : D.toPseudofunctor'.PresheafLimit Y) {i j : Grothendieck (Y ⋙ typeToCat)}
    (a : i ⟶ j) :
    (D.map a.base).toFunctor.obj (M.obj i.base.unop i.fiber.as) ⟶ M.obj j.base.unop j.fiber.as :=
  M.hom (f₁ := a.base.unop) (f₂ := 𝟙 j.base.unop) (hfib a) ≫
    eqToHom (map_id_obj D _ (M.obj j.base.unop j.fiber.as))

set_option backward.isDefEq.respectTransparency false in
theorem ofLimitMap_id (M : D.toPseudofunctor'.PresheafLimit Y) (i : Grothendieck (Y ⋙ typeToCat)) :
    ofLimitMap D Y M (𝟙 i) = eqToHom (map_id_obj D _ _) := by
  change M.hom (𝟙 i.base.unop) (𝟙 i.base.unop) _ ≫ _ = _
  rw [M.hom_self]
  simp only [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem ofLimitMap_comp (M : D.toPseudofunctor'.PresheafLimit Y)
    {i j k : Grothendieck (Y ⋙ typeToCat)} (a : i ⟶ j) (b : j ⟶ k) :
    ofLimitMap D Y M (a ≫ b) = eqToHom (map_comp_obj D a.base b.base _) ≫
      (D.map b.base).toFunctor.map (ofLimitMap D Y M a) ≫ ofLimitMap D Y M b := by
  have hp := M.pullHom_hom b.base.unop a.base.unop (𝟙 _) (b.base.unop ≫ a.base.unop)
    b.base.unop rfl (Category.comp_id _) (hfib a)
    (by rw [op_comp, Functor.map_comp_apply, hfib a, op_id, Functor.map_id_apply])
  have hp' := (pullHom_eq (D := D) _ _ _ _ _ _).symm.trans hp
  have hc := M.hom_comp (b.base.unop ≫ a.base.unop) b.base.unop (𝟙 _)
    (by rw [op_comp, Functor.map_comp_apply, hfib a, op_id, Functor.map_id_apply])
    (hfib b)
  change M.hom (b.base.unop ≫ a.base.unop) (𝟙 _) _ ≫ _ = _
  rw [← hc, ← hp']
  simp only [ofLimitMap, Functor.map_comp, eqToHom_map, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem hom_isIso (M : D.toPseudofunctor'.PresheafLimit Y) {T S₁ S₂ : 𝒜} (f₁ : T ⟶ S₁)
    (f₂ : T ⟶ S₂) {y₁ : Y.obj (op S₁)} {y₂ : Y.obj (op S₂)}
    (h : Y.map f₁.op y₁ = Y.map f₂.op y₂) : IsIso (M.hom f₁ f₂ h) :=
  ⟨M.hom f₂ f₁ h.symm, by rw [M.hom_comp, M.hom_self], by rw [M.hom_comp, M.hom_self]⟩

variable (D Y) in
/-- `D(Y) ⥤ D-mod(Y)` on objects. -/
def ofLimitObj (M : D.toPseudofunctor'.PresheafLimit Y) : DMod D (Y ⋙ typeToCat) :=
  ⟨{ obj i := M.obj i.base.unop i.fiber.as
     map a := ofLimitMap D Y M a
     map_id i := ofLimitMap_id M i
     map_comp a b := ofLimitMap_comp M a b }, fun _ _ a _ =>
    IsIso.comp_isIso' (hom_isIso M _ _ (hfib a)) (Iso.isIso_hom (eqToIso (map_id_obj D _ _)))⟩

theorem map_id_map {S : 𝒜ᵒᵖ} (g : S ⟶ S) (e : g = 𝟙 S) {M N : D.obj S} (φ : M ⟶ N)
    (p : (D.map g).toFunctor.obj N = N) (q : (D.map g).toFunctor.obj M = M) :
    (D.map g).toFunctor.map φ ≫ eqToHom p = eqToHom q ≫ φ := by
  subst e
  rw [Functor.congr_hom (congrArg Cat.Hom.toFunctor (D.map_id S)) φ]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem ofLimit_naturality {M M' : D.toPseudofunctor'.PresheafLimit Y} (τ : M ⟶ M')
    {i j : Grothendieck (Y ⋙ typeToCat)} (a : i ⟶ j) :
    ofLimitMap D Y M a ≫ τ.hom j.base.unop j.fiber.as =
      (D.map a.base).toFunctor.map (τ.hom i.base.unop i.fiber.as) ≫ ofLimitMap D Y M' a := by
  have c : (D.map a.base).toFunctor.map (τ.hom _ _) ≫ M'.hom a.base.unop (𝟙 _) (hfib a) =
      M.hom a.base.unop (𝟙 _) (hfib a) ≫
        (D.map (𝟙 j.base.unop).op).toFunctor.map (τ.hom j.base.unop j.fiber.as) :=
    τ.comm _ _ _
  simp only [ofLimitMap, Category.assoc]
  rw [reassoc_of% c, map_id_map _ op_id]

variable (D Y) in
/-- `D(Y) ⥤ D-mod(Y)`. -/
def ofLimit : D.toPseudofunctor'.PresheafLimit Y ⥤ DMod D (Y ⋙ typeToCat) where
  obj := ofLimitObj D Y
  map τ := ⟨⟨fun i => τ.hom i.base.unop i.fiber.as, fun a => ofLimit_naturality τ a⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem unit_map (s : DMod D (Y ⋙ typeToCat)) {i j : Grothendieck (Y ⋙ typeToCat)}
    (a : i ⟶ j) : ofLimitMap D Y (toLimitObj D Y s) a = s.obj.map a := by
  have ha : Y.map a.base.unop.op i.fiber.as = j.fiber.as := Discrete.eq_of_hom a.fiber
  have h0 : Y.map (𝟙 j.base.unop).op j.fiber.as = j.fiber.as := by
    rw [op_id, Functor.map_id_apply]
  have e₀ : arr (𝟙 j.base.unop) j.fiber.as j.fiber.as h0 = 𝟙 j :=
    Grothendieck.ext _ _ rfl (dhom_ext (T := Y.obj j.base) _ _)
  have e₁ := map_arr_congr s.obj rfl i.fiber.as ha.symm ha rfl
  have e₂ := map_arr_congr s.obj rfl j.fiber.as ha.symm h0 (hfib a).symm
  have e₃ := LaxSection.map_eq_of_eq s.obj
    (Grothendieck.ext a (arr a.base.unop i.fiber.as j.fiber.as ha) rfl
      (dhom_ext (T := Y.obj j.base) _ _))
  have : IsIso (s.obj.map (arr (𝟙 j.base.unop) j.fiber.as j.fiber.as h0)) := isIso_map s _
  simp only [ofLimitMap, toLimitObj, mapIso, asIso_hom, asIso_inv]
  obtain ⟨p, e₄⟩ : ∃ p, s.obj.map (arr (𝟙 j.base.unop) j.fiber.as j.fiber.as h0) = eqToHom p :=
    ⟨_, (LaxSection.map_eq_of_eq s.obj e₀).trans
      ((congrArg (eqToHom _ ≫ ·) (s.obj.map_id j)).trans (eqToHom_trans _ _))⟩
  simp only [e₁, e₂, e₃, e₄, inv_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem counit_hom (M : D.toPseudofunctor'.PresheafLimit Y) {T S₁ S₂ : 𝒜} (f₁ : T ⟶ S₁)
    (f₂ : T ⟶ S₂) (y₁ : Y.obj (op S₁)) (y₂ : Y.obj (op S₂))
    (h : Y.map f₁.op y₁ = Y.map f₂.op y₂) :
    (toLimitObj D Y (ofLimitObj D Y M)).hom f₁ f₂ h = M.hom f₁ f₂ h := by
  have : IsIso (ofLimitMap D Y M (arr f₂ y₂ (Y.map f₁.op y₁) h.symm)) :=
    isIso_map (ofLimitObj D Y M) _
  change ofLimitMap D Y M (arr f₁ y₁ _ rfl) ≫
    inv (ofLimitMap D Y M (arr f₂ y₂ (Y.map f₁.op y₁) h.symm)) = _
  rw [IsIso.comp_inv_eq]
  change M.hom f₁ (𝟙 T) _ ≫ eqToHom _ = M.hom f₁ f₂ h ≫ M.hom f₂ (𝟙 T) _ ≫ eqToHom _
  rw [reassoc_of% (M.hom_comp f₁ f₂ (𝟙 T) h (hfib (arr f₂ y₂ (Y.map f₁.op y₁) h.symm)))]

set_option backward.isDefEq.respectTransparency false in
variable (D Y) in
/-- `D-mod(Y) ≌ D(Y)`. -/
def equivalence : DMod D (Y ⋙ typeToCat) ≌ D.toPseudofunctor'.PresheafLimit Y :=
  CategoryTheory.Equivalence.mk (toLimit D Y) (ofLimit D Y)
    (NatIso.ofComponents (fun s =>
      { hom := ⟨⟨fun _ => 𝟙 _, fun a => by
          rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
          exact (unit_map s a).symm⟩⟩
        inv := ⟨⟨fun _ => 𝟙 _, fun a => by
          rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
          exact unit_map s a⟩⟩
        hom_inv_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun _ =>
          Category.comp_id _))
        inv_hom_id := ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun _ =>
          Category.comp_id _)) })
      fun _ => ObjectProperty.hom_ext _ (LaxSection.Hom.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun M =>
      { hom := { hom _ _ := 𝟙 _
                 comm _ _ _ f₁ f₂ y₁ y₂ h := by
                  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                    Category.id_comp, Category.comp_id]
                  exact (counit_hom M f₁ f₂ y₁ y₂ h).symm }
        inv := { hom _ _ := 𝟙 _
                 comm _ _ _ f₁ f₂ y₁ y₂ h := by
                  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                    Category.id_comp, Category.comp_id]
                  exact counit_hom M f₁ f₂ y₁ y₂ h }
        hom_inv_id := Pseudofunctor.PresheafLimit.Hom.ext (funext fun _ => funext fun _ =>
          Category.comp_id _)
        inv_hom_id := Pseudofunctor.PresheafLimit.Hom.ext (funext fun _ => funext fun _ =>
          Category.comp_id _) })
      fun _ => Pseudofunctor.PresheafLimit.Hom.ext (funext fun _ => funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm))

end DModPresheafLimit

variable {𝒜 : Type u} [Category.{v} 𝒜]

/-- For a prestack `Y` in sets, `D-mod(Y)` is the limit `D(Y)` of the `D-mod(S)` over the points of
`Y`, the library's `D.toPseudofunctor'.PresheafLimit Y`. -/
theorem dmod_presheafLimit (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}) (Y : 𝒜ᵒᵖ ⥤ Type w) :
    Nonempty (DMod D (Y ⋙ typeToCat) ≌ D.toPseudofunctor'.PresheafLimit Y) :=
  ⟨DModPresheafLimit.equivalence D Y⟩

end AlgebraicGeometry

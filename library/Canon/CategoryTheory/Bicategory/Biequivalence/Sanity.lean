/-
Tests for biequivalences, pseudonatural equivalences and the pseudo-comma 2-category.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.StrongTransEquivalence
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.Order.Fin.Basic

/-!
# Tests for biequivalences and pseudonatural equivalences

A transformation is a pseudonatural equivalence exactly if it is an equivalence in the bicategory of
pseudofunctors. Constant pseudofunctors into a contractible groupoid and into the poset `0 ≤ 1` show
that components need not be identities and that not every transformation is an equivalence; they
also separate biequivalences from pseudofunctors that are only surjective on objects or only
equivalences on hom-categories. The pseudo-comma 2-category is compared with the source's pasting
law and computed in `Cat`.
-/

namespace CategoryTheory.Pseudofunctor.BiequivalenceSanity

universe w v u₁ u₂

open CategoryTheory Bicategory
open scoped StrongTrans

/-- The constant pseudofunctor at `x` on the bicategory with one object. -/
abbrev constPF {D : Type} [Category.{0} D] (x : D) :
    LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ LocallyDiscrete D :=
  ((Functor.const (Discrete PUnit.{1})).obj x).toPseudofunctor

/-- The pseudonatural transformation `constPF x ⟶ constPF y` with component `u : x ⟶ y`, for a
category `D` with at most one morphism between any two objects. -/
def thinTrans {D : Type} [Category.{0} D] [∀ x y : D, Subsingleton (x ⟶ y)] {x y : D}
    (u : x ⟶ y) : StrongTrans (constPF x) (constPF y) where
  app _ := Discrete.mk u
  naturality _ := eqToIso (Discrete.ext (Subsingleton.elim _ _))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- **A 2-functor is a pseudofunctor**: every `Cat`-enriched functor `F : C → D` is a strict
pseudofunctor of the underlying 2-categories with the same action on objects and on hom-categories.
-/
theorem twoFunctor_isPseudofunctor {C : Type u₁} [EnrichedCategory Cat.{v, w} C] {D : Type u₂}
    [EnrichedCategory Cat.{v, w} D] (F : EnrichedFunctor Cat.{v, w} C D) :
    ∃ P : StrictPseudofunctor (CatEnriched C) (CatEnriched D),
      P.obj = F.obj ∧ ∀ x y : C, P.toPrelaxFunctor.mapFunctor x y ≍ (F.map x y).toFunctor := by
  refine ⟨StrictPseudofunctor.mk''
    { obj := F.obj
      map {x y} f := (F.map x y).toFunctor.obj f
      map₂ {x y _ _} η := (F.map x y).toFunctor.map η
      map₂_id {x y} f := (F.map x y).toFunctor.map_id f
      map₂_comp {x y _ _ _} η θ := (F.map x y).toFunctor.map_comp η θ
      map_id x := Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_id x)) ⟨⟨()⟩⟩
      map_comp {x y z} f g :=
        Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_comp x y z)) (f, g)
      map₂_whisker_left {x y z} f {g g'} η := by
        apply (conj_eqToHom_iff_heq _ _ _ _).mpr
        exact (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (F.map_comp x y z))
          (X := (f, g)) (Y := (f, g')) (𝟙 f, η)).trans
          (heq_of_eq (congrArg (fun p => (eComp Cat.{v, w} (F.obj x) (F.obj y)
            (F.obj z)).toFunctor.map p) (Prod.ext ((F.map x y).toFunctor.map_id f) rfl)))
        exact Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_comp x y z)) (f, g')
      map₂_whisker_right {x y z} {f f'} η g := by
        apply (conj_eqToHom_iff_heq _ _ _ _).mpr
        exact (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (F.map_comp x y z))
          (X := (f, g)) (Y := (f', g)) (η, 𝟙 g)).trans
          (heq_of_eq (congrArg (fun p => (eComp Cat.{v, w} (F.obj x) (F.obj y)
            (F.obj z)).toFunctor.map p) (Prod.ext rfl ((F.map y z).toFunctor.map_id g))))
        exact Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_comp x y z)) (f', g) },
    rfl, fun _ _ => HEq.rfl⟩

/-- **The identity transformation of a pseudofunctor is a pseudonatural equivalence.** -/
theorem isPseudonaturalEquivalence_id {B : Type u₁} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w, v} C] (F : B ⥤ᵖ C) : (StrongTrans.id F).IsPseudonaturalEquivalence :=
  fun a => ⟨Bicategory.Equivalence.id (F.obj a), rfl⟩

/-- The component of an isomorphism of pseudonatural transformations. -/
def appIso {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C} {θ θ' : F ⟶ G}
    (i : θ ≅ θ') (X : B) : θ.app X ≅ θ'.app X where
  hom := i.hom.as.app X
  inv := i.inv.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) i.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app X) i.inv_hom_id

/-- **The pseudonatural equivalences are the equivalences of pseudofunctors**: a transformation is a
pseudonatural equivalence if and only if it belongs to an adjoint equivalence in the bicategory of
pseudofunctors. -/
theorem isPseudonaturalEquivalence_iff_exists_equivalence {B : Type*} [Bicategory B] {C : Type*}
    [Bicategory C] {F G : B ⥤ᵖ C} (θ : F ⟶ G) :
    StrongTrans.IsPseudonaturalEquivalence θ ↔ ∃ e : F ≌ G, e.hom = θ := by
  refine ⟨fun h => ?_, ?_⟩
  · choose e he using h
    obtain ⟨app, naturality, h₁, h₂, h₃⟩ := θ
    obtain rfl : app = fun X => (e X).hom := funext fun X => (he X).symm
    exact ⟨equivalenceOfApp e naturality h₁ h₂ h₃, rfl⟩
  · rintro ⟨e, rfl⟩ X
    exact ⟨.mkOfAdjointifyCounit (appIso e.unit X) (appIso e.counit X), rfl⟩

/-- **The components of a pseudonatural equivalence need not be identities**: the transformation
between the constant pseudofunctors at the two objects of a contractible groupoid is a pseudonatural
equivalence. -/
theorem isPseudonaturalEquivalence_codiscrete :
    (thinTrans (D := Codiscrete Bool) (x := ⟨false⟩) (y := ⟨true⟩)
      ()).IsPseudonaturalEquivalence := fun _ =>
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := Discrete.mk ()) (g := Discrete.mk ())
    (eqToIso (Discrete.ext (Subsingleton.elim _ _)))
    (eqToIso (Discrete.ext (Subsingleton.elim _ _))), rfl⟩

/-- **The transformation with component `0 ≤ 1` is not a pseudonatural equivalence.** -/
theorem not_isPseudonaturalEquivalence_fin :
    ¬ (thinTrans (D := Fin 2) (x := 0) (y := 1)
      (homOfLE (by decide))).IsPseudonaturalEquivalence := by
  intro h
  obtain ⟨e, -⟩ := h ⟨⟨⟨⟩⟩⟩
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom e.inv.as
  exact absurd h10 (by decide)

/-- **A biequivalence need not be surjective on objects**: the constant pseudofunctor at one of the
two objects of a contractible groupoid is a biequivalence. -/
theorem isBiequivalence_codiscrete : (constPF (D := Codiscrete Bool) ⟨false⟩).IsBiequivalence := by
  refine ⟨fun c => ⟨⟨⟨⟨⟩⟩⟩, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := Discrete.mk ())
    (g := Discrete.mk ()) (eqToIso (Discrete.ext (Subsingleton.elim _ _)))
    (eqToIso (Discrete.ext (Subsingleton.elim _ _)))⟩⟩, fun a b => ?_⟩
  have hf : (constPF (D := Codiscrete Bool) ⟨false⟩).mapFunctor a b |>.Faithful :=
    ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
  have hF : (constPF (D := Codiscrete Bool) ⟨false⟩).mapFunctor a b |>.Full :=
    ⟨fun {f g} _ => ⟨eqToHom (Discrete.ext (Subsingleton.elim f.as g.as)), Subsingleton.elim _ _⟩⟩
  have hs : (constPF (D := Codiscrete Bool) ⟨false⟩).mapFunctor a b |>.EssSurj :=
    Functor.essSurj_of_surj fun _ =>
      ⟨Discrete.mk (eqToHom (Discrete.ext (Subsingleton.elim _ _))),
        Discrete.ext (Subsingleton.elim _ _)⟩
  exact { faithful := hf, full := hF, essSurj := hs }

/-- **The constant pseudofunctor at `0` into the poset `0 ≤ 1` is not a biequivalence**, as `1` is
not equivalent to `0`. -/
theorem not_isBiequivalence_const : ¬ (constPF (D := Fin 2) 0).IsBiequivalence := by
  rintro ⟨hs, -⟩
  obtain ⟨b, ⟨e⟩⟩ := hs ⟨1⟩
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom e.inv.as
  exact absurd h10 (by decide)

/-- **The discrete category on `0`, `1` is not biequivalent to the poset `0 ≤ 1`**: the
pseudofunctor that is the identity on objects is surjective on objects and fully faithful on
2-cells, but it misses the 1-cell `0 ≤ 1`. -/
theorem not_isBiequivalence_discrete :
    ¬ (Discrete.functor (fun i : Fin 2 => i)).toPseudofunctor.IsBiequivalence := by
  rintro ⟨-, hl⟩
  have := (hl ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).essSurj
  obtain ⟨f, -⟩ := Functor.EssSurj.mem_essImage
    ((Discrete.functor (fun i : Fin 2 => i)).toPseudofunctor.mapFunctor ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)
    (show (LocallyDiscrete.mk (0 : Fin 2)) ⟶ LocallyDiscrete.mk 1 from
      Discrete.mk (homOfLE (by decide)))
  exact absurd (Discrete.eq_of_hom f.as) (by decide)

/-- **The 1-cell of an object of the pseudo-comma 2-category is an equivalence**: for the identity
of the poset `0 ≤ 1`, no object lies over `(0, 1)`. -/
theorem pseudoComma_no_object_over_zero_one :
    ¬ ∃ X : (𝟭 (Fin 2)).toPseudofunctor.PseudoComma, X.left = ⟨0⟩ ∧ X.right = ⟨1⟩ := by
  rintro ⟨X, hl, hr⟩
  obtain ⟨e, -⟩ := X.isEquivalence
  rw [hl, hr] at e
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom e.inv.as
  exact absurd h10 (by decide)

/-- A 2-cell `(γ, δ)` from a 1-cell of the pseudo-comma 2-category to itself with `γ` an identity
has `a ◁ δ` an identity. -/
theorem PseudoComma.whiskerLeft_right_eq_id {B : Type u₁} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w, v} C] {F : B ⥤ᵖ C} {X Y : F.PseudoComma} {f : X ⟶ Y} (η : f ⟶ f)
    (h : η.left = 𝟙 f.left) : X.hom ◁ η.right = 𝟙 _ := by
  have hw := η.w
  rw [h, PrelaxFunctor.map₂_id, id_whiskerRight, Category.comp_id] at hw
  simpa using hw =≫ f.iso.inv

/-- **For every object `(x, x', a)` of the pseudo-comma 2-category, `Fx` and `x'` are equivalent.**
-/
theorem PseudoComma.nonempty_equivalence {B : Type u₁} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w, v} C] {F : B ⥤ᵖ C} :
    ∀ X : F.PseudoComma, Nonempty (Bicategory.Equivalence (F.obj X.left) X.right) :=
  fun X => X.isEquivalence.elim fun e _ => ⟨e⟩

/-- **The 2-cell of the identity 1-cell** of `(x, x', a)` for the identity pseudofunctor is `a ≫ 𝟙 ≅
a ≅ 𝟙 ≫ a`, the two unitors. -/
theorem PseudoComma.id_iso_hom_of_id {B : Type u₁} [Bicategory.{w, v} B]
    (X : (Pseudofunctor.id B).PseudoComma) :
    (𝟙 X : X ⟶ X).iso.hom = (ρ_ X.hom).hom ≫ (λ_ X.hom).inv := by
  simp only [PseudoComma.id_iso_hom, Pseudofunctor.id_mapId, Iso.refl_inv]
  erw [id_whiskerRight, Category.comp_id]
  rfl

/-- **The 2-cell of a composite 1-cell** for the identity pseudofunctor is the pasting of the two
2-cells along associators. -/
theorem PseudoComma.comp_iso_hom_of_id {B : Type u₁} [Bicategory.{w, v} B]
    {X Y Z : (Pseudofunctor.id B).PseudoComma} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).iso.hom = (α_ _ _ _).inv ≫ f.iso.hom ▷ g.right ≫ (α_ _ _ _).hom ≫
      (Pseudofunctor.id B).map f.left ◁ g.iso.hom ≫ (α_ _ _ _).inv := by
  simp only [PseudoComma.comp_iso_hom, Pseudofunctor.id_mapComp, Iso.refl_inv]
  erw [id_whiskerRight, Category.comp_id]
  rfl

/-- An equivalence of categories as an equivalence in the bicategory `Cat`. -/
def catEquivalence {C D : Type} [Category.{0} C] [Category.{0} D] (E : C ≌ D) :
    Bicategory.Equivalence (Cat.of C) (Cat.of D) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := E.functor.toCatHom)
    (g := E.inverse.toCatHom) (Cat.Hom.isoMk E.unitIso) (Cat.Hom.isoMk E.counitIso)

/-- The order-reversing isomorphism `Fin 2 ≌ (Fin 2)ᵒᵈ`, `i ↦ 1 - i`. -/
abbrev revEquiv : Fin 2 ≌ (Fin 2)ᵒᵈ := (Fin.revOrderIso (n := 2)).symm.equivalence

/-- The object `(Fin 2, (Fin 2)ᵒᵈ, rev)` of the pseudo-comma 2-category of the identity of `Cat`;
`rev` is an equivalence that is not an identity. -/
def revObj : (Pseudofunctor.id Cat.{0, 0}).PseudoComma where
  left := Cat.of (Fin 2)
  right := Cat.of (Fin 2)ᵒᵈ
  hom := revEquiv.functor.toCatHom
  isEquivalence := ⟨catEquivalence revEquiv, rfl⟩

/-- The 1-cell `(const i, const (rev i), α)` from `revObj` to itself, with `α` the canonical
invertible 2-cell `rev ≫ const (rev i) ≅ const i ≫ rev`. -/
def constHom (i : Fin 2) : PseudoComma.Hom revObj revObj where
  left := ((Functor.const (Fin 2)).obj i).toCatHom
  right := ((Functor.const (Fin 2)ᵒᵈ).obj (OrderDual.toDual i.rev)).toCatHom
  iso := Cat.Hom.isoMk (Iso.refl _)

/-- The 1-cell `(const 1, const 0, α)` from `revObj` to itself. -/
def constOneHom : PseudoComma.Hom revObj revObj := constHom 1

/-- The 2-cell `(0 ≤ 1, rev 0 ≤ rev 1)` from `constHom 0` to `constHom 1`. -/
def constHom₂ : PseudoComma.Hom₂ (constHom 0) (constHom 1) where
  left := NatTrans.toCatHom₂ { app := fun _ => homOfLE (show (0 : Fin 2) ≤ 1 by decide) }
  right := NatTrans.toCatHom₂
    { app := fun _ => homOfLE (show OrderDual.toDual (Fin.rev (0 : Fin 2)) ≤
        OrderDual.toDual (Fin.rev 1) from OrderDual.toDual_le_toDual.mpr (by decide)) }
  w := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- **There are 2-cells between different 1-cells**: `constHom 0` and `constHom 1` are distinct. -/
theorem constHom_zero_ne_one : constHom 0 ≠ constHom 1 := by
  intro h
  have h01 : (0 : Fin 2) = 1 :=
    congrArg (fun f : PseudoComma.Hom revObj revObj => f.left.toFunctor.obj (0 : Fin 2)) h
  exact absurd h01 (by decide)

/-- **Every transformation between the constant pseudofunctors at the two objects of a contractible
groupoid is a pseudonatural equivalence.** Its components join distinct objects. -/
theorem isPseudonaturalEquivalence_codiscrete_all :
    ∀ φ : StrongTrans
      ((Functor.const (Discrete PUnit.{1})).obj (⟨false⟩ : Codiscrete Bool)).toPseudofunctor
      ((Functor.const (Discrete PUnit.{1})).obj (⟨true⟩ : Codiscrete Bool)).toPseudofunctor,
      φ.IsPseudonaturalEquivalence := fun φ _ =>
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := φ.app _) (g := Discrete.mk ())
    (eqToIso (Discrete.ext (Subsingleton.elim _ _)))
    (eqToIso (Discrete.ext (Subsingleton.elim _ _))), rfl⟩

/-- **No transformation between the constant pseudofunctors at `0` and `1` of the poset `0 ≤ 1` is a
pseudonatural equivalence**, although one exists. -/
theorem not_isPseudonaturalEquivalence_fin_all :
    ∀ φ : StrongTrans ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).toPseudofunctor
      ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2)).toPseudofunctor,
      ¬ φ.IsPseudonaturalEquivalence := by
  intro φ h
  obtain ⟨e, -⟩ := h ⟨⟨⟨⟩⟩⟩
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom e.inv.as
  exact absurd h10 (by decide)

/-- The constant pseudofunctor at one of the two objects of a contractible groupoid is a
biequivalence (`isBiequivalence_codiscrete`, with the pseudofunctor written out). -/
theorem isBiequivalence_codiscrete_const :
    ((Functor.const (Discrete PUnit.{1})).obj
      (⟨false⟩ : Codiscrete Bool)).toPseudofunctor.IsBiequivalence :=
  isBiequivalence_codiscrete

/-- The constant pseudofunctor at `0` into the poset `0 ≤ 1` is not a biequivalence
(`not_isBiequivalence_const`, with the pseudofunctor written out); it is an equivalence on
hom-categories. -/
theorem not_isBiequivalence_const_fin :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).toPseudofunctor.IsBiequivalence :=
  not_isBiequivalence_const

/-- **The 2-cells satisfy the pasting law**: for the identity of `Cat`, a 2-cell `(𝟙, δ)` of an
identity 1-cell has `a ◁ δ` an identity. Without the law, `δ` could be any natural endomorphism. -/
theorem PseudoComma.whiskerLeft_right_eq_id_cat :
    ∀ (X : (Pseudofunctor.id Cat.{0, 0}).PseudoComma) (η : (𝟙 X : X ⟶ X) ⟶ 𝟙 X),
      η.left = 𝟙 _ → X.hom ◁ η.right = 𝟙 _ :=
  fun _ η h => PseudoComma.whiskerLeft_right_eq_id η h

/-- **The 1-cells in the orientation of the source's pasting**: triples `(f, f', α)` with `α : Ff ≫
b ≅ a ≫ f'`. -/
def PseudoComma.homEquivPrinted {B : Type u₁} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w, v} C] {F : B ⥤ᵖ C} (X Y : F.PseudoComma) :
    PseudoComma.Hom X Y ≃ (l : X.left ⟶ Y.left) × (r : X.right ⟶ Y.right) ×
      (F.map l ≫ Y.hom ≅ X.hom ≫ r) where
  toFun f := ⟨f.left, f.right, f.iso.symm⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In the source's orientation, the 2-cell of the identity 1-cell of `(x, x', a)` is the unit
constraint of `F` followed by the two unitors. -/
theorem PseudoComma.homEquivPrinted_id {B : Type u₁} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w, v} C] {F : B ⥤ᵖ C} (X : F.PseudoComma) :
    (PseudoComma.homEquivPrinted X X (𝟙 X)).2.2.hom =
      (F.mapId X.left).hom ▷ X.hom ≫ (λ_ X.hom).hom ≫ (ρ_ X.hom).inv :=
  Category.assoc _ _ _

/-- The pasting law of a pair `(γ, δ)` holds if and only if it holds in the source's orientation. -/
theorem PseudoComma.w_iff_printed {B : Type u₁} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w, v} C] {F : B ⥤ᵖ C} {X Y : F.PseudoComma} (f g : X ⟶ Y)
    (γ : f.left ⟶ g.left) (δ : f.right ⟶ g.right) :
    X.hom ◁ δ ≫ g.iso.hom = f.iso.hom ≫ F.map₂ γ ▷ Y.hom ↔
      F.map₂ γ ▷ Y.hom ≫ g.iso.inv = f.iso.inv ≫ X.hom ◁ δ := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, eq_comm]

/-- **The 2-cells are the pairs that satisfy the source's pasting law.** -/
theorem PseudoComma.exists_hom₂_iff_printed {B : Type u₁} [Bicategory.{w, v} B] {C : Type u₂}
    [Bicategory.{w, v} C] {F : B ⥤ᵖ C} {X Y : F.PseudoComma} (f g : X ⟶ Y)
    (γ : f.left ⟶ g.left) (δ : f.right ⟶ g.right) :
    (∃ η : f ⟶ g, η.left = γ ∧ η.right = δ) ↔
      F.map₂ γ ▷ Y.hom ≫ g.iso.inv = f.iso.inv ≫ X.hom ◁ δ := by
  rw [← PseudoComma.w_iff_printed]
  constructor
  · rintro ⟨η, rfl, rfl⟩
    exact η.w
  · intro h
    exact ⟨PseudoComma.Hom₂.mk γ δ h, rfl, rfl⟩

/-- **The identity pseudofunctor is a biequivalence.** -/
theorem isBiequivalence_pseudofunctor_id {B : Type u₁} [Bicategory.{w, v} B] :
    (Pseudofunctor.id B).IsBiequivalence :=
  ⟨fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩, fun a b =>
    show (𝟭 (a ⟶ b)).IsEquivalence from inferInstance⟩

/-- The 2-cell `constHom₂` satisfies the source's pasting law. -/
theorem PseudoComma.constHom₂_printed :
    (Pseudofunctor.id Cat.{0, 0}).map₂ constHom₂.left ▷ revObj.hom ≫ (constHom 1).iso.inv =
      (constHom 0).iso.inv ≫ revObj.hom ◁ constHom₂.right :=
  (PseudoComma.exists_hom₂_iff_printed (constHom 0) (constHom 1) _ _).mp ⟨constHom₂, rfl, rfl⟩

/-- The source's pasting law holds for all 2-cells of the pseudo-comma 2-category of a pseudofunctor
that is not a biequivalence. -/
theorem PseudoComma.printed_fin_const :
    ∀ (X Y : ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).toPseudofunctor.PseudoComma)
      (f g : X ⟶ Y) (η : f ⟶ g),
      ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).toPseudofunctor.map₂ η.left ▷ Y.hom ≫
        g.iso.inv = f.iso.inv ≫ X.hom ◁ η.right :=
  fun _ _ f g η => (PseudoComma.exists_hom₂_iff_printed f g η.left η.right).mp ⟨η, rfl, rfl⟩

/-- The identity-on-objects pseudofunctor from the locally discrete `Cat` to `Cat`. -/
def discToCat : LocallyDiscrete Cat.{0, 0} ⥤ᵖ Cat.{0, 0} :=
  (𝟭 Cat.{0, 0}).toPseudofunctor'

/-- **A biequivalence is full on 2-cells**: the pseudofunctor from the locally discrete `Cat` to
`Cat` that is the identity on objects and 1-cells is not a biequivalence, as the transformation
`const 0 ⟶ const 1` is not in its image. -/
theorem discToCat_not_isBiequivalence :
    ¬ CategoryTheory.Pseudofunctor.IsBiequivalence discToCat := by
  rintro ⟨-, hl⟩
  have := hl ⟨Cat.of (Fin 2)⟩ ⟨Cat.of (Fin 2)⟩
  let c : Fin 2 → (Cat.of (Fin 2) ⟶ Cat.of (Fin 2)) :=
    fun i => ((Functor.const (Fin 2)).obj i).toCatHom
  let τ : c 0 ⟶ c 1 :=
    NatTrans.toCatHom₂ { app := fun _ => homOfLE (show (0 : Fin 2) ≤ 1 by decide) }
  obtain ⟨f, -⟩ := (discToCat.mapFunctor ⟨Cat.of (Fin 2)⟩ ⟨Cat.of (Fin 2)⟩).map_surjective
    (X := Discrete.mk (c 0)) (Y := Discrete.mk (c 1)) τ
  have h01 : (0 : Fin 2) = 1 :=
    congrArg (fun g : Cat.of (Fin 2) ⟶ Cat.of (Fin 2) => g.toFunctor.obj (0 : Fin 2))
      (Discrete.eq_of_hom f)
  exact absurd h01 (by decide)

/-- **Some pseudonatural transformations are pseudonatural equivalences and some are not.** -/
theorem isPseudonaturalEquivalence_takes_both_values :
    (thinTrans (D := Codiscrete Bool) (x := ⟨false⟩) (y := ⟨true⟩)
      ()).IsPseudonaturalEquivalence ∧
      ¬ (thinTrans (D := Fin 2) (x := 0) (y := 1)
        (homOfLE (by decide))).IsPseudonaturalEquivalence :=
  ⟨isPseudonaturalEquivalence_codiscrete, not_isPseudonaturalEquivalence_fin⟩

/-- **Some pseudofunctors are biequivalences and some are not.** -/
theorem isBiequivalence_takes_both_values :
    (constPF (D := Codiscrete Bool) ⟨false⟩).IsBiequivalence ∧
      ¬ (constPF (D := Fin 2) 0).IsBiequivalence :=
  ⟨isBiequivalence_codiscrete, not_isBiequivalence_const⟩

/-- The endofunctor `X ↦ X × X` of the category of types. -/
def pairFunctor : Type ⥤ Type where
  obj X := X × X
  map f := TypeCat.ofHom fun p => (f p.1, f p.2)

/-- The natural automorphism of `X ↦ X × X` that swaps the two coordinates; it is not the identity.
-/
def swapIso : pairFunctor ≅ pairFunctor :=
  NatIso.ofComponents (fun X => Equiv.toIso (Equiv.prodComm X X)) (fun _ => rfl)

/-- The object `(Type, Type, 𝟙)` of the pseudo-comma 2-category of the identity of `Cat`. -/
def typeObj : (Pseudofunctor.id Cat.{0, 1}).PseudoComma where
  left := Cat.of Type
  right := Cat.of Type
  hom := 𝟙 _
  isEquivalence := ⟨Bicategory.Equivalence.id _, rfl⟩

/-- The 1-cell `(pair, pair, 𝟙)` from `typeObj` to itself, with `pair` the functor `X ↦ X × X`. -/
def pairHom : typeObj ⟶ typeObj where
  left := pairFunctor.toCatHom
  right := pairFunctor.toCatHom
  iso := Cat.Hom.isoMk (Iso.refl _)

/-- The invertible 2-cell `(swap, swap)` of `pairHom`. -/
def swapIsoMk : pairHom ≅ pairHom :=
  PseudoComma.isoMk (Cat.Hom.isoMk swapIso) (Cat.Hom.isoMk swapIso)
    (Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl)))

/-- **Values of `PseudoComma.isoMk` at the swap**: the 2-cell and its inverse send `(true, false)`
to `(false, true)`. -/
theorem PseudoComma.isoMk_swap_value :
    (show Bool × Bool ⟶ Bool × Bool from swapIsoMk.hom.left.toNatTrans.app Bool)
        (true, false) = (false, true) ∧
      (show Bool × Bool ⟶ Bool × Bool from swapIsoMk.inv.right.toNatTrans.app Bool)
        (true, false) = (false, true) :=
  ⟨rfl, rfl⟩

/-- **Values of the left whiskering of the swap**: it exchanges the two pairs of `((true, false),
(false, false))`. -/
theorem PseudoComma.whiskerLeft₂_pair_value :
    (show (Bool × Bool) × (Bool × Bool) ⟶ (Bool × Bool) × (Bool × Bool) from
        (PseudoComma.whiskerLeft₂ pairHom swapIsoMk.hom).left.toNatTrans.app Bool)
        ((true, false), (false, false)) = ((false, false), (true, false)) ∧
      (show (Bool × Bool) × (Bool × Bool) ⟶ (Bool × Bool) × (Bool × Bool) from
        (PseudoComma.whiskerLeft₂ pairHom swapIsoMk.hom).right.toNatTrans.app Bool)
        ((true, false), (false, false)) = ((false, false), (true, false)) :=
  ⟨rfl, rfl⟩

/-- **Values of the right whiskering of the swap**: it swaps inside each pair of `((true, false),
(false, false))`. -/
theorem PseudoComma.whiskerRight₂_pair_value :
    (show (Bool × Bool) × (Bool × Bool) ⟶ (Bool × Bool) × (Bool × Bool) from
        (PseudoComma.whiskerRight₂ swapIsoMk.hom pairHom).left.toNatTrans.app Bool)
        ((true, false), (false, false)) = ((false, true), (false, false)) ∧
      (show (Bool × Bool) × (Bool × Bool) ⟶ (Bool × Bool) × (Bool × Bool) from
        (PseudoComma.whiskerRight₂ swapIsoMk.hom pairHom).right.toNatTrans.app Bool)
        ((true, false), (false, false)) = ((false, true), (false, false)) :=
  ⟨rfl, rfl⟩

/-- **Values of the first projection**: it sends `constOneHom` to its first component `const 1`, and
the swap to the swap. -/
theorem PseudoComma.fst_values :
    ((PseudoComma.fst (Pseudofunctor.id Cat.{0, 0})).map constOneHom).toFunctor.obj (0 : Fin 2) =
        (1 : Fin 2) ∧
      (show Bool × Bool ⟶ Bool × Bool from
        ((PseudoComma.fst (Pseudofunctor.id Cat.{0, 1})).map₂ swapIsoMk.hom).toNatTrans.app
          Bool) (true, false) = (false, true) :=
  ⟨rfl, rfl⟩

/-- **Values of the second projection**: it sends `constOneHom` to its second component `const (rev
1)`, and the swap to the swap. -/
theorem PseudoComma.snd_values :
    ((PseudoComma.snd (Pseudofunctor.id Cat.{0, 0})).map constOneHom).toFunctor.obj
        (OrderDual.toDual (1 : Fin 2)) = OrderDual.toDual (0 : Fin 2) ∧
      (show Bool × Bool ⟶ Bool × Bool from
        ((PseudoComma.snd (Pseudofunctor.id Cat.{0, 1})).map₂ swapIsoMk.hom).toNatTrans.app
          Bool) (true, false) = (false, true) :=
  ⟨rfl, rfl⟩

end CategoryTheory.Pseudofunctor.BiequivalenceSanity

import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Localization.LocalizerMorphism
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Combinatorics.Quiver.Subquiver

universe v u v' u'

open CategoryTheory Localization.Construction Opposite SimplexCategory Simplicial
  MonoidalCategory

namespace CategoryTheory.MorphismProperty

section Zigzag

variable {D : Type u} [Category.{v} D] (W : MorphismProperty D)

/-- The **elementary moves** that reduce a zigzag of `(D, W)`, a path of maps of `D` and of maps
in `W` traversed backwards: a single identity step becomes the empty zigzag, and a single composite
step becomes the two steps of its factors in the same direction, backward factors in the opposite
order.  Reduced zigzags are the classes of zigzags for the congruence of categories that these
moves generate.  A step and the same step backwards are not cancelled.

See more: Dwyer–Kan, Calculating simplicial localizations, 2.1
Convention: the part defined is auxiliary to hammock localization, whose zigzags are taken reduced: the moves are written as the generating relation on paths, not yet closed under composition; `W` is any class of maps, where the source's contains the identities and is closed under composition. -/
inductive ZigzagRel : HomRel (Paths (LocQuiver W))
  | id (X : D) : ZigzagRel (ψ₁ W (𝟙 X)) (𝟙 _)
  | comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) : ZigzagRel (ψ₁ W (f ≫ g)) (ψ₁ W f ≫ ψ₁ W g)
  | invId (X : D) (hX : W (𝟙 X)) : ZigzagRel (ψ₂ W (𝟙 X) hX) (𝟙 _)
  | invComp {X Y Z : D} (w : X ⟶ Y) (w' : Y ⟶ Z) (hw : W w) (hw' : W w') (h : W (w ≫ w')) :
      ZigzagRel (ψ₂ W (w ≫ w') h) (ψ₂ W w' hw' ≫ ψ₂ W w hw)

/-- The category of reduced zigzags of `(D, W)`: the free category on `D` and `Wᵒᵖ` glued along
the objects (morphisms are reduced words). It is not the localization `W⁻¹D`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def Zigzags := CategoryTheory.Quotient (ZigzagRel W)

/-- The category structure on reduced zigzags: concatenation, then reduction.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
instance : Category W.Zigzags :=
  inferInstanceAs (Category (CategoryTheory.Quotient (ZigzagRel W)))

/-- The functor on reduced zigzags induced by a relative functor `Φ : (D, W) → (D', W')`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def _root_.CategoryTheory.LocalizerMorphism.zigzags {W : MorphismProperty D} {D' : Type u'}
    [Category.{v'} D'] {W' : MorphismProperty D'} (Φ : LocalizerMorphism W W') :
    W.Zigzags ⥤ W'.Zigzags :=
  Quotient.lift _ (Paths.lift
    { obj := fun X => (Quotient.functor (ZigzagRel W')).obj (ιPaths W' (Φ.functor.obj X.obj))
      map := fun f => Sum.elim (fun f => (Quotient.functor (ZigzagRel W')).map
          (ψ₁ W' (Φ.functor.map f)))
        (fun w => (Quotient.functor (ZigzagRel W')).map
          (ψ₂ W' (Φ.functor.map w.1) (Φ.map _ w.2))) f }) (by
    intro _ _ _ _ r
    induction r with
    | id X =>
      exact (congrArg (fun f => (Quotient.functor (ZigzagRel W')).map
        (ψ₁ W' f)) (Φ.functor.map_id X)).trans (Quotient.sound _ (.id (Φ.functor.obj X)))
    | comp f g =>
      exact (congrArg (fun f => (Quotient.functor (ZigzagRel W')).map
        (ψ₁ W' f)) (Φ.functor.map_comp f g)).trans
        ((Quotient.sound _ (.comp (Φ.functor.map f) (Φ.functor.map g))).trans
          (Functor.map_comp _ _ _))
    | invId X hX =>
      have h1 : W' (𝟙 (Φ.functor.obj X)) := by
        have h := Φ.map _ hX
        simp only [inverseImage_iff, Functor.map_id] at h
        exact h
      exact (congrArg (fun x : {f : Φ.functor.obj X ⟶ _ // W' f} =>
        (Quotient.functor (ZigzagRel W')).map (ψ₂ W' x.1 x.2))
        (Subtype.ext (Φ.functor.map_id X) : (⟨_, Φ.map _ hX⟩ : {f // W' f}) = ⟨_, h1⟩)).trans
        (Quotient.sound _ (.invId _ h1))
    | invComp w w' hw hw' h =>
      have h1 : W' (Φ.functor.map w ≫ Φ.functor.map w') := by
        have h := Φ.map _ h
        simp only [inverseImage_iff, Functor.map_comp] at h
        exact h
      exact (congrArg (fun x : {f : Φ.functor.obj _ ⟶ _ // W' f} =>
        (Quotient.functor (ZigzagRel W')).map (ψ₂ W' x.1 x.2))
        (Subtype.ext (Φ.functor.map_comp w w') :
          (⟨_, Φ.map _ h⟩ : {f // W' f}) = ⟨_, h1⟩)).trans
        ((Quotient.sound _ (.invComp (Φ.functor.map w) (Φ.functor.map w') (Φ.map _ hw)
          (Φ.map _ hw') h1)).trans (Functor.map_comp _ _ _)))

end Zigzag

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- The `W`-diagrams of shape `J` (the columns of a hammock): functors sending every map to `W`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def hammockDiagrams (J : Type) [SmallCategory J] : ObjectProperty (J ⥤ C) :=
  fun F => ∀ ⦃i j : J⦄ (f : i ⟶ j), W (F.map f)

/-- The pointwise weak equivalences between `W`-diagrams of shape `J`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
abbrev hammockWeq (J : Type) [SmallCategory J] :
    MorphismProperty (W.hammockDiagrams J).FullSubcategory :=
  (W.functorCategory J).inverseImage (W.hammockDiagrams J).ι

/-- Restriction of `W`-diagrams along `e : J' ⥤ J`, a relative functor.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def hammockRestrict {J J' : Type} [SmallCategory J] [SmallCategory J'] (e : J' ⥤ J) :
    LocalizerMorphism (W.hammockWeq J) (W.hammockWeq J') where
  functor := ObjectProperty.lift _
    ((W.hammockDiagrams J).ι ⋙ (Functor.whiskeringLeft J' J C).obj e)
    (fun F _ _ f => F.property (e.map f))
  map _ _ _ hf j := hf (e.obj j)

variable [W.ContainsIdentities]

/-- The constant `W`-diagram of shape `J` at `X`, as an object of the category of reduced
zigzags of `W`-diagrams of shape `J`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def hammockConst (J : Type) [SmallCategory J] (X : C) : (W.hammockWeq J).Zigzags :=
  (Quotient.functor (ZigzagRel _)).obj
    (ιPaths _ ⟨(Functor.const J).obj X, fun _ _ _ => W.id_mem X⟩)

/-- The *hammock localization* `L^H(C, W)(X, Y)` of Dwyer–Kan, as a simplicial set: its
`k`-simplices are the reduced hammocks of width `k`, i.e. reduced zigzags of `W`-diagrams
`[k] ⥤ C` from `const X` to `const Y` (backward maps pointwise in `W`), and the simplicial
operator along `θ : [m] ⟶ [k]` is restriction of columns along `toCat.map θ`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def hammockLocalization (X Y : C) : SSet.{max u v} where
  obj k := W.hammockConst (toCat.obj k.unop) X ⟶ W.hammockConst (toCat.obj k.unop) Y
  map θ := TypeCat.ofHom fun σ => (W.hammockRestrict (toCat.map θ.unop).toFunctor).zigzags.map σ
  map_id k := by
    ext σ
    have h : (toCat.map (𝟙 k).unop).toFunctor = 𝟭 _ := by rw [unop_id, Functor.map_id]; rfl
    have hcongr : ∀ {e₁ e₂ : toCat.obj k.unop ⥤ toCat.obj k.unop}, e₁ = e₂ →
        ∀ σ : W.hammockConst _ X ⟶ W.hammockConst _ Y,
          ((W.hammockRestrict e₁).zigzags.map σ : W.hammockConst _ X ⟶ W.hammockConst _ Y) =
            (W.hammockRestrict e₂).zigzags.map σ := by
      rintro _ _ rfl _
      rfl
    have hid : ∀ {a b : (W.hammockWeq (toCat.obj k.unop)).Zigzags} (σ : a ⟶ b),
        (W.hammockRestrict (𝟭 _)).zigzags.map σ = σ := by
      intro a b σ
      induction σ using CategoryTheory.Quotient.induction with
      | h p => ?_
      induction p using Paths.induction with
      | id => rfl
      | comp p q ih =>
        rw [Functor.map_comp]
        refine (Functor.map_comp _ _ _).trans ?_
        erw [ih]
        congr 1
        rcases q with q | q <;> rfl
    exact (hcongr h σ).trans (hid σ)
  map_comp {k k' k''} θ θ' := by
    ext σ
    have h : (toCat.map (θ ≫ θ').unop).toFunctor =
        (toCat.map θ'.unop).toFunctor ⋙ (toCat.map θ.unop).toFunctor := by
      rw [unop_comp, Functor.map_comp]; rfl
    have hcongr : ∀ {e₁ e₂ : toCat.obj k''.unop ⥤ toCat.obj k.unop}, e₁ = e₂ →
        ∀ σ : W.hammockConst _ X ⟶ W.hammockConst _ Y,
          ((W.hammockRestrict e₁).zigzags.map σ : W.hammockConst _ X ⟶ W.hammockConst _ Y) =
            (W.hammockRestrict e₂).zigzags.map σ := by
      rintro _ _ rfl _
      rfl
    have hcomp : ∀ {J J' J'' : Type} [SmallCategory J] [SmallCategory J'] [SmallCategory J'']
        (F : J' ⥤ J) (G : J'' ⥤ J') {a b : (W.hammockWeq J).Zigzags} (σ : a ⟶ b),
        (W.hammockRestrict (G ⋙ F)).zigzags.map σ =
          (W.hammockRestrict G).zigzags.map ((W.hammockRestrict F).zigzags.map σ) := by
      intro J J' J'' _ _ _ F G a b σ
      induction σ using CategoryTheory.Quotient.induction with
      | h p => ?_
      induction p using Paths.induction with
      | id => rfl
      | comp p q ih =>
        rw [Functor.map_comp]
        refine (Functor.map_comp _ _ _).trans ?_
        erw [ih, Functor.map_comp (W.hammockRestrict F).zigzags,
          Functor.map_comp (W.hammockRestrict G).zigzags]
        congr 1
        rcases q with q | q <;> rfl
    exact (hcongr h σ).trans (hcomp _ _ σ)

/-- The identity of `L^H(C, W)(X, X)`: the empty hammock in every degree.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def hammockId (X : C) : 𝟙_ SSet.{max u v} ⟶ W.hammockLocalization X X where
  app k := TypeCat.ofHom fun _ => 𝟙 _
  naturality k k' θ := by
    ext
    exact (Functor.map_id _ _).symm

/-- Composition `L^H(C, W)(X, Y) ⊗ L^H(C, W)(Y, Z) ⟶ L^H(C, W)(X, Z)`, levelwise
concatenation of hammocks, as a map of simplicial sets.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def hammockComp (X Y Z : C) :
    W.hammockLocalization X Y ⊗ W.hammockLocalization Y Z ⟶ W.hammockLocalization X Z where
  app k := TypeCat.ofHom fun p => p.1 ≫ p.2
  naturality k k' θ := by
    ext p
    exact ((W.hammockRestrict (toCat.map θ.unop).toFunctor).zigzags.map_comp _ _).symm

/-- The objects of the simplicial category `L^H(C, W)`: a copy of the objects of `C`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
structure HammockLocalization (W : MorphismProperty C) : Type u where
  /-- The underlying object of `C`. -/
  obj : C

/-- The underlying category of `L^H(C, W)`: morphisms are the `0`-simplices of the mapping
spaces (reduced zigzags of `C` from `X` to `Y`).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
instance : Category.{max u v} W.HammockLocalization where
  Hom X Y := W.hammockLocalization X.obj Y.obj _⦋0⦌
  id X := 𝟙 (W.hammockConst _ X.obj)
  comp σ τ := σ ≫ τ
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- `L^H(C, W)` is `SSet`-enriched: the mapping spaces `hammockLocalization W X Y`, with
`hammockId` and `hammockComp`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
instance : EnrichedCategory SSet.{max u v} W.HammockLocalization where
  Hom X Y := W.hammockLocalization X.obj Y.obj
  id X := W.hammockId X.obj
  comp X Y Z := W.hammockComp X.obj Y.obj Z.obj
  id_comp X Y := by
    ext k σ
    exact Category.id_comp _
  comp_id X Y := by
    ext k σ
    exact Category.comp_id _
  assoc _ _ _ _ := by
    ext k σ
    exact Category.assoc _ _ _

/-- The *hammock localization* `L^H(C, W)` of Dwyer–Kan is a simplicial category, whose
underlying category is that of its `0`-simplices.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
instance : SimplicialCategory W.HammockLocalization where
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id X := by
    ext k ⟨⟩
    exact (W.hammockRestrict (toCat.map (const k.unop ⦋0⦌ 0)).toFunctor).zigzags.map_id _
  homEquiv_comp f g := by
    ext k ⟨⟩
    exact (W.hammockRestrict (toCat.map (const k.unop ⦋0⦌ 0)).toFunctor).zigzags.map_comp f g

section Functoriality

variable {W} {D : Type u} [Category.{v} D] {W' : MorphismProperty D}

/-- Postcomposition of `W`-diagrams of shape `J` with a relative functor `Φ : (C, W) → (D, W')`,
a relative functor from pointwise `W` to pointwise `W'`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def _root_.CategoryTheory.LocalizerMorphism.hammockPost (Φ : LocalizerMorphism W W')
    (J : Type) [SmallCategory J] : LocalizerMorphism (W.hammockWeq J) (W'.hammockWeq J) where
  functor := ObjectProperty.lift _
    ((W.hammockDiagrams J).ι ⋙ (Functor.whiskeringRight J C D).obj Φ.functor)
    (fun F _ _ f => Φ.map _ (F.property f))
  map _ _ _ hf j := Φ.map _ (hf j)

variable [W'.ContainsIdentities]

/-- The action of a relative functor `Φ : (C, W) → (D, W')` on hammock mapping spaces,
`L^H(C, W)(X, Y) ⟶ L^H(D, W')(ΦX, ΦY)`: postcompose every column with `Φ`, transported along
`const (ΦX) = Φ ∘ const X`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def _root_.CategoryTheory.LocalizerMorphism.hammockLocalizationMap (Φ : LocalizerMorphism W W')
    (X Y : C) :
    W.hammockLocalization X Y ⟶ W'.hammockLocalization (Φ.functor.obj X) (Φ.functor.obj Y) where
  app k :=
    have h : ∀ Z : C, (Φ.hammockPost (toCat.obj k.unop)).zigzags.obj (W.hammockConst _ Z) =
        W'.hammockConst (toCat.obj k.unop) (Φ.functor.obj Z) := fun Z =>
      congrArg (β := (W'.hammockWeq (toCat.obj k.unop)).Zigzags)
        (fun F => (Quotient.functor (ZigzagRel (W'.hammockWeq _))).obj (ιPaths _ F))
        (ObjectProperty.FullSubcategory.ext (Functor.ext (fun _ => rfl) (fun _ _ _ => by
          show Φ.functor.map (𝟙 Z) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          rw [Φ.functor.map_id, Category.id_comp, Category.id_comp])))
    TypeCat.ofHom fun σ =>
      eqToHom (h X).symm ≫ (Φ.hammockPost _).zigzags.map σ ≫ eqToHom (h Y)
  naturality k k' θ := by
    ext σ
    have key : ∀ {a b : (W.hammockWeq (toCat.obj k.unop)).Zigzags} (s : a ⟶ b),
        (Φ.hammockPost _).zigzags.map
            ((W.hammockRestrict (toCat.map θ.unop).toFunctor).zigzags.map s) =
          (W'.hammockRestrict (toCat.map θ.unop).toFunctor).zigzags.map
            ((Φ.hammockPost _).zigzags.map s) := by
      intro a b s
      induction s using CategoryTheory.Quotient.induction with
      | h p => ?_
      induction p using Paths.induction with
      | id => rfl
      | comp p q ih =>
        rw [Functor.map_comp]
        erw [Functor.map_comp (W.hammockRestrict _).zigzags,
          Functor.map_comp (Φ.hammockPost _).zigzags, ih,
          Functor.map_comp (Φ.hammockPost _).zigzags,
          Functor.map_comp (W'.hammockRestrict _).zigzags]
        congr 1
        rcases q with q | q <;> rfl
    have h : ∀ (J : Type) [SmallCategory J] (Z : C),
        (Φ.hammockPost J).zigzags.obj (W.hammockConst J Z) =
          W'.hammockConst J (Φ.functor.obj Z) := fun J _ Z =>
      congrArg (β := (W'.hammockWeq J).Zigzags)
        (fun F => (Quotient.functor (ZigzagRel (W'.hammockWeq _))).obj (ιPaths _ F))
        (ObjectProperty.FullSubcategory.ext (Functor.ext (fun _ => rfl) (fun _ _ _ => by
          show Φ.functor.map (𝟙 Z) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          rw [Φ.functor.map_id, Category.id_comp, Category.id_comp])))
    show eqToHom (h _ X).symm ≫ (Φ.hammockPost (toCat.obj k'.unop)).zigzags.map
        ((W.hammockRestrict (toCat.map θ.unop).toFunctor).zigzags.map σ) ≫ eqToHom (h _ Y) =
      (W'.hammockRestrict (toCat.map θ.unop).toFunctor).zigzags.map
        (eqToHom (h _ X).symm ≫ (Φ.hammockPost (toCat.obj k.unop)).zigzags.map σ ≫
          eqToHom (h _ Y))
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    erw [key]
    rfl

/-- The *hammock localization* of a relative functor `Φ : (C, W) → (D, W')`: the simplicial
functor `L^H(Φ) : L^H(C, W) ⥤ L^H(D, W')`, `X ↦ ΦX` on objects and
`hammockLocalizationMap` on mapping spaces (the action of the functor `L^H : RelCat → Cat_Δ` on
morphisms).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §25.2, p. 48.
Catalogue: qt-con-hammock-localization. -/
def _root_.CategoryTheory.LocalizerMorphism.hammockLocalizationFunctor
    (Φ : LocalizerMorphism W W') :
    EnrichedFunctor SSet.{max u v} W.HammockLocalization W'.HammockLocalization where
  obj X := ⟨Φ.functor.obj X.obj⟩
  map X Y := Φ.hammockLocalizationMap X.obj Y.obj
  map_id X := by
    ext k ⟨⟩
    change eqToHom _ ≫ (Φ.hammockPost _).zigzags.map (𝟙 _) ≫ eqToHom _ = 𝟙 _
    rw [Functor.map_id, Category.id_comp]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  map_comp X Y Z := by
    ext k ⟨σ, τ⟩
    change eqToHom _ ≫ (Φ.hammockPost _).zigzags.map (σ ≫ τ) ≫ eqToHom _ =
      (eqToHom _ ≫ (Φ.hammockPost _).zigzags.map σ ≫ eqToHom _) ≫
        (eqToHom _ ≫ (Φ.hammockPost _).zigzags.map τ ≫ eqToHom _)
    erw [Functor.map_comp]
    simp only [Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Functoriality

/-- Two vertices of `L^H(X, X)` lie in the same path component: the equivalence relation
generated by the edges (`1`-simplices) `e`, from `d₁ e` to `d₀ e`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27, unnumbered.
Catalogue: qt-def-derived-automorphism-group. -/
def HammockHomotopic {X : C} (a b : W.hammockLocalization X X _⦋0⦌) : Prop :=
  Relation.EqvGen (fun a b => ∃ e : W.hammockLocalization X X _⦋1⦌,
    (W.hammockLocalization X X).map (δ 1).op e = a ∧
      (W.hammockLocalization X X).map (δ 0).op e = b) a b

/-- A vertex `σ` of `L^H(X, X)` is a *homotopy unit*: invertible in `π₀ L^H(X, X)`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27, unnumbered.
Catalogue: qt-def-derived-automorphism-group. -/
def IsHammockUnit {X : C} (σ : W.hammockLocalization X X _⦋0⦌) : Prop :=
  ∃ τ : W.hammockLocalization X X _⦋0⦌,
    W.HammockHomotopic (σ ≫ τ) (𝟙 _) ∧ W.HammockHomotopic (τ ≫ σ) (𝟙 _)

/-- The *derived automorphism space* `Aut^h(X)`, as a simplicial subset of the derived mapping
space `L^H(C, W)(X, X)`: the simplices all of whose vertices are homotopy units (the union of
the invertible path components). For a model category take `W = weakEquivalences C`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §27, unnumbered.
Catalogue: qt-def-derived-automorphism-group. -/
def derivedAutomorphisms (X : C) : (W.hammockLocalization X X).Subcomplex where
  obj k := {σ | ∀ i : Fin (k.unop.len + 1),
    W.IsHammockUnit ((W.hammockLocalization X X).map (const ⦋0⦌ k.unop i).op σ)}
  map {k k'} θ σ hσ i := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rw [← Functor.map_comp_apply, ← θ.op_unop, ← op_comp, const_comp]
    exact hσ _

end CategoryTheory.MorphismProperty

namespace CategoryTheory.NRelativeCategory

variable {C : Type u} [Category.{v} C] {n : ℕ}

/-- The generating maps of `(C, v₁C, …, vₙC, wC)`: the maps lying in `wC` or in some `vᵢC`, as a
wide subquiver of `C` (`wC` counts among the generators, which matters only for `n = 0`).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4
(Barwick–Kan, n-relative categories, §2.3).
Catalogue: qt-con-n-relative-category. -/
def generators (v : Fin n → MorphismProperty C) (w : MorphismProperty C) : WideSubquiver C :=
  fun _ _ => {f | w f ∨ ∃ i, v i f}

/-- A generating map, as a one-letter path.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4
(Barwick–Kan, n-relative categories, §2.3).
Catalogue: qt-con-n-relative-category. -/
abbrev ofGen {v : Fin n → MorphismProperty C} {w : MorphismProperty C} {X Y : C} (f : X ⟶ Y)
    (hf : f ∈ generators v w X Y) :
    (Paths.of (WideSubquiver.toType C (generators v w))).obj X ⟶
      (Paths.of (WideSubquiver.toType C (generators v w))).obj Y :=
  (Paths.of (WideSubquiver.toType C (generators v w))).map (⟨f, hf⟩ : { f // f ∈ _ })

/-- The relations of Barwick–Kan §2.3 (ii) on paths of generating maps: the composition
relations inside `wC` and inside each `vᵢC` (identities included), and the commuting squares
`x₁ ≫ y₂ = y₁ ≫ x₂` with `x₁, x₂ ∈ vᵢC`, `y₁, y₂ ∈ vⱼC` and `i < j`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4
(Barwick–Kan, n-relative categories, §2.3).
Catalogue: qt-con-n-relative-category. -/
inductive PresentationRel (v : Fin n → MorphismProperty C) (w : MorphismProperty C) :
    HomRel (Paths (WideSubquiver.toType C (generators v w)))
  | id (X : C) (h : 𝟙 X ∈ generators v w X X) : PresentationRel v w (ofGen (𝟙 X) h) (𝟙 _)
  | comp_w {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : w f) (hg : w g) (hfg : w (f ≫ g)) :
      PresentationRel v w (ofGen (f ≫ g) (Or.inl hfg)) (ofGen f (Or.inl hf) ≫ ofGen g (Or.inl hg))
  | comp_v (i : Fin n) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : v i f) (hg : v i g)
      (hfg : v i (f ≫ g)) :
      PresentationRel v w (ofGen (f ≫ g) (Or.inr ⟨i, hfg⟩))
        (ofGen f (Or.inr ⟨i, hf⟩) ≫ ofGen g (Or.inr ⟨i, hg⟩))
  | square {i j : Fin n} (hij : i < j) {X Y Z T : C} (x₁ : X ⟶ Y) (y₂ : Y ⟶ T) (y₁ : X ⟶ Z)
      (x₂ : Z ⟶ T) (hx₁ : v i x₁) (hx₂ : v i x₂) (hy₁ : v j y₁) (hy₂ : v j y₂)
      (h : x₁ ≫ y₂ = y₁ ≫ x₂) :
      PresentationRel v w (ofGen x₁ (Or.inr ⟨i, hx₁⟩) ≫ ofGen y₂ (Or.inr ⟨j, hy₂⟩))
        (ofGen y₁ (Or.inr ⟨j, hy₁⟩) ≫ ofGen x₂ (Or.inr ⟨i, hx₂⟩))

/-- The identity-on-objects functor to `C` from the category presented by the generating maps
modulo `PresentationRel`: it is full exactly when Barwick–Kan's condition (i) holds, and
faithful exactly when condition (ii) holds.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4
(Barwick–Kan, n-relative categories, §2.3).
Catalogue: qt-con-n-relative-category. -/
def presentation (v : Fin n → MorphismProperty C) (w : MorphismProperty C) :
    CategoryTheory.Quotient (PresentationRel v w) ⥤ C :=
  CategoryTheory.Quotient.lift _
    (Paths.lift { obj := fun X => X, map := fun f => f.1 }) (by
      intro _ _ _ _ r
      cases r with
      | id X h => exact Category.id_comp _
      | comp_w f g => exact (Category.id_comp _).trans (Category.id_comp f =≫ g).symm
      | comp_v i f g => exact (Category.id_comp _).trans (Category.id_comp f =≫ g).symm
      | square _ x₁ y₂ y₁ x₂ _ _ _ _ h =>
        exact ((Category.id_comp x₁ =≫ y₂).trans h).trans (Category.id_comp y₁ =≫ x₂).symm)

end CategoryTheory.NRelativeCategory

/-- An *`n`-relative category* structure on `C` (Barwick–Kan, §2.3): subcategories
`v₁C, …, vₙC` and `wC` of the ambient category `C`, each containing all the objects (here:
multiplicative classes of maps), with `wC ⊆ vᵢC` for every `i`, such that
(i) every map of `C` is a finite composite of maps in the `vᵢC` (and in `wC`, which matters only
for `n = 0`): `presentation v w` is full; and
(ii) every relation in `C` is a consequence of the composition relations in the `vᵢC` and the
commutativity of the squares `x₁ ≫ y₂ = y₁ ≫ x₂` with `x₁, x₂ ∈ vᵢC`, `y₁, y₂ ∈ vⱼC`, `i < j`:
`presentation v w` is faithful.
Together, (i) and (ii) say that the identity-on-objects functor `presentation v w` is an
isomorphism of categories. For `n = 1` this forces `v₁C = C` (a relative category `(C, wC)`), and
for `n = 0` it forces `wC = C` (a maximal relative category).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4
(Barwick–Kan, n-relative categories, §2.3).
Catalogue: qt-con-n-relative-category. -/
structure CategoryTheory.NRelativeCategory (C : Type u) [Category.{v} C] (n : ℕ) where
  /-- The `i`-th subcategory `vᵢC`. -/
  v : Fin n → MorphismProperty C
  /-- The weak equivalences `wC`. -/
  w : MorphismProperty C
  /-- Each `vᵢC` is a wide subcategory. -/
  isMultiplicative_v (i : Fin n) : (v i).IsMultiplicative
  /-- `wC` is a wide subcategory. -/
  isMultiplicative_w : w.IsMultiplicative
  /-- `wC ⊆ vᵢC`. -/
  w_le_v (i : Fin n) : w ≤ v i
  /-- Condition (i): every map of `C` is a finite composite of generating maps. -/
  full : (_root_.CategoryTheory.NRelativeCategory.presentation v w).Full
  /-- Condition (ii): every relation in `C` follows from the relations `PresentationRel`. -/
  faithful : (_root_.CategoryTheory.NRelativeCategory.presentation v w).Faithful

namespace CategoryTheory.NRelativeCategory

variable {n : ℕ} {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An *`n`-relative functor*, a morphism of `RelCat_n` (Barwick–Kan, §2.5): a functor sending
`wC` into `wD` and each `vᵢC` into `vᵢD`.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4
(Barwick–Kan, n-relative categories, §2.5).
Catalogue: qt-con-n-relative-category. -/
@[ext]
structure Hom (R : NRelativeCategory C n) (S : NRelativeCategory D n) where
  /-- The underlying functor. -/
  functor : C ⥤ D
  /-- The functor sends `vᵢC` into `vᵢD`. -/
  map_v : ∀ i, R.v i ≤ (S.v i).inverseImage functor
  /-- The functor sends `wC` into `wD`. -/
  map_w : R.w ≤ S.w.inverseImage functor

/-- The identity `n`-relative functor.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4.
Catalogue: qt-con-n-relative-category. -/
def Hom.id (R : NRelativeCategory C n) : R.Hom R where
  functor := 𝟭 C
  map_v _ _ _ _ hf := hf
  map_w _ _ _ hf := hf

/-- The composite of two `n`-relative functors.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4.
Catalogue: qt-con-n-relative-category. -/
def Hom.comp {E : Type*} [Category E] {R : NRelativeCategory C n} {S : NRelativeCategory D n}
    {T : NRelativeCategory E n} (F : R.Hom S) (G : S.Hom T) : R.Hom T where
  functor := F.functor ⋙ G.functor
  map_v i _ _ _ hf := G.map_v i _ (F.map_v i _ hf)
  map_w _ _ _ hf := G.map_w _ (F.map_w _ hf)

end CategoryTheory.NRelativeCategory

/-- The category `RelCat_n` of (small) `n`-relative categories: a category with an
`n`-relative category structure.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4.
Catalogue: qt-con-n-relative-category. -/
structure CategoryTheory.NRelCat (n : ℕ) where
  /-- The underlying type of objects. -/
  carrier : Type u
  /-- The category structure. -/
  [str : Category.{v} carrier]
  /-- The `n`-relative category structure. -/
  rel : NRelativeCategory carrier n

namespace CategoryTheory.NRelCat

attribute [instance] NRelCat.str

/-- `RelCat_n`, with `n`-relative functors as morphisms.

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4.
Catalogue: qt-con-n-relative-category. -/
instance (n : ℕ) : Category.{max u v} (NRelCat.{v, u} n) where
  Hom A B := A.rel.Hom B.rel
  id A := NRelativeCategory.Hom.id A.rel
  comp F G := F.comp G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end CategoryTheory.NRelCat

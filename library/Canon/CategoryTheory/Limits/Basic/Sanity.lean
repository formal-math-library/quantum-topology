import Canon.CategoryTheory.Limits.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products

universe v u

namespace CategoryTheory.Limits.BasicSanity

/-- Characterisation: morphisms of diagrams (natural transformations) compose componentwise, in
diagrammatic order. Fails if `D[C]` composed morphisms of diagrams in the opposite order or not
objectwise.
Catalogue: ht-def-diagram-in-a-category. -/
theorem diagram_comp_app {D : Type u} [Category.{v} D] {C : Type u} [Category.{v} C]
    {F G H : D ⥤ C} (α : F ⟶ G) (β : G ⟶ H) (d : D) :
    (α ≫ β).app d = α.app d ≫ β.app d :=
  rfl

/-- Characterisation: a diagram on a set `β` (a discrete category `Discrete β`) is determined up
to isomorphism by its family of objects. Fails if a diagram carried data beyond its object and
morphism assignments, or if diagrams on a discrete shape were not just families.
Catalogue: ht-def-diagram-in-a-category. -/
theorem discrete_diagram_iso {β : Type u} {C : Type u} [Category.{v} C]
    (F : Discrete β ⥤ C) : Nonempty (F ≅ Discrete.functor fun b => F.obj ⟨b⟩) :=
  ⟨Discrete.natIsoFunctor⟩

/-- Degenerate: there is exactly one diagram of shape the empty category in any `C`. Fails if
the empty index category were excluded or a diagram carried extra data.
Catalogue: ht-def-diagram-in-a-category. -/
theorem empty_diagram_unique (C : Type u) [Category.{v} C] :
    Subsingleton (Discrete.{0} PEmpty ⥤ C) ∧ Nonempty (Discrete.{0} PEmpty ⥤ C) :=
  ⟨⟨fun _ _ => Functor.ext (fun X => X.as.elim) (fun X => X.as.elim)⟩, ⟨Functor.empty C⟩⟩

/-- Characterisation: the constant diagram at `c` sends every object to `c` and every morphism
to `𝟙 c`. Fails if the constant diagram sent morphisms to anything but identities.
Catalogue: ht-def-constant-diagram. -/
theorem const_obj_map {D : Type u} [Category.{v} D] {C : Type u} [Category.{v} C] (c : C)
    {d d' : D} (f : d ⟶ d') :
    ((Functor.const D).obj c).obj d = c ∧ ((Functor.const D).obj c).map f = 𝟙 c :=
  ⟨rfl, rfl⟩

/-- Characterisation: `Functor.const` is functorial in `c`; the map of constant diagrams induced
by `g : c ⟶ c'` has every component `g`. Fails if the induced map of diagrams were not `g`
objectwise (e.g. an identity or a map fixed only at one object).
Catalogue: ht-def-constant-diagram. -/
theorem const_map_app {D : Type u} [Category.{v} D] {C : Type u} [Category.{v} C] {c c' : C}
    (g : c ⟶ c') (d : D) : ((Functor.const D).map g).app d = g :=
  rfl

/-- Non-instance: a parallel pair `f, g : X ⇉ Y` is isomorphic to a constant diagram only if
`f = g`. Fails if the constant diagram did not send the non-identity morphisms of the shape to
identities.
Catalogue: ht-def-constant-diagram. -/
theorem eq_of_parallelPair_iso_const {C : Type u} [Category.{v} C] {X Y : C} {f g : X ⟶ Y}
    {c : C} (e : parallelPair f g ≅ (Functor.const WalkingParallelPair).obj c) : f = g := by
  have h₁ := e.hom.naturality WalkingParallelPairHom.left
  have h₂ := e.hom.naturality WalkingParallelPairHom.right
  simp only [parallelPair_map_left, parallelPair_map_right, Functor.const_obj_map] at h₁ h₂
  rw [← cancel_mono (e.hom.app WalkingParallelPair.one), h₁, h₂]

/-- In `Type u` the one-point type, with the empty cone, is a limit of the empty
diagram (a terminal object). Fails if limits were initial rather than terminal among cones.
Catalogue: ht-def-limit-2. -/
theorem types_punit_isLimit_empty : Nonempty (IsLimit (asEmptyCone (PUnit.{u + 1} : Type u))) :=
  ⟨Types.isTerminalPUnit⟩

/-- Non-instance: in `Type` the empty type is not a limit of the empty diagram. Fails if a
limit were initial among cones (i.e. the colimit), for which `PEmpty` would qualify.
Catalogue: ht-def-limit-2. -/
theorem not_isLimit_empty_pempty : IsEmpty (IsLimit (asEmptyCone (PEmpty.{1} : Type))) :=
  ⟨fun h => (IsTerminal.from (X := (PEmpty.{1} : Type)) h PUnit PUnit.unit).elim⟩

/-- Non-instance: in `Type` the two-point type `Bool` is not a limit of the empty diagram,
since two different maps `PUnit ⟶ Bool` agree on the (empty) family of legs. Fails if the
uniqueness of May's `ε̃` were dropped (mere existence of a factorisation).
Catalogue: ht-def-limit-2. -/
theorem not_isLimit_empty_bool : IsEmpty (IsLimit (asEmptyCone (Bool : Type))) := by
  refine ⟨fun h => ?_⟩
  have := ConcreteCategory.congr_hom (IsTerminal.hom_ext (X := (Bool : Type)) h
    (TypeCat.ofHom fun _ : PUnit => true) (TypeCat.ofHom fun _ => false)) PUnit.unit
  exact Bool.noConfusion this

/-- Characterisation: the induced map `limit.lift F c` followed by the leg at `d` is the leg of
`c` at `d` (May's `π ∘ ε̃ = ε`). Fails if the legs of the limit were composed on the wrong side.
Catalogue: ht-def-limit-2. -/
theorem limit_lift_π {D : Type u} [Category.{v} D] {C : Type u} [Category.{v} C] {F : D ⥤ C}
    [HasLimit F] (c : Cone F) (d : D) : limit.lift F c ≫ limit.π F d = c.π.app d :=
  limit.lift_π c d

/-- In `Type u` the empty type, with the empty cocone, is a colimit of the empty
diagram (an initial object). Fails if colimits were terminal rather than initial.
Catalogue: ht-def-colimit-2. -/
theorem types_pempty_isColimit_empty :
    Nonempty (IsColimit (asEmptyCocone (PEmpty.{u + 1} : Type u))) :=
  ⟨Types.isInitialPEmpty⟩

/-- Non-instance: in `Type` the one-point type is not a colimit of the empty diagram.
Fails if a colimit were terminal among cocones (i.e. the limit), for which `PUnit` would qualify.
Catalogue: ht-def-colimit-2. -/
theorem not_isColimit_empty_punit : IsEmpty (IsColimit (asEmptyCocone (PUnit.{1} : Type))) :=
  ⟨fun h => (IsInitial.to (X := (PUnit.{1} : Type)) h PEmpty PUnit.unit).elim⟩

/-- Characterisation: the leg at `d` followed by `colimit.desc F c` is the leg of `c` at `d`
(May's `η̃ ∘ ι = η`). Fails if the legs of the colimit were composed on the wrong side.
Catalogue: ht-def-colimit-2. -/
theorem colimit_ι_desc {D : Type u} [Category.{v} D] {C : Type u} [Category.{v} C]
    {F : D ⥤ C} [HasColimit F] (c : Cocone F) (d : D) :
    colimit.ι F d ≫ colimit.desc F c = c.ι.app d :=
  colimit.ι_desc c d

/-- Test (a standard example): in the category of topological spaces the cartesian
product `X × Y`, with the product topology and its two projections, is a product of `X` and
`Y`: a limiting `BinaryFan`. Fails if the product of two objects were their coproduct (the
disjoint union has no projections to make it a cone of this kind), or if products were
cocones rather than cones.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §5.5.2.
See more: Stacks Project, Tag 08ZS; Adámek–Herrlich–Strecker, Abstract and Concrete Categories;
Wikipedia, Universal property.
Catalogue: ht-def-product-and-coproduct. -/
theorem topCat_prod_isLimit (X Y : TopCat.{u}) :
    Nonempty (IsLimit (BinaryFan.mk (P := TopCat.of (X × Y))
      (TopCat.ofHom ⟨_root_.Prod.fst, continuous_fst⟩)
      (TopCat.ofHom ⟨_root_.Prod.snd, continuous_snd⟩))) :=
  ⟨TopCat.prodBinaryFanIsLimit X Y⟩

/-- Test (a standard example): in the category of topological spaces the disjoint union
`X ⊕ Y`, with the sum topology and its two inclusions, is a coproduct of `X` and `Y`: a
colimiting `BinaryCofan`. Fails if the coproduct of two objects were their product, or if
coproducts were cones rather than cocones.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §5.5.2.
See more: Stacks Project, Tag 08ZS; Adámek–Herrlich–Strecker, Abstract and Concrete Categories;
Wikipedia, Universal property.
Catalogue: ht-def-product-and-coproduct. -/
theorem topCat_sum_isColimit (X Y : TopCat.{u}) :
    Nonempty (IsColimit (BinaryCofan.mk (P := TopCat.of (X ⊕ Y))
      (TopCat.ofHom ⟨Sum.inl, continuous_inl⟩) (TopCat.ofHom ⟨Sum.inr, continuous_inr⟩))) :=
  ⟨TopCat.binaryCofanIsColimit X Y⟩

/-- May's example (Ch. 2 §6, p. 16): the free product of groups is their coproduct in the
category of groups. The free product `G ∗ H` with `Monoid.Coprod.inl`, `Monoid.Coprod.inr` is a
coproduct of `G` and `H` in the category of groups. The example of `ht-def-product-and-coproduct`
itself is `topCat_prod_isLimit` and `topCat_sum_isColimit`. Fails if the coproduct of groups were
the direct product (the induced map from `G × H` need not be a homomorphism), or if coproducts
were cones rather than cocones.
Catalogue: ht-def-product-and-coproduct. -/
theorem grp_coprod_isColimit (G H : Type u) [Group G] [Group H] :
    Nonempty (IsColimit (BinaryCofan.mk (P := GrpCat.of (Monoid.Coprod G H))
      (GrpCat.ofHom (Monoid.Coprod.inl : G →* Monoid.Coprod G H))
      (GrpCat.ofHom (Monoid.Coprod.inr : H →* Monoid.Coprod G H)))) := by
  refine ⟨BinaryCofan.IsColimit.mk _
    (fun f g => GrpCat.ofHom (Monoid.Coprod.lift f.hom g.hom)) (fun _ _ => rfl) (fun _ _ => rfl)
    fun f g m h₁ h₂ => ?_⟩
  ext1
  exact Monoid.Coprod.lift_unique (congrArg GrpCat.Hom.hom h₁) (congrArg GrpCat.Hom.hom h₂)

/-- Degenerate: in `Type` the empty product is inhabited (terminal) and the empty coproduct is
empty (initial). Fails if product and coproduct were swapped, or if the empty (co)product were
not the terminal (initial) object.
Catalogue: ht-def-product-and-coproduct. -/
theorem types_empty_pi_sigma :
    Nonempty (∏ᶜ (PEmpty.elim : PEmpty.{1} → Type)) ∧
      IsEmpty (∐ (PEmpty.elim : PEmpty.{1} → Type)) :=
  ⟨⟨(Types.productIso _).inv fun j => j.elim⟩,
    ⟨fun x => ((Types.coproductIso _).hom x).1.elim⟩⟩

/-- Degenerate: the product over a one-element set is the factor itself. Fails if the product
of a single object were anything else (e.g. its square, or the terminal object).
Catalogue: ht-def-product-and-coproduct. -/
theorem pi_unique {C : Type u} [Category.{v} C] {β : Type v} [Unique β] (f : β → C)
    [HasProduct f] : Nonempty (∏ᶜ f ≅ f default) :=
  ⟨productUniqueIso f⟩

/-- In `Type` the product of a family indexed by `Bool` is the type of dependent
functions on `Bool`, May's Cartesian product. Fails if the product were the coproduct (the
disjoint union) or kept only some of the factors.
Catalogue: ht-def-product-and-coproduct. -/
example (f : Bool → Type) : Nonempty ((∏ᶜ f) ≅ (∀ j, f j)) :=
  ⟨CategoryTheory.Limits.Types.productIso f⟩

/-- In `Type` the pullback of the two points `true, false : PUnit → Bool` is empty.
Fails if a pullback were a pushout (which is nonempty here) or did not impose `f x = g y`
(the plain product, which is inhabited).
Catalogue: ht-def-pushout-and-pullback. -/
theorem types_pullback_true_false_isEmpty :
    IsEmpty (pullback (TypeCat.ofHom fun _ : PUnit.{1} => true)
      (TypeCat.ofHom fun _ : PUnit.{1} => false)) := by
  refine ⟨fun x => ?_⟩
  have := ConcreteCategory.congr_hom (pullback.condition (f := TypeCat.ofHom fun _ => true)
    (g := TypeCat.ofHom fun _ : PUnit.{1} => false)) x
  exact Bool.noConfusion this

/-- In `Type` the pushout of `𝟙 PUnit` along itself is the one-point type, the map
`pushout.inl` being an isomorphism. Fails if the pushout did not glue the two legs along the
common source (their disjoint union has two points) or were not a colimit of the span.
Catalogue: ht-def-pushout-and-pullback. -/
example : Nonempty
    (CategoryTheory.Limits.pushout (𝟙 PUnit.{1}) (𝟙 PUnit.{1}) ≅ PUnit.{1}) :=
  ⟨(CategoryTheory.asIso
    (CategoryTheory.Limits.pushout.inl (𝟙 PUnit.{1}) (𝟙 PUnit.{1}))).symm⟩

/-- In `Type` the equalizer of `id, not : Bool ⇉ Bool` is empty. Fails if the
equalizer were the coequalizer or did not impose `f x = g x` (the source `Bool` itself).
Catalogue: ht-def-pushout-and-pullback. -/
theorem types_equalizer_id_not_isEmpty :
    IsEmpty (equalizer (TypeCat.ofHom id) (TypeCat.ofHom not : Bool ⟶ Bool)) := by
  refine ⟨fun x => ?_⟩
  have := ConcreteCategory.congr_hom (equalizer.condition (TypeCat.ofHom id)
    (TypeCat.ofHom not : Bool ⟶ Bool)) x
  revert this
  cases equalizer.ι (TypeCat.ofHom id) (TypeCat.ofHom not : Bool ⟶ Bool) x <;> simp

/-- In `Type` the coequalizer of `id, not : Bool ⇉ Bool` has at most one point, since
it identifies `b` with `not b`. Fails if the coequalizer did not quotient the target (e.g. were
the target `Bool` itself).
Catalogue: ht-def-pushout-and-pullback. -/
theorem types_coequalizer_id_not_subsingleton :
    Subsingleton (coequalizer (TypeCat.ofHom id) (TypeCat.ofHom not : Bool ⟶ Bool)) := by
  have hc := ConcreteCategory.congr_hom (coequalizer.condition (TypeCat.ofHom id)
    (TypeCat.ofHom not : Bool ⟶ Bool)) true
  have hs := surjective_of_epi (coequalizer.π (TypeCat.ofHom id)
    (TypeCat.ofHom not : Bool ⟶ Bool))
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  simp at hc
  cases a <;> cases b <;> first | rfl | exact hc | exact hc.symm

/-- In `Type` the coequalizer of `id, not : Bool ⇉ Bool` is a single point: it is
inhabited (by the class of `true`) and has at most one point. Fails if the coequalizer were
the equalizer (which is empty here) or did not quotient the target (the target `Bool` itself
has two points).
Catalogue: ht-def-pushout-and-pullback. -/
theorem types_coequalizer_id_nonempty_and_subsingleton :
    Nonempty (CategoryTheory.Limits.coequalizer (TypeCat.ofHom id)
        (TypeCat.ofHom not : Bool ⟶ Bool)) ∧
      Subsingleton (CategoryTheory.Limits.coequalizer (TypeCat.ofHom id)
        (TypeCat.ofHom not : Bool ⟶ Bool)) :=
  ⟨⟨coequalizer.π (TypeCat.ofHom id) (TypeCat.ofHom not : Bool ⟶ Bool) true⟩,
    types_coequalizer_id_not_subsingleton⟩

/-- The category of types is complete and cocomplete. Fails if completeness asked for
limits indexed by categories larger than the hom sets (which `Type u` lacks, Freyd), or were
not implied by May's standard example.
Catalogue: ht-def-complete-category. -/
theorem types_complete_cocomplete : HasLimits (Type u) ∧ HasColimits (Type u) :=
  ⟨inferInstance, inferInstance⟩

/-- Non-instance: the discrete category on `Bool` is not complete (it has no terminal object).
Fails if ⸢complete⸣ were vacuous.
Catalogue: ht-def-complete-category. -/
theorem not_hasLimits_discrete_bool : ¬ HasLimits (Discrete Bool) := by
  intro
  have h₁ := Discrete.eq_of_hom (terminal.from (⟨true⟩ : Discrete Bool))
  have h₂ := Discrete.eq_of_hom (terminal.from (⟨false⟩ : Discrete Bool))
  exact Bool.noConfusion (h₁.trans h₂.symm)

/-- Non-instance: the discrete category on `Bool` is not cocomplete (it has no initial object).
Fails if ⸢cocomplete⸣ were vacuous.
Catalogue: ht-def-complete-category. -/
theorem not_hasColimits_discrete_bool : ¬ HasColimits (Discrete Bool) := by
  intro
  have h₁ := Discrete.eq_of_hom (initial.to (⟨true⟩ : Discrete Bool))
  have h₂ := Discrete.eq_of_hom (initial.to (⟨false⟩ : Discrete Bool))
  exact Bool.noConfusion (h₁.symm.trans h₂)

universe v₁ v₂ u₁ u₂ w

/-- Agreement with Mathlib. May's `D`-shaped diagram in `C` is a `CategoryTheory.Functor D C`:
a map `obj` on objects and maps `map` on hom types are the data of one exactly when `map`
preserves identities and composition (in diagrammatic order: May's `g ∘ f` is `f ≫ g`).
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-diagram-in-a-category. -/
theorem diagram_agreement {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (obj : D → C) (map : ∀ {d d' : D}, (d ⟶ d') → (obj d ⟶ obj d')) :
    (∃ F : Functor D C, F.toPrefunctor = { obj := obj, map := map }) ↔
      (∀ d : D, map (𝟙 d) = 𝟙 (obj d)) ∧
        ∀ {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d''), map (f ≫ g) = map f ≫ map g := by
  constructor
  · rintro ⟨F, h⟩
    have key : ∀ P : Prefunctor D C, F.toPrefunctor = P →
        (∀ d : D, P.map (𝟙 d) = 𝟙 (P.obj d)) ∧
          ∀ {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d''),
            P.map (f ≫ g) = P.map f ≫ P.map g := by
      rintro P rfl
      exact ⟨F.map_id, @Functor.map_comp D _ C _ F⟩
    exact key _ h
  · rintro ⟨h1, h2⟩
    exact ⟨{ obj := obj, map := map, map_id := h1, map_comp := @h2 }, rfl⟩

/-- Agreement with Mathlib. May's morphism `F ⟶ F'` of `D`-shaped diagrams is a
`CategoryTheory.NatTrans F G`: a family of components `app d : F.obj d ⟶ G.obj d` is that of
one exactly when every naturality square commutes.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-diagram-in-a-category. -/
theorem diagramHom_agreement {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    {F G : Functor D C} (app : ∀ d : D, F.obj d ⟶ G.obj d) :
    (∃ α : NatTrans F G, α.app = app) ↔
      ∀ {d d' : D} (f : d ⟶ d'), F.map f ≫ app d' = app d ≫ G.map f := by
  constructor
  · rintro ⟨α, rfl⟩
    exact fun f => α.naturality f
  · intro h
    exact ⟨{ app := app, naturality := fun _ _ f => h f }, rfl⟩

/-- Agreement with Mathlib. May's category `D[C]` of `D`-shaped diagrams in `C` is the instance
`CategoryTheory.Functor.category` on `CategoryTheory.Functor D C`: its morphisms `F ⟶ G` are
the natural transformations `CategoryTheory.NatTrans F G`, its identities have the identities
of `C` as components, and its composition is composition in `C`, component by component.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-diagram-in-a-category. -/
theorem diagramCategory_agreement (D : Type u₁) [Category.{v₁} D] (C : Type u₂)
    [Category.{v₂} C] :
    (Functor.category : Category (Functor D C)).toCategoryStruct =
      { Hom := fun F G => NatTrans F G
        id := fun F => { app := fun d => 𝟙 (F.obj d) }
        comp := fun α β => { app := fun d => α.app d ≫ β.app d } } :=
  rfl

/-- Agreement with Mathlib. `(CategoryTheory.Functor.const D).obj c` is May's constant diagram
at `c`: a diagram `F` is equal to it exactly when `F` sends each object of `D` to `c` and each
morphism of `D` to the identity morphism of `c`.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-constant-diagram. -/
theorem constantDiagram_agreement {D : Type u₁} [Category.{v₁} D] {C : Type u₂}
    [Category.{v₂} C] (c : C) (F : Functor D C) :
    F = (Functor.const D).obj c ↔
      F.toPrefunctor = { obj := fun _ => c, map := fun _ => 𝟙 c } := by
  constructor
  · rintro rfl
    rfl
  · exact fun h => Functor.toPrefunctor_injective h

/-- Agreement with Mathlib. An object `L` with a morphism of diagrams `π` from the constant
diagram at `L` to `F` is the cone of a `CategoryTheory.Limits.LimitCone F` exactly when it is
terminal among such morphisms, as May says it: every morphism of diagrams `ε` from the constant
diagram at an object `A` to `F` is `π ∘ ε̃ = ε` for a unique map `ε̃ : A ⟶ L` of `C`.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-limit-2. -/
theorem limit_agreement {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (F : Functor D C) (L : C) (π : (Functor.const D).obj L ⟶ F) :
    (∃ t : LimitCone F, t.cone = ⟨L, π⟩) ↔
      ∀ (A : C) (ε : (Functor.const D).obj A ⟶ F),
        ∃! ε' : A ⟶ L, (Functor.const D).map ε' ≫ π = ε := by
  constructor
  · rintro ⟨⟨c, hc⟩, ht⟩ A ε
    replace ht : c = ⟨L, π⟩ := ht
    subst ht
    refine ⟨hc.lift ⟨A, ε⟩, ?_, ?_⟩
    · ext d
      exact hc.fac ⟨A, ε⟩ d
    · intro m hm
      exact hc.uniq ⟨A, ε⟩ m fun d => congrArg (fun t => NatTrans.app t d) hm
  · intro h
    refine ⟨⟨⟨L, π⟩,
      { lift := fun s => (h s.pt s.π).exists.choose
        fac := fun s d => ?_
        uniq := fun s m hm => ?_ }⟩, rfl⟩
    · exact congrArg (fun t => NatTrans.app t d) (h s.pt s.π).exists.choose_spec
    · refine (h s.pt s.π).unique ?_ (h s.pt s.π).exists.choose_spec
      ext d
      exact hm d

/-- Agreement with Mathlib. An object `L` with a morphism of diagrams `ι` from `F` to the
constant diagram at `L` is the cocone of a `CategoryTheory.Limits.ColimitCocone F` exactly when
it is initial among such morphisms, as May says it: every morphism of diagrams `η` from `F` to
the constant diagram at an object `A` is `η̃ ∘ ι = η` for a unique map `η̃ : L ⟶ A` of `C`.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-colimit-2. -/
theorem colimit_agreement {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (F : Functor D C) (L : C) (ι : F ⟶ (Functor.const D).obj L) :
    (∃ t : ColimitCocone F, t.cocone = ⟨L, ι⟩) ↔
      ∀ (A : C) (η : F ⟶ (Functor.const D).obj A),
        ∃! η' : L ⟶ A, ι ≫ (Functor.const D).map η' = η := by
  constructor
  · rintro ⟨⟨c, hc⟩, ht⟩ A η
    replace ht : c = ⟨L, ι⟩ := ht
    subst ht
    refine ⟨hc.desc ⟨A, η⟩, ?_, ?_⟩
    · ext d
      exact hc.fac ⟨A, η⟩ d
    · intro m hm
      exact hc.uniq ⟨A, η⟩ m fun d => congrArg (fun t => NatTrans.app t d) hm
  · intro h
    refine ⟨⟨⟨L, ι⟩,
      { desc := fun s => (h s.pt s.ι).exists.choose
        fac := fun s d => ?_
        uniq := fun s m hm => ?_ }⟩, rfl⟩
    · exact congrArg (fun t => NatTrans.app t d) (h s.pt s.ι).exists.choose_spec
    · refine (h s.pt s.ι).unique ?_ (h s.pt s.ι).exists.choose_spec
      ext d
      exact hm d

/-- Agreement with Mathlib. `CategoryTheory.Limits.piObj f` is May's product indexed on the set
`β`: it is the limit of the diagram `Discrete.functor f` on `β` regarded as a discrete
category, and with the projections `Pi.π f b` it has the universal property of the product:
a family of maps `g b : A ⟶ f b` is that of a unique map `A ⟶ piObj f`. This set-indexed notion serves May's sentence, catalogued also as `ht-def-product-and-coproduct-2`; the
binary notion is pinned by `prod_agreement`.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-product-and-coproduct. -/
theorem piObj_agreement {C : Type u₂} [Category.{v₂} C] {β : Type w} (f : β → C)
    [HasProduct f] :
    piObj f = limit (Discrete.functor f) ∧
      ∀ (A : C) (g : ∀ b, A ⟶ f b), ∃! h : A ⟶ piObj f, ∀ b, h ≫ Pi.π f b = g b :=
  ⟨rfl, fun _ g => ⟨Pi.lift g, fun b => Pi.lift_π g b, fun _ hh =>
    Pi.hom_ext _ _ fun b => (hh b).trans (Pi.lift_π g b).symm⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.sigmaObj f` is May's coproduct indexed on the
set `β`: it is the colimit of the diagram `Discrete.functor f` on `β` regarded as a discrete
category, and with the inclusions `Sigma.ι f b` it has the universal property of the coproduct:
a family of maps `g b : f b ⟶ A` is that of a unique map `sigmaObj f ⟶ A`. This set-indexed
statement covers May's sentence; the binary notion is covered by `coprod_agreement`.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 16, pdf p. 24).
Catalogue: ht-def-product-and-coproduct. -/
theorem sigmaObj_agreement {C : Type u₂} [Category.{v₂} C] {β : Type w} (f : β → C)
    [HasCoproduct f] :
    sigmaObj f = colimit (Discrete.functor f) ∧
      ∀ (A : C) (g : ∀ b, f b ⟶ A), ∃! h : sigmaObj f ⟶ A, ∀ b, Sigma.ι f b ≫ h = g b :=
  ⟨rfl, fun _ g => ⟨Sigma.desc g, fun b => Sigma.ι_desc g b, fun _ hh =>
    Sigma.hom_ext _ _ fun b => (hh b).trans (Sigma.ι_desc g b).symm⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.prod X Y` (notation `X ⨯ Y`) is Davis–Kirk's
product of two objects: with the projections `prod.fst`, `prod.snd` it has the universal
property of the product, a pair of maps `f : A ⟶ X`, `g : A ⟶ Y` being that of a unique map
`A ⟶ X ⨯ Y`. It is the two-element case of `piObj`: the product of the family
`pairFunction X Y` on the two-element set `WalkingPair`, by definition.

Catalogue: ht-def-product-and-coproduct. -/
theorem prod_agreement {C : Type u₂} [Category.{v₂} C] (X Y : C) [hXY : HasBinaryProduct X Y] :
    (X ⨯ Y) = @piObj _ _ _ (pairFunction X Y) hXY ∧
      ∀ (A : C) (f : A ⟶ X) (g : A ⟶ Y),
        ∃! h : A ⟶ X ⨯ Y, h ≫ prod.fst = f ∧ h ≫ prod.snd = g :=
  ⟨rfl, fun _ f g => ⟨prod.lift f g, ⟨prod.lift_fst f g, prod.lift_snd f g⟩, fun _ hh =>
    prod.hom_ext (hh.1.trans (prod.lift_fst f g).symm) (hh.2.trans (prod.lift_snd f g).symm)⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.coprod X Y` (notation `X ⨿ Y`) is
Davis–Kirk's coproduct of two objects: with the inclusions `coprod.inl`, `coprod.inr` it has
the universal property of the coproduct, a pair of maps `f : X ⟶ A`, `g : Y ⟶ A` being that of
a unique map `X ⨿ Y ⟶ A`. It is the two-element case of `sigmaObj`: the coproduct of the family
`pairFunction X Y` on the two-element set `WalkingPair`, by definition.

Catalogue: ht-def-product-and-coproduct. -/
theorem coprod_agreement {C : Type u₂} [Category.{v₂} C] (X Y : C)
    [hXY : HasBinaryCoproduct X Y] :
    (X ⨿ Y) = @sigmaObj _ _ _ (pairFunction X Y) hXY ∧
      ∀ (A : C) (f : X ⟶ A) (g : Y ⟶ A),
        ∃! h : X ⨿ Y ⟶ A, coprod.inl ≫ h = f ∧ coprod.inr ≫ h = g :=
  ⟨rfl, fun _ f g => ⟨coprod.desc f g, ⟨coprod.inl_desc f g, coprod.inr_desc f g⟩, fun _ hh =>
    coprod.hom_ext (hh.1.trans (coprod.inl_desc f g).symm)
      (hh.2.trans (coprod.inr_desc f g).symm)⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.pushout f g` is May's pushout: it is the
colimit indexed on the span `Y ← X → Z`, the square of `f`, `g` and the two maps
`pushout.inl f g`, `pushout.inr f g` commutes, and a pair of maps `h`, `k` out of `Y` and `Z`
that agree on `X` is that of a unique map out of the pushout.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed pp. 16–17, pdf pp. 24–25).
Catalogue: ht-def-pushout-and-pullback. -/
theorem pushout_agreement {C : Type u₂} [Category.{v₂} C] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z)
    [HasPushout f g] :
    pushout f g = colimit (span f g) ∧ f ≫ pushout.inl f g = g ≫ pushout.inr f g ∧
      ∀ (W : C) (h : Y ⟶ W) (k : Z ⟶ W), f ≫ h = g ≫ k →
        ∃! l : pushout f g ⟶ W, pushout.inl f g ≫ l = h ∧ pushout.inr f g ≫ l = k :=
  ⟨rfl, pushout.condition, fun _ h k w => ⟨pushout.desc h k w,
    ⟨pushout.inl_desc h k w, pushout.inr_desc h k w⟩, fun _ hl =>
      pushout.hom_ext (hl.1.trans (pushout.inl_desc h k w).symm)
        (hl.2.trans (pushout.inr_desc h k w).symm)⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.pullback f g` is May's pullback: it is the
limit indexed on the cospan `X → Z ← Y`, the square of the two maps `pullback.fst f g`,
`pullback.snd f g` and `f`, `g` commutes, and a pair of maps `h`, `k` into `X` and `Y` that
agree in `Z` is that of a unique map into the pullback.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed pp. 16–17, pdf pp. 24–25).
Catalogue: ht-def-pushout-and-pullback. -/
theorem pullback_agreement {C : Type u₂} [Category.{v₂} C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    pullback f g = limit (cospan f g) ∧ pullback.fst f g ≫ f = pullback.snd f g ≫ g ∧
      ∀ (W : C) (h : W ⟶ X) (k : W ⟶ Y), h ≫ f = k ≫ g →
        ∃! l : W ⟶ pullback f g, l ≫ pullback.fst f g = h ∧ l ≫ pullback.snd f g = k :=
  ⟨rfl, pullback.condition, fun _ h k w => ⟨pullback.lift h k w,
    ⟨pullback.lift_fst h k w, pullback.lift_snd h k w⟩, fun _ hl =>
      pullback.hom_ext (hl.1.trans (pullback.lift_fst h k w).symm)
        (hl.2.trans (pullback.lift_snd h k w).symm)⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.coequalizer f g` is May's coequalizer: it is
the colimit indexed on the parallel pair `X ⇉ Y`, the map `coequalizer.π f g` out of `Y` takes
the same value after `f` and after `g`, and a map `k` out of `Y` with that property is that of
a unique map out of the coequalizer.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed pp. 16–17, pdf pp. 24–25).
Catalogue: ht-def-pushout-and-pullback. -/
theorem coequalizer_agreement {C : Type u₂} [Category.{v₂} C] {X Y : C} (f g : X ⟶ Y)
    [HasCoequalizer f g] :
    coequalizer f g = colimit (parallelPair f g) ∧
      f ≫ coequalizer.π f g = g ≫ coequalizer.π f g ∧
      ∀ (W : C) (k : Y ⟶ W), f ≫ k = g ≫ k →
        ∃! l : coequalizer f g ⟶ W, coequalizer.π f g ≫ l = k :=
  ⟨rfl, coequalizer.condition f g, fun _ k w => ⟨coequalizer.desc k w,
    coequalizer.π_desc k w, fun _ hl =>
      coequalizer.hom_ext (hl.trans (coequalizer.π_desc k w).symm)⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.equalizer f g` is May's equalizer: it is the
limit indexed on the parallel pair `X ⇉ Y`, the map `equalizer.ι f g` into `X` takes the same
value before `f` and before `g`, and a map `k` into `X` with that property is that of a unique
map into the equalizer.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed pp. 16–17, pdf pp. 24–25).
Catalogue: ht-def-pushout-and-pullback. -/
theorem equalizer_agreement {C : Type u₂} [Category.{v₂} C] {X Y : C} (f g : X ⟶ Y)
    [HasEqualizer f g] :
    equalizer f g = limit (parallelPair f g) ∧
      equalizer.ι f g ≫ f = equalizer.ι f g ≫ g ∧
      ∀ (W : C) (k : W ⟶ X), k ≫ f = k ≫ g →
        ∃! l : W ⟶ equalizer f g, l ≫ equalizer.ι f g = k :=
  ⟨rfl, equalizer.condition f g, fun _ k w => ⟨equalizer.lift k w,
    equalizer.lift_ι k w, fun _ hl =>
      equalizer.hom_ext (hl.trans (equalizer.lift_ι k w).symm)⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.HasLimits C` is May's ⸢complete⸣, read with
May's small `D` (small relative to the hom sets of `C`): every diagram `F` in `C` of shape a
category `D : Type v` with hom types in `Type v` has a limit in May's sense, an object `L` with
a morphism of diagrams `π : L ⟶ F` that is terminal among such morphisms.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 17, pdf p. 25).
Catalogue: ht-def-complete-category. -/
theorem hasLimits_agreement (C : Type u) [Category.{v} C] :
    HasLimits C ↔ ∀ (D : Type v) [SmallCategory D] (F : Functor D C),
      ∃ (L : C) (π : (Functor.const D).obj L ⟶ F),
        ∀ (A : C) (ε : (Functor.const D).obj A ⟶ F),
          ∃! ε' : A ⟶ L, (Functor.const D).map ε' ≫ π = ε := by
  constructor
  · intro _ D _ F
    exact ⟨_, _, (limit_agreement F (getLimitCone F).cone.pt (getLimitCone F).cone.π).1
      ⟨getLimitCone F, rfl⟩⟩
  · intro h
    refine ⟨fun D _ => ⟨fun F => ?_⟩⟩
    obtain ⟨L, π, hu⟩ := h D F
    obtain ⟨t, -⟩ := (limit_agreement F L π).2 hu
    exact ⟨⟨t⟩⟩

/-- Agreement with Mathlib. `CategoryTheory.Limits.HasColimits C` is May's ⸢cocomplete⸣, read
with May's small `D` (small relative to the hom sets of `C`): every diagram `F` in `C` of shape
a category `D : Type v` with hom types in `Type v` has a colimit in May's sense, an object `L`
with a morphism of diagrams `ι : F ⟶ L` that is initial among such morphisms.
Source (of the notion tested): May, A concise course in algebraic topology, Ch. 2 §6,
unnumbered (printed p. 17, pdf p. 25).
Catalogue: ht-def-complete-category. -/
theorem hasColimits_agreement (C : Type u) [Category.{v} C] :
    HasColimits C ↔ ∀ (D : Type v) [SmallCategory D] (F : Functor D C),
      ∃ (L : C) (ι : F ⟶ (Functor.const D).obj L),
        ∀ (A : C) (η : F ⟶ (Functor.const D).obj A),
          ∃! η' : L ⟶ A, ι ≫ (Functor.const D).map η' = η := by
  constructor
  · intro _ D _ F
    exact ⟨_, _, (colimit_agreement F (getColimitCocone F).cocone.pt
      (getColimitCocone F).cocone.ι).1 ⟨getColimitCocone F, rfl⟩⟩
  · intro h
    refine ⟨fun D _ => ⟨fun F => ?_⟩⟩
    obtain ⟨L, ι, hu⟩ := h D F
    obtain ⟨t, -⟩ := (colimit_agreement F L ι).2 hu
    exact ⟨⟨t⟩⟩

end CategoryTheory.Limits.BasicSanity

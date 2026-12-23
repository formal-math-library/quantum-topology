import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.CategoryTheory.MorphismProperty.ExternalProducts
import Canon.Lemmas.SimplicialPresheaf.External
import Mathlib

/-!
# Tests for the class of external products of objects with a class of maps

The members of `{A c ⊠ w}` are read at each object `j` as `A c (P j) ◁ w (Q j)`. For
representables in types, `Y_c ⊠ Y_f` is the map of representables `Y_(c, f)`, up to the
isomorphisms `Y_c ⊠ Y_b ≅ Y_(c, b)`. Over the one-object category, with the two-element set and
its negation, the class has exactly one member: negation of the second entry of a pair.

The three localizing sets of simplicial presheaves on `StCart × Γ × Δ^{×d}` are classes of this
kind: `S_Δ` consists of the maps `Y_c ⊠ φ_{a,b}` and `Y_c ⊠ (E ⟶ Y[0])` in each simplicial
direction, `S_Γ` of the maps `Y_c ⊠ t_{κ,ℓ}` and `Y_c ⊠ τ`, and `S_StCart` of the maps
`Y_c ⊠ i_{U,V}`, where `Y_c ⊠ w` pairs a map into the other coordinates with a simplex and applies
`w` to the simplex.
-/

namespace ExternalProductsSanity

open CategoryTheory MonoidalCategory Opposite
open scoped ExternalProduct

universe v v₁ u₁ u₂ u₃

section General

variable {J K K' V : Type*} [Category* J] [Category* K] [Category* K'] [Category* V]
  [MonoidalCategory V] (P : J ⥤ K) (Q : J ⥤ K') {ι : Type*} (A : ι → K ⥤ V)
  (W : MorphismProperty (K' ⥤ V))

/-- For an index `c` and a map `w : F ⟶ G` of `W`, the class holds a map from `(P, Q)^*(A c ⊠ F)`
to `(P, Q)^*(A c ⊠ G)` whose value at `j` is `A c (P j) ◁ w (Q j)`: the object is the left
factor, the map the right one. -/
theorem exists_externalProducts_app_eq (c : ι) {F G : K' ⥤ V} (w : F ⟶ G) (hw : W w) :
    ∃ g : P.prod' Q ⋙ (A c ⊠ F) ⟶ P.prod' Q ⋙ (A c ⊠ G),
      MorphismProperty.externalProducts P Q A W g ∧
        ∀ j, g.app j = (A c).obj (P.obj j) ◁ w.app (Q.obj j) := by
  refine ⟨_, MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk w, hw⟩⟩ : ι × {f : Arrow (K' ⥤ V) // W f.hom}), fun j => ?_⟩
  simp

/-- Every member of the class is of this form: at each `j` it is `A c (P j) ◁ w (Q j)` for one
index `c` and one map `w` of `W`. -/
theorem exists_app_eq_of_externalProducts {X Y : J ⥤ V} {g : X ⟶ Y}
    (hg : MorphismProperty.externalProducts P Q A W g) :
    ∃ (c : ι) (F G : K' ⥤ V) (w : F ⟶ G), W w ∧
      ∀ j, Arrow.mk (g.app j) = Arrow.mk ((A c).obj (P.obj j) ◁ w.app (Q.obj j)) := by
  obtain ⟨⟨c, ⟨w, hw⟩⟩⟩ := hg
  exact ⟨c, w.left, w.right, w.hom, hw, fun j => by simp⟩

/-- A larger class of maps gives a larger class of external products. -/
theorem externalProducts_mono {W W' : MorphismProperty (K' ⥤ V)} (h : W ≤ W') :
    MorphismProperty.externalProducts P Q A W ≤ MorphismProperty.externalProducts P Q A W' := by
  rintro X Y g ⟨⟨c, ⟨w, hw⟩⟩⟩
  exact MorphismProperty.ofHoms.mk
    (⟨c, ⟨w, h _ hw⟩⟩ : ι × {f : Arrow (K' ⥤ V) // W' f.hom})

/-- The empty class of maps gives the empty class. -/
theorem externalProducts_bot :
    MorphismProperty.externalProducts P Q A (⊥ : MorphismProperty (K' ⥤ V)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro X Y g ⟨⟨c, ⟨w, hw⟩⟩⟩
  exact hw.elim

/-- Without objects `A c` the class is empty. -/
theorem externalProducts_of_isEmpty [IsEmpty ι] :
    MorphismProperty.externalProducts P Q A W = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro X Y g ⟨⟨c, -⟩⟩
  exact isEmptyElim c

/-- The class for a union of two classes of maps is the union of the two classes. -/
theorem externalProducts_sup (W W' : MorphismProperty (K' ⥤ V)) :
    MorphismProperty.externalProducts P Q A (W ⊔ W') =
      MorphismProperty.externalProducts P Q A W ⊔ MorphismProperty.externalProducts P Q A W' := by
  refine le_antisymm ?_ (sup_le (externalProducts_mono P Q A le_sup_left)
    (externalProducts_mono P Q A le_sup_right))
  rintro X Y g ⟨⟨c, ⟨w, hw | hw⟩⟩⟩
  · exact Or.inl (MorphismProperty.ofHoms.mk
      (⟨c, ⟨w, hw⟩⟩ : ι × {f : Arrow (K' ⥤ V) // W f.hom}))
  · exact Or.inr (MorphismProperty.ofHoms.mk
      (⟨c, ⟨w, hw⟩⟩ : ι × {f : Arrow (K' ⥤ V) // W' f.hom}))

/-- Pulling a member back along a functor `R` gives a member of the class for `R ⋙ P` and
`R ⋙ Q`. -/
theorem externalProducts_whiskerLeft {I : Type*} [Category* I] (R : I ⥤ J) {X Y : J ⥤ V}
    {g : X ⟶ Y} (hg : MorphismProperty.externalProducts P Q A W g) :
    MorphismProperty.externalProducts (R ⋙ P) (R ⋙ Q) A W (R.whiskerLeft g) := by
  obtain ⟨p⟩ := hg
  exact MorphismProperty.ofHoms.mk p

end General

section Representable

variable {K : Type u₁} {K' : Type u₂} [Category.{v} K] [Category.{v} K']

/-- The maps of representables `Y_f`, for the maps `f` of `K'`. -/
def representableMaps (K' : Type u₂) [Category.{v} K'] : MorphismProperty (K' ⥤ Type v) :=
  .ofHoms fun f : Arrow K' => coyoneda.map f.hom.op

/-- `Y_c ⊠ Y_f ≅ Y_(c, f)`: for the representables of `K` and the maps of representables of `K'`,
pulled back along the two projections of `K × K'`, the class holds, up to isomorphism, the map of
representables of the pair `(𝟙 c, f)`. -/
theorem isoClosure_externalProducts_coyoneda (c : K) {b b' : K'} (f : b ⟶ b') :
    (MorphismProperty.externalProducts (CategoryTheory.Prod.fst K K')
      (CategoryTheory.Prod.snd K K') (fun c : K => coyoneda.obj (op c))
        (representableMaps K')).isoClosure (coyoneda.map (Prod.mkHom (𝟙 c) f).op) := by
  refine ⟨_, _, _, MorphismProperty.ofHoms.mk (⟨c, ⟨Arrow.mk (coyoneda.map f.op),
    MorphismProperty.ofHoms.mk (Arrow.mk f)⟩⟩ : K × {w : Arrow (K' ⥤ Type v) //
      representableMaps K' w.hom}), ⟨Arrow.isoMk (projExternalProductCoyonedaIso c b')
        (projExternalProductCoyonedaIso c b) ?_⟩⟩
  ext ⟨x, y⟩ ⟨g, h⟩
  exact Prod.ext (Category.id_comp g) rfl

/-- The maps of levelwise discrete representables, with values in `D ⥤ Type`. -/
def discreteRepresentableMaps (K' : Type u₂) [Category.{v} K'] (D : Type u₃) [Category.{v₁} D] :
    MorphismProperty (K' ⥤ D ⥤ Type v) :=
  .ofHoms fun f : Arrow K' => Functor.whiskerRight (coyoneda.map f.hom.op) (Functor.const D)

/-- The pull-back of `externalProductDiscreteCoreprIso` along the two projections of `K × K'`. -/
def projDiscreteIso (D : Type u₃) [Category.{v₁} D] (c : K) (b : K') :
    (CategoryTheory.Prod.fst K K').prod' (CategoryTheory.Prod.snd K K') ⋙
      ((coyoneda.obj (op c) ⋙ Functor.const D) ⊠ (coyoneda.obj (op b) ⋙ Functor.const D)) ≅
      coyoneda.obj (op ((c, b) : K × K')) ⋙ Functor.const D :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
    (by intros; rfl)

/-- The same with values in `D ⥤ Type` (simplicial sets, for `D = SimplexCategoryᵒᵖ`): for the
levelwise discrete representables and their maps, the class holds, up to isomorphism, the map of
levelwise discrete representables of the pair `(𝟙 c, f)`. -/
theorem isoClosure_externalProducts_discrete (D : Type u₃) [Category.{v₁} D] (c : K) {b b' : K'}
    (f : b ⟶ b') :
    (MorphismProperty.externalProducts (CategoryTheory.Prod.fst K K')
      (CategoryTheory.Prod.snd K K') (fun c : K => coyoneda.obj (op c) ⋙ Functor.const D)
        (discreteRepresentableMaps K' D)).isoClosure
          (Functor.whiskerRight (coyoneda.map (Prod.mkHom (𝟙 c) f).op) (Functor.const D)) := by
  refine ⟨_, _, _, MorphismProperty.ofHoms.mk (⟨c, ⟨Arrow.mk (Functor.whiskerRight
    (coyoneda.map f.op) (Functor.const D)), MorphismProperty.ofHoms.mk (Arrow.mk f)⟩⟩ :
      K × {w : Arrow (K' ⥤ D ⥤ Type v) // discreteRepresentableMaps K' D w.hom}),
        ⟨Arrow.isoMk (projDiscreteIso D c b') (projDiscreteIso D c b) ?_⟩⟩
  ext ⟨x, y⟩ d ⟨g, h⟩
  exact Prod.ext (Category.id_comp g) rfl

end Representable

section OnePoint

/-- The one-object category. -/
abbrev Pt : Type := Discrete PUnit.{1}

/-- The functor on the one-object category with value the two-element set. -/
abbrev boolFunctor : Pt ⥤ Type :=
  (Functor.const Pt).obj Bool

/-- Negation, as a map of `boolFunctor`. -/
abbrev notHom : boolFunctor ⟶ boolFunctor :=
  (Functor.const Pt).map (TypeCat.ofHom not)

/-- The class with the one member `notHom`. -/
abbrev notClass : MorphismProperty (Pt ⥤ Type) :=
  .ofHoms fun _ : Unit => notHom

/-- The functor with value the set of pairs, as the external product of `boolFunctor` with itself
pulled back along the diagonal. -/
abbrev pairFunctor : Pt ⥤ Type :=
  (𝟭 Pt).prod' (𝟭 Pt) ⋙ (boolFunctor ⊠ boolFunctor)

/-- Negation of the second entry of a pair. -/
def flipSecond : pairFunctor ⟶ pairFunctor where
  app _ := TypeCat.ofHom fun x : Bool × Bool => (x.1, !x.2)

/-- Negation of the first entry of a pair. -/
def flipFirst : pairFunctor ⟶ pairFunctor where
  app _ := TypeCat.ofHom fun x : Bool × Bool => (!x.1, x.2)

/-- `𝟙 ⊠ not` negates the second entry: it is in the class. -/
theorem externalProducts_flipSecond :
    MorphismProperty.externalProducts (𝟭 Pt) (𝟭 Pt) (fun _ : Unit => boolFunctor) notClass
      flipSecond := by
  have h : flipSecond = ((𝟭 Pt).prod' (𝟭 Pt)).whiskerLeft
      ((externalProductBifunctor Pt Pt Type).map (Prod.mkHom (𝟙 boolFunctor) notHom)) := by
    ext j ⟨x, y⟩
    rfl
  rw [h]
  exact MorphismProperty.ofHoms.mk (⟨(), ⟨Arrow.mk notHom, MorphismProperty.ofHoms.mk ()⟩⟩ :
    Unit × {w : Arrow (Pt ⥤ Type) // notClass w.hom})

/-- The class has no other member. -/
theorem externalProducts_iff {X Y : Pt ⥤ Type} (g : X ⟶ Y) :
    MorphismProperty.externalProducts (𝟭 Pt) (𝟭 Pt) (fun _ : Unit => boolFunctor) notClass g ↔
      Arrow.mk g = Arrow.mk flipSecond := by
  constructor
  · intro hg
    unfold MorphismProperty.externalProducts at hg
    rw [MorphismProperty.ofHoms_iff] at hg
    obtain ⟨⟨c, ⟨w, hw⟩⟩, hg⟩ := hg
    obtain ⟨i, hi⟩ := (MorphismProperty.ofHoms_iff _ _).1 hw
    obtain rfl : w = Arrow.mk notHom := hi
    exact hg
  · intro h
    have := externalProducts_flipSecond
    unfold MorphismProperty.externalProducts at this ⊢
    rw [MorphismProperty.ofHoms_iff] at this ⊢
    obtain ⟨i, hi⟩ := this
    exact ⟨i, h.trans hi⟩

/-- `not ⊠ 𝟙`, which negates the first entry, is not in the class: the map of `W` acts on the
right factor. -/
theorem not_externalProducts_flipFirst :
    ¬ MorphismProperty.externalProducts (𝟭 Pt) (𝟭 Pt) (fun _ : Unit => boolFunctor) notClass
      flipFirst := by
  rw [externalProducts_iff]
  intro h
  have h1 := Arrow.mk_injective _ _ h
  have h2 := congrArg (fun t : pairFunctor ⟶ pairFunctor => t.app ⟨⟨⟩⟩ (false, false)) h1
  have h3 : (true : Bool) = false := congrArg Prod.fst h2
  exact absurd h3 (by decide)

/-- The identity `𝟙 ⊠ 𝟙` is not in the class: the identity is not a map of `W`. -/
theorem not_externalProducts_id :
    ¬ MorphismProperty.externalProducts (𝟭 Pt) (𝟭 Pt) (fun _ : Unit => boolFunctor) notClass
      (𝟙 pairFunctor) := by
  rw [externalProducts_iff]
  intro h
  have h1 := Arrow.mk_injective _ _ h
  have h2 := congrArg (fun t : pairFunctor ⟶ pairFunctor => t.app ⟨⟨⟩⟩ (false, false)) h1
  have h3 : (false : Bool) = true := congrArg Prod.snd h2
  exact absurd h3 (by decide)

end OnePoint

section Localizing

open Limits SmoothMultisimplicialPresheaf

section DiscreteRepresentable

variable {J K K' : Type} [SmallCategory J] [SmallCategory K] [SmallCategory K'] (P : J ⥤ K)
  (Q : J ⥤ K') (W : MorphismProperty (K' ⥤ SSet.{0}))

/-- The map `Y_c ⊠ w` pulled back along `(P, Q)`, by its components: at `j` it is
`Y_c (P j) ◁ w (Q j)`, for `Y_c` the levelwise discrete representable of `c`. -/
def reprTensor (c : K) {F G : K' ⥤ SSet.{0}} (w : F ⟶ G) :
    P.prod' Q ⋙ (discreteCorepr c ⊠ F) ⟶ P.prod' Q ⋙ (discreteCorepr c ⊠ G) where
  app j := (discreteCorepr c).obj (P.obj j) ◁ w.app (Q.obj j)
  naturality j j' f := by
    simpa using ((P.prod' Q).whiskerLeft ((externalProductBifunctor K K' SSet.{0}).map
      (Prod.mkHom (𝟙 (discreteCorepr c)) w))).naturality f

/-- The members of the class for the levelwise discrete representables are the maps `Y_c ⊠ w`
with `w` in `W`. -/
theorem externalProducts_discreteCorepr_iff {X Y : J ⥤ SSet.{0}} (g : X ⟶ Y) :
    MorphismProperty.externalProducts P Q discreteCorepr W g ↔
      ∃ (c : K) (w : Arrow (K' ⥤ SSet.{0})), W w.hom ∧
        Arrow.mk g = Arrow.mk (reprTensor P Q c w.hom) := by
  have key : ∀ (c : K) (w : Arrow (K' ⥤ SSet.{0})), reprTensor P Q c w.hom =
      (P.prod' Q).whiskerLeft ((externalProductBifunctor K K' SSet.{0}).map
        (Prod.mkHom (𝟙 (discreteCorepr c)) w.hom)) := fun c w => by
    ext j : 2
    simp [reprTensor]
  constructor
  · rintro ⟨⟨c, ⟨w, hw⟩⟩⟩
    exact ⟨c, w, hw, by rw [key]⟩
  · rintro ⟨c, w, hw, h⟩
    unfold MorphismProperty.externalProducts
    rw [MorphismProperty.ofHoms_iff]
    exact ⟨⟨c, ⟨w, hw⟩⟩, h.trans (by rw [key])⟩

/-- For `w` in `W` the map `Y_c ⊠ w` is in the class. -/
theorem externalProducts_reprTensor (c : K) {F G : K' ⥤ SSet.{0}} (w : F ⟶ G) (hw : W w) :
    MorphismProperty.externalProducts P Q discreteCorepr W (reprTensor P Q c w) :=
  (externalProducts_discreteCorepr_iff P Q W _).2 ⟨c, Arrow.mk w, hw, rfl⟩

/-- A simplex of `(Y_c ⊠ F)(j)` is a pair of a map `c ⟶ P j` and a simplex of `F (Q j)`; the
member `Y_c ⊠ w` of the class keeps the first entry and applies `w` to the second. -/
theorem exists_externalProducts_app_app (c : K) {F G : K' ⥤ SSet.{0}} (w : F ⟶ G) (hw : W w) :
    ∃ g : P.prod' Q ⋙ (discreteCorepr c ⊠ F) ⟶ P.prod' Q ⋙ (discreteCorepr c ⊠ G),
      MorphismProperty.externalProducts P Q discreteCorepr W g ∧
        ∀ (j : J) (n : SimplexCategoryᵒᵖ) (f : c ⟶ P.obj j) (α : (F.obj (Q.obj j)).obj n),
          (g.app j).app n (f, α) = (f, (w.app (Q.obj j)).app n α) :=
  ⟨reprTensor P Q c w, externalProducts_reprTensor P Q W c w hw, fun _ _ _ _ => rfl⟩

/-- A levelwise discrete presheaf `Z`, pulled back along a full and essentially surjective
`(P, Q)`, sees every map of the class `{Y_c ⊠ w}` as a weak equivalence of mapping spaces as soon
as each `Z(c, -)` sees every map of `W` as a bijection on maps. -/
theorem weakEquivalences_mappingSpacePrecomp_of_externalProducts [(P.prod' Q).Full]
    [(P.prod' Q).EssSurj] (Z : K × K' ⥤ Type)
    (hW : ∀ (c : K) ⦃A B : K' ⥤ SSet.{0}⦄ (s : A ⟶ B), W s → Function.Bijective
      fun ψ : B ⟶ (CategoryTheory.Prod.sectR c K' ⋙ Z) ⋙ Functor.const SimplexCategoryᵒᵖ =>
        s ≫ ψ)
    ⦃X Y : J ⥤ SSet.{0}⦄ (f : X ⟶ Y)
    (hf : MorphismProperty.externalProducts P Q discreteCorepr W f) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp f
      ((P.prod' Q ⋙ Z) ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_of_externalProducts P Q Z W hW f hf

end DiscreteRepresentable

variable (ι : Type)

/-- `P` for `S_Δ` in the direction `k`: the `k`-th simplicial coordinate is forgotten. -/
noncomputable abbrev awayFrom (k : ι) : SmoothMultisimplicialIndex ι ⥤
    (CartesianSpaceᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ :=
  (𝟭 (CartesianSpaceᵒᵖ × FinPointed)).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op

/-- `Q` for `S_Δ` in the direction `k`: the `k`-th simplicial coordinate. -/
noncomputable abbrev along (k : ι) : SmoothMultisimplicialIndex ι ⥤ SimplexCategoryᵒᵖ :=
  CategoryTheory.Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
    (Pi.eval (fun _ => SimplexCategory) k).op

/-- The set `S_Δ` is the union, over the simplicial directions `k`, of the classes `{Y_c ⊠ w}`
with `w` one of the maps `φ_{a,b}` and `E ⟶ Y[0]` in the direction `k` and `c` an object of the
other factors. -/
theorem deltaLocalizers_eq_iSup_externalProducts :
    deltaLocalizers ι = ⨆ k : ι, MorphismProperty.externalProducts (awayFrom ι k) (along ι k)
      discreteCorepr SimplicialPresheaf.rezkLocalizingMaps :=
  rfl

/-- `S_Δ` consists of the maps `Y_c ⊠ φ_{a,b}` and `Y_c ⊠ (E ⟶ Y[0])` with the second factor in
the `k`-th simplicial direction, for all directions `k`, all objects `c` of the other factors and
all `a`, `b`. -/
theorem iSup_externalProducts_rezkLocalizingMaps_iff {X Y : SmoothMultisimplicialPresheaf ι}
    (g : X ⟶ Y) :
    (⨆ k : ι, MorphismProperty.externalProducts (awayFrom ι k) (along ι k) discreteCorepr
      SimplicialPresheaf.rezkLocalizingMaps) g ↔
      ∃ (k : ι) (c : (CartesianSpaceᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ),
        (∃ a b : ℕ, Arrow.mk g = Arrow.mk (reprTensor (awayFrom ι k) (along ι k) c
          (SimplicialPresheaf.deltaSegalLocalizer a b))) ∨
        Arrow.mk g = Arrow.mk (reprTensor (awayFrom ι k) (along ι k) c
          (SimplicialPresheaf.discrete.map
            (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso))) := by
  rw [MorphismProperty.iSup_iff]
  refine exists_congr fun k => ?_
  rw [externalProducts_discreteCorepr_iff]
  constructor
  · rintro ⟨c, w, hw | hw, h⟩
    · obtain ⟨⟨a, b⟩, hab⟩ := (MorphismProperty.ofHoms_iff _ _).1 hw
      obtain rfl : w = Arrow.mk (SimplicialPresheaf.deltaSegalLocalizer a b) := hab
      exact ⟨c, Or.inl ⟨a, b, h⟩⟩
    · obtain ⟨_, hx⟩ := (MorphismProperty.ofHoms_iff _ _).1 hw
      obtain rfl : w = Arrow.mk (SimplicialPresheaf.discrete.map
        (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)) := hx
      exact ⟨c, Or.inr h⟩
  · rintro ⟨c, ⟨a, b, h⟩ | h⟩
    · exact ⟨c, Arrow.mk (SimplicialPresheaf.deltaSegalLocalizer a b),
        Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)), h⟩
    · exact ⟨c, Arrow.mk (SimplicialPresheaf.discrete.map
        (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)),
        Or.inr (MorphismProperty.ofHoms.mk ()), h⟩

/-- `Y_c ⊠ φ_{a,b}` is in the class of the direction `k`, hence in `S_Δ`. -/
theorem externalProducts_reprTensor_deltaSegalLocalizer (k : ι)
    (c : (CartesianSpaceᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) (a b : ℕ) :
    MorphismProperty.externalProducts (awayFrom ι k) (along ι k) discreteCorepr
      SimplicialPresheaf.rezkLocalizingMaps (reprTensor (awayFrom ι k) (along ι k) c
        (SimplicialPresheaf.deltaSegalLocalizer a b)) :=
  externalProducts_reprTensor _ _ _ c _ (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))

/-- `Y_c ⊠ (E ⟶ Y[0])` is in the class of the direction `k`, hence in `S_Δ`. -/
theorem externalProducts_reprTensor_coherentIso (k : ι)
    (c : (CartesianSpaceᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) :
    MorphismProperty.externalProducts (awayFrom ι k) (along ι k) discreteCorepr
      SimplicialPresheaf.rezkLocalizingMaps (reprTensor (awayFrom ι k) (along ι k) c
        (SimplicialPresheaf.discrete.map
          (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso))) :=
  externalProducts_reprTensor _ _ _ c _ (Or.inr (MorphismProperty.ofHoms.mk ()))

/-- For `d = 0` there is no simplicial direction and the union `S_Δ` is empty. -/
theorem iSup_externalProducts_pempty :
    (⨆ k : PEmpty, MorphismProperty.externalProducts (awayFrom PEmpty k) (along PEmpty k)
      discreteCorepr SimplicialPresheaf.rezkLocalizingMaps) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro X Y g hg
  obtain ⟨k, -⟩ := (MorphismProperty.iSup_iff _ _).1 hg
  exact k.elim

/-- `P` for `S_Γ`: the coordinate in `Γ` is forgotten. -/
noncomputable abbrev awayFromGamma : SmoothMultisimplicialIndex ι ⥤
    CartesianSpaceᵒᵖ × (ι → SimplexCategory)ᵒᵖ :=
  (CategoryTheory.Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
    CategoryTheory.Prod.fst CartesianSpaceᵒᵖ FinPointed).prod'
      (CategoryTheory.Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ)

/-- `Q` for `S_Γ`: the coordinate in `Γ`. -/
noncomputable abbrev alongGamma : SmoothMultisimplicialIndex ι ⥤ FinPointed :=
  CategoryTheory.Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
    CategoryTheory.Prod.snd CartesianSpaceᵒᵖ FinPointed

/-- The set `S_Γ` is the class `{Y_c ⊠ w}` with `w` one of the maps `t_{κ,ℓ}` and `τ` and `c` an
object of the other factors. -/
theorem gammaLocalizers_eq_externalProducts :
    gammaLocalizers ι = MorphismProperty.externalProducts (awayFromGamma ι) (alongGamma ι)
      discreteCorepr GammaObject.localizingMaps :=
  rfl

/-- `S_Γ` consists of the maps `Y_c ⊠ t_{κ,ℓ}` and `Y_c ⊠ τ`, for all objects `c` of the other
factors and all `κ`, `ℓ`. -/
theorem externalProducts_gammaLocalizingMaps_iff {X Y : SmoothMultisimplicialPresheaf ι}
    (g : X ⟶ Y) :
    MorphismProperty.externalProducts (awayFromGamma ι) (alongGamma ι) discreteCorepr
      GammaObject.localizingMaps g ↔ ∃ c : CartesianSpaceᵒᵖ × (ι → SimplexCategory)ᵒᵖ,
        (∃ k l : ℕ, Arrow.mk g = Arrow.mk (reprTensor (awayFromGamma ι) (alongGamma ι) c
          (GammaObject.segalLocalizer k l))) ∨
        Arrow.mk g = Arrow.mk (reprTensor (awayFromGamma ι) (alongGamma ι) c
          (initial.to (GammaObject.representable.obj (op (FinPointed.of 0))))) := by
  rw [externalProducts_discreteCorepr_iff]
  constructor
  · rintro ⟨c, w, hw | hw, h⟩
    · obtain ⟨⟨k, l⟩, hkl⟩ := (MorphismProperty.ofHoms_iff _ _).1 hw
      obtain rfl : w = Arrow.mk (GammaObject.segalLocalizer k l) := hkl
      exact ⟨c, Or.inl ⟨k, l, h⟩⟩
    · obtain ⟨_, hx⟩ := (MorphismProperty.ofHoms_iff _ _).1 hw
      obtain rfl : w = Arrow.mk (initial.to (GammaObject.representable.obj
        (op (FinPointed.of 0)))) := hx
      exact ⟨c, Or.inr h⟩
  · rintro ⟨c, ⟨k, l, h⟩ | h⟩
    · exact ⟨c, Arrow.mk (GammaObject.segalLocalizer k l),
        Or.inl (MorphismProperty.ofHoms.mk ((k, l) : ℕ × ℕ)), h⟩
    · exact ⟨c, Arrow.mk (initial.to (GammaObject.representable.obj (op (FinPointed.of 0)))),
        Or.inr (MorphismProperty.ofHoms.mk ()), h⟩

/-- `Y_c ⊠ t_{κ,ℓ}` is in `S_Γ`. -/
theorem externalProducts_reprTensor_segalLocalizer (c : CartesianSpaceᵒᵖ × (ι → SimplexCategory)ᵒᵖ)
    (k l : ℕ) :
    MorphismProperty.externalProducts (awayFromGamma ι) (alongGamma ι) discreteCorepr
      GammaObject.localizingMaps (reprTensor (awayFromGamma ι) (alongGamma ι) c
        (GammaObject.segalLocalizer k l)) :=
  externalProducts_reprTensor _ _ _ c _ (Or.inl (MorphismProperty.ofHoms.mk ((k, l) : ℕ × ℕ)))

/-- `Y_c ⊠ τ` is in `S_Γ`. -/
theorem externalProducts_reprTensor_initial (c : CartesianSpaceᵒᵖ × (ι → SimplexCategory)ᵒᵖ) :
    MorphismProperty.externalProducts (awayFromGamma ι) (alongGamma ι) discreteCorepr
      GammaObject.localizingMaps (reprTensor (awayFromGamma ι) (alongGamma ι) c
        (initial.to (GammaObject.representable.obj (op (FinPointed.of 0))))) :=
  externalProducts_reprTensor _ _ _ c _ (Or.inr (MorphismProperty.ofHoms.mk ()))

/-- `P` for `S_StCart`: the coordinate in `StCart` is forgotten. -/
noncomputable abbrev awayFromCart : SmoothMultisimplicialIndex ι ⥤
    FinPointed × (ι → SimplexCategory)ᵒᵖ :=
  (CategoryTheory.Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
    CategoryTheory.Prod.snd CartesianSpaceᵒᵖ FinPointed).prod'
      (CategoryTheory.Prod.snd (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ)

/-- `Q` for `S_StCart`: the coordinate in `StCart`. -/
noncomputable abbrev alongCart : SmoothMultisimplicialIndex ι ⥤ CartesianSpaceᵒᵖ :=
  CategoryTheory.Prod.fst (CartesianSpaceᵒᵖ × FinPointed) (ι → SimplexCategory)ᵒᵖ ⋙
    CategoryTheory.Prod.fst CartesianSpaceᵒᵖ FinPointed

/-- The maps `i_{U,V}` from the Čech nerve of a good open cover `U` of `V` to `Y_V`. -/
def cechMaps : MorphismProperty (CartesianSpaceᵒᵖ ⥤ SSet.{0}) :=
  .ofHoms fun p : Σ V : CartesianSpace, {S // S ∈ CartesianSpace.goodOpenCover.coverings V} =>
    Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2

/-- The set `S_StCart` is the class `{Y_c ⊠ w}` with `w` one of the maps `i_{U,V}` and `c` an
object of the other factors. -/
theorem cartLocalizers_eq_externalProducts :
    cartLocalizers ι = MorphismProperty.externalProducts (awayFromCart ι) (alongCart ι)
      discreteCorepr cechMaps :=
  rfl

/-- `S_StCart` consists of the maps `Y_c ⊠ i_{U,V}`, for all objects `c` of the other factors,
all `V` and all good open covers `U` of `V`. -/
theorem externalProducts_cechMaps_iff {X Y : SmoothMultisimplicialPresheaf ι} (g : X ⟶ Y) :
    MorphismProperty.externalProducts (awayFromCart ι) (alongCart ι) discreteCorepr cechMaps g ↔
      ∃ (c : FinPointed × (ι → SimplexCategory)ᵒᵖ) (V : CartesianSpace) (U : Presieve V),
        U ∈ CartesianSpace.goodOpenCover.coverings V ∧
          Arrow.mk g = Arrow.mk (reprTensor (awayFromCart ι) (alongCart ι) c
            (Presheaf.cechNerveAugmentation fun i : U.uncurry => i.1.2)) := by
  rw [externalProducts_discreteCorepr_iff]
  constructor
  · rintro ⟨c, w, hw, h⟩
    obtain ⟨⟨V, ⟨U, hU⟩⟩, hx⟩ := (MorphismProperty.ofHoms_iff _ _).1 hw
    obtain rfl : w = Arrow.mk (Presheaf.cechNerveAugmentation fun i : U.uncurry => i.1.2) := hx
    exact ⟨c, V, U, hU, h⟩
  · rintro ⟨c, V, U, hU, h⟩
    exact ⟨c, Arrow.mk (Presheaf.cechNerveAugmentation fun i : U.uncurry => i.1.2),
      MorphismProperty.ofHoms.mk (⟨V, ⟨U, hU⟩⟩ :
        Σ V : CartesianSpace, {S // S ∈ CartesianSpace.goodOpenCover.coverings V}), h⟩

/-- `Y_c ⊠ i_{U,V}` is in `S_StCart`. -/
theorem externalProducts_reprTensor_cechNerveAugmentation
    (c : FinPointed × (ι → SimplexCategory)ᵒᵖ) (V : CartesianSpace) (U : Presieve V)
    (hU : U ∈ CartesianSpace.goodOpenCover.coverings V) :
    MorphismProperty.externalProducts (awayFromCart ι) (alongCart ι) discreteCorepr cechMaps
      (reprTensor (awayFromCart ι) (alongCart ι) c
        (Presheaf.cechNerveAugmentation fun i : U.uncurry => i.1.2)) :=
  externalProducts_reprTensor _ _ _ c _ (MorphismProperty.ofHoms.mk (⟨V, ⟨U, hU⟩⟩ :
    Σ V : CartesianSpace, {S // S ∈ CartesianSpace.goodOpenCover.coverings V}))

end Localizing

end ExternalProductsSanity

import Canon.CategoryTheory.Localization.Enriched.DiagramCategory
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Category.TopCat.Monoidal

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

/-- For a type `X`, `X₊` is `X` with one disjoint point adjoined, `X₊ ≃ Option X`, the
basepoint going to `none`. Catches a constant functor, a functor adjoining two points, and a
functor forgetting the added point. -/
theorem disjointBasepoint_types_equiv_option (X : Type u) :
    ∃ e : ((disjointBasepoint (Type u)).obj X).right ≃ Option X,
      e (((disjointBasepoint (Type u)).obj X).hom PUnit.unit) = none :=
  ⟨(Types.binaryCoproductIso X PUnit).toEquiv.trans (Equiv.optionEquivSumPUnit X).symm, by
    change (Equiv.optionEquivSumPUnit X).symm ((Types.binaryCoproductIso X PUnit).hom
      ((coprod.inr : PUnit.{u + 1} ⟶ X ⨿ PUnit.{u + 1}) PUnit.unit)) = none
    simp⟩

/-- Degenerate case: `S⁰ = *₊`, the disjoint-basepoint functor at the terminal type, has exactly
two points. -/
theorem disjointBasepoint_types_unit_card :
    Nat.card ((disjointBasepoint (Type u)).obj (𝟙_ (Type u))).right = 2 := by
  refine (Nat.card_congr (Types.binaryCoproductIso (𝟙_ (Type u)) (𝟙_ (Type u))).toEquiv).trans ?_
  rw [types_tensorUnit_def, Nat.card_sum, Nat.card_unique]

/-- Characterisation: `(−)_+ ⊣ U`, the disjoint-basepoint functor is left adjoint to the
forgetful functor `Under.forget (𝟙_ V) : V_* ⥤ V`, for any cartesian monoidal `V` with binary
coproducts. -/
theorem disjointBasepoint_adjunction (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [HasBinaryCoproducts V] : Nonempty (disjointBasepoint V ⊣ Under.forget (𝟙_ V)) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv v P :=
        { toFun f := coprod.inl ≫ f.right
          invFun g := Under.homMk (coprod.desc (g : v ⟶ P.right) P.hom) (coprod.inr_desc _ _)
          left_inv f := by
            ext
            apply coprod.hom_ext
            · exact coprod.inl_desc _ _
            · exact (coprod.inr_desc _ _).trans (Under.w f).symm
          right_inv g := coprod.inl_desc _ _ }
      homEquiv_naturality_left_symm := fun {_ _ Y} f g => Under.UnderMorphism.ext
        (coprod.hom_ext
          ((coprod.inl_desc _ _).trans
            ((congrArg (CategoryStruct.comp f) (coprod.inl_desc g Y.hom)).symm.trans
              (coprod.inl_map_assoc f (𝟙 _) _).symm))
          ((coprod.inr_desc _ _).trans ((coprod.inr_desc g Y.hom).symm.trans
            ((Category.id_comp _).symm.trans (coprod.inr_map_assoc f (𝟙 _) _).symm))))
      homEquiv_naturality_right f g := (Category.assoc _ _ _).symm }⟩

/-- Agreement with Mathlib: `(−)_+` is isomorphic to `Under.costar (𝟙_ V)` (`v ↦ * ⨿ v` based at
the left summand), by uniqueness of left adjoints to `Under.forget (𝟙_ V)`. -/
theorem disjointBasepoint_iso_costar (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [HasBinaryCoproducts V] : Nonempty (disjointBasepoint V ≅ Under.costar (𝟙_ V)) :=
  ⟨(disjointBasepoint_adjunction V).some.leftAdjointUniq (Under.costarAdjForget (𝟙_ V))⟩

/-- For a space `X`, `X₊` is homeomorphic to the disjoint union `X ⊕ *`, the basepoint
going to the added point `Sum.inr`. -/
theorem disjointBasepoint_topCat_homeomorph_sum (X : TopCat.{u}) :
    ∃ e : ((disjointBasepoint TopCat.{u}).obj X).right ≃ₜ X ⊕ 𝟙_ TopCat.{u},
      ∀ p : 𝟙_ TopCat.{u}, e (((disjointBasepoint TopCat.{u}).obj X).hom p) = Sum.inr p :=
  ⟨TopCat.homeoOfIso ((coprodIsCoprod X (𝟙_ TopCat.{u})).coconePointUniqueUpToIso
    (TopCat.binaryCofanIsColimit X (𝟙_ TopCat.{u}))), fun p =>
    ConcreteCategory.congr_hom ((coprodIsCoprod X (𝟙_ TopCat.{u})).comp_coconePointUniqueUpToIso_hom
      (TopCat.binaryCofanIsColimit X (𝟙_ TopCat.{u})) ⟨WalkingPair.right⟩) p⟩

end CategoryTheory

namespace HomotopicalAlgebra

variable {D : Type w} [SmallCategory D] {M : Type u} [Category.{v} M] [HomotopicalCategory M]
  {Q : LeftDeformation M} {R : RightDeformation M}

/-- Characterisation: the bar structure's left deformation at `F`, at `d`, is
`B(D, D, QF)(d) → QF(d) → F(d)`, and its right deformation is the pointwise `r : F(d) → RF(d)`. -/
theorem BarHomotopicalStructure.deformations_app (S : BarHomotopicalStructure D Q R)
    (F : D ⥤ M) (d : D) :
    (S.leftDeformation.ι.app F).app d =
        (S.augmentation.app (F ⋙ Q.functor)).app d ≫ Q.ι.app (F.obj d) ∧
      (S.rightDeformation.ι.app F).app d = R.ι.app (F.obj d) :=
  ⟨rfl, rfl⟩

/-- Hypothesis check: a bar resolution whose augmentation is a weak equivalence only on the
pointwise cofibrant replacements `F ⋙ Q` already gives a bar structure (the source's `ε` is a
weak equivalence on cofibrant diagrams, not on all). -/
theorem BarHomotopicalStructure.exists_of_augmentation (B : (D ⥤ M) ⥤ (D ⥤ M))
    (ε : B ⟶ 𝟭 (D ⥤ M))
    (h : ∀ (F : D ⥤ M) (d : D), weakEquivalences M ((ε.app (F ⋙ Q.functor)).app d)) :
    ∃ S : BarHomotopicalStructure D Q R, S.bar = B :=
  ⟨⟨B, ε, fun F => (weakEquivalences_functorCategory_iff D _).2 (h F)⟩, rfl⟩

/-- Degenerate case: the identity resolution is a bar structure for every `(Q, R)`, and its left
deformation is the pointwise `Q`. -/
theorem BarHomotopicalStructure.exists_id_leftDeformation :
    ∃ S : BarHomotopicalStructure D Q R, S.bar = 𝟭 _ ∧ S.leftDeformation = Q.pointwise D := by
  refine ⟨⟨𝟭 _, 𝟙 _, fun _ => (weakEquivalences (D ⥤ M)).id_mem _⟩, rfl, ?_⟩
  unfold BarHomotopicalStructure.leftDeformation
  congr 1
  ext F d
  exact Category.id_comp _

section TypeIso

/-- `Type` as a homotopical category whose weak equivalences are the isomorphisms. -/
local instance typesIsoHomotopicalCategory : HomotopicalCategory Type where
  weakEquivalences := MorphismProperty.isomorphisms _
  isMultiplicative := inferInstanceAs (MorphismProperty.isomorphisms _).IsMultiplicative
  twoOutOfSix := ⟨fun {_ _ _ _} f g h (hfg : IsIso (f ≫ g)) (hgh : IsIso (g ≫ h)) => by
    have : Mono g := mono_of_mono g h
    have : IsSplitEpi g := IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by
      rw [Category.assoc, IsIso.inv_hom_id]⟩
    have : IsIso g := isIso_of_mono_of_isSplitEpi g
    have : IsIso f := IsIso.of_isIso_comp_right f g
    have : IsIso h := IsIso.of_isIso_comp_left g h
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

variable {D : Type} [SmallCategory D]

/-- Non-instance: in `Type` with the isomorphisms as weak equivalences, a bar resolution cannot be
empty where `QF` is inhabited (the augmentation at `QF` must be a bijection); so, e.g., the
constant empty resolution is not a bar structure. -/
theorem BarHomotopicalStructure.nonempty_bar_obj_of_types {Q : LeftDeformation Type}
    {R : RightDeformation Type} (S : BarHomotopicalStructure D Q R) (F : D ⥤ Type) (d : D)
    (x : (F ⋙ Q.functor).obj d) : Nonempty ((S.bar.obj (F ⋙ Q.functor)).obj d) := by
  have h : IsIso ((S.augmentation.app (F ⋙ Q.functor)).app d) :=
    (weakEquivalences_functorCategory_iff D _).1 (S.weakEquivalence_augmentation_app F) d
  obtain ⟨y, _⟩ := ((isIso_iff_bijective _).1 h).2 x
  exact ⟨y⟩

end TypeIso

end HomotopicalAlgebra

noncomputable section

namespace HomotopicalAlgebra.BarCobarPrep

/-- The weak equivalences of `Set` with `Ho Set = {∅ ⟶ *}`: the maps `f : X ⟶ Y` with
`Y` nonempty only if `X` is. -/
def nonemptyEquivalences : MorphismProperty Type := fun X Y _ => Nonempty Y → Nonempty X

/-- `Set` with its (−1)-truncated homotopy theory is homotopical. -/
@[instance_reducible]
def setHomotopical : HomotopicalCategory Type where
  weakEquivalences := fun _ _ p => nonemptyEquivalences p
  isMultiplicative :=
    { id_mem := fun _ h => h
      comp_mem := fun _ _ hp hq hZ => hp (hq hZ) }
  twoOutOfSix := ⟨fun p q _ hpq hqr =>
    ⟨fun hY => hpq (Nonempty.map (fun b => q b) hY),
      fun hZ => let ⟨a⟩ := hpq hZ; ⟨p a⟩,
      fun hW => let ⟨b⟩ := hqr hW; ⟨q b⟩,
      fun hW => let ⟨b⟩ := hqr hW; hpq ⟨q b⟩⟩⟩

attribute [local instance] HomotopicalAlgebra.BarCobarPrep.setHomotopical

/-- The identity left deformation of `Set` (every set is cofibrant). -/
def idLeftDeformation : LeftDeformation Type where
  functor := 𝟭 _
  ι := 𝟙 _
  weakEquivalence_ι_app _ := fun h => h

/-- The identity right deformation of `Set` (every set is fibrant). -/
def idRightDeformation : RightDeformation Type where
  functor := 𝟭 _
  ι := 𝟙 _
  weakEquivalence_ι_app _ := fun h => h

variable {D : Type} [SmallCategory D]

/-- The 0-simplices `B₀(D(−, d), D, F) = ∐_e D(e, d) × F(e)` of the bar construction. -/
abbrev BarZero (F : D ⥤ Type) (d : D) : Type := Σ e : D, (e ⟶ d) × F.obj e

/-- The relation generated by the two faces `d₀, d₁ : B₁ ⇉ B₀`, which send a 1-simplex
`(g, f, x) ∈ D(e₁, d) × D(e₀, e₁) × F(e₀)` to `(g ≫ f, x)` and `(g, F(f)(x))`. -/
inductive BarRel (F : D ⥤ Type) (d : D) : BarZero F d → BarZero F d → Prop
  | face {e₀ e₁ : D} (f : e₀ ⟶ e₁) (g : e₁ ⟶ d) (x : F.obj e₀) :
      BarRel F d ⟨e₀, f ≫ g, x⟩ ⟨e₁, g, F.map f x⟩

/-- The Set-enriched two-sided bar construction `B(D, D, F)(d)`, the coequalizer of
`d₀, d₁ : B₁ ⇉ B₀`. -/
abbrev barObj (F : D ⥤ Type) (d : D) : Type := Quot (BarRel F d)

/-- `B(D, D, F)(d)` is functorial in `d` by postcomposition on the `D(e, d)` factor. -/
def barMapRight (F : D ⥤ Type) {d d' : D} (k : d ⟶ d') : barObj F d → barObj F d' :=
  Quot.lift (fun p => Quot.mk _ ⟨p.1, p.2.1 ≫ k, p.2.2⟩) (by
    rintro _ _ ⟨f, g, x⟩
    dsimp only
    rw [Category.assoc]
    exact Quot.sound (BarRel.face f (g ≫ k) x))

/-- `B(D, D, F)(d)` is functorial in `F` by acting on the `F(e)` factor. -/
def barMapLeft {F G : D ⥤ Type} (α : F ⟶ G) (d : D) : barObj F d → barObj G d :=
  Quot.lift (fun p => Quot.mk _ ⟨p.1, p.2.1, α.app p.1 p.2.2⟩) (by
    rintro _ _ ⟨f, g, x⟩
    dsimp only
    rw [NatTrans.naturality_apply]
    exact Quot.sound (BarRel.face f g (α.app _ x)))

/-- The diagram `B(D, D, F) : D ⥤ Set`. -/
def barDiagram (F : D ⥤ Type) : D ⥤ Type where
  obj d := barObj F d
  map k := TypeCat.ofHom (barMapRight F k)
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    induction p using Quot.ind
    simp [barMapRight]
  map_comp k k' := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    induction p using Quot.ind
    simp [barMapRight]

/-- The Set-enriched two-sided bar construction `F ↦ B(D, D, F)` as an endofunctor of
the diagram category. -/
def barFunctor : (D ⥤ Type) ⥤ (D ⥤ Type) where
  obj := barDiagram
  map α :=
    { app d := TypeCat.ofHom (barMapLeft α d)
      naturality _ _ k := by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        induction p using Quot.ind
        rfl }
  map_id F := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    induction p using Quot.ind
    rfl
  map_comp _ _ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    induction p using Quot.ind
    rfl

/-- The augmentation `B(D, D, F)(d) → F(d)`, `⟦e, g, x⟧ ↦ F(g)(x)`. -/
def barAugmentationApp (F : D ⥤ Type) (d : D) : barObj F d → F.obj d :=
  Quot.lift (fun p => F.map p.2.1 p.2.2) (by
    rintro _ _ ⟨f, g, x⟩
    simp)

/-- The augmentation `ε : B(D, D, −) ⟶ 𝟭` of the bar construction. -/
def barAugmentation : (barFunctor : (D ⥤ Type) ⥤ (D ⥤ Type)) ⟶ 𝟭 _ where
  app F :=
    { app d := TypeCat.ofHom (barAugmentationApp F d)
      naturality _ _ k := by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        induction p using Quot.ind with
        | mk a => exact Functor.map_comp_apply F a.2.1 k a.2.2 }
  naturality _ _ α := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    induction p using Quot.ind with
    | mk a => exact (NatTrans.naturality_apply α a.2.1 a.2.2).symm

/-- Helper (co-Yoneda): the augmentation of the Set-enriched bar construction is a bijection
`∫^e D(e, d) × F(e) ≅ F(d)`, with inverse `x ↦ ⟦d, 𝟙, x⟧`. -/
theorem bar_augmentation_bijective (F : D ⥤ Type) (d : D) :
    Function.Bijective (barAugmentationApp F d) := by
  refine ⟨fun p p' h => ?_, fun x => ⟨Quot.mk _ ⟨d, 𝟙 d, x⟩, by simp [barAugmentationApp]⟩⟩
  have key (p : barObj F d) : p = Quot.mk _ ⟨d, 𝟙 d, barAugmentationApp F d p⟩ := by
    induction p using Quot.ind with
    | mk q =>
      obtain ⟨e, g, x⟩ := q
      have := Quot.sound (BarRel.face (d := d) g (𝟙 d) x)
      simpa [barAugmentationApp] using this
  rw [key p, key p', h]

end HomotopicalAlgebra.BarCobarPrep

namespace HomotopicalAlgebra

open BarCobarPrep

attribute [local instance] BarCobarPrep.setHomotopical

/-- The bar `Set`-homotopical structure on `WalkingSpan ⥤ Set`: the Set-enriched two-sided bar
construction `B(D, D, −) = ∫^e D(e, −) × F(e)` with its augmentation, for the identity
deformations of `Set` with its (−1)-truncated homotopy theory.

Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
def setSpanBar_prepWitness :
    BarHomotopicalStructure WalkingSpan idLeftDeformation idRightDeformation where
  bar := barFunctor
  augmentation := barAugmentation
  weakEquivalence_augmentation_app _ d := fun ⟨x⟩ =>
    ⟨(bar_augmentation_bijective _ d).2 x |>.choose⟩

end HomotopicalAlgebra

end

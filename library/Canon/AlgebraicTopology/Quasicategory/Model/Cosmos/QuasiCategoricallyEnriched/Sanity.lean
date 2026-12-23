import Canon.AlgebraicTopology.Quasicategory.Model.Cosmos.QuasiCategoricallyEnriched
import Canon.AlgebraicTopology.Quasicategory.Model.Covariant
import Canon.AlgebraicTopology.SimplicialSet.Subdivision
import Canon.CategoryTheory.Limits.Weighted.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

universe v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
open scoped MonoidalCategory.ExternalProduct

namespace HomotopicalAlgebra

namespace QuasiCategoricallyEnrichedModelCategory

open SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- In a simplicially powered category `Map(B, X)` is terminal when `B` is initial.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
noncomputable def isTerminalSHomOfIsInitial [SimpliciallyPowered C] {B : C} (hB : IsInitial B)
    (X : C) : IsTerminal (sHom B X) := by
  let e : ∀ K : SSet.{v}, (K ⟶ sHom B X) ≃
      (B ⟶ (EnrichedCategory.Cotensored.nonempty_cotensor K X).some.obj) := fun K ↦
    ((ρ_ K).homCongr (Iso.refl (sHom B X))).symm.trans
      (((ihom.adjunction K).homEquiv (𝟙_ SSet.{v}) (sHom B X)).trans
        (((Iso.refl (𝟙_ SSet.{v})).homCongr
          ((EnrichedCategory.Cotensored.nonempty_cotensor K X).some.homIso B).symm).trans
          (eHomEquiv SSet.{v}).symm))
  exact IsTerminal.ofUniqueHom (fun K ↦ (e K).symm (hB.to _))
    (fun K _ ↦ (e K).injective (hB.hom_ext _ _))

/-- In a simplicially powered category `Map(A, T)` is terminal when `T` is terminal.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
noncomputable def isTerminalSHomOfIsTerminal [SimpliciallyPowered C] (A : C) {T : C}
    (hT : IsTerminal T) : IsTerminal (sHom A T) := by
  let e : ∀ K : SSet.{v}, (K ⟶ sHom A T) ≃
      ((EnrichedCategory.Tensored.nonempty_tensor K A).some.obj ⟶ T) := fun K ↦
    ((ρ_ K).homCongr (Iso.refl (sHom A T))).symm.trans
      (((ihom.adjunction K).homEquiv (𝟙_ SSet.{v}) (sHom A T)).trans
        (((Iso.refl (𝟙_ SSet.{v})).homCongr
          ((EnrichedCategory.Tensored.nonempty_tensor K A).some.homIso T).symm).trans
          (eHomEquiv SSet.{v}).symm))
  exact IsTerminal.ofUniqueHom (fun K ↦ (e K).symm (hT.from _))
    (fun K _ ↦ (e K).injective (hT.hom_ext _ _))

variable [ModelCategory C] [QuasiCategoricallyEnrichedModelCategory C]

/-- In a quasi-categorically enriched model category, `Map(A, -)` for `A` cofibrant sends
fibrations to Joyal fibrations and trivial fibrations to trivial fibrations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
theorem sHom_map_mem {A X Y : C} (hA : IsCofibrant A) (p : X ⟶ Y) (hp : Fibration p) :
    SSet.joyalFibrations (((sHomFunctor C).obj (op A)).map p) ∧
      (WeakEquivalence p →
        SSet.modelCategoryQuillen.I.rlp (((sHomFunctor C).obj (op A)).map p)) := by
  have hX := isTerminalSHomOfIsInitial (C := C) initialIsInitial X
  have hY := isTerminalSHomOfIsInitial (C := C) initialIsInitial Y
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor C) (initial.to A) p
  have : IsIso (((sHomFunctor C).obj (op (⊥_ C))).map p) := isIso_of_isTerminal hX hY _
  have : IsIso sq.snd := (inferInstance : IsIso (pullback.snd
    (((sHomFunctor C).obj (op (⊥_ C))).map p) (((sHomFunctor C).map (initial.to A).op).app Y)))
  have fac : sq.π ≫ sq.snd = ((sHomFunctor C).obj (op A)).map p := sq.π_snd
  have h := QuasiCategoricallyEnrichedModelCategory.leibniz (initial.to A) p hA hp
  unfold SSet.joyalFibrations at h ⊢
  rw [← fac]
  exact ⟨MorphismProperty.comp_mem _ _ _ h.1 (MorphismProperty.rlp_of_isIso _ _),
    fun hw ↦ MorphismProperty.comp_mem _ _ _ (h.2 (Or.inr hw))
      (MorphismProperty.rlp_of_isIso _ _)⟩

/-- In a quasi-categorically enriched model category the mapping space `Map(A, X)` from a
cofibrant to a fibrant object is fibrant in the Joyal model structure (a quasi-category).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
theorem joyalFibrations_terminal_from_sHom {A X : C} (hA : IsCofibrant A) (hX : IsFibrant X) :
    SSet.joyalFibrations (terminal.from (sHom A X)) := by
  have hT := isTerminalSHomOfIsTerminal A (terminalIsTerminal (C := C))
  have fac : terminal.from (sHom A X) = ((sHomFunctor C).obj (op A)).map (terminal.from X) ≫
      terminal.from (sHom A (⊤_ C)) := terminal.hom_ext _ _
  have h := (sHom_map_mem hA _ hX).1
  unfold SSet.joyalFibrations at h ⊢
  rw [fac]
  exact MorphismProperty.comp_mem _ _ _ h
    (@MorphismProperty.rlp_of_isIso _ _ _ _ _ _ (isIso_of_isTerminal hT terminalIsTerminal _))

end QuasiCategoricallyEnrichedModelCategory

namespace QuasiCategoricallyEnrichedFibrantObject

open SimplicialCategory QuasiCategoricallyEnrichedModelCategory

variable {C : Type u} [Category.{v} C] [ModelCategory C] [SimplicialCategory C]
  [QuasiCategoricallyEnrichedModelCategory C]

/-- Every object `X` of the category of fibrant objects has `Map(A, X)` Joyal fibrant for every
cofibrant `A` of the ambient model category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem joyalFibrations_terminal_from_sHom_obj {A : C} (hA : IsCofibrant A)
    (X : QuasiCategoricallyEnrichedFibrantObject C) :
    SSet.joyalFibrations (terminal.from (sHom A X.obj)) :=
  joyalFibrations_terminal_from_sHom hA X.property

/-- A fibration `p` of the category of fibrant objects is a fibration of `C`, so `Map(A, p)` is a
Joyal fibration for every cofibrant `A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem joyalFibrations_sHom_map {A : C} (hA : IsCofibrant A)
    {X Y : QuasiCategoricallyEnrichedFibrantObject C} (p : X ⟶ Y) (hp : Fibration p) :
    SSet.joyalFibrations (((sHomFunctor C).obj (op A)).map p.hom) :=
  (sHom_map_mem hA p.hom ⟨hp.mem⟩).1

/-- A map of the category of fibrant objects is a fibration iff its underlying map is a
fibration of `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem fibration_iff_hom {X Y : QuasiCategoricallyEnrichedFibrantObject C} (f : X ⟶ Y) :
    Fibration f ↔ Fibration f.hom := by
  rw [HomotopicalAlgebra.fibration_iff, HomotopicalAlgebra.fibration_iff]
  rfl

/-- A map of the category of fibrant objects is a weak equivalence iff it is one of `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem weakEquivalence_iff_hom {X Y : QuasiCategoricallyEnrichedFibrantObject C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ WeakEquivalence f.hom :=
  weakEquivalence_iff_of_objectProperty _ f

end QuasiCategoricallyEnrichedFibrantObject

end HomotopicalAlgebra

namespace QuasicategoryModelCosmosSanity

noncomputable section Degenerate

open SimplicialCategory CartesianMonoidalCategory MorphismProperty

attribute [local instance high] FunctorToTypes.monoidalClosed

/-- The one-object, one-morphism category (the degenerate parameter).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
abbrev Pt : Type := Discrete PUnit.{1}

/-- The unique morphism of `Pt`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def pHom (X Y : Pt) : X ⟶ Y := Discrete.eqToHom (Subsingleton.elim _ _)

instance : CategoryWithWeakEquivalences Pt := ⟨⊤⟩
instance : CategoryWithCofibrations Pt := ⟨⊤⟩
instance : CategoryWithFibrations Pt := ⟨⊤⟩

/-- The limit cone of a diagram in `Pt`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def ptCone {J : Type} [SmallCategory J] (F : J ⥤ Pt) : LimitCone F where
  cone := ⟨⟨⟨⟩⟩, ⟨fun _ ↦ pHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  isLimit := ⟨fun _ ↦ pHom _ _, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The colimit cocone of a diagram in `Pt`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def ptCocone {J : Type} [SmallCategory J] (F : J ⥤ Pt) : ColimitCocone F where
  cocone := ⟨⟨⟨⟩⟩, ⟨fun _ ↦ pHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  isColimit := ⟨fun _ ↦ pHom _ _, fun _ _ ↦ Subsingleton.elim _ _,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

instance : HasFiniteLimits Pt :=
  ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptCone F⟩⟩⟩⟩
instance : HasFiniteColimits Pt :=
  ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptCocone F⟩⟩⟩⟩

/-- The lift in a square of `Pt`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def ptLift {A B X Y : Pt} (i : A ⟶ B) (p : X ⟶ Y) (sq : CommSq (pHom A X) i p (pHom B Y)) :
    sq.LiftStruct where
  l := pHom _ _
  fac_left := Subsingleton.elim _ _
  fac_right := Subsingleton.elim _ _

instance {A B X Y : Pt} (i : A ⟶ B) (p : X ⟶ Y) : HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    obtain rfl := Subsingleton.elim f (pHom _ _)
    obtain rfl := Subsingleton.elim g (pHom _ _)
    exact ⟨⟨ptLift i p sq⟩⟩

/-- The factorisation `f = f ≫ 𝟙` in `Pt`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def ptFact (W₁ W₂ : MorphismProperty Pt) (h₁ : ∀ X : Pt, W₁ (𝟙 X)) (h₂ : ∀ X : Pt, W₂ (𝟙 X))
    {X Y : Pt} (f : X ⟶ Y) : W₁.MapFactorizationData W₂ f where
  Z := Y
  i := f
  p := 𝟙 Y
  hi := by obtain rfl : X = Y := Subsingleton.elim _ _; rw [Subsingleton.elim f (𝟙 _)]; exact h₁ _
  hp := h₂ _

instance : (trivialCofibrations Pt).HasFactorization (fibrations Pt) :=
  ⟨fun f ↦ ⟨ptFact _ _ (fun _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ trivial) f⟩⟩

instance : (cofibrations Pt).HasFactorization (trivialFibrations Pt) :=
  ⟨fun f ↦ ⟨ptFact _ _ (fun _ ↦ trivial) (fun _ ↦ ⟨trivial, trivial⟩) f⟩⟩

instance : ModelCategory Pt where
  cm2 := by
    change (⊤ : MorphismProperty Pt).HasTwoOutOfThreeProperty
    exact { comp_mem := fun _ _ _ _ ↦ trivial, of_postcomp := fun _ _ _ _ ↦ trivial
            of_precomp := fun _ _ _ _ ↦ trivial }
  cm3a := ⟨fun _ _ ↦ by constructor⟩
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩

instance : EnrichedCategory SSet.{0} Pt where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

/-- Every mapping space of `Pt` is `Δ[0]`, terminal.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def isTerminal_eHom (X Y : Pt) : IsTerminal (X ⟶[SSet.{0}] Y) := isTerminalTensorUnit

/-- Maps into a mapping space of `Pt` are equal.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
theorem eHom_ext {Z : SSet.{0}} {X Y : Pt} (f g : Z ⟶ (X ⟶[SSet.{0}] Y)) : f = g :=
  (isTerminal_eHom X Y).hom_ext f g

instance : SimplicialCategory Pt where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ pHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ eHom_ext _ _⟩
  homEquiv_id _ := eHom_ext _ _
  homEquiv_comp _ _ := eHom_ext _ _

/-- An internal hom into a terminal simplicial set is terminal.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def isTerminal_ihom (v : SSet.{0}) {T : SSet.{0}} (h : IsTerminal T) :
    IsTerminal ((ihom v).obj T) :=
  IsTerminal.isTerminalObj (ihom v) T h

/-- Tensors `v ⊗ m = m` in `Pt`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def ptTensor (v : SSet.{0}) (m : Pt) : EnrichedTensor SSet.{0} v m where
  obj := m
  unit := toUnit _
  isIso_comparison n :=
    isIso_of_isTerminal (isTerminal_eHom m n) (isTerminal_ihom v (isTerminal_eHom m n)) _

/-- Cotensors `n^v = n` in `Pt`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def ptCotensor (v : SSet.{0}) (n : Pt) : EnrichedCotensor SSet.{0} v n where
  obj := n
  counit := toUnit _
  isIso_comparison m :=
    isIso_of_isTerminal (isTerminal_eHom m n) (isTerminal_ihom v (isTerminal_eHom m n)) _

instance : SimpliciallyPowered Pt where
  nonempty_tensor v m := ⟨ptTensor v m⟩
  nonempty_cotensor v n := ⟨ptCotensor v n⟩

/-- A pullback of terminal simplicial sets is terminal.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
def isTerminal_pullback {A B C : SSet.{0}} (f : A ⟶ C) (g : B ⟶ C) (hA : IsTerminal A)
    (hB : IsTerminal B) (hC : IsTerminal C) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Z ↦ pullback.lift (hA.from Z) (hB.from Z) (hC.hom_ext _ _))
    (fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _))

/-- Every Leibniz map `Map(B, X) ⟶ Map(A, X) ×_{Map(A, Y)} Map(B, Y)` of `Pt` is an
isomorphism.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
theorem isIso_leibniz {A B X Y : Pt} (i : A ⟶ B) (p : X ⟶ Y) :
    IsIso (Functor.PullbackObjObj.ofHasPullback (SimplicialCategory.sHomFunctor Pt) i p).π :=
  isIso_of_isTerminal (isTerminal_eHom B X)
    (isTerminal_pullback _ _ (isTerminal_eHom A X) (isTerminal_eHom B Y) (isTerminal_eHom A Y)) _

/-- Degenerate case: the one-object category `Pt` (every map a cofibration, fibration and weak
equivalence; `Map(X, Y) = Δ[0]`) is a quasi-categorically enriched model category: every Leibniz
map is an isomorphism, hence a Joyal fibration and a trivial fibration.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
instance ptQuasiCategoricallyEnriched : QuasiCategoricallyEnrichedModelCategory Pt where
  leibniz _ _ _ _ i p _ _ := by
    have := isIso_leibniz i p
    exact ⟨MorphismProperty.rlp_of_isIso _ _, fun _ ↦ MorphismProperty.rlp_of_isIso _ _⟩

/-- Degenerate case: the category of fibrant objects of `Pt` has an object, and every one of its
maps is a fibration and a weak equivalence.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem fibrantObject_pt :
    Nonempty (QuasiCategoricallyEnrichedFibrantObject Pt) ∧
      ∀ {X Y : QuasiCategoricallyEnrichedFibrantObject Pt} (f : X ⟶ Y),
        Fibration f ∧ WeakEquivalence f :=
  ⟨⟨⟨⟨⟨⟩⟩, ⟨trivial⟩⟩⟩, fun _ ↦ ⟨⟨trivial⟩, ⟨trivial⟩⟩⟩

end Degenerate

noncomputable section IsoFibrations

open SimplicialCategory MorphismProperty Functor

/-- Restriction in `Map(X, Y)` along `g : d ⟶ e` precomposes the index with `g`.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §6,
examples after Definition 6.2 (`sSet` over itself); Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.3.1; Riehl, Homotopy coherent structures, arXiv:1801.07404.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem functorHom_map_app {X Y : SSet.{v}} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{v}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

/-- Functoriality of a simplicial set on elements.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733 (`sSet` over itself).
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem sSet_map_comp_apply (X : SSet.{v}) {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : X.obj a) : X.map (f ≫ g) x = X.map g (X.map f x) := by
  simp

/-- A simplicial set sends identities to identities, on elements.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733 (`sSet` over itself).
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem sSet_map_id_apply (X : SSet.{v}) {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  simp

section Tensor

variable (K X : SSet.{v})

/-- The unit `K ⟶ Map(X, X × K)` of the tensor of `K` and `X` in `sSet`: a `k`-simplex `a`
goes to the map `x ↦ (x, a)` (restricted along the index).
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §6,
examples after Definition 6.2 (`sSet` over itself); Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.3.1; Riehl, Homotopy coherent structures, arXiv:1801.07404.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
def sSetTensorUnit : K ⟶ EnrichedCategory.Hom (V := SSet.{v}) X (X ⊗ K) where
  app k := ↾fun a =>
    { app := fun d f => ↾fun x => (x, K.map f a)
      naturality := by
        intro d e g f
        ext x
        exact Prod.ext rfl (sSet_map_comp_apply K f g a) }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext x
    exact Prod.ext rfl (sSet_map_comp_apply K f g a).symm

/-- The tensor comparison `Map(X × K, Y) ⟶ [K, Map(X, Y)]` is currying, on elements.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §6,
examples after Definition 6.2 (`sSet` over itself); Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.3.1; Riehl, Homotopy coherent structures, arXiv:1801.07404.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem sSetTensorComparison_apply (Y : SSet.{v}) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((tensorComparison SSet.{v} (sSetTensorUnit K X) Y).app k φ).app d f a).app e g x) =
      φ.app e (f ≫ g) (x, K.map g a) :=
  rfl

/-- The tensor comparison `Map(X × K, Y) ⟶ [K, Map(X, Y)]` is an isomorphism.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §6,
examples after Definition 6.2 (`sSet` over itself); Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.3.1; Riehl, Homotopy coherent structures, arXiv:1801.07404.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem isIso_sSetTensorComparison (Y : SSet.{v}) :
    IsIso (tensorComparison SSet.{v} (sSetTensorUnit K X) Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro d f
    ext ⟨x, a⟩
    have := congrArg (fun ψ => (ψ.app d f a).app d (𝟙 d) x) h
    simp [sSetTensorComparison_apply] at this
    exact this
  · intro ψ
    refine ⟨{ app := fun d f => ↾fun p => (ψ.app d f p.2).app d (𝟙 d) p.1, naturality := ?_ }, ?_⟩
    · intro d e g f
      ext ⟨x, a⟩
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      have h2 := ConcreteCategory.congr_hom ((ψ.app d f a).naturality g (𝟙 d)) x
      dsimp at h1 h2 ⊢
      change ((ψ.app e (f ≫ g)) (K.map g a)).app e (𝟙 e) (X.map g x) = _
      rw [h1, functorHom_map_app, Category.comp_id]
      rw [Category.id_comp] at h2
      exact h2
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change ((ψ.app e (f ≫ g)) (K.map g a)).app e (𝟙 e) x = _
      rw [h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The tensor `K ⊗ X = X × K` in `sSet` over itself.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §6,
examples after Definition 6.2 (`sSet` over itself); Riehl–Verity, ∞-Cosmoi for Lean (blueprint),
Definition 1.3.1; Riehl, Homotopy coherent structures, arXiv:1801.07404.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
def sSetTensor : EnrichedTensor SSet.{v} K X where
  obj := X ⊗ K
  unit := sSetTensorUnit K X
  isIso_comparison := isIso_sSetTensorComparison K X

end Tensor

section Cotensor

variable (K Y : SSet.{v})

/-- The counit `K ⟶ Map([K, Y], Y)` of the cotensor of `Y` by `K` in `sSet`: evaluation at a
simplex of `K`.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733 (`sSet` over itself).
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
def sSetCotensorCounit :
    K ⟶ EnrichedCategory.Hom (V := SSet.{v}) (EnrichedCategory.Hom (V := SSet.{v}) K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ↾fun χ => χ.app d (𝟙 d) (K.map f a)
      naturality := by
        intro d e g f
        ext χ
        have h := ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        dsimp at h ⊢
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = _
        rw [Category.comp_id, sSet_map_comp_apply, ← h, Category.id_comp] }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext χ
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [sSet_map_comp_apply]

variable {K Y} in
/-- An element of `Map(X, [K, Y])` is recovered from its image under the cotensor comparison
`Map(X, [K, Y]) ⟶ [K, Map(X, Y)]`.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733 (`sSet` over itself).
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem sSetCotensorComparison_recover (X : SSet.{v}) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{v}) X
      (EnrichedCategory.Hom (V := SSet.{v}) K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    (φ.app e h x).app d' g' b =
      ((((cotensorComparison SSet.{v} (sSetCotensorCounit K Y) X).app k φ).app d' (h ≫ g')
        b).app d' (𝟙 d') (X.map g' x)) := by
  have h1 := ConcreteCategory.congr_hom (φ.naturality g' h) x
  dsimp at h1
  change _ = (φ.app d' ((h ≫ g') ≫ 𝟙 d') (X.map g' x)).app d' (𝟙 d') (K.map (𝟙 d') b)
  rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` is an isomorphism.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733 (`sSet` over itself).
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem isIso_sSetCotensorComparison (X : SSet.{v}) :
    IsIso (cotensorComparison SSet.{v} (sSetCotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro e h'
    ext x
    apply functorHom_ext
    intro d' g'
    ext b
    exact (sSetCotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => (ψ.app d' (h' ≫ g') b).app d' (𝟙 d') (X.map g' x)) h).trans
        (sSetCotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    refine ⟨
      { app e h := ↾fun x =>
          { app d' g' := ↾fun b => (ψ.app d' (h ≫ g') b).app d' (𝟙 d') (X.map g' x)
            naturality := ?_ }
        naturality := ?_ }, ?_⟩
    · intro d' d'' g'' g'
      ext b
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
      have h2 := ConcreteCategory.congr_hom ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
        (X.map g' x)
      dsimp at h1 h2
      change (ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'') (X.map (g' ≫ g'') x) = _
      rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id, sSet_map_comp_apply]
      rw [Category.id_comp] at h2
      exact h2
    · intro e e' g h
      ext x
      apply functorHom_ext
      intro d' g'
      ext b
      change (ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d') (X.map g' (X.map g x)) =
        (ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d') (X.map (g ≫ g') x)
      rw [Category.assoc, sSet_map_comp_apply]
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e) (X.map (𝟙 e) x) = _
      rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The cotensor `Y^K = [K, Y]` in `sSet` over itself.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733 (`sSet` over itself).
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
def sSetCotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := sSetCotensorCounit K Y
  isIso_comparison := isIso_sSetCotensorComparison K Y

end Cotensor

/-- Any simplicially powered model category whose fibrations are isomorphisms is
quasi-categorically enriched: every Leibniz map `Map(B, X) ⟶ Map(A, X) ×_{Map(A, Y)} Map(B, Y)`
has `p` invertible, so it is an isomorphism.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem quasiCategoricallyEnriched_of_fibration_isIso (C : Type u) [Category.{v} C]
    [ModelCategory C] [SimplicialCategory C] [SimpliciallyPowered C]
    (h : ∀ {X Y : C} (p : X ⟶ Y), Fibration p → IsIso p) :
    QuasiCategoricallyEnrichedModelCategory C where
  leibniz A B X Y i p _ hp := by
    have := h p hp
    let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor C) i p
    have : IsIso sq.snd := (inferInstance : IsIso (pullback.snd
      (((sHomFunctor C).obj (op A)).map p) (((sHomFunctor C).map i.op).app Y)))
    have : IsIso sq.π := by
      have e : sq.π ≫ sq.snd = ((sHomFunctor C).obj (op B)).map p := sq.π_snd
      have : IsIso (sq.π ≫ sq.snd) := by rw [e]; infer_instance
      exact IsIso.of_isIso_comp_right sq.π sq.snd
    exact ⟨MorphismProperty.rlp_of_isIso _ _, fun _ ↦ MorphismProperty.rlp_of_isIso _ _⟩

/-- `SSet` with the degenerate model structure: every map a weak equivalence and a cofibration,
the fibrations the isomorphisms; Mathlib's simplicial structure.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
def IsoFib : Type 1 := SSet.{0}

instance : Category.{0} IsoFib := inferInstanceAs (Category SSet.{0})
instance : SimplicialCategory IsoFib := inferInstanceAs (SimplicialCategory SSet.{0})
instance : SimpliciallyPowered IsoFib where
  nonempty_tensor K X := ⟨sSetTensor K X⟩
  nonempty_cotensor K Y := ⟨sSetCotensor K Y⟩
instance : CategoryWithWeakEquivalences IsoFib := ⟨⊤⟩
instance : CategoryWithCofibrations IsoFib := ⟨⊤⟩
instance : CategoryWithFibrations IsoFib := ⟨MorphismProperty.isomorphisms IsoFib⟩

/-- The factorisation `f = f ≫ 𝟙` in `IsoFib`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
def isoFibFact (W₁ W₂ : MorphismProperty IsoFib) (h₁ : ∀ (X Y : IsoFib) (f : X ⟶ Y), W₁ f)
    (h₂ : ∀ X : IsoFib, W₂ (𝟙 X)) {X Y : IsoFib} (f : X ⟶ Y) :
    W₁.MapFactorizationData W₂ f where
  Z := Y
  i := f
  p := 𝟙 Y
  hi := h₁ X Y f
  hp := h₂ Y

instance : ModelCategory IsoFib where
  cm1a := inferInstanceAs (HasFiniteLimits SSet.{0})
  cm1b := inferInstanceAs (HasFiniteColimits SSet.{0})
  cm2 := by
    change (⊤ : MorphismProperty IsoFib).HasTwoOutOfThreeProperty
    exact { comp_mem := fun _ _ _ _ ↦ trivial, of_postcomp := fun _ _ _ _ ↦ trivial
            of_precomp := fun _ _ _ _ ↦ trivial }
  cm3a := ⟨fun _ _ ↦ by constructor⟩
  cm3b := by
    change (MorphismProperty.isomorphisms IsoFib).IsStableUnderRetracts
    infer_instance
  cm3c := ⟨fun _ _ ↦ by constructor⟩
  cm4a i p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm4b i p _ hp _ := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨isoFibFact (trivialCofibrations IsoFib) (fibrations IsoFib)
    (fun _ _ _ ↦ ⟨by constructor, by constructor⟩)
    (fun X ↦ (inferInstance : IsIso (𝟙 X))) f⟩⟩
  cm5b := ⟨fun f ↦ ⟨isoFibFact (cofibrations IsoFib) (trivialFibrations IsoFib)
    (fun _ _ _ ↦ by constructor) (fun X ↦ ⟨(inferInstance : IsIso (𝟙 X)), by constructor⟩) f⟩⟩

/-- Degenerate case (every map a weak equivalence; not a model of the usual notion): `SSet`
with every map a weak equivalence and a cofibration and the isomorphisms as fibrations is a
quasi-categorically enriched model category, since every Leibniz map is an isomorphism.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.6; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
instance isoFibQuasiCategoricallyEnriched : QuasiCategoricallyEnrichedModelCategory IsoFib :=
  quasiCategoricallyEnriched_of_fibration_isIso IsoFib fun _ hp ↦ hp.mem

/-- Exclusion: in the degenerate structure `IsoFib` the initial object (the empty simplicial set)
is not fibrant, so no object of its category of fibrant objects is initial in `IsoFib`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem not_exists_isInitial_fibrantObject_isoFib :
    ¬ ∃ X : QuasiCategoricallyEnrichedFibrantObject IsoFib, Nonempty (IsInitial X.obj) := by
  rintro ⟨X, ⟨hX⟩⟩
  have hi : IsIso (terminal.from X.obj) := X.property.mem
  let E : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1}
  let g : (Δ[0] : IsoFib) ⟶ (E : IsoFib) :=
    terminal.from (Δ[0] : IsoFib) ≫ @CategoryTheory.inv _ _ _ _ (terminal.from X.obj) hi ≫
      hX.to (E : IsoFib)
  exact PEmpty.elim (NatTrans.app (F := (Δ[0] : SSet.{0})) (G := E) g (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0))

/-- Membership: in the degenerate structure `IsoFib` the terminal object is fibrant, so it is an
object of its category of fibrant objects.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, Completeness results for quasi-categories of algebras, arXiv:1401.6247.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
theorem exists_isTerminal_fibrantObject_isoFib :
    ∃ X : QuasiCategoricallyEnrichedFibrantObject IsoFib, Nonempty (IsTerminal X.obj) :=
  ⟨⟨⊤_ IsoFib, ⟨by
    change IsIso (terminal.from (⊤_ IsoFib))
    rw [show terminal.from (⊤_ IsoFib) = 𝟙 _ from terminal.hom_ext _ _]
    infer_instance⟩⟩, ⟨terminalIsTerminal⟩⟩

end IsoFibrations

end QuasicategoryModelCosmosSanity


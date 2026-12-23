import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sequence
import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sanity
import Canon.Lemmas.ComplementaryLemmas.Witnesses.JumpAtInfinity
import Canon.Lemmas.FoundationalLemmas.Spectrification.LocalizationBelowExistence
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.CoherentNerveYoneda
import Mathlib.Data.Countable.Small
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Bicategory

namespace SSet

open ExactSequenceSanity

/-- Characterisation: in an exact sequence of presentable stable ∞-categories, precomposition
with `g` reflects isomorphisms of colimit-preserving functors. -/
theorem IsPresentableExactSequence.nonempty_iso {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : IsPresentableExactSequence.{w} f g) {E : SSet.{u}}
    (hE : IsPresentable.{w} E ∧ IsStableCategory E) {G G' : ((ihom C).obj E) _⦋0⦌}
    (hG : PreservesSmallColimits.{w} (homOfVertex G))
    (hG' : PreservesSmallColimits.{w} (homOfVertex G'))
    (e : (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G) ≅
      (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G')) :
    Nonempty (hoObj G ≅ hoObj G') :=
  h.universal.nonempty_iso hE hG hG' e

/-- Degenerate case: no exact sequence of presentable stable ∞-categories starts at the empty
∞-category. -/
theorem not_isPresentableExactSequence_of_empty {B C : SSet.{u}} (f : empty.{u} ⟶ B)
    (g : B ⟶ C) : ¬ IsPresentableExactSequence.{w} f g :=
  fun h => not_isStableCategory_empty h.isStable.1

/-- Characterisation: precomposition with the projection `B ⟶ B/A` reflects isomorphisms of
colimit-preserving functors out of `B/A`. -/
theorem PresentableVerdierQuotient.nonempty_iso {A B : SSet.{u}} {f : A ⟶ B}
    (Q : PresentableVerdierQuotient.{w} f) {E : SSet.{u}}
    (hE : IsPresentable.{w} E ∧ IsStableCategory E) {G G' : ((ihom Q.quotient).obj E) _⦋0⦌}
    (hG : PreservesSmallColimits.{w} (homOfVertex G))
    (hG' : PreservesSmallColimits.{w} (homOfVertex G'))
    (e : (hoFunctor.map ((pre Q.proj).app E)).toFunctor.obj (hoObj G) ≅
      (hoFunctor.map ((pre Q.proj).app E)).toFunctor.obj (hoObj G')) :
    Nonempty (hoObj G ≅ hoObj G') :=
  Q.isExact.nonempty_iso hE hG hG' e

/-- Degenerate case: a functor out of the empty ∞-category has no Verdier quotient. -/
theorem isEmpty_presentableVerdierQuotient_of_empty {B : SSet.{u}} (f : empty.{u} ⟶ B) :
    IsEmpty (PresentableVerdierQuotient.{w} f) :=
  ⟨fun Q => not_isPresentableExactSequence_of_empty f Q.proj Q.isExact⟩

/-- Degenerate case: no exact sequence in `Cat∞^ex(κ)` starts at the empty ∞-category. -/
theorem not_isExactSequence_of_empty (κ : Cardinal.{u}) {B C : SSet.{u + 1}}
    (f : empty.{u + 1} ⟶ B) (g : B ⟶ C) : ¬ IsExactSequence κ f g :=
  fun h => not_catExObj_empty κ h.1

/-- Characterisation: in an exact sequence `f` has a fully faithful, colimit-preserving
extension `Ind_κ(f)`. -/
theorem IsExactSequence.exists_ind {κ : Cardinal.{u}} {A B C : SSet.{u + 1}} {f : A ⟶ B}
    {g : B ⟶ C} (h : IsExactSequence κ f g) :
    ∃ (hκ : κ.IsRegular) (YA : YonedaEmbedding.{u} A) (YB : YonedaEmbedding.{u} B)
      (F : (indCategory A κ hκ : SSet) ⟶ indCategory B κ hκ),
      IsIndExtension YA YB κ hκ f F ∧ IsFullyFaithfulMap F ∧ PreservesSmallColimits.{u} F := by
  obtain ⟨-, -, -, -, -, hκ, YA, YB, _, F, _, hF, _, hFG⟩ := h
  exact ⟨hκ, YA, YB, F, hF, hFG.fullyFaithful, hFG.preserves.1⟩

/-- Characterisation: in a split-exact sequence `f` is a left adjoint. -/
theorem IsSplitExact.isLeftAdjointMap {κ : Cardinal.{u}} {A B C : SSet.{u + 1}} {f : A ⟶ B}
    {g : B ⟶ C} (h : IsSplitExact κ f g) : IsLeftAdjointMap f := by
  obtain ⟨-, hA, hB, _, _, _, _, _, ⟨adj, _⟩, _⟩ := h
  exact ⟨hA, hB, IsLeftAdjoint.mk adj⟩

/-- Characterisation: in a split-exact sequence `g` is a left adjoint. -/
theorem IsSplitExact.isLeftAdjointMap_right {κ : Cardinal.{u}} {A B C : SSet.{u + 1}}
    {f : A ⟶ B} {g : B ⟶ C} (h : IsSplitExact κ f g) : IsLeftAdjointMap g := by
  obtain ⟨-, _, hB, hC, _, _, _, _, _, ⟨adj, _⟩⟩ := h
  exact ⟨hB, hC, IsLeftAdjoint.mk adj⟩

/-- Degenerate case: no split-exact sequence starts at the empty ∞-category. -/
theorem not_isSplitExact_of_empty (κ : Cardinal.{u}) {B C : SSet.{u + 1}}
    (f : empty.{u + 1} ⟶ B) (g : B ⟶ C) : ¬ IsSplitExact κ f g :=
  fun h => not_isExactSequence_of_empty κ f g h.1

/-- Characterisation: under split-exactness the unit of EVERY adjunction `f ⊣ i'` in `QCat` is
invertible (right adjoints are unique up to isomorphism). -/
theorem IsSplitExact.isIso_unit {κ : Cardinal.{u}} {A B C : SSet.{u + 1}} {f : A ⟶ B}
    {g : B ⟶ C} (h : IsSplitExact κ f g) (hA : A.Quasicategory) (hB : B.Quasicategory)
    {i' : (⟨B, hB⟩ : QCat) ⟶ ⟨A, hA⟩}
    (adj : Bicategory.Adjunction (ObjectProperty.homMk f : (⟨A, hA⟩ : QCat) ⟶ ⟨B, hB⟩) i') :
    IsIso adj.unit := by
  obtain ⟨-, _, _, _, _, _, _, _, ⟨adj₀, hu⟩, -⟩ := h
  have key : adj.unit = (@asIso _ _ _ _ adj₀.unit hu ≪≫ Bicategory.whiskerLeftIso _
      (Bicategory.conjugateIsoEquiv adj₀ adj (Iso.refl _))).hom :=
    (unit_comp_conjugateEquiv adj₀ adj).symm
  rw [key]
  exact Iso.isIso_hom _

/-- Characterisation: under split-exactness the counit of EVERY adjunction `g ⊣ j'` in `QCat` is
invertible (right adjoints are unique up to isomorphism). -/
theorem IsSplitExact.isIso_counit {κ : Cardinal.{u}} {A B C : SSet.{u + 1}} {f : A ⟶ B}
    {g : B ⟶ C} (h : IsSplitExact κ f g) (hB : B.Quasicategory) (hC : C.Quasicategory)
    {j' : (⟨C, hC⟩ : QCat) ⟶ ⟨B, hB⟩}
    (adj : Bicategory.Adjunction (ObjectProperty.homMk g : (⟨B, hB⟩ : QCat) ⟶ ⟨C, hC⟩) j') :
    IsIso adj.counit := by
  obtain ⟨-, _, _, _, _, _, _, _, -, ⟨adj₀, hc⟩⟩ := h
  have key : adj.counit = (Bicategory.whiskerRightIso
      (Bicategory.conjugateIsoEquiv adj adj₀ (Iso.refl _)) _ ≪≫
        @asIso _ _ _ _ adj₀.counit hc).hom :=
    (conjugateEquiv_whiskerRight_comp_counit adj₀ adj).symm
  rw [key]
  exact Iso.isIso_hom _

/-- Characterisation: identities of split-exact diagrams are morphisms of `Split(Catex∞)`. -/
theorem SplitCatEx.morphisms_id (X : SplitCatEx.Obj.{u}.FullSubcategory) :
    SplitCatEx.morphisms (𝟙 X) := by
  obtain ⟨-, _, _, _, i, j, _, _, ⟨adj, _⟩, ⟨adj', _⟩⟩ := X.property
  exact ⟨ObjectProperty.homMk i, ObjectProperty.homMk i, ObjectProperty.homMk j,
    ObjectProperty.homMk j, ⟨adj⟩, ⟨adj⟩, ⟨adj'⟩, ⟨adj'⟩,
    ⟨Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm⟩,
    ⟨Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm⟩⟩

/-- Characterisation: the morphisms of `Split(Catex∞)` are closed under composition, so the
composite in `Split(Catex∞)` is the composite of diagram morphisms. -/
theorem SplitCatEx.morphisms_comp {X Y Z : SplitCatEx.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    SplitCatEx.morphisms (φ.hom ≫ ψ.hom) ∧ (φ ≫ ψ).hom = φ.hom ≫ ψ.hom :=
  ⟨SplitCatEx.morphisms.comp_mem _ _ φ.property ψ.property, rfl⟩

/-- Characterisation: a morphism of `Split(Catex∞)` commutes with EVERY choice of right adjoints
`f ⊣ i`, `f' ⊣ i'` (⸢some⸣ right adjoints in the definition is ⸢all⸣). -/
theorem SplitCatEx.morphisms.nonempty_iso {X Y : SplitCatEx.Obj.{u}.FullSubcategory}
    {φ : X ⟶ Y} (hφ : SplitCatEx.morphisms φ)
    {i : (X.obj.obj' 1).toQCat ⟶ (X.obj.obj' 0).toQCat}
    {i' : (Y.obj.obj' 1).toQCat ⟶ (Y.obj.obj' 0).toQCat}
    (adj : Bicategory.Adjunction (CatEx.qmap (X.obj.map' 0 1)) i)
    (adj' : Bicategory.Adjunction (CatEx.qmap (Y.obj.map' 0 1)) i') :
    Nonempty (i ≫ CatEx.qmap (ComposableArrows.app' φ.hom 0) ≅
      CatEx.qmap (ComposableArrows.app' φ.hom 1) ≫ i') := by
  obtain ⟨i₀, i₀', -, -, ⟨a₀⟩, ⟨a₀'⟩, -, -, ⟨e⟩, -⟩ := hφ
  exact ⟨Bicategory.whiskerRightIso (Bicategory.conjugateIsoEquiv adj a₀ (Iso.refl _)) _ ≪≫ e ≪≫
    Bicategory.whiskerLeftIso _ (Bicategory.conjugateIsoEquiv a₀' adj' (Iso.refl _))⟩

/-- Non-instance: a morphism of split-exact diagrams whose square `α ∘ i ≃ i' ∘ β` fails for some
right adjoints `i`, `i'` is not a morphism of `Split(Catex∞)`. -/
theorem SplitCatEx.not_morphisms {X Y : SplitCatEx.Obj.{u}.FullSubcategory} (φ : X ⟶ Y)
    {i : (X.obj.obj' 1).toQCat ⟶ (X.obj.obj' 0).toQCat}
    {i' : (Y.obj.obj' 1).toQCat ⟶ (Y.obj.obj' 0).toQCat}
    (adj : Bicategory.Adjunction (CatEx.qmap (X.obj.map' 0 1)) i)
    (adj' : Bicategory.Adjunction (CatEx.qmap (Y.obj.map' 0 1)) i')
    (h : IsEmpty (i ≫ CatEx.qmap (ComposableArrows.app' φ.hom 0) ≅
      CatEx.qmap (ComposableArrows.app' φ.hom 1) ≫ i')) :
    ¬ SplitCatEx.morphisms φ :=
  fun hφ => h.false (hφ.nonempty_iso adj adj').some

/-- Characterisation: the first map of an object of `Split(Catex∞)` is a left adjoint. -/
theorem SplitCatEx.isLeftAdjointMap (X : SplitCatEx.Obj.{u}.FullSubcategory) :
    IsLeftAdjointMap (X.obj.map' 0 1).hom.hom :=
  IsSplitExact.isLeftAdjointMap X.property

/-- Characterisation: the full subcategory of a strict-exact sequence is closed under
isomorphism. -/
theorem IsStrictExact.mem_of_iso {κ : Cardinal.{u}} {B C : SSet.{u + 1}} {S : B _⦋0⦌ → Prop}
    {g : B ⟶ C} (h : IsStrictExact κ S g) {a b : B _⦋0⦌} (ha : S a) (e : hoObj a ≅ hoObj b) :
    S b :=
  h.2.1 a b ha ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- Characterisation: the third term of a strict-exact sequence is the cofiber `B/A` in
`Cat∞^ex(κ)`, so precomposition with `g` reflects isomorphisms of `κ`-small-colimit-preserving
functors out of `C` into objects of `Cat∞^ex(κ)`. -/
theorem IsStrictExact.nonempty_iso {κ : Cardinal.{u}} {B C : SSet.{u + 1}} {S : B _⦋0⦌ → Prop}
    {g : B ⟶ C} (h : IsStrictExact κ S g) {E : SSet.{u + 1}} (hE : CatEx.Obj.{u, u + 1} κ E)
    {G G' : ((ihom C).obj E) _⦋0⦌} (hG : PreservesCardinalSmallColimits κ (homOfVertex G))
    (hG' : PreservesCardinalSmallColimits κ (homOfVertex G'))
    (e : (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G) ≅
      (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G')) :
    Nonempty (hoObj G ≅ hoObj G') :=
  h.2.2.nonempty_iso hE hG hG' e

/-- Degenerate case: the empty full subcategory is not the first term of a strict-exact
sequence. -/
theorem not_isStrictExact_bot (κ : Cardinal.{u}) {B C : SSet.{u + 1}} (g : B ⟶ C) :
    ¬ IsStrictExact κ (fun _ => False) g := by
  rintro ⟨⟨⟨hA, -⟩, -⟩, -⟩
  obtain ⟨z, -⟩ := hA.exists_zero
  exact z.2 (𝟙 _)

/-- Characterisation: the composite of a Verdier sequence is zero. -/
theorem IsVerdierSequence.isZeroVertex_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : IsVerdierSequence.{w} f g) (a : A _⦋0⦌) : IsZeroVertex C (g.app _ (f.app _ a)) :=
  (h.mem_kernel_iff _).2 ⟨a, ⟨Iso.refl _⟩⟩

/-- Characterisation: precomposition with the second map of a Verdier sequence reflects
isomorphisms of exact functors. -/
theorem IsVerdierSequence.nonempty_iso {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : IsVerdierSequence.{w} f g) {E : SSet.{u}}
    (hE : IsStableCategory E ∧ ∀ n, Small.{w} (E.obj n)) {G G' : ((ihom C).obj E) _⦋0⦌}
    (hG : IsExactFunctor (homOfVertex G)) (hG' : IsExactFunctor (homOfVertex G'))
    (e : (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G) ≅
      (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G')) :
    Nonempty (hoObj G ≅ hoObj G') :=
  h.universal.nonempty_iso hE hG hG' e

/-- Degenerate case: no Verdier sequence starts at the empty ∞-category. -/
theorem not_isVerdierSequence_of_empty {B C : SSet.{u}} (f : empty.{u} ⟶ B) (g : B ⟶ C) :
    ¬ IsVerdierSequence.{w} f g :=
  fun h => not_isStableCategory_empty h.isStable.1

/-- Degenerate case: `0 → 0 → 0` (`Δ[0]` with identities) is a Verdier sequence. Only the zero
∞-category is available: Canon and Mathlib build no nonzero stable ∞-category. -/
theorem isVerdierSequence_stdSimplex_zero :
    IsVerdierSequence.{w} (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) where
  isStable := ⟨isStableCategory_stdSimplex_zero, isStableCategory_stdSimplex_zero,
    isStableCategory_stdSimplex_zero⟩
  small := ⟨fun _ => Countable.toSmall _, fun _ => Countable.toSmall _,
    fun _ => Countable.toSmall _⟩
  isExact := ⟨isExactFunctor_id_stdSimplex_zero, isExactFunctor_id_stdSimplex_zero⟩
  fullyFaithful := isFullyFaithfulMap_id_stdSimplex_zero
  mem_kernel_iff b := iff_of_true (zero_point _) ⟨b, ⟨Iso.refl _⟩⟩
  universal := isCofiberUniversal_id_stdSimplex_zero _

end SSet

noncomputable section

namespace SSet.ExactSequenceSanity.InitialZero

/-- `0 → 0 → 0` (`Δ[0]` with identities) is a presentable exact sequence. -/
theorem exactSequence_stdSimplex_zero_of :
    IsPresentableExactSequence.{w} (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) where
  isPresentable := ⟨isPresentable_stdSimplex_zero, isPresentable_stdSimplex_zero,
    isPresentable_stdSimplex_zero⟩
  isStable := ⟨isStableCategory_stdSimplex_zero, isStableCategory_stdSimplex_zero,
    isStableCategory_stdSimplex_zero⟩
  preserves := ⟨preservesSmallColimits_id _, preservesSmallColimits_id _⟩
  fullyFaithful := isFullyFaithfulMap_id_stdSimplex_zero
  comp_zero _ := zero_point _
  universal := isCofiberUniversal_stdSimplex_zero_of

end SSet.ExactSequenceSanity.InitialZero

namespace SSet

open ExactSequenceSanity.InitialZero in
/-- Degenerate case: `0 → 0 → 0` (`Δ[0]` with identities) is an exact sequence of presentable
stable ∞-categories. Only the zero ∞-category is available: neither this library nor Mathlib
constructs a nonzero presentable stable ∞-category. -/
theorem presentableExactSequence_zero :
    IsPresentableExactSequence.{w} (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) :=
  exactSequence_stdSimplex_zero_of

/-- Degenerate case: `Δ[0]` is the Verdier quotient of `𝟙 : Δ[0] ⟶ Δ[0]`. -/
def presentableVerdierQuotient_zero : PresentableVerdierQuotient.{w} (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨Δ[0], 𝟙 _, presentableExactSequence_zero⟩

end SSet

end

namespace SSet.IndExtensionSanity

/-! ### The functor induced on Ind-categories -/

open InfinityCat ComplementaryLemmas.JumpAtInfinity SatakeTheory.CardinalFilteredColimitsSanity

variable {A B C : SSet.{u + 1}} {κ : Cardinal.{u}} {hκ : κ.IsRegular}

/-- A Yoneda embedding takes its values in the Ind-category. -/
theorem exists_comp_ι_eq_yo (Y : YonedaEmbedding.{u} A) (hκ : κ.IsRegular) :
    ∃ j : A ⟶ indCategory A κ hκ, j ≫ Subcomplex.ι _ = Y.yo := by
  have := Y.quasicategory
  have h := ((StableIndSanity.exists_yo_eq_iff Y.yo).1 ⟨Y, rfl⟩).2
  have hr : Subcomplex.range Y.yo ≤ indCategory A κ hκ := by
    rintro n _ ⟨x, rfl⟩
    refine IndCompletionSanity.mem_of_vertices hκ _ fun f => ?_
    rw [← NatTrans.naturality_apply]
    exact IndCompletionSanity.mem_of_isRepresentable hκ (h.isRepresentable _)
  exact ⟨Subcomplex.lift Y.yo hr, Subcomplex.lift_ι _ _⟩

/-- Functors to an ∞-category are isomorphic in the homotopy category of functors exactly when they
are naturally equivalent. -/
theorem nonempty_iso_iff {K X : SSet.{u}} [X.Quasicategory] (f g : K ⟶ X) :
    Nonempty (hoObj (diagramVertex f) ≅ hoObj (diagramVertex g)) ↔ AreNaturallyEquivalent f g := by
  rw [areNaturallyEquivalent_iff_vertexIso,
    FoundationalLemmas.Spectrification.homVertexEquiv_eq_diagramVertex,
    FoundationalLemmas.Spectrification.homVertexEquiv_eq_diagramVertex]
  rfl

/-- Functors to the Ind-category that are naturally equivalent as functors to presheaves are
naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_ι_indCategory {K : SSet.{u + 1}}
    {f g : K ⟶ (indCategory B κ hκ : SSet)}
    (h : AreNaturallyEquivalent (f ≫ Subcomplex.ι _) (g ≫ Subcomplex.ι _)) :
    AreNaturallyEquivalent f g := by
  revert f g
  have hP (S : (presheaves.{u} B) _⦋0⦌ → Prop) :
    fullSubcomplex _ S = InfinityCat.fullSubcomplex _ {x | S x} := rfl
  obtain ⟨P, e⟩ : ∃ P, indCategory B κ hκ = InfinityCat.fullSubcomplex _ P := ⟨_, hP _⟩
  rw [e]
  intro f g h
  exact areNaturallyEquivalent_of_comp_ι h

/-- The identity induces the identity. -/
theorem isIndExtension_id (Y : YonedaEmbedding.{u} A) : IsIndExtension Y Y κ hκ (𝟙 A) (𝟙 _) := by
  obtain ⟨j, hj⟩ := exists_comp_ι_eq_yo Y hκ
  refine ⟨(isCardinalContinuous_id_and_comp κ (D := A) (E := A)).1, j, hj, ?_⟩
  rw [Category.id_comp, Category.id_comp, hj]
  exact ⟨Iso.refl _⟩

/-- A composite induces the composite. -/
theorem isIndExtension_comp {YA : YonedaEmbedding.{u} A} {YB : YonedaEmbedding.{u} B}
    {YC : YonedaEmbedding.{u} C} {f : A ⟶ B} {g : B ⟶ C} {F G : _ ⟶ _}
    (hF : IsIndExtension YA YB κ hκ f F) (hG : IsIndExtension YB YC κ hκ g G) :
    IsIndExtension YA YC κ hκ (f ≫ g) (F ≫ G) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (presheaves.{u} B) := inferInstance
  have : Quasicategory (presheaves.{u} C) := inferInstance
  obtain ⟨hF, j, hj, eF⟩ := hF
  obtain ⟨hG, j', hj', eG⟩ := hG
  refine ⟨(isCardinalContinuous_id_and_comp κ).2 F G hF hG, j, hj, (nonempty_iso_iff _ _).2 ?_⟩
  have h : AreNaturallyEquivalent (j ≫ F) (f ≫ j') := by
    refine areNaturallyEquivalent_of_comp_ι_indCategory ?_
    have h := (nonempty_iso_iff _ _).1 eF
    rwa [← hj'] at h
  have h₁ := h.comp_right (G ≫ Subcomplex.ι _)
  have h₂ := ((nonempty_iso_iff _ _).1 eG).comp_left f
  rw [Category.assoc, Category.assoc] at h₁
  rw [Category.assoc, Category.assoc]
  exact h₁.trans h₂

/-- The induced functor carries the presheaf of `a` to that of `f(a)`. -/
theorem nonempty_iso_app {YA : YonedaEmbedding.{u} A} {YB : YonedaEmbedding.{u} B} {f : A ⟶ B}
    {F : _ ⟶ _} (hF : IsIndExtension YA YB κ hκ f F) {x : (indCategory A κ hκ : SSet) _⦋0⦌}
    {a : A _⦋0⦌} (hx : x.1 = YA.yo.app _ a) :
    Nonempty (hoObj (F.app _ x).1 ≅ hoObj (YB.yo.app _ (f.app _ a))) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (presheaves.{u} B) := inferInstance
  obtain ⟨-, j, hj, e⟩ := hF
  obtain rfl : x = j.app _ a := Subtype.ext
    (hx.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hj (Opposite.op ⦋0⦌)) a).symm)
  exact nonempty_hoObj_iso_of_areNaturallyEquivalent ((nonempty_iso_iff _ _).1 e) a

/-- A functor from the Ind-category of the natural numbers that is constant on the natural numbers,
but not at infinity, extends a constant functor and is not induced by it. -/
theorem exists_not_isIndExtension :
    ∃ (Y : YonedaEmbedding.{u} (nerve (ULift.{u + 1} ℕ)))
      (Y' : YonedaEmbedding.{u} (nerve (ULift.{u + 1} (Fin 2)))) (F : _ ⟶ _)
      (j : nerve (ULift.{u + 1} ℕ) ⟶ indCategory _ _ Cardinal.isRegular_aleph0),
        j ≫ Subcomplex.ι _ = Y.yo ∧
          j ≫ F ≫ Subcomplex.ι _ = const (nerveEquiv.symm ⟨0⟩) ≫ Y'.yo ∧
            ¬ IsIndExtension Y Y' _ Cardinal.isRegular_aleph0 (const (nerveEquiv.symm ⟨0⟩)) F := by
  have := IndCompletionSanity.small_chain.{u}
  obtain ⟨Y⟩ := StableIndSanity.nonempty_yonedaEmbedding_of_small (C := PresheafChain.N.{u})
  obtain ⟨Y'⟩ := StableIndSanity.nonempty_yonedaEmbedding_of_small (C := nerve Two.{u})
  obtain ⟨j, hj⟩ := exists_comp_ι_eq_yo Y Cardinal.isRegular_aleph0
  obtain ⟨j', hj'⟩ := exists_comp_ι_eq_yo Y' Cardinal.isRegular_aleph0
  refine ⟨Y, Y', jump j ≫ j', j, hj, ?_, fun h => not_isCardinalContinuous Y hj Y' hj' h.1⟩
  rw [Category.assoc, hj', ← Category.assoc, comp_jump]
  rfl

end SSet.IndExtensionSanity

end

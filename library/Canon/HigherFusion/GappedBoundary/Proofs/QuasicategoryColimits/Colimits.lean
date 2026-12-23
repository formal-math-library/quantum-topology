import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.GappedBoundary.Proofs.QuasicategoryColimits.Vertices
import Canon.Lemmas.Checks.InfinityCat.Proofs.FullyFaithfulSegal
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.InfinityCat.ColimitMapSpaces

/-!
# Colimits in an infinity-category and in its complete Segal space

Let `i : K ⟶ L` be a map of shapes whose target contracts onto a vertex, as a cone contracts onto
its tip. A diagram on `L` in an infinity-category is a colimit cocone on its restriction exactly
when it is one in the complete Segal space.

## Main results

* `HigherFusion.QuasicategoryDiagrams.isDwyerKanEquivalence_restriction_iff`: restriction of
  homotopy coherent transformations is restriction of natural transformations.
* `HigherFusion.QuasicategoryDiagrams.isColimitCocone_coherentDiagram_iff`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  HigherFusion InfinityCat AdditionalLemmas.InfinityTwo

namespace HigherFusion.QuasicategoryDiagrams

open Checks.FullyFaithfulSegal NUpleSimplicialSpace

variable {C K L : SSet.{0}}

/-- The object that belongs to a vertex has this vertex as its value. -/
theorem objectOf_vertexObj (c : C _⦋0⦌) : objectOf (vertexObj c) = c := by
  refine (classifyingSegalSpace.evalAt_objZero (𝟙 (classifyingSegalSpace.obj C))
    (vertexObj c)).trans ?_
  exact (congrArg SSet.yonedaEquiv (SSet.homOfVertex_diagramVertex_eq (SSet.yonedaEquiv.symm
    c))).trans (Equiv.apply_symm_apply _ _)

/-- The classifying diagram of an infinity-category is a Segal space. -/
theorem isNFoldSegal_classifyingSegalSpace (C : SSet.{0}) [SSet.Quasicategory C] :
    IsNFoldSegal (classifyingSegalSpace.obj C) :=
  (isNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_classifyingDiagram C).1

/-- The spaces of coherent maps to it are Kan complexes. -/
theorem kanComplex_coherentHom [SSet.Quasicategory C] (L : SSet.{0})
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : SSet.KanComplex
      ((coherentHom (𝟭 _) (discreteSpace.obj L) (classifyingSegalSpace.obj C)).obj k) :=
  HigherCat.Bridge.kanComplex_coherentNat _ (isNFoldSegal_classifyingSegalSpace C).kanComplex_level

/-- The coherent maps to it form a Segal space, that of the functors. -/
theorem isNFoldSegal_coherentHom [SSet.Quasicategory C] (L : SSet.{0}) :
    IsNFoldSegal (coherentHom (𝟭 _) (discreteSpace.obj L) (classifyingSegalSpace.obj C)) :=
  (isNFoldSegal_iff_of_levelwise (functorMaps C L)
    (isNFoldSegal_classifyingSegalSpace _).kanComplex_level (kanComplex_coherentHom L)
      (isWeakEquivalence_functorMaps L)).1 (isNFoldSegal_classifyingSegalSpace _)

/-- In a square of Segal spaces whose sides are levelwise weak equivalences, the two rows are
equivalences on the same spaces of arrows. -/
theorem isDwyerKanEquivalence_homSpaceMap_iff_of_square {X Y X' Y' : NUpleSimplicialSpace.{0} 1}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f')
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (hX' : IsNFoldSegal X') (hY' : IsNFoldSegal Y')
    (ha : ∀ K, HigherCat.IsWeakEquivalence (a.app K))
    (hb : ∀ K, HigherCat.IsWeakEquivalence (b.app K)) {x₀ x₁ : X.Obj} {x₀' x₁' : X'.Obj}
    (h₀ : objMap a x₀ = x₀') (h₁ : objMap a x₁ = x₁') :
    IsDwyerKanEquivalence (homSpaceMap f x₀ x₁) ↔
      IsDwyerKanEquivalence (homSpaceMap f' x₀' x₁') := by
  subst h₀ h₁
  have hw : ∀ x, objMap b (objMap f x) = objMap f' (objMap a x) := fun x =>
    congrArg (fun t : X ⟶ Y' => objMap t x) w
  exact isDwyerKanEquivalence_homSpaceMapOfEq_iff_of (@isDwyerKanEquivalence_iff_of_levelwise 0)
    w hX hY hX' hY' ha hb rfl rfl rfl rfl (hw x₀) (hw x₁) rfl rfl

variable [SSet.Quasicategory C]

/-- A functor is an equivalence on a space of arrows exactly when it is one on the mapping space.
-/
theorem isDwyerKanEquivalence_homSpaceMap_iff {D : SSet.{0}} [SSet.Quasicategory D] (F : C ⟶ D)
    (a b : C _⦋0⦌) : IsDwyerKanEquivalence
        (homSpaceMap (classifyingSegalSpace.map F) (vertexObj a) (vertexObj b)) ↔
      HigherCat.IsWeakEquivalence (mapSpaceMap F a b) := by
  have hc := isWeakEquivalence_compare (objectOf_vertexObj a) (objectOf_vertexObj b)
  have hd := isWeakEquivalence_compare
    ((objectOf_objMap F (vertexObj a)).trans (congrArg (F.app _) (objectOf_vertexObj a)))
    ((objectOf_objMap F (vertexObj b)).trans (congrArg (F.app _) (objectOf_vertexObj b)))
  have e := compare_map F (objectOf_vertexObj a) (objectOf_vertexObj b)
  exact ⟨fun h => hd.of_comp_right (e ▸ hc.comp h), fun h => hc.of_comp_left (e ▸ h.comp hd)⟩

/-- Restriction of coherent diagrams along a map of shapes. -/
noncomputable abbrev restriction (C : SSet.{0}) (i : K ⟶ L) :
    coherentHom (𝟭 _) (discreteSpace.obj L) (classifyingSegalSpace.obj C) ⟶
      coherentHom (𝟭 _) (discreteSpace.obj K) (classifyingSegalSpace.obj C) :=
  coherentHom.map (𝟭 _) rfl (discreteSpace.map i) (𝟙 (classifyingSegalSpace.obj C))

/-- **Transformations of coherent diagrams.** Restriction along `i` is an equivalence on the
coherent transformations between two diagrams exactly when it is one on the natural
transformations. -/
theorem isDwyerKanEquivalence_restriction_iff (i : K ⟶ L) (g g' : L ⟶ C)
    {x y : (coherentHom (𝟭 _) (discreteSpace.obj L) (classifyingSegalSpace.obj C)).Obj}
    (hx : objMap (functorMaps C L) (vertexObj (SSet.diagramVertex g)) = x)
    (hy : objMap (functorMaps C L) (vertexObj (SSet.diagramVertex g')) = y) :
    IsDwyerKanEquivalence (homSpaceMap (restriction C i) x y) ↔
      HigherCat.IsWeakEquivalence (mapSpaceMap ((MonoidalClosed.pre i).app C) (SSet.diagramVertex g)
        (SSet.diagramVertex g')) :=
  (isDwyerKanEquivalence_homSpaceMap_iff_of_square (functorMaps_map (C := C) i).symm
    (isNFoldSegal_classifyingSegalSpace _) (isNFoldSegal_classifyingSegalSpace _)
    (isNFoldSegal_coherentHom L) (isNFoldSegal_coherentHom K) (isWeakEquivalence_functorMaps L)
    (isWeakEquivalence_functorMaps K) hx hy).symm.trans
      (isDwyerKanEquivalence_homSpaceMap_iff _ _ _)

/-- A diagram is a colimit cocone on its restriction exactly when restriction is an equivalence on
its transformations to the constant diagrams. -/
theorem isColimitCocone_coherentDiagram_iff_forall (i : K ⟶ L) (g : L ⟶ C) :
    HigherFusion.IsColimitCocone (discreteSpace.map i) (coherentDiagram g) ↔
      ∀ q : C _⦋0⦌, HigherCat.IsWeakEquivalence (mapSpaceMap ((MonoidalClosed.pre i).app C)
        (SSet.diagramVertex g) (SSet.diagramVertex (SSet.const q))) := by
  have key : ∀ c : C _⦋0⦌, IsDwyerKanEquivalence (homSpaceMap (restriction C i)
      (functorObj (coherentDiagram g)) (functorObj (constDiagram (discreteSpace.obj L)
        (classifyingSegalSpace.obj C) (vertexObj c)))) ↔
      HigherCat.IsWeakEquivalence (mapSpaceMap ((MonoidalClosed.pre i).app C)
        (SSet.diagramVertex g) (SSet.diagramVertex (SSet.const c))) := fun c =>
    isDwyerKanEquivalence_restriction_iff i g (SSet.const c) (objMap_functorMaps g)
      ((objMap_functorMaps (SSet.const c)).trans (congrArg functorObj (constDiagram_eq L c).symm))
  constructor
  · exact fun h c => (key c).1 (h (vertexObj c))
  · intro h q
    obtain ⟨c, rfl⟩ := vertexObj_surjective q
    exact (key c).2 (h c)

/-- **Colimits in an infinity-category and in its complete Segal space agree.** Let `κ` contract
`L` onto its vertex `t`. The coherent diagram of `g : L ⟶ C` is a colimit cocone on its restriction
along `i : K ⟶ L` exactly when the cocone with cone point `g(t)` that `g` gives on `i ≫ g` is a
colimit cocone. -/
theorem isColimitCocone_coherentDiagram_iff (i : K ⟶ L) {t : L _⦋0⦌} {κ : L ⊗ Δ[1] ⟶ L}
    (κ₀ : SSet.ι₀ ≫ κ = 𝟙 L) (κ₁ : SSet.ι₁ ≫ κ = SSet.const t)
    (κt : (SSet.yonedaEquiv.symm t : Δ[0] ⟶ L) ▷ Δ[1] ≫ κ = SSet.const t) (g : L ⟶ C) :
    HigherFusion.IsColimitCocone (discreteSpace.map i) (coherentDiagram g) ↔
      InfinityCat.IsColimitCocone (i ▷ Δ[1] ≫ κ ≫ g) (g.app _ t) := by
  have h := DiagramMaps.isColimitCocone_iff_forall_isWeakEquivalence i κ₀ κ₁ κt
    (SSet.diagramVertex g)
  rw [SSet.homOfVertex_diagramVertex_eq] at h
  exact (isColimitCocone_coherentDiagram_iff_forall i g).trans h.symm

end HigherFusion.QuasicategoryDiagrams

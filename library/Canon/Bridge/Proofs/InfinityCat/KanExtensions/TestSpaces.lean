import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentPoints
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.InducedSimplicialCategory

/-!
# A small quasicategory of spaces with given copowers

For a family `G` of Kan complexes, the finite products of members of `G`, indexed by lists, form a
simplicial category in the universe of `G`.  In its coherent nerve the diagram of shape `G j` that
is constant at any vertex has a colimit, the product with `G j`; and the space of maps from the
point to `G j` is equivalent to `G j`.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main results

* `InfinityCat.KanExtensions.TestSpaces.exists_isColimitCylinder_const`
* `InfinityCat.KanExtensions.TestSpaces.exists_weakEquivalence_mapSpace`
-/

universe v

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SimplicialCategory
  CoherentNerve SSet SSet.modelCategoryQuillen

namespace InfinityCat.KanExtensions.TestSpaces

variable {κ : Type v} (G : κ → SSet.{v})

/-- The product of the members of the family on a list. -/
noncomputable def product (l : List κ) : SSet.{v} :=
  l.foldr (fun j X => G j ⊗ X) Δ[0]

/-- The category of these products. -/
abbrev Products : Type v := InducedCategory SSet.{v} (product G)

noncomputable instance simplicialCategory : SimplicialCategory (Products G) :=
  InducedCategory.enrichedOrdinaryCategory (product G)

/-- The point has one simplex in each dimension. -/
abbrev uniquePoint (c : SimplexCategoryᵒᵖ) : Unique ((Δ[0] : SSet.{v}).obj c) :=
  @uniqueOfSubsingleton _ ⟨fun _ _ => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))

attribute [local instance] uniquePoint

instance kanComplex_product [∀ j, KanComplex (G j)] (l : List κ) : KanComplex (product G l) := by
  induction l with
  | nil =>
    exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      inferInstance
  | cons j l _ => exact HigherCat.kanComplex_tensor (G j) (product G l)

instance kanComplex_sHom [∀ j, KanComplex (G j)] (X Y : Products G) : KanComplex (sHom X Y) := by
  have := kanComplex_product G Y
  show KanComplex ((ihom _).obj (product G Y))
  infer_instance

instance quasicategory_nerve [∀ j, KanComplex (G j)] :
    (SimplicialNerve (Products G)).Quasicategory :=
  CoherentNerve.quasicategory_simplicialNerve

/-- The sections of a product, as a family of maps between the objects. -/
noncomputable def sections (j : κ) (l : List κ) :
    G j ⟶ liftedHom (C := Products G) l (j :: l) where
  app _ := ↾fun w => ULift.up (pairSimplex (product G l) w)
  naturality d d' θ := by
    ext w
    exact ULift.ext _ _ (pairSimplex_map θ w).symm

/-- Composition with the sections identifies the maps out of a product with families. -/
theorem isIso_curry_sections (j : κ) (l : List κ) (T : Products G) :
    IsIso (curry (familyComp (sections G j l) T)) :=
  isIso_curry_familyComp _ _ fun _ ψ hψ =>
    SSet.existsUnique_sComp_pairs (X := product G l) (T := product G T) ψ hψ

/-- The sections at the point are bijective. -/
theorem isIso_sections_point (j : κ) : IsIso (sections G j []) := by
  have : ∀ d, IsIso ((sections G j []).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun w w' h => ?_, fun ⟨f⟩ => ?_⟩
    · have h' := congrArg (fun q : (liftedHom (C := Products G) [] [j]).obj d =>
        (pointValue (Z := Δ[0]) (X := product G [j]) q.down).1) h
      change (G j).map (𝟙 d) w = (G j).map (𝟙 d) w' at h'
      simpa using h'
    · refine ⟨(pointValue (Z := Δ[0]) (X := product G [j]) f).1, ULift.ext _ _ ?_⟩
      refine Eq.trans ?_ (pointSimplex_pointValue (Z := Δ[0]) (X := product G [j]) f)
      refine Functor.functorHom_ext fun c θ => ?_
      ext x
      exact Prod.ext rfl (Subsingleton.elim (α := (Δ[0] : SSet.{v}).obj c) _ _)
  exact NatIso.isIso_of_isIso_app _

variable [∀ j, KanComplex (G j)]

/-- In the coherent nerve of the products every constant diagram on a member of the family has a
colimit. -/
theorem exists_isColimitCylinder_const (j : κ)
    (z : (SimplicialNerve (Products G)) _⦋0⦌) :
    ∃ (k : G j ⊗ Δ[1] ⟶ SimplicialNerve (Products G)) (e : (SimplicialNerve (Products G)) _⦋0⦌),
      ι₀ ≫ k = SSet.const z ∧ IsColimitCylinder k e := by
  obtain ⟨l, rfl⟩ := exists_eq_vertexOf z
  obtain ⟨ν, hν, -⟩ := exists_mappingUnit (C := Products G) l (j :: l)
  refine ⟨MapSpace.family (sections G j l ≫ ν), CoherentNerve.vertexOf (C := Products G) (j :: l),
    MapSpace.ι₀_family _, isColimitCocone_iff_isColimitCylinder.1 ?_⟩
  exact isColimitCocone_family (sections G j l)
    (fun T => have := isIso_curry_sections G j l T; .of_isIso _) ν hν

/-- A member of the family is equivalent to a mapping space of the coherent nerve of the
products. -/
theorem exists_weakEquivalence_mapSpace (j : κ) :
    ∃ (z w : (SimplicialNerve (Products G)) _⦋0⦌)
      (c : G j ⟶ SSet.mapSpace (SimplicialNerve (Products G)) z w),
      Canon.IsWeakEquivalence c := by
  obtain ⟨ν, -, hν⟩ := exists_mappingUnit (C := Products G) [] [j]
  have := isIso_sections_point G j
  exact ⟨_, _, sections G j [] ≫ ν, (Canon.IsWeakEquivalence.of_isIso _).comp hν⟩

end InfinityCat.KanExtensions.TestSpaces

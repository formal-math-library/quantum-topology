import Canon.Lemmas.ComplementaryLemmas.CatEx.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentNerveFinal
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.Stable.ZeroCategory
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.MappingSpacePoint

/-!
# The zero object of the ∞-category of small stable ∞-categories

The mapping objects of the simplicial category of small stable ∞-categories are the Kan complexes
spanned by the right exact functors.  Right exact functors out of the point are the initial
functors, so those mapping objects are contractible, and there is one functor to the point.  So the
point is a zero object of `SSet.catEx`.

## Main results

* `ComplementaryLemmas.kanComplex_homCore`: the mapping objects are Kan complexes.
* `ComplementaryLemmas.trivialFibrations_toUnit_homCore_point`,
  `ComplementaryLemmas.trivialFibrations_toUnit_homCore_to_point`: those out of and into the point are
  contractible.
* `ComplementaryLemmas.isZeroVertex_catExZero`: the point is a zero object.
-/

universe w u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
open CartesianMonoidalCategory
open SSet hiding fullSubcomplex
open InfinityCat hiding IsRightExact

noncomputable section

namespace ComplementaryLemmas

/-- An ∞-category has `ℵ₀`-small colimits when it has finite colimits. -/
theorem hasCardinalSmallColimits_aleph0_iff {X : SSet.{u}} :
    HasCardinalSmallColimits Cardinal.aleph0.{w} X ↔ HasFiniteColimits X :=
  ⟨fun h K _ p => h K p (lift_mk_nonDegenerate_lt_aleph0_iff.2 ‹_›),
    fun h K p hK =>
      have := lift_mk_nonDegenerate_lt_aleph0_iff.1 hK
      h K p⟩

/-- The point is a small stable ∞-category. -/
theorem catExObj_point : CatEx.Obj.{w, u} Cardinal.aleph0 (Δ[0] : SSet.{u}) :=
  have h := ZeroCategory.isStableCategory_of_isTerminal (stdSimplex.isTerminalObj₀.{u})
  have := h.quasicategory
  ⟨h, fun _ => Countable.toSmall _, hasCardinalSmallColimits_aleph0_iff.2
    (hasFiniteColimits_of_stable h)⟩

/-- The point as an object of the simplicial category of small stable ∞-categories. -/
def catExPoint : CatEx.KanCore.{w, u} Cardinal.aleph0 :=
  (⟨⟨Δ[0], catExObj_point⟩⟩ : CatEx.{w, u} Cardinal.aleph0)

/-- The coherent core of an ∞-category is its core. -/
theorem coherentCore_eq_core (X : SSet.{u}) [Quasicategory X] :
    coherentCore X = InfinityCat.core X :=
  le_antisymm (FoundationalLemmas.coherentCore_le_core X) FoundationalLemmas.core_le_coherentCore

/-- The mapping objects of the simplicial category of small stable ∞-categories are spanned by the
right exact functors. -/
theorem homCore_eq_fullSubcomplex (X Y : CatEx.{w, u} Cardinal.aleph0) :
    CatEx.homCore X Y = fullSubcomplex (CatEx.kanHom X Y)
      {x | IsRightExact (CatEx.vertexHom x)} := by
  ext n σ
  exact forall_congr' fun v => preservesCardinalSmallColimits_aleph0_iff

/-- The mapping objects of the simplicial category of small stable ∞-categories are Kan
complexes. -/
theorem kanComplex_homCore (X Y : CatEx.{w, u} Cardinal.aleph0) :
    KanComplex (CatEx.homCore X Y : SSet.{u}) := by
  have := FoundationalLemmas.quasicategory_sHom X.toQCat Y.toQCat
  have h : KanComplex (coherentCore (sHom (C := QCat.{u}) X.toQCat Y.toQCat) : SSet.{u}) := by
    rw [coherentCore_eq_core]
    exact kanComplex_core_of_innerHorns _
  have : KanComplex (CatEx.kanHom X Y) := h
  rw [homCore_eq_fullSubcomplex]
  exact kanComplex_fullSubcomplex _

instance (X Y : CatEx.KanCore.{w, u} Cardinal.aleph0) : KanComplex (sHom X Y) :=
  kanComplex_homCore X Y

/-- The mapping object of the simplicial category of small stable ∞-categories, in the ∞-category of
functors. -/
def homCoreι {κ : Cardinal.{w}} (X Y : CatEx.{w, u} κ) :
    (CatEx.homCore X Y : SSet.{u}) ⟶ (ihom X.obj.obj).obj Y.obj.obj :=
  (CatEx.homCore X Y).ι ≫ (coherentCore (sHom (C := QCat.{u}) X.toQCat Y.toQCat)).ι

/-- The mapping objects of the simplicial category of small stable ∞-categories are simplicial
subsets of the ∞-categories of functors. -/
theorem mono_homCoreι {κ : Cardinal.{w}} (X Y : CatEx.{w, u} κ) : Mono (homCoreι X Y) :=
  mono_comp (CatEx.homCore X Y).ι (coherentCore (sHom (C := QCat.{u}) X.toQCat Y.toQCat)).ι

/-- The functor of a vertex of a mapping object of the simplicial category of small stable
∞-categories. -/
theorem vertexHom_eq_homOfVertex {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ}
    (x : (CatEx.kanHom X Y) _⦋0⦌) : CatEx.vertexHom x = homOfVertex x.1 := by
  obtain ⟨F, rfl⟩ := (homEquiv' (C := QCat.KanCore.{u}) X.toQCat Y.toQCat).surjective x
  exact (congrArg (fun f : (X.toQCat : QCat.KanCore.{u}) ⟶ Y.toQCat => f.hom)
    (Equiv.symm_apply_apply _ F)).trans (homOfVertex_diagramVertex_eq F.hom).symm

variable {X Y : CatEx.{w, u} Cardinal.aleph0}

/-- The functors of the mapping objects of the simplicial category of small stable ∞-categories are
right exact. -/
theorem isRightExact_homCoreι (x : (CatEx.homCore X Y : SSet.{u}) _⦋0⦌) :
    IsRightExact (homOfVertex ((homCoreι X Y).app _ x)) :=
  (congrArg IsRightExact (vertexHom_eq_homOfVertex x.1)).mp
    (preservesCardinalSmallColimits_aleph0_iff.1 (preservesCardinalSmallColimits_vertex x))

/-- The right exact functors that are initial among all functors lie in the mapping object of the
simplicial category of small stable ∞-categories: the edges between them are invertible. -/
theorem exists_initial_homCore : ∃ j : (fullSubcomplex ((ihom X.obj.obj).obj Y.obj.obj)
    {x | IsStronglyInitial x ∧ IsRightExact (homOfVertex x)} : SSet.{u}) ⟶
      (CatEx.homCore X Y : SSet.{u}), j ≫ homCoreι X Y = (fullSubcomplex _ _).ι := by
  have := Y.obj.property.1.quasicategory
  have h₁ : Subcomplex.range (fullSubcomplex ((ihom X.obj.obj).obj Y.obj.obj)
      {x | IsStronglyInitial x ∧ IsRightExact (homOfVertex x)}).ι ≤
        coherentCore ((ihom X.obj.obj).obj Y.obj.obj) := by
    rw [coherentCore_eq_core]
    rintro n _ ⟨σ, rfl⟩ e
    refine IsStronglyInitial.isInvertibleEdge ?_ ?_ _
    · have h := σ.2 (SimplexCategory.δ 1 ≫ e)
      rw [op_comp, Functor.map_comp_apply] at h
      exact h.1
    · have h := σ.2 (SimplexCategory.δ 0 ≫ e)
      rw [op_comp, Functor.map_comp_apply] at h
      exact h.1
  refine ⟨Subcomplex.lift (Subcomplex.lift _ h₁) ?_, ?_⟩
  · rw [homCore_eq_fullSubcomplex]
    refine range_le_fullSubcomplex _ fun y => ?_
    exact (congrArg IsRightExact (vertexHom_eq_homOfVertex _)).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 y.2).2
  · rfl

/-- A functor out of the point is right exact exactly when it is initial among all functors. -/
theorem isRightExact_homOfVertex_point_iff {A : SSet.{u}} [Quasicategory A]
    (hA : HasFiniteColimits A) (x : ((ihom Δ[0]).obj A) _⦋0⦌) :
    IsRightExact (homOfVertex x) ↔ IsStronglyInitial x := by
  have := (ZeroCategory.isStableCategory_of_isTerminal stdSimplex.isTerminalObj₀.{u}).quasicategory
  have key : IsStronglyInitial x →
      IsStronglyInitial ((SSet.evalAt A (stdSimplex.obj₀Equiv.symm 0)).app _ x) := fun hx => by
    have h := (isStronglyInitial_app_iff_of_isIso (sHomStdSimplexZeroIso A).hom x).2 hx
    obtain ⟨F, rfl⟩ := (homEquiv' Δ[0] A).surjective x
    exact (congrArg IsStronglyInitial (evalAt_app_diagramVertex F _)).mpr h
  have hpt : ∀ d : (Δ[0] : SSet.{u}) _⦋0⦌, d = stdSimplex.obj₀Equiv.symm 0 := fun d =>
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨fun h => (isRightExact_and_isStronglyInitial_of_values hA fun d => ?_).2,
    fun h => (isRightExact_and_isStronglyInitial_of_values hA fun d => ?_).1⟩
  · rw [evalAt_app_eq_homOfVertex_app]
    exact isStronglyInitial_app_of_isRightExact h (isStronglyInitial_of_isHomInitial
      (ZeroCategory.isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ _).1)
  · rw [hpt d]
    exact key h

/-- The mapping object out of the point is contractible: it consists of the initial functors. -/
theorem trivialFibrations_toUnit_homCore_point :
    trivialFibrations (toUnit (CatEx.homCore catExPoint.{w, u} Y : SSet.{u})) := by
  have := Y.obj.property.1.quasicategory
  have := catExObj_point.{w, u}.1.quasicategory
  have hY := hasFiniteColimits_of_stable Y.obj.property.1
  have hP : {x : ((ihom Δ[0]).obj Y.obj.obj) _⦋0⦌ | IsStronglyInitial x ∧
      IsRightExact (homOfVertex x)} = {x | IsStronglyInitial x} :=
    Set.ext fun x => and_iff_left_of_imp (isRightExact_homOfVertex_point_iff hY x).2
  obtain ⟨j, hj⟩ : ∃ j : (fullSubcomplex ((ihom Δ[0]).obj Y.obj.obj)
      {x | IsStronglyInitial x} : SSet.{u}) ⟶ (CatEx.homCore catExPoint.{w, u} Y : SSet.{u}),
      j ≫ homCoreι catExPoint.{w, u} Y = (fullSubcomplex _ _).ι := by
    rw [← hP]
    exact exists_initial_homCore (X := catExPoint.{w, u}) (Y := Y)
  rw [trivialFibrations_toUnit_iff_boundary]
  rintro (_ | n) σ
  · obtain ⟨z, hz⟩ := Y.obj.property.1.exists_zero
    have h := (isRightExact_and_isStronglyInitial_of_values hY (G := diagramVertex
      (SSet.const z : Δ[0] ⟶ Y.obj.obj)) fun d => by
        rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
        exact isStronglyInitial_of_isHomInitial hz.1).2
    refine ⟨SSet.yonedaEquiv.symm (j.app _ ⟨_, (vertex_mem_fullSubcomplex_iff _).2 h⟩), ?_⟩
    ext
  · obtain ⟨τ, hτ⟩ := exists_boundary_extension_stronglyInitial ((ihom Δ[0]).obj Y.obj.obj) n
      (Subcomplex.lift (σ ≫ homCoreι catExPoint.{w, u} Y)
        (range_le_fullSubcomplex _ fun y => (isRightExact_homOfVertex_point_iff hY _).1
          (isRightExact_homCoreι (σ.app _ y))))
    have := mono_homCoreι catExPoint.{w, u} Y
    refine ⟨τ ≫ j, ?_⟩
    rw [← cancel_mono (homCoreι catExPoint.{w, u} Y), Category.assoc, Category.assoc, hj]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (fullSubcomplex _ _).ι) hτ).trans (Subcomplex.lift_ι _ _))

/-- The mapping object to the point is contractible: it has one simplex in every dimension. -/
theorem trivialFibrations_toUnit_homCore_to_point :
    trivialFibrations (toUnit (CatEx.homCore Y catExPoint.{w, u} : SSet.{u})) := by
  have := Y.obj.property.1.quasicategory
  have h₀ := ZeroCategory.isStableCategory_of_isTerminal (stdSimplex.isTerminalObj₀.{u})
  have := h₀.quasicategory
  have hsub : ∀ {n : SimplexCategoryᵒᵖ}
      (a b : (CatEx.homCore Y catExPoint.{w, u} : SSet.{u}).obj n), a = b := fun a b => by
    refine Subtype.ext (Subtype.ext (Functor.functorHom_ext fun d p => ?_))
    exact ConcreteCategory.hom_ext _ _ fun _ =>
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  let F : Y.obj.obj ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Y.obj.obj
  have hF : IsRightExact F := by
    rw [← homOfVertex_diagramVertex_eq F]
    exact (isRightExact_and_isStronglyInitial_of_values (hasFiniteColimits_of_stable h₀) fun d =>
      isStronglyInitial_of_isHomInitial
        (ZeroCategory.isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ _).1).1
  let f : Y ⟶ catExPoint.{w, u} :=
    ⟨ObjectProperty.homMk F, preservesCardinalSmallColimits_aleph0_iff.2 hF⟩
  let v : (CatEx.homCore Y catExPoint.{w, u} : SSet.{u}) _⦋0⦌ :=
    homEquiv' (C := CatEx.KanCore.{w, u} Cardinal.aleph0) Y catExPoint.{w, u} f
  rw [trivialFibrations_toUnit_iff_boundary]
  refine fun n σ => ⟨SSet.const v, ?_⟩
  ext d x
  exact hsub _ _

section

variable {C : Type u} [Category.{w} C] [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)]

open FurtherTheory.AnimatedEquivalence in
/-- An object with weakly contractible mapping objects out of it is initial in the coherent
nerve. -/
theorem isHomInitial_vertexOf (x : C)
    (h : ∀ y : C, HigherCat.IsWeakEquivalence (toUnit (sHom x y))) :
    IsHomInitial (SimplicialNerve C) (CoherentNerve.vertexOf x) := by
  intro w
  obtain ⟨y, rfl⟩ := CoherentNerve.exists_eq_vertexOf w
  have := SSet.kanComplex_homSpace_of_quasicategory (CoherentNerve.vertexOf x)
    (CoherentNerve.vertexOf y)
  refine SSet.trivialFibrations_toUnit_of_isWeakEquivalence
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      ((isWeakEquivalence_mappingUnit x y).of_comp_left ?_))
  have h₁ := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{u} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (h y)))
  have : IsIso (toUnit (SSet.uliftFunctor.{u, w}.obj (𝟙_ SSet.{w}))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ _ => Subsingleton.elim (α := ULift PUnit) _ _, fun _ => ⟨⟨PUnit.unit⟩, rfl⟩⟩
  refine (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp
    (h₁.comp (HigherCat.isWeakEquivalence_of_isIso (toUnit _)))

end

/-- The point is a zero object of the homotopy coherent nerve of the simplicial category of small
stable ∞-categories. -/
theorem isZeroVertex_vertexOf_catExPoint : IsZeroVertex
    (SimplicialNerve (CatEx.KanCore.{w, u} Cardinal.aleph0)) (CoherentNerve.vertexOf catExPoint) :=
  ⟨isHomInitial_vertexOf _ fun _ => (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    (SSet.isWeakEquivalence_of_trivialFibrations trivialFibrations_toUnit_homCore_point),
    (isStronglyFinal_iff_isHomTerminal _).1 (CoherentNerve.isStronglyFinal_vertexOf _ fun _ =>
      (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
        (SSet.isWeakEquivalence_of_trivialFibrations trivialFibrations_toUnit_homCore_to_point))⟩

/-- The point as a vertex of the ∞-category of small stable ∞-categories. -/
def catExZero : (catEx.{u} : SSet.{u + 2}) _⦋0⦌ :=
  toCatEx.app _ (CoherentNerve.vertexOf catExPoint.{u, u + 1})

/-- **The point is a zero object** of the ∞-category of small stable ∞-categories. -/
theorem isZeroVertex_catExZero : IsZeroVertex (catEx.{u} : SSet.{u + 2}) catExZero :=
  have := isIso_toCatEx.{u}
  isZeroVertex_app_iso (asIso toCatEx.{u}) isZeroVertex_vertexOf_catExPoint.{u, u + 1}

end ComplementaryLemmas

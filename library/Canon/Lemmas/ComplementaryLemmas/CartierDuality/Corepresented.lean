import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Corepresented functors and finite flat algebras

An algebra over an `E∞`-ring is determined up to isomorphism by the functor that it corepresents,
and finite flatness depends only on the isomorphism class.

## Main results

* `ComplementaryLemmas.CartierDuality.vertexIso_corepresented_iff`
* `ComplementaryLemmas.CartierDuality.isFiniteFlat_of_vertexIso`
* `ComplementaryLemmas.CartierDuality.isFiniteFlat_base`
-/

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SSet InfinityCat InfinityFoundations FurtherNotions.MappingSpectrum AlgebraicGeometry.Spectral

namespace ComplementaryLemmas.CartierDuality

/-- Objects are isomorphic exactly when they are isomorphic in the opposite. -/
theorem vertexIso_op_iff {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌} :
    VertexIso X.op (opObjEquiv.symm a) (opObjEquiv.symm b) ↔ VertexIso X b a := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  constructor <;> rintro ⟨i⟩
  · obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    obtain ⟨e, rfl⟩ := exists_opEdge_eq e
    exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class e).1
      ((isInvertibleEdge_opEdge_iff e).1 he))⟩
  · obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1
      ((isInvertibleEdge_opEdge_iff e).2 he))⟩

/-- Two objects with initial elements of one functor to spaces are isomorphic. -/
theorem vertexIso_of_isStronglyInitial {B : SSet.{w + 1}} [Quasicategory B]
    {F : B ⟶ kanComplexNerve.{w}} {v v' : (classifiedFibration F) _⦋0⦌}
    (hv : IsStronglyInitial v) (hv' : IsStronglyInitial v') :
    VertexIso B ((classifiedFibration.proj F).app _ v) ((classifiedFibration.proj F).app _ v') := by
  obtain ⟨e, ⟨I⟩⟩ := hv.exists_invStruct hv'
  have he : IsInvertibleEdge e := ⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1
    (he.map (classifiedFibration.proj F)))⟩

variable {C : AlgebrasOver.{w}} {B B' : C.algebras _⦋0⦌}

/-- The functor corepresented by `B` is `Map(B, -)`. -/
theorem homOfVertex_corepresented (B : C.algebras _⦋0⦌) :
    homOfVertex (C.corepresented B) =
      lift (SSet.const (opObjEquiv.symm B)) (𝟙 _) ≫ C.mapping :=
  (LocalizationExistence.homOfVertex_curry_app _ _).trans (lift_braiding_hom_assoc _ _ _)

/-- **Algebras are isomorphic exactly when they corepresent isomorphic functors.** -/
theorem vertexIso_corepresented_iff :
    VertexIso _ (C.corepresented B) (C.corepresented B') ↔ VertexIso C.algebras B B' := by
  refine ⟨fun h => ?_, fun h => nonempty_hoIso_map (curry ((β_ _ _).hom ≫ C.mapping))
    (vertexIso_op_iff.2 ⟨h.some.symm⟩)⟩
  have key : AreNaturallyEquivalent (homOfVertex (C.corepresented B))
      (homOfVertex (C.corepresented B')) := by
    refine areNaturallyEquivalent_iff_nonempty_iso.2 ?_
    have e (F : ((ihom C.algebras).obj C.spaces) _⦋0⦌) : MapEdge.mapVertex (homOfVertex F) = F :=
      diagramVertex_homOfVertex_eq F
    rw [e, e]
    exact h
  rw [homOfVertex_corepresented, homOfVertex_corepresented] at key
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_mapsFrom C.isClassified_mapping
    (opObjEquiv.symm B)
  obtain ⟨u, hu, hu'⟩ := exists_isStronglyInitial_mapsFrom C.isClassified_mapping
    (opObjEquiv.symm B')
  obtain ⟨t, ht, ht'⟩ := exists_isStronglyInitial_of_isClassifiedBySpaces
    ⟨SatakeTheory.ClassifiedFibration.leftFibrations_proj _, exists_isEquivalenceOver_proj key⟩ hv'
  have := vertexIso_of_isStronglyInitial ht' hu'
  rw [ht, hv, hu] at this
  exact this

/-- An algebra that is isomorphic to a finite flat one is finite flat. -/
theorem isFiniteFlat_of_vertexIso (h : VertexIso C.algebras B B') (hB : C.IsFiniteFlat B) :
    C.IsFiniteFlat B' := by
  obtain ⟨n, F, hF, ⟨r⟩⟩ := hB
  obtain ⟨j⟩ := nonempty_hoIso_map (commutativeAlgebraForget C.modules.proj) h
  exact ⟨n, F, hF, ⟨(Retract.ofIso j.symm).trans r⟩⟩

/-- The ring itself is finite flat. -/
theorem isFiniteFlat_base : C.IsFiniteFlat C.base :=
  ⟨1, Cofan.mk _ fun _ => 𝟙 _, ⟨Cofan.IsColimit.mk _ (fun s => s.inj 0)
    (fun s j => by obtain rfl := Subsingleton.elim j 0; exact Category.id_comp _)
    fun s m hm => (Category.id_comp _).symm.trans (hm 0)⟩, ⟨Retract.refl _⟩⟩

end ComplementaryLemmas.CartierDuality

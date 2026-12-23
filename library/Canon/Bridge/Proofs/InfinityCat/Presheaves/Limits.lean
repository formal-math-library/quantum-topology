import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory

/-!
# Limits of spaces and of functors to spaces

Every space is the colimit of the constant diagram at the point on its points, and colimits of
functors are taken vertex by vertex.  So the comma category of the constant-diagram functor over
a small diagram of spaces has a final object, and spaces have small limits (Lurie, *Higher topos
theory*, Corollary 4.2.4.8).  Limits of functors to spaces are then taken vertex by vertex.

## Main results

* `InfinityCat.hasSmallLimits_kanComplexNerve`: spaces have small limits.
* `InfinityCat.exists_isFinalCone_kanComplexNerve`: in the form of final cones.
* `InfinityCat.exists_isFinalCone_functors_kanComplexNerve`: for functors to spaces.
-/

universe w

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite

namespace InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Every space is the colimit of a small constant diagram at the point. -/
theorem exists_small_isColimitCocone_point (z : SSet.kanComplexNerve.{w} _⦋0⦌) :
    ∃ (K : SSet.{w + 1}) (h : K ⊗ Δ[1] ⟶ SSet.kanComplexNerve.{w}),
      (∀ n, Small.{w} (K.obj n)) ∧ IsColimitCocone h z ∧
        ∀ k, (ι₀ ≫ h).app _ k ∈ ({SSet.kanComplexNerve.point.{w}} : Set _) := by
  let Z := SSet.kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩
  let P : ObjectProperty.FullSubcategory fun Y : SSet.{w} ↦ KanComplex Y := z.obj ⟨⟨0⟩⟩
  let _ : ∀ c, Unique (Z.obj.obj c) := fun c ↦
    { default := SSet.stdSimplex.const 0 0 c
      uniq := fun _ ↦ SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _ }
  obtain ⟨ν, -, hν⟩ := KanExtensions.exists_isColimitCocone_points
    (KanExtensions.detectsByPoints_fullSubcategory Z) P
  refine ⟨_, MapSpace.family ν, fun n => ?_, ?_, fun k => ?_⟩
  · exact (SSet.Ulift.small_obj_iff (sHom Z P) n).2 inferInstance
  · rw [KanNerveConstColimit.eq_vertexOf z]
    exact hν
  · rw [MapSpace.ι₀_family, SSet.const_app_vertex]
    exact (KanNerveConstColimit.eq_vertexOf _).symm

/-- **The infinity-category of spaces has small limits.** -/
theorem hasSmallLimits_kanComplexNerve : HasSmallLimits.{w} SSet.kanComplexNerve.{w} := by
  intro K hK p
  have hfill : HasSmallFillers.{w} SSet.kanComplexNerve.{w} :=
    hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_simplicialNerve _)
  obtain ⟨u, hu⟩ := exists_isStronglyFinal_overObjects_of_generators hfill
    (fun L hL => hasColimitsOfShape_kanComplexNerve hL) {SSet.kanComplexNerve.point.{w}}
    exists_small_isColimitCocone_point (hfill.functors hK) (curry (snd K SSet.kanComplexNerve.{w}))
    (fun L _ => preservesColimitsOfShape_constDiagrams L) (SSet.diagramVertex p)
  exact exists_isLimitOfDiagram_of_overObjects p u hu

/-- Every small diagram of spaces has a cone that is final over it. -/
theorem exists_isFinalCone_kanComplexNerve {K : SSet.{w + 1}} (hK : ∀ n, Small.{w} (K.obj n))
    (p : K ⟶ SSet.kanComplexNerve.{w}) :
    ∃ (c : K ⊗ Δ[1] ⟶ SSet.kanComplexNerve.{w}) (y : SSet.kanComplexNerve.{w} _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y := by
  obtain ⟨c, hc⟩ := hasSmallLimits_kanComplexNerve K hK p
  exact ⟨coneCylinder c, coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
    (isLimitCone_iff_isFinalCone c).1 hc⟩

/-- Every small diagram of functors to spaces has a final cone, taken vertex by vertex. -/
theorem exists_isFinalCone_functors_kanComplexNerve {I K : SSet.{w + 1}}
    (hK : ∀ n, Small.{w} (K.obj n)) (q : K ⟶ (ihom I).obj SSet.kanComplexNerve.{w}) :
    ∃ (h : K ⊗ Δ[1] ⟶ (ihom I).obj SSet.kanComplexNerve.{w})
      (x : ((ihom I).obj SSet.kanComplexNerve.{w}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = SSet.const x ∧ IsFinalCone h x ∧
        ∀ i : I _⦋0⦌, IsFinalCone (h ≫ SSet.evalAt _ i) ((SSet.evalAt _ i).app _ x) :=
  exists_isFinalCone_evalAt q (exists_isFinalCone_kanComplexNerve hK)

end InfinityCat

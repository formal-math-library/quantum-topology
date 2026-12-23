import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.TensorColimitsDetect

/-!
# The tensor product of sheaves preserves colimits in each variable

When the modules over each semifree dg algebra have a tensor product preserving colimits of a
shape in each variable, and colimits of sheaves of this shape exist and are detected by the
evaluations, the same holds of quasi-coherent sheaves on every prestack.

## Main results

* `DerivedGeometry.exists_algebraVertex_eq`
* `DerivedGeometry.Prestack.isCompatibleWithColimitsOfShape_qcohProj`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

/-- A vertex of a coherent nerve is that of its object. -/
theorem CoherentNerve.eq_ofNerve_obj_zero {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    (S : (SimplicialNerve C) _⦋0⦌) :
    S = (CoherentNerve.ofNerve C).app (op ⦋0⦌) (nerveEquiv.symm (S.obj ⟨⟨0⟩⟩)) := by
  have : Subsingleton (Fin ((unop (op ⦋0⦌)).len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ => by rw [Subsingleton.elim i 0]; rfl) fun i j => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine (Category.comp_id _).trans ?_
  ext d σ
  exact (CoherentNerve.map_app_eq_constSimplex S (𝟙 _)
    (fun p => SimplicialThickening.hom_ext _ _ p _ fun t => by
      obtain rfl : t = ⟨0⟩ := Subsingleton.elim _ _
      exact ⟨fun _ => by simp [SimplicialThickening.id_I],
        fun _ => SimplicialThickening.Path.left p⟩) d σ).trans
    (congrArg (CoherentNerve.constSimplex · d) ((CoherentNerve.underlying S).map_id _))

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Every vertex of the infinity-category of dg algebras is that of a semifree algebra. -/
theorem exists_algebraVertex_eq (x : (DGAlgebra k) _⦋0⦌) :
    ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, algebraVertex R = x :=
  ⟨_, (CoherentNerve.eq_ofNerve_obj_zero x).symm⟩

namespace Prestack

variable [Algebra ℚ k] [Quasicategory (DGAlgebra k)]

/-- The tensor product of sheaves preserves colimits of a shape in each variable, as soon as
that of modules does and such colimits of sheaves exist and are detected by evaluations. -/
theorem isCompatibleWithColimitsOfShape_qcohProj (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (Y : Prestack k) (K : SSet.{u + 1})
    (hmod : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
    (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      IsSymmetricMonoidal (modProj (algebraVertex R)))
    (hc : HasColimitsOfShape K (QCoh Y : SSet.{u + 1}))
    (hdet : ∀ (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = const x → (IsColimitCocone d x ↔
        ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
          IsColimitCocone (d ≫ underlyingEvaluation Y y)
            ((underlyingEvaluation Y y).app _ x))) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (qcohProj Y) := by
  refine isCompatibleWithColimitsOfShape_of_detects (isSymmetricMonoidal_qcohProj hq Y)
    (fun y => ?_) (isSymMonFunctor_evaluation hq Y) hc (fun y => ?_) hdet
  · obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
    exact hR ▸ hsm R
  · obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
    exact hR ▸ hmod R

end Prestack

end DerivedGeometry

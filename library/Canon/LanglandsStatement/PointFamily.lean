import Canon.DerivedGeometry.PointPrestack
import Canon.InfinityCat.CorrespondenceFibre
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.LanglandsStatement.LocalSystemPoints
import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily

/-!
# Complexes over the operations of Hecke actions

Complexes with their tensor product form a symmetric monoidal infinity-category, which is pulled
back here to the operators of Hecke actions: complexes lie over the module and over every other
colour, and an operation takes their tensor product.  In the form of the families on correspondences
this has a point as the space of every operation.  It is where global sections of sheaves on the
spectral spaces take values, pullback from it being their left adjoint.

## Main definitions

* `LanglandsStatement.pointFamily k`: the family, with `pointFamily.proj`.
* `LanglandsStatement.pointFamily.toLocalSystems X W`: pullback to the spectral spaces.
* `LanglandsStatement.pointFamily.fromComplexes k`: the complexes in the fibre over the module
  without labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

variable (k : Type u) [Field k] [CharZero k]

/-- The points: every pair of an operation and an animated algebra is one. -/
abbrev pointSpaces : SSet.{u + 1} :=
  nerve HeckeOperation.{u} ⊗ animatedAlgebras k

/-- **Complexes over the operators of Hecke actions**: the symmetric monoidal infinity-category of
complexes, pulled back along the map of the operators to pointed finite sets.  So a complex lies
over every colour, the module as well as the algebra, and an operation takes a tuple of complexes to
its tensor product.  Global sections of sheaves on the spectral spaces have values here.  To map to
and from the families on these spaces it is written as they are, as the family on correspondences
whose space over every operation is a point.  Here `k` is any field of characteristic zero, as in
the source.

See more: glc-i-construction-functor p.10
Convention: complexes with their tensor product, pulled back to the operators (Lurie, HA 4.2.1.16, 4.8.2.22), up to equivalence, as a family on correspondences whose spaces are points; this is where global sections of sheaves on the spectral spaces take values linearly; every colour has complexes over it. -/
def pointFamily : SSet.{u + 1} :=
  correspondenceFamily
    (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _)
    (pullback.snd (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k))
    (moduleFamilyProj k)

/-- The family lies over the operators.  Here `k` is any field of characteristic zero, as in the
source.

See more: glc-i-construction-functor p.10 -/
def pointFamily.proj : pointFamily k ⟶ nerve HeckeActionOperad.{u + 1} :=
  correspondenceFamily.proj _ _ _

/-- The points over the identity of the module without labels. -/
abbrev pointFamily.identityPoints (r : Fin (HeckeActionOperad.toFinPtd.obj
    (HeckeActionOperad.moduleObject.{u + 1} 0)).card) : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm (Operation.identity _ r)) :
      Δ[0] ⟶ nerve HeckeOperation.{u})
    (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _)

variable (r : Fin (HeckeActionOperad.toFinPtd.obj
    (HeckeActionOperad.moduleObject.{u + 1} 0)).card)

omit [CharZero k] in
/-- Such a point and its dg algebra make a dg point of the point. -/
theorem pointFamily.range_identityPoints_le :
    SSet.Subcomplex.range (lift (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _)
      (pullback.snd _ _ ≫ pullback.snd _ _) :
        pointFamily.identityPoints k r ⟶ (Prestack.point k).points ⊗ DGAlgebra k) ≤
      Prestack.dgPoints (Prestack.point k) := by
  rintro d _ ⟨x, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k)) (g := toAnimated k)) d)
    ((pullback.snd _ _ : pointFamily.identityPoints k r ⟶ _).app d x)

/-- **Complexes in the fibre over the module without labels**: a complex gives its module at every
point over the identity of the module.  Here `k` is any field of characteristic zero, as in the
source.

See more: glc-i-construction-functor p.10 -/
def pointFamily.fromComplexes : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶
    fibre (pointFamily.proj k) (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) :=
  correspondenceFamily.sectionsToFibre (r := (⟨0, Nat.succ_pos _⟩ : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s _) _ _ (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (Prestack.point k))
    (SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k _))
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))

variable {k} (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- A point of the spectral spaces over its operation and its algebra. -/
abbrev localSystemPoints.toPointSpaces : (localSystemPoints X W).left ⟶ pointSpaces k :=
  lift (localSystemPoints.toOperation X W) (localSystemPoints.toAlgebras X W)

/-- Pullback from the point to the spectral spaces, over every operation.  The source has a smooth
complete curve `X` over an algebraically closed field and the classifying stack of the dual group;
here `X` is any scheme over any field of characteristic zero and `W` any prestack.

See more: gaitsgory-outline-gl2 p.33
Convention: only the pullback is built; the global sections are stated as right adjoint to it where they are used. -/
def pointFamily.toLocalSystems : pointFamily k ⟶
    correspondenceFamily
      (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k) :=
  correspondenceFamily.pullback (moduleFamilyProj k)
    (dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
      (localSystemPoints.toPointSpaces X W) (lift_snd _ _))
    (by
      rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, lift_fst])
    (pullback.lift_snd _ _ _)

/-- Pullback from the point lies over the operators. -/
lemma pointFamily.toLocalSystems_proj :
    pointFamily.toLocalSystems X W ≫ correspondenceFamily.proj _ _ _ = pointFamily.proj k :=
  correspondenceFamily.pullback_proj _ _ _ _

end LanglandsStatement

end

import Canon.CobordismLurie.Equivariant.Proofs.Curry
import Canon.Lemmas.CobordismLurie.Equivariant.Projection

/-!
# Invariance of equivariant maps in a free source

Restriction along the projection `EG × P → P` followed by the exponential law is a weak homotopy
equivalence to the homotopy fixed points of the mapping space, natural in `P`. So the invariance
of homotopy fixed points in the target gives invariance in the source.

## Main results

* `CobordismLurie.Equivariant.isWeakEquivalence_toHomotopyFixedPointsMappingSpace`: the map to
  the homotopy fixed points of the mapping space.
* `CobordismLurie.Equivariant.isWeakEquivalence_precompose_of_free`: invariance in the source.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  CobordismLow

open homotopyFixedPoints (universalSpace)

namespace CobordismLurie.Equivariant

variable {G P P' Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G P'] [ModObj G Y]

/-- The equivariant maps out of a free simplicial set map by a weak homotopy equivalence to the
homotopy fixed points of the mapping space. -/
theorem isWeakEquivalence_toHomotopyFixedPointsMappingSpace (hP : IsLevelwiseFree G P) :
    HigherCat.IsWeakEquivalence (toHomotopyFixedPointsMappingSpace G P Y) := by
  let _ := tensorModObj G (universalSpace G) P
  let _ := mappingSpaceModObj G P Y
  have := isModHom_snd_tensorModObj G (universalSpace G) P
  exact (isWeakEquivalence_precomp_snd_universalSpace hP).comp
    (@isWeakEquivalence_of_isIso _ _ _ (equivariantCurryIso G (universalSpace G) P Y).isIso_hom)

/-- The map to the homotopy fixed points of the mapping space is natural in the source. -/
theorem precompose_comp_toHomotopyFixedPointsMappingSpace (v : P' ⟶ P) [IsModHom G v] :
    letI := mappingSpaceModObj G P Y
    letI := mappingSpaceModObj G P' Y
    haveI := isModHom_ihomPrecomp (G := G) Y v
    equivariantPrecompose (G := G) v Y ≫ toHomotopyFixedPointsMappingSpace G P' Y =
      toHomotopyFixedPointsMappingSpace G P Y ≫
        equivariantPostcompose (G := G) (universalSpace G) (ihomPrecomp v Y) := by
  let _ := tensorModObj G (universalSpace G) P
  let _ := tensorModObj G (universalSpace G) P'
  let _ := mappingSpaceModObj G P Y
  let _ := mappingSpaceModObj G P' Y
  have := isModHom_snd_tensorModObj G (universalSpace G) P
  have := isModHom_snd_tensorModObj G (universalSpace G) P'
  have := isModHom_whiskerLeft (G := G) (universalSpace G) v
  have := isModHom_ihomPrecomp (G := G) Y v
  have h : equivariantPrecompose (G := G) (snd (universalSpace G) P) Y ≫
      equivariantPrecompose (universalSpace G ◁ v) Y =
      equivariantPrecompose (G := G) v Y ≫
        equivariantPrecompose (snd (universalSpace G) P') Y := by
    ext n a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext x
    rfl
  refine ((Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (equivariantCurryIso G (universalSpace G) P' Y).hom) h.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg
    (equivariantPrecompose (G := G) (snd (universalSpace G) P) Y ≫ ·)
      (equivariantCurryIso_hom_naturality (universalSpace G) Y v))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **An equivariant weak homotopy equivalence of free simplicial sets induces a weak homotopy
equivalence of equivariant maps into a Kan complex.** -/
theorem isWeakEquivalence_precompose_of_free [SSet.KanComplex Y] (hP : IsLevelwiseFree G P)
    (hP' : IsLevelwiseFree G P') (v : P' ⟶ P) [IsModHom G v]
    (hv : HigherCat.IsWeakEquivalence v) :
    HigherCat.IsWeakEquivalence (equivariantPrecompose (G := G) v Y) := by
  let _ := mappingSpaceModObj G P Y
  let _ := mappingSpaceModObj G P' Y
  have := isModHom_ihomPrecomp (G := G) Y v
  have hpost : HigherCat.IsWeakEquivalence
      (equivariantPostcompose (G := G) (universalSpace G) (ihomPrecomp v Y)) :=
    isWeakEquivalence_equivariantPostcomp (fun _ p => smulApp_universalSpace_injective G p) _
      (by rw [ihomPrecomp_eq_pre]; exact hv.pre_app Y)
  refine (isWeakEquivalence_toHomotopyFixedPointsMappingSpace hP').of_comp_right ?_
  rw [precompose_comp_toHomotopyFixedPointsMappingSpace]
  exact (isWeakEquivalence_toHomotopyFixedPointsMappingSpace hP).comp hpost

end CobordismLurie.Equivariant

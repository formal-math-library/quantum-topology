import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Setup

/-!
# The two squares over the base of the bundle and the map between them

The pairs lie over the orbits and the lifted singular simplices of the bundle, both over those of
the base; the singular simplices of the pullback lie over those of the realisation and of the
bundle, both over those of the base. Restriction to standard simplices, the unit of the
realisation and the comparison map carry the first square to the second.

## Main definitions

* `CobordismLurie.SpaceModel.projL`, `CobordismLurie.SpaceModel.singProj`: the bundle.
* `CobordismLurie.SpaceModel.orbitMk`, `CobordismLurie.SpaceModel.singMark`.
* `CobordismLurie.SpaceModel.totalToMark`, `CobordismLurie.SpaceModel.totalToBundle`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

noncomputable section

namespace CobordismLurie.SpaceModel

attribute [local instance] pairsModObj

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] [TopologicalSpace X] {π : P → X}
  (h : IsPrincipalBundle G π) (F : SSet.{w}) [ModObj (extL.{w} G) F]

/-- The bundle on lifted singular complexes. -/
def projL : extL.{w} P ⟶ extL.{w} X :=
  liftSSet.map.{w} (extSing.map (⟨π, h.continuous⟩ : C(P, X)))

/-- The bundle on singular complexes of the lifted spaces. -/
def singProj : sing (ULift.{w} P) ⟶ sing (ULift.{w} X) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fun p => ULift.up (π p.down),
    continuous_uliftUp.comp (h.continuous.comp continuous_uliftDown)⟩)

variable (G P) in
/-- The orbit of a pair. -/
def orbitMk : pairs P F ⟶ orbits G P F where
  app _ := ↾fun x => orbitPair (extL.{w} G) (extL.{w} P) F x.1 x.2
  naturality _ _ _ := rfl

/-- The map of the realisation to the base, on singular complexes. -/
def singMark : sing (SSet.toTop.obj (orbits G P F)) ⟶ sing (ULift.{w} X) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fun b => ULift.up (markMap h F b),
    continuous_uliftUp.comp (markMap h F).continuous⟩)

/-- The marked point of a point of the pullback. -/
def totalToMark : sing (Total h F) ⟶ sing (SSet.toTop.obj (orbits G P F)) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩)

/-- The point of the bundle of a point of the pullback. -/
def totalToBundle : sing (Total h F) ⟶ sing (ULift.{w} P) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fun q => ULift.up q.1.2,
    continuous_uliftUp.comp (continuous_snd.comp continuous_subtype_val)⟩)

omit [IsTopologicalGroup G] [ContinuousSMul G P] in
/-- Restriction to standard simplices commutes with the bundle. -/
theorem projL_liftToSing :
    projL h ≫ liftToSing.{w} X = liftToSing.{w} P ≫ singProj h := by
  ext c σ
  apply ((TopCat.of (ULift.{w} X)).toSSetObjEquiv c).injective
  exact ContinuousMap.ext fun z => rfl

/-- The unit followed by the map of the realisation is restriction of the orbits' images. -/
theorem baseMap_liftToSing :
    baseMap h F ≫ liftToSing.{w} X = sSetTopAdj.unit.app (orbits G P F) ≫ singMark h F :=
  ((sSetTopAdj.homEquiv _ (TopCat.of (ULift.{w} X))).apply_symm_apply
    (baseMap h F ≫ liftToSing.{w} X)).symm.trans (sSetTopAdj.homEquiv_unit ..)

/-- Over the realisation the comparison map is the unit on orbits. -/
theorem compare_totalToMark :
    compare h F ≫ totalToMark h F = orbitMk G P F ≫ sSetTopAdj.unit.app (orbits G P F) := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply ((TopCat.of (SSet.toTop.obj (orbits G P F))).toSSetObjEquiv c).injective
  refine ContinuousMap.ext fun z => ?_
  exact congrArg (fun q : Total h F => q.1.1) (compare_apply h F x z)

/-- Over the bundle the comparison map is restriction to standard simplices. -/
theorem compare_totalToBundle :
    compare h F ≫ totalToBundle h F = fst (extL.{w} P) F ≫ liftToSing.{w} P := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply ((TopCat.of (ULift.{w} P)).toSSetObjEquiv c).injective
  refine ContinuousMap.ext fun z => ?_
  refine (congrArg (fun q : Total h F => ULift.up q.1.2) (compare_apply h F x z)).trans ?_
  exact (congrArg (fun k : C(stdSimplex ℝ (Fin (c.unop.len + 1)), ULift.{w} P) => k z)
    (((TopCat.of (ULift.{w} P)).toSSetObjEquiv c).apply_symm_apply
      (liftSimplex (n := c) (ULift.down x.1 : C(ExtSimplex c.unop.len, P))))).symm

end CobordismLurie.SpaceModel

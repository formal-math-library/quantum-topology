import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.SSet.RealizationComponents

/-!
# A space with a continuous action for a simplicial set with an action of the singular group

Let `π : P → X` be a small principal bundle of a topological group `G` and let `F` be a simplicial
set in any universe with an action of the lifted singular group of `G`. The orbits of the pairs of
a singular simplex of `P` and a simplex of `F` lie over the singular simplices of `X`, so their
realisation maps to `X`; the pullback of `P` along this map is a space with a continuous action of
`G`, and each pair gives a singular simplex of it.

## Main definitions

* `CobordismLurie.SpaceModel.singModObj`: the action on singular simplices of a large space.
* `CobordismLurie.SpaceModel.pairs`, `CobordismLurie.SpaceModel.orbits`: pairs and their orbits.
* `CobordismLurie.SpaceModel.Total`: the space.
* `CobordismLurie.SpaceModel.compare`: the map from the pairs to its singular simplices.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

noncomputable section

namespace CobordismLurie.SpaceModel

/-- The lifted extended singular complex of a small space. -/
abbrev extL (X : Type) [TopologicalSpace X] : SSet.{w} :=
  liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop X)

/-- The singular complex of a space on standard simplices. -/
abbrev sing (Y : Type w) [TopologicalSpace Y] : SSet.{w} := TopCat.toSSet.obj (TopCat.of Y)

/-- The lift to the larger universe of the restriction of an extended simplex of a small space to
the standard simplex. -/
def liftSimplex {X : Type} [TopologicalSpace X] {n : SimplexCategoryᵒᵖ}
    (σ : C(ExtSimplex n.unop.len, X)) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), ULift.{w} X) :=
  ⟨fun z => ULift.up (σ (ExtSimplex.ofStdSimplex z)),
    continuous_uliftUp.comp (σ.continuous.comp (stdSimplexIncl n.unop.len).continuous)⟩

/-- Restriction to standard simplices, on lifted complexes. -/
def liftToSing (X : Type) [TopologicalSpace X] : extL.{w} X ⟶ sing (ULift.{w} X) where
  app n := ↾fun σ => ((TopCat.of (ULift.{w} X)).toSSetObjEquiv n).symm
    (liftSimplex (n := n) (ULift.down σ : C(ExtSimplex n.unop.len, X)))
  naturality n m θ := by
    ext σ
    apply ((TopCat.of (ULift.{w} X)).toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun z => ?_
    refine (congrArg (fun k : C(stdSimplex ℝ (Fin (m.unop.len + 1)), ULift.{w} X) => k z)
      (((TopCat.of (ULift.{w} X)).toSSetObjEquiv m).apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ (toSSet_map_apply (TopCat.of (ULift.{w} X)) θ _ z).symm
    refine Eq.trans ?_ (congrArg
      (fun k : C(stdSimplex ℝ (Fin (n.unop.len + 1)), ULift.{w} X) =>
        k (stdSimplex.map θ.unop.toOrderHom z))
      (((TopCat.of (ULift.{w} X)).toSSetObjEquiv n).apply_symm_apply _)).symm
    exact congrArg (fun s => ULift.up ((ULift.down σ : C(ExtSimplex n.unop.len, X)) s))
      (ExtSimplex.map_ofStdSimplex _ z)

section Action

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Y : Type w)
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- A lifted simplex of the group times a singular simplex of the space, on the standard
simplex. -/
def smulSing (n : SimplexCategoryᵒᵖ) (g : (extL.{w} G).obj n) (y : (sing Y).obj n) :
    (sing Y).obj n :=
  ((TopCat.of Y).toSSetObjEquiv n).symm
    ⟨fun z => (ULift.down g : C(ExtSimplex n.unop.len, G)) (ExtSimplex.ofStdSimplex z) •
        (TopCat.of Y).toSSetObjEquiv n y z,
      ((ULift.down g : C(ExtSimplex n.unop.len, G)).continuous.comp
        (stdSimplexIncl n.unop.len).continuous).smul
          ((TopCat.of Y).toSSetObjEquiv n y).continuous⟩

omit [IsTopologicalGroup G] in
/-- The values of a product with a singular simplex. -/
theorem toSSetObjEquiv_smulSing (n : SimplexCategoryᵒᵖ) (g : (extL.{w} G).obj n)
    (y : (sing Y).obj n) (z : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (TopCat.of Y).toSSetObjEquiv n (smulSing G Y n g y) z =
      (ULift.down g : C(ExtSimplex n.unop.len, G)) (ExtSimplex.ofStdSimplex z) •
        (TopCat.of Y).toSSetObjEquiv n y z := by
  rw [smulSing, Equiv.apply_symm_apply]
  rfl

/-- The lifted extended singular complex of a small group acts on the singular complex of a
space with a continuous action. -/
@[reducible]
def singModObj : ModObj (extL.{w} G) (sing Y) where
  smul :=
    { app := fun n => ↾fun p => smulSing G Y n p.1 p.2
      naturality := fun n m θ => by
        ext ⟨g, y⟩
        apply ((TopCat.of Y).toSSetObjEquiv m).injective
        refine ContinuousMap.ext fun z => ?_
        refine (toSSetObjEquiv_smulSing G Y m _ _ z).trans ?_
        refine Eq.trans ?_ ((toSSet_map_apply (TopCat.of Y) θ _ z).trans
          (toSSetObjEquiv_smulSing G Y n g y _)).symm
        exact congrArg₂ (fun a b => a • b)
          (congrArg (ULift.down g : C(ExtSimplex n.unop.len, G))
            (ExtSimplex.map_ofStdSimplex _ z))
          (toSSet_map_apply (TopCat.of Y) θ y z) }
  one_smul := by
    ext n ⟨e, y⟩
    apply ((TopCat.of Y).toSSetObjEquiv n).injective
    refine ContinuousMap.ext fun z => ?_
    exact (toSSetObjEquiv_smulSing G Y n _ y z).trans (one_smul G _)
  mul_smul := by
    ext n ⟨⟨a, b⟩, y⟩
    apply ((TopCat.of Y).toSSetObjEquiv n).injective
    refine ContinuousMap.ext fun z => ?_
    refine (toSSetObjEquiv_smulSing G Y n _ y z).trans ?_
    refine Eq.trans ?_ ((toSSetObjEquiv_smulSing G Y n a _ z).trans (congrArg _
      (toSSetObjEquiv_smulSing G Y n b y z))).symm
    exact mul_smul _ _ _

end Action

section Model

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] [TopologicalSpace X] {π : P → X}
  (h : IsPrincipalBundle G π) (F : SSet.{w}) [ModObj (extL.{w} G) F]

/-- The pairs of a singular simplex of the bundle and a simplex of `F`. -/
abbrev pairs (P : Type) [TopologicalSpace P] (F : SSet.{w}) : SSet.{w} := extL.{w} P ⊗ F

variable (G P) in
/-- The group acts on both entries of a pair. -/
@[reducible]
def pairsModObj : ModObj (extL.{w} G) (pairs P F) := tensorModObj (extL.{w} G) (extL.{w} P) F

variable (G P) in
/-- The orbits of the pairs. -/
abbrev orbits : SSet.{w} := orbitProd (extL.{w} G) (extL.{w} P) F

/-- The orbits of the singular simplices of the bundle map to those of the base. -/
def orbitToBase : orbitSSet (extL.{w} G) (extL.{w} P) ⟶ extL.{w} X where
  app c := ↾Quot.lift
    (fun p : (extL.{w} P).obj c => (ULift.up ((⟨π, h.continuous⟩ : C(P, X)).comp
      (ULift.down p : C(ExtSimplex c.unop.len, P))) : (extL.{w} X).obj c))
    (by
      rintro p _ ⟨g, rfl⟩
      exact congrArg ULift.up (ContinuousMap.ext fun s =>
        (h.map_smul ((ULift.down g : C(ExtSimplex c.unop.len, G)) s)
          ((ULift.down p : C(ExtSimplex c.unop.len, P)) s)).symm))
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ p => rfl

/-- The orbit of a pair lies over the image of its first entry. -/
def baseMap : orbits G P F ⟶ extL.{w} X :=
  orbitFst (extL.{w} G) (extL.{w} P) F ≫ orbitToBase h

/-- The map from the realisation of the orbits to the base. -/
def markMap : C(SSet.toTop.obj (orbits G P F), X) :=
  (⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{w} X, X)).comp
    ((sSetTopAdj.homEquiv _ (TopCat.of (ULift.{w} X))).symm
      (baseMap h F ≫ liftToSing.{w} X)).hom

/-- On the characteristic map of the orbit of a pair the map to the base is the image of the
first entry. -/
theorem markMap_orbitPair {c : SimplexCategoryᵒᵖ} (p : (extL.{w} P).obj c) (f : F.obj c)
    (z : stdSimplex ℝ (Fin (c.unop.len + 1))) :
    markMap h F (SSet.toTopSimplexMap (X := orbits G P F) (n := c.unop)
        (orbitPair (extL.{w} G) (extL.{w} P) F p f) z) =
      π ((ULift.down p : C(ExtSimplex c.unop.len, P)) (ExtSimplex.ofStdSimplex z)) := by
  have e := (sSetTopAdj.homEquiv_unit ..).symm.trans
    ((sSetTopAdj.homEquiv _ (TopCat.of (ULift.{w} X))).apply_symm_apply
      (baseMap h F ≫ liftToSing.{w} X))
  have e' := congrArg (fun k => ((TopCat.of (ULift.{w} X)).toSSetObjEquiv c
    (k.app c (orbitPair (extL.{w} G) (extL.{w} P) F p f)) z).down) e
  refine Eq.trans e' ?_
  exact congrArg ULift.down (congrArg
    (fun k : C(stdSimplex ℝ (Fin (c.unop.len + 1)), ULift.{w} X) => k z)
    (((TopCat.of (ULift.{w} X)).toSSetObjEquiv c).apply_symm_apply _))

/-- The pullback of the bundle to the realisation of the orbits. -/
abbrev Total : Type w :=
  {q : SSet.toTop.obj (orbits G P F) × P // π q.2 = markMap h F q.1}

/-- The group acts on the pullback through the bundle. -/
instance totalMulAction : MulAction G (Total h F) where
  smul g q := ⟨(q.1.1, g • q.1.2), (h.map_smul g q.1.2).trans q.2⟩
  one_smul q := Subtype.ext (Prod.ext rfl (one_smul G q.1.2))
  mul_smul g g' q := Subtype.ext (Prod.ext rfl (mul_smul g g' q.1.2))

omit [IsTopologicalGroup G] in
/-- The action on the pullback is continuous. -/
instance continuousSMul_total : ContinuousSMul G (Total h F) :=
  ⟨Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_fst.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) _⟩

/-- The singular simplex of the pullback given by a pair. -/
def pairSimplex {c : SimplexCategoryᵒᵖ} (x : (pairs P F).obj c) :
    C(stdSimplex ℝ (Fin (c.unop.len + 1)), Total h F) :=
  ⟨fun z => ⟨(SSet.toTopSimplexMap (X := orbits G P F) (n := c.unop)
      (orbitPair (extL.{w} G) (extL.{w} P) F x.1 x.2) z,
      (ULift.down x.1 : C(ExtSimplex c.unop.len, P)) (ExtSimplex.ofStdSimplex z)),
      (markMap_orbitPair h F x.1 x.2 z).symm⟩,
    Continuous.subtype_mk
      ((SSet.toTopSimplexMap (X := orbits G P F) (n := c.unop) _).continuous.prodMk
      ((ULift.down x.1 : C(ExtSimplex c.unop.len, P)).continuous.comp
        (stdSimplexIncl c.unop.len).continuous)) _⟩

/-- The map from the pairs to the singular simplices of the pullback. -/
def compare : pairs P F ⟶ sing (Total h F) where
  app c := ↾fun x => ((TopCat.of (Total h F)).toSSetObjEquiv c).symm (pairSimplex h F x)
  naturality c d θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ((TopCat.of (Total h F)).toSSetObjEquiv d).injective
    refine ContinuousMap.ext fun z => ?_
    refine (congrArg (fun k : C(stdSimplex ℝ (Fin (d.unop.len + 1)), Total h F) => k z)
      (((TopCat.of (Total h F)).toSSetObjEquiv d).apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ (toSSet_map_apply (TopCat.of (Total h F)) θ _ z).symm
    refine Eq.trans ?_ (congrArg (fun k : C(stdSimplex ℝ (Fin (c.unop.len + 1)), Total h F) =>
        k (stdSimplex.map θ.unop.toOrderHom z))
      (((TopCat.of (Total h F)).toSSetObjEquiv c).apply_symm_apply _)).symm
    exact Subtype.ext (Prod.ext
      (SSet.toTopSimplexMap_map (X := orbits G P F) θ.unop
        (orbitPair (extL.{w} G) (extL.{w} P) F x.1 x.2) z)
      (congrArg (ULift.down x.1 : C(ExtSimplex c.unop.len, P)) (ExtSimplex.map_ofStdSimplex _ z)))

/-- The values of the map on a pair. -/
theorem compare_apply {c : SimplexCategoryᵒᵖ} (x : (pairs P F).obj c)
    (z : stdSimplex ℝ (Fin (c.unop.len + 1))) :
    (TopCat.of (Total h F)).toSSetObjEquiv c ((compare h F).app c x) z = pairSimplex h F x z :=
  congrArg (fun k : C(stdSimplex ℝ (Fin (c.unop.len + 1)), Total h F) => k z)
    (((TopCat.of (Total h F)).toSSetObjEquiv c).apply_symm_apply _)

attribute [local instance] singModObj pairsModObj

/-- The map from the pairs commutes with the action. -/
theorem isModHom_compare : IsModHom (extL.{w} G) (compare h F) := by
  refine (isModHom_iff_smulApp (extL.{w} G) _ _ _).2 fun c g x => ?_
  apply ((TopCat.of (Total h F)).toSSetObjEquiv c).injective
  refine ContinuousMap.ext fun z => ?_
  refine (compare_apply h F _ z).trans ?_
  refine Eq.trans ?_ (toSSetObjEquiv_smulSing G (Total h F) c g _ z).symm
  refine Eq.trans ?_ (congrArg _ (compare_apply h F x z)).symm
  exact Subtype.ext (Prod.ext
    (congrArg (fun o => SSet.toTopSimplexMap (X := orbits G P F) (n := c.unop) o z)
      (orbitPair_smul (extL.{w} G) (extL.{w} P) F g x.1 x.2)) rfl)

end Model

end CobordismLurie.SpaceModel

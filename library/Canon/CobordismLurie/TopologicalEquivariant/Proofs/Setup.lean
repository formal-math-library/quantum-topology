import Canon.CobordismLurie.StandardEquivariant
import Canon.CobordismLurie.TopologicalEquivariant
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.SSet.RealizationComponents

/-!
# The spaces and simplicial sets through which the comparison of equivariant maps is proved

For a principal bundle `π : P → X` and a space `Y` with an action of the group, the continuous
equivariant maps on standard simplices, their passage to singular complexes, and the two spaces
over the realisation of the extended singular complex of `X`: the pullback of the bundle and the
space of paths in the bundle that end over it.

## Main definitions

* `CobordismLurie.TopEq.singModObj`: the singular simplices of the group act on the singular
  simplices of `Y` on standard simplices.
* `CobordismLurie.TopEq.stdHom`: continuous equivariant maps on standard simplices.
* `CobordismLurie.TopEq.restrict`, `CobordismLurie.TopEq.stdSingularMap`: the comparisons.
* `CobordismLurie.TopEq.realisationMap`: the map from the realisation of the extended singular
  complex to the space.
* `CobordismLurie.TopEq.Pulled`, `CobordismLurie.TopEq.PathsOver`: the two spaces over it.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismLurie.TopEq

/-- The extended singular complex of a space. -/
abbrev ext (X : Type) [TopologicalSpace X] : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop X

/-- The singular complex of a space on standard simplices. -/
abbrev sing (X : Type) [TopologicalSpace X] : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)

/-- The topological simplex. -/
abbrev Simplex (l : ℕ) : Type := stdSimplex ℝ (Fin (l + 1))

/-- The map of topological simplices of a simplicial operator. -/
abbrev simplexMap {n m : SimplexCategory} (θ : n ⟶ m) : C(Simplex n.len, Simplex m.len) :=
  stdSimplexOperator θ

/-- The maps of topological simplices of a composite. -/
theorem simplexMap_comp {n m k : SimplexCategory} (θ : n ⟶ m) (τ : m ⟶ k) (x : Simplex n.len) :
    simplexMap (θ ≫ τ) x = simplexMap τ (simplexMap θ x) :=
  stdSimplexOperator_comp θ τ x

/-- Restriction to the standard simplex commutes with the simplicial operators. -/
theorem extSimplexMap_ofStdSimplex {n m : SimplexCategory} (θ : n ⟶ m) (x : Simplex n.len) :
    extSimplexMap θ (ExtSimplex.ofStdSimplex x) = ExtSimplex.ofStdSimplex (simplexMap θ x) :=
  ExtSimplex.map_ofStdSimplex _ x

section Action

variable (G Y : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- A simplex of the group times a singular simplex of the space, on the standard simplex. -/
def smulSing (n : SimplexCategoryᵒᵖ) (g : C(ExtSimplex n.unop.len, G)) (y : (sing Y).obj n) :
    (sing Y).obj n :=
  ((TopCat.of Y).toSSetObjEquiv n).symm
    ⟨fun x => g (ExtSimplex.ofStdSimplex x) • (TopCat.of Y).toSSetObjEquiv n y x,
      (g.continuous.comp (stdSimplexIncl n.unop.len).continuous).smul
        ((TopCat.of Y).toSSetObjEquiv n y).continuous⟩

omit [IsTopologicalGroup G] in
/-- The values of a product with a singular simplex. -/
theorem toSSetObjEquiv_smulSing (n : SimplexCategoryᵒᵖ) (g : C(ExtSimplex n.unop.len, G))
    (y : (sing Y).obj n) (x : Simplex n.unop.len) :
    (TopCat.of Y).toSSetObjEquiv n (smulSing G Y n g y) x =
      g (ExtSimplex.ofStdSimplex x) • (TopCat.of Y).toSSetObjEquiv n y x := by
  rw [smulSing, Equiv.apply_symm_apply]
  rfl

/-- The extended singular complex of the group acts on the singular complex of the space. -/
@[reducible]
def singModObj : ModObj (ext G) (sing Y) where
  smul :=
    { app := fun n => ↾fun p => smulSing G Y n p.1 p.2
      naturality := fun n m θ => by
        ext ⟨g, y⟩
        apply ((TopCat.of Y).toSSetObjEquiv m).injective
        refine ContinuousMap.ext fun x => ?_
        refine (toSSetObjEquiv_smulSing G Y m _ _ x).trans ?_
        refine Eq.trans ?_ ((toSSet_map_apply (TopCat.of Y) θ _ x).trans
          (toSSetObjEquiv_smulSing G Y n g y _)).symm
        exact congrArg₂ (fun a b => a • b)
          (congrArg (show C(ExtSimplex n.unop.len, G) from g) (extSimplexMap_ofStdSimplex θ.unop x))
          (toSSet_map_apply (TopCat.of Y) θ y x) }
  one_smul := by
    ext n ⟨e, y⟩
    apply ((TopCat.of Y).toSSetObjEquiv n).injective
    refine ContinuousMap.ext fun x => ?_
    exact (toSSetObjEquiv_smulSing G Y n _ y x).trans (one_smul G _)
  mul_smul := by
    ext n ⟨⟨a, b⟩, y⟩
    apply ((TopCat.of Y).toSSetObjEquiv n).injective
    refine ContinuousMap.ext fun x => ?_
    refine (toSSetObjEquiv_smulSing G Y n _ y x).trans ?_
    refine Eq.trans ?_ ((toSSetObjEquiv_smulSing G Y n a _ x).trans (congrArg _
      (toSSetObjEquiv_smulSing G Y n b y x))).symm
    exact mul_smul _ _ _

attribute [local instance] singModObj

/-- Restriction to standard simplices is equivariant. -/
theorem isModHom_toSing : IsModHom (ext G) (extSing.toSing Y) := by
  refine (isModHom_iff_smulApp (ext G) _ _ _).2 fun n g y => ?_
  apply ((TopCat.of Y).toSSetObjEquiv n).injective
  refine ContinuousMap.ext fun x => ?_
  refine (extSing.toSing_app_apply n _ x).trans ?_
  refine Eq.trans ?_ (toSSetObjEquiv_smulSing G Y n g _ x).symm
  exact congrArg
    (fun b => (show C(ExtSimplex n.unop.len, G) from g) (ExtSimplex.ofStdSimplex x) • b)
    (extSing.toSing_app_apply n y x).symm

end Action

section Maps

attribute [local instance] singModObj isModHom_toSing

variable (G P Y : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P] [ContinuousSMul G P] [MulAction G Y]
  [ContinuousSMul G Y]

/-- The continuous equivariant maps from `P` to `Y`, with parameters in standard simplices. -/
abbrev stdHom : SSet.{0} := stdTopEquivariantHom G P Y

/-- Restriction of a family of equivariant maps to the standard simplex. -/
def restrict : topEquivariantHom G P Y ⟶ stdHom G P Y where
  app n := ↾fun f => ⟨f.1.comp ((ContinuousMap.id P).prodMap (stdSimplexIncl n.unop.len)),
    fun g p t => f.2 g p (stdSimplexIncl n.unop.len t)⟩
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg (fun z => f.1 (x.1, z)) (extSimplexMap_ofStdSimplex θ.unop x.2)

/-- A continuous family of equivariant maps on a standard simplex gives equivariant maps from
the extended singular complex to the singular complex. -/
def stdSingularMap : stdHom G P Y ⟶ (equivariantHom (ext G) (ext P) (sing Y)).toSSet where
  app n := ↾fun f =>
    ⟨{ app := fun c b => ↾fun (σ : C(ExtSimplex c.unop.len, P)) =>
        ((TopCat.of Y).toSSetObjEquiv c).symm
          (f.1.comp ((σ.comp (stdSimplexIncl c.unop.len)).prodMk (simplexMap b.unop)))
       naturality := fun {c d} θ b => by
        ext σ
        apply ((TopCat.of Y).toSSetObjEquiv d).injective
        refine ContinuousMap.ext fun x => ?_
        refine Eq.trans ?_ (toSSet_map_apply (TopCat.of Y) θ _ x).symm
        refine (congrArg (fun k : C(Simplex d.unop.len, Y) => k x)
          (((TopCat.of Y).toSSetObjEquiv d).apply_symm_apply _)).trans (Eq.trans ?_
            (congrArg (fun k : C(Simplex c.unop.len, Y) => k (simplexMap θ.unop x))
              (((TopCat.of Y).toSSetObjEquiv c).apply_symm_apply _)).symm)
        exact congrArg f.1 (Prod.ext
          (congrArg (show C(ExtSimplex c.unop.len, P) from σ)
            (extSimplexMap_ofStdSimplex θ.unop x))
          (simplexMap_comp θ.unop b.unop x)) },
      fun c b g σ => by
        apply ((TopCat.of Y).toSSetObjEquiv c).injective
        refine ContinuousMap.ext fun x => ?_
        refine Eq.trans ?_ (toSSetObjEquiv_smulSing G Y c g _ x).symm
        exact f.2 _ _ _⟩
  naturality n m θ := by
    ext f
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext σ
    apply ((TopCat.of Y).toSSetObjEquiv c).injective
    refine ContinuousMap.ext fun x => ?_
    exact congrArg (fun z => f.1 ((show C(ExtSimplex c.unop.len, P) from σ)
      (ExtSimplex.ofStdSimplex x), z)) (simplexMap_comp b.unop θ.unop x).symm

/-- Composing with restriction to standard simplices the passage to singular complexes is
restricting the parameter and passing to singular complexes. -/
theorem singularEquivariantMap_toSing :
    singularEquivariantMap G P Y ≫
        CobordismLow.equivariantPostcomp (ext P) (extSing.toSing Y) =
      restrict G P Y ≫ stdSingularMap G P Y := by
  ext n f
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext σ
  apply ((TopCat.of Y).toSSetObjEquiv c).injective
  refine ContinuousMap.ext fun x => ?_
  refine (extSing.toSing_app_apply c _ x).trans ?_
  exact congrArg (fun z => f.1 ((show C(ExtSimplex c.unop.len, P) from σ)
    (ExtSimplex.ofStdSimplex x), z)) (extSimplexMap_ofStdSimplex b.unop x)

end Maps

section Realisation

variable (X : Type) [TopologicalSpace X]

/-- The map from the realisation of the extended singular complex of a space to the space. -/
def realisationMap : C(SSet.toTop.obj (ext X), X) :=
  ((sSetTopAdj.homEquiv _ _).symm (extSing.toSing X)).hom

variable {X} {P : Type} [TopologicalSpace P] (π : P → X)

/-- The pullback of the bundle to the realisation. -/
abbrev Pulled : Type :=
  {q : SSet.toTop.obj (ext X) × P // π q.2 = realisationMap X q.1}

/-- The paths in the bundle that end over a marked point of the realisation. -/
abbrev PathsOver : Type :=
  {w : SSet.toTop.obj (ext X) × C(unitInterval, P) // π (w.2 1) = realisationMap X w.1}

/-- The start of a path. -/
def PathsOver.start : C(PathsOver π, P) :=
  ⟨fun w => w.1.2 0, (continuous_eval_const (0 : unitInterval)).comp
    (continuous_snd.comp continuous_subtype_val)⟩

/-- The end of a path, over the marked point. -/
def PathsOver.finish : C(PathsOver π, Pulled π) :=
  ⟨fun w => ⟨(w.1.1, w.1.2 1), w.2⟩, Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_eval_const (1 : unitInterval)).comp
        (continuous_snd.comp continuous_subtype_val))) _⟩

end Realisation

section Auxiliary

attribute [local instance] singModObj

/-- The paths that end at the image of a marked point. -/
abbrev PathsTo {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (c : C(A, B)) : Type :=
  {q : A × C(unitInterval, B) // q.2 1 = c q.1}

/-- The start of a path. -/
def PathsTo.start {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (c : C(A, B)) :
    C(PathsTo c, B) :=
  ⟨fun q => q.1.2 0, (continuous_eval_const (0 : unitInterval)).comp
    (continuous_snd.comp continuous_subtype_val)⟩

variable {G P X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G P]
  [ContinuousSMul G P] [MulAction G Y] [ContinuousSMul G Y] {π : P → X}

/-- A continuous map on the pulled-back bundle is the extension of a simplex of equivariant maps
when on the characteristic map of each simplex of the bundle it has the values of that
simplex of maps. -/
def IsHat (hπ : Continuous π) {n : SimplexCategoryᵒᵖ}
    (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n)
    (f : C(Pulled π × Simplex n.unop.len, Y)) : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (σ : C(ExtSimplex c.unop.len, P))
    (z : Simplex c.unop.len) (q : Pulled π),
    q.1.1 = SSet.toTopSimplexMap (X := ext X) (n := c.unop)
      ((⟨π, hπ⟩ : C(P, X)).comp σ) z →
    q.1.2 = σ (ExtSimplex.ofStdSimplex z) →
    f (q, simplexMap b.unop z) = (TopCat.of Y).toSSetObjEquiv c (a.1.app c b σ) z

end Auxiliary

end CobordismLurie.TopEq

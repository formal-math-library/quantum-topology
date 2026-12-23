import Canon.Lemmas.ComplementaryLemmas.Isotopy.DiscreteStructure

/-!
# Functions of the components as a geometric structure with isotopies

The maps from the total spaces of families to a manifold of two points do not change under
isotopies. They form a geometric structure with isotopies.
-/

open CategoryTheory Limits Opposite StructuredManifoldSite StructuredManifoldSite.Sanity
open SmallSmoothManifoldCat SmallSmoothManifoldCat.Sanity
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

instance : TopologicalSpace (Pts {0, 1}) := ⊥

instance : DiscreteTopology (Pts {0, 1}) := ⟨rfl⟩

instance : Finite (Pts {0, 1}) := inferInstanceAs (Finite ({0, 1} : Set ℝ))

/-- The manifold with two points. -/
def twoPoints : SmallSmoothManifoldCat :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Pts {0, 1}) := .ofDiscreteTopology
  haveI : IsManifold (𝓡 0) ∞ (Pts {0, 1}) := .of_discreteTopology _
  { set := {0, 1}, dim := 0 }

instance : DiscreteTopology twoPoints := inferInstanceAs (DiscreteTopology (Pts {0, 1}))

variable {d : ℕ} {j : manSite.CartesianEmbedding}

/-- The total space of a family of manifolds. -/
abbrev space (X : manSite.FEmb d) : SmallSmoothManifoldCat := manSite.reduction.obj X.arrow.left

/-- The cartesian space `L` as a manifold. -/
abbrev parameterSpace (j : manSite.CartesianEmbedding) (L : CartesianSpace) :
    SmallSmoothManifoldCat :=
  manSite.reduction.obj (j.obj L)

/-- The map out of the product with the parameter space that a family of maps is. -/
abbrev totalMap {X Y : manSite.FEmb d} {L : CartesianSpace} (φ : FEmb.BarPoint X Y (j.obj L)) :
    space X ⨯ parameterSpace j L ⟶ space Y :=
  φ.total

/-- The value of a family of maps at a point of the parameter space. -/
def slice {X Y : manSite.FEmb d} {L : CartesianSpace} (φ : FEmb.BarPoint X Y (j.obj L))
    (l : parameterSpace j L) : space X ⟶ space Y :=
  prod.lift (𝟙 _) (ContMDiffMap.const l) ≫ totalMap φ

instance (L : CartesianSpace) : PreconnectedSpace (parameterSpace j L) := by
  obtain ⟨e⟩ := L.diffeomorphic
  exact ((j.diffeo L).trans e).toHomeomorph.symm.surjective.denseRange.preconnectedSpace
    ((j.diffeo L).trans e).toHomeomorph.symm.continuous

/-- A map to two points does not see which parameter is taken. -/
theorem slice_comp_eq {X Y : manSite.FEmb d} {L : CartesianSpace} (φ : FEmb.BarPoint X Y (j.obj L))
    (l l' : parameterSpace j L) (f : space Y ⟶ twoPoints) : slice φ l ≫ f = slice φ l' ≫ f := by
  refine ContMDiffMap.ext fun x => ?_
  let u : parameterSpace j L ⟶ twoPoints :=
    prod.lift (ContMDiffMap.const x) (𝟙 _) ≫ totalMap φ ≫ f
  have key (l : parameterSpace j L) : (slice φ l ≫ f) x = u l := by
    have h : pt x ≫ prod.lift (𝟙 (space X)) (ContMDiffMap.const l) =
        pt l ≫ prod.lift (ContMDiffMap.const x) (𝟙 _) := by
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst]
        rfl
      · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd]
        rfl
    exact congrArg (totalMap φ ≫ f) (DFunLike.congr_fun h default)
  rw [key, key]
  exact PreconnectedSpace.constant inferInstance u.contMDiff.continuous

/-- The value of a restricted family. -/
theorem slice_restrict {X Y : manSite.FEmb d} {L L' : CartesianSpace} (a : L' ⟶ L)
    (φ : FEmb.BarPoint X Y (j.obj L)) (l : parameterSpace j L') :
    slice (φ.restrict (j.map a)) l = slice φ (manSite.reduction.map (j.map a) l) := by
  let b : parameterSpace j L' ⟶ parameterSpace j L := manSite.reduction.map (j.map a)
  change prod.lift (𝟙 _) (ContMDiffMap.const l) ≫ prod.map (𝟙 _) b ≫ totalMap φ =
    prod.lift (𝟙 _) (ContMDiffMap.const l ≫ b) ≫ totalMap φ
  rw [prod.lift_map_assoc, Category.id_comp]

/-- The value of a composite family. -/
theorem slice_comp {X Y Z : manSite.FEmb d} {L : CartesianSpace} (φ : FEmb.BarPoint X Y (j.obj L))
    (ψ : FEmb.BarPoint Y Z (j.obj L)) (l : parameterSpace j L) :
    slice (φ.comp ψ) l = slice φ l ≫ slice ψ l := by
  change prod.lift (𝟙 _) (ContMDiffMap.const l) ≫ prod.lift (totalMap φ) prod.snd ≫ totalMap ψ =
    slice φ l ≫ prod.lift (𝟙 _) (ContMDiffMap.const l) ≫ totalMap ψ
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, Category.comp_id]
    rfl
  · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, prod.lift_snd]
    rfl

/-- A point of the parameter space. -/
def basePoint (j : manSite.CartesianEmbedding) (L : CartesianSpace) : parameterSpace j L :=
  (j.diffeo L).symm (pointOf L ⟨0, trivial⟩)

variable (d j) in
/-- The points act on the maps from the total spaces to two points. -/
def componentAction : PointAction d j where
  obj X := space X ⟶ twoPoints
  act φ f := slice φ (basePoint j _) ≫ f
  act_restrict a φ f := by
    rw [slice_restrict]
    exact slice_comp_eq φ _ _ f
  act_id X L f := (congrArg (· ≫ f) (prod.lift_fst _ _)).trans (Category.id_comp f)
  act_comp φ ψ f := by rw [slice_comp, Category.assoc]

variable (d j) in
/-- The maps from the total spaces to two points, as a geometric structure with isotopies. -/
abbrev componentFunctions : GeometricStructureBar manSite d j := (componentAction d j).toStructure

end ComplementaryLemmas

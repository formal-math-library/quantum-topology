import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.CWComplex.CircleRing
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Lemmas.Torsion.Unique
import Canon.Torsion.SignRefined

/-!
# The real cellular chain complex of the circle

For the CW structure of the circle `ℝ / ℤ` with one vertex and one edge
(`UnitAddCircle.cwComplex`), this file computes the cellular chain complex
`Topology.RelCWComplex.cellularChainComplexB R id univ` of the circle itself, with coefficients
in a commutative ring `R`, and compares it with the singular homology of the circle:

* the class of the vertex is a basis of the `0`-chains and the class of the edge a basis of the
  `1`-chains, for any choice of the characteristic maps; there are no chains in higher degrees;
* all the differentials vanish, so that the chains are identified with the cellular homology;
* the singular homology of the circle has the class of a point as a basis in degree `0`, the
  fundamental class as a basis in degree `1`, and vanishes in higher degrees;
* the cellular classes of the vertex and of the edge correspond to the class of a point and to
  the fundamental class.

For real coefficients the sign-refined torsion of the cellular chain complex with these bases
is computed: it is the opposite of the product of the signs chosen for the cells and for the
homology classes.

## Main results

* `AlgebraicTopology.relativeHomology.bijective_fromAbsolute_one_of_unique`: the first homology
  of a space relative to a point.
* `AlgebraicTopology.cycleClassEquiv`: chains and homology of a complex with vanishing
  differentials.
* `AlgebraicTopology.pointClassBasisOfPathConnected`: the zeroth homology of a path-connected
  space.
* `Torsion.torsion_eq_prod_of_d_eq_zero`: the torsion of a complex with vanishing
  differentials.
* `UnitAddCircle.exists_idCellBasis`, `UnitAddCircle.idCellularChainComplex_d`,
  `UnitAddCircle.exists_singularBasis`, `UnitAddCircle.isCellularRepresentative_zero`,
  `UnitAddCircle.isCellularRepresentative_one`: the cellular chain complex of the circle.
* `UnitAddCircle.exists_realBases`: the real bases and the sign of the sign-refined torsion.
* `UnitAddCircle.signRefinedTorsion_eq`: the sign-refined torsion of the real cellular chain
  complex for arbitrary bases of the chains formed by the cells and of the homology.
-/

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X]

section PointPair

variable {A B : Set X} (h : B ⊆ A) [Unique B]

/-- The inclusion of a point into a subspace is injective on the zeroth homology. -/
theorem inclusionHomologyMap_zero_injective_of_unique :
    Function.Injective (inclusionHomologyMap R A B h 0).hom := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨εA, hεA⟩ := exists_linearMap_pointClass_eq_one R (X := A)
  obtain ⟨εB, hεB⟩ := exists_linearMap_pointClass_eq_one R (X := B)
  have key : εA ∘ₗ (inclusionHomologyMap R A B h 0).hom = εB := by
    refine linearMap_ext_pointClass R fun x => ?_
    rw [LinearMap.comp_apply, hεB]
    unfold inclusionHomologyMap inclusionChainMap
    rw [homologyMap_pointClass, hεA]
  have h1 : εB w = 0 := by
    rw [← key, LinearMap.comp_apply, hw, map_zero]
  have h2 := (pointClassBasis R B).sum_repr w
  rw [Fintype.sum_unique, pointClassBasis_apply] at h2
  rw [← h2, map_smul, hεB, smul_eq_mul, mul_one] at h1
  rw [← h2, h1, zero_smul]

/-- For a pair of a subspace and a point of it, the map from the first homology of the subspace
to the first relative homology is bijective. -/
theorem relativeHomology.bijective_fromAbsolute_one_of_unique :
    Function.Bijective (relativeHomology.fromAbsolute R A B h 1).hom := by
  have hsub : Subsingleton ((singularChainComplexB R B).homology 1) :=
    subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of R (ULift.{0} R))
      one_ne_zero B
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨w, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R A B h 1 y).1 hy
    rw [Subsingleton.elim w 0, map_zero]
  · intro z
    have h1 : (inclusionHomologyMap R A B h 0).hom
        ((relativeHomology.boundary R A B h 0).hom z) = 0 :=
      (relativeHomology.inclusionHomologyMap_eq_zero_iff R A B h 0 _).2 ⟨z, rfl⟩
    have h2 : (relativeHomology.boundary R A B h 0).hom z = 0 :=
      inclusionHomologyMap_zero_injective_of_unique R h (h1.trans (map_zero _).symm)
    exact (relativeHomology.boundary_eq_zero_iff R A B h 0 z).1 h2

end PointPair

/-- The inclusion of a subset that is the whole space induces a bijection on homology. -/
theorem bijective_homologyMap_subtypeVal {A : Set X} (hA : A = Set.univ) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) n).hom := by
  let j : C(X, A) := ⟨fun x => ⟨x, hA ▸ Set.mem_univ x⟩, by fun_prop⟩
  have h1 : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp j = ContinuousMap.id X := rfl
  have h2 : j.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) = ContinuousMap.id A := rfl
  have e1 : HomologicalComplex.homologyMap (singularChainMap R j) n ≫
      HomologicalComplex.homologyMap
        (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp, h1, singularChainMap_id,
      HomologicalComplex.homologyMap_id]
  have e2 : HomologicalComplex.homologyMap
        (singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) n ≫
      HomologicalComplex.homologyMap (singularChainMap R j) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp, h2, singularChainMap_id,
      HomologicalComplex.homologyMap_id]
  constructor
  · intro x y hxy
    have hx := congrArg (fun f => f.hom x) e2
    have hy := congrArg (fun f => f.hom y) e2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at hx hy
    rw [← hx, ← hy, hxy]
  · intro y
    refine ⟨(HomologicalComplex.homologyMap (singularChainMap R j) n).hom y, ?_⟩
    have hy := congrArg (fun f => f.hom y) e1
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at hy
    exact hy

section ZeroDifferential

variable (K : ChainComplex (ModuleCat.{max u v} R) ℕ) (hK : ∀ i j, K.d i j = 0) (n : ℕ)

include hK in
/-- In a complex with vanishing differentials every chain is a cycle. -/
theorem isCycle_of_d_eq_zero (x : K.X n) : IsCycle R K n x := by
  unfold IsCycle
  show (K.d n ((ComplexShape.down ℕ).next n)).hom x = 0
  rw [hK]
  rfl

/-- In a complex with vanishing differentials the chains of each degree are identified with the
homology of that degree, a chain corresponding to its homology class. -/
noncomputable def cycleClassEquiv : K.X n ≃ₗ[R] K.homology n :=
  ((K.iCyclesIso n _ rfl (hK _ _)).symm ≪≫ K.isoHomologyπ _ n rfl (hK _ _)).toLinearEquiv

/-- The value of `cycleClassEquiv` is the homology class. -/
theorem cycleClassEquiv_apply (x : K.X n) :
    cycleClassEquiv R K hK n x = cycleClass R K n x := by
  have hx := isCycle_of_d_eq_zero R K hK n x
  rw [cycleClass_of_isCycle R n x hx]
  show (K.homologyπ n).hom ((K.iCyclesIso n _ rfl (hK _ _)).inv.hom x) = _
  congr 1
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv]
  have h := (K.iCyclesIso n _ rfl (hK _ _)).inv_hom_id
  exact congrArg (fun f => f.hom x) h

end ZeroDifferential

section PathConnected

/-- The end points of a singular `1`-simplex have the same class in the zeroth homology. -/
theorem pointClass_vertex_one_eq (s : C(stdSimplex ℝ (Fin 2), X)) :
    pointClass R (s (stdSimplex.vertex 1)) = pointClass R (s (stdSimplex.vertex 0)) := by
  have hd := cycleClass_d R (K := singularChainComplexB R X) 0
    (singularChainComplexB.ofSimplex R 1 s)
  rw [singularChainComplexB.d_ofSimplex, Fin.sum_univ_two] at hd
  have h0 : s.comp (stdFace 0) = ContinuousMap.const _ (s (stdSimplex.vertex 1)) := by
    ext x
    rw [ContinuousMap.comp_apply, stdFace_zero_apply]
    rfl
  have h1 : s.comp (stdFace 1) = ContinuousMap.const _ (s (stdSimplex.vertex 0)) := by
    ext x
    rw [ContinuousMap.comp_apply, stdFace_zero_apply]
    rfl
  rw [h0, h1] at hd
  have h2 : ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • singularChainComplexB.ofSimplex R 0
        (ContinuousMap.const _ (s (stdSimplex.vertex 1))) +
      (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • singularChainComplexB.ofSimplex R 0
        (ContinuousMap.const _ (s (stdSimplex.vertex 0)))) =
      singularChainComplexB.ofSimplex R 0 (ContinuousMap.const _ (s (stdSimplex.vertex 1))) -
        singularChainComplexB.ofSimplex R 0 (ContinuousMap.const _ (s (stdSimplex.vertex 0))) := by
    simp [sub_eq_add_neg]
  rw [h2, cycleClass_sub R 0 _ _ (isCycle_zero R _) (isCycle_zero R _), sub_eq_zero] at hd
  exact hd

/-- In a path-connected space all points have the same class in the zeroth homology. -/
theorem pointClass_eq_of_pathConnectedSpace [PathConnectedSpace X] (x y : X) :
    pointClass R x = pointClass R y := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined y x
  have h := pointClass_vertex_one_eq R (γ.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)
  have e1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 := by
    rw [← Hurewicz.homeo_symm_one, Homeomorph.apply_symm_apply]
  have e0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 := by
    rw [← Hurewicz.homeo_symm_zero, Homeomorph.apply_symm_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Path.coe_toContinuousMap, e1, e0,
    γ.source, γ.target] at h
  exact h

/-- The class of a point is a basis of the zeroth homology of a path-connected space. -/
noncomputable def pointClassBasisOfPathConnected [PathConnectedSpace X] (ι : Type*) [Unique ι]
    (x : X) : Module.Basis ι R ((singularChainComplexB R X).homology 0) :=
  (Module.Basis.singleton ι R).map
    (LinearEquiv.ofLinearMap (exists_linearMap_pointClass_eq_one R (X := X)).choose
      (LinearMap.toSpanSingleton R _ (pointClass R x))
      (LinearMap.ext_ring (by
        rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul,
          (exists_linearMap_pointClass_eq_one R (X := X)).choose_spec, LinearMap.id_apply]))
      (linearMap_ext_pointClass R fun y => by
        rw [LinearMap.comp_apply, (exists_linearMap_pointClass_eq_one R (X := X)).choose_spec,
          LinearMap.toSpanSingleton_apply, one_smul, LinearMap.id_apply]
        exact pointClass_eq_of_pathConnectedSpace R x y)).symm

/-- The vector of the basis `pointClassBasisOfPathConnected` is the class of the point. -/
theorem pointClassBasisOfPathConnected_apply [PathConnectedSpace X] (ι : Type*) [Unique ι]
    (x : X) (i : ι) : pointClassBasisOfPathConnected R ι x i = pointClass R x := by
  unfold pointClassBasisOfPathConnected
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.symm_apply_eq]
  exact ((exists_linearMap_pointClass_eq_one R (X := X)).choose_spec x).symm

end PathConnected

end AlgebraicTopology

namespace Torsion

variable {F : Type v} [Field F] (K : ChainComplex (ModuleCat.{max u v} F) ℕ)
  (hK : ∀ i j, K.d i j = 0)

/-- The torsion of a based complex with vanishing differentials and based homology: the
alternating product of the determinants that expand the homology bases, read as chains, in the
bases of the chains. -/
theorem torsion_eq_prod_of_d_eq_zero {n : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (n i)) F (K.X i))
    (h : ∀ i, Module.Basis (Fin (n i)) F (K.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion K c h = ∏ i ∈ Finset.range (m + 1),
      (c i).det (fun j => (cycleClassEquiv F K hK i).symm (h i j)) ^ ((-1 : ℤ) ^ (i + 1)) := by
  let z : ∀ i, Fin (n i) → K.cycles i := fun i j =>
    (K.iCyclesIso i _ rfl (hK _ _)).inv.hom ((cycleClassEquiv F K hK i).symm (h i j))
  have hz : ∀ i j, (K.iCycles i).hom (z i j) = (cycleClassEquiv F K hK i).symm (h i j) := by
    intro i j
    have h1 := (K.iCyclesIso i _ rfl (hK _ _)).inv_hom_id
    exact congrArg (fun f => f.hom ((cycleClassEquiv F K hK i).symm (h i j))) h1
  have hπ : ∀ i j, (K.homologyπ i).hom (z i j) = h i j := by
    intro i j
    exact (cycleClassEquiv F K hK i).apply_symm_apply (h i j)
  have hs : IsSplitting K h (r := fun _ => 0) (fun i => Fin.elim0) z := by
    refine ⟨rfl, fun i => linearIndependent_empty_type, fun i => ?_, hπ⟩
    rw [hK]
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact Submodule.zero_mem _
  rw [torsion_eq_prod hs c m hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  unfold bracket
  rw [dif_pos (by simp : n i = 0 + n i + 0)]
  congr 1
  funext j
  rw [← hz i j, ← juxtaposed_cycle K (fun i => Fin.elim0) z i j]
  show juxtaposed K (fun i => Fin.elim0) z (i + 1) i _ =
    juxtaposed K (fun i => Fin.elim0) z (i + 1) i _
  congr 1
  apply Fin.ext
  simp

end Torsion

namespace UnitAddCircle

attribute [local instance] cwComplex

variable (R : Type v) [CommRing R]

/-- The skeleton of dimension `-1` of the circle is empty. -/
theorem idSkeletonLT_zero :
    liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 0 = ∅ := by
  unfold liftedSkeletonLT
  rw [Nat.cast_zero, Topology.CWComplex.skeletonLT_zero_eq_empty, preimage_empty]

/-- The skeleton of dimension `0` of the circle is its vertex. -/
theorem idSkeletonLT_one :
    liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1 = {0} := by
  unfold liftedSkeletonLT
  rw [Nat.cast_one, skeletonLT_one, preimage_id]

/-- The skeleton of dimension `1` of the circle, and the higher ones, are the whole circle. -/
theorem idSkeletonLT_add_two (n : ℕ) :
    liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) (n + 2) =
      univ := by
  unfold liftedSkeletonLT
  rw [skeletonLT_of_two_le (by exact_mod_cast Nat.le_add_left 2 n), preimage_univ]

/-- The vertex of the circle, as a point of its skeleton of dimension `0`. -/
def skeletonVertex :
    liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1 :=
  ⟨0, by rw [idSkeletonLT_one]; rfl⟩

/-- The skeleton of dimension `0` of the circle has exactly one point. -/
@[reducible] def uniqueIdSkeletonLTOne : Unique
    (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1) :=
  ⟨⟨skeletonVertex⟩, fun x => Subtype.ext (by
    have h : (x : UnitAddCircle) ∈ ({0} : Set UnitAddCircle) := idSkeletonLT_one ▸ x.2
    exact h)⟩

attribute [local instance] uniqueIdSkeletonLTOne

/-- The skeleton of dimension `-1` of the circle has no point. -/
theorem isEmpty_idSkeletonLT_zero :
    IsEmpty (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 0) := by
  rw [idSkeletonLT_zero]
  infer_instance

/-- The cellular `0`-chains of the circle are the zeroth homology of its vertex. -/
noncomputable def idZeroChainEquiv :
    (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 1)).homology 0 ≃ₗ[R]
    (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle)).X 0 :=
  haveI := isEmpty_idSkeletonLT_zero
  LinearEquiv.ofBijective
    (relativeHomology.fromAbsolute R _ _
      (liftedSkeletonLT_subset_succ (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle) 0) 0).hom
    (relativeHomology.bijective_fromAbsolute_of_isEmpty R _ 0)

/-- The class of the vertex is a basis of the cellular `0`-chains of the circle. -/
noncomputable def idZeroBasis {ι : Type*} [Unique ι] : Module.Basis ι R
    ((cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).X 0) :=
  ((pointClassBasis R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 1)).reindex (Equiv.ofUnique _ ι)).map (idZeroChainEquiv R)

/-- The vector of the basis `idZeroBasis` is the class of any characteristic map of the
vertex. -/
theorem idZeroBasis_apply {ι : Type*} [Unique ι] (i : ι)
    (f : C(Metric.closedBall (0 : Fin 0 → ℝ) 1, UnitAddCircle)) (hf : ∀ v, f v = 0) :
    idZeroBasis R i = cellClass R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 0 f := by
  have hf' : f = ContinuousMap.const _ (0 : UnitAddCircle) := by
    ext v
    exact hf v
  unfold idZeroBasis
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply, pointClassBasis_apply, hf']
  exact (cellClass_zero_const R (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle)
    (0 : UnitAddCircle) skeletonVertex.2).symm

/-- The skeleton of dimension `1` of the circle contains every point. -/
theorem mem_idSkeletonLT_two (x : UnitAddCircle) :
    x ∈ liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 2 := by
  rw [idSkeletonLT_add_two 0]
  trivial

/-- The first homology of the `1`-skeleton of the circle is the module of cellular `1`-chains:
the map from the absolute to the relative homology of the pair of the circle and its vertex,
as a linear equivalence. -/
noncomputable def idOneAbsEquiv :
    (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)).homology 1 ≃ₗ[R]
    (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle)).X 1 :=
  LinearEquiv.ofBijective
    (relativeHomology.fromAbsolute R _ _
      (liftedSkeletonLT_subset_succ (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle) 1) 1).hom
    (relativeHomology.bijective_fromAbsolute_one_of_unique R _)

/-- The value of `idOneAbsEquiv`. -/
theorem idOneAbsEquiv_apply
    (y : (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)).homology 1) :
    idOneAbsEquiv R y = (relativeHomology.fromAbsolute R _ _
      (liftedSkeletonLT_subset_succ (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle) 1) 1).hom y := rfl

/-- The first homology of the `1`-skeleton of the circle is the first homology of the circle:
the map induced by the inclusion, as a linear equivalence. -/
noncomputable def idOneInclEquiv :
    (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)).homology 1 ≃ₗ[R]
    (singularChainComplexB R UnitAddCircle).homology 1 :=
  LinearEquiv.ofBijective
    (HomologicalComplex.homologyMap (singularChainMap R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(liftedSkeletonLT
        (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 2, UnitAddCircle))) 1).hom
    (bijective_homologyMap_subtypeVal R (idSkeletonLT_add_two 0) 1)

/-- The value of `idOneInclEquiv`. -/
theorem idOneInclEquiv_apply
    (y : (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)).homology 1) :
    idOneInclEquiv R y = (HomologicalComplex.homologyMap (singularChainMap R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(liftedSkeletonLT
        (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 2, UnitAddCircle))) 1).hom
      y := rfl

/-- The cellular `1`-chains of the circle are identified with `R`, through the first homology
of the circle. -/
noncomputable def idOneChainEquiv :
    (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle)).X 1
      ≃ₗ[R] R :=
  (idOneAbsEquiv R).symm.trans ((idOneInclEquiv R).trans (homologyOneEquivOfRing R))

/-- The value of `idOneChainEquiv` on the image of an absolute class. -/
theorem idOneChainEquiv_idOneAbsEquiv
    (y : (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)).homology 1) :
    idOneChainEquiv R (idOneAbsEquiv R y) = homologyOneEquivOfRing R (idOneInclEquiv R y) := by
  unfold idOneChainEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]

/-- The lift to the line of the loop traced by the edge of the circle: the radial
parametrisation of the interval `[-1, 1]` by the standard `1`-simplex followed by
`x ↦ (x + 1) / 2`. -/
noncomputable def edgeSimplex : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun x => ((stdSimplex.toClosedBall 1 x : Fin 1 → ℝ) 0 + 1) * 2⁻¹,
    (((continuous_apply 0).comp (continuous_subtype_val.comp
      (stdSimplex.toClosedBall 1).continuous)).add continuous_const).mul continuous_const⟩

/-- The lifted loop of the edge starts at `0`. -/
theorem edgeSimplex_vertex_zero : edgeSimplex (stdSimplex.vertex 0) = 0 := by
  show ((stdSimplex.toClosedBall 1 (stdSimplex.vertex 0) : Fin 1 → ℝ) 0 + 1) * 2⁻¹ = 0
  rw [stdSimplex.coe_toClosedBall_one_vertex_zero]
  norm_num

/-- The lifted loop of the edge ends at `1`. -/
theorem edgeSimplex_vertex_one : edgeSimplex (stdSimplex.vertex 1) = 1 := by
  show ((stdSimplex.toClosedBall 1 (stdSimplex.vertex 1) : Fin 1 → ℝ) 0 + 1) * 2⁻¹ = 1
  rw [stdSimplex.coe_toClosedBall_one_vertex_one]
  norm_num

/-- The homology class, in the `1`-skeleton of the circle, of the loop traced by the edge. -/
noncomputable def edgeAbsClass :
    (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)).homology 1 :=
  cycleClass R (singularChainComplexB R _) 1
    (singularChainComplexB.ofSimplex R 1
      (corestrict (coeMap.comp edgeSimplex) _ (fun _ => mem_idSkeletonLT_two _)))

/-- The fundamental class of the circle with coefficients in `R`: the homology class of the
loop `t ↦ t`, `0 ≤ t ≤ 1`, traced by the edge. -/
noncomputable def fundamentalClass : (singularChainComplexB R UnitAddCircle).homology 1 :=
  cycleClass R (singularChainComplexB R UnitAddCircle) 1
    (singularChainComplexB.ofSimplex R 1 (coeMap.comp edgeSimplex))

/-- The fundamental class of the circle corresponds to `1`. -/
theorem homologyOneEquivOfRing_fundamentalClass :
    homologyOneEquivOfRing R (fundamentalClass R) = 1 := by
  have h3 := homologyOneEquivOfRing_cycleClass R edgeSimplex 1
    (by rw [edgeSimplex_vertex_one, edgeSimplex_vertex_zero]; norm_num)
  rw [Int.cast_one] at h3
  exact h3

/-- The loop traced by the edge, as a chain of the `1`-skeleton, is a cycle. -/
theorem isCycle_edgeSimplex :
    IsCycle R (singularChainComplexB R (liftedSkeletonLT (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)) 1
      (singularChainComplexB.ofSimplex R 1
        (corestrict (coeMap.comp edgeSimplex) _ (fun _ => mem_idSkeletonLT_two _))) := by
  refine isCycle_ofSimplex_one R _ (Subtype.ext ?_)
  show coeMap (edgeSimplex (stdSimplex.vertex 1)) = coeMap (edgeSimplex (stdSimplex.vertex 0))
  rw [edgeSimplex_vertex_one, edgeSimplex_vertex_zero, coeMap_apply, coeMap_apply]
  exact AddCircle.coe_period 1

/-- The inclusion of the `1`-skeleton sends the class of the loop of the edge to the
fundamental class. -/
theorem idOneInclEquiv_edgeAbsClass : idOneInclEquiv R (edgeAbsClass R) = fundamentalClass R := by
  unfold edgeAbsClass fundamentalClass
  rw [idOneInclEquiv_apply, homologyMap_cycleClass R _ 1 _ (isCycle_edgeSimplex R),
    singularChainComplexB.map_ofSimplex]
  rfl

/-- The class of the loop of the edge gives the cellular chain of any characteristic map of
the edge. -/
theorem idOneAbsEquiv_edgeAbsClass
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle))
    (hf : ∀ v, f v = (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle)) :
    idOneAbsEquiv R (edgeAbsClass R) = cellClass R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 1 f := by
  have hfs : f.comp (stdSimplex.toClosedBall 1) = coeMap.comp edgeSimplex := by
    ext x
    exact hf _
  unfold edgeAbsClass
  rw [idOneAbsEquiv_apply, relativeHomology.fromAbsolute_cycleClass R _ _ _ 1 _
    (isCycle_edgeSimplex R)]
  unfold cellClass
  rw [hfs]
  exact (relativeHomology.ofSimplex_of_mem R _ _ _ 1 _ (fun _ => mem_idSkeletonLT_two _)).symm

/-- The class of any characteristic map of the edge corresponds to `1` under
`idOneChainEquiv`. -/
theorem idOneChainEquiv_cellClass
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle))
    (hf : ∀ v, f v = (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle)) :
    idOneChainEquiv R (cellClass R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 1 f) = 1 := by
  rw [← idOneAbsEquiv_edgeAbsClass R f hf, idOneChainEquiv_idOneAbsEquiv,
    idOneInclEquiv_edgeAbsClass, homologyOneEquivOfRing_fundamentalClass]

/-- The class of the edge is a basis of the cellular `1`-chains of the circle. -/
noncomputable def idOneBasis {ι : Type*} [Unique ι] : Module.Basis ι R
    ((cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).X 1) :=
  (Module.Basis.singleton ι R).map (idOneChainEquiv R).symm

/-- The vector of the basis `idOneBasis` is the class of any characteristic map of the edge. -/
theorem idOneBasis_apply {ι : Type*} [Unique ι] (i : ι)
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle))
    (hf : ∀ v, f v = (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle)) :
    idOneBasis R i = cellClass R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) 1 f := by
  unfold idOneBasis
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.symm_apply_eq,
    idOneChainEquiv_cellClass R f hf]

/-- The characteristic map of the edge of the circle, on the closed unit ball. -/
noncomputable def edgeChar : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle) :=
  ⟨fun v => (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp ((((continuous_apply 0).comp continuous_subtype_val).add
      continuous_const).mul continuous_const)⟩

/-- The cellular chains of the circle vanish in degrees at least `2`. -/
theorem subsingleton_idCellularChainComplex_X (n : ℕ) :
    Subsingleton ((cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).X (n + 2)) :=
  relativeHomology.subsingleton_of_subset R
    (liftedSkeletonLT_subset_succ (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle) (n + 2))
    (fun x _ => by rw [idSkeletonLT_add_two]; trivial) (n + 2)

/-- The differential of the class of the edge of the circle vanishes: the edge is a loop. -/
theorem idCellularChainComplex_d_edgeChar :
    ((cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).d 1 0).hom
      (cellClass R (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1 edgeChar) =
      0 := by
  have h1 : edgeChar (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) = 0 := by
    show (((((stdSimplex.toClosedBall 1 (stdSimplex.vertex 1) : Fin 1 → ℝ) 0 + 1) * 2⁻¹ : ℝ)) :
      UnitAddCircle) = 0
    rw [stdSimplex.coe_toClosedBall_one_vertex_one]
    have : ((1 : ℝ) + 1) * 2⁻¹ = 1 := by norm_num
    rw [this]
    exact AddCircle.coe_period 1
  have h0 : edgeChar (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) = 0 := by
    show (((((stdSimplex.toClosedBall 1 (stdSimplex.vertex 0) : Fin 1 → ℝ) 0 + 1) * 2⁻¹ : ℝ)) :
      UnitAddCircle) = 0
    rw [stdSimplex.coe_toClosedBall_one_vertex_zero]
    have : ((-1 : ℝ) + 1) * 2⁻¹ = 0 := by norm_num
    rw [this]
    rfl
  rw [cellularChainComplex_d_cellClass_one R _ _ edgeChar (fun v => mem_idSkeletonLT_two _)
    (by rw [h0]; exact skeletonVertex.2) (by rw [h1]; exact skeletonVertex.2), h1, h0, sub_self]

/-- All the differentials of the cellular chain complex of the circle vanish. -/
theorem idCellularChainComplex_d (i j : ℕ) :
    (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).d i j = 0 := by
  by_cases hij : j + 1 = i
  · subst hij
    match j with
    | 0 =>
      ext x
      have hx := (idOneBasis (ι := Unit) R).sum_repr x
      rw [Fintype.sum_unique, idOneBasis_apply R _ edgeChar (fun v => rfl)] at hx
      rw [← hx, map_smul, idCellularChainComplex_d_edgeChar, smul_zero]
      rfl
    | k + 1 =>
      have := subsingleton_idCellularChainComplex_X R k
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  · exact HomologicalComplex.shape _ _ _ hij

attribute [local instance] uniqueCellZero uniqueCellOne

/-- The cells of the circle, with any characteristic maps, form bases of its cellular chain
complex: the class of the vertex in degree `0`, the class of the edge in degree `1`, and the
empty basis in higher degrees. -/
theorem exists_idCellBasis
    (g : ∀ n, cell (univ : Set UnitAddCircle) n → C(Metric.closedBall (0 : Fin n → ℝ) 1,
      UnitAddCircle))
    (hg : ∀ n i v, g n i v = map (C := (univ : Set UnitAddCircle)) n i v) :
    ∃ B : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n) R
        ((cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
          (univ : Set UnitAddCircle)).X n),
      ∀ n i, B n i = cellClass R (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle) n (g n i) := by
  refine ⟨fun n => match n with
    | 0 => idZeroBasis R
    | 1 => idOneBasis R
    | k + 2 =>
      haveI := subsingleton_idCellularChainComplex_X R k
      haveI := isEmpty_cell_add_two k
      Module.Basis.empty _, fun n i => ?_⟩
  match n, i with
  | 0, i => exact idZeroBasis_apply R i (g 0 i) (fun v => hg 0 i v)
  | 1, i => exact idOneBasis_apply R i (g 1 i) (fun v => hg 1 i v)
  | k + 2, i => exact (isEmpty_cell_add_two k).elim i

/-- The singular homology of the circle vanishes in degrees at least `2`. -/
theorem subsingleton_homology_add_two (n : ℕ) :
    Subsingleton ((singularChainComplexB R UnitAddCircle).homology (n + 2)) := by
  have h : Subsingleton (((singularHomologyFunctor (ModuleCat.{v} R) (n + 2)).obj
      (ModuleCat.of R (ULift.{0} R))).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1))) :=
    subsingleton_singularHomology_sphere (by omega) (by omega)
  exact (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) (n + 2)
    ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).trans
      Circle.homeomorphEuclideanSphere)).toEquiv.subsingleton

/-- Bases of the singular homology of the circle, indexed by its cells: the class of the point
`0` in degree `0`, the fundamental class in degree `1`, and the empty basis in higher
degrees. -/
theorem exists_singularBasis :
    ∃ S : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n) R
        ((singularChainComplexB R UnitAddCircle).homology n),
      (∀ i, S 0 i = pointClass R (0 : UnitAddCircle)) ∧ ∀ i, S 1 i = fundamentalClass R := by
  refine ⟨fun n => match n with
    | 0 => pointClassBasisOfPathConnected R _ (0 : UnitAddCircle)
    | 1 => (Module.Basis.singleton _ R).map (homologyOneEquivOfRing R).symm
    | k + 2 =>
      haveI := subsingleton_homology_add_two R k
      haveI := isEmpty_cell_add_two k
      Module.Basis.empty _, fun i => ?_, fun i => ?_⟩
  · exact pointClassBasisOfPathConnected_apply R _ 0 i
  · show ((Module.Basis.singleton _ R).map (homologyOneEquivOfRing R).symm) i = _
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.symm_apply_eq,
      homologyOneEquivOfRing_fundamentalClass]

/-- The cellular class of the vertex of the circle corresponds to the singular class of a
point. -/
theorem isCellularRepresentative_zero
    (f : C(Metric.closedBall (0 : Fin 0 → ℝ) 1, UnitAddCircle)) (hf : ∀ v, f v = 0) :
    IsCellularRepresentative R (id : UnitAddCircle → UnitAddCircle) 0
      (cycleClassEquiv R _ (idCellularChainComplex_d R) 0
        (cellClass R (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 0 f))
      (pointClass R (0 : UnitAddCircle)) := by
  have hf' : f = ContinuousMap.const _ (0 : UnitAddCircle) := by
    ext v
    exact hf v
  refine ⟨pointClass R skeletonVertex, ?_, ?_⟩
  · refine (cycleClassEquiv_apply R _ (idCellularChainComplex_d R) 0 _).symm.trans ?_
    rw [hf']
    exact congrArg (cycleClassEquiv R _ (idCellularChainComplex_d R) 0)
      (cellClass_zero_const R (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle) (0 : UnitAddCircle) skeletonVertex.2).symm
  · rw [homologyMap_pointClass]
    rfl

/-- The cellular class of the edge of the circle corresponds to the fundamental class. -/
theorem isCellularRepresentative_one
    (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, UnitAddCircle))
    (hf : ∀ v, f v = (((v.1 0 + 1) * 2⁻¹ : ℝ) : UnitAddCircle)) :
    IsCellularRepresentative R (id : UnitAddCircle → UnitAddCircle) 1
      (cycleClassEquiv R _ (idCellularChainComplex_d R) 1
        (cellClass R (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1 f))
      (fundamentalClass R) := by
  refine ⟨edgeAbsClass R, ?_, ?_⟩
  · refine (cycleClassEquiv_apply R _ (idCellularChainComplex_d R) 1 _).symm.trans ?_
    exact congrArg (cycleClassEquiv R _ (idCellularChainComplex_d R) 1)
      (idOneAbsEquiv_edgeAbsClass R f hf)
  · exact idOneInclEquiv_edgeAbsClass R

/-- Corresponding cellular and singular classes of the circle remain so after multiplication
by a scalar. -/
theorem isCellularRepresentative_smul (r : R) (n : ℕ)
    (x : (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).X n)
    (ξ : (singularChainComplexB R UnitAddCircle).homology n)
    (h : IsCellularRepresentative R (id : UnitAddCircle → UnitAddCircle) n
      (cycleClassEquiv R _ (idCellularChainComplex_d R) n x) ξ) :
    IsCellularRepresentative R (id : UnitAddCircle → UnitAddCircle) n
      (cycleClassEquiv R _ (idCellularChainComplex_d R) n (r • x)) (r • ξ) := by
  obtain ⟨y, hy1, hy2⟩ := h
  refine ⟨r • y, ?_, ?_⟩
  · have hy1' := (cycleClassEquiv_apply R _ (idCellularChainComplex_d R) n _).trans hy1
    refine (cycleClassEquiv_apply R _ (idCellularChainComplex_d R) n _).symm.trans ?_
    have e : (relativeHomology.fromAbsolute R _ _
        (liftedSkeletonLT_subset_succ (id : UnitAddCircle → UnitAddCircle)
          (univ : Set UnitAddCircle) n) n).hom (r • y) =
        r • (relativeHomology.fromAbsolute R _ _
          (liftedSkeletonLT_subset_succ (id : UnitAddCircle → UnitAddCircle)
            (univ : Set UnitAddCircle) n) n).hom y := map_smul _ _ _
    refine (congrArg (cycleClassEquiv R _ (idCellularChainComplex_d R) n) e).trans ?_
    exact ((cycleClassEquiv R _ (idCellularChainComplex_d R) n).map_smul r _).trans
      ((congrArg (fun t => r • t) hy1').trans
        ((cycleClassEquiv R _ (idCellularChainComplex_d R) n).map_smul r x).symm)
  · rw [map_smul, hy2]

/-- A sign `±1`, as a unit of the real numbers. -/
noncomputable def realSign : ℤˣ →* ℝˣ := Units.map (Int.castRingHom ℝ).toMonoidHom

/-- The value of `realSign`. -/
theorem coe_realSign (s : ℤˣ) : ((realSign s : ℝˣ) : ℝ) = ((s : ℤ) : ℝ) := rfl

/-- The number of cells of the circle in each dimension, read off an enumeration. -/
theorem card_cell_eq {N : ℕ → ℕ} (ord : ∀ n, Fin (N n) ≃ cell (univ : Set UnitAddCircle) n) :
    N 0 = 1 ∧ N 1 = 1 ∧ ∀ i, 1 < i → N i = 0 := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · have h := Fintype.card_congr (ord 0)
    rwa [Fintype.card_fin, Fintype.card_unique] at h
  · have h := Fintype.card_congr (ord 1)
    rwa [Fintype.card_fin, Fintype.card_unique] at h
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    by_contra h
    exact (isEmpty_cell_add_two k).elim (ord (k + 2) ⟨0, Nat.pos_of_ne_zero h⟩)

/-- The exponent of the sign of the sign-refined torsion of the circle is odd. -/
theorem odd_signExponent {N : ℕ → ℕ} (h0 : N 0 = 1) (h1 : N 1 = 1) (h2 : ∀ i, 1 < i → N i = 0)
    (m : ℕ) : Odd (Torsion.signRefinedTorsion.exponent m N N) := by
  have hsum : ∀ i, ∑ j ∈ Finset.range (i + 2), N j = 2 := by
    intro i
    induction i with
    | zero => rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    | succ i ih => rw [Finset.sum_range_succ, ih, h2 (i + 2) (by omega)]
  unfold Torsion.signRefinedTorsion.exponent
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, h0]
    exact odd_one
  | succ m ih =>
    rw [Finset.sum_range_succ, hsum m]
    exact ih.add_even (by decide)

/-- The determinant expanding a basis rescaled by units in the same basis rescaled by other
units, for an index type with one element. -/
theorem det_unitsSMul_unitsSMul {ι M : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    [AddCommGroup M] [Module ℝ M]
    (e : Module.Basis ι ℝ M) (w w' : ι → ℝˣ) :
    (e.unitsSMul w).det (e.unitsSMul w') = ((w default)⁻¹ : ℝˣ) * (w' default : ℝˣ) := by
  rw [Module.Basis.det_unitsSMul, AlternatingMap.smul_apply, Module.Basis.det_unitsSMul_self,
    Fintype.prod_unique, Fintype.prod_unique, smul_eq_mul]

/-- **The real cellular chain complex of the circle**, for the CW structure with one vertex
and one edge. For every enumeration `ord` of the cells, signs `ε` of the cells, characteristic
maps `g` of the cells and signs `η` of the degrees, there are

* bases `cR` of the real cellular chains formed by the classes of the cells, with the signs
  `ε`;
* bases `hR` of the homology of the real cellular chain complex and bases `hS` of the real
  singular homology of the circle that correspond to each other, `hS` being formed by the class
  of a point with the sign `η 0` and the fundamental class with the sign `η 1`;

and the sign-refined torsion of the real cellular chain complex with these bases is the
opposite of the product of the four signs, for every length `m ≥ 1`. -/
theorem exists_realBases {N : ℕ → ℕ} (ord : ∀ n, Fin (N n) ≃ cell (univ : Set UnitAddCircle) n)
    (ε : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ)
    (g : ∀ n, cell (univ : Set UnitAddCircle) n →
      C(Metric.closedBall (0 : Fin n → ℝ) 1, UnitAddCircle))
    (hg : ∀ n i v, g n i v = map (C := (univ : Set UnitAddCircle)) n i v) (η : ℕ → ℤˣ) :
    ∃ (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
        ((cellularChainComplexB ℝ (id : UnitAddCircle → UnitAddCircle)
          (univ : Set UnitAddCircle)).X n))
      (hR : ∀ n, Module.Basis (Fin (N n)) ℝ
        ((cellularChainComplexB ℝ (id : UnitAddCircle → UnitAddCircle)
          (univ : Set UnitAddCircle)).homology n))
      (hS : ∀ n, Module.Basis (Fin (N n)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))),
      (∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
        cellClass ℝ (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) n
          (g n (ord n j))) ∧
      (∀ n j, IsCellularRepresentative ℝ (id : UnitAddCircle → UnitAddCircle) n (hR n j)
        (hS n j)) ∧
      (∀ j, hS 0 j = (((η 0 : ℤˣ) : ℤ) : ℝ) • pointClass ℝ (0 : UnitAddCircle)) ∧
      (∀ j, hS 1 j = (((η 1 : ℤˣ) : ℤ) : ℝ) • fundamentalClass ℝ) ∧
      ∀ m, 1 ≤ m → Torsion.signRefinedTorsion m _ cR hR =
        -((((ε 0 vertex * ε 1 edge * η 0 * η 1 : ℤˣ) : ℤ) : ℝ)) := by
  classical
  obtain ⟨B, hB⟩ := exists_idCellBasis ℝ g hg
  obtain ⟨S, hS0, hS1⟩ := exists_singularBasis ℝ
  obtain ⟨hN0, hN1, hN2⟩ := card_cell_eq ord
  have hK := idCellularChainComplex_d ℝ
  have hc0 : ∀ n j, (B n).reindex (ord n).symm j =
      cellClass ℝ (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) n
        (g n (ord n j)) := by
    intro n j
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hB]
  refine ⟨fun n => ((B n).reindex (ord n).symm).unitsSMul (fun j => realSign (ε n (ord n j))),
    fun n => (((B n).reindex (ord n).symm).unitsSMul (fun _ => realSign (η n))).map
      (cycleClassEquiv ℝ _ hK n),
    fun n => ((S n).reindex (ord n).symm).unitsSMul (fun _ => realSign (η n)),
    fun n j => ?_, fun n j => ?_, fun j => ?_, fun j => ?_, fun m hm => ?_⟩
  · rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_realSign, hc0]
  · have h1 : (((B n).reindex (ord n).symm).unitsSMul (fun _ => realSign (η n))).map
        (cycleClassEquiv ℝ _ hK n) j = cycleClassEquiv ℝ _ hK n ((((η n : ℤˣ) : ℤ) : ℝ) •
          cellClass ℝ (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) n
            (g n (ord n j))) := by
      rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply, Units.smul_def, coe_realSign, hc0]
    have h2 : ((S n).reindex (ord n).symm).unitsSMul (fun _ => realSign (η n)) j =
        (((η n : ℤˣ) : ℤ) : ℝ) • S n (ord n j) := by
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_realSign,
        Module.Basis.reindex_apply, Equiv.symm_symm]
    refine h1 ▸ ?_
    show IsCellularRepresentative ℝ (id : UnitAddCircle → UnitAddCircle) n _
      (((S n).reindex (ord n).symm).unitsSMul (fun _ => realSign (η n)) j)
    rw [h2]
    apply isCellularRepresentative_smul
    match n, j with
    | 0, j =>
      rw [hS0]
      exact isCellularRepresentative_zero ℝ _ (fun v => hg 0 _ v)
    | 1, j =>
      rw [hS1]
      exact isCellularRepresentative_one ℝ _ (fun v => hg 1 _ v)
    | k + 2, j => exact (isEmpty_cell_add_two k).elim (ord (k + 2) j)
  · show ((S 0).reindex (ord 0).symm).unitsSMul (fun _ => realSign (η 0)) j = _
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_realSign,
      Module.Basis.reindex_apply, hS0]
  · show ((S 1).reindex (ord 1).symm).unitsSMul (fun _ => realSign (η 1)) j = _
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, coe_realSign,
      Module.Basis.reindex_apply, hS1]
  · unfold Torsion.signRefinedTorsion
    rw [if_pos fun i hi => hN2 i (by omega), (odd_signExponent hN0 hN1 hN2 m).neg_one_pow,
      Torsion.torsion_eq_prod_of_d_eq_zero _ hK _ _ 1 hN2, Finset.prod_range_succ,
      Finset.prod_range_one]
    have hdet : ∀ n, (((B n).reindex (ord n).symm).unitsSMul
        (fun j => realSign (ε n (ord n j)))).det (fun j => (cycleClassEquiv ℝ _ hK n).symm
          ((((B n).reindex (ord n).symm).unitsSMul (fun _ => realSign (η n))).map
            (cycleClassEquiv ℝ _ hK n) j)) =
        (((B n).reindex (ord n).symm).unitsSMul (fun j => realSign (ε n (ord n j)))).det
          (((B n).reindex (ord n).symm).unitsSMul (fun _ => realSign (η n))) := by
      intro n
      congr 1
      funext j
      rw [Module.Basis.map_apply, LinearEquiv.symm_apply_apply]
    rw [hdet 0, hdet 1]
    have : Unique (Fin (N 0)) := (ord 0).unique
    have : Unique (Fin (N 1)) := (ord 1).unique
    rw [det_unitsSMul_unitsSMul, det_unitsSMul_unitsSMul]
    have e0 : ord 0 default = vertex := rfl
    have e1 : ord 1 default = edge := rfl
    rw [e0, e1]
    rcases Int.units_eq_one_or (ε 0 vertex) with h₁ | h₁ <;>
    rcases Int.units_eq_one_or (ε 1 edge) with h₂ | h₂ <;>
    rcases Int.units_eq_one_or (η 0) with h₃ | h₃ <;>
    rcases Int.units_eq_one_or (η 1) with h₄ | h₄ <;>
    simp [h₁, h₂, h₃, h₄, realSign]

section AnyBases

attribute [local instance] finite_cwComplex

/-- The determinant expanding a multiple of a vector in a basis with one element which is this
vector up to a sign. -/
theorem det_smul_of_unique {ι M : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    [AddCommGroup M] [Module ℝ M] (b : Module.Basis ι ℝ M) (x : M) (s : ℤˣ) (l : ℝ)
    (hb : b default = (((s : ℤˣ) : ℤ) : ℝ) • x) :
    b.det (fun _ => l • x) = l * (((s : ℤˣ) : ℤ) : ℝ) := by
  have hs : (((s : ℤˣ) : ℤ) : ℝ) * (((s : ℤˣ) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hx : x = (((s : ℤˣ) : ℤ) : ℝ) • b default := by
    rw [hb, smul_smul, hs, one_smul]
  rw [Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply, hx, map_smul,
    map_smul, Module.Basis.repr_self]
  simp

/-- On the circle a singular homology class corresponds to at most one cellular class. -/
theorem eq_of_isCellularRepresentative (R : Type) [CommRing R] (n : ℕ)
    {a a' : (cellularChainComplexB R (id : UnitAddCircle → UnitAddCircle)
      (univ : Set UnitAddCircle)).homology n}
    {ξ : (singularChainComplexB R UnitAddCircle).homology n}
    (h : IsCellularRepresentative R (id : UnitAddCircle → UnitAddCircle) n a ξ)
    (h' : IsCellularRepresentative R (id : UnitAddCircle → UnitAddCircle) n a' ξ) : a = a' := by
  obtain ⟨e, he⟩ := exists_linearEquiv_isCellularRepresentative_id R (X := UnitAddCircle) n
  exact e.injective (((he a ξ).1 h).trans ((he a' ξ).1 h').symm)

/-- **The sign-refined torsion of the real cellular chain complex of the circle, for arbitrary
bases.** Let the chains be based by the cells with signs `ε`, and the cellular homology by
classes corresponding to a basis of the singular homology formed by `l₀` times the class of a
point and `l₁` times the fundamental class. Then the sign-refined torsion is
`- ε₀ ε₁ l₁ / l₀`, for every length `m ≥ 1`. -/
theorem signRefinedTorsion_eq {N k : ℕ → ℕ}
    (ord : ∀ n, Fin (N n) ≃ cell (univ : Set UnitAddCircle) n)
    (ε : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ)
    (g : ∀ n, cell (univ : Set UnitAddCircle) n →
      C(Metric.closedBall (0 : Fin n → ℝ) 1, UnitAddCircle))
    (hg : ∀ n i v, g n i v = map (C := (univ : Set UnitAddCircle)) n i v)
    (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
      ((cellularChainComplexB ℝ (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle)).X n))
    (hcR : ∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
      cellClass ℝ (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) n
        (g n (ord n j)))
    (hR : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((cellularChainComplexB ℝ (id : UnitAddCircle → UnitAddCircle)
        (univ : Set UnitAddCircle)).homology n))
    (hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (hRS : ∀ n j, IsCellularRepresentative ℝ (id : UnitAddCircle → UnitAddCircle) n (hR n j)
      (hS n j))
    (l₀ l₁ : ℝ) (h0 : ∀ j, hS 0 j = l₀ • pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, hS 1 j = l₁ • fundamentalClass ℝ) (m : ℕ) (hm : 1 ≤ m) :
    Torsion.signRefinedTorsion m _ cR hR =
      -((((ε 0 vertex * ε 1 edge : ℤˣ) : ℤ) : ℝ) * (l₁ * l₀⁻¹)) := by
  classical
  obtain ⟨S, -, -⟩ := exists_singularBasis ℝ
  obtain ⟨hN0, hN1, hN2⟩ := card_cell_eq ord
  have hK := idCellularChainComplex_d ℝ
  obtain rfl : k = N := by
    funext n
    have h := Fintype.card_congr (((hS n).indexEquiv (S n)).trans (ord n).symm)
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  have : Unique (Fin (k 0)) := (ord 0).unique
  have : Unique (Fin (k 1)) := (ord 1).unique
  have e0 : ∀ j, ord 0 j = vertex := fun j => Subsingleton.elim _ _
  have e1 : ∀ j, ord 1 j = edge := fun j => Subsingleton.elim _ _
  have hR0 : ∀ j, (cycleClassEquiv ℝ _ hK 0).symm (hR 0 j) =
      l₀ • cellClass ℝ (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 0
        (g 0 vertex) := by
    intro j
    rw [LinearEquiv.symm_apply_eq]
    refine eq_of_isCellularRepresentative ℝ 0 (hRS 0 j) ?_
    rw [h0]
    exact isCellularRepresentative_smul ℝ l₀ 0 _ _
      (isCellularRepresentative_zero ℝ _ (fun v => hg 0 _ v))
  have hR1 : ∀ j, (cycleClassEquiv ℝ _ hK 1).symm (hR 1 j) =
      l₁ • cellClass ℝ (id : UnitAddCircle → UnitAddCircle) (univ : Set UnitAddCircle) 1
        (g 1 edge) := by
    intro j
    rw [LinearEquiv.symm_apply_eq]
    refine eq_of_isCellularRepresentative ℝ 1 (hRS 1 j) ?_
    rw [h1]
    exact isCellularRepresentative_smul ℝ l₁ 1 _ _
      (isCellularRepresentative_one ℝ _ (fun v => hg 1 _ v))
  unfold Torsion.signRefinedTorsion
  rw [if_pos fun i hi => hN2 i (by omega), (odd_signExponent hN0 hN1 hN2 m).neg_one_pow,
    Torsion.torsion_eq_prod_of_d_eq_zero _ hK _ _ 1 hN2, Finset.prod_range_succ,
    Finset.prod_range_one]
  have hd0 : (cR 0).det (fun j => (cycleClassEquiv ℝ _ hK 0).symm (hR 0 j)) =
      l₀ * (((ε 0 vertex : ℤˣ) : ℤ) : ℝ) := by
    rw [funext hR0]
    exact det_smul_of_unique (cR 0) _ (ε 0 vertex) l₀ (by rw [hcR, e0])
  have hd1 : (cR 1).det (fun j => (cycleClassEquiv ℝ _ hK 1).symm (hR 1 j)) =
      l₁ * (((ε 1 edge : ℤˣ) : ℤ) : ℝ) := by
    rw [funext hR1]
    exact det_smul_of_unique (cR 1) _ (ε 1 edge) l₁ (by rw [hcR, e1])
  rw [hd0, hd1]
  rcases Int.units_eq_one_or (ε 0 vertex) with h₁ | h₁ <;>
  rcases Int.units_eq_one_or (ε 1 edge) with h₂ | h₂ <;>
  simp [h₁, h₂, mul_comm]

end AnyBases

end UnitAddCircle

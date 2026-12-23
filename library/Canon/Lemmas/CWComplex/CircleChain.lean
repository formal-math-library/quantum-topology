/-
The cellular chain complex of the line over the circle.
-/
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.SingularHomology.PointClass
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.GroupRing.Basic
import Canon.Lemmas.GroupAlgebra.Augmentation
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# The cellular chain complex of the universal covering of the circle

The line `ℝ` covers the circle `ℝ / ℤ`, with the integers acting by translation.  For the CW
structure of the circle with one vertex and one edge, the cellular chain complex of the line
is computed here, as a complex of modules over the group ring `R[G]` of the group `G` of the
translations by integers:

* in degree `0` it is free of rank one on the class of any lift of the vertex;
* in degree `1` it is free of rank one on the class of any lift of the edge;
* it vanishes in degrees at least `2`;
* the differential sends the edge `[b, b + 1]` to `(g - 1) g ^ (b - a)` times the vertex `a`,
  where `g` is the translation by `1`.

The file begins with three algebraic facts about modules over a group ring that are free of
rank one:

* `Representation.regularEquiv`: a representation of a group `G` on a module with a basis
  indexed by `G`, on which `G` acts by left translation of the indices, is free of rank one
  over the group algebra;
* `GroupRing.of_sub_one_dvd_of_aug_eq_zero`: in the group ring of a cyclic group with
  generator `g`, the elements of augmentation zero are the multiples of `g - 1`;
* `Module.exists_basis_of_injective_of_forall_exists_mul`: an injective linear map into a free
  module of rank one whose image consists of the multiples of `u • b`, for a non zero divisor
  `u`, has a free source of rank one.

## Main results

* `UnitAddCircle.zeroBasis`: the classes of the integers form a basis over `R` of the cellular
  `0`-chains of the line.
* `UnitAddCircle.d_equivariantCellClass_edgeLift`: the differential of an edge.
* `UnitAddCircle.exists_basis_equivariantCellClass`: the cells of any fundamental family form
  bases of the cellular chain complex over the group ring.
-/

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- For a basis `b` of `V` indexed by the group `G`, the `k`-linear equivalence from the group
algebra to `V`, as a module over the group algebra, that sends `g` to `b g`. -/
noncomputable def regularLinearEquiv (b : Module.Basis G k V) :
    MonoidAlgebra k G ≃ₗ[k] ρ.asModule :=
  (MonoidAlgebra.coeffLinearEquiv k).trans (b.repr.symm.trans ρ.asModuleEquiv.symm)

/-- The equivalence `regularLinearEquiv` sends `r g` to `r • b g`. -/
theorem regularLinearEquiv_single (b : Module.Basis G k V) (g : G) (r : k) :
    regularLinearEquiv ρ b (MonoidAlgebra.single g r) = ρ.asModuleEquiv.symm (r • b g) := by
  unfold regularLinearEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Module.Basis.repr_symm_single]

/-- If `G` permutes the basis `b` by left translation of the indices, the equivalence
`regularLinearEquiv` turns products in the group algebra into the action on `V`. -/
theorem regularLinearEquiv_mul (b : Module.Basis G k V)
    (h : ∀ g g', ρ g (b g') = b (g * g')) (s s' : MonoidAlgebra k G) :
    regularLinearEquiv ρ b (s * s') = s • regularLinearEquiv ρ b s' := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, map_zero, zero_smul]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_smul]
  | single g r =>
    induction s' using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
    | single g' r' =>
      rw [MonoidAlgebra.single_mul_single, regularLinearEquiv_single, regularLinearEquiv_single,
        single_smul, LinearEquiv.apply_symm_apply, (ρ g).map_smul, h, smul_smul]
      rfl

/-- A representation of `G` on a module with a basis `b` indexed by `G`, on which `G` acts by
left translation of the indices, is free of rank one as a module over the group algebra: the
equivalence of the group algebra with it that sends `g` to `b g`. -/
noncomputable def regularEquiv (b : Module.Basis G k V)
    (h : ∀ g g', ρ g (b g') = b (g * g')) :
    MonoidAlgebra k G ≃ₗ[MonoidAlgebra k G] ρ.asModule :=
  { (regularLinearEquiv ρ b).toAddEquiv with
    map_smul' := fun s s' => regularLinearEquiv_mul ρ b h s s' }

/-- The equivalence `regularEquiv` sends `r g` to `r • b g`. -/
theorem regularEquiv_single (b : Module.Basis G k V)
    (h : ∀ g g', ρ g (b g') = b (g * g')) (g : G) (r : k) :
    regularEquiv ρ b h (MonoidAlgebra.single g r) = ρ.asModuleEquiv.symm (r • b g) :=
  regularLinearEquiv_single ρ b g r

/-- The equivalence `regularEquiv` sends `1` to the basis vector `b 1`. -/
theorem regularEquiv_one (b : Module.Basis G k V)
    (h : ∀ g g', ρ g (b g') = b (g * g')) :
    regularEquiv ρ b h 1 = ρ.asModuleEquiv.symm (b 1) := by
  rw [MonoidAlgebra.one_def, regularEquiv_single, one_smul]

/-- Under `regularEquiv`, the sum of the coordinates with respect to the basis `b` is the
augmentation of the group algebra. -/
theorem constr_regularEquiv (b : Module.Basis G k V)
    (h : ∀ g g', ρ g (b g') = b (g * g')) (s : MonoidAlgebra k G) :
    b.constr k (fun _ => (1 : k)) (ρ.asModuleEquiv (regularEquiv ρ b h s)) =
      GroupAlgebra.aug k G s := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | single g r =>
    rw [regularEquiv_single, LinearEquiv.apply_symm_apply, map_smul, Module.Basis.constr_basis,
      GroupAlgebra.aug_single, smul_eq_mul, mul_one]

end Representation

namespace GroupRing

variable {R : Type*} [CommRing R] {H : Type*} [CommGroup H]

/-- In the group ring of a cyclic group generated by `g`, every element of augmentation zero is
a multiple of `g - 1`. -/
theorem of_sub_one_dvd_of_aug_eq_zero {g : H} (hg : ∀ h : H, h ∈ Subgroup.zpowers g)
    {s : MonoidAlgebra R H} (hs : GroupAlgebra.aug R H s = 0) :
    MonoidAlgebra.of R H g - 1 ∣ s := by
  have h1 : s ∈ GroupAlgebra.augSub R H := hs
  rw [GroupAlgebra.augSub_eq_span] at h1
  have h2 : Submodule.span R (Set.range fun h : H => MonoidAlgebra.single h (1 : R) - 1) ≤
      (Ideal.span {MonoidAlgebra.of R H g - 1}).restrictScalars R := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg h)
    exact Ideal.mem_span_singleton.2 (of_sub_one_dvd_of_zpow_sub_one g n)
  exact Ideal.mem_span_singleton.1 (h2 h1)

end GroupRing

namespace Module

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- Let `d : M → N` be an injective linear map into a module with a basis consisting of one
vector `b`, let `u` be a scalar which is not a right zero divisor, and let `e` be an element of
`M` with `d e = u • b`. If every value of `d` is a multiple `(s * u) • b`, then `e` alone is a
basis of `M`. -/
theorem exists_basis_of_injective_of_forall_exists_mul {ι κ : Type*} [Unique ι] [Unique κ]
    (d : M →ₗ[S] N) (hd : Function.Injective d) (bN : Module.Basis κ S N) (u : S)
    (hu : ∀ s : S, s * u = 0 → s = 0) (e : M) (he : d e = u • bN default)
    (hrange : ∀ m : M, ∃ s : S, d m = (s * u) • bN default) :
    ∃ bM : Module.Basis ι S M, bM default = e := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton S M e) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    rw [LinearMap.toSpanSingleton_apply] at hs
    have h1 : (s * u) • bN default = 0 := by
      rw [mul_smul, ← he, ← map_smul, hs, map_zero]
    have h2 := congrArg (fun x => bN.repr x default) h1
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at h2
    exact hu s h2
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton S M e) := by
    intro m
    obtain ⟨s, hs⟩ := hrange m
    refine ⟨s, hd ?_⟩
    rw [LinearMap.toSpanSingleton_apply, map_smul, he, hs, mul_smul]
  refine ⟨(Module.Basis.singleton ι S).map (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩), ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact one_smul S e

end Module

namespace Topology.RelCWComplex

open AlgebraicTopology

universe u u' v w

/-- The differential of the equivariant cellular chain complex is, on elements, the cellular
differential. -/
theorem equivariantCellularComplex_d_hom_apply (R : Type v) [CommRing R] {E : Type u}
    {X : Type u'} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {p : E → X} (C : Set X)
    {D : Set X} [RelCWComplex C D] (G : Type w) [Group G] [MulAction G E]
    [ContinuousConstSMul G E] (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ)
    (x : (equivariantCellularComplex R C G hp).X (n + 1)) :
    ((equivariantCellularComplex R C G hp).d (n + 1) n).hom x =
      (cellularDifferential R p C n).hom x := by
  unfold equivariantCellularComplex
  dsimp only
  rw [ChainComplex.of_d]
  rfl

end Topology.RelCWComplex

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set

universe v

namespace UnitAddCircle

attribute [local instance] cwComplex

variable (R : Type v) [CommRing R]

/-- No point of the line lies over the empty skeleton of dimension `-1` of the circle. -/
theorem liftedSkeletonLT_zero :
    liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0 = ∅ := by
  unfold liftedSkeletonLT
  rw [Nat.cast_zero, Topology.CWComplex.skeletonLT_zero_eq_empty, preimage_empty]

/-- The points of the line over the vertex of the circle are the integers. -/
theorem mem_liftedSkeletonLT_one_iff (x : ℝ) :
    x ∈ liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1 ↔
      ∃ k : ℤ, (k : ℝ) = x := by
  unfold liftedSkeletonLT
  rw [mem_preimage, Nat.cast_one, skeletonLT_one, mem_singleton_iff, coe_eq_zero_iff]

/-- Every point of the line lies over the skeleton of dimension `1` of the circle, and over the
higher skeleta. -/
theorem liftedSkeletonLT_add_two (n : ℕ) :
    liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) (n + 2) = univ := by
  unfold liftedSkeletonLT
  rw [skeletonLT_of_two_le (by exact_mod_cast Nat.le_add_left 2 n), preimage_univ]

/-- An integer, as a point of the line over the vertex of the circle. -/
def fibrePoint (k : ℤ) :
    liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1 :=
  ⟨(k : ℝ), (mem_liftedSkeletonLT_one_iff _).2 ⟨k, rfl⟩⟩

/-- The bijection of the integers with the points of the line over the vertex of the
circle. -/
noncomputable def fibreEquiv :
    ℤ ≃ liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1 :=
  Equiv.ofBijective fibrePoint
    ⟨fun k l h => by
      have h1 : (k : ℝ) = l := congrArg Subtype.val h
      exact_mod_cast h1,
    fun z => by
      obtain ⟨k, hk⟩ := (mem_liftedSkeletonLT_one_iff _).1 z.2
      exact ⟨k, Subtype.ext hk⟩⟩

/-- The value of `fibreEquiv`. -/
theorem fibreEquiv_apply (k : ℤ) : fibreEquiv k = fibrePoint k := rfl

/-- The set of the points of the line over the vertex of the circle is totally
disconnected. -/
theorem totallyDisconnectedSpace_liftedSkeletonLT_one :
    TotallyDisconnectedSpace
      (liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1) := by
  have hsub : liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1 ⊆
      (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
    intro x hx
    obtain ⟨k, hk⟩ := (mem_liftedSkeletonLT_one_iff x).1 hx
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [← hk]; simp⟩
  have : DiscreteTopology
      (liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1) :=
    DiscreteTopology.of_subset (inferInstanceAs
      (DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ)))) hsub
  infer_instance

/-- No point of the line lies over the empty skeleton of the circle. -/
theorem isEmpty_liftedSkeletonLT_zero :
    IsEmpty (liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0) := by
  rw [liftedSkeletonLT_zero]
  infer_instance

/-- The line, as the set of the points over the `1`-skeleton of the circle, is
contractible. -/
theorem contractibleSpace_liftedSkeletonLT_two :
    ContractibleSpace
      (liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 2) := by
  rw [liftedSkeletonLT_add_two 0]
  exact convex_univ.contractibleSpace ⟨0, trivial⟩

/-- The cellular `0`-chains of the line over the circle are the zeroth homology of the set of
the integers: the map from absolute to relative homology, for the empty skeleton of dimension
`-1`, as a linear equivalence. -/
noncomputable def zeroChainEquiv :
    (singularChainComplexB R (liftedSkeletonLT ((↑) : ℝ → UnitAddCircle)
      (univ : Set UnitAddCircle) 1)).homology 0 ≃ₗ[R]
    (cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).X 0 :=
  haveI := isEmpty_liftedSkeletonLT_zero
  LinearEquiv.ofBijective
    (relativeHomology.fromAbsolute R _ _
      (liftedSkeletonLT_subset_succ ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0)
      0).hom
    (relativeHomology.bijective_fromAbsolute_of_isEmpty R _ 0)

/-- The equivalence `zeroChainEquiv` sends the class of an integer to the class of the vertex
at this integer. -/
theorem zeroChainEquiv_pointClass (k : ℤ) :
    zeroChainEquiv R (pointClass R (fibrePoint k)) =
      cellClass R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0 (vertexLift k) :=
  (cellClass_zero_const R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) (k : ℝ)
    (fibrePoint k).2).symm

/-- The classes of the integers form a basis, over `R`, of the cellular `0`-chains of the line
over the circle. -/
noncomputable def zeroBasis : Module.Basis ℤ R
    ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).X 0) :=
  haveI := totallyDisconnectedSpace_liftedSkeletonLT_one
  ((pointClassBasis R (liftedSkeletonLT ((↑) : ℝ → UnitAddCircle)
      (univ : Set UnitAddCircle) 1)).reindex fibreEquiv.symm).map (zeroChainEquiv R)

/-- The basis vector of `zeroBasis` at the integer `k` is the class of the vertex `k`. -/
theorem zeroBasis_apply (k : ℤ) :
    zeroBasis R k = cellClass R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0
      (vertexLift k) := by
  have := totallyDisconnectedSpace_liftedSkeletonLT_one
  unfold zeroBasis
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm, pointClassBasis_apply,
    fibreEquiv_apply, zeroChainEquiv_pointClass]

/-- A translation by an integer does not change the class modulo `1`. -/
theorem coe_smul (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (x : ℝ) :
    ((g • x : ℝ) : UnitAddCircle) = x :=
  isQuotientCoveringMap_coe.map_smul g

/-- The translations of the line by integers are continuous. -/
theorem continuousConstSMul_deck :
    ContinuousConstSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ :=
  isQuotientCoveringMap_coe.toContinuousConstSMul

attribute [local instance] continuousConstSMul_deck

/-- The translation by `k` moves the vertex `l` to the vertex `k + l`. -/
theorem smulMap_comp_vertexLift (k l : ℤ) :
    (smulMap (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck k)).comp (vertexLift l) =
      vertexLift (k + l) := by
  ext v
  change deck k • ((l : ℤ) : ℝ) = ((k + l : ℤ) : ℝ)
  rw [deck_smul, Int.cast_add]

/-- The translation by `k` sends the basis vector of the vertex `l` to that of the vertex
`k + l`. -/
theorem deckRepresentation_zeroBasis (k l : ℤ) :
    deckRepresentation R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (deck k) (zeroBasis R l) =
      zeroBasis R (k + l) := by
  rw [zeroBasis_apply, zeroBasis_apply, deckRepresentation_cellClass, smulMap_comp_vertexLift]

/-- The bijection of the integers with the group of translations that sends `k + a` to the
translation by `k`. -/
noncomputable def deckShift (a : ℤ) : ℤ ≃ Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) :=
  (Equiv.subRight a).trans (Multiplicative.ofAdd.trans deckEquiv.toEquiv)

/-- The inverse of `deckShift a` sends the translation by `k` to `k + a`. -/
theorem deckShift_symm_deck (a k : ℤ) : (deckShift a).symm (deck k) = k + a := by
  rw [Equiv.symm_apply_eq]
  change deck k = deck (k + a - a)
  rw [add_sub_cancel_right]

/-- The basis of the cellular `0`-chains of the line indexed by the group of translations, for
a base vertex `a`: the translation `g` indexes the class of the vertex `g • a`. -/
noncomputable def zeroGroupBasis (a : ℤ) :
    Module.Basis (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) R
      ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).X 0) :=
  (zeroBasis R).reindex (deckShift a)

/-- The basis vector of `zeroGroupBasis a` at the translation by `k` is the class of the
vertex `k + a`. -/
theorem zeroGroupBasis_deck (a k : ℤ) : zeroGroupBasis R a (deck k) = zeroBasis R (k + a) := by
  unfold zeroGroupBasis
  rw [Module.Basis.reindex_apply, deckShift_symm_deck]

/-- The group of translations permutes the basis `zeroGroupBasis a` by left translation of the
indices. -/
theorem deckRepresentation_zeroGroupBasis (a : ℤ)
    (g g' : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) :
    deckRepresentation R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 g (zeroGroupBasis R a g') =
      zeroGroupBasis R a (g * g') := by
  obtain ⟨k, rfl⟩ := deck_surjective g
  obtain ⟨l, rfl⟩ := deck_surjective g'
  rw [← deck_add, zeroGroupBasis_deck, zeroGroupBasis_deck, deckRepresentation_zeroBasis,
    add_assoc]

/-- The sum of the coordinates of a cellular `0`-chain does not depend on the base vertex. -/
theorem constr_zeroGroupBasis (a : ℤ) :
    (zeroGroupBasis R a).constr R (fun _ => (1 : R)) = (zeroBasis R).constr R (fun _ => (1 : R)) := by
  refine (zeroBasis R).ext fun k => ?_
  have h : zeroBasis R k = zeroGroupBasis R a (deck (k - a)) := by
    rw [zeroGroupBasis_deck, sub_add_cancel]
  rw [Module.Basis.constr_basis, h, Module.Basis.constr_basis]

/-- The translation by `1` has infinite order. -/
theorem not_isOfFinOrder_deck_one : ¬ IsOfFinOrder (deck 1) := by
  rw [← injective_zpow_iff_not_isOfFinOrder]
  intro m n h
  simp only [← deck_eq_zpow] at h
  exact deck_injective h

/-- Every translation by an integer is a power of the translation by `1`. -/
theorem mem_zpowers_deck_one (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) :
    g ∈ Subgroup.zpowers (deck 1) := by
  obtain ⟨k, rfl⟩ := deck_surjective g
  exact Subgroup.mem_zpowers_iff.2 ⟨k, (deck_eq_zpow k).symm⟩

/-- The module of the cellular `0`-chains of the line over the circle is free of rank one over
the group ring of the translations: the linear equivalence with the group ring that sends `1`
to the class of the vertex `a`. -/
noncomputable def zeroEquiv (a : ℤ) :
    MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ≃ₗ[
      MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))]
    (equivariantCellularComplex R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X 0 :=
  Representation.regularEquiv
    (deckRepresentation R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0)
    (zeroGroupBasis R a) (deckRepresentation_zeroGroupBasis R a)

/-- The equivalence `zeroEquiv a` sends `1` to the class of the vertex `a`. -/
theorem zeroEquiv_one (a : ℤ) :
    zeroEquiv R a 1 = equivariantCellClass R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a) := by
  have h1 : zeroGroupBasis R a 1 = cellClass R ((↑) : ℝ → UnitAddCircle)
      (univ : Set UnitAddCircle) 0 (vertexLift a) := by
    rw [← deck_zero, zeroGroupBasis_deck, zero_add, zeroBasis_apply]
  exact (Representation.regularEquiv_one
    (deckRepresentation R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0)
    (zeroGroupBasis R a) (deckRepresentation_zeroGroupBasis R a)).trans
    (congrArg (deckRepresentation R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0).asModuleEquiv.symm h1)

/-- The equivalence `zeroEquiv a` sends `s` to `s` times the class of the vertex `a`. -/
theorem zeroEquiv_apply (a : ℤ)
    (s : MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))) :
    zeroEquiv R a s = s • equivariantCellClass R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a) := by
  have h1 := (zeroEquiv R a).map_smul s 1
  rw [smul_eq_mul, mul_one, zeroEquiv_one] at h1
  exact h1

/-- The sum of the coordinates of the cellular `0`-chain `zeroEquiv a s` is the augmentation of
`s`. -/
theorem constr_zeroBasis_zeroEquiv (a : ℤ)
    (s : MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))) :
    (zeroBasis R).constr R (fun _ => (1 : R)) (zeroEquiv R a s) =
      GroupAlgebra.aug R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) s := by
  have h1 := Representation.constr_regularEquiv
    (deckRepresentation R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0)
    (zeroGroupBasis R a) (deckRepresentation_zeroGroupBasis R a) s
  have h2 := congrArg (fun f : (cellularChainComplexB R ((↑) : ℝ → UnitAddCircle)
    (univ : Set UnitAddCircle)).X 0 →ₗ[R] R => f (zeroEquiv R a s)) (constr_zeroGroupBasis R a)
  exact h2.symm.trans h1

/-- The differential from the cellular `1`-chains to the cellular `0`-chains of the line over
the circle is injective: the line is contractible. -/
theorem cellularChainComplex_d_injective :
    Function.Injective ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle)
      (univ : Set UnitAddCircle)).d 1 0).hom := by
  have := contractibleSpace_liftedSkeletonLT_two
  have := isEmpty_liftedSkeletonLT_zero
  have hsub : Subsingleton ((singularChainComplexB R (liftedSkeletonLT ((↑) : ℝ → UnitAddCircle)
      (univ : Set UnitAddCircle) 2)).homology 1) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of R (ULift.{0} R))
      one_ne_zero _
  rw [cellularChainComplex_dB, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h1 : (relativeHomology.boundary R _ _
      (liftedSkeletonLT_subset_succ ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1)
      0).hom z = 0 :=
    (relativeHomology.bijective_fromAbsolute_of_isEmpty R
      (liftedSkeletonLT_subset_succ ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0)
      0).1 (hz.trans (map_zero _).symm)
  obtain ⟨w, rfl⟩ := (relativeHomology.boundary_eq_zero_iff R _ _ _ 0 z).1 h1
  rw [Subsingleton.elim w 0, map_zero]
  rfl

/-- The differential of the class of the edge `[b, b + 1]` of the line is the class of the
vertex `b + 1` minus the class of the vertex `b`. -/
theorem cellularChainComplex_d_edgeLift (b : ℤ) :
    ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).d 1 0).hom
        (cellClass R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1 (edgeLift b)) =
      zeroBasis R (b + 1) - zeroBasis R b := by
  have h1v : edgeLift b (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) = ((b + 1 : ℤ) : ℝ) := by
    rw [edgeLift_apply, stdSimplex.coe_toClosedBall_one_vertex_one]
    push_cast
    ring
  have h0v : edgeLift b (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) = (b : ℝ) := by
    rw [edgeLift_apply, stdSimplex.coe_toClosedBall_one_vertex_zero]
    ring
  rw [cellularChainComplex_d_cellClass_one R _ _ (edgeLift b)
    (fun v => by rw [liftedSkeletonLT_add_two 0]; trivial)
    (by rw [h0v]; exact (fibrePoint b).2) (by rw [h1v]; exact (fibrePoint (b + 1)).2),
    h1v, h0v, zeroBasis_apply, zeroBasis_apply]
  rfl

/-- The sum of the coordinates of the boundary of a cellular `1`-chain of the line vanishes:
the line is path connected. -/
theorem constr_zeroBasis_d
    (x : (cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).X 1) :
    (zeroBasis R).constr R (fun _ => (1 : R))
      (((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).d 1 0).hom
        x) = 0 := by
  have := totallyDisconnectedSpace_liftedSkeletonLT_one
  obtain ⟨ε, hε⟩ := exists_linearMap_pointClass_eq_one R
    (X := liftedSkeletonLT ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 2)
  have key : (zeroBasis R).constr R (fun _ => (1 : R)) ∘ₗ (zeroChainEquiv R).toLinearMap =
      ε ∘ₗ (inclusionHomologyMap R _ _
        (liftedSkeletonLT_subset_succ ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1)
        0).hom := by
    refine linearMap_ext_pointClass R fun z => ?_
    obtain ⟨k, rfl⟩ := fibreEquiv.surjective z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, fibreEquiv_apply,
      zeroChainEquiv_pointClass, ← zeroBasis_apply, Module.Basis.constr_basis]
    unfold inclusionHomologyMap inclusionChainMap
    rw [homologyMap_pointClass, hε]
  have h2 := congrArg (fun f => f ((relativeHomology.boundary R _ _
    (liftedSkeletonLT_subset_succ ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 1)
    0).hom x)) key
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
  rw [(relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _ _ 0 _).2 ⟨x, rfl⟩, map_zero] at h2
  rw [cellularChainComplex_dB]
  exact h2

/-- The differential of the equivariant cellular chain complex of the line is the cellular
differential. -/
theorem equivariantCellularComplex_d_apply
    (x : (equivariantCellularComplex R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X 1) :
    ((equivariantCellularComplex R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom x =
      ((cellularChainComplexB R ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle)).d 1 0).hom
        x := by
  have h1 := equivariantCellularComplex_d_hom_apply R (univ : Set UnitAddCircle)
    (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 x
  have h2 := congrArg (fun f => f.hom x) (cellularChainComplex_dB R
    ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0)
  exact h1.trans h2.symm

/-- The class of the vertex `a`, alone, is a basis of the cellular `0`-chains of the line over
the group ring of the translations. -/
noncomputable def zeroCellBasis (a : ℤ) {ι : Type*} [Unique ι] :
    Module.Basis ι (MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
      ((equivariantCellularComplex R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X 0) :=
  (Module.Basis.singleton ι _).map (zeroEquiv R a)

/-- The vector of the basis `zeroCellBasis a` is the class of the vertex `a`. -/
theorem zeroCellBasis_apply (a : ℤ) {ι : Type*} [Unique ι] (i : ι) :
    zeroCellBasis R a i = equivariantCellClass R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a) := by
  unfold zeroCellBasis
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply, zeroEquiv_one]

/-- The differential of the class of the edge `[b, b + 1]`, over the group ring: it is
`g - 1` times the class of the vertex `b`, for the translation `g` by `1`. -/
theorem d_equivariantCellClass_edgeLift_self (b : ℤ) :
    ((equivariantCellularComplex R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom
      (equivariantCellClass R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b)) =
    (MonoidAlgebra.of R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) •
      equivariantCellClass R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift b) := by
  rw [sub_smul, one_smul, of_smul_equivariantCellClass, smulMap_comp_vertexLift, add_comm 1 b]
  refine (equivariantCellularComplex_d_apply R _).trans ?_
  refine (cellularChainComplex_d_edgeLift R b).trans ?_
  rw [zeroBasis_apply, zeroBasis_apply]
  rfl

/-- The differential of the class of the edge `[b, b + 1]` in terms of the class of the vertex
`a`: it is `(g - 1) g ^ (b - a)` times this class, for the translation `g` by `1`. -/
theorem d_equivariantCellClass_edgeLift (a b : ℤ) :
    ((equivariantCellularComplex R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom
      (equivariantCellClass R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b)) =
    ((MonoidAlgebra.of R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) *
        MonoidAlgebra.of R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck (b - a))) •
      equivariantCellClass R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a) := by
  rw [mul_smul, of_smul_equivariantCellClass, smulMap_comp_vertexLift, sub_add_cancel]
  exact d_equivariantCellClass_edgeLift_self R b

/-- The class of the edge `[b, b + 1]`, alone, is a basis of the cellular `1`-chains of the
line over the group ring of the translations. -/
theorem exists_oneCellBasis (b : ℤ) {ι : Type*} [Unique ι] :
    ∃ B : Module.Basis ι (MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
        ((equivariantCellularComplex R (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X 1),
      B default = equivariantCellClass R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b) := by
  refine Module.exists_basis_of_injective_of_forall_exists_mul (κ := Unit)
    ((equivariantCellularComplex R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom ?_
    (zeroCellBasis R b)
    (MonoidAlgebra.of R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) ?_ _ ?_ ?_
  · intro x y hxy
    rw [equivariantCellularComplex_d_apply, equivariantCellularComplex_d_apply] at hxy
    exact cellularChainComplex_d_injective R hxy
  · intro s hs
    rw [mul_sub, mul_one, sub_eq_zero] at hs
    exact GroupRing.eq_zero_of_mul_of_eq not_isOfFinOrder_deck_one hs
  · rw [zeroCellBasis_apply]
    exact d_equivariantCellClass_edgeLift_self R b
  · intro m
    have h1 := constr_zeroBasis_zeroEquiv R b ((zeroEquiv R b).symm
      (((equivariantCellularComplex R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom m))
    rw [LinearEquiv.apply_symm_apply, equivariantCellularComplex_d_apply] at h1
    have h2 := (constr_zeroBasis_d R m).symm.trans h1
    obtain ⟨q, hq⟩ := GroupRing.of_sub_one_dvd_of_aug_eq_zero mem_zpowers_deck_one h2.symm
    refine ⟨q, ?_⟩
    rw [zeroCellBasis_apply, ← zeroEquiv_apply, mul_comm, ← hq]
    exact (equivariantCellularComplex_d_apply R m).trans
      ((zeroEquiv R b).apply_symm_apply _).symm

/-- The cellular chain complex of the line over the circle vanishes in degrees at least `2`:
the circle has no cells of these dimensions. -/
theorem subsingleton_equivariantCellularComplex_X (n : ℕ) :
    Subsingleton ((equivariantCellularComplex R (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X (n + 2)) :=
  relativeHomology.subsingleton_of_subset R
    (liftedSkeletonLT_subset_succ ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) (n + 2))
    (fun x _ => by rw [liftedSkeletonLT_add_two]; trivial) (n + 2)

/-- The circle has exactly one vertex. -/
@[reducible] def uniqueCellZero : Unique (cell (univ : Set UnitAddCircle) 0) := ⟨⟨vertex⟩, eq_vertex⟩

/-- The circle has exactly one edge. -/
@[reducible] def uniqueCellOne : Unique (cell (univ : Set UnitAddCircle) 1) := ⟨⟨edge⟩, eq_edge⟩

attribute [local instance] uniqueCellZero uniqueCellOne

/-- The cells of any fundamental family of cells of the line over the circle form bases of the
cellular chain complex of the line over the group ring of the translations, in every degree:
the class of the vertex `a` in degree `0`, the class of the edge `[b, b + 1]` in degree `1`,
and the empty basis in higher degrees. -/
theorem exists_basis_equivariantCellClass (a b : ℤ) :
    ∃ B : ∀ n, Module.Basis (cell (univ : Set UnitAddCircle) n)
        (MonoidAlgebra R (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
        ((equivariantCellularComplex R (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).X n),
      ∀ n i, B n i = equivariantCellClass R (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul n
        ((fundamentalFamily a b).lift n i) := by
  obtain ⟨B₁, hB₁⟩ := exists_oneCellBasis R b (ι := cell (univ : Set UnitAddCircle) 1)
  refine ⟨fun n => match n with
    | 0 => zeroCellBasis R a
    | 1 => B₁
    | k + 2 =>
      haveI := subsingleton_equivariantCellularComplex_X R k
      haveI := isEmpty_cell_add_two k
      Module.Basis.empty _, fun n i => ?_⟩
  match n, i with
  | 0, i => exact zeroCellBasis_apply R a i
  | 1, i => exact hB₁
  | k + 2, i => exact (isEmpty_cell_add_two k).elim i

end UnitAddCircle

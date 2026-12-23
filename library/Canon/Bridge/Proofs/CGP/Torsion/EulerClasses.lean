/-
Relative classes of chains of a space, for cellular computations across the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.SingularHomology.PairBoundary

/-!
# Classes of chains in the cellular complex

A chain of a space carried by a subset gives a relative chain of a pair, and, when it is a cycle
modulo the smaller subset, a relative class.  Cellular chains and the cellular differential are
computed on such chains, so they can be read from chains carried from the other part of the library.

## Main definitions

* `AlgebraicTopology.supportedChains`: the chains carried by a subset.
* `AlgebraicTopology.relativeChainHom`: the relative chain of a chain.
* `AlgebraicTopology.pairClass`: the relative class of a chain.

## Main results

* `AlgebraicTopology.pairClass_eq_of_sub_mem`: chains homologous modulo the subset have one class.
* `AlgebraicTopology.boundary_pairClass`: the connecting map on classes of chains.
* `Topology.RelCWComplex.cellularDifferential_pairClass`: the cellular differential on classes.
* `AlgebraicTopology.eulerChainPush_mem_supportedChains`: carried chains.
-/

open CategoryTheory Opposite Simplicial Set

noncomputable section

namespace AlgebraicTopology

universe u

variable (R : Type) [CommRing R] {E : Type u} [TopologicalSpace E]

/-- The chain map of the inclusion of a subset. -/
def inclChain (A : Set E) (n : ℕ) :
    (singularChainComplexB R A).X n →ₗ[R] (singularChainComplexB R E).X n :=
  ((singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, E))).f n).hom

theorem inclChain_ofSimplex (A : Set E) {n : ℕ} (s : C(stdSimplex ℝ (Fin (n + 1)), A)) :
    inclChain R A n (singularChainComplexB.ofSimplex R n s) =
      singularChainComplexB.ofSimplex R n
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, E)).comp s) :=
  singularChainComplexB.map_ofSimplex R _ s

theorem inclChain_injective (A : Set E) (n : ℕ) : Function.Injective (inclChain R A n) := by
  let m : (TopCat.toSSet.obj (TopCat.of A)) _⦋n⦌ → (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ :=
    fun s => (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌)).symm
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, E)).comp
        (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌) s))
  have hm : Function.Injective m := fun s t h => by
    refine (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌)).injective
      (ContinuousMap.ext fun y => Subtype.ext ?_)
    exact DFunLike.congr_fun
      ((TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌)).symm.injective h) y
  have h : inclChain R A n = (singularChainLinearEquivFinsupp R E n).symm.toLinearMap ∘ₗ
      Finsupp.lmapDomain R R m ∘ₗ (singularChainLinearEquivFinsupp R A n).toLinearMap := by
    refine singularChainComplexB.linearMap_ext R fun s => ?_
    rw [inclChain_ofSimplex, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, singularChainComplexB.ofSimplex_eq_singularSimplexChain,
      singularChainComplexB.ofSimplex_eq_singularSimplexChain,
      singularChainLinearEquivFinsupp_singularSimplexChain, LinearEquiv.eq_symm_apply,
      singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    simp only [m, Equiv.apply_symm_apply]
  rw [h, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp
    ((Finsupp.mapDomain_injective hm).comp (LinearEquiv.injective _))

theorem inclChain_d (A : Set E) (i j : ℕ) (x : (singularChainComplexB R A).X i) :
    inclChain R A j (((singularChainComplexB R A).d i j).hom x) =
      ((singularChainComplexB R E).d i j).hom (inclChain R A i x) :=
  (congrArg (fun f => f.hom x)
    ((singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, E))).comm i j)).symm

/-- The chains carried by a subset. -/
def supportedChains (A : Set E) (n : ℕ) : Submodule R ((singularChainComplexB R E).X n) :=
  LinearMap.range (inclChain R A n)

theorem ofSimplex_mem_supportedChains {A : Set E} {n : ℕ}
    {s : C(stdSimplex ℝ (Fin (n + 1)), E)} (hs : ∀ x, s x ∈ A) :
    singularChainComplexB.ofSimplex R n s ∈ supportedChains R A n :=
  ⟨singularChainComplexB.ofSimplex R n (corestrict s A hs), inclChain_ofSimplex R A _⟩

variable (A B : Set E) (h : B ⊆ A)

open Classical in
/-- The relative chain of a chain: its simplices in `A`, modulo `B`. -/
def relativeChainHom (n : ℕ) :
    (singularChainComplexB R E).X n →ₗ[R] (relativeChainComplex R A B h).X n :=
  Finsupp.linearCombination R (fun s => if hs : ∀ x,
      TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌) s x ∈ A then
        ((toRelativeChainComplex R A B h).f n).hom (singularChainComplexB.ofSimplex R n
          (corestrict (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌) s) A hs))
      else 0) ∘ₗ (singularChainLinearEquivFinsupp R E n).toLinearMap

theorem relativeChainHom_inclChain (n : ℕ) (x : (singularChainComplexB R A).X n) :
    relativeChainHom R A B h n (inclChain R A n x) =
      ((toRelativeChainComplex R A B h).f n).hom x := by
  refine LinearMap.congr_fun (singularChainComplexB.linearMap_ext R
    (f := relativeChainHom R A B h n ∘ₗ inclChain R A n) fun s => ?_) x
  rw [LinearMap.comp_apply, inclChain_ofSimplex,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain, relativeChainHom,
    LinearMap.comp_apply, LinearEquiv.coe_coe,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.linearCombination_single,
    one_smul, dif_pos (fun y => by rw [Equiv.apply_symm_apply]; exact (s y).2)]
  congr 2

theorem relativeChainHom_ofSimplex_of_not_mem {n : ℕ} {s : C(stdSimplex ℝ (Fin (n + 1)), E)}
    (hs : ¬ ∀ x, s x ∈ A) :
    relativeChainHom R A B h n (singularChainComplexB.ofSimplex R n s) = 0 := by
  rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain, relativeChainHom,
    LinearMap.comp_apply, LinearEquiv.coe_coe,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.linearCombination_single,
    one_smul]
  exact dif_neg fun h' => hs fun x => by
    have := h' x
    rwa [Equiv.apply_symm_apply] at this

theorem relativeChainHom_eq_zero {n : ℕ} {z : (singularChainComplexB R E).X n}
    (hz : z ∈ supportedChains R B n) : relativeChainHom R A B h n z = 0 := by
  obtain ⟨x, rfl⟩ := hz
  rw [show inclChain R B n x = inclChain R A n (((inclusionChainMap R A B h).f n).hom x) from
    (LinearMap.congr_fun (singularChainComplexB.linearMap_ext R (f := inclChain R A n ∘ₗ
      ((inclusionChainMap R A B h).f n).hom) (g := inclChain R B n) fun s => by
        rw [LinearMap.comp_apply, inclusionChainMap, singularChainComplexB.map_ofSimplex,
          inclChain_ofSimplex, inclChain_ofSimplex]
        rfl) x).symm, relativeChainHom_inclChain]
  exact toRelativeChainComplex_inclusionChainMap_apply R A B h n x

theorem relativeChainHom_d {i : ℕ} (j : ℕ) {z : (singularChainComplexB R E).X i}
    (hz : z ∈ supportedChains R A i) :
    relativeChainHom R A B h j (((singularChainComplexB R E).d i j).hom z) =
      ((relativeChainComplex R A B h).d i j).hom (relativeChainHom R A B h i z) := by
  obtain ⟨x, rfl⟩ := hz
  rw [← inclChain_d, relativeChainHom_inclChain, relativeChainHom_inclChain]
  exact (congrArg (fun f => f.hom x) ((toRelativeChainComplex R A B h).comm i j)).symm

/-- A chain of `A` is a cycle modulo `B`. -/
def IsPairCycle (n : ℕ) (z : (singularChainComplexB R E).X n) : Prop :=
  z ∈ supportedChains R A n ∧
    ((singularChainComplexB R E).d n ((ComplexShape.down ℕ).next n)).hom z ∈
      supportedChains R B ((ComplexShape.down ℕ).next n)

variable {R A B}

theorem IsPairCycle.of_zero {z : (singularChainComplexB R E).X 0}
    (hz : z ∈ supportedChains R A 0) : IsPairCycle R A B 0 z :=
  ⟨hz, by rw [HomologicalComplex.shape _ _ _ (by simp)]; exact zero_mem _⟩

theorem IsPairCycle.of_succ {n : ℕ} {z : (singularChainComplexB R E).X (n + 1)}
    (hz : z ∈ supportedChains R A (n + 1))
    (hd : ((singularChainComplexB R E).d (n + 1) n).hom z ∈ supportedChains R B n) :
    IsPairCycle R A B (n + 1) z :=
  ⟨hz, by rwa [show (ComplexShape.down ℕ).next (n + 1) = n from by simp]⟩

theorem IsPairCycle.mem_d {n : ℕ} {z : (singularChainComplexB R E).X (n + 1)}
    (hz : IsPairCycle R A B (n + 1) z) :
    ((singularChainComplexB R E).d (n + 1) n).hom z ∈ supportedChains R B n := by
  have := hz.2
  rwa [show (ComplexShape.down ℕ).next (n + 1) = n from by simp] at this

theorem IsPairCycle.zero (n : ℕ) : IsPairCycle R A B n 0 :=
  ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩

theorem IsPairCycle.add {n : ℕ} {z z' : (singularChainComplexB R E).X n}
    (hz : IsPairCycle R A B n z) (hz' : IsPairCycle R A B n z') :
    IsPairCycle R A B n (z + z') :=
  ⟨add_mem hz.1 hz'.1, by rw [map_add]; exact add_mem hz.2 hz'.2⟩

theorem IsPairCycle.smul {n : ℕ} {z : (singularChainComplexB R E).X n}
    (hz : IsPairCycle R A B n z) (r : R) : IsPairCycle R A B n (r • z) :=
  ⟨Submodule.smul_mem _ r hz.1, by rw [map_smul]; exact Submodule.smul_mem _ r hz.2⟩

theorem IsPairCycle.zsmul {n : ℕ} {z : (singularChainComplexB R E).X n}
    (hz : IsPairCycle R A B n z) (k : ℤ) : IsPairCycle R A B n (k • z) :=
  ⟨zsmul_mem hz.1 k, by rw [map_zsmul]; exact zsmul_mem hz.2 k⟩

theorem IsPairCycle.sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {z : ι → (singularChainComplexB R E).X n} (hz : ∀ k, IsPairCycle R A B n (z k)) :
    IsPairCycle R A B n (∑ k ∈ s, z k) :=
  Finset.sum_induction _ (IsPairCycle R A B n) (fun _ _ => IsPairCycle.add)
    (IsPairCycle.zero n) fun k _ => hz k

theorem IsPairCycle.isCycle {n : ℕ} {z : (singularChainComplexB R E).X n}
    (hz : IsPairCycle R A B n z) :
    IsCycle R (relativeChainComplex R A B h) n (relativeChainHom R A B h n z) := by
  show ((relativeChainComplex R A B h).d n ((ComplexShape.down ℕ).next n)).hom _ = 0
  rw [← relativeChainHom_d R A B h _ hz.1, relativeChainHom_eq_zero R A B h hz.2]

variable (R A B) in
/-- The relative class of a chain. -/
def pairClass (n : ℕ) (z : (singularChainComplexB R E).X n) : relativeHomology R A B h n :=
  cycleClass R (relativeChainComplex R A B h) n (relativeChainHom R A B h n z)

theorem pairClass_zero (n : ℕ) : pairClass R A B h n 0 = 0 := by
  rw [pairClass, map_zero]
  exact cycleClass_zero R n

theorem pairClass_add {n : ℕ} {z z' : (singularChainComplexB R E).X n}
    (hz : IsPairCycle R A B n z) (hz' : IsPairCycle R A B n z') :
    pairClass R A B h n (z + z') = pairClass R A B h n z + pairClass R A B h n z' := by
  rw [pairClass, map_add, cycleClass_add R n _ _ (hz.isCycle h) (hz'.isCycle h)]
  rfl

theorem pairClass_smul {n : ℕ} {z : (singularChainComplexB R E).X n}
    (hz : IsPairCycle R A B n z) (r : R) :
    pairClass R A B h n (r • z) = r • pairClass R A B h n z := by
  rw [pairClass, map_smul, cycleClass_smul R n r _ (hz.isCycle h)]
  rfl

theorem pairClass_zsmul {n : ℕ} {z : (singularChainComplexB R E).X n}
    (hz : IsPairCycle R A B n z) (k : ℤ) :
    pairClass R A B h n (k • z) = k • pairClass R A B h n z := by
  rw [← Int.cast_smul_eq_zsmul R, pairClass_smul h hz, Int.cast_smul_eq_zsmul]

theorem pairClass_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {z : ι → (singularChainComplexB R E).X n} (hz : ∀ k, IsPairCycle R A B n (z k)) :
    pairClass R A B h n (∑ k ∈ s, z k) = ∑ k ∈ s, pairClass R A B h n (z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pairClass_zero h n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pairClass_add h (hz a) (IsPairCycle.sum s hz), ih]

/-- **Chains homologous modulo `B` have one class.** -/
theorem pairClass_eq_of_sub_mem {n : ℕ} {z z' : (singularChainComplexB R E).X n}
    {w : (singularChainComplexB R E).X (n + 1)} (hw : w ∈ supportedChains R A (n + 1))
    (hz' : IsPairCycle R A B n z')
    (hd : z - z' - ((singularChainComplexB R E).d (n + 1) n).hom w ∈ supportedChains R B n) :
    pairClass R A B h n z = pairClass R A B h n z' := by
  have h0 := relativeChainHom_eq_zero R A B h hd
  rw [map_sub, map_sub, relativeChainHom_d R A B h n hw, sub_eq_zero, sub_eq_iff_eq_add'] at h0
  rw [pairClass, pairClass, h0, cycleClass_add R n _ _ (hz'.isCycle h) (isCycle_d R n _),
    cycleClass_d, add_zero]

/-- The class of a simplex. -/
theorem pairClass_ofSimplex (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    pairClass R A B h n (singularChainComplexB.ofSimplex R n s) =
      relativeHomology.ofSimplex R A B h n s := by
  classical
  by_cases hs : ∀ x, s x ∈ A
  · have hc : inclChain R A n (singularChainComplexB.ofSimplex R n (corestrict s A hs)) =
        singularChainComplexB.ofSimplex R n s :=
      (inclChain_ofSimplex R A _).trans
        (congrArg (singularChainComplexB.ofSimplex R n) (ContinuousMap.ext fun _ => rfl))
    rw [relativeHomology.ofSimplex_of_mem R A B h n s hs, pairClass, ← hc,
      relativeChainHom_inclChain]
  · rw [relativeHomology.ofSimplex_of_not_mem R A B h n s hs, pairClass,
      relativeChainHom_ofSimplex_of_not_mem R A B h hs]
    exact cycleClass_zero R n

/-- **The connecting map on the class of a chain**, followed by the passage to a smaller pair. -/
theorem boundary_pairClass {C : Set E} (h' : C ⊆ B) {n : ℕ}
    {z : (singularChainComplexB R E).X (n + 1)} (hz : IsPairCycle R A B (n + 1) z) :
    (relativeHomology.fromAbsolute R B C h' n).hom
        ((relativeHomology.boundary R A B h n).hom (pairClass R A B h (n + 1) z)) =
      pairClass R B C h' n (((singularChainComplexB R E).d (n + 1) n).hom z) := by
  obtain ⟨x₂, rfl⟩ := hz.1
  obtain ⟨x₁, hx₁⟩ := hz.mem_d
  have hx : ((inclusionChainMap R A B h).f n).hom x₁ =
      ((singularChainComplexB R A).d (n + 1) n).hom x₂ := by
    refine inclChain_injective R A n ?_
    rw [inclChain_d, ← hx₁]
    refine LinearMap.congr_fun (singularChainComplexB.linearMap_ext R (f := inclChain R A n ∘ₗ
      ((inclusionChainMap R A B h).f n).hom) (g := inclChain R B n) fun s => ?_) x₁
    rw [LinearMap.comp_apply, inclusionChainMap, singularChainComplexB.map_ofSimplex,
      inclChain_ofSimplex, inclChain_ofSimplex]
    rfl
  rw [pairClass, relativeChainHom_inclChain, relativeHomology.boundary_cycleClass R A B h n x₂ x₁ hx,
    relativeHomology.fromAbsolute_cycleClass R B C h' n x₁
      (isCycle_of_map_eq_d R (pairShortComplex_shortExact R A B h) n x₂ x₁ hx),
    pairClass, ← hx₁, relativeChainHom_inclChain]

variable (R) in
/-- **Chains carried from the other part of the library.** -/
theorem eulerChainPush_mem_supportedChains {P : Type} [TopologicalSpace P] (f : C(P, E))
    {A' : Set P} {A : Set E} (hA : Set.MapsTo f A' A) {n : ℕ}
    {c : (Canon.singularChainsOver R P).X n} (hc : c ∈ Canon.chainsSupportedIn R n A') :
    eulerChainPush R f n c ∈ supportedChains R A n := by
  refine (Submodule.span_le (p := (supportedChains R A n).comap (eulerChainPush R f n))).2 ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, eulerChainPush_simplexChain]
  exact ofSimplex_mem_supportedChains R fun x => hA (hσ ⟨x, rfl⟩)

end AlgebraicTopology

namespace Topology.RelCWComplex

open AlgebraicTopology

universe u u'

variable {R : Type} [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] {p : E → X} {C : Set X} {D : Set X} [RelCWComplex C D]

/-- The cellular chain of a lifted cell is the class of its chain. -/
theorem cellClass_eq_pairClass (n : ℕ) (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    cellClass R p C n f =
      pairClass R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n) n
        (singularChainComplexB.ofSimplex R n (f.comp (stdSimplex.toClosedBall n))) :=
  (pairClass_ofSimplex _ n _).symm

/-- **The cellular differential on classes of chains.** -/
theorem cellularDifferential_pairClass {n : ℕ} {z : (singularChainComplexB R E).X (n + 1)}
    (hz : IsPairCycle R (liftedSkeletonLT p C (n + 2)) (liftedSkeletonLT p C (n + 1)) (n + 1) z) :
    (cellularDifferential R p C n).hom
        (pairClass R (liftedSkeletonLT p C (n + 2)) (liftedSkeletonLT p C (n + 1))
          (liftedSkeletonLT_subset_succ p C (n + 1)) (n + 1) z) =
      pairClass R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n) n
        (((singularChainComplexB R E).d (n + 1) n).hom z) :=
  boundary_pairClass _ _ hz

end Topology.RelCWComplex

/-
The real cellular complex of a cell structure, read from a copy.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.SimplexToCube
import Canon.Bridge.Proofs.CGP.Torsion.EulerBased
import Canon.Bridge.Proofs.CGP.Torsion.EulerCellCopy
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Represents

/-!
# The real cellular complex on a copy

For a cell structure and a copy of it on a space of the lowest universe, the oriented cells of a
cellular complex of the other part of the library give a basis of the real cellular chains in which the
differential has the matrices of the real complex of the other part of the library, and classes that
represent one another there are cellular representatives of the carried classes.

## Main results

* `Topology.CWComplex.exists_basis_real_copy`: the basis with the given matrices.
* `Topology.CWComplex.isCellularRepresentative_of_represents`: carried representatives.
-/

open CategoryTheory AlgebraicTopology Set Metric

noncomputable section

namespace Topology.CWComplex

universe u

variable {N : Type} [TopologicalSpace N] [T2Space N] [CWComplex (univ : Set N)]
  {M : Type u} [TopologicalSpace M] [T2Space M] [CWComplex (univ : Set M)]
  {h : N ≃ₜ M} {κ : ∀ n, cell (univ : Set N) n ≃ cell (univ : Set M) n}
  {x : N} {P : Canon.MaximalAbelianCover N x} (K : Canon.CellularChainComplex P)
  (hκ : IsCellCopy h κ)

include hκ

/-- A real cellular chain carried to the first space is a cycle of the pair of skeleta. -/
theorem isPairCycle_push_realChain (n : ℕ) (v : Fin (K.complex.rank n) → ℝ) :
    IsPairCycle ℝ (RelCWComplex.liftedSkeletonLT (id : M → M) (univ : Set M) (n + 1))
      (RelCWComplex.liftedSkeletonLT (id : M → M) (univ : Set M) n) n
      (eulerChainPush ℝ (⟨h, h.continuous⟩ : C(N, M)) n (K.realChain n v)) := by
  rw [Canon.CellularChainComplex.realChain, map_sum]
  refine IsPairCycle.sum _ fun j => ?_
  rw [map_smul, eulerChainPush_simplexChain, ← stdSimplex.toClosedBall_eq_simplexToCube]
  exact (isPairCycle_liftedSimplex ℝ (κ n (K.order n j))
    ((⟨h, h.continuous⟩ : C(N, M)).comp (Canon.cellMap n (K.order n j)))
    fun w => hκ n (K.order n j) w).smul _

variable {cR : ∀ n, Module.Basis (Fin (K.complex.rank n)) ℝ
    ((RelCWComplex.cellularChainComplexB ℝ (id : M → M) (univ : Set M)).X n)}
  (hcR : ∀ n j (g : C(closedBall (0 : Fin n → ℝ) 1, M)),
    (∀ v, g v = map n (κ n (K.order n j)) v) →
      cR n j = ((K.orientation n j : ℤ) : ℝ) •
        RelCWComplex.cellClass ℝ (id : M → M) (univ : Set M) n g)

include hcR

/-- In a basis of oriented cells, the vector with given coordinates is the class of the carried
real chain. -/
theorem equivFun_symm_eq_pairClass (n : ℕ) (v : Fin (K.complex.rank n) → ℝ) :
    (cR n).equivFun.symm v =
      pairClass ℝ (RelCWComplex.liftedSkeletonLT (id : M → M) (univ : Set M) (n + 1))
        (RelCWComplex.liftedSkeletonLT (id : M → M) (univ : Set M) n)
        (RelCWComplex.liftedSkeletonLT_subset_succ (id : M → M) (univ : Set M) n) n
        (eulerChainPush ℝ (⟨h, h.continuous⟩ : C(N, M)) n (K.realChain n v)) := by
  let g : ∀ j, C(closedBall (0 : Fin n → ℝ) 1, M) := fun j =>
    (⟨h, h.continuous⟩ : C(N, M)).comp (Canon.cellMap n (K.order n j))
  have hg : ∀ j, IsPairCycle ℝ (RelCWComplex.liftedSkeletonLT (id : M → M) (univ : Set M) (n + 1))
      (RelCWComplex.liftedSkeletonLT (id : M → M) (univ : Set M) n) n
      (singularChainComplexB.ofSimplex ℝ n ((g j).comp (stdSimplex.toClosedBall n))) := fun j =>
    isPairCycle_liftedSimplex ℝ (κ n (K.order n j)) (g j) fun w => hκ n (K.order n j) w
  have hpush : eulerChainPush ℝ (⟨h, h.continuous⟩ : C(N, M)) n (K.realChain n v) =
      ∑ j, (v j * ((K.orientation n j : ℤ) : ℝ)) •
        singularChainComplexB.ofSimplex ℝ n ((g j).comp (stdSimplex.toClosedBall n)) := by
    rw [Canon.CellularChainComplex.realChain, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, eulerChainPush_simplexChain, stdSimplex.toClosedBall_eq_simplexToCube]
    rfl
  rw [hpush, pairClass_sum _ _ fun j => (hg j).smul _, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairClass_smul _ (hg j), hcR n j (g j) fun w => hκ n (K.order n j) w,
    RelCWComplex.cellClass_eq_pairClass]
  exact (mul_smul _ _ _).symm

omit hcR

/-- **The real cellular complex has the matrices of the complex of the other part of the library.** -/
theorem exists_basis_real_copy :
    ∃ cR : ∀ n, Module.Basis (Fin (K.complex.rank n)) ℝ
        ((RelCWComplex.cellularChainComplexB ℝ (id : M → M) (univ : Set M)).X n),
      (∀ n j (g : C(closedBall (0 : Fin n → ℝ) 1, M)),
        (∀ v, g v = map n (κ n (K.order n j)) v) →
          cR n j = ((K.orientation n j : ℤ) : ℝ) •
            RelCWComplex.cellClass ℝ (id : M → M) (univ : Set M) n g) ∧
      ∀ n j, ((RelCWComplex.cellularChainComplexB ℝ (id : M → M) (univ : Set M)).d (n + 1) n).hom
          (cR (n + 1) j) = ∑ k, K.realComplex.differential n k j • cR n k := by
  choose b hb using fun n =>
    RelCWComplex.exists_basis_cellularChainComplex_id ℝ (univ : Set M) (D := (∅ : Set M)) n
  have hu : ∀ n (j : Fin (K.complex.rank n)), IsUnit (((K.orientation n j : ℤ) : ℝ)) := fun n j =>
    (K.orientation n j).isUnit.map (Int.castRingHom ℝ)
  let cR : ∀ n, Module.Basis (Fin (K.complex.rank n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : M → M) (univ : Set M)).X n) := fun n =>
    ((b n).reindex ((K.order n).trans (κ n)).symm).isUnitSMul (hu n)
  have hcR : ∀ n j (g : C(closedBall (0 : Fin n → ℝ) 1, M)),
      (∀ v, g v = map n (κ n (K.order n j)) v) →
        cR n j = ((K.orientation n j : ℤ) : ℝ) •
          RelCWComplex.cellClass ℝ (id : M → M) (univ : Set M) n g := fun n j g hg => by
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact congrArg _ (hb n (κ n (K.order n j)) g hg)
  refine ⟨cR, hcR, fun n j => ?_⟩
  let u : Fin (K.complex.rank (n + 1)) → ℝ := Pi.single j 1
  obtain ⟨w, hw, hmem⟩ := K.exists_d_realChain_sub_mem u
  have hd := eulerChainPush_mem_supportedChains ℝ (⟨h, h.continuous⟩ : C(N, M))
    (mapsTo_skeletonLT hκ n) hmem
  have hwM := eulerChainPush_mem_supportedChains ℝ (⟨h, h.continuous⟩ : C(N, M))
    (mapsTo_skeletonLT hκ (n + 1)) hw
  rw [map_sub, map_sub, eulerChainPush_d, eulerChainPush_d] at hd
  have hu1 : (cR (n + 1)).equivFun.symm u = cR (n + 1) j := by
    simp [u, Module.Basis.equivFun_symm_apply, Pi.single_apply]
  rw [← hu1, equivFun_symm_eq_pairClass K hκ hcR]
  have hof : (RelCWComplex.cellularChainComplexB ℝ (id : M → M) (univ : Set M)).d (n + 1) n =
      RelCWComplex.cellularDifferential ℝ (id : M → M) (univ : Set M) n := by
    delta RelCWComplex.cellularChainComplexB
    dsimp only [ChainComplex.of]
    rw [ChainComplex.of_d]
  rw [hof]
  refine (RelCWComplex.cellularDifferential_pairClass
    (isPairCycle_push_realChain K hκ (n + 1) u)).trans ?_
  refine (pairClass_eq_of_sub_mem _ hwM (isPairCycle_push_realChain K hκ n _) hd).trans ?_
  refine (equivFun_symm_eq_pairClass K hκ hcR n (K.realComplex.d n u)).symm.trans ?_
  refine (Module.Basis.equivFun_symm_apply (cR n) _).trans ?_
  refine Finset.sum_congr rfl fun k _ => congrArg (· • cR n k) ?_
  show (K.realComplex.differential n).mulVec (Pi.single j 1) k = _
  exact (congrFun (Matrix.mulVec_single_one (K.realComplex.differential n) j) k).trans rfl

include hcR

/-- **Representatives are carried to cellular representatives.** -/
theorem isCellularRepresentative_of_represents
    (hd : ∀ n j,
      ((RelCWComplex.cellularChainComplexB ℝ (id : M → M) (univ : Set M)).d (n + 1) n).hom
        (cR (n + 1) j) = ∑ k, K.realComplex.differential n k j • cR n k)
    {n : ℕ} (z : K.realComplex.cycles n)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of N))
    (hz : K.Represents n (z : K.realComplex.Chains n) c) :
    RelCWComplex.IsCellularRepresentative ℝ (id : M → M) n
      (Canon.BasedChainComplex.Coordinates.homologyEquiv (C :=
        RelCWComplex.cellularChainComplexB ℝ (id : M → M) (univ : Set M)) (c := cR) hd n
          (K.realComplex.homologyMk n z))
      (homologyCopy ℝ h n c) := by
  obtain ⟨y, rfl, hy, w, hw, hmem⟩ := hz
  have hcyc : ∀ {L : ChainComplex (ModuleCat.{u} ℝ) ℕ} (m : ℕ) (a : L.cycles m),
      cycleClass ℝ L m ((L.iCycles m).hom a) = (L.homologyπ m).hom a := fun {L} m a => by
    have ha : IsCycle ℝ L m ((L.iCycles m).hom a) := by
      have h' := L.iCycles_d m ((ComplexShape.down ℕ).next m)
      exact congrArg (fun f => f.hom a) h'
    rw [cycleClass_of_isCycle ℝ m _ ha]
    refine congrArg _ (Torsion.iCycles_injective L m ?_)
    rw [iCycles_moduleCatCyclesIso_inv]
  let f : C(N, M) := ⟨h, h.continuous⟩
  let x' := ((Canon.singularChainsOver ℝ N).iCycles n).hom y
  obtain ⟨x₀, hx₀⟩ := eulerChainPush_mem_supportedChains ℝ f (mapsTo_skeletonLT hκ (n + 1)) hy
  have hc₀ : IsCycle ℝ (singularChainComplexB ℝ
      (RelCWComplex.liftedSkeletonLT (id : M → M) (univ : Set M) (n + 1))) n x₀ := by
    cases n with
    | zero => exact isCycle_zero ℝ x₀
    | succ m =>
      refine (isCycle_succ_iff ℝ m x₀).2 (inclChain_injective ℝ _ m ?_)
      rw [inclChain_d, hx₀, ← eulerChainPush_d, Torsion.d_iCycles_apply, map_zero, map_zero]
  refine ⟨cycleClass ℝ _ n x₀, ?_, ?_⟩
  · refine Eq.trans ?_ ((hcyc n _).trans
      (Canon.BasedChainComplex.Coordinates.homologyEquiv_homologyMk hd n z).symm)
    refine congrArg (cycleClass ℝ _ n) (Eq.trans ?_
      (Canon.BasedChainComplex.Coordinates.iCycles_cyclesEquiv hd n z).symm)
    refine (relativeHomology.fromAbsolute_cycleClass ℝ _ _ _ n x₀ hc₀).trans ?_
    refine (congrArg (cycleClass ℝ _ n) ((relativeChainHom_inclChain ℝ _ _ _ n x₀).symm.trans
      (congrArg _ hx₀))).trans ?_
    refine Eq.trans ?_ (equivFun_symm_eq_pairClass K hκ hcR n (z : K.realComplex.Chains n)).symm
    have hwM := eulerChainPush_mem_supportedChains ℝ f (mapsTo_skeletonLT hκ (n + 1)) hw
    have hd' := eulerChainPush_mem_supportedChains ℝ f (mapsTo_skeletonLT hκ n) hmem
    rw [map_sub, map_sub, eulerChainPush_d] at hd'
    exact pairClass_eq_of_sub_mem _ hwM (isPairCycle_push_realChain K hκ n _) hd'
  · refine (homologyMap_cycleClass ℝ _ n x₀ hc₀).trans ?_
    refine Eq.trans ?_ (homologyCopy_homologyπ ℝ h n y).symm
    exact congrArg (cycleClass ℝ _ n) hx₀

end Topology.CWComplex

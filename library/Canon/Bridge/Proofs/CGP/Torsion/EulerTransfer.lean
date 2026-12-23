/-
The twisted cellular complex of a covering, with the matrices of a complex of the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.SimplexToCube
import Canon.Bridge.Proofs.CGP.Torsion.EulerCellCopy
import Canon.EulerStructure.Torsion
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.Topology.SimplexToClosedBall

/-!
# The twisted complex read from a copy

A cell structure and a copy of it on a space of the lowest universe are given, with a covering of
the copy of the other part of the library that is, through a homeomorphism, a covering of the first space.
The lifted cells of a cellular complex of the other part of the library then form a fundamental family, and
in its basis the twisted complex has the same matrices.

## Main definitions

* `Topology.CWComplex.copyFamily`: the fundamental family of the lifted cells.
* `Topology.CWComplex.copyOrder`, `Topology.CWComplex.copySign`: order and orientations.

## Main results

* `Topology.CWComplex.exists_basis_twisted_copy`: the basis with the given matrices.
-/

open CategoryTheory AlgebraicTopology Set Metric

noncomputable section

namespace Topology.CWComplex

universe u

variable {N : Type} [TopologicalSpace N] [T2Space N] [CWComplex (univ : Set N)]
  {M : Type u} [TopologicalSpace M] [T2Space M] [CWComplex (univ : Set M)]
  {h : N ≃ₜ M} {κ : ∀ n, cell (univ : Set N) n ≃ cell (univ : Set M) n}

variable {x : N} {P : Canon.MaximalAbelianCover N x} (K : Canon.CellularChainComplex P)
  (κ)

/-- The order of the cells carried to the first space. -/
def copyOrder (n : ℕ) : Fin (K.complex.rank n) ≃ cell (univ : Set M) n :=
  (K.order n).trans (κ n)

/-- The orientations carried to the first space. -/
def copySign (n : ℕ) (i : cell (univ : Set M) n) : ℤˣ :=
  K.orientation n ((copyOrder κ K n).symm i)

omit [T2Space M] in
@[simp] theorem copySign_copyOrder (n : ℕ) (j : Fin (K.complex.rank n)) :
    copySign κ K n (copyOrder κ K n j) = K.orientation n j := by
  rw [copySign, Equiv.symm_apply_apply]

variable {κ} {E : Type u} [TopologicalSpace E] {p : C(E, M)} (q : P.Total ≃ₜ E)
  (hcov : IsCoveringMap p) (hq : ∀ a, p (q a) = h (P.proj a))

/-- The lifted cells of the other part of the library as a fundamental family. -/
def copyFamily (hκ : IsCellCopy h κ) : FundamentalFamily p :=
  FundamentalFamily.mk hcov
    (fun n i => (⟨q, q.continuous⟩ : C(P.Total, E)).comp
      (K.lift n ((copyOrder κ K n).symm i)).map)
    fun n i v => by
      show p (q _) = _
      rw [hq, (K.lift n _).proj_map]
      refine (hκ n _ v).trans ?_
      rw [show κ n (K.order n ((copyOrder κ K n).symm i)) = i from
        (copyOrder κ K n).apply_symm_apply i]

omit [T2Space M] in
theorem copyFamily_lift_copyOrder (hκ : IsCellCopy h κ) (n : ℕ)
    (j : Fin (K.complex.rank n)) :
    (copyFamily K q hcov hq hκ).lift n (copyOrder κ K n j) =
      (⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift n j).map := by
  refine ContinuousMap.ext fun v => ?_
  show q ((K.lift n ((copyOrder κ K n).symm (copyOrder κ K n j))).map v) = q ((K.lift n j).map v)
  rw [Equiv.symm_apply_apply]

theorem mapsTo_skeletonPreimage (hκ : IsCellCopy h κ) (hq : ∀ a, p (q a) = h (P.proj a))
    (n : ℕ) : MapsTo q (P.skeletonPreimage n)
      (RelCWComplex.liftedSkeletonLT p (univ : Set M) n) := fun a ha => by
  show p (q a) ∈ (skeletonLT (univ : Set M) (n : ℕ∞) : Set M)
  rw [hq]
  exact mapsTo_skeletonLT hκ n ha

section Twisted

variable {H : Type u} [AddCommGroup H] [AddAction H E]
  (hp : IsAddQuotientCoveringMap p H)
  (Ψ : H ≃+ Additive (Abelianization (FundamentalGroup N x)))
  (hvadd : ∀ (g : H) (a : P.Total), g +ᵥ q a = q ((Ψ g).toMul • a))
  {F : Type} [Field F] (φ : MonoidAlgebra ℤ (Multiplicative H) →+* F)
  (φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup N x)) →+* F)
  (hφ : ∀ g : H, φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) =
    φ' (MonoidAlgebra.of ℤ _ (Ψ g).toMul))

include hvadd hφ in
/-- **In the basis of the lifted cells the twisted complex has the matrices of the other
part of the library.** -/
theorem exists_basis_twisted_copy (hκ : IsCellCopy h κ) :
    ∃ c : ∀ n, Module.Basis (Fin (K.complex.rank n)) F
        ((twistedCellularChainComplex hp.toMultiplicative φ).X n),
      (∀ n j, c n j = (copyFamily K q hp.toMultiplicative.isCoveringMap hq hκ).twistedCellClass
        hp.toMultiplicative φ (copySign κ K) n (copyOrder κ K n j)) ∧
      ∀ n j, ((twistedCellularChainComplex hp.toMultiplicative φ).d (n + 1) n).hom (c (n + 1) j) =
        ∑ k, (K.complex.baseChange φ').differential n k j • c n k := by
  let G := Multiplicative H
  let hpm := hp.toMultiplicative
  have := hpm.toContinuousConstSMul
  let hfib : ∀ (g : G) (a : E), p (g • a) = p a := fun g _ => hpm.map_smul g
  let f := copyFamily K q hpm.isCoveringMap hq hκ
  obtain ⟨c, hc⟩ := RelCWComplex.exists_basis_extendScalars hpm φ f (copySign κ K) (copyOrder κ K)
  refine ⟨c, hc, fun n j => ?_⟩
  let π : Abelianization (FundamentalGroup N x) →* G :=
    { toFun := fun g => Multiplicative.ofAdd (Ψ.symm (Additive.ofMul g))
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hπ : ∀ a, φ (MonoidAlgebra.mapDomainRingHom ℤ π a) = φ' a := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | single g m =>
      have h1 := hφ (Ψ.symm (Additive.ofMul g))
      rw [AddEquiv.apply_symm_apply, toMul_ofMul] at h1
      rw [show MonoidAlgebra.mapDomainRingHom ℤ π (MonoidAlgebra.single g m) =
        m • MonoidAlgebra.of ℤ G (π g) by simp,
        show MonoidAlgebra.single g m = m • MonoidAlgebra.of ℤ _ g by simp,
        map_zsmul, map_zsmul]
      exact congrArg (m • ·) h1
  -- the classes of the lifted cells
  let v : ∀ m (k : Fin (K.complex.rank m)),
      (RelCWComplex.equivariantCellularComplex ℤ (univ : Set M) G hfib).X m := fun m k =>
    RelCWComplex.equivariantCellClass ℤ (univ : Set M) G hfib m
      ((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift m k).map)
  have hcv : ∀ m k, c m k = ExtendScalars.mk φ (K.orientation m k • v m k) := fun m k => by
    rw [hc, copySign_copyOrder]
    exact congrArg (fun g => ExtendScalars.mk φ (K.orientation m k •
      RelCWComplex.equivariantCellClass ℤ (univ : Set M) G hfib m g))
      (copyFamily_lift_copyOrder K q hpm.isCoveringMap hq hκ m k)
  let U : ∀ m, (RelCWComplex.equivariantCellularComplex ℤ (univ : Set M) G hfib).X m →+
      RelCWComplex.cellularChainGroup ℤ p (univ : Set M) m := fun m =>
    AddMonoidHom.mk'
      (fun y => (RelCWComplex.deckRepresentation ℤ (univ : Set M) G hfib m).asModuleEquiv y)
      fun y y' => map_add (RelCWComplex.deckRepresentation ℤ (univ : Set M) G hfib m).asModuleEquiv y y'
  have hU : ∀ m, Function.Injective (U m) := fun m =>
    (RelCWComplex.deckRepresentation ℤ (univ : Set M) G hfib m).asModuleEquiv.injective
  -- chains of translated cells
  let push : ∀ m, (Canon.singularChainsOver ℤ P.Total).X m →ₗ[ℤ] (singularChainComplexB ℤ E).X m :=
    fun m => eulerChainPush ℤ (⟨q, q.continuous⟩ : C(P.Total, E)) m
  let A : ℕ → Set E := fun m => RelCWComplex.liftedSkeletonLT p (univ : Set M) m
  have hsub := RelCWComplex.liftedSkeletonLT_subset_succ p (univ : Set M)
  have htoM : ∀ m (k : Fin (K.complex.rank m)) w,
      p (q ((K.lift m k).map w)) = map m (κ m (K.order m k)) w := fun m k w => by
    rw [hq, (K.lift m k).proj_map]
    exact hκ m _ w
  have hsimp : ∀ m (k : Fin (K.complex.rank m)),
      eulerChainPush ℤ (⟨q, q.continuous⟩ : C(P.Total, E)) m (Canon.simplexChain ℤ (K.lift m k).simplex) =
        singularChainComplexB.ofSimplex ℤ m
          (((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift m k).map).comp
            (stdSimplex.toClosedBall m)) := fun m k => by
    rw [eulerChainPush_simplexChain, stdSimplex.toClosedBall_eq_simplexToCube]
    rfl
  have hcell : ∀ m (k : Fin (K.complex.rank m))
      (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup N x))),
      IsPairCycle ℤ (A (m + 1)) (A m) m (push m (P.cellChain (K.lift m k) a)) ∧
      pairClass ℤ (A (m + 1)) (A m) (hsub m) m (push m (P.cellChain (K.lift m k) a)) =
        U m (MonoidAlgebra.mapDomainRingHom ℤ π a • v m k) := by
    intro m k a
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      simp only [Canon.MaximalAbelianCover.cellChain, MonoidAlgebra.coeff_zero,
        Finsupp.sum_zero_index, map_zero, zero_smul]
      exact ⟨IsPairCycle.zero m, (pairClass_zero (hsub m) m).trans (map_zero (U m)).symm⟩
    | add a b ha hb =>
      have hab : P.cellChain (K.lift m k) (a + b) =
          P.cellChain (K.lift m k) a + P.cellChain (K.lift m k) b := by
        simp only [Canon.MaximalAbelianCover.cellChain, MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => zero_zsmul _) fun _ _ _ => add_zsmul _ _ _
      rw [hab, map_add, map_add, add_smul, map_add, pairClass_add _ ha.1 hb.1, ha.2, hb.2]
      exact ⟨ha.1.add hb.1, rfl⟩
    | single g r =>
      let g' : C(closedBall (0 : Fin m → ℝ) 1, E) :=
        (RelCWComplex.smulMap G (π g)).comp
          ((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift m k).map)
      have h1 : push m (P.cellChain (K.lift m k) (MonoidAlgebra.single g r)) =
          r • singularChainComplexB.ofSimplex ℤ m (g'.comp (stdSimplex.toClosedBall m)) := by
        simp only [Canon.MaximalAbelianCover.cellChain, MonoidAlgebra.coeff_single]
        rw [Finsupp.sum_single_index (zero_zsmul _), map_zsmul]
        refine congrArg (r • ·) ((eulerChainPush_simplexChain ℤ _ _).trans
          (congrArg (singularChainComplexB.ofSimplex ℤ m) (ContinuousMap.ext fun w => ?_)))
        show q (g • (K.lift m k).map (Canon.simplexToCube m w)) =
          (Ψ.symm (Additive.ofMul g)) +ᵥ q ((K.lift m k).map (stdSimplex.toClosedBall m w))
        rw [hvadd, AddEquiv.apply_symm_apply, toMul_ofMul,
          stdSimplex.toClosedBall_eq_simplexToCube]
      have hg' : IsPairCycle ℤ (A (m + 1)) (A m) m
          (singularChainComplexB.ofSimplex ℤ m (g'.comp (stdSimplex.toClosedBall m))) :=
        isPairCycle_liftedSimplex ℤ (κ m (K.order m k)) g' fun w =>
          (hfib _ _).trans (htoM m k w)
      rw [h1, pairClass_zsmul _ hg', show MonoidAlgebra.mapDomainRingHom ℤ π
        (MonoidAlgebra.single g r) = r • MonoidAlgebra.of ℤ G (π g) by simp,
        zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul]
      refine ⟨hg'.zsmul r, congrArg (r • ·) ?_⟩
      refine Eq.symm ((congrArg (U m) (RelCWComplex.of_smul_equivariantCellClass ℤ (univ : Set M) G
        hfib m (π g) _)).trans ?_)
      refine ((RelCWComplex.deckRepresentation ℤ (univ : Set M) G hfib m).asModuleEquiv.apply_symm_apply
        _).trans ?_
      exact RelCWComplex.cellClass_eq_pairClass (R := ℤ) (p := p) (C := (univ : Set M)) m g'
  -- the differential of a lifted cell
  obtain ⟨w, hw, hspec⟩ := K.differential_spec n j
  have hz : IsPairCycle ℤ (A (n + 2)) (A (n + 1)) (n + 1)
      (singularChainComplexB.ofSimplex ℤ (n + 1)
        (((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift (n + 1) j).map).comp
          (stdSimplex.toClosedBall (n + 1)))) :=
    isPairCycle_liftedSimplex ℤ (κ _ (K.order _ j)) _ fun v => htoM _ j v
  let z' : (singularChainComplexB ℤ E).X n :=
    ∑ k, (K.orientation n k : ℤ) • push n (P.cellChain (K.lift n k) (K.complex.differential n k j))
  have hz' : IsPairCycle ℤ (A (n + 1)) (A n) n z' :=
    IsPairCycle.sum _ fun k => (hcell n k _).1.zsmul _
  have hd := eulerChainPush_mem_supportedChains ℤ (⟨q, q.continuous⟩ : C(P.Total, E))
    (mapsTo_skeletonPreimage q hκ hq n) hspec
  have hwE := eulerChainPush_mem_supportedChains ℤ (⟨q, q.continuous⟩ : C(P.Total, E))
    (mapsTo_skeletonPreimage q hκ hq (n + 1)) hw
  have hkey : pairClass ℤ (A (n + 1)) (A n) (hsub n) n
      ((K.orientation (n + 1) j : ℤ) • ((singularChainComplexB ℤ E).d (n + 1) n).hom
        (singularChainComplexB.ofSimplex ℤ (n + 1)
          (((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift (n + 1) j).map).comp
            (stdSimplex.toClosedBall (n + 1))))) = pairClass ℤ (A (n + 1)) (A n) (hsub n) n z' := by
    refine pairClass_eq_of_sub_mem (hsub n) hwE hz' ?_
    refine Eq.mp (congrArg (· ∈ supportedChains ℤ (A n) n) ?_) hd
    simp only [map_sub, map_sum, map_zsmul, eulerChainPush_d, hsimp, z']
    rfl
  have hdv : ((RelCWComplex.equivariantCellularComplex ℤ (univ : Set M) G hfib).d (n + 1) n).hom
      (K.orientation (n + 1) j • v (n + 1) j) = ∑ k, (K.orientation n k : ℤ) •
        (MonoidAlgebra.mapDomainRingHom ℤ π (K.complex.differential n k j) • v n k) := by
    have hdU : ∀ y, U n (((RelCWComplex.equivariantCellularComplex ℤ (univ : Set M) G hfib).d
        (n + 1) n).hom y) =
        (RelCWComplex.cellularDifferential ℤ p (univ : Set M) n).hom (U (n + 1) y) := fun y => by
      delta RelCWComplex.equivariantCellularComplex
      dsimp only [ChainComplex.of]
      rw [ChainComplex.of_d]
      rfl
    have hvU : U (n + 1) (v (n + 1) j) = pairClass ℤ (A (n + 2)) (A (n + 1)) (hsub (n + 1)) (n + 1)
        (singularChainComplexB.ofSimplex ℤ (n + 1)
          (((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift (n + 1) j).map).comp
            (stdSimplex.toClosedBall (n + 1)))) :=
      ((RelCWComplex.deckRepresentation ℤ (univ : Set M) G hfib (n + 1)).asModuleEquiv.apply_symm_apply
        _).trans (RelCWComplex.cellClass_eq_pairClass (R := ℤ) (p := p) (C := (univ : Set M)) (n + 1) _)
    have hbd : IsPairCycle ℤ (A (n + 1)) (A n) n (((singularChainComplexB ℤ E).d (n + 1) n).hom
        (singularChainComplexB.ofSimplex ℤ (n + 1)
          (((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift (n + 1) j).map).comp
            (stdSimplex.toClosedBall (n + 1))))) :=
      ⟨hz.mem_d, by
        have h0 : ((singularChainComplexB ℤ E).d n ((ComplexShape.down ℕ).next n)).hom
            (((singularChainComplexB ℤ E).d (n + 1) n).hom (singularChainComplexB.ofSimplex ℤ (n + 1)
              (((⟨q, q.continuous⟩ : C(P.Total, E)).comp (K.lift (n + 1) j).map).comp
                (stdSimplex.toClosedBall (n + 1))))) = 0 := by
          have hc := (singularChainComplexB ℤ E).d_comp_d (n + 1) n ((ComplexShape.down ℕ).next n)
          exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) _
        rw [h0]
        exact zero_mem _⟩
    refine hU n ?_
    rw [hdU, Units.smul_def, map_zsmul, map_zsmul, hvU,
      RelCWComplex.cellularDifferential_pairClass hz, map_sum]
    refine (((pairClass_zsmul (hsub n) hbd _).symm.trans hkey).trans
      (pairClass_sum (hsub n) _ fun k => (hcell n k _).1.zsmul _)).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pairClass_zsmul _ (hcell n k _).1, (hcell n k _).2, map_zsmul]
    rfl
  refine (congrArg _ (hcv (n + 1) j)).trans ?_
  refine (ExtendScalars.map_mk φ _ _).trans ((congrArg (ExtendScalars.mk φ) hdv).trans ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, ExtendScalars.mk_smul, hπ]
  refine Eq.trans ?_ (congrArg (_ • ·) (hcv n k)).symm
  rw [Units.smul_def, map_zsmul, smul_comm]
  rfl

end Twisted

end Topology.CWComplex

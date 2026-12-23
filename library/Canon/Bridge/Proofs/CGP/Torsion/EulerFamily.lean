/-
The Euler structure of the lifted cells of a spider, read on a copy.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerTransfer
import Canon.Lemmas.EulerStructure.TorsionFamily
import Canon.Lemmas.EulerStructure.SubdivisionFamily
import Canon.Other.Proofs.Manifold.Torsion.Turaev

/-!
# The Euler structure of a family on a copy

Cells of a cellular complex of the other part of the library lifted along the arcs of a spider represent, in
the copied covering, the Euler chain of any spider with the same Euler structure, carried along
the homeomorphism.

## Main results

* `Topology.CWComplex.sub_mem_range_of_eulerStructure_eq`: spiders of one structure differ by a
  boundary.
* `Topology.CWComplex.isFamilyOf_copyFamily`: the Euler structure of the copied family.
-/

open CategoryTheory AlgebraicTopology Set Metric

noncomputable section

namespace Topology.CWComplex

universe u

variable {N : Type} [TopologicalSpace N] [CWComplex (univ : Set N)]
  [RelCWComplex.Finite (univ : Set N)]

/-- Paths in the classes of the arcs of two spiders with one Euler structure have signed sums
that differ by a boundary. -/
theorem sub_mem_range_of_eulerStructure_eq {x y : N} {s' : Canon.EulerSpider N x}
    {s : Canon.EulerSpider N y} (heq : s'.eulerStructure = s.eulerStructure)
    (γ' : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter a.1 a.2))
    (hγ' : ∀ a, Path.Homotopic.Quotient.mk (γ' a) = s'.arc a)
    (γ : ∀ a : Σ n, Canon.Cell N n, Path y (Canon.cellCenter a.1 a.2))
    (hγ : ∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a) :
    ∃ w, Canon.singularBoundary N 1 w =
      ∑ᶠ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ a)) -
        ∑ᶠ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ' a)) := by
  have := Fintype.ofFinite (Σ n, Canon.Cell N n)
  have h0 := congrArg Canon.EulerChain.homologyClassHom
    (show Canon.EulerChain.quotient s.toEulerChain s'.toEulerChain = 0 from
      Quotient.exact heq.symm)
  rw [Canon.EulerChain.homologyClassHom_quotient, map_zero] at h0
  simp only [Canon.EulerSpider.toEulerChain, finsum_eq_sum_of_fintype, map_sum, map_zsmul,
    Canon.EulerChain.chainClass_pathSimplex] at h0
  replace h0 := (congrArg (_ + ·) (Finset.sum_eq_zero (s := Finset.univ) fun a _ =>
    (congrArg (Canon.cellSign a • ·) (Canon.EulerChain.pathClass_cellSegment_self
      (Canon.cellCenter_mem_openCell a))).trans (zsmul_zero _))).symm.trans h0
  rw [add_zero] at h0
  have hcl : Canon.EulerChain.chainClass
      (∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ a)) -
        ∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ' a))) = 0 := by
    simp only [map_sub, map_sum, map_zsmul, Canon.EulerChain.chainClass_pathSimplex]
    refine Eq.trans ?_ h0
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => congrArg _ (Canon.Hurewicz.pathClass_homotopic ?_)
    · exact Quotient.exact ((hγ a).trans (s.arc a).out_eq.symm)
    · exact Quotient.exact ((hγ' a).trans (s'.arc a).out_eq.symm)
  have key : ∀ j, j = 2 → (∃ w, ((Canon.singularChainComplex N).d j 1).hom w =
      ∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ a)) -
        ∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ' a))) →
      ∃ w, Canon.singularBoundary N 1 w =
        ∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ a)) -
          ∑ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ' a)) := by
    rintro j rfl hw
    exact hw
  simp only [finsum_eq_sum_of_fintype]
  exact key _ (ChainComplex.prev ℕ 1)
    ((ShortComplex.moduleCat_pOpcycles_eq_zero_iff ((Canon.singularChainComplex N).sc 1) _).mp hcl)

variable [T2Space N] {M : Type u} [TopologicalSpace M] [T2Space M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)]
  {h : N ≃ₜ M} {κ : ∀ n, cell (univ : Set N) n ≃ cell (univ : Set M) n}
  {x : N} {P : Canon.MaximalAbelianCover N x} (K : Canon.CellularChainComplex P)
  {E : Type u} [TopologicalSpace E] {p : C(E, M)} (q : P.Total ≃ₜ E)
  (hcov : IsCoveringMap p) (hq : ∀ a, p (q a) = h (P.proj a))

omit [T2Space M] in
/-- **The lifted cells of a spider represent the carried chain of any spider of the same Euler
structure.** -/
theorem isFamilyOf_copyFamily (hκ : IsCellCopy h κ) (x₀ : P.proj ⁻¹' {x})
    (s' : Canon.EulerSpider N x)
    (hlift : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (s'.arc ⟨i, K.order i j⟩) x₀)
    {y : N} (s : Canon.EulerSpider N y) (heq : s'.eulerStructure = s.eulerStructure)
    (ξ : EulerChain M) (γ : ∀ a : Σ n, Canon.Cell N n, Path y (Canon.cellCenter a.1 a.2))
    (hγ : ∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a)
    (hξ : ξ.chain = signedCellSum fun c : Σ n, cell (univ : Set M) n => simplexChain
      (((γ ⟨c.1, (κ c.1).symm c.2⟩).map h.continuous).toContinuousMap.comp
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) :
    IsEulerTorsion.IsFamilyOf (copyFamily K q hcov hq hκ) (EulerStructure.mk ξ) := by
  let hP := P.isQuotientCoveringMap.isCoveringMap
  let A : (Σ n, cell (univ : Set M) n) → Σ n, Canon.Cell N n := fun c =>
    ⟨c.1, K.order c.1 ((copyOrder κ K c.1).symm c.2)⟩
  have hA : ∀ c, A c = ⟨c.1, (κ c.1).symm c.2⟩ := fun c => by simp [A, copyOrder]
  let γ' : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter a.1 a.2) := fun a => (s'.arc a).out
  let L : ∀ a : Σ n, Canon.Cell N n, C(unitInterval, P.Total) := fun a =>
    hP.liftPath (γ' a) x₀ ((γ' a).source.trans x₀.2.symm)
  let r : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  let σ : (Σ n, cell (univ : Set M) n) → C(stdSimplex ℝ (Fin 2), E) := fun c =>
    ((⟨q, q.continuous⟩ : C(P.Total, E)).comp (L (A c))).comp r
  have hpσ : ∀ c, p.comp (σ c) =
      ((γ' (A c)).map h.continuous).toContinuousMap.comp r := fun c =>
    ContinuousMap.ext fun t => (hq _).trans
      (congrArg h (congrFun (hP.liftPath_lifts (γ' (A c)) x₀ _) (r t)))
  have h0 : ∀ c, σ c (stdSimplex.vertex 0) = q x₀ := fun c => by
    show q (L (A c) (r (stdSimplex.vertex 0))) = q x₀
    rw [show r (stdSimplex.vertex 0) = 0 from rfl]
    exact congrArg q (hP.liftPath_zero (γ' (A c)) x₀ _)
  have h1 : ∀ c, σ c (stdSimplex.vertex 1) ∈
      (copyFamily K q hcov hq hκ).lift c.1 c.2 '' {v | (v : Fin c.1 → ℝ) ∈ ball 0 1} := fun c => by
    refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, ?_⟩
    show q ((K.lift c.1 ((copyOrder κ K c.1).symm c.2)).center) =
      q (L (A c) (r (stdSimplex.vertex 1)))
    rw [show r (stdSimplex.vertex 1) = 1 from rfl, hlift]
    have hm : hP.monodromy (Path.Homotopic.Quotient.mk (γ' (A c))) x₀ =
        hP.monodromy (s'.arc (A c)) x₀ :=
      congrArg (hP.monodromy · x₀) (s'.arc (A c)).out_eq
    exact congrArg q (congrArg Subtype.val hm).symm
  obtain ⟨ξ', hξ', hpt'⟩ := IsEulerTorsion.exists_eulerChain_of_spider ξ.signedCellSum_one
    (copyFamily K q hcov hq hκ) (q x₀) σ h0 h1
  refine ⟨q x₀, σ, ξ', h0, h1, hξ', (EulerStructure.mk_eq_mk_iff ξ ξ').2
    (EulerChain.isQuotient_zero_of_sub_mem_range (funext fun c => ?_) ?_)⟩
  · have hc : ∀ {w : N} (δ : ∀ a : Σ n, Canon.Cell N n, Path w (Canon.cellCenter a.1 a.2))
        (a : Σ n, Canon.Cell N n),
        (((δ a).map h.continuous).toContinuousMap.comp r) (stdSimplex.vertex 1) =
          map a.1 (κ a.1 a.2) 0 := fun δ a => by
      show h (δ a (r (stdSimplex.vertex 1))) = _
      rw [show r (stdSimplex.vertex 1) = 1 from rfl, Path.target]
      exact hκ a.1 a.2 ⟨0, mem_closedBall_self zero_le_one⟩
    have hs : ∀ c : Σ n, cell (univ : Set M) n,
        map (C := (univ : Set M)) c.1 (κ c.1 ((κ c.1).symm c.2)) 0 = map c.1 c.2 0 := fun c => by
      rw [Equiv.apply_symm_apply]
    rw [IsEulerTorsion.point_eq_of_chain_eq ξ (h y) _ (fun c => ?_) (fun c => ?_) hξ c, hpt' c]
    · refine ((hc γ ⟨c.1, (κ c.1).symm c.2⟩).trans (hs c)).trans ?_
      refine Eq.symm ((congrArg (fun f : C(_, M) => f (stdSimplex.vertex 1)) (hpσ c)).trans ?_)
      rw [hc γ' (A c)]
      exact (congrArg (fun a : Σ n, Canon.Cell N n => map a.1 (κ a.1 a.2) 0) (hA c)).trans (hs c)
    · show h (γ _ (r (stdSimplex.vertex 0))) = h y
      rw [show r (stdSimplex.vertex 0) = 0 from rfl, Path.source]
    · refine ((hc γ ⟨c.1, (κ c.1).symm c.2⟩).trans (hs c)).symm ▸ ?_
      exact ⟨0, mem_ball_self one_pos, rfl⟩
  · obtain ⟨w, hw⟩ := sub_mem_range_of_eulerStructure_eq heq γ' (fun a => (s'.arc a).out_eq) γ hγ
    let g : C(N, M) := ⟨h, h.continuous⟩
    have hsum : ∀ {v : N} (δ : ∀ a : Σ n, Canon.Cell N n, Path v (Canon.cellCenter a.1 a.2)),
        intPush ℤ g 1 (∑ᶠ a, Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (δ a))) =
          signedCellSum fun c : Σ n, cell (univ : Set M) n => simplexChain
            (((δ ⟨c.1, (κ c.1).symm c.2⟩).map h.continuous).toContinuousMap.comp r) := fun δ => by
      rw [AddMonoidHom.map_finsum _ (Set.toFinite _), signedCellSum_eq_finsum]
      refine (finsum_eq_of_bijective (fun c : Σ n, cell (univ : Set M) n =>
        (⟨c.1, (κ c.1).symm c.2⟩ : Σ n, Canon.Cell N n))
        (Equiv.sigmaCongrRight fun n => (κ n).symm).bijective fun c => ?_).symm
      rw [map_zsmul]
      refine congrArg (((-1 : ℤ) ^ c.1) • ·) (Eq.trans ?_ (intPush_toChain ℤ g
        (Canon.Hurewicz.pathSimplex (δ ⟨c.1, (κ c.1).symm c.2⟩))).symm)
      rfl
    refine ⟨intPush ℤ g 2 w, (intPush_boundary ℤ g 1 w).symm.trans ?_⟩
    rw [hw, map_sub, hsum, hsum, hξ, hξ', signedCellSum_eq_finsum, signedCellSum_eq_finsum]
    refine congrArg₂ (· - ·) rfl (finsum_congr fun c => congrArg (((-1 : ℤ) ^ c.1) • ·) ?_)
    refine Eq.symm ((congrArg simplexChain (hpσ c)).trans ?_)
    exact congrArg (fun a : Σ n, Canon.Cell N n =>
      simplexChain (((γ' a).map h.continuous).toContinuousMap.comp r)) (hA c)

end Topology.CWComplex

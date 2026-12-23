/-
A value of the torsion of the other part of the library on a copy is a value of the torsion.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Reading
import Canon.Bridge.Proofs.CGP.Torsion.EulerBased
import Canon.Bridge.Proofs.CGP.Torsion.EulerCovering
import Canon.Bridge.Proofs.CGP.Torsion.EulerFamily
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation
import Canon.Bridge.Proofs.CGP.Torsion.EulerSign
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.EulerStructure.TorsionUnique
import Canon.Manifold3.RefinedTorsion

/-!
# The torsion read on a copy

For a cell copy, a value of Turaev's torsion of the other part of the library at a spider is a value of the
torsion of the Euler structure carried by the spider, for corresponding characters and homology
orientations.

## Main results

* `Topology.CWComplex.isEulerTorsion_of_isTuraevTorsion`: the comparison.
* `SmoothEulerStructure.IsCanonical.exists_torsion_reading`: the torsion of a smooth Euler
  structure read on a copy.
-/

open CategoryTheory AlgebraicTopology Set Metric

noncomputable section

universe u

namespace Topology.CWComplex

open Canon.BasedChainComplex

variable {N : Type} [TopologicalSpace N] [T2Space N] [CWComplex (univ : Set N)]
  [RelCWComplex.Finite (univ : Set N)] [ConnectedSpace N]
  {M : Type u} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {h : N ≃ₜ M} {κ : ∀ n, cell (univ : Set N) n ≃ cell (univ : Set M) n}

/-- **A value of the torsion of the other part of the library on a copy is a value of the torsion.** -/
theorem isEulerTorsion_of_isTuraevTorsion (hκ : IsCellCopy h κ) {x : N}
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+* ℂ)
    (φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup N x)) →+* ℂ)
    (hφ : ∀ g, φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) =
      φ' (MonoidAlgebra.of ℤ _ (Canon.copyHomologyEquiv h x g).toMul))
    (η : Canon.HomologyOrientation N) (ω : HomologyOrientation M)
    (hη : ∀ (m : ℕ) (k : ℕ → ℕ), (∀ i, m < i → k i = 0) →
      ∀ (hS : ∀ i, Module.Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i))
        (hN : ∑ i : Fin (m + 1), k i = Module.finrank ℝ (Canon.TotalRealHomology N))
        (b : Module.Basis (Fin (Module.finrank ℝ (Canon.TotalRealHomology N))) ℝ
          (Canon.TotalRealHomology N)),
        b.orientation = η →
        (∀ (i : Fin (m + 1)) (j : Fin (k i)), b (finCongr hN (finSigmaFinEquiv ⟨i, j⟩)) =
          DirectSum.of (fun n => (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
            (ModuleCat.of ℝ ℝ)).obj (TopCat.of N))) i ((homologyCopy ℝ h i).symm (hS i j))) →
        ω.IsPositive hS)
    (s : Canon.EulerSpider N x) (ξ : EulerChain M)
    (γ : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter a.1 a.2))
    (hγ : ∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a)
    (hξ : ξ.chain = signedCellSum fun c : Σ n, cell (univ : Set M) n => simplexChain
      (((γ ⟨c.1, (κ c.1).symm c.2⟩).map h.continuous).toContinuousMap.comp
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩))
    {t : ℂ} (ht : Canon.IsTuraevTorsion φ' s.eulerStructure η t) :
    IsEulerTorsion φ (EulerStructure.mk ξ) ω t := by
  obtain ⟨P, x₀, s', K, hs', hlift, hdisj⟩ := ht
  obtain ⟨E, _, _, p, q, hp, hq, hvadd⟩ := P.exists_copy h
  obtain ⟨c, hc, hd⟩ := exists_basis_twisted_copy K q hq hp.1 (Canon.copyHomologyEquiv h x) hvadd
    φ φ' hφ hκ
  let f := copyFamily K q hp.1.toMultiplicative.isCoveringMap hq hκ
  have hfam : IsEulerTorsion.IsFamilyOf f (EulerStructure.mk ξ) :=
    isFamilyOf_copyFamily K q _ hq hκ x₀ s' hlift s hs' ξ γ hγ hξ
  obtain ⟨cR, hcR, hdR⟩ := exists_basis_real_copy K hκ
  have hcR' : ∀ n j, cR n j =
      (((copySign κ K n (copyOrder κ K n j) : ℤˣ) : ℤ) : ℝ) •
        RelCWComplex.cellClass ℝ (id : M → M) (univ : Set M) n
          (p.comp (f.lift n (copyOrder κ K n j))) := fun n j => by
    rw [copySign_copyOrder]
    exact hcR n j _ fun v => f.apply_lift n _ v
  have hbound : ∀ n, K.complex.rank n ≠ 0 → n ∈ Finset.Iic K.complex.length := fun n hn =>
    Finset.mem_Iic.2 (not_lt.1 fun hlt => hn (K.complex.rank_eq_zero n hlt))
  have htor : f.IsTorsion hp.1.toMultiplicative φ (copySign κ K) (copyOrder κ K)
      (Torsion.acyclicTorsion _ c) := ⟨c, hc, rfl⟩
  refine ⟨E, inferInstance, inferInstance, p, hp, f, K.complex.rank, copyOrder κ K, copySign κ K,
    cR, ?_⟩
  rcases hdisj with ⟨hna, rfl⟩ | ⟨ha, hb, ⟨hN, b, hb', hbasis⟩, rfl⟩
  · obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, k, -, hS, -, -, -, -, -, -, hpos, -, -⟩, -⟩ :=
      IsEulerTorsion.existsUnique φ (EulerStructure.mk ξ) ω
    choose hR hhR using fun n =>
      RelCWComplex.exists_basis_isCellularRepresentative_id ℝ n (hS n)
    refine ⟨k, hR, hS, K.complex.length, _, hfam, htor, hcR', hhR, hpos, hbound, ?_⟩
    have h0 : Torsion.acyclicTorsion _ c = 0 :=
      dif_neg fun hC => hna ((Coordinates.acyclic_iff hd).1 hC)
    rw [h0, mul_zero]
  · let hR := fun n => (hb n).map (Coordinates.homologyEquiv hdR n)
    choose L hL using fun n =>
      RelCWComplex.exists_linearEquiv_isCellularRepresentative_id ℝ (X := M) n
    let hS := fun n => (hR n).map (L n)
    have hrep : ∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : M → M) n (hR n j) (hS n j) :=
      fun n j => (hL n _ _).2 (Module.Basis.map_apply _ _ _).symm
    have hzero : ∀ i, K.realComplex.length < i → K.realComplex.betti i = 0 := fun i hi => by
      have := K.realComplex.rank_eq i
      have := K.realComplex.rank_eq_zero i hi
      omega
    have hpos : ω.IsPositive hS := hη _ _ hzero hS hN b hb' fun i j => by
      obtain ⟨z, c₀, hz, hrepz, hbij⟩ := hbasis i j
      refine hbij.trans (congrArg (DirectSum.of _ (i : ℕ)) ?_)
      refine (LinearEquiv.eq_symm_apply _).2 ?_
      refine ((hL i _ _).1 ?_).symm
      refine Eq.mpr (congrArg (RelCWComplex.IsCellularRepresentative ℝ (id : M → M) (i : ℕ) · _)
        ((Module.Basis.map_apply _ _ _).trans (congrArg _ hz.symm))) ?_
      exact isCellularRepresentative_of_represents K hκ hcR hdR z c₀ hrepz
    refine ⟨K.realComplex.betti, hR, hS, K.complex.length, _, hfam, htor, hcR', hrep, hpos,
      hbound, ?_⟩
    have hsr : Torsion.signRefinedTorsion K.complex.length _ cR hR =
        K.realComplex.signRefinedTorsion hb := by
      rw [Torsion.signRefinedTorsion, if_pos K.complex.rank_eq_zero]
      refine congrArg (_ * ·) ((Coordinates.torsion_map hdR hb)) |>.trans ?_
      rfl
    rw [hsr, SignType.intCast_cast]
    exact congrArg (_ * ·) (Coordinates.acyclicTorsion_eq hd ha).symm

end Topology.CWComplex

open scoped Manifold ContDiff
open Topology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
  {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : RelCWComplex.Finite (univ : Set M)] {e' : Topology.CWComplex.EulerStructure M}
  {σ : SmoothEulerStructure (𝓡 3) M}

omit [CompactSpace M] in
/-- **The torsion of a smooth Euler structure is read on a copy.** -/
theorem SmoothEulerStructure.IsCanonical.exists_torsion_reading
    (h : SmoothEulerStructure.IsCanonical (𝓡 3) T e' σ) (o : Manifold.Orientation (𝓡 3) M)
    (ωM : AlgebraicTopology.HomologyOrientation M)
    (hωM : Manifold.IsCanonicalHomologyOrientation o ωM)
    (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
    (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving X.orientation o.toOther e)
    (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
    (hσ : SmoothEulerStructure.mk u hu = σ)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (c : Canon.singularHomology 1 X.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hc : ∀ γ : C(Circle, X.carrier), c (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w)
    (x : X.carrier) :
    ∃ (_ : CWComplex (univ : Set X.carrier)) (_ : RelCWComplex.Finite (univ : Set X.carrier))
      (K : Canon.SmoothTriangulation 3 X.carrier) (E : Canon.EulerStructure X.carrier)
      (η : Canon.HomologyOrientation X.carrier),
      K.Corresponds E (pullField e u hu) ∧
      Canon.IsCanonicalHomologyOrientation X.orientation η ∧
      ∀ t : ℂ, Topology.CWComplex.IsEulerTorsion
          (MonoidAlgebra.lift ℤ ℂ _
            ((Units.coeHom ℂ).comp (CGP.classCharacter w))).toRingHom e' ωM t ↔
        Canon.IsTuraevTorsion (Canon.phaseCharacter (c.comp (Canon.hurewiczHom x))) E η t := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨η, hη, hpos⟩ := hωM.exists_isCanonical_copy e he
  refine h.exists_reading_of_imp e u hu hσ X.orientation c x _ ωM ?_
  intro x₀ s ξ γ hγ hξ
  refine ⟨η, hη, fun t ht => ?_⟩
  let := (T.copy e.toHomeomorph).cwComplex
  have := (T.copy e.toHomeomorph).finite_cwComplex
  let := T.cwComplex
  have := T.finite_cwComplex
  exact Topology.CWComplex.isEulerTorsion_of_isTuraevTorsion (h := e.toHomeomorph)
    (κ := fun n =>
      ((Equiv.ulift : ULift.{u} (T.Simplex n) ≃ T.Simplex n).trans Equiv.ulift.symm).symm)
    (fun n i v => by
      obtain ⟨y, hy, -⟩ := TriangulationB.Simplex.exists_ballMap_eq
        (ULift.down i : (T.copy e.toHomeomorph).Simplex n) v
      show e.toHomeomorph (TriangulationB.Simplex.cellFun
          (ULift.down i : (T.copy e.toHomeomorph).Simplex n) v.1) =
        TriangulationB.Simplex.cellFun (ULift.down i : T.Simplex n) v.1
      rw [TriangulationB.Simplex.cellFun_coe, TriangulationB.Simplex.cellFun_coe, ← hy,
        TriangulationB.Simplex.ballMap_toClosedBall, TriangulationB.Simplex.ballMap_toClosedBall]
      exact e.toHomeomorph.apply_symm_apply _) _ _
    (fun g => (MonoidAlgebra.lift_of _ _).trans
      (Canon.classCharacter_eq_phaseCharacter e.toHomeomorph x₀ w c hc g)) η ωM hpos s ξ γ hγ hξ ht

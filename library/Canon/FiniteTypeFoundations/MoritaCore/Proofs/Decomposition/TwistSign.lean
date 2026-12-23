import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistCoreClass
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Surface.BoundaryDuality
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Manifold.HomologyIntersectionForm

/-!
# The sign of the frame of a separating band

Let a band of a surface with one boundary circle, oriented angle first, have a height which is at
most `0` on the boundary.  In a frame in which the boundary is the relator let the intersection
number of the two loops of a handle be `k`.  Then `k` times the class of the boundary is that of
the core in the part below the core: the sign of `exists_separating_frame` is `k`.

## Main results

* `FiniteTypeFoundations.BandTwist.sign_eq_intersection`: this equality of signs.
-/

open Set Topology Function CategoryTheory AlgebraicTopology Surface FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

/-- The simplex of the image of a circle. -/
theorem singularSimplexMap_circleLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (γ : C(Circle, X)) :
    singularSimplexMap 1 f (Hurewicz.pathSimplex (circleLoop γ)) =
      Hurewicz.pathSimplex (circleLoop (f.comp γ)) :=
  rfl

/-- The push of the chain of a circle. -/
theorem singularChainPush_circleLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (γ : C(Circle, X)) :
    singularChainPush 1 f (Finsupp.single (Hurewicz.pathSimplex (circleLoop γ)) 1) =
      Finsupp.single (Hurewicz.pathSimplex (circleLoop (f.comp γ))) 1 := by
  rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    singularSimplexMap_circleLoop]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}

/-- A multiple of a relative two-cycle which is the fundamental class gives a multiple of its
boundary which is the class of the core. -/
theorem exists_zsmul_boundary_eq_core (hb : IsHeight b h)
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0) {μ μ' : singularChain S 2}
    (hμB : singularChainBoundary S 2 μ ∈ singularChainsIn S ((𝓡∂ 2).boundary S) 1)
    (hrel : HomologousRel ((𝓡∂ 2).boundary S) μ' μ) {α : singularChain {x | h x ≤ 1 / 6} 2}
    (hα : singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
        (singularChainBoundary _ 2 α) =
      singularChainBoundary S 2 μ' -
        singularChainPush 1 ((⟨Subtype.val, continuous_subtype_val⟩ :
          C({x | h x ≤ 1 / 6}, S)).comp (lowerCore hb)) circleChain)
    {j : ℤ} {w : singularChain S 2}
    (hw : singularChainBoundary S 2 w ∈ singularChainsIn S ((𝓡∂ 2).boundary S) 1)
    (hj : relChainClass ((𝓡∂ 2).boundary S) 2 μ = j • relChainClass ((𝓡∂ 2).boundary S) 2 w) :
    ∃ z : singularChain {x | h x ≤ 1 / 6} 1, singularChainBoundary _ 1 z = 0 ∧
      singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ z =
        singularChainBoundary S 2 w ∧
      cycleClass ℤ (singularChainComplexB ℤ {x | h x ≤ 1 / 6}) 1
          ((singularChainLinearEquivFinsupp ℤ _ 1).symm (j • z)) =
        Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (lowerCore hb 1)
          (Additive.ofMul (circleClass (lowerCore hb))) := by
  classical
  let B := (𝓡∂ 2).boundary S
  have hBA : B ⊆ {x | h x ≤ 1 / 6} := fun x hx => (hbd x hx).trans (by norm_num)
  let valA : C({x | h x ≤ 1 / 6}, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hjw : singularChainBoundary S 2 (j • w) ∈ singularChainsIn S B 1 := by
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ hw
  have hcls : relChainClass B 2 μ = relChainClass B 2 (j • w) :=
    hj.trans (@relChainClass_zsmul S _ B 2 w hw j).symm
  obtain ⟨v, hv⟩ := (cycleClass_eq_cycleClass_iff ℤ 2 _ _
    (@isCycle_toRelativeChain S _ B 2 μ hμB) (@isCycle_toRelativeChain S _ B 2 (j • w) hjw)).1 hcls
  obtain ⟨v, rfl⟩ := toRelativeChain_surjective B 3 v
  rw [← toRelativeChain_singularChainBoundary, ← map_sub, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hv
  obtain ⟨w', u', hu', hw'⟩ := hrel
  -- the difference of the boundaries bounds in the boundary
  let u : singularChain S 2 := -(singularChainBoundary S 3 v - (μ - j • w)) - u'
  have hu : u ∈ singularChainsIn S B 2 :=
    Submodule.sub_mem _ (Submodule.neg_mem _ hv) hu'
  have hμ' : singularChainBoundary S 2 μ' =
      j • singularChainBoundary S 2 w + singularChainBoundary S 2 u := by
    have e1 := congrArg (singularChainBoundary S 2) hw'
    rw [singularChainBoundary_singularChainBoundary_succ, map_sub, map_sub] at e1
    have e3 : singularChainBoundary S 2 (singularChainBoundary S 3 v) = 0 :=
      singularChainBoundary_singularChainBoundary_succ 2 v
    have e4 : singularChainBoundary S 2 μ' =
        singularChainBoundary S 2 μ - singularChainBoundary S 2 u' := by
      rw [← sub_eq_zero, show singularChainBoundary S 2 μ' -
          (singularChainBoundary S 2 μ - singularChainBoundary S 2 u') =
        -(singularChainBoundary S 2 μ - singularChainBoundary S 2 μ' -
          singularChainBoundary S 2 u') by abel, ← e1, neg_zero]
    simp only [u, map_sub, map_neg, map_zsmul, e3, e4]
    abel
  obtain ⟨z, hz⟩ : ∃ z, singularChainPush 1 valA z = singularChainBoundary S 2 w :=
    singularChainsIn_mono hBA 1 hw
  obtain ⟨uA, huA⟩ : ∃ uA, singularChainPush 2 valA uA = u := singularChainsIn_mono hBA 2 hu
  have hz0 : singularChainBoundary _ 1 z = 0 := by
    refine singularChainPush_injective 0 (f := valA) Subtype.val_injective ?_
    rw [map_zero]
    refine (singularChainBoundary_singularChainPush 1 valA z).symm.trans ?_
    rw [hz]
    exact singularChainBoundary_singularChainBoundary_succ 1 w
  have hα' : singularChainBoundary _ 2 α = j • z + singularChainBoundary _ 2 uA -
      singularChainPush 1 (lowerCore hb) circleChain := by
    refine singularChainPush_injective 1 (f := valA) Subtype.val_injective ?_
    rw [map_sub, map_add, map_zsmul, hz, ← singularChainPush_comp,
      show singularChainPush 1 valA (singularChainBoundary _ 2 uA) =
        singularChainBoundary S 2 u from
          ((singularChainBoundary_singularChainPush 2 valA uA).symm.trans (by rw [huA])), ← hμ']
    exact hα
  refine ⟨z, hz0, hz, ?_⟩
  obtain ⟨hC, hCc⟩ := Hurewicz.cycleClass_single_pathSimplex (circleLoop (lowerCore hb))
  have hcore : singularChainPush 1 (lowerCore hb) circleChain =
      Finsupp.single (Hurewicz.pathSimplex (circleLoop (lowerCore hb))) 1 := by
    rw [circleChain, singularChainPush_circleLoop, ContinuousMap.comp_id]
  refine Eq.trans ?_ hCc
  refine (cycleClass_symm_eq_iff _ _ (by rw [map_zsmul, hz0, smul_zero]) hC).2 ⟨α - uA, ?_⟩
  rw [map_sub, hα', hcore]
  abel

/-- **The sign of a separating frame is the intersection number of a handle.** -/
theorem sign_eq_intersection (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} (hS : IsOfType S g 1 0)
    (hb : IsHeight b h) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hpres : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b)
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0) [PathConnectedSpace {x | h x ≤ 1 / 6}]
    (δA : C(Circle, {x | h x ≤ 1 / 6})) (hδi : Injective δA)
    (hrange : range (fun z => (δA z : S)) = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (δA 1 : S) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (circleClass ((⟨Subtype.val, continuous_subtype_val⟩ :
        C({x | h x ≤ 1 / 6}, S)).comp δA)) = surfaceRelator g)
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (i : Fin g) {k : ℤ}
    (hk : Q (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (δA 1 : S)
          (Additive.ofMul (E.symm (FreeGroup.of (Sum.inl i)))))
        (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (δA 1 : S)
          (Additive.ofMul (E.symm (FreeGroup.of (Sum.inr i))))) = k)
    (ς : ℤˣ) (P : Path (lowerCore hb 1) (δA 1))
    (hς : ∀ (H : Type) [CommGroup H] (χ : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1) →* H),
      χ (circleClass δA) =
        χ (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) ^ (ς : ℤ))
    (hχ : ∃ χ : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1) →* Multiplicative ℤ,
      χ (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb))) =
        Multiplicative.ofAdd 1) :
    (ς : ℤ) = k := by
  classical
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  let valA : C({x | h x ≤ 1 / 6}, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let γ : C(Circle, S) := valA.comp δA
  have hγr : range γ = (𝓡∂ 2).boundary S := hrange
  have hγi : Injective γ := Subtype.val_injective.comp hδi
  have hbdry : TopManifold.boundary 2 S = (𝓡∂ 2).boundary S :=
    TopManifold.boundary_eq_modelBoundary
  have h2 : Subsingleton ((singularChainComplexB ℤ S).homology 2) := by
    obtain ⟨Φ, hΦ, h0⟩ : (δA 1 : S) ∈ TopManifold.boundary 2 S := by
      rw [hbdry, ← hγr]
      exact mem_range_self 1
    refine (subsingleton_homology_univ_iff 2).1 (subsingleton_homology_univ_of_boundary_point ℤ
      (TopManifold.exists_halfSpace_embedding hS.isTopologicalManifold) ?_)
    exact ⟨Φ.source, fun z => Φ z, ⟨(δA 1 : S), hΦ⟩, Φ.open_source, Φ.isOpenEmbedding_restrict,
      h0⟩
  have := Manifold.secondCountableTopology_of_halfSpace (M := S) 2
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 0) o
  obtain ⟨μ', hrel, α, hα⟩ := exists_core_homologous_boundary o hb hsm hpres hbd hμ
  obtain ⟨χ, hχ1⟩ := hχ
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  -- a class whose multiple is that of the core
  have hmul : ∀ (j : ℤ) (p : FundamentalGroup {x | h x ≤ 1 / 6} (δA 1)),
      j • Hurewicz.loopClass ψ (δA 1) (Additive.ofMul p) =
        Hurewicz.loopClass ψ (lowerCore hb 1) (Additive.ofMul (circleClass (lowerCore hb))) →
      Multiplicative.toAdd (χ p) * j = 1 := fun j p hp => by
    have h1 : Hurewicz.loopClass ψ (δA 1) (Additive.ofMul (p ^ j)) = Hurewicz.loopClass ψ (δA 1)
        (Additive.ofMul (fundamentalGroupMulEquivOfPath P (circleClass (lowerCore hb)))) := by
      rw [ofMul_zpow, map_zsmul, hp]
      exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath ψ P
        (Additive.ofMul (circleClass (lowerCore hb)))).symm
    have h2 := congrArg (Abelianization.lift χ) ((Hurewicz.loopClass_eq_iff ψ _ _ _).1 h1)
    rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of, hχ1, map_zpow] at h2
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h3
    linarith
  have hclass : ∀ (j : ℤ) (z : singularChain {x | h x ≤ 1 / 6} 1),
      singularChainBoundary _ 1 z = 0 →
      cycleClass ℤ (singularChainComplexB ℤ {x | h x ≤ 1 / 6}) 1
          ((singularChainLinearEquivFinsupp ℤ _ 1).symm (j • z)) =
        j • cycleClass ℤ (singularChainComplexB ℤ {x | h x ≤ 1 / 6}) 1
          ((singularChainLinearEquivFinsupp ℤ _ 1).symm z) := fun j z hz => by
    rw [map_zsmul]
    exact (cycleClass_zsmul _ 1 j _ (isCycle_singularChainLinearEquivFinsupp_symm z hz)).2
  have hgen : ∀ (j : ℤ) (w : singularChain S 2),
      singularChainBoundary S 2 w ∈ singularChainsIn S (range γ) 1 →
      relChainClass (range γ) 2 μ = j • relChainClass (range γ) 2 w → j * j = 1 := by
    rw [hγr]
    intro j w hw hj
    obtain ⟨z, hz0, -, hz⟩ := exists_zsmul_boundary_eq_core hb hbd hμ.2.1 hrel hα hw hj
    rw [hclass j z hz0] at hz
    obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective (ψ := ψ) (δA 1)
      (cycleClass ℤ (singularChainComplexB ℤ {x | h x ≤ 1 / 6}) 1
        ((singularChainLinearEquivFinsupp ℤ _ 1).symm z))
    obtain ⟨q, rfl⟩ := Additive.ofMul.surjective p
    rw [← hp] at hz
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' (hmul j q hz) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp [h2]
  obtain ⟨k', A, hk', ⟨w, hw, hwk⟩, hA⟩ :=
    exists_dual_cocycles γ hγi (rfl : γ 1 = (δA 1 : S)) h2 E hE (μ := μ) (hγr ▸ hμ.2.1) hgen
  -- the intersection number
  have hkk : k = k' := by
    have hmem : ∀ v, A v ∈ relativeCocycles ℤ S ℤ ((𝓡∂ 2).boundary S) 1 := fun v =>
      hγr ▸ (hA v).1
    have hcap : ∀ x : Fin g ⊕ Fin g,
        Manifold.IsHomologyIntersectionForm.IsCapClass (p := 1) (q := 1) μ (A (Pi.single x 1))
          (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (δA 1 : S)
            (Additive.ofMul (E.symm (FreeGroup.of x)))) := fun x => by
      refine (Manifold.IsHomologyIntersectionForm.isCapClass_iff (hmem _) hμ.2.1).2
        ((hA _).2.1.trans ?_).symm
      rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne]) (by simp)]
      simp only [Pi.single_eq_same, one_smul]
      rfl
    have hv := (hQ.2 μ ⟨_, hmem _⟩ ⟨_, hmem _⟩ _ _ hμ (hcap (Sum.inl i)) (hcap (Sum.inr i))).trans
      ((hA _).2.2 _)
    rw [hk] at hv
    rw [hv]
    simp [symplecticSum, Pi.single_apply]
  -- the class of the boundary
  rw [hγr] at hwk
  have hwB : singularChainBoundary S 2 w ∈ singularChainsIn S ((𝓡∂ 2).boundary S) 1 := by
    rw [hw, ← hγr]
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
    exact mem_range_self _
  obtain ⟨z, hz0, hzv, hz⟩ := exists_zsmul_boundary_eq_core hb hbd hμ.2.1 hrel hα hwB hwk
  have hzeq : z = Finsupp.single (Hurewicz.pathSimplex (circleLoop δA)) 1 := by
    refine singularChainPush_injective 1 (f := valA) Subtype.val_injective ?_
    rw [singularChainPush_circleLoop]
    exact hzv.trans hw
  obtain ⟨hD, hDc⟩ := Hurewicz.cycleClass_single_pathSimplex (circleLoop δA)
  rw [hclass k' z hz0, hzeq, hDc] at hz
  have h1 := hmul k' (circleClass δA) hz
  rw [hς _ χ, hχ1, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rw [hkk, e1, e2]

end FiniteTypeFoundations.BandTwist

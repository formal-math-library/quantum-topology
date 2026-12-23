/-
Components of an injective surface that are parallel into a boundary torus.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.InsideSteps
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Manifold3.BoundaryParallel
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Mathlib.Analysis.Convex.Contractible

/-!
# Boundary parallel components are annuli

A component of a π₁-injective surface that meets a boundary torus and is parallel into the
boundary has an abelian group, so if the group is not trivial it is an annulus and the trace of
the component on the torus is its two ends.  A circle in an end generates the group.

## Main results

* `CyclicSurgery.Compress.exists_annulus_of_isBoundaryParallel`
* `CyclicSurgery.Compress.zpowers_and_eq_or_eq_inv_of_ends`
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace CyclicSurgery.Compress

/-- Two circles in levels of a product of the circle and an interval generate its group, and give
the same element up to sign. -/
theorem zpowers_and_eq_or_eq_inv_of_ends {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Circle × I)
    {x : X} {z z' : FundamentalGroup X x} {γ γ' : C(Circle, X)} (hz : RepresentsLoop z γ)
    (hz' : RepresentsLoop z' γ') (hγ : Injective γ) (hγ' : Injective γ') {t t' : I}
    (ht : ∀ u, (e (γ u)).2 = t) (ht' : ∀ u, (e (γ' u)).2 = t') :
    Subgroup.zpowers z = ⊤ ∧ (z' = z ∨ z' = z⁻¹) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  let φ := homeoCircleProdEquiv e x
  have key : ∀ {z : FundamentalGroup X x} {γ : C(Circle, X)}, RepresentsLoop z γ → Injective γ →
      ∀ {t : I}, (∀ u, (e (γ u)).2 = t) → φ z = .ofAdd 1 ∨ φ z = .ofAdd (-1) := by
    intro z γ hz hγ t ht
    rw [show φ z = _ from hz.homeoCircleProdEquiv_eq e]
    exact (Circle.degree_eq_one_or_neg_one_of_injective _ fun u v huv =>
      hγ (e.injective (Prod.ext huv ((ht u).trans (ht v).symm)))).imp (congrArg _) (congrArg _)
  have h1 := key hz hγ ht
  have h2 := key hz' hγ' ht'
  refine ⟨eq_top_iff.2 fun g _ => Subgroup.mem_zpowers_iff.2 ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Multiplicative.ofAdd.surjective (φ g)
    rcases h1 with h1 | h1
    · exact ⟨n, φ.injective (by rw [map_zpow, h1, ← hn]; simp [← ofAdd_zsmul])⟩
    · exact ⟨-n, φ.injective (by rw [map_zpow, h1, ← hn]; simp [← ofAdd_zsmul])⟩
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (φ.injective (h2.trans h1.symm))
    · exact Or.inr (φ.injective (by rw [map_inv, h1, h2]; rfl))
    · exact Or.inr (φ.injective (by rw [map_inv, h1, h2]; rfl))
    · exact Or.inl (φ.injective (h2.trans h1.symm))

/-- The boundary of a compact annulus is its two ends. -/
theorem mem_boundary_circle_prod_iff (p : Circle × I) :
    p ∈ TopManifold.boundary 2 (Circle × I) ↔ p.2 = 0 ∨ p.2 = 1 := by
  refine (TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1) (TopManifold.exists_chart_circle p.1)
    ⟨chartAt (EuclideanHalfSpace 1) p.2, mem_chart_source _ _⟩).trans ?_
  rw [TopManifold.boundary_unitInterval, mem_insert_iff, mem_singleton_iff]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **A boundary parallel component of an injective surface is an annulus.** -/
theorem exists_annulus_of_isBoundaryParallel {T : Set M} (hT : Canon.IsSmoothTwoSidedSurface T)
    (hinj : Canon.IsPi1Injective T) (hor : Canon.IsOrientableManifold 3 M)
    {τ : C(Circle × Circle, M)} (hτ : IsEmbedding τ) (hbd : range τ = (𝓡∂ 3).boundary M) {a : M}
    (ha : a ∈ T) (hab : a ∈ range τ)
    (hpar : Manifold3.IsBoundaryParallel (connectedComponentIn T a))
    {u : connectedComponentIn T a} [Nontrivial (FundamentalGroup (connectedComponentIn T a) u)] :
    ∃ e : connectedComponentIn T a ≃ₜ Circle × I,
      ∀ d : connectedComponentIn T a, (d : M) ∈ range τ ↔ (e d).2 = 0 ∨ (e d).2 = 1 := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hT' : Canon.IsSmoothTwoSidedSurface T := hT
  have hC := hT'.component a
  have : CompactSpace (connectedComponentIn T a) := isCompact_iff_compactSpace.1 hC.1.isCompact
  have : ConnectedSpace (connectedComponentIn T a) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 ha)
  have hCm := hC.isTopologicalManifoldWithBoundary
  have hmem : ∀ d : connectedComponentIn T a,
      d ∈ Canon.manifoldBoundary 2 (connectedComponentIn T a) ↔ (d : M) ∈ range τ := fun d => by
    rw [hC.mem_boundary_iff, Canon.manifoldBoundary_eq_boundary, hbd]
  obtain ⟨c, hc, -⟩ := Manifold3.CyclicSurgery.exists_componentCollar hT' a
  have horC : Canon.IsOrientableManifold 2 (connectedComponentIn T a) :=
    Canon.isOrientableManifold_two_of_prod_real hCm (hor.of_isOpenEmbedding hc)
  -- the group is abelian: the component is deformed into the torus
  obtain ⟨h, hh, h0, h1, -⟩ := hpar
  have hend : ∀ d : (connectedComponentIn T a), h (d, 1) ∈ range τ := fun d => by
    rw [hbd, ← TopManifold.boundary_eq_modelBoundary]
    exact h1 d
  let g' : C(connectedComponentIn T a, Circle × Circle) :=
    ⟨fun d => hτ.toHomeomorph.symm ⟨h (d, 1), hend d⟩,
    hτ.toHomeomorph.symm.continuous.comp
      ((hh.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩
  let ι : C(connectedComponentIn T a, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let H : ι.Homotopy (τ.comp g') :=
    { toFun := fun p => h (p.2, p.1)
      continuous_toFun := hh.continuous.comp continuous_swap
      map_zero_left := h0
      map_one_left := fun d =>
        (congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨h (d, 1), hend d⟩)).symm }
  have hmap : ∀ p, FundamentalGroup.map (τ.comp g') u p =
      FundamentalGroup.map τ (g' u) (FundamentalGroup.map g' u p) := fun p => by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  have hcomm : ∀ p q : FundamentalGroup (connectedComponentIn T a) u, p * q = q * p := fun p q => by
    refine hinj.connectedComponentIn a u
      ((fundamentalGroupMulEquivOfPath (H.evalAt u)).injective ?_)
    rw [← map_eq_mulEquivOfPath_evalAt H, ← map_eq_mulEquivOfPath_evalAt H, hmap, hmap,
      map_mul (FundamentalGroup.map g' u), map_mul (FundamentalGroup.map g' u)]
    refine congrArg _ ((torusEquiv (g' u).1 (g' u).2).injective ?_)
    rw [map_mul, map_mul, mul_comm]
  obtain ⟨φ⟩ := horC.nonempty_homeomorph_annulus_of_commute
    ⟨⟨a, mem_connectedComponentIn ha⟩, (hmem _).2 hab⟩ hcomm
  refine ⟨φ.symm, fun d => ?_⟩
  rw [← hmem, ← TopManifold.boundary_eq_other_of_other hCm, ← mem_boundary_circle_prod_iff]
  conv_lhs => rw [← TopManifold.preimage_boundary φ.symm]
  rfl

end CyclicSurgery.Compress

end

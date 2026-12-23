/-
The cap product with the turns across the parts of a surface with a collar.
-/
import Canon.Lemmas.AlgebraicTopology.CapEdge
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Pieces
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.RealDual
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.RelativeCollapse
import Canon.Lemmas.Checks.Manifold3.TurnClass
import Canon.Lemmas.FurtherTheorems.DualSurface.Submanifold

/-!
# The parts of a surface with a collar

A compact orientable surface with a two-sided collar in a compact oriented 3-manifold is cut into
its components.  Across each component passes a map to the circle, and the cap product of a
fundamental cycle of the manifold with the turns of this map is the component or its opposite.  So
the surface with any signs on its components is dual to the product of the maps, with the powers `1`
and `-1` that belong to the signs.

## Main results

* `Checks.HomologicalDual.nonempty_parts`: the components.
* `Checks.HomologicalDual.Parts.isIntegralLefschetzDual`: duality.
* `Checks.HomologicalDual.Parts.exists_isPassage`: the collar that belongs to the signs.
-/

open AlgebraicTopology Set Topology TopManifold Manifold3 Checks.DualSurface Checks.SurfaceDuality
open SpinorCocycle
open scoped Manifold ContDiff

noncomputable section

namespace Checks.HomologicalDual

section Winding

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {κ : Type*} [Fintype κ]

/-- The class in `Hom(π₁(X), ℤ)` of a map to the circle. -/
def windingHom (f : C(X, Circle)) (x₀ : X) : FundamentalGroup X x₀ →* Multiplicative ℤ :=
  (Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀)

/-- The turns of a product of powers of maps to the circle along a loop. -/
theorem sum_factorCochain_ofPath (f : κ → C(X, Circle)) (e : κ → ℤ) {x₀ : X} (γ : Path x₀ x₀) :
    (∑ j, e j • factorCochain (fun y => (f j y : ℂ))) (SingularSimplex.ofPath γ) =
      (windingHom (∏ j, f j ^ e j) x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  have h1 := singularCohomologyOneEquivHom_turnClass (∏ j, f j ^ e j) x₀
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [turnClass_prod, map_sum, AddMonoidHom.finsetSum_apply] at h1
  refine Eq.trans ?_ h1
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [turnClass_zpow, map_zsmul]
  rfl

end Winding

section Sums

variable {X : Type} [TopologicalSpace X] {κ : Type*} [Fintype κ]

/-- Sums of homologous chains are homologous. -/
theorem homologousRel_sum {A : Set X} {n : ℕ} {a b : κ → singularChain X n}
    (h : ∀ j, HomologousRel A (a j) (b j)) : HomologousRel A (∑ j, a j) (∑ j, b j) := by
  choose w u hu hw using h
  exact ⟨∑ j, w j, ∑ j, u j, sum_mem fun j _ => hu j, by
    simp only [map_sum, hw, Finset.sum_sub_distrib]⟩

/-- The cap product is linear in the cochain. -/
theorem frontCapChain_sum (q p n : ℕ) (α : κ → singularCochain X ℤ q) (e : κ → ℤ)
    (μ : singularChain X n) :
    frontCapChain q p n (∑ j, e j • α j) μ = ∑ j, e j • frontCapChain q p n (α j) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, smul_add, Finset.sum_add_distrib]
  | single s k =>
    simp only [frontCapChain, Finsupp.linearCombination_single, Finset.sum_apply, Pi.smul_apply,
      Finsupp.smul_single, smul_eq_mul]
    refine (congrArg _ ?_).trans (map_sum (Finsupp.singleAddHom _) _ _)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Sums

variable {N : Type} [TopologicalSpace N] {S V : Set N} {c : ↥S × ℝ → N} {μ : singularChain N 3}
  {z : singularChain S 2}

/-- A surface with a collar is cut into parts, with a map to the circle that passes once across each
part and a chain of each part.  The chain of a part is, up to sign and relative to `V`, the cap
product of `μ` with the turns across the part, and the sum of the chains is `z`. -/
structure Parts (V : Set N) (c : ↥S × ℝ → N) (μ : singularChain N 3) (z : singularChain S 2) where
  /-- The number of parts. -/
  n : ℕ
  /-- The parts. -/
  part : Fin n → Set ↥S
  /-- The parts are open and closed. -/
  isClopen : ∀ j, IsClopen (part j)
  /-- The parts are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (part i) (part j)
  /-- The parts cover the surface. -/
  cover : ⋃ j, part j = univ
  /-- The maps to the circle. -/
  pass : Fin n → C(N, Circle)
  /-- Each map passes once across its part. -/
  isPassage : ∀ j, IsPassage c (part j) (pass j)
  /-- The chains of the parts. -/
  chain : Fin n → singularChain S 2
  /-- The chain of a part lies in the part. -/
  chain_mem : ∀ j, chain j ∈ singularChainsIn S (part j) 2
  /-- The boundary of the chain of a part lies in the boundary of the surface. -/
  boundary_mem : ∀ j, singularChainBoundary S 2 (chain j) ∈ singularChainsIn S (boundary 2 ↥S) 1
  /-- The sum of the chains. -/
  sum_chain : ∑ j, chain j = z
  /-- The signs. -/
  sign : Fin n → ℤˣ
  /-- The cap product with the turns across a part is the chain of the part, up to sign. -/
  homologousRel : ∀ j, HomologousRel V
    ((sign j : ℤ) • singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (chain j))
    (capChain 2 1 3 (factorCochain fun y => (pass j y : ℂ)) μ)

/-- The collar can be turned over along some of the parts. -/
theorem Parts.exists_isPassage (P : Parts V c μ z) (hc : IsTwoSidedCollar c) (d : Fin P.n → ℤˣ) :
    ∃ c' : ↥S × ℝ → N, IsTwoSidedCollar c' ∧ range c' ⊆ range c ∧
      IsPassage c' univ (∏ j, P.pass j ^ (d j : ℤ)) := by
  choose j hj using fun s : ↥S => mem_iUnion.1 (P.cover.superset (mem_univ s))
  have hjC : ∀ i, ∀ s ∈ P.part i, j s = i := fun i s hs => by
    by_contra hne
    exact (P.disjoint hne).le_bot ⟨hj s, hs⟩
  have hε : Continuous fun s => ((d (j s) : ℤ) : ℝ) := continuous_iff_continuousAt.2 fun s =>
    continuousAt_const.congr (f := fun _ => ((d (j s) : ℤ) : ℝ)) <| by
      filter_upwards [(P.isClopen (j s)).isOpen.mem_nhds (hj s)] with t ht
      rw [hjC _ t ht]
  have hc' := isTwoSidedCollar_mul hc hε fun s => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  exact ⟨_, hc', range_subset_iff.2 fun _ => mem_range_self _, IsPassage.prod (fun i => (P.isPassage i).zpow
    (ε := fun s => ((d (j s) : ℤ) : ℝ)) (e := d i) fun s hs => by rw [hjC i s hs])
      hc' P.disjoint P.cover⟩

/-- The chains of the parts can be given other signs. -/
theorem Parts.span_relChainClass (P : Parts V c μ z) (d : Fin P.n → ℤˣ) {s : ↥S}
    (hs : s ∉ boundary 2 ↥S) (h : Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤) :
    Submodule.span ℤ {relChainClass {s}ᶜ 2 (∑ j, (d j : ℤ) • P.chain j)} = ⊤ := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (P.cover.superset (mem_univ s))
  have hb := singularChainsIn_mono (subset_compl_singleton_iff.2 hs) 1 (P.boundary_mem i)
  have hb' : singularChainBoundary S 2 ((d i : ℤ) • P.chain i) ∈ singularChainsIn S {s}ᶜ 1 := by
    rw [map_zsmul]
    exact zsmul_mem hb _
  rw [← P.sum_chain, relChainClass_sum_eq (n := 2) P.disjoint P.chain_mem hi hb] at h
  rw [relChainClass_sum_eq (n := 2) (w := fun j => (d j : ℤ) • P.chain j) P.disjoint
    (fun j => zsmul_mem (P.chain_mem j) _) hi hb', relChainClass_zsmul (n := 2) hb]
  rcases Int.units_eq_one_or (d i) with h1 | h1
  · rwa [h1, Units.val_one, one_zsmul]
  · rwa [h1, Units.val_neg, Units.val_one, neg_one_zsmul, ← Set.neg_singleton, Submodule.span_neg]

variable [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
  [CompactSpace N] {o : Manifold.Orientation (𝓡∂ 3) N}

/-- A compact orientable surface with a collar is cut into its components. -/
theorem nonempty_parts {k : ℕ} (hk : Surface.HasChiMinus S k) (hc : IsTwoSidedCollar c)
    (hμ : Manifold.IsFundamentalCycle o μ)
    (hV : V ⊆ (𝓡∂ 3).boundary N) (hVc : IsClosed ((𝓡∂ 3).boundary N \ V))
    (hcV : ∀ p, c p ∈ (𝓡∂ 3).boundary N → c p ∈ V)
    (hμV : singularChainBoundary N 3 μ ∈ singularChainsIn N V 2 ⊔ singularChainsIn N Sᶜ 2)
    (hz : singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 ↥S) 1)
    (hgen : ∀ s ∈ (boundary 2 ↥S)ᶜ, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤) :
    Nonempty (Parts V c μ z) := by
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 hk.compactSpace
  have hS := FurtherTheorems.DualSurface.exists_halfPlane_chart hk
  obtain ⟨n, C, g, b, hopen, hdisj, hcover, htype, -⟩ := hk
  have hC : ∀ j, IsClopen (C j) := fun j => by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_), hopen j⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.superset (mem_univ y))
    filter_upwards [(hopen i).mem_nhds hi] with x hx hxj
    exact (hdisj fun h : i = j => hy (h ▸ hi)).le_bot ⟨hx, hxj⟩
  obtain ⟨w, hw, hwb, hsum⟩ := exists_sum_of_isOpen_cover (n := 2) hopen hdisj hcover hz
  choose f hf using fun j => exists_isPassage hSc hc (hC j)
  have he : ∀ j, ∃ e : ℤˣ, HomologousRel V
      ((e : ℤ) • singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (w j))
      (capChain 2 1 3 (factorCochain fun y => (f j y : ℂ)) μ) := fun j => by
    have h2 : ∀ s ∈ C j \ boundary 2 ↥S, Submodule.span ℤ {relChainClass {s}ᶜ 2 (w j)} = ⊤ := by
      intro s hs
      rw [← relChainClass_sum_eq (n := 2) hdisj hw hs.1 (singularChainsIn_mono
        (subset_compl_singleton_iff.2 hs.2) 1 (hwb j)), hsum]
      exact hgen s hs.2
    exact exists_homologousRel_capChain hμ hc hSc hS hV hVc hcV hμV (hC j)
      (isPreconnected_diff_boundary (hopen j) (htype j)) (hw j) (hwb j) h2 (hf j)
  choose e he using he
  exact ⟨⟨n, C, hC, hdisj, hcover, f, hf, w, hw, hwb, hsum, e, he⟩⟩

variable [ConnectedSpace N]

omit [T2Space N] [CompactSpace N] in
/-- The class of a surface with signs is dual to the class of a map that passes across the parts of
the surface with these signs. -/
theorem Parts.isIntegralLefschetzDual (P : Parts ((𝓡∂ 3).boundary N) c μ z)
    (hμ : Manifold.IsFundamentalCycle o μ) (d : Fin P.n → ℤˣ) (x₀ : N) :
    IsIntegralLefschetzDual o (windingHom (∏ j, P.pass j ^ (d j : ℤ)) x₀)
      (relChainClass ((𝓡∂ 3).boundary N) 2 (singularChainPush 2
        ⟨Subtype.val, continuous_subtype_val⟩ (∑ j, ((d j * P.sign j : ℤˣ) : ℤ) • P.chain j))) := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have hα : singularCoboundary ℤ N ℤ 1
      (∑ j, (d j : ℤ) • factorCochain fun y => (P.pass j y : ℂ)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_zsmul, singularCoboundary_factorCochain, smul_zero]
  refine ⟨μ, _, hμ, hα, fun γ => sum_factorCochain_ofPath _ _ γ,
    relChainClass_eq_of_homologousRel (n := 2)
      (singularChainBoundary_frontCapChain_mem (n := 1) hα hμ.2.1) ?_⟩
  rw [frontCapChain_sum, map_sum]
  refine homologousRel_sum fun j => ?_
  rw [map_zsmul, Units.val_mul, mul_smul]
  have h1 := homologousRel_capChain_frontCapChain (n := 2)
    (singularCoboundary_factorCochain (P.pass j)) hμ.2.1
  rw [neg_one_sq, one_smul] at h1
  exact (((P.homologousRel j).trans h1).zsmul (d j : ℤ)).symm

end Checks.HomologicalDual

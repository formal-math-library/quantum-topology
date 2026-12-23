/-
Sets which a function to a Euclidean space maps by an open embedding onto a convex set.
-/
import Canon.Lemmas.Duality.DirectedUnion
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# Convex charts

Let `f : M → ℝⁿ` be a function and `W` a subset of `M` which `f` maps by an open embedding onto a
convex set: a *convex chart*.  Examples are an open set which a local homeomorphism `π : M → ℝⁿ`
maps injectively onto a convex set, and an open subset of the source of a chart of a manifold
with convex image.  This file collects what the base case of a Mayer–Vietoris induction over the
open subsets of `M` needs from such a chart.

## Main results

* `OpenPartialHomeomorph.isOpenEmbedding_domRestrict`: the restriction of a chart to an open
  subset of its source is an open embedding.
* `AlgebraicTopology.contractibleSpace_of_isOpenEmbedding_domRestrict`: a non-empty convex chart
  is contractible.
* `AlgebraicTopology.exists_isCompact_convex_image_superset_of_isOpenEmbedding`: every compact
  subset of a convex chart lies in a compact preconnected subset of the chart with convex image.
* `AlgebraicTopology.exists_forall_vertexAt_eq_of_isOpenEmbedding`: a rational cochain of
  degree `0` whose coboundary vanishes on a convex chart is constant on the chart.
* `AlgebraicTopology.exists_isVanishingOn_sub_coboundary_of_isOpenEmbedding`: a rational cochain
  of positive degree whose coboundary vanishes on a convex chart agrees on the chart with a
  coboundary.
-/

open Set

/-- The restriction of a chart to an open subset of its source is an open embedding. -/
theorem OpenPartialHomeomorph.isOpenEmbedding_domRestrict {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) {W : Set X} (hW : IsOpen W)
    (hWe : W ⊆ e.source) : Topology.IsOpenEmbedding (W.domRestrict e) :=
  e.isOpenEmbedding_restrict.comp
    (Topology.IsOpenEmbedding.inclusion hWe (hW.preimage continuous_subtype_val))

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ}

section Chart

variable {f : M → EuclideanSpace ℝ (Fin n)} {W : Set M}

/-- A function whose restriction to `W` is continuous maps the compact subsets of `W` to compact
sets. -/
theorem isCompact_image_of_continuous_domRestrict {Y : Type*} [TopologicalSpace Y] {g : M → Y}
    (hg : Continuous (W.domRestrict g)) {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W) :
    IsCompact (g '' K) := by
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set W) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hKW)).2 hK
  have h : g '' K = W.domRestrict g '' (Subtype.val ⁻¹' K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hKW hx⟩, hx, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
  rw [h]
  exact hK'.image hg

/-- A non-empty set which a function to a Euclidean space maps by an embedding onto a convex set
is contractible. -/
theorem contractibleSpace_of_isOpenEmbedding_domRestrict
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) (hWc : Convex ℝ (f '' W))
    (hne : W.Nonempty) : ContractibleSpace W := by
  have : ContractibleSpace (range (W.domRestrict f)) := by
    rw [range_domRestrict]
    exact hWc.contractibleSpace (hne.image f)
  exact hf.isEmbedding.toHomeomorph.contractibleSpace

/-- The points of a convex set `C` of a normed space whose open ball of radius `ε` lies in `C`
form a convex set. -/
theorem convex_setOf_ball_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (ε : ℝ) : Convex ℝ {y | Metric.ball y ε ⊆ C} := by
  intro y₁ h₁ y₂ h₂ a b ha hb hab z hz
  have hd : ‖z - (a • y₁ + b • y₂)‖ < ε := by rwa [← dist_eq_norm]
  have e : z = a • (y₁ + (z - (a • y₁ + b • y₂))) + b • (y₂ + (z - (a • y₁ + b • y₂))) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    abel
  rw [e]
  refine hC (h₁ ?_) (h₂ ?_) ha hb hab
  · rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  · rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]

/-- **Compact subsets of a convex chart.**  Let `W` be a set which a function `f` to a Euclidean
space maps by an open embedding onto a convex set.  Every compact subset of `W` lies in a compact
preconnected subset of `W` whose image under `f` is convex. -/
theorem exists_isCompact_convex_image_superset_of_isOpenEmbedding
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) (hWc : Convex ℝ (f '' W)) {K : Set M}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ W ∧ Convex ℝ (f '' K') ∧ IsPreconnected K' := by
  have hfK : IsCompact (f '' K) := isCompact_image_of_continuous_domRestrict hf.continuous hK hKW
  have hfW : IsOpen (f '' W) := by
    rw [← range_domRestrict]
    exact hf.isOpen_range
  -- a closed convex subset of the image of `W` which contains the image of `K`
  obtain ⟨ε, hε, hthick⟩ := hfK.exists_thickening_subset_open hfW (image_mono hKW)
  have hCε : IsClosed {y | Metric.ball y ε ⊆ f '' W} := by
    have h : {y | Metric.ball y ε ⊆ f '' W} = (Metric.thickening ε (f '' W)ᶜ)ᶜ := by
      ext y
      rw [mem_ofPred_eq, mem_compl_iff, Metric.mem_thickening_iff]
      constructor
      · rintro h ⟨z, hz, hyz⟩
        exact hz (h (Metric.mem_ball'.2 hyz))
      · intro h z hz
        by_contra hzW
        exact h ⟨z, hzW, Metric.mem_ball'.1 hz⟩
    rw [h]
    exact Metric.isOpen_thickening.isClosed_compl
  have hKε : f '' K ⊆ {y | Metric.ball y ε ⊆ f '' W} := fun y hy =>
    (Metric.ball_subset_thickening hy ε).trans hthick
  -- the closed convex hull of the image of `K`
  obtain ⟨H, hH⟩ : ∃ H : Set (EuclideanSpace ℝ (Fin n)), H = closure (convexHull ℝ (f '' K)) :=
    ⟨_, rfl⟩
  have hHc : IsCompact H := by
    rw [hH]
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_convexHull.2 hfK.isBounded).closure
  have hHconv : Convex ℝ H := by
    rw [hH]
    exact (convex_convexHull ℝ _).closure
  have hKH : f '' K ⊆ H := by
    rw [hH]
    exact (subset_convexHull ℝ _).trans subset_closure
  have hHW : H ⊆ f '' W := by
    rw [hH]
    exact (closure_minimal (convexHull_min hKε (convex_setOf_ball_subset hWc ε)) hCε).trans
      fun y hy => hy (Metric.mem_ball_self hε)
  -- its preimage in `W`
  have himg : W.domRestrict f '' (W.domRestrict f ⁻¹' H) = H := by
    rw [image_preimage_eq_inter_range, range_domRestrict, inter_eq_left.2 hHW]
  have hcomp : IsCompact (W.domRestrict f ⁻¹' H) := by
    rw [hf.isEmbedding.isCompact_iff, himg]
    exact hHc
  have hconn : IsPreconnected (W.domRestrict f ⁻¹' H) := by
    rw [← hf.isInducing.isPreconnected_image, himg]
    exact hHconv.isPreconnected
  refine ⟨Subtype.val '' (W.domRestrict f ⁻¹' H), hcomp.image continuous_subtype_val, ?_, ?_, ?_,
    hconn.image _ continuous_subtype_val.continuousOn⟩
  · intro x hx
    exact ⟨⟨x, hKW hx⟩, hKH (mem_image_of_mem f hx), rfl⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.2
  · have h : f '' (Subtype.val '' (W.domRestrict f ⁻¹' H)) = H := by
      rw [image_image]
      exact himg
    rw [h]
    exact hHconv

end Chart

/-- Every cochain vanishes on the empty set: no singular simplex lies in it. -/
theorem isVanishingOn_empty {A : Type*} [AddCommGroup A] {k : ℕ} (φ : singularCochain M A k) :
    IsVanishingOn φ ∅ := fun _ hσ => (hσ (stdSimplex.vertex 0)).elim

/-- **A cycle carried by a contractible subset bounds in the subset.**  Every cycle of positive
degree carried by a contractible subset `S` is the boundary of a chain carried by `S`. -/
theorem exists_boundary_eq_of_contractibleSpace {X : Type} [TopologicalSpace X] {S : Set X}
    [ContractibleSpace S] {k : ℕ} {z : singularChain X (k + 1)}
    (hz : z ∈ singularChainsIn X S (k + 1)) (hcyc : singularChainBoundary X (k + 1) z = 0) :
    ∃ w ∈ singularChainsIn X S (k + 2), singularChainBoundary X (k + 2) w = z := by
  obtain ⟨v, rfl⟩ := hz
  change singularChainBoundary X (k + 1)
    (singularChainPush (k + 1) ((ContinuousMap.id X).restrict S) v) = 0 at hcyc
  have hinj : Function.Injective ((ContinuousMap.id X).restrict S) := fun y y' h =>
    Subtype.ext h
  have hv : singularChainBoundary S (k + 1) v = 0 := by
    rw [singularChainBoundary_singularChainPush] at hcyc
    exact Finsupp.mapDomain_injective (singularSimplexMap_injective k hinj)
      (hcyc.trans Finsupp.mapDomain_zero.symm)
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_subsingleton_homology k
    (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (n := k + 1) ((Nat.succ_pos _).ne') S) hv
  refine ⟨singularChainPush (k + 2) ((ContinuousMap.id X).restrict S) b, ⟨b, rfl⟩, ?_⟩
  rw [singularChainBoundary_singularChainPush]
  exact congrArg (singularChainPush (k + 1) ((ContinuousMap.id X).restrict S)) hb

section Cochains

variable {f : M → EuclideanSpace ℝ (Fin n)} {W : Set M}

/-- **Cocycles of degree `0` on a convex chart are constant.**  Let `W` be a set which a function
`f` to a Euclidean space maps by an open embedding onto a convex set.  A rational cochain of
degree `0` whose coboundary vanishes on `W` takes the same value at all points of `W`. -/
theorem exists_forall_vertexAt_eq_of_isOpenEmbedding
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) (hWc : Convex ℝ (f '' W))
    (ψ : singularCochain M ℚ 0) (hψ : IsVanishingOn (singularCoboundary ℚ M ℚ 0 ψ) W) :
    ∃ c : ℚ, ∀ x ∈ W, ψ (SingularSimplex.vertexAt x) = c := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  have := contractibleSpace_of_isOpenEmbedding_domRestrict hf hWc ⟨x₀, hx₀⟩
  have hpc : IsPathConnected W := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  refine ⟨ψ (SingularSimplex.vertexAt x₀), fun x hx => ?_⟩
  have hj := hpc.joinedIn x₀ hx₀ x hx
  have h0 := hψ (SingularSimplex.ofPath hj.somePath) fun t => by
    rw [SingularSimplex.toMap_ofPath]
    exact hj.somePath_mem _
  rw [singularCoboundary_zero_ofPath] at h0
  exact sub_eq_zero.1 h0

/-- **Cocycles of positive degree on a convex chart are coboundaries.**  Let `W` be a set which a
function `f` to a Euclidean space maps by an open embedding onto a convex set.  A rational
cochain of positive degree whose coboundary vanishes on `W` agrees on `W` with the coboundary of
a cochain. -/
theorem exists_isVanishingOn_sub_coboundary_of_isOpenEmbedding
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) (hWc : Convex ℝ (f '' W)) {k : ℕ}
    (ψ : singularCochain M ℚ (k + 1))
    (hψ : IsVanishingOn (singularCoboundary ℚ M ℚ (k + 1) ψ) W) :
    ∃ β : singularCochain M ℚ k, IsVanishingOn (ψ - singularCoboundary ℚ M ℚ k β) W := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, isVanishingOn_empty _⟩
  have := contractibleSpace_of_isOpenEmbedding_domRestrict hf hWc hne
  obtain ⟨β, hβ⟩ := exists_cochain_eq_coboundary_on (W := W) ψ fun z hz hcyc => by
    obtain ⟨w, hw, rfl⟩ := exists_boundary_eq_of_contractibleSpace hz hcyc
    rw [← linearCombination_singularCoboundary_eq (R := ℚ)]
    exact hψ.linearCombination_eq_zero hw
  exact ⟨β, fun σ hσ => by rw [Pi.sub_apply, hβ σ hσ, sub_self]⟩

end Cochains

end AlgebraicTopology

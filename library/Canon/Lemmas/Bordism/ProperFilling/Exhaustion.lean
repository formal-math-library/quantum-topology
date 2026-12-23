/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.ProperFilling.Sublevel
import Canon.Lemmas.Manifold.LocallyFiniteFundamental
import Canon.Lemmas.Manifold.ProperFunction

/-!
# Exhaustions of manifolds by bordisms

An oriented manifold without boundary which need not be compact is the union of compact parts, each
of which is glued from the one before and a bordism.  The parts are regular sublevel sets of a
proper function, and their interiors may be made to contain given compact sets.  The fundamental
cycles of the parts can be chosen one after the other so that they fit together, and they have a
limit, a locally finite fundamental cycle of the manifold.

## Main definitions

* `BordismB.Exhaustion o K`: the parts, the bordisms between them, and their fundamental cycles.

## Main results

* `BordismB.nonempty_exhaustion`: exhaustions exist.
* `BordismB.Exhaustion.exists_isFundamentalChain`: the limit of the fundamental cycles.
* `BordismB.exists_exhaustion_preimage`: an exhaustion for the preimages of compact sets, and a
  given fundamental cycle of the manifold.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology

noncomputable section

namespace BordismB

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N]

/-- An **exhaustion by bordisms** of the oriented manifold `N` without boundary: compact parts, the
interior of the `n`-th of which contains the set `K n`, each glued from the one before and a
bordism, with fundamental cycles that fit together. -/
structure Exhaustion (o : Manifold.Orientation (𝓡 (m + 1)) N) (K : ℕ → Set N) where
  /-- The boundaries of the parts. -/
  level : ℕ → ClosedOrientedManifold m
  /-- The parts. -/
  part : ∀ n, BordismB (ClosedOrientedManifold.empty m) (level n)
  /-- The bordisms that are added. -/
  slab : ∀ n, BordismB (level n) (level (n + 1))
  /-- The inclusions of the parts. -/
  incl : ∀ n, C((part n).carrier, N)
  /-- The inclusion of a part in the next one. -/
  left : ∀ n, C((part n).carrier, (part (n + 1)).carrier)
  /-- The inclusion of the added bordism. -/
  right : ∀ n, C((slab n).carrier, (part (n + 1)).carrier)
  isGluing : ∀ n, IsGluing (part n) (slab n) (part (n + 1)) (left n) (right n)
  incl_left : ∀ n w, incl (n + 1) (left n w) = incl n w
  injective_incl : ∀ n, Injective (incl n)
  isLocalDiffeomorphAt_incl : ∀ n, ∀ w ∈ (𝓡∂ (m + 1)).interior (part n).carrier,
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (incl n) w
  preservesAt_incl : ∀ n, ∀ w ∈ (𝓡∂ (m + 1)).interior (part n).carrier,
    (part n).orientation.PreservesAt o (incl n) w
  exists_mem_interior : ∀ n, ∀ x ∈ K n,
    ∃ w ∈ (𝓡∂ (m + 1)).interior (part n).carrier, incl n w = x
  /-- Fundamental cycles of the boundaries. -/
  levelCycle : ∀ n, singularChain (level n).carrier m
  /-- Fundamental cycles of the parts. -/
  partCycle : ∀ n, singularChain (part n).carrier (m + 1)
  /-- Fundamental cycles of the added bordisms. -/
  slabCycle : ∀ n, singularChain (slab n).carrier (m + 1)
  isFundamentalCycle_level : ∀ n, Manifold.IsFundamentalCycle (level n).orientation (levelCycle n)
  isFundamentalCycle_part : ∀ n, Manifold.IsFundamentalCycle (part n).orientation (partCycle n)
  isFundamentalCycle_slab : ∀ n, Manifold.IsFundamentalCycle (slab n).orientation (slabCycle n)
  boundary_part : ∀ n, singularChainBoundary (part n).carrier (m + 1) (partCycle n) =
    singularChainPush m (part n).outEnd (levelCycle n)
  boundary_slab : ∀ n, singularChainBoundary (slab n).carrier (m + 1) (slabCycle n) =
    singularChainPush m (slab n).outEnd (levelCycle (n + 1)) -
      singularChainPush m (slab n).inEnd (levelCycle n)
  partCycle_succ : ∀ n, partCycle (n + 1) = singularChainPush (m + 1) (left n) (partCycle n) +
    singularChainPush (m + 1) (right n) (slabCycle n)

/-- A chain of the empty manifold vanishes. -/
private theorem singularChain_eq_zero (S : ClosedOrientedManifold m) [IsEmpty S.carrier] {k : ℕ}
    (z : singularChain S.carrier k) : z = 0 :=
  Finsupp.ext fun s => isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0))

/-- **Exhaustions by bordisms exist.** -/
theorem nonempty_exhaustion [T2Space N] [SigmaCompactSpace N]
    (o : Manifold.Orientation (𝓡 (m + 1)) N) {K : ℕ → Set N} (hK : ∀ n, IsCompact (K n)) :
    Nonempty (Exhaustion o K) := by
  let X := Manifold.OverHalfSpace (m + 1) N
  let Φ : N ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ X := Manifold.OverHalfSpace.diffeomorph (m + 1) N ∞
  have : SigmaCompactSpace X := inferInstanceAs (SigmaCompactSpace N)
  obtain ⟨oX, hoX, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) o Φ
  obtain ⟨f, hf, hfc, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ (m + 1)) (F := X)
      fun x => BoundarylessManifold.isInteriorPoint
  -- regular levels above the sets
  choose B hB using fun n => ((hK n).image (hf.continuous.comp Φ.continuous)).bddAbove
  choose reg hreg₁ hreg₂ using hreg
  let r : ℕ → ℝ := fun n => Nat.rec (reg (B 0)) (fun n r => reg (max (r + 2) (B (n + 1)))) n
  have hr : ∀ n, r n + 2 ≤ r (n + 1) := fun n => (le_max_left _ _).trans (hreg₁ _).le
  have hrK : ∀ n, ∀ x ∈ K n, f (Φ x) < r n := fun n x hx => by
    refine (hB n (mem_image_of_mem _ hx)).trans_lt ?_
    cases n with
    | zero => exact hreg₁ _
    | succ n => exact (le_max_right _ _).trans_lt (hreg₁ _)
  have hrr : ∀ n x, f x = r n → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0 := fun n => by
    cases n with
    | zero => exact hreg₂ _
    | succ n => exact hreg₂ _
  let S := fun n => Classical.choice (nonempty_sublevel oX hf hfc (hrr n))
  choose D a b hglue hab hbr using fun n => (S n).exists_slab (S (n + 1)) hf.continuous (hr n)
  -- fundamental cycles
  choose σ hσ using fun n => (S n).level.exists_isFundamentalCycle
  choose δ hδ hδb using fun n => (D n).exists_isFundamentalCycle_boundary_eq (hσ n) (hσ (n + 1))
  obtain ⟨y₀, hy₀⟩ := (ClosedOrientedManifold.empty m).exists_isFundamentalCycle
  let Γ (n : ℕ) (c : singularChain (S n).part.carrier (m + 1)) : Prop :=
    Manifold.IsFundamentalCycle (S n).part.orientation c ∧
      singularChainBoundary (S n).part.carrier (m + 1) c =
        singularChainPush m (S n).part.outEnd (σ n) - singularChainPush m (S n).part.inEnd y₀
  obtain ⟨γ₀, hγ₀⟩ : ∃ c, Γ 0 c := (S 0).part.exists_isFundamentalCycle_boundary_eq hy₀ (hσ 0)
  have hstep : ∀ n c, Γ n c → Γ (n + 1)
      (singularChainPush (m + 1) ⟨a n, (hglue n).continuous_left⟩ c +
        singularChainPush (m + 1) ⟨b n, (hglue n).continuous_right⟩ (δ n)) := fun n c hc =>
    (hglue n).isFundamentalCycle hc.1 (hδ n) hc.2 (hδb n)
  let γ : ∀ n, {c // Γ n c} := fun n => Nat.rec ⟨γ₀, hγ₀⟩ (fun n c => ⟨_, hstep n c.1 c.2⟩) n
  have hoff : ∀ n, ∀ w ∈ (𝓡∂ (m + 1)).interior (S n).part.carrier,
      w ∉ (S n).part.outCollar '' {p | p.1.1 0 = 0} := fun n w hw h =>
    (Set.disjoint_left.1 (𝓡∂ (m + 1)).disjoint_interior_boundary) hw
      (by rw [(S n).part.boundary_eq]; exact Or.inr h)
  exact ⟨{
    level := fun n => (S n).level
    part := fun n => (S n).part
    slab := D
    incl := fun n => ⟨Φ.symm ∘ (S n).incl, Φ.symm.continuous.comp (S n).contMDiff_incl.continuous⟩
    left := fun n => ⟨a n, (hglue n).continuous_left⟩
    right := fun n => ⟨b n, (hglue n).continuous_right⟩
    isGluing := hglue
    incl_left := fun n w => congrArg Φ.symm (hab n w)
    injective_incl := fun n => Φ.symm.injective.comp (S n).injective_incl
    isLocalDiffeomorphAt_incl := fun n w hw =>
      ((S n).isLocalDiffeomorphAt_incl w (hoff n w hw)).comp _ _ (Φ.symm.isLocalDiffeomorph _)
    preservesAt_incl := fun n w hw => Manifold.Orientation.PreservesAt.comp (g := Φ.symm)
      (hoX.diffeomorph_symm _) ((S n).preservesAt_incl w (hoff n w hw))
      (Φ.symm.mdifferentiable (by simp) _)
      (((S n).isLocalDiffeomorphAt_incl w (hoff n w hw)).mdifferentiableAt (by simp))
    exists_mem_interior := fun n x hx => by
      obtain ⟨w, hw⟩ := (S n).range_incl.ge (hrK n x hx).le
      refine ⟨w, ((S n).mem_interior_iff w).1 (hw ▸ hrK n x hx), ?_⟩
      exact (congrArg Φ.symm hw).trans (Φ.symm_apply_apply x)
    levelCycle := σ
    partCycle := fun n => (γ n).1
    slabCycle := δ
    isFundamentalCycle_level := hσ
    isFundamentalCycle_part := fun n => (γ n).2.1
    isFundamentalCycle_slab := hδ
    boundary_part := fun n => by
      rw [(γ n).2.2, singularChain_eq_zero _ y₀, map_zero, sub_zero]
    boundary_slab := hδb
    partCycle_succ := fun n => rfl }⟩

namespace Exhaustion

variable {o : Manifold.Orientation (𝓡 (m + 1)) N} {K : ℕ → Set N} (D : Exhaustion o K)

/-- What is added to a part does not meet the set which the part contains. -/
theorem incl_right_notMem (n : ℕ) (w : (D.slab n).carrier) :
    D.incl (n + 1) (D.right n w) ∉ K n := fun h => by
  obtain ⟨v, hv, hvw⟩ := D.exists_mem_interior n _ h
  rw [← D.incl_left] at hvw
  obtain ⟨y, rfl, -⟩ := ((D.isGluing n).eq_iff v w).1 (D.injective_incl (n + 1) hvw)
  refine (Set.disjoint_left.1 (𝓡∂ (m + 1)).disjoint_interior_boundary) hv ?_
  rw [(D.part n).boundary_eq]
  exact Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩

/-- The boundary of a part does not meet the set which the part contains. -/
theorem incl_outEnd_notMem (n : ℕ) (y : (D.level n).carrier) :
    D.incl n ((D.part n).outEnd y) ∉ K n := fun h => by
  refine D.incl_right_notMem n ((D.slab n).inEnd y) ?_
  have e := DFunLike.congr_fun (D.isGluing n).comp_outEnd_eq_comp_inEnd y
  rwa [show D.right n ((D.slab n).inEnd y) = D.left n ((D.part n).outEnd y) from e.symm,
    D.incl_left]

/-- **The fundamental cycles of the parts** have a limit, a locally finite fundamental cycle. -/
theorem exists_isFundamentalChain [T2Space N] {K : CompactExhaustion N} (D : Exhaustion o K) :
    ∃ c : locallyFiniteChains N (m + 1), Manifold.IsFundamentalChain o 1 c ∧
      ∀ n t, SimplexMeets t (K n) →
        singularChainPush (m + 1) (D.incl n) (D.partCycle n) t = c.1 t := by
  obtain ⟨c, hc⟩ := exists_locallyFinite_limit K ⊥
    (fun n => singularChainPush (m + 1) (D.incl n) (D.partCycle n)) fun n => by
      refine Submodule.mem_sup_right ?_
      have h1 : singularChainPush (m + 1) (D.incl (n + 1)) (singularChainPush (m + 1) (D.left n)
          (D.partCycle n)) = singularChainPush (m + 1) (D.incl n) (D.partCycle n) := by
        rw [← singularChainPush_comp]
        exact congrArg (fun g => singularChainPush (m + 1) g (D.partCycle n))
          (ContinuousMap.ext (D.incl_left n))
      rw [D.partCycle_succ, map_add, h1, add_sub_cancel_left, ← singularChainPush_comp]
      exact singularChainPush_mem_singularChainsIn (m + 1) _ (S := univ) (fun w _ =>
        D.incl_right_notMem n w) ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
  have hc' : ∀ n t, SimplexMeets t (K n) →
      singularChainPush (m + 1) (D.incl n) (D.partCycle n) t = c.1 t := fun n t ht => by
    obtain ⟨r, hr, h⟩ := hc n
    rw [← h t ht, (Submodule.mem_bot ℤ).1 hr, add_zero]
  refine ⟨c, ⟨fun t ht => ?_, fun x _ => ?_⟩, hc'⟩
  · obtain ⟨n, hn⟩ := K.exists_mem (SingularSimplex.toMap t (stdSimplex.vertex 0))
    refine absurd ?_ ht
    have h1 : succBoundary N m (singularChainPush (m + 1) (D.incl n) (D.partCycle n)) =
        singularChainPush m ((D.incl n).comp (D.part n).outEnd) (D.levelCycle n) := by
      rw [singularChainPush_comp, ← D.boundary_part]
      exact singularChainBoundary_singularChainPush (m + 1) _ _
    rw [locallyFiniteBoundary_apply_eq (hc' n) ⟨_, hn⟩, h1]
    exact apply_eq_zero_of_mem_compl (singularChainPush_mem_singularChainsIn m _ (S := univ)
      (fun y _ => D.incl_outEnd_notMem n y) ((mem_singularChainsIn_iff _).2 fun _ _ _ =>
        mem_univ _)) ⟨_, hn⟩
  · obtain ⟨n, hn⟩ := K.exists_mem x
    obtain ⟨w, hw, rfl⟩ := D.exists_mem_interior n x hn
    refine ⟨_, Manifold.IsLocalCycleAt.push (o := (D.part n).orientation)
      finrank_euclideanSpace_fin (D.incl n) hw BoundarylessManifold.isInteriorPoint
      ((D.isLocalDiffeomorphAt_incl n w hw).mdifferentiableAt (by simp)) (D.preservesAt_incl n w hw)
      (fun y hy => D.injective_incl n hy) ((D.isFundamentalCycle_part n).2.2 w hw), _, fun s hs =>
        hc' n s (hs.mono (singleton_subset_iff.2 hn)), ?_⟩
    rw [Pi.one_apply, one_smul]
    exact HomologousRel.refl _ _

end Exhaustion

/-- **An exhaustion for the preimages of compact sets** under a proper map.  A given locally finite
fundamental cycle of the manifold is homologous to the limit of the cycles of the parts. -/
theorem exists_exhaustion_preimage [T2Space N] [SigmaCompactSpace N]
    (o : Manifold.Orientation (𝓡 (m + 1)) N) {X : Type} [TopologicalSpace X]
    (K : CompactExhaustion X) {f : C(N, X)} (hf : IsProperMap f)
    {y : locallyFiniteChains N (m + 1)} (hy : Manifold.IsFundamentalChain o 1 y) :
    ∃ (D : Exhaustion o fun n => f ⁻¹' K n) (c : locallyFiniteChains N (m + 1))
      (d : locallyFiniteChains N (m + 2)), (∀ n t, SimplexMeets t (f ⁻¹' K n) →
        singularChainPush (m + 1) (D.incl n) (D.partCycle n) t = c.1 t) ∧
      locallyFiniteBoundary (m + 1) d = c - y := by
  let L : CompactExhaustion N :=
    { toFun := fun n => f ⁻¹' K n
      isCompact' := fun n => hf.isCompact_preimage (K.isCompact n)
      subset_interior_succ' := fun n => (preimage_mono (K.subset_interior_succ n)).trans
        (preimage_interior_subset_interior_preimage f.continuous)
      iUnion_eq' := by rw [← preimage_iUnion, K.iUnion_eq, preimage_univ] }
  obtain ⟨D⟩ := nonempty_exhaustion o (K := L) L.isCompact
  obtain ⟨c, hc, hcD⟩ := D.exists_isFundamentalChain
  obtain ⟨d, hd⟩ := hy.exists_boundary_eq_sub finrank_euclideanSpace_fin hc
  exact ⟨D, c, d, hcD, hd⟩

end BordismB

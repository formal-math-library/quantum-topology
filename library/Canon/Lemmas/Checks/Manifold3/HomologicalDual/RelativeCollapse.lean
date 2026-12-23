/-
The cap product of a relative fundamental cycle with the turns across a part of a surface.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.CollarSign
import Canon.Lemmas.Checks.Manifold3.Passage
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.TopManifold.Double

/-!
# The cap product with the turns across a surface with boundary

Let `S` be a compact surface with a two-sided collar in a compact oriented 3-manifold `N`, with or
without boundary, and let `f` be the passage of an open and closed part `C` of `S`: a map to the
circle that passes through `-1` exactly on `C`, once along each line of the collar.  Let `z` be a
2-chain of this part with boundary in the boundary of `S` that generates the local homology of the
surface at the interior points of the part.  If these form a connected set, then the cap product of
a fundamental cycle of `N` with the turns of `f` is homologous to `z` or to `-z`, relative to each
part of the boundary of `N` that is open in it and contains the boundary of the collar.

## Main results

* `Checks.HomologicalDual.exists_isOpen_forall_homologousRel`: the collapse of a collar of the
  boundary.
* `Checks.HomologicalDual.exists_homologousRel_capChain`: the cap product.
-/

open AlgebraicTopology Set Topology Checks.DualSurface Checks.SurfaceDuality TopManifold
open SingularSimplex SpinorCocycle
open scoped Manifold ContDiff Real

noncomputable section

namespace Checks.HomologicalDual

/-- The cap product with a chain in a set is a chain in this set. -/
theorem capChain_mem {X : Type} [TopologicalSpace X] {A : Set X} {p q n : ℕ}
    (α : singularCochain X ℤ q) {μ : singularChain X n} (hμ : μ ∈ singularChainsIn X A n) :
    capChain p q n α μ ∈ singularChainsIn X A p := by
  obtain ⟨ν, rfl⟩ := hμ
  exact ⟨_, (capChain_singularChainPush p q n ((ContinuousMap.id X).restrict A) α ν).symm⟩

/-- The cap product of the prism over a chain with the coboundary of the side above is homologous to
the copy of the chain at the height one, up to the lines over the boundary of the chain. -/
theorem homologousRel_capChain_prism {S : Type} [TopologicalSpace S] {T : Set S}
    {z : singularChain S 2} (hz : singularChainBoundary S 2 z ∈ singularChainsIn S T 1) :
    HomologousRel (T ×ˢ univ) (singularChainPush 2 (level S 1) z) (capChain 2 1 3
      (singularCoboundary ℤ (S × ℝ) ℤ 0 (side S)) (prismOperator (slab S) 2 z)) := by
  obtain ⟨r, hr, -, hrS⟩ := exists_singularChainBoundary_prismOperator (slab S) 2 z
  have hr' := hrS T (T ×ˢ univ) (fun x hx t => ⟨hx, mem_univ _⟩) hz
  have e1 : homotopySlice (slab S) 1 = level S 1 := by
    ext s
    · rfl
    · show 2 * ((1 : unitInterval) : ℝ) - 1 = 1
      norm_num
  have e0 : homotopySlice (slab S) 0 = level S (-1) := by
    ext s
    · rfl
    · show 2 * ((0 : unitInterval) : ℝ) - 1 = -1
      norm_num
  have h1 : capChain 2 0 2 (side S) (singularChainPush 2 (level S 1) z) =
      singularChainPush 2 (level S 1) z := by
    rw [capChain_singularChainPush]
    refine congrArg _ ((congrArg (fun φ => capChain 2 0 2 φ z) (funext fun v => ?_)).trans
      (capChain_const_one 2 z))
    exact if_pos (zero_lt_one (α := ℝ))
  have h0 : capChain 2 0 2 (side S) (singularChainPush 2 (level S (-1)) z) = 0 := by
    rw [capChain_singularChainPush]
    refine (congrArg _ ((congrArg (fun φ => capChain 2 0 2 φ z) (funext fun v => ?_)).trans
      (capChain_zero_left 2 0 2 z))).trans (map_zero _)
    exact if_neg (not_lt.2 (neg_one_lt_zero (R := ℝ)).le)
  have h := singularChainBoundary_capChain 2 0 3 rfl (side S) (prismOperator (slab S) 2 z)
  have h2 : capChain 2 0 2 (side S) (singularChainPush 2 (level S 1) z -
      singularChainPush 2 (level S (-1)) z - r) =
        singularChainPush 2 (level S 1) z - capChain 2 0 2 (side S) r := by
    rw [map_sub, map_sub, h1, h0, sub_zero]
  rw [hr, e1, e0] at h
  refine ⟨-capChain 3 0 3 (side S) (prismOperator (slab S) 2 z), -capChain 2 0 2 (side S) r,
    neg_mem (capChain_mem _ hr'), ?_⟩
  rw [map_neg]
  refine (congrArg Neg.neg (h.trans (congrArg (· + _) h2))).trans ?_
  norm_num
  abel

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- **The collapse of a collar.**  Let `V` be a part of the boundary of a compact 3-manifold that is
open in the boundary.  There is a neighbourhood of `V` that can be neglected, for a chain with
boundary in `V`, as `V` itself can be. -/
theorem exists_isOpen_forall_homologousRel [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N]
    {V : Set N} (hV : V ⊆ (𝓡∂ 3).boundary N) (hVc : IsClosed ((𝓡∂ 3).boundary N \ V)) :
    ∃ W : Set N, IsOpen W ∧ V ⊆ W ∧ ∀ (i : ℕ) (a : singularChain N i),
      singularChainBoundary N i a ∈ singularChainsIn N V (i - 1) →
        HomologousRel W a 0 → HomologousRel V a 0 := by
  have : CompactSpace ((𝓡∂ 3).boundary N) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := N) (n := ∞) (by simp)).isCompact
  obtain ⟨c, -, hc₀, hend, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := N)
  let G := Manifold.collarCollapse hc₀
  let H : C(unitInterval × N, N) := G.toContinuousMap
  have hfix : ∀ x ∈ V, ∀ t : unitInterval, H (t, x) = x := by
    intro x hx t
    have := Manifold.collarCollapse_apply_zero hc₀ t ⟨x, hV hx⟩
    rwa [hend] at this
  have hVo : IsOpen {y : (𝓡∂ 3).boundary N | (y : N) ∈ V} := by
    convert (hVc.preimage continuous_subtype_val).isOpen_compl using 1
    ext y
    simp
  let W : Set N := c '' {q | Manifold.halfLineCoord q.1 < 1 ∧ (q.2 : N) ∈ V}
  refine ⟨W, hc₀.isOpenMap _ ((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
    continuous_const).inter (hVo.preimage continuous_snd)), fun x hx =>
      ⟨(Manifold.halfLineMk 0, ⟨x, hV hx⟩), ⟨?_, hx⟩, hend _⟩, fun i a ha h => ?_⟩
  · rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact one_pos
  have hrW : ∀ x ∈ W, homotopySlice H 1 x ∈ V := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hx
    change G (1, c q) ∈ _
    rw [Manifold.collarCollapse_one_apply_of_le hc₀ (le_of_lt hq.1), hend]
    exact hq.2
  obtain ⟨r, hr, -, hrS⟩ := exists_singularChainBoundary_prismOperator H i a
  have hr' := hrS _ V (fun x hx t => by rwa [hfix x hx t]) ha
  rw [show homotopySlice H 0 = ContinuousMap.id N from
    ContinuousMap.ext fun x => G.map_zero_left x,
    show singularChainPush i (ContinuousMap.id N) a = a from Finsupp.mapDomain_id] at hr
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨singularChainPush (i + 1) (homotopySlice H 1) w + prismOperator H i a,
    singularChainPush i (homotopySlice H 1) u + r,
    add_mem (singularChainPush_mem_singularChainsIn i _ hrW hu) hr', ?_⟩
  have h1 := singularChainBoundary_singularChainPush (i + 1) (homotopySlice H 1) w
  rw [hw] at h1
  change _ = singularChainPush i (homotopySlice H 1) (0 - a - u) at h1
  rw [map_add, hr, h1, map_sub, map_sub, map_zero]
  abel

/-- Homologous chains have homologous images. -/
private theorem push_homologousRel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) {n : ℕ} {a b : singularChain X n}
    (h : HomologousRel A a b) :
    HomologousRel B (singularChainPush n f a) (singularChainPush n f b) :=
  h.transport hf

variable {S : Set N} {c : ↥S × ℝ → N}

/-- The cap product of the prism over a part of a surface, in the collar of the surface, with the
turns across this part is homologous to the part, relative to a part of the boundary of the manifold
that contains the lines of the collar over the boundary of the surface. -/
theorem homologousRel_capChain_push_prism (hc : IsTwoSidedCollar c)
    (hS : ∀ s : ↥S, ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), s ∈ ψ.source)
    {V : Set N} (hcV : ∀ p, c p ∈ (𝓡∂ 3).boundary N → c p ∈ V)
    {C : Set ↥S} {z : singularChain S 2} (hzC : z ∈ singularChainsIn S C 2)
    (hz : singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 ↥S) 1) {f : C(N, Circle)}
    (hf : ∀ s ∈ C, ∀ r, f (c (s, r)) = Circle.exp (π + 2 * Real.arctan r)) :
    HomologousRel V
      (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z)
      (capChain 2 1 3 (factorCochain fun y => (f y : ℂ)) (singularChainPush 3
        ⟨c, hc.isOpenEmbedding.continuous⟩ (prismOperator (slab S) 2 z))) := by
  let k : C(↥S × ℝ, N) := ⟨c, hc.isOpenEmbedding.continuous⟩
  have hB : ∀ s ∈ boundary 2 ↥S, ∀ r, c (s, r) ∈ V := fun s hs r =>
    hcV _ ((apply_mem_boundary_iff hc hS s r).2 hs)
  have h1 := push_homologousRel (B := V) k (fun p hp => hB p.1 hp.1 p.2)
    (homologousRel_capChain_prism hz)
  have h2 : capChain 2 1 3 (factorCochain fun y => (f y : ℂ)) (singularChainPush 3 k
      (prismOperator (slab S) 2 z)) = singularChainPush 2 k (capChain 2 1 3
        (singularCoboundary ℤ (↥S × ℝ) ℤ 0 (side S)) (prismOperator (slab S) 2 z)) := by
    let g : C(↥S × ℝ, Circle) := ⟨fun p => Circle.exp (π + 2 * Real.arctan p.2), by fun_prop⟩
    have hP : prismOperator (slab S) 2 z ∈ singularChainsIn (↥S × ℝ) (C ×ˢ univ) 3 :=
      prismOperator_mem_singularChainsIn (slab S) 2 (fun s hs t => mk_mem_prod hs (mem_univ _)) hzC
    rw [capChain_singularChainPush, ← factorCochain_eq_singularCoboundary_side g fun _ _ => rfl]
    refine congrArg _ (sub_eq_zero.1 ((capChain_sub_left 2 1 3 _ _ _).symm.trans
      (capChain_eq_zero_of_mem_singularChainsIn 2 1 3 (S := C ×ˢ univ) _ (funext fun τ => ?_) hP)))
    -- over the part both maps to the circle are the same
    exact sub_eq_zero.2 (congrArg (fun F => factorCochain F τ)
      (funext fun p : ↥(C ×ˢ (univ : Set ℝ)) => congrArg Subtype.val (hf p.1.1 p.2.1 p.1.2)))
  let H : C(unitInterval × ↥S, N) := ⟨fun p => c (p.2, p.1), hc.isOpenEmbedding.continuous.comp
    (by fun_prop)⟩
  obtain ⟨r, hr, -, hrS⟩ := exists_singularChainBoundary_prismOperator H 2 z
  rw [show homotopySlice H 1 = k.comp (level S 1) from rfl,
    show homotopySlice H 0 = ⟨Subtype.val, continuous_subtype_val⟩ from
      ContinuousMap.ext fun s => hc.apply_zero s, singularChainPush_comp] at hr
  exact HomologousRel.trans ⟨_, r, hrS _ _ (fun s hs t => hB s hs t) hz, hr⟩ (h2 ▸ h1)

variable [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡∂ 3) N}
  {μ : singularChain N 3}

/-- **The cap product with the turns across a connected part of a surface.**  It is homologous to
this part or to its opposite, relative to each part `V` of the boundary of the manifold that is open
in the boundary and contains the boundary of the surface with its collar.  The boundary of the
fundamental cycle has to be cut into a chain in `V` and a chain off the surface. -/
theorem exists_homologousRel_capChain (hμ : Manifold.IsFundamentalCycle o μ)
    (hc : IsTwoSidedCollar c) (hSc : IsCompact S)
    (hS : ∀ s : ↥S, ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), s ∈ ψ.source)
    {V : Set N} (hV : V ⊆ (𝓡∂ 3).boundary N) (hVc : IsClosed ((𝓡∂ 3).boundary N \ V))
    (hcV : ∀ p, c p ∈ (𝓡∂ 3).boundary N → c p ∈ V)
    (hμV : singularChainBoundary N 3 μ ∈ singularChainsIn N V 2 ⊔ singularChainsIn N Sᶜ 2)
    {C : Set ↥S} (hC : IsClopen C) (hconn : IsPreconnected (C \ boundary 2 ↥S))
    {z : singularChain S 2} (hzC : z ∈ singularChainsIn S C 2)
    (hz : singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 ↥S) 1)
    (hgen : ∀ s ∈ C \ boundary 2 ↥S, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤)
    {f : C(N, Circle)} (hf : IsPassage c C f) :
    ∃ e : ℤˣ, HomologousRel V
      ((e : ℤ) • singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z)
      (capChain 2 1 3 (factorCochain fun y => (f y : ℂ)) μ) := by
  have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hSc
  let k : C(↥S × ℝ, N) := ⟨c, hc.isOpenEmbedding.continuous⟩
  set T : Set N := Subtype.val '' C with hT
  have hTc : IsCompact T := hC.isClosed.isCompact.image continuous_subtype_val
  have hTS : T ⊆ S := by
    rintro _ ⟨s, -, rfl⟩
    exact s.2
  have hB : ∀ s ∈ boundary 2 ↥S, ∀ r, c (s, r) ∈ V := fun s hs r =>
    hcV _ ((apply_mem_boundary_iff hc hS s r).2 hs)
  have hB0 : ∀ s ∈ boundary 2 ↥S, (s : N) ∈ V := fun s hs => hc.apply_zero s ▸ hB s hs 0
  obtain ⟨e, he⟩ := exists_forall_isLocalCycleAt_prism hμ hc hS
    (hC.isOpen.sdiff (isClosed_boundary_of_forall_exists_chart hS)) hconn disjoint_sdiff_left
    (singularChainsIn_mono (fun s hs h => h.2 hs) 1 hz) hgen
  refine ⟨e, .of_sub ?_⟩
  set Q := singularChainPush 3 k (prismOperator (slab S) 2 z) with hQ
  have hcQ := (homologousRel_capChain_push_prism hc hS hcV hzC hz hf.apply).zsmul (e : ℤ)
  set θ : singularCochain N ℤ 1 := factorCochain fun y => (f y : ℂ) with hθ
  have hθ0 : singularCoboundary ℤ N ℤ 1 θ = 0 := singularCoboundary_factorCochain f
  -- off the surface there are no turns
  have hθT : ∀ {p n : ℕ} {u : singularChain N n}, u ∈ singularChainsIn N Tᶜ n →
      capChain p 1 n θ u = 0 := fun {p n u} hu =>
    capChain_eq_zero_of_mem_singularChainsIn p 1 n (S := Tᶜ) θ (funext fun τ =>
      factorCochain_eq_zero f fun t => hf.apply_ne hc (toMap τ t).2) hu
  obtain ⟨W, hW, hVW, hWV⟩ := exists_isOpen_forall_homologousRel hV hVc
  have hi : ∀ x ∈ T ∩ Wᶜ, (𝓡∂ 3).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h => hx.2 <| hVW <| by
      have h1 : c (⟨x, hTS hx.1⟩, 0) = x := hc.apply_zero _
      rw [← h1]
      exact hcV _ (by rwa [h1])
  refine hWV 2 _ ?_ ?_
  · rw [map_sub, map_zsmul, singularChainBoundary_singularChainPush]
    refine sub_mem ?_ (zsmul_mem (singularChainPush_mem_singularChainsIn 1 _ hB0 hz) _)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hμV
    rw [← capChain_singularChainBoundary 1 1 3 rfl θ hθ0 μ, ← hab, map_add,
      hθT (singularChainsIn_mono (compl_subset_compl.2 hTS) 2 hb), add_zero]
    exact capChain_mem θ ha
  -- the boundary of the prism lies off the surface or in the boundary of the manifold
  have hQb : singularChainBoundary N 3 Q ∈ singularChainsIn N Tᶜ 2 ⊔ singularChainsIn N V 2 := by
    obtain ⟨r, hr, -, hrS⟩ := exists_singularChainBoundary_prismOperator (slab S) 2 z
    have h1 := hrS _ (boundary 2 ↥S ×ˢ univ) (fun s hs t => ⟨hs, mem_univ _⟩) hz
    rw [hQ, singularChainBoundary_singularChainPush, show singularChainBoundary (↥S × ℝ) 3
      (prismOperator (slab S) 2 z) = _ from hr, map_sub]
    refine sub_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
      (singularChainPush_mem_singularChainsIn 2 k (fun p hp => hB p.1 hp.1 p.2) h1))
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
    refine sub_mem (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun s h => ?_) _)
      (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun s h => ?_) _)
    · have h2 : 2 * ((1 : unitInterval) : ℝ) - 1 = 0 := hc.apply_mem_iff.1 (hTS h)
      norm_num at h2
    · have h2 : 2 * ((0 : unitInterval) : ℝ) - 1 = 0 := hc.apply_mem_iff.1 (hTS h)
      norm_num at h2
  have hνb : singularChainBoundary N 3 (μ - (e : ℤ) • Q) ∈
      singularChainsIn N Tᶜ 2 ⊔ singularChainsIn N W 2 := by
    rw [map_sub, map_zsmul]
    refine sub_mem ?_ (zsmul_mem (sup_le_sup_left (singularChainsIn_mono hVW 2) _ hQb) _)
    rw [sup_comm]
    exact sup_le_sup (singularChainsIn_mono hVW 2)
      (singularChainsIn_mono (compl_subset_compl.2 hTS) 2) hμV
  have hν : HomologousRel (T ∩ Wᶜ)ᶜ (μ - (e : ℤ) • Q) 0 := by
    refine (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 3) hμ.1
      (hTc.inter_right hW.isClosed_compl) hi).2 _ ?_ fun x hx => ?_
    · rw [compl_inter, compl_compl]
      exact sup_le (singularChainsIn_mono subset_union_left 2)
        (singularChainsIn_mono subset_union_right 2) hνb
    · have hxi := hi x hx
      obtain ⟨⟨s, hs, rfl⟩, hsW⟩ := hx
      exact (Manifold.IsLocalCycleAt.homologousRel hμ.1 hxi
        (he s ⟨hs, fun h => hsW (hVW (hB0 s h))⟩) (hμ.2.2 _ hxi)).sub_zero
  obtain ⟨w, u, hu, hw⟩ := hν
  rw [compl_inter, compl_compl] at hu
  obtain ⟨v, -, u₁, hu₁, u₂, hu₂, hv⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hTc.isClosed.isOpen_compl hW hu (by
      have h1 : u = -(μ - (e : ℤ) • Q) - singularChainBoundary N 4 w :=
        (congrArg (-(μ - (e : ℤ) • Q) - ·) hw).trans (by abel) |>.symm
      have h2 : singularChainBoundary N 3 u = -singularChainBoundary N 3 (μ - (e : ℤ) • Q) := by
        rw [h1, map_sub, map_neg, show singularChainBoundary N 3 (singularChainBoundary N 4 w) = 0
          from singularChainBoundary_singularChainBoundary 2 w, sub_zero]
      exact h2 ▸ neg_mem hνb)
  refine ((hcQ.mono hVW).trans ⟨-capChain 3 1 4 θ (v + w), -capChain 2 1 3 θ u₂,
    neg_mem (capChain_mem θ hu₂), ?_⟩).sub_zero
  have h1 : singularChainBoundary N 4 (v + w) = (e : ℤ) • Q - μ - u₁ - u₂ := by
    rw [map_add]
    refine (congrArg₂ (· + ·) hv hw).trans ?_
    abel
  rw [map_neg, ← capChain_singularChainBoundary 2 1 4 rfl θ hθ0 (v + w)]
  refine (congrArg (fun a => -capChain 2 1 3 θ a) h1).trans ?_
  rw [map_sub, map_sub, map_sub, map_zsmul, hθT hu₁]
  abel

end Checks.HomologicalDual

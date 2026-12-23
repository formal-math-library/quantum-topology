/-
The sides of a cabling split as levels.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CablingSplit
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SolidSplit
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# The levels of a cabling split

Let a torus split a drilled level, the inner side being a solid torus.  The outer side lies in the
drilled level, injectively on fundamental groups, and the group of the solid torus embeds in that
of the level as the fibre does not vanish there.  So both sides get fibre classes from the classes
of the whole, once these have simple loops in the torus, and the two sides are a split level.

## Main results

* `LowDimensionalTopology.Tower.IsFibreClass.exists_restrict`: a fibre class of an injective side.
* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_fibreClass_side`: the fibre class of a side.
* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_solidSplit`: **the split level**.

This file contains auxiliary lemmas only.
-/

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A homomorphism from an infinite cyclic group with a value of infinite order is injective. -/
theorem injective_of_cyclic {G H : Type*} [Group G] [Group H] (e : G ≃* Multiplicative ℤ)
    (F : G →* H) {g : G} (hg : ¬ IsOfFinOrder (F g)) : Injective F := by
  set a := e.symm (Multiplicative.ofAdd 1)
  have hpow : ∀ v : G, v = a ^ (e v).toAdd := fun v => e.injective (by
    rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
  refine (injective_iff_map_eq_one F).2 fun v hv => ?_
  rw [hpow v, map_zpow] at hv
  by_contra hne
  refine hg ?_
  rw [hpow g, map_zpow]
  refine (isOfFinOrder_iff_zpow_eq_one.2 ⟨(e v).toAdd, fun h0 => hne ?_, hv⟩).zpow
  rw [hpow v, h0, zpow_zero]

/-- The values of a loop in two disjoint closed sets lie in the one where it starts. -/
theorem forall_mem_of_mem_union {E : Type*} [TopologicalSpace E] {A B : Set E} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) {f : unitInterval → E} (hf : Continuous f)
    (h0 : f 0 ∈ A) (hmem : ∀ s, f s ∈ A ∪ B) (s : unitInterval) : f s ∈ A := by
  have hopen : f ⁻¹' A = (f ⁻¹' B)ᶜ := ext fun r =>
    ⟨fun h h' => disjoint_left.1 hAB h h', fun h => (hmem r).resolve_right h⟩
  exact (IsClopen.eq_univ ⟨hA.preimage hf, hopen ▸ (hB.preimage hf).isOpen_compl⟩ ⟨0, h0⟩).ge
    (mem_univ s)

/-- The component of a connected closed set in its union with a disjoint closed one. -/
theorem connectedComponentIn_union_eq {E : Type*} [TopologicalSpace E] {A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hAc : IsPreconnected A) {z : E}
    (hz : z ∈ A) : connectedComponentIn (A ∪ B) z = A := by
  refine Subset.antisymm ?_ (hAc.subset_connectedComponentIn hz subset_union_left)
  have hK : IsPreconnected (connectedComponentIn (A ∪ B) z) := isPreconnected_connectedComponentIn
  intro w hw
  by_contra hwA
  obtain ⟨v, -, hvA, hvB⟩ := isPreconnected_closed_iff.1 hK A B hA hB
    (connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn (Or.inl hz), hz⟩
    ⟨w, hw, (connectedComponentIn_subset _ _ hw).resolve_left hwA⟩
  exact disjoint_left.1 hAB hvA hvB

/-- **The fibre class of an injective side**: it has simple loops of the fibre on its frontier. -/
theorem IsFibreClass.exists_restrict {P C : Set E3} {hP : ∀ x : P, FundamentalGroup P x}
    (hh : IsFibreClass P hP) (hCP : C ⊆ P) (hCc : IsPathConnected C)
    (hne : (frontier C).Nonempty) (hCcl : IsClosed C)
    (hinj : ∀ x : C, Injective (FundamentalGroup.map
      (⟨inclusion hCP, continuous_inclusion hCP⟩ : C(C, P)) x))
    (hloop : ∀ x : C, (x : E3) ∈ frontier C → ∃ l : Path x x,
      (∀ s, (l s : E3) ∈ frontier C) ∧ InjOn l {s | (s : ℝ) < 1} ∧
        FundamentalGroup.map (⟨inclusion hCP, continuous_inclusion hCP⟩ : C(C, P)) x
          (fromPath (qmk l)) = hP (inclusion hCP x)) :
    ∃ hC : ∀ x : C, FundamentalGroup C x, IsFibreClass C hC ∧ ∀ x,
      FundamentalGroup.map (⟨inclusion hCP, continuous_inclusion hCP⟩ : C(C, P)) x (hC x) =
        hP (inclusion hCP x) := by
  set ι : C(C, P) := ⟨inclusion hCP, continuous_inclusion hCP⟩
  have : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.1 hCc
  obtain ⟨z, hz⟩ := hne
  let x₀ : C := ⟨z, hCcl.frontier_subset hz⟩
  obtain ⟨l₀, -, -, hl₀⟩ := hloop x₀ hz
  have hmem : ∀ x, ∃ g, FundamentalGroup.map ι x g = hP (ι x) := fun x => by
    let p : Path x₀ x := PathConnectedSpace.somePath _ _
    refine ⟨fundamentalGroupMulEquivOfPath p (fromPath (qmk l₀)), ?_⟩
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hl₀]
    exact hh.natural _ _ _
  choose hC hhC using hmem
  refine ⟨hC, ⟨fun x y p => hinj y ?_, fun x hx => hh.infinite (ι x) ?_, fun x hx => ?_⟩, hhC⟩
  · rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hhC, hhC]
    exact hh.natural _ _ _
  · rw [← hhC]
    exact (FundamentalGroup.map ι x).isOfFinOrder hx
  · obtain ⟨l, hl, hls, hlh⟩ := hloop x hx
    exact ⟨l, hl, hls, hinj x (hlh.trans (hhC x).symm)⟩

/-- **The fibre class of a side of a level**: a side is injective and its frontier is a closed
part of that of the level with a set in which the fibre has simple loops. -/
theorem IsSeifertLevel.exists_fibreClass_side {u : ℕ} {P S A A' T : Set E3}
    {hP : ∀ x : P, FundamentalGroup P x} (hPl : IsSeifertLevel u P hP) (hSP : S ⊆ P)
    (hScl : IsClosed S) (hSc : IsPathConnected S) (hne : (frontier S).Nonempty) (hA : IsClosed A)
    (hA' : IsClosed A') (hdis : Disjoint A A') (hfP : frontier P = A ∪ A')
    (hfS : frontier S = A ∪ T)
    (hinj : ∀ x : S, Injective (FundamentalGroup.map
      (⟨inclusion hSP, continuous_inclusion hSP⟩ : C(S, P)) x))
    (hloop : ∀ y : P, (y : E3) ∈ T → ∃ l : Path y y,
      (∀ s, (l s : E3) ∈ T) ∧ InjOn l {s | (s : ℝ) < 1} ∧ fromPath (qmk l) = hP y) :
    ∃ hS : ∀ x : S, FundamentalGroup S x, IsFibreClass S hS ∧ ∀ x,
      FundamentalGroup.map (⟨inclusion hSP, continuous_inclusion hSP⟩ : C(S, P)) x (hS x) =
        hP (inclusion hSP x) := by
  refine hPl.isFibreClass.exists_restrict hSP hSc hne hScl hinj fun x hx => ?_
  have hAS : A ⊆ S := fun z hz => hScl.frontier_subset (hfS.superset (Or.inl hz))
  have hTS : T ⊆ S := fun z hz => hScl.frontier_subset (hfS.superset (Or.inr hz))
  rw [hfS] at hx ⊢
  obtain ⟨l, hlA, hl, hls, hlh⟩ : ∃ l : Path (inclusion hSP x) (inclusion hSP x),
      (∀ s, (l s : E3) ∈ S) ∧ (∀ s, (l s : E3) ∈ A ∪ T) ∧
        InjOn l {s | (s : ℝ) < 1} ∧ fromPath (qmk l) = hP (inclusion hSP x) := by
    rcases hx with hx | hx
    · obtain ⟨l, hl, hls, hlh⟩ :=
        hPl.isFibreClass.exists_loop (inclusion hSP x) (hfP.ge (Or.inl hx))
      have hlA := forall_mem_of_mem_union hA hA' hdis (f := fun s => (l s : E3))
        (continuous_subtype_val.comp l.continuous) (by rw [l.source]; exact hx)
        fun s => hfP.subset (hl s)
      exact ⟨l, fun s => hAS (hlA s), fun s => Or.inl (hlA s), hls, hlh⟩
    · obtain ⟨l, hl, hls, hlh⟩ := hloop (inclusion hSP x) hx
      exact ⟨l, fun s => hTS (hl s), fun s => Or.inr (hl s), hls, hlh⟩
  refine ⟨⟨⟨fun s => ⟨l s, hlA s⟩, by fun_prop⟩, Subtype.ext (congrArg Subtype.val l.source :),
    Subtype.ext (congrArg Subtype.val l.target :)⟩, hl, fun a ha b hb hab => hls ha hb ?_, ?_⟩
  · exact Subtype.ext (congrArg (fun v : S => (v : E3)) hab)
  · rw [← hlh]
    rfl

namespace IsCollarDrilled

variable {X : Set E3} {h : ∀ x : X, FundamentalGroup X x} {t N u B : ℕ}
  {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ} {χ : ℂ → E3} {d : E3 → ℂ} {τ : SolidTori 1}
  {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y} {T V C : Set E3}

/-- **The split level of a cabling split** whose inner side is a solid torus and whose outer side
is injective, the fibre having simple loops in the torus. -/
theorem exists_solidSplit (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (hincl : ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
        h (Set.inclusion sdiff_subset y))
    (hs : IsCablingSplit B X τ T V C) (hirrV : Manifold3.IsIrreducible V)
    (hirrC : Manifold3.IsIrreducible C) (eV : V ≃ₜ Canon.SolidTorus)
    (hinj : ∀ (hCY : C ⊆ X \ τ.openSet) (y : C), Injective (FundamentalGroup.map
      (⟨inclusion hCY, continuous_inclusion hCY⟩ : C(C, ↥(X \ τ.openSet))) y))
    (hloop : ∀ y : ↥(X \ τ.openSet), (y : E3) ∈ T → ∃ l : Path y y,
      (∀ s, (l s : E3) ∈ T) ∧ InjOn l {s | (s : ℝ) < 1} ∧ fromPath (qmk l) = hY y) :
    ∃ hV hC, IsSolidSplit B X h V C hV hC := by
  have hXc := hX.polyhedron.isCompact.isClosed
  have hVcl := hs.polyhedronV.isClosed
  have hCcl := hs.polyhedronC.isClosed
  have hVX : V ⊆ X := hs.union ▸ subset_union_left
  have hCX : C ⊆ X := hs.union ▸ subset_union_right
  have hTV : T ⊆ V := hs.inter ▸ inter_subset_left
  have hTC : T ⊆ C := hs.inter ▸ inter_subset_right
  have hTY : T ⊆ X \ τ.openSet := hs.subset_interior.trans interior_subset
  have hCY : C ⊆ X \ τ.openSet := fun z hz => ⟨hCX hz, fun hzτ =>
    (interior_subset (hs.subset_interior (hs.inter ▸
      ⟨interior_subset (hs.tube_subset (subset_closure hzτ)), hz⟩))).2 hzτ⟩
  have hTint : T ⊆ interior X := hs.subset_interior.trans (interior_mono sdiff_subset)
  have hdT : Disjoint (frontier X) T := disjoint_left.2 fun z hz hzT => hz.2 (hTint hzT)
  have hTcl : IsClosed T := hs.inter ▸ hVcl.inter hCcl
  have hfrC : frontier X ⊆ C := fun z hz => hCcl.frontier_subset (hs.frontierC.ge (Or.inl hz))
  have hVint : V ⊆ interior X := fun z hz => by
    by_contra hzi
    have hzf : z ∈ frontier X := ⟨subset_closure (hVX hz), hzi⟩
    exact disjoint_left.1 hdT hzf (hs.inter ▸ ⟨hz, hfrC hzf⟩)
  -- the torus
  obtain ⟨eT⟩ : Nonempty (T ≃ₜ Circle × Circle) := by
    obtain ⟨⟨e, he, -, heT⟩, -⟩ := hs.isInnerTorus
    have hr : range (fun p : Circle × Circle => (e (p, 0) : E3)) = T := by
      rw [show (fun p : Circle × Circle => (e (p, 0) : E3)) =
        Subtype.val ∘ fun p => e (p, 0) from rfl, range_comp, heT, Subtype.image_preimage_coe,
        inter_eq_right.2 hTY]
    exact ⟨((Homeomorph.setCongr hr.symm).trans (IsEmbedding.subtypeVal.comp
      (he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))).toHomeomorph.symm)⟩
  have hTconn : IsPreconnected T := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace T := eT.symm.surjective.connectedSpace eT.symm.continuous
    exact (isConnected_iff_connectedSpace.2 this).isPreconnected
  obtain ⟨z₀, hz₀⟩ : T.Nonempty := ⟨_, (eT.symm (1, 1)).2⟩
  have := isConnected_iff_connectedSpace.1 hs.isConnectedV
  have := hs.manifoldV.pathConnectedSpace
  -- the solid torus
  let ιV : C(V, X) := ⟨inclusion hVX, continuous_inclusion hVX⟩
  have hloopV : ∀ x : V, (x : E3) ∈ frontier V → ∃ l : Path x x,
      (∀ s, (l s : E3) ∈ frontier V) ∧ InjOn l {s | (s : ℝ) < 1} ∧
        FundamentalGroup.map ιV x (fromPath (qmk l)) = h (ιV x) := fun x hx => by
    rw [hs.frontierV] at hx ⊢
    obtain ⟨l, hl, hls, hlh⟩ := hloop ⟨x, hTY hx⟩ hx
    refine ⟨⟨⟨fun s => ⟨l s, hTV (hl s)⟩, by fun_prop⟩,
      Subtype.ext (congrArg Subtype.val l.source :),
      Subtype.ext (congrArg Subtype.val l.target :)⟩, hl, fun a ha b hb hab => hls ha hb ?_, ?_⟩
    · exact Subtype.ext (congrArg (fun v : V => (v : E3)) hab)
    · refine Eq.trans ?_ (hincl ⟨x, hTY hx⟩)
      rw [← hlh]
      rfl
  have hVinj : ∀ v : V, Injective (FundamentalGroup.map ιV v) := fun v => by
    have : SimplyConnectedSpace Canon.ClosedDisc :=
      Metric.simplyConnectedSpace_closedBall 0 zero_le_one
    let f : FundamentalGroup V v ≃* Multiplicative ℤ :=
      (MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph eV v)).trans
        (FundamentalGroup.circleProdEquiv (eV v).1 (eV v).2)
    obtain ⟨l, -, -, hl⟩ := hloopV ⟨z₀, hTV hz₀⟩ (hs.frontierV.ge hz₀)
    let p : Path (⟨z₀, hTV hz₀⟩ : V) v := PathConnectedSpace.somePath _ _
    refine injective_of_cyclic f _ (g := fundamentalGroupMulEquivOfPath p (fromPath (qmk l))) ?_
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hl, hX.isFibreClass.natural]
    exact hX.isFibreClass.infinite _
  obtain ⟨hV, hVf, hVmap⟩ := hX.isFibreClass.exists_restrict hVX
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
    ⟨z₀, hs.frontierV.ge hz₀⟩ hVcl hVinj hloopV
  -- the outer side
  have := isConnected_iff_connectedSpace.1 hs.isConnectedC
  have := hs.manifoldC.pathConnectedSpace
  have hfrY := frontier_drilled hXc hd.closure_subset
  have hdisτ : Disjoint (frontier X) (frontier τ.openSet) :=
    (disjoint_frontier_closure_openSet hd.closure_subset).mono_right frontier_subset_closure
  obtain ⟨hC, hCf, hCmap⟩ := hYl.exists_fibreClass_side hCY hCcl
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
    ⟨z₀, hs.frontierC.ge (Or.inr hz₀)⟩ isClosed_frontier isClosed_frontier hdisτ hfrY hs.frontierC
    (hinj hCY) hloop
  refine ⟨hV, hC,
    { union_eq := hs.union
      inter_eq := hs.inter.trans hs.frontierV.symm
      subset_interior := hVint
      frontier_right := by rw [hs.frontierC, hs.frontierV]
      level_left := ⟨hs.polyhedronV, hs.isConnectedV, hirrV, hs.manifoldV, fun z hz => ?_, hVf⟩
      level_right := ⟨hs.polyhedronC, hs.isConnectedC, hirrC, hs.manifoldC, fun z hz => ?_, hCf⟩
      solidTorus := ⟨eV⟩
      map_left := fun _ v => hVmap v
      map_right := fun hCX' v => ?_ }⟩
  · rw [hs.frontierV] at hz ⊢
    exact ⟨(Homeomorph.setCongr (hTconn.connectedComponentIn hz)).trans eT⟩
  · rw [hs.frontierC] at hz ⊢
    rcases hz with hz | hz
    · rw [connectedComponentIn_union_eq isClosed_frontier hTcl hdT hconn.isPreconnected hz,
        ← hconn.isPreconnected.connectedComponentIn hz]
      exact hX.tori z hz
    · rw [union_comm, connectedComponentIn_union_eq hTcl isClosed_frontier hdT.symm hTconn hz]
      exact ⟨eT⟩
  · refine Eq.trans ?_ (hincl (inclusion hCY v))
    rw [← hCmap v]
    exact FundamentalGroup.map_comp_apply
      (⟨inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X))
      ⟨inclusion hCY, continuous_inclusion hCY⟩ v (hC v)

end IsCollarDrilled

end LowDimensionalTopology.Tower

end

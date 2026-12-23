/-
A side with free fundamental groups: compressing bands and cuts along disc systems.
-/
import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Canon.Bridge.Proofs.Waldhausen.LevelDiscs
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Bridge.Proofs.Waldhausen.ReducingCut
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscInjective
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# A side with free fundamental groups

A closed surface component other than a sphere has a group that is not free, so its map to a side
with free groups kills an essential loop, and the disc theorem gives an essential band that is null
in the side.  Cutting along a disc system keeps the groups free, a cut being injective on them.

## Main results

* `WaldhausenSphere.exists_band_of_free`: a compressing band of a free side.
* `WaldhausenSphere.DiscSystem.isFreeGroup_of_isCut`: the cut side is free.
-/

open Set Metric Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] {k : N → ℝ}

/-- If the surface has an essential loop and a side has free groups, then some essential band
bounds a singular disc in that side. -/
theorem exists_band_of_free [CompactSpace N] (o : ManifoldOrientation (𝓡 3) N)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hfree : ∀ x : {x // 0 ≤ k x}, IsFreeGroup (FundamentalGroup {x // 0 ≤ k x} x))
    (hloop : ∃ γ : C(Circle, {x // k x = 0}), ¬ γ.Nullhomotopic) :
    ∃ a : Band k, a.IsEssential ∧ a.IsNullIn {x | 0 ≤ k x} := by
  obtain ⟨γ, hγ⟩ := hloop
  obtain ⟨m⟩ := nonempty_levelModel o hk hreg
  set φ : m.surface.carrier ≃ₜ {x // k x = 0} := m.zeroHomeomorph
  set y₀ := φ.symm (γ 1)
  set S := connectedComponent y₀
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  have hSo : IsOpen S := isOpen_connectedComponent
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace S := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hS : IsTopologicalManifoldWithBoundary 2 S :=
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace).of_isOpenEmbedding hSo.isOpenEmbedding_subtypeVal
  have hint : manifoldInterior 2 S = univ := eq_univ_of_forall fun y =>
    (OpenPartialHomeomorph.mem_manifoldInterior_iff
      (hSo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) (by simp)).2
      (manifoldInterior_eq_univ_of_chartedSpace.ge (mem_univ _))
  have : ConnectedSpace Circle :=
    Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hmem : ∀ u, φ.symm (γ u) ∈ S := fun u =>
    (isPreconnected_range (φ.symm.continuous.comp γ.continuous)).subset_connectedComponent
      (mem_range_self 1) (mem_range_self u)
  let ι : C(S, {x // k x = 0}) := ⟨fun y => φ y, φ.continuous.comp continuous_subtype_val⟩
  let γ' : C(Circle, S) :=
    ⟨fun u => ⟨φ.symm (γ u), hmem u⟩, (φ.symm.continuous.comp γ.continuous).subtype_mk _⟩
  have hne : ¬ IsFreeGroup (FundamentalGroup S (γ' 1)) := fun _ => by
    obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_isFreeGroup hS
      (manifoldBoundary_eq_empty_iff.2 hint) (γ' 1)
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
    have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
    have hn := (nullhomotopic_of_simplyConnectedSpace γ').comp_right ι
    rw [show ι.comp γ' = γ from ContinuousMap.ext fun u => φ.apply_symm_apply (γ u)] at hn
    exact hγ hn
  let j : C(S, {x // 0 ≤ k x}) :=
    ⟨fun y => ⟨(φ y : N), (φ y).2.ge⟩,
      (continuous_subtype_val.comp (φ.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨δ, -, hδ, hjδ⟩ := exists_circleMap_of_not_injective j (x := γ' 1) fun hinj => hne
    (have := hfree (j (γ' 1)); isFreeGroup_of_injective _ hinj)
  obtain ⟨F, hF, hF0, hFδ⟩ :=
    (nullhomotopic_iff_exists_disc (Z := {x | 0 ≤ k x}) (j.comp δ)).1 hjδ
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, k (F z) = 0 := fun z hz =>
    (congrArg k (hFδ ⟨z, hz⟩)).trans (φ (δ ⟨z, hz⟩)).2
  have hess : ¬ ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧
      MapsTo F' (closedBall 0 1) {x | k x = 0} ∧ EqOn F' F (sphere 0 1) := by
    rintro ⟨F', hF', hF'0, hF'F⟩
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    let G : closedBall (0 : ℂ) 1 → m.surface.carrier := fun z => φ.symm ⟨F' z, hF'0 z.2⟩
    have hG : Continuous G := φ.symm.continuous.comp
      ((hF'.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _)
    have hGδ : ∀ u : Circle, G (Circle.toClosedBall u) = δ u := fun u =>
      φ.symm_apply_eq.2 (Subtype.ext ((hF'F u.2).trans (hFδ u)))
    have hGS : ∀ z, G z ∈ S := fun z => by
      rw [show S = connectedComponent (G (Circle.toClosedBall 1)) from
        connectedComponent_eq ((hGδ 1).symm ▸ (δ 1).2)]
      exact (isPreconnected_range hG).subset_connectedComponent (mem_range_self _)
        (mem_range_self z)
    exact hδ ((Circle.nullhomotopic_iff_exists_extension_closedBall δ).2
      ⟨⟨fun z => ⟨G z, hGS z⟩, hG.subtype_mk _⟩, fun u => Subtype.ext (hGδ u)⟩)
  have hcl : IsClosed {x | k x = 0 ∧ k x ≠ 0} := by simp
  obtain ⟨D⟩ := exists_levelDisc hk hreg hk.continuous (fun _ hx => hx) hcl isOpen_univ hF hF0
    (fun z hz => ⟨hrim z hz, mem_univ _⟩) hess
  obtain ⟨a, ha, ha0, -⟩ := D.exists_band hk hreg (fun _ hx => hx) hcl isOpen_univ
  exact ⟨a, ha, ha0⟩

namespace DiscSystem

omit [IsManifold (𝓡 3) ∞ N] in
/-- A cut along a system is a cut along any of its discs after cutting along the others. -/
theorem isHandleCut_of_isCut {g g₁ : N → ℝ} (D : DiscSystem k) (hg : D.IsCut g) {n : ℕ}
    (f : Fin n → Fin D.card) (hf : Injective f) (hg₁ : (D.restrict f hf).IsCut g₁)
    {i : Fin D.card} (hcov : ∀ j, j = i ∨ j ∈ range f) (hi : i ∉ range f) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N,
      IsMeridianChart g₁ e ∧ IsHandleCut g₁ e (D.height i) g := by
  set D' := D.restrict f hf
  set τ := D.height i
  have hdisj : Disjoint (D.chart i '' slab τ) D'.slabs :=
    disjoint_iUnion_right.2 fun j => D.pairwise_disjoint fun he => hi ⟨j, he.symm⟩
  have hsl : ∀ x, x ∉ D.chart i '' slab τ → x ∉ D'.slabs → x ∉ D.slabs := fun x h₁ h₂ hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rcases hcov j with rfl | ⟨l, rfl⟩
    exacts [h₁ hj, h₂ (mem_iUnion.2 ⟨l, hj⟩)]
  set U : Set (ℂ × ℝ) := (D.chart i).source ∩ D.chart i ⁻¹' D'.slabsᶜ
  have hU : IsOpen U := (D.chart i).isOpen_inter_preimage
    (isClosed_iUnion_of_finite D'.isClosed_slab).isOpen_compl
  have hslU : slab τ ⊆ U := fun p hp =>
    ⟨D.slab_subset i hp, disjoint_left.1 hdisj (mem_image_of_mem _ hp)⟩
  have hdU : closedBall 0 1 ×ˢ {0} ⊆ U := fun p hp => hslU
    ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hp.1,
      by rw [mem_singleton_iff.1 hp.2]; simp [τ, (D.height_pos i).le]⟩
  have he := D.restr_isMeridianChart hU hdU (f := g₁)
    fun p _ hp => ⟨hg₁.pos_iff _ hp.2, hg₁.eq_zero_iff _ hp.2⟩
  have hoff : ∀ p ∈ U, p ∉ slab τ → D.chart i p ∉ D.slabs := fun p hp hn =>
    hsl _ (fun ⟨q, hq, hqp⟩ =>
      hn ((D.chart i).injOn (D.slab_subset i hq) hp.1 hqp ▸ hq)) hp.2
  refine ⟨_, he, D.height_pos i, fun p hp => ⟨D.slab_subset i hp, hslU hp⟩, hg.contMDiff,
    hg.regular, fun p hp => ?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show 0 < g (D.chart i p) ↔ _
    by_cases hn : p ∈ slab τ
    · exact hg.pos_iff_chart i p hn
    · exact ((hg.pos_iff _ (hoff p hp.2 hn)).trans
        ((D.isMeridianChart i).pos_iff p hp.1)).trans
        (handleModel_iff_of_notMem (D.height_pos i) hn).1.symm
  · show g (D.chart i p) = 0 ↔ _
    by_cases hn : p ∈ slab τ
    · exact hg.eq_zero_iff_chart i p hn
    · exact ((hg.eq_zero_iff _ (hoff p hp.2 hn)).trans
        ((D.isMeridianChart i).eq_zero_iff p hp.1)).trans
        (handleModel_iff_of_notMem (D.height_pos i) hn).2.symm
  · rcases D'.notMem_slabs_or x with h₁ | ⟨j, p, hp, rfl⟩
    · exact (hg.pos_iff x (hsl x hx h₁)).trans (hg₁.pos_iff x h₁).symm
    · exact (hg.pos_iff_chart (f j) p hp).trans (hg₁.pos_iff_chart j p hp).symm
  · rcases D'.notMem_slabs_or x with h₁ | ⟨j, p, hp, rfl⟩
    · exact (hg.eq_zero_iff x (hsl x hx h₁)).trans (hg₁.eq_zero_iff x h₁).symm
    · exact (hg.eq_zero_iff_chart (f j) p hp).trans (hg₁.eq_zero_iff_chart j p hp).symm

/-- Cutting along a system keeps the groups of the open side free. -/
theorem isFreeGroup_pos_of_isCut (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hfree : ∀ x : {x // 0 < k x}, IsFreeGroup (FundamentalGroup {x // 0 < k x} x))
    (D : DiscSystem k) {g : N → ℝ} (hg : D.IsCut g) (x : {x // 0 < g x}) :
    IsFreeGroup (FundamentalGroup {x // 0 < g x} x) := by
  induction hn : D.card generalizing D g with
  | zero =>
    have : IsEmpty (Fin D.card) := hn ▸ Fin.isEmpty
    exact isFreeGroup_of_homotopyEquiv ((Homeomorph.refl N).subtype fun y =>
      hg.pos_iff y (by simp [slabs])).toHomotopyEquiv x hfree
  | succ n ih =>
    let f : Fin n → Fin D.card := fun j => Fin.cast hn.symm j.succ
    have hf : Injective f := fun a b hab =>
      Fin.succ_injective n (Fin.cast_injective hn.symm hab)
    obtain ⟨g₁, hg₁⟩ := (D.restrict f hf).exists_isCut hk hreg
    obtain ⟨e, he, hc⟩ := D.isHandleCut_of_isCut hg f hf hg₁ (i := Fin.cast hn.symm 0)
      (fun j => (Fin.eq_zero_or_eq_succ (Fin.cast hn j)).imp
        (fun hj => Fin.ext (by simpa using congrArg Fin.val hj))
        fun ⟨l, hl⟩ => ⟨l, Fin.ext (by simpa [f] using (congrArg Fin.val hl).symm)⟩)
      fun ⟨l, hl⟩ => Fin.succ_ne_zero l (Fin.cast_injective hn.symm hl)
    have := ih (D.restrict f hf) hg₁ ⟨x, hc.pos_of_pos he x.2⟩ rfl
    exact isFreeGroup_of_injective _ (hc.fundamentalGroup_map_injective he x)

/-- Cutting along a system keeps the groups of the side free. -/
theorem isFreeGroup_of_isCut [CompactSpace N] (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hfree : ∀ x : {x // 0 ≤ k x}, IsFreeGroup (FundamentalGroup {x // 0 ≤ k x} x))
    (D : DiscSystem k) {g : N → ℝ} (hg : D.IsCut g) (x : {x // 0 ≤ g x}) :
    IsFreeGroup (FundamentalGroup {x // 0 ≤ g x} x) := by
  have hside : ∀ {f : N → ℝ}, Continuous f → IsCompact {y | 0 ≤ f y} := fun hf =>
    (isClosed_le continuous_const hf).isCompact
  exact isFreeGroup_of_pos ⟨hg.contMDiff, hg.regular, hside hg.contMDiff.continuous⟩
    (fun y => isFreeGroup_pos_of_isCut hk hreg
      (isFreeGroup_pos_of_nonneg ⟨hk, hreg, hside hk.continuous⟩ hfree) D hg y) x

end DiscSystem

end WaldhausenSphere

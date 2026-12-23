/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.LatticeState
import Canon.Lemmas.ComplementaryLemmas.HQFT.GaugeOrbit
import Canon.Lemmas.CWComplex.ThreeManifoldDim

/-!
# The blocks of the lattice map as sums over the gauge group

The characteristic enriched systems on a surface that extend given systems on its boundary form one
orbit of the group `F` of gauge transformations that are trivial on the boundary.  So the block of
the lattice map is the sum, over `γ` in `F`, of the amplitudes of the systems `(ω, γ g)`, for any
one of the extensions `(ω, g)`.  If every component of the surface has boundary, `F` acts freely,
and the block is the sum of the amplitudes of all extensions.

## Main results

* `ComplementaryLemmas.extendsEnriched_smulEnriched`, `ComplementaryLemmas.exists_eq_smulEnriched`: the
  extensions are an orbit.
* `ComplementaryLemmas.latticeBlock_eq_finsum_smulEnriched`: the block is a sum over the gauge group.
* `ComplementaryLemmas.latticeBlock_eq_finsum`: with boundary in every component, the block is the sum over
  the extensions.
-/

open Set Metric Topology Topology.CWComplex HQFT
open ComplementaryLemmas.GaugeOrbit

universe u v

noncomputable section

namespace ComplementaryLemmas

section Edges

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [CWComplex (univ : Set Y)]
  [CWComplex (univ : Set Z)] {j : Y → Z} {ε : OrientedEdge (univ : Set Z)}
  {ε₀ : OrientedEdge (univ : Set Y)}

/-- The source of the image of an edge is the image of its source. -/
theorem src_of_isEdgeImage (h : IsEdgeImage j ε ε₀) : (ε.src : Z) = j ε₀.src := by
  obtain ⟨σ, -, h0, -, h⟩ := h
  simpa only [Path.source, h0] using h 0

/-- The target of the image of an edge is the image of its target. -/
theorem tgt_of_isEdgeImage (h : IsEdgeImage j ε ε₀) : (ε.tgt : Z) = j ε₀.tgt := by
  obtain ⟨σ, -, -, h1, h⟩ := h
  simpa only [Path.target, h1] using h 1

/-- The interior of the traversal of an oriented edge is the open edge. -/
theorem path_image_Ioo {T : Type*} [TopologicalSpace T] {C : Set T} [CWComplex C]
    (ε : OrientedEdge C) : ε.path '' Ioo 0 1 = openCell 1 ε.1 := by
  have hball (u : ℝ) : (fun _ : Fin 1 => u) ∈ ball (0 : Fin 1 → ℝ) 1 ↔ u ∈ Ioo (-1) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact (forall_const _).trans abs_lt
  have h (e : cell C 1) : edgeTraversal e '' Ioo 0 1 = openCell 1 e := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
      have h0' : (0 : ℝ) < t := h0
      have h1' : (t : ℝ) < 1 := h1
      exact ⟨_, (hball _).2 ⟨by linarith, by linarith⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u, rfl⟩ : ∃ u, w = fun _ => u := ⟨w 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      obtain ⟨h0, h1⟩ := (hball u).1 hw
      refine ⟨⟨(u + 1) / 2, by linarith, by linarith⟩, ⟨?_, ?_⟩, ?_⟩
      · exact show (0 : ℝ) < (u + 1) / 2 by linarith
      · exact show (u + 1) / 2 < (1 : ℝ) by linarith
      · exact congrArg (map 1 e) (funext fun _ => show 2 * ((u + 1) / 2) - 1 = u by ring)
  obtain ⟨e, _ | _⟩ := ε
  · refine Eq.trans (Subset.antisymm ?_ ?_) (h e)
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨unitInterval.symm t, ⟨unitInterval.symm_one ▸ unitInterval.symm_lt_symm.2 ht.2,
        unitInterval.symm_zero ▸ unitInterval.symm_lt_symm.2 ht.1⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨unitInterval.symm t, ⟨unitInterval.symm_one ▸ unitInterval.symm_lt_symm.2 ht.2,
        unitInterval.symm_zero ▸ unitInterval.symm_lt_symm.2 ht.1⟩,
        congrArg (edgeTraversal e) (unitInterval.symm_symm t)⟩
  · exact h e

/-- A point whose image is a vertex is a vertex, for a map that sends every edge to an edge of the
complex. -/
theorem mem_vertices_of_isEdgeImage (hY : ∀ n, 1 < n → IsEmpty (cell (univ : Set Y) n))
    (hj : ∀ e : cell (univ : Set Y) 1, ∃ b, ∃ ε : OrientedEdge (univ : Set Z),
      IsEdgeImage j ε (e, b)) {y : Y} (hy : j y ∈ vertices (univ : Set Z)) :
    y ∈ vertices (univ : Set Y) := by
  obtain ⟨n, e, he⟩ := mem_iUnion₂.1 (show y ∈ ⋃ (n) (e : cell (univ : Set Y) n), openCell n e by
    rw [CWComplex.iUnion_openCell_eq_complex]; trivial)
  rcases lt_trichotomy n 1 with hn | rfl | hn
  · obtain rfl : n = 0 := by omega
    exact mem_iUnion.2 ⟨e, openCell_subset_closedCell 0 e he⟩
  · obtain ⟨b, ε, σ, -, h0, h1, h⟩ := hj e
    rw [show e = ((e, b) : OrientedEdge (univ : Set Y)).1 from rfl, ← path_image_Ioo] at he
    obtain ⟨t, ht, rfl⟩ := he
    obtain ⟨s, rfl⟩ : ∃ s, σ s = t := by
      obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 σ.continuous
        (show t ∈ Icc (σ 0) (σ 1) by rw [h0, h1]; exact ⟨ht.1.le, ht.2.le⟩)
      exact ⟨s, hs⟩
    have hs : s ∈ Ioo (0 : unitInterval) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.2 fun hs => ht.1.ne' (hs ▸ h0),
        unitInterval.lt_one_iff_ne_one.2 fun hs => ht.2.ne (hs ▸ h1)⟩
    rw [← h] at hy
    obtain ⟨w, hw, hws⟩ : (ε.path s : Z) ∈ openCell 1 ε.1 :=
      path_image_Ioo ε ▸ mem_image_of_mem _ hs
    exact absurd (mem_sphere_of_map_eq_vertex (v := ⟨_, hy⟩) one_ne_zero
      (ball_subset_closedBall hw) hws.symm) fun h' =>
        (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 h')
  · exact (hY n hn).elim e

end Edges

section Boundary

variable {X : Type v} [TopologicalSpace X] {x : X} {M : XManifold.{u} X x 1}
  [CWComplex (univ : Set M.M)] {T G : Type*} [TopologicalSpace T] [T2Space T]
  [CWComplex (univ : Set T)]
  [Group G]

/-- A curve has no cells of dimension above one. -/
theorem isEmpty_cell_of_one_lt (n : ℕ) (hn : 1 < n) : IsEmpty (cell (univ : Set M.M) n) :=
  RelCWComplex.isEmpty_cell_of_forall_exists_injOn (d := 1) (fun y _ =>
    ⟨_, (chartAt (EuclideanSpace ℝ (Fin 1)) y).open_source, mem_chart_source _ y, _,
      (chartAt (EuclideanSpace ℝ (Fin 1)) y).continuousOn,
      (chartAt (EuclideanSpace ℝ (Fin 1)) y).injOn⟩) n hn

/-- A gauge transformation between two systems that agree on the edges of a curve is trivial at the
vertices of the curve if it is trivial at the base points. -/
theorem eq_one_of_isEdgeImage (hM : M.IsCWDecomposition) {j : M.M → T}
    {B : BaseVertices (univ : Set T)} (γ : gaugeGroup (univ : Set T) G B) (g : PiSystem (univ : Set T) G)
    (hB : ∀ v : vertices (univ : Set T), (v : T) ∈ j '' M.basepoints → γ.1 v = 1)
    (g₀ : PiSystem (univ : Set M.M) G)
    (hj : ∀ e : cell (univ : Set M.M) 1, ∃ b, ∃ ε : OrientedEdge (univ : Set T),
      IsEdgeImage j ε (e, b) ∧ g ε = g₀ (e, b) ∧ transform γ g ε = g₀ (e, b))
    (v : vertices (univ : Set T)) (hv : (v : T) ∈ range j) : γ.1 v = 1 := by
  classical
  have hjv (e : cell (univ : Set M.M) 1) : ∃ b, ∃ ε : OrientedEdge (univ : Set T),
      IsEdgeImage j ε (e, b) :=
    let ⟨b, ε, h, _⟩ := hj e
    ⟨b, ε, h⟩
  let γ₀ : gaugeGroup (univ : Set M.M) G {p | (p : M.M) ∈ M.basepoints} :=
    ⟨fun p => if h : j p ∈ vertices (univ : Set T) then γ.1 ⟨_, h⟩ else 1, fun p hp => by
      refine Subgroup.mem_bot.2 ?_
      dsimp only
      split_ifs with h
      · exact hB _ ⟨p, hp, rfl⟩
      · rfl⟩
  have hγ₀ {p : vertices (univ : Set M.M)} {v : vertices (univ : Set T)} (h : (v : T) = j p) :
      γ₀.1 p = γ.1 v := by
    obtain ⟨v, hv⟩ := v
    obtain rfl : v = j p := h
    exact dif_pos hv
  have hfix : γ₀ • ⇑g₀ = ⇑g₀ := by
    refine congrArg DFunLike.coe (PiSystem.ext (g := transform γ₀ g₀) fun ε => ?_)
    obtain ⟨e, c⟩ := ε
    obtain ⟨b, ε, h, h1, h2⟩ := hj e
    have hb : transform γ₀ g₀ (e, b) = g₀ (e, b) := by
      rw [← h2]
      change γ₀.1 _ * _ * (γ₀.1 _)⁻¹ = γ.1 _ * _ * (γ.1 _)⁻¹
      rw [hγ₀ (src_of_isEdgeImage h), hγ₀ (tgt_of_isEdgeImage h), h1]
    by_cases hc : c = b
    · exact hc ▸ hb
    · rw [Bool.eq_not.2 hc]
      exact ((transform γ₀ g₀).map_rev (e, b)).trans
        ((congrArg _ hb).trans (g₀.map_rev (e, b)).symm)
  have h1 : γ₀ = 1 := eq_one_of_smul_eq_self (fun p => by
    obtain ⟨b, ⟨hb, hbp⟩, -⟩ := M.existsUnique_basepoint p
    exact ⟨⟨b, hM.basepoints_subset hb⟩, hb,
      connectedComponent_eq hbp ▸ mem_connectedComponent⟩) hfix
  obtain ⟨y, hy⟩ := hv
  have hyv := mem_vertices_of_isEdgeImage isEmpty_cell_of_one_lt hjv (y := y) (hy ▸ v.2)
  rw [← hγ₀ (p := ⟨y, hyv⟩) hy.symm, h1]
  rfl

end Boundary

section Extensions

variable {X : Type v} [TopologicalSpace X] {x : X} {W : XSurface.{u} X x}
  [CWComplex (univ : Set W.W)] [CWComplex (univ : Set W.xBase₀.M)]
  [CWComplex (univ : Set W.xBase₁.M)] {d₀ : W.xBase₀.OrientedCWDecomposition}
  {d₁ : W.xBase₁.OrientedCWDecomposition} {m : ℕ} {P : W.FlagPresentation d₀.k m d₁.k}
  {s₀ : W.xBase₀.CharacteristicEnrichedSystem} {s₁ : W.xBase₁.CharacteristicEnrichedSystem}
  {s s' : EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices}

variable (W) in
/-- The group of gauge transformations of a surface that are trivial on its boundary. -/
abbrev BoundaryGauge : Type _ :=
  gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
    (Subtype.val ⁻¹' (range W.incl₀ ∪ range W.incl₁))

/-- A gauge transformation of an enriched system that is trivial on the boundary. -/
def smulEnriched (γ : BoundaryGauge W)
    (s : EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices) :
    EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices where
  ω := s.ω
  system := transform γ s.system

omit [CWComplex (univ : Set W.xBase₀.M)] [CWComplex (univ : Set W.xBase₁.M)] in
/-- A gauge transformation that is trivial on the boundary keeps the value at an edge that joins two
vertices of the boundary. -/
theorem transform_apply (γ : BoundaryGauge W)
    (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) {ε : OrientedEdge (univ : Set W.W)}
    (h1 : (ε.src : W.W) ∈ range W.incl₀ ∪ range W.incl₁)
    (h2 : (ε.tgt : W.W) ∈ range W.incl₀ ∪ range W.incl₁) : transform γ g ε = g ε := by
  change γ.1 _ * _ * (γ.1 _)⁻¹ = _
  rw [show γ.1 ε.src = 1 from γ.2 _ h1, show γ.1 ε.tgt = 1 from γ.2 _ h2, one_mul, inv_one, mul_one]

omit [CWComplex (univ : Set W.W)] [CWComplex (univ : Set W.xBase₀.M)]
  [CWComplex (univ : Set W.xBase₁.M)] in
/-- The base points of a surface lie on its boundary. -/
theorem basepoints_subset_range : W.basepoints ⊆ range W.incl₀ ∪ range W.incl₁ :=
  union_subset_union (image_subset_range _ _) (image_subset_range _ _)

/-- A gauge transformation that is trivial on the boundary sends extensions to extensions. -/
theorem extendsEnriched_smulEnriched (hs : P.ExtendsEnriched s₀ s₁ s) (γ : BoundaryGauge W) :
    P.ExtendsEnriched s₀ s₁ (smulEnriched γ s) := by
  obtain ⟨⟨hP₀, hP₁⟩, h₀, h₁, hω₀, hω₁, f, hf, hfW⟩ := hs
  obtain ⟨E, hE⟩ := P.isCWDecomposition.boundary_subcomplex
  obtain ⟨f', ⟨F⟩, g', hg', hg'γ⟩ := exists_homotopicRel_of_smul hf γ E fun v hv =>
    γ.2 v (show (v : W.W) ∈ range W.incl₀ ∪ range W.incl₁ from hE ▸ hv)
  obtain rfl : g' = transform γ s.system := DFunLike.coe_injective hg'γ
  have hff' : f.HomotopicRel f' W.basepoints := ⟨F.toHomotopy, fun t y hy =>
    F.prop' t y (.inl (hE.symm ▸ basepoints_subset_range hy))⟩
  refine ⟨⟨hP₀, hP₁⟩, fun i => ?_, fun i => ?_, hω₀, hω₁, f', hg', hff'.symm.trans hfW⟩
  · exact (transform_apply γ _ (.inl ⟨_, (src_of_isEdgeImage (hP₀ i)).symm⟩)
      (.inl ⟨_, (tgt_of_isEdgeImage (hP₀ i)).symm⟩)).trans (h₀ i)
  · have h := transform_apply γ s.system (.inr ⟨_, (src_of_isEdgeImage (hP₁ i)).symm⟩)
      (.inr ⟨_, (tgt_of_isEdgeImage (hP₁ i)).symm⟩)
    exact (inv_injective (((transform γ s.system).map_rev _).symm.trans
      (h.trans (s.system.map_rev _)))).trans (h₁ i)

/-- Any two extensions differ by a gauge transformation that is trivial on the boundary. -/
theorem exists_eq_smulEnriched (hs : P.ExtendsEnriched s₀ s₁ s) (hs' : P.ExtendsEnriched s₀ s₁ s') :
    ∃ γ : BoundaryGauge W, s' = smulEnriched γ s := by
  obtain ⟨⟨hP₀, hP₁⟩, h₀, h₁, hω₀, hω₁, f, hf, hfW⟩ := hs
  obtain ⟨-, h₀', h₁', hω₀', hω₁', f', hf', hfW'⟩ := hs'
  obtain ⟨γ, hγ⟩ := isHomotopic_of_isAssociatedMap (hfW.trans hfW'.symm) (B := W.baseVertices)
    (fun v hv => hv) hf hf'
  have hγ' : s'.system = transform γ s.system := DFunLike.coe_injective hγ.symm
  have hγB (v : vertices (univ : Set W.W)) (hv : (v : W.W) ∈ W.basepoints) : γ.1 v = 1 := γ.2 v hv
  have hF : γ.1 ∈ gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' (range W.incl₀ ∪ range W.incl₁)) := by
    rintro v (hv | hv)
    · refine eq_one_of_isEdgeImage d₀.isCWDecomposition γ s.system (fun v hv => hγB v (.inl hv))
        s₀.1.system (fun e => ?_) v hv
      obtain ⟨i, rfl⟩ := d₀.edge.surjective e
      exact ⟨_, _, hP₀ i, h₀ i, hγ' ▸ h₀' i⟩
    · refine eq_one_of_isEdgeImage d₁.isCWDecomposition γ s.system (fun v hv => hγB v (.inr hv))
        s₁.1.system (fun e => ?_) v hv
      obtain ⟨i, rfl⟩ := d₁.edge.surjective e
      refine ⟨_, _, hP₁ i, ?_, ?_⟩
      · exact (s.system.map_rev _).trans (inv_eq_iff_eq_inv.2 (h₁ i))
      · exact ((transform γ s.system).map_rev _).trans (inv_eq_iff_eq_inv.2 (hγ' ▸ h₁' i))
  refine ⟨⟨γ.1, hF⟩, ?_⟩
  have hω : s'.ω = s.ω := by
    funext b
    obtain ⟨p, hp, hb⟩ | ⟨p, hp, hb⟩ := b.2
    · exact (hω₀' ⟨⟨p, d₀.isCWDecomposition.basepoints_subset hp⟩, hp⟩ b hb.symm).trans
        (hω₀ ⟨⟨p, d₀.isCWDecomposition.basepoints_subset hp⟩, hp⟩ b hb.symm).symm
    · exact (hω₁' ⟨⟨p, d₁.isCWDecomposition.basepoints_subset hp⟩, hp⟩ b hb.symm).trans
        (hω₁ ⟨⟨p, d₁.isCWDecomposition.basepoints_subset hp⟩, hp⟩ b hb.symm).symm
  obtain ⟨ω, g⟩ := s'
  obtain rfl : ω = s.ω := hω
  exact congrArg _ hγ'

/-- A function on a finite group that is constant on the fibres of a map onto `β`, whose fibres are
the cosets of a subgroup, has as its sum a multiple of the sum over `β`. -/
theorem finsum_comp_eq_nsmul {G β A : Type*} [Group G] [Finite G] [AddCommMonoid A] (H : Subgroup G)
    (p : G → β) (hp : Function.Surjective p) (hH : ∀ a b, p a = p b ↔ a⁻¹ * b ∈ H) (S : β → A) :
    ∑ᶠ γ, S (p γ) = (Nat.card G / Nat.card β) • ∑ᶠ b, S b := by
  classical
  let e : G ⧸ H ≃ β := Equiv.ofBijective (Quotient.lift p fun a b h =>
    (hH a b).2 (QuotientGroup.leftRel_apply.1 h))
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((hH a b).1 h)),
      fun b => let ⟨a, ha⟩ := hp b; ⟨Quotient.mk _ a, ha⟩⟩
  have := Fintype.ofFinite G
  have : Finite β := .of_equiv _ e
  have := Fintype.ofFinite β
  have hcard : Nat.card G = Nat.card β * Nat.card H := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H, Nat.card_congr e]
  have : Nonempty β := ⟨p 1⟩
  rw [hcard, Nat.mul_div_cancel_left _ Nat.card_pos, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.smul_sum, ← Finset.sum_fiberwise Finset.univ p]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨a, rfl⟩ := hp b
  rw [Finset.sum_congr rfl fun γ hγ => congrArg S (Finset.mem_filter.1 hγ).2, Finset.sum_const,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine congrArg (· • _) (Nat.card_congr ⟨fun γ => ⟨a⁻¹ * γ.1, (hH _ _).1 γ.2.symm⟩, fun h =>
    ⟨a * h, ((hH _ _).2 (by simp)).symm⟩, fun γ => by simp, fun h => by simp⟩)

variable {π K L : Type*} [Group π] [Finite π] [CommRing K] [Ring L] [Algebra K L]
  {𝒜 : π → Submodule K L}

/-- **The block of the lattice map is a sum over the gauge group**: the sum, over the gauge
transformations `γ` that are trivial on the boundary, of the amplitudes of `(ω, γ g)`, for any one
extension `(ω, g)`. -/
theorem latticeBlock_eq_finsum_smulEnriched (h : IsNonDegenerateAlgebra 𝒜)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π) (hs : P.ExtendsEnriched s₀ s₁ s)
    [Finite (BoundaryGauge W)] :
    XSurface.latticeBlock h P φ s₀ s₁ =
      ∑ᶠ γ : BoundaryGauge W, enrichedAmplitude h P φ s₀ s₁ (smulEnriched γ s) := by
  refine (finsum_comp_eq_nsmul (MulAction.stabilizer (BoundaryGauge W) (⇑s.system))
    (fun γ => (⟨smulEnriched γ s, extendsEnriched_smulEnriched hs γ⟩ :
      {s // P.ExtendsEnriched s₀ s₁ s}))
    (fun ⟨s', hs'⟩ => let ⟨γ, hγ⟩ := exists_eq_smulEnriched hs hs'; ⟨γ, Subtype.ext hγ.symm⟩)
    (fun a b => ?_) fun s' => enrichedAmplitude h P φ s₀ s₁ s'.1).symm
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
  refine ⟨fun h => congrArg (fun s => s.system.toFun) (Subtype.ext_iff.1 h),
    fun h => Subtype.ext ?_⟩
  exact congrArg (EnrichedPiSystem.mk s.ω) (DFunLike.coe_injective h)

/-- **With boundary in every component the block is the sum of the amplitudes of all extensions.**
-/
theorem latticeBlock_eq_finsum (h : IsNonDegenerateAlgebra 𝒜) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (hW : ∀ w : W.W, ∃ b ∈ range W.incl₀ ∪ range W.incl₁, w ∈ connectedComponent b)
    [Finite (BoundaryGauge W)] :
    XSurface.latticeBlock h P φ s₀ s₁ =
      ∑ᶠ s : {s // P.ExtendsEnriched s₀ s₁ s}, enrichedAmplitude h P φ s₀ s₁ s.1 := by
  rcases isEmpty_or_nonempty {s // P.ExtendsEnriched s₀ s₁ s} with h0 | ⟨⟨s, hs⟩⟩
  · rw [XSurface.latticeBlock, finsum_of_isEmpty, nsmul_zero]
  have hbase {M : XManifold.{u} X x 1} {j : M.M → W.W} (hj : Continuous j) (p : M.M)
      (hb : j '' M.basepoints ⊆ W.basepoints) :
      ∃ b : vertices (univ : Set W.W), (b : W.W) ∈ W.basepoints ∧
        connectedComponent (j p) = connectedComponent (b : W.W) := by
    obtain ⟨q, ⟨hq, hqp⟩, -⟩ := M.existsUnique_basepoint p
    have hq' := hb (mem_image_of_mem j hq)
    exact ⟨⟨j q, P.isCWDecomposition.basepoints_subset hq'⟩, hq', connectedComponent_eq
      (hj.image_connectedComponent_subset p (mem_image_of_mem j hqp))⟩
  have hfree (w : vertices (univ : Set W.W)) :
      ∃ b ∈ (Subtype.val ⁻¹' (range W.incl₀ ∪ range W.incl₁) : BaseVertices (univ : Set W.W)),
        (w : W.W) ∈ connectedComponent (b : W.W) := by
    obtain ⟨_, ⟨p, rfl⟩ | ⟨p, rfl⟩, hw⟩ := hW w
    · obtain ⟨b, hb, hbp⟩ := hbase (M := W.xBase₀) W.isClosedEmbedding₀.continuous p
        subset_union_left
      exact ⟨b, basepoints_subset_range hb, hbp ▸ hw⟩
    · obtain ⟨b, hb, hbp⟩ := hbase (M := W.xBase₁) W.isClosedEmbedding₁.continuous p
        subset_union_right
      exact ⟨b, basepoints_subset_range hb, hbp ▸ hw⟩
  let e : BoundaryGauge W ≃ {s // P.ExtendsEnriched s₀ s₁ s} := Equiv.ofBijective
    (fun γ => ⟨smulEnriched γ s, extendsEnriched_smulEnriched hs γ⟩) ⟨fun a b hab => by
      have h1 : a • ⇑s.system = b • ⇑s.system :=
        congrArg (fun s => s.system.toFun) (Subtype.ext_iff.1 hab)
      exact inv_mul_eq_one.1 (eq_one_of_smul_eq_self hfree (by
        rw [mul_smul, inv_smul_eq_iff, h1])),
      fun ⟨s', hs'⟩ => let ⟨γ, hγ⟩ := exists_eq_smulEnriched hs hs'; ⟨γ, Subtype.ext hγ.symm⟩⟩
  have : Finite {s // P.ExtendsEnriched s₀ s₁ s} := .of_equiv _ e
  have : Nonempty {s // P.ExtendsEnriched s₀ s₁ s} := ⟨s, hs⟩
  rw [XSurface.latticeBlock, Nat.card_congr e, Nat.div_self Nat.card_pos, one_smul]

end Extensions

end ComplementaryLemmas

end

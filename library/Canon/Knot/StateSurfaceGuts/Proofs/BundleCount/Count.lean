/-
The Euler characteristic of the bundle part counts the gaps and the pairs of faces.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.BoundaryLoops
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Loops
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.ComponentSpans
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.SeifertCyclic
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Blocks
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Touches.Cycle
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.BlocksFree
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The count of the bundle part

In a submanifold that realises the chords of a prime disc system, the pairs of faces of the strips
and the gaps of the discs make a graph.  The group of a bundle component is that of the closed walks
in one component of the graph, so minus its Euler characteristic is the number of gaps less that of
pairs there.  In a Seifert component the words of the loops are powers of one element, so the two
numbers agree.

Route: Futer–Kalfagianni–Purcell, proof of Proposition 4.18 and Lemma 5.8.  Departure: the rank of
the fundamental group is read off the graph, in place of a spanning family of product discs.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.walkClass`: the components of the graph.
* `SkeinStructure.Guts.DiscSystem.excess`: the number of gaps less that of pairs.

## Main results

* `SkeinStructure.Guts.DiscSystem.excess_eq_neg_eulerCharacteristic`: a bundle component.
* `SkeinStructure.Guts.DiscSystem.excess_eq_zero_of_isSeifertPiece`: a Seifert component.
* `SkeinStructure.Guts.DiscSystem.neg_eulerCharacteristic_intervalBundlePart_eq`: the bundle part.
-/

open Set Topology Metric Manifold3 AlgebraicTopology TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A nontrivial group of powers of one element of a free group is free of rank one. -/
theorem nonempty_mulEquiv_freeGroup_one {α : Type*} {H : Subgroup (FreeGroup α)}
    {g h : FreeGroup α} (hH : H ≤ Subgroup.zpowers g) (hh : h ∈ H) (h1 : h ≠ 1) :
    Nonempty (H ≃* FreeGroup (Fin 1)) := by
  have := Subgroup.isCyclic_of_le hH
  have : Infinite H := Infinite.of_injective (fun n : ℕ => (⟨h, hh⟩ : H) ^ n)
    (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree fun e =>
      h1 (congrArg Subtype.val e)))
  exact ⟨intCyclicMulEquiv.symm.trans FreeGroup.mulEquivIntOfUnique.symm⟩

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Round an annulus of the parabolic part runs a nontrivial walk. -/
theorem exists_mem_gapLoops_ne_one (hX : IsPared P) (hD : D.IsPrime) {a : X}
    (ha : a ∈ parabolic P ∩ D.cut) : ∃ g ∈ D.gapLoops (D.stripFaces a), g ≠ 1 := by
  have := hX.connectedSpace
  have := hX.isManifold.pathConnectedSpace
  obtain ⟨k, A, hA, -, hpar, -, hinj, -⟩ := hX.exists_annuli
  obtain ⟨i, p, rfl⟩ := mem_iUnion.1 (hpar.subset ha.1)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  let l := ((Circle.loop 0 1).prod (Path.refl (0 : I))).map (A i).continuous
  have hl : D.word l ≠ 1 := fun h => not_isOfFinOrder_annulus_loop (hA i) (hinj i) 0
    (D.eq_one_of_word_eq_one h ▸ IsOfFinOrder.one)
  let δ := (PathConnectedSpace.somePath p (Circle.exp 0, (0 : I))).map (A i).continuous
  have hmem : ∀ t, ((δ.trans l).trans δ.symm) t ∈ parabolic P := range_subset_iff.1 <| by
    have hi : range (A i) ⊆ parabolic P := hpar ▸ subset_iUnion (fun i => range (A i)) i
    simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
    exact ⟨⟨fun t => hi (mem_range_self _), fun t => hi (mem_range_self _)⟩,
      fun t => hi (mem_range_self _)⟩
  have h := gapWalk_of_generated hX hD (.parabolic _ hmem)
  rw [pushedFaces_eq_stripFaces ha] at h
  refine ⟨_, h, fun h => hl ?_⟩
  rw [D.word_trans, D.word_trans, D.word_symm] at h
  exact conj_eq_one_iff.1 h

omit [T2Space X] in
/-- Gaps of one disc with the same faces on one side have the same faces on the other. -/
theorem gapFaces_eq_gapFaces (hD : D.IsPrime) {i : Fin m} {b b' : Bool} {j j' : Fin (D.sides i)}
    (h : D.gapFaces i b j = D.gapFaces i b j') : D.gapFaces i b' j = D.gapFaces i b' j' := by
  have hinj := hD.edgeFace_injective i b
  rw [gapFaces, gapFaces] at h ⊢
  rcases pair_eq_pair_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hinj h₁]
  · rw [hinj h₂, ← hinj h₁, pair_comm]

variable (D) in
/-- The pairs of faces that are joined to one by walks. -/
def walkClass (v : Set (Set X)) : Set (Set (Set X)) :=
  {w | ∃ g, D.GapWalk v w g}

omit [T2Space X] in
/-- Joined pairs have one class. -/
theorem walkClass_eq {v w : Set (Set X)} (h : w ∈ D.walkClass v) :
    D.walkClass w = D.walkClass v := by
  obtain ⟨g, hg⟩ := h
  exact ext fun u => ⟨fun ⟨_, hh⟩ => ⟨_, hg.trans hh⟩, fun ⟨_, hh⟩ => ⟨_, hg.symm.trans hh⟩⟩

variable (D) in
/-- The number of gaps less the number of pairs of faces, in a set of pairs. -/
def excess (q : Set (Set (Set X))) : ℤ :=
  {e : D.gapEdges | e.1.2.1 ∈ q}.ncard - q.ncard

instance : Finite D.gapEdges := (finite_range _).to_subtype

omit [T2Space X] in
/-- The rank of the closed walks is the excess of their class, and one more. -/
theorem excess_walkClass (hD : D.IsPrime) {v : Set (Set X)} {n : ℕ}
    (φ : D.gapLoops v ≃* FreeGroup (Fin n)) : D.excess (D.walkClass v) = n - 1 := by
  have h := FurtherTheory.LabelledWalk.ncard_edges_add_one ?_ ?_ φ
  · rw [excess]
    show (({e : D.gapEdges | ∃ g, D.GapWalk v e.1.2.1 g}.ncard : ℕ) : ℤ) -
      ({w | ∃ g, D.GapWalk v w g}.ncard : ℕ) = _
    have : (({e : D.gapEdges | ∃ g, D.GapWalk v e.1.2.1 g}.ncard : ℕ) : ℤ) + 1 =
      ({w | ∃ g, D.GapWalk v w g}.ncard : ℕ) + n := by exact_mod_cast h
    linarith
  · rintro ⟨_, ⟨i, j⟩, rfl⟩ ⟨_, ⟨i', j'⟩, rfl⟩ (rfl : i = i') h
    exact Subtype.ext (Prod.ext rfl (Prod.ext h (gapFaces_eq_gapFaces hD h)))
  · rintro ⟨_, ⟨i, j⟩, rfl⟩ ⟨_, ⟨i', j'⟩, rfl⟩ (rfl : i = i') h
    exact Subtype.ext (Prod.ext rfl (Prod.ext (gapFaces_eq_gapFaces hD h) h))

/-- The gaps and the pairs of faces are counted class by class. -/
theorem exists_sum_excess (hX : IsPared P) (hD : D.IsPrime) :
    ∃ 𝒬 : Finset (Set (Set (Set X))),
      (∀ q, q ∈ 𝒬 ↔ ∃ a ∈ parabolic P ∩ D.cut, D.walkClass (D.stripFaces a) = q) ∧
      (D.gapEdges.ncard : ℤ) - (D.stripFaces '' (parabolic P ∩ D.cut)).ncard =
        ∑ q ∈ 𝒬, D.excess q := by
  classical
  set V := D.stripFaces '' (parabolic P ∩ D.cut) with hVdef
  have hV : V.Finite := (finite_range fun s : (Σ i, Fin (D.sides i)) × Bool =>
    D.gapFaces s.1.1 s.2 s.1.2).subset <| by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨i, b, j, -, h⟩ := hD.exists_gap_stripFaces hX ha
      exact ⟨(⟨i, j⟩, b), h.symm⟩
  have hsrc : ∀ e : D.gapEdges, e.1.2.1 ∈ V := by
    rintro ⟨_, ⟨i, j⟩, rfl⟩
    exact ⟨_, ⟨(slab_gapArc_mem i j 0 _).1, side_mem_cut i false _⟩,
      stripFaces_side_gapArc hX hD i false j 0⟩
  have := Fintype.ofFinite D.gapEdges
  refine ⟨hV.toFinset.image D.walkClass, fun q => by simp [hVdef], ?_⟩
  have h₁ := Finset.card_eq_sum_card_image D.walkClass hV.toFinset
  have h₂ := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset D.gapEdges))
    (t := hV.toFinset.image D.walkClass) (f := fun e => D.walkClass e.1.2.1)
    fun e _ => Finset.mem_image_of_mem _ (hV.mem_toFinset.2 (hsrc e))
  rw [← Nat.card_coe_set_eq D.gapEdges, Nat.card_eq_fintype_card, ← Finset.card_univ, h₂,
    ncard_eq_toFinset_card V hV, h₁, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
  have hiff : ∀ w, D.walkClass w = D.walkClass v ↔ w ∈ D.walkClass v := fun w =>
    ⟨fun h => h ▸ ⟨1, .refl w⟩, walkClass_eq⟩
  rw [excess, ← ncard_coe_finset, ← ncard_coe_finset]
  congr 3
  · ext e
    simp [hiff]
  · ext w
    obtain ⟨a, ha, rfl⟩ := hV.mem_toFinset.1 hv
    simp only [Finset.coe_filter, hV.mem_toFinset, mem_ofPred_eq, hiff, and_iff_right_iff_imp]
    rintro ⟨g, hg⟩
    exact exists_stripFaces_eq hX hD hg ha rfl

/-- **A bundle component** has the excess of the class of a strip in it. -/
theorem excess_eq_neg_eulerCharacteristic (hX : IsPared P) (hP : IsIncompressiblePair P)
    (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides) (hC : D.IsNormalFibred C)
    (hr : Realises D C) (hfacial : ∀ (c d : D.Chord) (b e : Bool), IsFacial d → Partner c b d e →
      (∃ d₀ e₀, Partner c (!b) d₀ e₀) → IsFacial c) {x : X} (hx : x ∈ intervalBundlePart P C)
    {b k : ℕ} (B : Blocks P (connectedComponentIn C x) b k) {a : X}
    (ha : a ∈ connectedComponentIn C x) (hap : a ∈ parabolic P ∩ D.cut) :
    D.excess (D.walkClass (D.stripFaces a)) =
      -eulerCharacteristic ↥(connectedComponentIn C x) := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := FurtherTheory.exists_mulEquiv_freeGroup_of_blocks B
    (isConnected_connectedComponentIn_iff.2 hx.1) ⟨a, ha⟩
  obtain ⟨ψ⟩ := nonempty_mulEquiv_gapLoops hX hP hm hD h2 hC hr hfacial hx ha hap
  rw [excess_walkClass hD (ψ.symm.trans φ), hn, B.eulerCharacteristic_eq]
  ring

/-- **A Seifert component** has no excess. -/
theorem excess_eq_zero_of_isSeifertPiece (hX : IsPared P) (hP : IsIncompressiblePair P)
    (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides) (hC : D.IsNormalFibred C)
    (hr : Realises D C) {a : X} (hap : a ∈ parabolic P ∩ D.cut)
    (hS : IsSeifertPiece P (connectedComponentIn C a)) :
    D.excess (D.walkClass (D.stripFaces a)) = 0 := by
  have haC := parabolic_subset_of_realises hX hP hm hD h2 hC hr hap.1
  obtain ⟨g, hg⟩ := exists_word_mem_zpowers_of_isSeifertPiece hX hm
    (fun i => hD.two_le_sides i) hC.isFibred haC hS
  obtain ⟨h, hh, h1⟩ := exists_mem_gapLoops_ne_one hX hD hap
  obtain ⟨φ⟩ := nonempty_mulEquiv_freeGroup_one (fun h hh => by
    obtain ⟨γ, hγ, rfl⟩ := exists_path_of_gapWalk hX hP hm hD h2 hC hr hh hap hap rfl rfl
    exact hg γ fun t => (isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ (range_subset_iff.2 hγ) (mem_range_self t)) hh h1
  simpa using excess_walkClass hD φ

omit [T2Space X] in
/-- The components of a fibred submanifold have Euler characteristic zero at most. -/
theorem eulerCharacteristic_component_nonpos (hX : IsPared P)
    (μ : ROrientation ℤ 3 ↥(boundary 3 X)ᶜ) (hm : 0 < m) (hsides : ∀ i, D.sides i ≠ 0)
    (hC : IsFibredSubmanifold P C) {x : X} (hx : x ∈ C) :
    eulerCharacteristic ↥(connectedComponentIn C x) ≤ 0 := by
  have := hX.compactSpace
  have := hX.t2Space
  obtain ⟨k, c, h, hinj⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  have := (h.isTopologicalManifold (n := 2) hX.isManifold (isTopologicalManifold_fin_prod
    (isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval) k)
    ).locallyPathConnectedSpace
  let Z : Set ↥C := connectedComponent ⟨x, hx⟩
  rw [← eulerCharacteristic_eq_of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage Z).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm))]
  exact eulerCharacteristic_nonpos_of_isCollaredPiece hX.isManifold μ h hinj
    (D.exists_loop_boundary hX hsides hm) isClopen_connectedComponent

/-- **The bundle part counts the gaps and the pairs of faces**, for a submanifold that realises the
chords of a prime system. -/
theorem neg_eulerCharacteristic_intervalBundlePart_eq (hX : IsPared P)
    (hP : IsIncompressiblePair P) (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides)
    (hC : D.IsNormalFibred C) (hr : Realises D C)
    (hfacial : ∀ (c d : D.Chord) (b e : Bool), IsFacial d → Partner c b d e →
      (∃ d₀ e₀, Partner c (!b) d₀ e₀) → IsFacial c)
    (hmeet : ∀ x ∈ intervalBundlePart P C, eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
      (connectedComponentIn C x ∩ parabolic P).Nonempty) :
    -eulerCharacteristic ↥(intervalBundlePart P C) =
      (D.gapEdges.ncard : ℤ) - (D.stripFaces '' (parabolic P ∩ D.cut)).ncard := by
  classical
  have := hX.compactSpace
  have := hX.connectedSpace
  have := locallyPathConnectedSpace_of_isFibred hX.isManifold hC.isFibred
  obtain ⟨hM, -, ⟨o⟩, -⟩ := id hP
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  have hor := Export.isOrientableManifold_of_orientation (by norm_num) hM o
  have hblocks : ∀ x ∈ intervalBundlePart P C,
      ∃ b k, Nonempty (Blocks P (connectedComponentIn C x) b k) := fun x hx =>
    nonempty_blocks_component (fun hC _ _ hq hn hqC hqA _ hx =>
      exists_blocks_of_squares hX hor hD hm hC hq hn hqC hqA hx) hC hx
  obtain ⟨S, hS, hsum⟩ := exists_finset_eulerCharacteristic_intervalBundlePart hX.isManifold
    hC.isFibred
  obtain ⟨𝒬, h𝒬, hsum'⟩ := exists_sum_excess hX hD
  rw [hsum, hsum', ← Finset.sum_neg_distrib]
  -- a strip in each bundle component that reaches the parabolic part
  have hstrip : ∀ W ∈ S.filter fun W => (W ∩ parabolic P).Nonempty,
      ∃ a ∈ parabolic P ∩ D.cut, a ∈ W := by
    intro W hW
    obtain ⟨hWS, a, haW, ha⟩ := Finset.mem_filter.1 hW
    obtain ⟨x, -, rfl⟩ := (hS W).1 hWS
    by_cases hac : a ∈ D.cut
    · exact ⟨a, ⟨ha, hac⟩, haW⟩
    simp only [cut, mem_ofPred_eq, not_forall, not_not] at hac
    obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := hac
    have hline : ∀ r : ℝ, D.slab i (z, r) ∈ parabolic P := fun r =>
      (slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i _).1 ha :)
    refine ⟨D.side i true z, ⟨hline _, side_mem_cut i true z⟩,
      subset_component_of_isPreconnected_parabolic (disjoint_parabolic_frontier hX hC.isFibred)
        hC.isFibred.1 rfl (isPreconnected_range ((D.isOpenEmbedding_slab i).continuous.comp
          (continuous_const.prodMk continuous_id) : Continuous fun r : ℝ => D.slab i (z, r)))
        (range_subset_iff.2 hline) ⟨_, ⟨t, rfl⟩, haW⟩ ⟨_, rfl⟩⟩
  choose! a ha haW using hstrip
  have hcomp : ∀ W ∈ S.filter fun W => (W ∩ parabolic P).Nonempty,
      ∃ x ∈ intervalBundlePart P C, connectedComponentIn C x = W := fun W hW =>
    (hS W).1 (Finset.mem_filter.1 hW).1
  refine (Finset.sum_filter_of_ne fun W hW h => ?_).symm.trans
    (Finset.sum_of_injOn (fun W => D.walkClass (D.stripFaces (a W))) (fun W hW W' hW' h => ?_)
      (fun W hW => (h𝒬 _).2 ⟨a W, ha W hW, rfl⟩) (fun q hq hq' => ?_) fun W hW => ?_)
  · obtain ⟨x, hx, rfl⟩ := (hS W).1 hW
    have h0 := eulerCharacteristic_component_nonpos (D := D) hX μ hm
      (fun i => (two_pos.trans_le (hD.two_le_sides i)).ne') hC.isFibred hx.1
    exact hmeet x hx (lt_of_le_of_ne h0 fun e => h (by rw [e, neg_zero]))
  · obtain ⟨x, hx, rfl⟩ := hcomp W hW
    obtain ⟨x', hx', rfl⟩ := hcomp W' hW'
    obtain ⟨g, hg⟩ : D.stripFaces (a (connectedComponentIn C x')) ∈
        D.walkClass (D.stripFaces (a (connectedComponentIn C x))) :=
      (show D.walkClass _ = D.walkClass _ from h).superset ⟨1, .refl _⟩
    obtain ⟨γ, hγ, -⟩ := exists_path_of_gapWalk hX hP hm hD h2 hC hr hg (ha _ hW) (ha _ hW') rfl rfl
    rw [connectedComponentIn_eq (haW _ hW), connectedComponentIn_eq (haW _ hW')]
    exact connectedComponentIn_eq ((isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ (range_subset_iff.2 hγ) ⟨1, γ.target⟩)
  · obtain ⟨u, hu, rfl⟩ := (h𝒬 q).1 hq
    have huC := parabolic_subset_of_realises hX hP hm hD h2 hC hr hu.1
    rcases hC.isFibred.2.2.1 u huC with hb | hs
    · refine absurd ?_ hq'
      have hW : connectedComponentIn C u ∈ S.filter fun W => (W ∩ parabolic P).Nonempty :=
        Finset.mem_filter.2 ⟨(hS _).2 ⟨u, ⟨huC, hb⟩, rfl⟩, u, mem_connectedComponentIn huC, hu.1⟩
      obtain ⟨γ, hγ⟩ := joinedIn_component (haW _ hW) (mem_connectedComponentIn huC)
      exact ⟨_, hW, (walkClass_eq ⟨_, gapWalk_of_path hX hD hC hfacial ⟨huC, hb⟩ γ hγ (ha _ hW)
        hu⟩).symm⟩
    · exact excess_eq_zero_of_isSeifertPiece hX hP hm hD h2 hC hr hu hs
  · obtain ⟨x, hx, rfl⟩ := hcomp W hW
    obtain ⟨b, k, ⟨B⟩⟩ := hblocks x hx
    exact (excess_eq_neg_eulerCharacteristic hX hP hm hD h2 hC hr hfacial hx B (haW _ hW)
      (ha _ hW)).symm

end DiscSystem

end SkeinStructure.Guts

end

/-
The map of the boundary and the arcs of two matched surfaces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Arcs
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Linear
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ArcMap
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue

/-!
# The map of the skeleton

A match of the boundaries of two placed lettered surfaces is extended linearly over the boundary
edges.  An arc meets the boundary only at its two ends, so each arc is carried onto the arc of the
same letter, with boundedly many pieces.  Then corresponding rims of the cuts are carried onto
each other.

## Main results

* `LowDimensionalTopology.Tower.IsLetteredSurface.eq_mark_of_meet`: where boundary and arcs meet.
* `LowDimensionalTopology.Tower.exists_skeletonMap`: **the map of boundary and arcs**.
-/

open Set Finset Canon Canon.TriangleSurface Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

section Geometry

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {T : Finset (Finset V)} {R : Finset (Finset W)}

/-- The extension carries a simplex onto the hull of the values. -/
theorem HasUniqueWeights.image_linearExtend [FiniteDimensional ℝ V] [DecidableEq W]
    (hT : HasUniqueWeights T) {t : Finset V} (ht : t ∈ T) (h : V → W) :
    linearExtend T h '' convexHull ℝ (t : Set V) =
      convexHull ℝ ((t.image h : Finset W) : Set W) := by
  obtain ⟨A, hA⟩ := hT.exists_affineMap ht h
  rw [hA.image_eq, AffineMap.image_convexHull, Finset.coe_image]
  exact congrArg _ (Set.image_congr fun x hx =>
    (hA (subset_convexHull ℝ _ hx)).symm.trans (linearExtend_apply hT ht hx))

/-- An inverse of the values extends to an inverse of the extension. -/
theorem HasUniqueWeights.linearExtend_leftInverse [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [DecidableEq W] (hT : HasUniqueWeights T) (hR : HasUniqueWeights R) {t : Finset V} (ht : t ∈ T)
    {h : V → W} {k : W → V} (htR : t.image h ∈ R) (hk : ∀ x ∈ t, k (h x) = x) {z : V}
    (hz : z ∈ convexHull ℝ (t : Set V)) : linearExtend R k (linearExtend T h z) = z := by
  obtain ⟨A, hA⟩ := hT.exists_affineMap ht h
  obtain ⟨B, hB⟩ := hR.exists_affineMap htR k
  have hAz : A z ∈ convexHull ℝ ((t.image h : Finset W) : Set W) := by
    rw [← hA hz, ← hT.image_linearExtend ht h]
    exact mem_image_of_mem _ hz
  rw [hA hz, hB hAz]
  refine convexHull_min (t := {y | B (A y) = y}) (fun x hx => ?_) ?_ hz
  · have hAx : A x = h x := (hA (subset_convexHull ℝ _ hx)).symm.trans (linearExtend_apply hT ht hx)
    have hxR : h x ∈ t.image h := Finset.mem_image_of_mem h hx
    show B (A x) = x
    rw [hAx, ← hB (subset_convexHull ℝ _ hxR), linearExtend_apply hR htR hxR, hk x hx]
  · intro p hp q hq a b _ _ hab
    show B (A (a • p + b • q)) = a • p + b • q
    rw [Convex.combo_affine_apply hab, Convex.combo_affine_apply hab, show B (A p) = p from hp,
      show B (A q) = q from hq]

variable {β : Type*} [LinearOrder β] [DecidableEq V] {S : Finset (Finset V)} {M : Finset V}
  {ψ : V → V → FreeGroup (β × β)} {lab : V → β × β} {L : V → β → ZMod 2}

/-- The boundary and the arcs meet in midpoints on the boundary. -/
theorem IsLetteredSurface.eq_mark_of_meet (hA : IsLetteredSurface S M ψ lab L)
    (hS : HasUniqueWeights S) {i : β × β} {e f : Finset V} {z : V} (he : e ∈ boundary S)
    (hf : f ∈ labelEdges S M lab i) (hze : z ∈ convexHull ℝ (e : Set V))
    (hzf : z ∈ convexHull ℝ (f : Set V)) :
    z ∈ M ∧ z ∈ TriangleSurface.vertices (boundary S) ∧ lab z = i := by
  obtain ⟨hfS, hfA, hlab⟩ := Finset.mem_filter.1 hf
  obtain ⟨x, hx, hxM⟩ := hA.marked.boundary_old e he
  obtain ⟨t, ht, het⟩ := (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).2
  obtain ⟨s, hs, hfs⟩ := (TriangleSurface.mem_edges.1 hfS).2
  have hz := hS.mem_inter ht hs het hfs hze hzf
  obtain ⟨w, hw⟩ : ∃ w, e.erase x = {w} := Finset.card_eq_one.1 (by
    rw [Finset.card_erase_of_mem hx,
      (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1])
  have hsub : e ∩ f ⊆ {w} := fun y hy => hw ▸ Finset.mem_erase.2
    ⟨fun h => hxM (arcVertices_subset (hfA (h ▸ (Finset.mem_inter.1 hy).2))),
      (Finset.mem_inter.1 hy).1⟩
  rcases Finset.subset_singleton_iff.1 hsub with h | h
  · rw [h, Finset.coe_empty, convexHull_empty] at hz
    exact absurd hz (Set.notMem_empty z)
  · rw [h, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hz
    have hwi := Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self w : w ∈ e ∩ f)
    subst hz
    exact ⟨arcVertices_subset (hfA hwi.2), TriangleSurface.mem_vertices.2 ⟨e, he, hwi.1⟩,
      hlab z hwi.2⟩

/-- The arcs of two letters are disjoint. -/
theorem eq_of_mem_labelEdges (hS : HasUniqueWeights S) {i j : β × β} {e f : Finset V} {z : V}
    (he : e ∈ labelEdges S M lab i) (hf : f ∈ labelEdges S M lab j)
    (hze : z ∈ convexHull ℝ (e : Set V)) (hzf : z ∈ convexHull ℝ (f : Set V)) : i = j := by
  obtain ⟨heS, -, hi⟩ := Finset.mem_filter.1 he
  obtain ⟨hfS, -, hj⟩ := Finset.mem_filter.1 hf
  obtain ⟨t, ht, het⟩ := (TriangleSurface.mem_edges.1 heS).2
  obtain ⟨s, hs, hfs⟩ := (TriangleSurface.mem_edges.1 hfS).2
  have hz := hS.mem_inter ht hs het hfs hze hzf
  obtain ⟨w, hw⟩ := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, hz⟩)
  rw [← hi w (Finset.mem_inter.1 hw).1, hj w (Finset.mem_inter.1 hw).2]

end Geometry

/-- The pieces of the boundary and the arcs fit below a tower of height four. -/
theorem skeletonPieces_le {x a b c d : ℕ} (hx : 10 ≤ x) (ha : a ≤ 3 * x) (hb : b ≤ 3 * x)
    (hc : c ≤ 3 * x) (hd : d ≤ 3 * x) :
    a + b * (c * (d * 3 ^ d ^ 2)) ≤ iteratedExp 4 x := by
  have h2 : ∀ k, k ≤ 2 ^ k := fun k => Nat.lt_two_pow_self.le
  have h6 : 6 * x ≤ iteratedExp 1 x := by
    rw [iteratedExp_succ, iteratedExp_zero]
    refine (?_ : ∀ k, 10 ≤ k → 6 * k ≤ 2 ^ k) x hx
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have h30 : 30 * x ^ 2 ≤ iteratedExp 3 x := by
    rw [show 30 * x ^ 2 = 5 * x * (6 * x) by ring]
    exact iteratedExp_mul_le (by omega) (le_trans (by omega) h6) h6
  have hp : 3 ^ d ^ 2 ≤ 2 ^ (18 * x ^ 2) := by
    calc 3 ^ d ^ 2 ≤ (2 ^ 2) ^ d ^ 2 := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * d ^ 2) := (pow_mul 2 2 _).symm
      _ ≤ 2 ^ (18 * x ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h3 : 3 * x ≤ 2 ^ (3 * x) := h2 _
  have hprod : b * (c * (d * 3 ^ d ^ 2)) ≤ 2 ^ (9 * x + 18 * x ^ 2) :=
    calc b * (c * (d * 3 ^ d ^ 2))
        ≤ 2 ^ (3 * x) * (2 ^ (3 * x) * (2 ^ (3 * x) * 2 ^ (18 * x ^ 2))) :=
          Nat.mul_le_mul (hb.trans h3) (Nat.mul_le_mul (hc.trans h3)
            (Nat.mul_le_mul (hd.trans h3) hp))
      _ = 2 ^ (9 * x + 18 * x ^ 2) := by simp only [← pow_add]; congr 1; ring
  have ha' : a ≤ 2 ^ (9 * x + 18 * x ^ 2) :=
    ha.trans (h3.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
  calc a + b * (c * (d * 3 ^ d ^ 2)) ≤ 2 ^ (9 * x + 18 * x ^ 2 + 1) := by
        rw [pow_succ' 2 (9 * x + 18 * x ^ 2)]; omega
    _ ≤ 2 ^ iteratedExp 3 x := Nat.pow_le_pow_right (by norm_num) (le_trans (by nlinarith) h30)
    _ = iteratedExp 4 x := (iteratedExp_succ 3 x).symm

/-- **The map of boundary and arcs.**  A match of the boundaries of two placed lettered surfaces
extends with boundedly many pieces over the arcs, arc onto arc, and carries the rims of
corresponding components of the cuts onto each other. -/
theorem exists_skeletonMap {V W β : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DecidableEq W] [LinearOrder β]
    {S : Finset (Finset V)} {M : Finset V} {ψ : V → V → FreeGroup (β × β)} {lab : V → β × β}
    {L : V → β → ZMod 2} {S' : Finset (Finset W)} {M' : Finset W}
    {ψ' : W → W → FreeGroup (β × β)} {lab' : W → β × β} {L' : W → β → ZMod 2} {h : V → W}
    (hS : HasUniqueWeights S) (hS' : HasUniqueWeights S')
    (hA : IsLetteredSurface S M ψ lab L) (hB : IsLetteredSurface S' M' ψ' lab' L')
    (hh : IsBoundaryMatch S M ψ lab L S' M' ψ' lab' L' h) :
    ∃ g : V → W,
      HasPiecesOn (iteratedExp 4 (S.card + S'.card + 10)) g
        ((⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) ∪
          ⋃ e ∈ (edges S).filter (· ⊆ arcVertices S M), convexHull ℝ (e : Set V)) ∧
      ContinuousOn g ((⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) ∪
        ⋃ e ∈ (edges S).filter (· ⊆ arcVertices S M), convexHull ℝ (e : Set V)) ∧
      Set.InjOn g ((⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) ∪
        ⋃ e ∈ (edges S).filter (· ⊆ arcVertices S M), convexHull ℝ (e : Set V)) ∧
      EqOn g (linearExtend (boundary S) h) (⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) ∧
      (∀ i, g '' (⋃ e ∈ (edges S).filter (fun e => e ⊆ arcVertices S M ∧ ∀ w ∈ e, lab w = i),
          convexHull ℝ (e : Set V)) =
        ⋃ e ∈ (edges S').filter (fun e => e ⊆ arcVertices S' M' ∧ ∀ w ∈ e, lab' w = i),
          convexHull ℝ (e : Set W)) ∧
      ∀ u ∈ cutSurface S M ψ, ∀ u' ∈ cutSurface S' M' ψ',
        (∀ z, IsEndLift S M ψ z →
          (z ∈ TriangleSurface.vertices (component (cutSurface S M ψ) u) ↔
            (h z.1, z.2) ∈ TriangleSurface.vertices (component (cutSurface S' M' ψ') u'))) →
        g '' (⋃ f ∈ boundary (component (cutSurface S M ψ) u),
            convexHull ℝ (Prod.fst '' (f : Set (_ × Option Bool)))) =
          ⋃ f ∈ boundary (component (cutSurface S' M' ψ') u'),
            convexHull ℝ (Prod.fst '' (f : Set (_ × Option Bool))) := by
  classical
  set X : Set V := ⋃ e ∈ boundary S, convexHull ℝ (e : Set V)
  set A : β × β → Set V := fun i => ⋃ e ∈ labelEdges S M lab i, convexHull ℝ (e : Set V)
  set A' : β × β → Set W := fun i => ⋃ e ∈ labelEdges S' M' lab' i, convexHull ℝ (e : Set W)
  set I := (M.filter (· ∈ TriangleSurface.vertices (boundary S))).image lab
  -- the boundary
  have hbS : HasUniqueWeights (boundary S) := hasUniqueWeights_boundary hS
  have hbS' : HasUniqueWeights (boundary S') := hasUniqueWeights_boundary hS'
  set lin := linearExtend (boundary S) h
  set k := Function.invFunOn h (TriangleSurface.vertices (boundary S) : Set V)
  have hk : ∀ x ∈ TriangleSurface.vertices (boundary S), k (h x) = x := fun x hx =>
    hh.bijOn.injOn.leftInvOn_invFunOn hx
  have hedge : ∀ e ∈ boundary S, e.image h ∈ boundary S' := fun e he => by
    obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1
      (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1
    rw [Finset.image_insert, Finset.image_singleton]
    exact (hh.edge x (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩) y
      (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩)).1 he
  have hedge' : ∀ f ∈ boundary S', ∃ e ∈ boundary S, e.image h = f := fun f hf => by
    obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1
      (TriangleSurface.mem_edges.1 (boundary_subset_edges hf)).1
    obtain ⟨x, hx, rfl⟩ := hh.bijOn.surjOn (TriangleSurface.mem_vertices.2 ⟨_, hf, by simp⟩ :
      p ∈ TriangleSurface.vertices (boundary S'))
    obtain ⟨y, hy, rfl⟩ := hh.bijOn.surjOn (TriangleSurface.mem_vertices.2 ⟨_, hf, by simp⟩ :
      q ∈ TriangleSurface.vertices (boundary S'))
    exact ⟨{x, y}, (hh.edge x hx y hy).2 hf, by rw [Finset.image_insert, Finset.image_singleton]⟩
  have hlinImg : ∀ e ∈ boundary S,
      lin '' convexHull ℝ (e : Set V) = convexHull ℝ ((e.image h : Finset W) : Set W) :=
    fun e he => hbS.image_linearExtend he h
  have hlinInj : InjOn lin X := LeftInvOn.injOn (f₁' := linearExtend (boundary S') k) fun z hz => by
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    exact hbS.linearExtend_leftInverse hbS' he (hedge e he)
      (fun x hx => hk x (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)) hze
  have hlinVert : ∀ x ∈ TriangleSurface.vertices (boundary S), x ∈ X ∧ lin x = h x := fun x hx => by
    obtain ⟨e, he, hxe⟩ := TriangleSurface.mem_vertices.1 hx
    exact ⟨mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hxe⟩, linearExtend_apply hbS he hxe⟩
  -- the arcs
  have hlabI : ∀ {i e}, e ∈ labelEdges S M lab i → i ∈ I := fun {i e} he => by
    obtain ⟨heS, heA, hlab⟩ := Finset.mem_filter.1 he
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 heS).1]; omega :
      0 < e.card)
    obtain ⟨b, hb, hbb, hbl, -⟩ := hA.exists_mark_linked (heA hx)
    exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hbb⟩, hbl.trans (hlab x hx)⟩
  have hlabI' : ∀ {i e}, e ∈ labelEdges S' M' lab' i → i ∈ I := fun {i e} he => by
    obtain ⟨heS, heA, hlab⟩ := Finset.mem_filter.1 he
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 heS).1]; omega :
      0 < e.card)
    obtain ⟨b', hb', hbb', hbl, -⟩ := hB.exists_mark_linked (heA hx)
    obtain ⟨b, hbb, rfl⟩ := hh.bijOn.surjOn (Finset.mem_coe.2 hbb')
    have hb := (hh.mark b hbb).2 hb'
    exact Finset.mem_image.2
      ⟨b, Finset.mem_filter.2 ⟨hb, hbb⟩, by rw [← hh.label b hbb hb, hbl, hlab x hx]⟩
  set E := (edges S).card
  set E' := (edges S').card
  have harc : ∀ i ∈ I, ∃ f : V → W, HasPiecesOn (E * (E' * 3 ^ E' ^ 2)) f (A i) ∧
      ContinuousOn f (A i) ∧ BijOn f (A i) (A' i) ∧
      ∀ w ∈ M, w ∈ TriangleSurface.vertices (boundary S) → lab w = i → w ∈ A i ∧ f w = h w := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨hbM, hbb⟩ := Finset.mem_filter.1 hb
    obtain ⟨c, hcne, hcM, hcb, hcl, honly, hdeg, hb1, hc1, hlink⟩ := hA.exists_arc_ends hbM hbb
    have hb' := (hh.mark b hbb).1 hbM
    have hlb : lab' (h b) = lab b := hh.label b hbb hbM
    obtain ⟨d, -, -, -, -, honly', hdeg', hb1', hd1', hlink'⟩ :=
      hB.exists_arc_ends hb' (hh.bijOn.mapsTo hbb)
    have hne : h c ≠ h b := fun e => hcne (hh.bijOn.injOn hcb hbb e)
    obtain rfl : h c = d := (honly' (h c) ((hh.mark c hcb).1 hcM) (hh.bijOn.mapsTo hcb)
      (by rw [hh.label c hcb hcM, hcl, hlb])).resolve_left hne
    rw [hlb] at hdeg' hb1' hd1' hlink'
    obtain ⟨f, hfK, hfc, hfb, hfa, hfc'⟩ := exists_arcMap
      (fun e he => (TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1).1)
      (hS.of_faces fun e he => (TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1).2)
      hdeg hcne.symm hb1 hc1 hlink
      (fun e he => (TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1).1)
      (hS'.of_faces fun e he => (TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1).2)
      hdeg' hne.symm hb1' hd1' hlink'
    refine ⟨f, hfK.mono ?_, hfc, hfb, fun w hw hwb hwl => ?_⟩
    · exact Nat.mul_le_mul (Finset.card_filter_le _ _) (Nat.mul_le_mul (Finset.card_filter_le _ _)
        (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (Finset.card_filter_le _ _) 2)))
    · have hmem : ∀ x, ((labelEdges S M lab (lab b)).filter (x ∈ ·)).card = 1 → x ∈ A (lab b) :=
        fun x hx => by
          obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega :
            0 < ((labelEdges S M lab (lab b)).filter (x ∈ ·)).card)
          exact mem_iUnion₂.2 ⟨e, (Finset.mem_filter.1 he).1,
            subset_convexHull ℝ _ (Finset.mem_filter.1 he).2⟩
      rcases honly w hw hwb hwl with rfl | rfl
      exacts [⟨hmem _ hb1, hfa⟩, ⟨hmem _ hc1, hfc'⟩]
  choose! f hfK hfc hfb hfh using harc
  have hmeet : ∀ {i z}, z ∈ X → z ∈ A i →
      i ∈ I ∧ lin z = h z ∧ f i z = h z ∧ z ∈ TriangleSurface.vertices (boundary S) := by
    intro i z hzX hzA
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hzX
    obtain ⟨e', he', hze'⟩ := mem_iUnion₂.1 hzA
    obtain ⟨hzM, hzb, hzl⟩ := hA.eq_mark_of_meet hS he he' hze hze'
    exact ⟨hlabI he', (hlinVert z hzb).2, (hfh i (hlabI he') z hzM hzb hzl).2, hzb⟩
  have huniq : ∀ {i j z}, z ∈ A i → z ∈ A j → i = j := by
    intro i j z hi hj
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hi
    obtain ⟨e', he', hze'⟩ := mem_iUnion₂.1 hj
    exact eq_of_mem_labelEdges hS he he' hze hze'
  let g : V → W := fun z =>
    if z ∈ X then lin z else if hz : ∃ i, z ∈ A i then f hz.choose z else 0
  have hgX : EqOn g lin X := fun z hz => if_pos hz
  have hgA : ∀ {i}, EqOn g (f i) (A i) := fun {i} z hz => by
    by_cases hzX : z ∈ X
    · obtain ⟨-, h₁, h₂, -⟩ := hmeet hzX hz
      rw [hgX hzX, h₁, h₂]
    · have hex : ∃ i, z ∈ A i := ⟨i, hz⟩
      simp only [g, if_neg hzX, dif_pos hex]
      rw [huniq hex.choose_spec hz]
  have hgImgE : ∀ e ∈ boundary S,
      g '' convexHull ℝ (e : Set V) = convexHull ℝ ((e.image h : Finset W) : Set W) :=
    fun e he => by
    rw [← hlinImg e he]
    exact (hgX.mono (subset_biUnion_of_mem (u := fun e : Finset V => convexHull ℝ (e : Set V))
      he)).image_eq
  have hgImgA : ∀ i, g '' A i = A' i := fun i => by
    by_cases hi : i ∈ I
    · rw [hgA.image_eq, (hfb i hi).image_eq]
    · refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
      · rintro ⟨y, hy, -⟩
        obtain ⟨e, he, -⟩ := mem_iUnion₂.1 hy
        exact absurd (hlabI he) hi
      · obtain ⟨e, he, -⟩ := mem_iUnion₂.1 hz
        exact absurd (hlabI' he) hi
  have hY : (⋃ e ∈ (edges S).filter (· ⊆ arcVertices S M), convexHull ℝ (e : Set V)) =
      ⋃ i : I, A i.1 := by
    refine Set.ext fun z => ?_
    simp only [mem_iUnion, Finset.mem_filter, exists_prop, A, labelEdges]
    constructor
    · rintro ⟨e, ⟨he, heA⟩, hz⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 he).1]; omega :
        0 < e.card)
      have hmem : e ∈ labelEdges S M lab (lab x) := Finset.mem_filter.2 ⟨he, heA,
        fun w hw => hA.lab_eq he (heA.trans arcVertices_subset) hw hx⟩
      exact ⟨⟨lab x, hlabI hmem⟩, e, Finset.mem_filter.1 hmem, hz⟩
    · rintro ⟨i, e, ⟨he, heA, -⟩, hz⟩
      exact ⟨e, ⟨he, heA⟩, hz⟩
  rw [hY]
  refine ⟨g, ?_, ?_, ?_, hgX, hgImgA, fun u _ u' _ huu => ?_⟩
  · have h₁ : HasPiecesOn ((boundary S).card * 1) g X :=
      (HasPiecesOn.iUnion (P := fun j =>
        convexHull ℝ (((boundary S).equivFin.symm j).1 : Set V)) fun j => by
        obtain ⟨B, hB⟩ := hbS.exists_affineMap ((boundary S).equivFin.symm j).2 h
        exact ⟨fun _ => B, fun z hz => ⟨0, (hgX (mem_iUnion₂.2
          ⟨_, ((boundary S).equivFin.symm j).2, hz⟩)).trans (hB hz)⟩⟩).mono_set fun z hz => by
        obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
        exact mem_iUnion.2 ⟨(boundary S).equivFin ⟨e, he⟩, by simpa using hze⟩
    have h₂ : HasPiecesOn (I.card * (E * (E' * 3 ^ E' ^ 2))) g (⋃ i : I, A i.1) :=
      (HasPiecesOn.iUnion (P := fun j => A (I.equivFin.symm j).1) fun j =>
        (hfK _ (I.equivFin.symm j).2).congr hgA.symm).mono_set fun z hz => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨I.equivFin i, by simpa using hi⟩
    refine (h₁.union h₂).mono ?_
    have hI : I.card ≤ 3 * S.card := by
      refine Finset.card_image_le.trans ((Finset.card_le_card fun x hx =>
        vertices_boundary_subset (Finset.mem_filter.1 hx).2).trans ?_)
      rw [mul_comm]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun t ht => (hA.surface.card_eq t ht).le
    have hEb := Finset.card_le_card (boundary_subset_edges (T := S))
    have hE := card_edges_le_three_mul hA.surface
    have hE' := card_edges_le_three_mul hB.surface
    exact skeletonPieces_le (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hclosed : ∀ {Z : Finset (Finset V)},
        IsClosed (⋃ e ∈ Z, convexHull ℝ (e : Set V)) := fun {Z} =>
      Z.finite_toSet.isClosed_biUnion fun e _ => e.finite_toSet.isClosed_convexHull ℝ
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr ?_ hgX)
      ((locallyFinite_of_finite _).continuousOn_iUnion (fun i => hclosed)
        fun i => (hfc i.1 i.2).congr hgA) hclosed (isClosed_iUnion_of_finite fun i => hclosed)
    rw [show X = ⋃ e : boundary S, convexHull ℝ (e.1 : Set V) from
      (iUnion_subtype (fun e => e ∈ boundary S) fun e => convexHull ℝ (e.1 : Set V)).symm]
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun e => e.1.finite_toSet.isClosed_convexHull ℝ) fun e => ?_
    obtain ⟨B, hB⟩ := hbS.exists_affineMap e.2 h
    exact B.continuous_of_finiteDimensional.continuousOn.congr hB
  · have hcross : ∀ {i y z}, y ∈ X → z ∈ A i → g y = g z → y = z := by
      intro i y z hy hz hyz
      obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
      have hgy : g y ∈ convexHull ℝ ((e.image h : Finset W) : Set W) :=
        hgImgE e he ▸ mem_image_of_mem g hye
      obtain ⟨e', he', hye'⟩ := mem_iUnion₂.1
        (show g y ∈ A' i from hgImgA i ▸ hyz ▸ mem_image_of_mem g hz)
      obtain ⟨hwM, hwb, hwl⟩ := hB.eq_mark_of_meet hS' (hedge e he) he' hgy hye'
      obtain ⟨w, hw, hwy⟩ := hh.bijOn.surjOn (Finset.mem_coe.2 hwb)
      rw [← hwy] at hwM hwl
      have hwm := (hh.mark w hw).2 hwM
      have hi : i ∈ I := hlabI' he'
      obtain ⟨hwA, hfw⟩ := hfh i hi w hwm hw (by rw [← hh.label w hw hwm, hwl])
      obtain ⟨hwX, hlw⟩ := hlinVert w hw
      obtain rfl := hlinInj hy hwX (by rw [hlw, ← hgX hy, hwy])
      exact (hfb i hi).injOn hwA hz (by rw [hfw, ← hgA hz, hwy, hyz])
    rintro y (hy | hy) z (hz | hz) hyz
    · exact hlinInj hy hz (by rwa [← hgX hy, ← hgX hz])
    · obtain ⟨i, hz⟩ := mem_iUnion.1 hz
      exact hcross hy hz hyz
    · obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      exact (hcross hz hy hyz.symm).symm
    · obtain ⟨⟨i, hi⟩, hy⟩ := mem_iUnion.1 hy
      obtain ⟨⟨j, hj⟩, hz⟩ := mem_iUnion.1 hz
      obtain ⟨e, he, hze⟩ := mem_iUnion₂.1
        (show g y ∈ A' i from hgImgA i ▸ mem_image_of_mem g hy)
      obtain ⟨e', he', hze'⟩ := mem_iUnion₂.1
        (show g y ∈ A' j from hgImgA j ▸ hyz ▸ mem_image_of_mem g hz)
      obtain rfl := eq_of_mem_labelEdges hS' he he' hze hze'
      exact (hfb i hi).injOn hy hz (by rw [← hgA hy, ← hgA hz, hyz])
  · -- corresponding rims
    simp only [← Finset.coe_image]
    refine Subset.antisymm ?_ (fun z hz => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨f₀, hf₀, hzf⟩ := mem_iUnion₂.1 hz
      rcases hA.exists_mem_rim_iff.1 ⟨f₀, hf₀, rfl⟩ with
        ⟨he, x, hx, hxM, hxu⟩ | ⟨b, hb, hbb, ⟨σ, hσ⟩, he⟩
      · have hxb : x ∈ TriangleSurface.vertices (boundary S) :=
          TriangleSurface.mem_vertices.2 ⟨_, he, hx⟩
        obtain ⟨f', hf', hfe⟩ := hB.exists_mem_rim_iff.2 (.inl ⟨hedge _ he, h x,
          Finset.mem_image_of_mem h hx, fun hm => hxM ((hh.mark x hxb).2 hm),
          (huu (x, none) (hA.isEndLift_iff.2 ⟨hxb, by simp [hxM]⟩)).1 hxu⟩)
        refine mem_iUnion₂.2 ⟨f', hf', ?_⟩
        rw [hfe, ← hgImgE _ he]
        exact mem_image_of_mem g hzf
      · have hzA : g z ∈ A' (lab b) := hgImgA _ ▸ mem_image_of_mem g (mem_iUnion₂.2 ⟨_, he, hzf⟩)
        obtain ⟨e', he', hze'⟩ := mem_iUnion₂.1 hzA
        obtain ⟨f', hf', rfl⟩ := hB.exists_mem_rim_iff.2 (.inr ⟨h b, (hh.mark b hbb).1 hb,
          hh.bijOn.mapsTo hbb,
          ⟨σ, (huu (b, some σ) (hA.isEndLift_iff.2 ⟨hbb, by simp [hb]⟩)).1 hσ⟩,
          (hh.label b hbb hb).symm ▸ he'⟩)
        exact mem_iUnion₂.2 ⟨f', hf', hze'⟩
    · obtain ⟨f₀, hf₀, hzf⟩ := mem_iUnion₂.1 hz
      rcases hB.exists_mem_rim_iff.1 ⟨f₀, hf₀, rfl⟩ with
        ⟨he, x', hx', hxM, hxu⟩ | ⟨b', hb, hbb, ⟨σ, hσ⟩, he⟩
      · obtain ⟨e, he₀, hee⟩ := hedge' _ he
        rw [← hee] at hx'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
        have hxb : x ∈ TriangleSurface.vertices (boundary S) :=
          TriangleSurface.mem_vertices.2 ⟨_, he₀, hx⟩
        have hxM₀ : x ∉ M := fun hm => hxM ((hh.mark x hxb).1 hm)
        obtain ⟨f, hf, rfl⟩ := hA.exists_mem_rim_iff.2 (.inl ⟨he₀, x, hx, hxM₀,
          (huu (x, none) (hA.isEndLift_iff.2 ⟨hxb, by simp [hxM₀]⟩)).2 hxu⟩)
        rw [← hee, ← hgImgE _ he₀] at hzf
        exact image_mono (subset_biUnion_of_mem
          (u := fun f : Finset (V × Option Bool) =>
            convexHull ℝ ((f.image Prod.fst : Finset V) : Set V)) hf) hzf
      · obtain ⟨b, hbb', rfl⟩ := hh.bijOn.surjOn (Finset.mem_coe.2 hbb)
        have hb₀ := (hh.mark b hbb').2 hb
        have hzA : z ∈ g '' A (lab b) := (hgImgA _).symm ▸
          mem_iUnion₂.2 ⟨_, hh.label b hbb' hb₀ ▸ he, hzf⟩
        obtain ⟨y, hy, rfl⟩ := hzA
        obtain ⟨e, he₀, hye⟩ := mem_iUnion₂.1 hy
        obtain ⟨f, hf, rfl⟩ := hA.exists_mem_rim_iff.2 (.inr ⟨b, hb₀, hbb',
          ⟨σ, (huu (b, some σ) (hA.isEndLift_iff.2 ⟨hbb', by simp [hb₀]⟩)).2 hσ⟩, he₀⟩)
        exact mem_image_of_mem g (mem_iUnion₂.2 ⟨f, hf, hye⟩)

end LowDimensionalTopology.Tower

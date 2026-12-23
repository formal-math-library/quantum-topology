/-
The triangles of the flat discs of a listed manifold form a surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.BandPieces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetStars

/-!
# The triangles of a placed surface

In a listed three-manifold the flat discs of labelled numbers, cut into triangles at their
crossing points, form a surface.  The diagonal of a square is in two triangles and a side in one
for each tetrahedron at its face, so an edge is a boundary edge exactly when it lies in the
boundary of the manifold, and the boundary edges fill what the surface has there.  The triangles
at a crossing point are joined as the tetrahedra around its edge are.

## Main results

* `LowDimensionalTopology.Tower.exists_bandTriangles`: **the triangles of a placed surface**.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

section Sides

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ}
  (h : IsLabelledNumbers V x)
include h

omit h in
/-- A point of the surface has non-negative weights. -/
private theorem nonneg_of_mem_band {z : Fin N → ℝ} (hz : z ∈ placedBand V x {0}) (i : Fin N) :
    0 ≤ z i := by
  obtain ⟨t, ⟨y, hy⟩, -, rfl⟩ := mem_iUnion.1 hz
  exact (placeMap_mem_stdSimplex t hy).1 i

omit h in
/-- The middle of a segment has weight where one of the ends has. -/
private theorem midpoint_ne_zero_iff {a b : Fin N → ℝ} (ha : a ∈ placedBand V x {0})
    (hb : b ∈ placedBand V x {0}) (i : Fin N) :
    midpoint ℝ a b i ≠ 0 ↔ a i ≠ 0 ∨ b i ≠ 0 := by
  have h₁ := nonneg_of_mem_band ha i
  have h₂ := nonneg_of_mem_band hb i
  rw [midpoint_eq_smul_add]
  simp only [Pi.smul_apply, Pi.add_apply, invOf_eq_inv, smul_eq_mul]
  constructor
  · intro hne
    by_contra g
    push Not at g
    simp [g.1, g.2] at hne
  · intro g h0
    have : a i + b i = 0 := by linarith
    rcases g with g | g <;> exact g (by linarith)

omit h in
/-- **A segment of the surface lies over one tetrahedron.** -/
private theorem exists_tetrahedron_of_segment {a b : Fin N → ℝ}
    (hseg : segment ℝ a b ⊆ placedBand V x {0}) :
    ∃ t, ∀ i, a i ≠ 0 ∨ b i ≠ 0 → i ∈ range (V t) := by
  obtain ⟨t, y, -, he⟩ := mem_iUnion.1 (hseg (midpoint_mem_segment a b))
  refine ⟨t, fun i hi => by_contra fun g => ?_⟩
  refine (midpoint_ne_zero_iff (hseg (left_mem_segment ℝ a b))
    (hseg (right_mem_segment ℝ a b)) i).2 hi ?_
  rw [← he]
  exact placeMap_apply_of_notMem t _ fun c hc => g ⟨c, hc⟩

/-- A triangle in the labels of a tetrahedron is one of it. -/
private theorem exists_piece_of_labels {s : Finset (Fin N → ℝ)} (hs : s ∈ bandTriangles V x)
    {u : Fin n} (hu : ∀ z ∈ s, ∀ i, z i ≠ 0 → i ∈ range (V u)) :
    ∃ k j, j < x (u, k.castLE (by norm_num)) ∧
      ∃ p ∈ discPieces k, p.image (placedCorner V x u k j) = s := by
  obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
  obtain rfl : t = u := by_contra fun htu => by
    obtain ⟨c, hc⟩ := exists_label_notMem h.label_injective h.eq_of_range_eq (Ne.symm htu)
    obtain ⟨z, hz, hzi⟩ := (mem_range_iff_exists_ne_zero h hj hp _).1 ⟨c, rfl⟩
    exact hc (hu z hz _ hzi)
  exact ⟨k, j, hj, p, hp, rfl⟩

/-- A tetrahedron at three labels has one more. -/
private theorem exists_label_notMem_face {w : Finset (Fin N)} (hw : w.card = 3) (u : Fin n) :
    ∃ c, V u c ∉ w := by
  classical
  by_contra! hall
  have := Finset.card_le_card
    (Finset.image_subset_iff.2 fun c (_ : c ∈ Finset.univ) => hall c)
  rw [Finset.card_image_of_injective _ (h.label_injective u), Finset.card_univ,
    Fintype.card_fin, hw] at this
  omega

/-- A tetrahedron at three labels has every label but one among them. -/
private theorem mem_face_of_ne {w : Finset (Fin N)} (hw : w.card = 3) {u : Fin n}
    (hsub : w ⊆ Finset.univ.image (V u)) {c : Fin 4} (hc : V u c ∉ w) {b : Fin 4} (hb : b ≠ c) :
    V u b ∈ w := by
  classical
  have he : w = (Finset.univ.erase c).image (V u) := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hsub hi)
      exact Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨fun g => hc (g ▸ hi), Finset.mem_univ _⟩)
    · rw [Finset.card_image_of_injective _ (h.label_injective u), Finset.card_erase_of_mem
        (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, hw]
  rw [he]
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)

/-- **A side in a face is in one triangle for each tetrahedron at the face.** -/
private theorem degree_side {a b : Fin N → ℝ} (ha : a ∈ vertices (bandTriangles V x))
    (hb : b ∈ vertices (bandTriangles V x)) (hab : a ≠ b)
    (hseg : segment ℝ a b ⊆ placedBand V x {0}) {w : Finset (Fin N)} (hw : w.card = 3)
    (hiff : ∀ i, i ∈ w ↔ a i ≠ 0 ∨ b i ≠ 0) :
    degree (bandTriangles V x) {a, b} =
      (Finset.univ.filter fun u => w ⊆ Finset.univ.image (V u)).card := by
  classical
  set A := fun u => (bandTriangles V x).filter fun s =>
    {a, b} ⊆ s ∧ ∀ z ∈ s, ∀ i, z i ≠ 0 → i ∈ range (V u) with hA
  have e : (bandTriangles V x).filter (fun s => {a, b} ⊆ s) =
      (Finset.univ.filter fun u => w ⊆ Finset.univ.image (V u)).biUnion A := by
    ext s
    simp only [hA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hs, habs⟩ => ?_, fun ⟨u, _, hs, habs, _⟩ => ⟨hs, habs⟩⟩
    obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
    have hlab : ∀ z ∈ p.image (placedCorner V x t k j), ∀ i, z i ≠ 0 → i ∈ range (V t) :=
      fun z hz i hi => (mem_range_iff_exists_ne_zero h hj hp i).2 ⟨z, hz, hi⟩
    refine ⟨t, fun i hi => ?_, hs, habs, hlab⟩
    rw [Finset.mem_image]
    obtain ⟨c, hc⟩ : i ∈ range (V t) := ((hiff i).1 hi).elim
      (fun g => hlab a (habs (by simp)) i g) fun g => hlab b (habs (by simp)) i g
    exact ⟨c, Finset.mem_univ _, hc⟩
  rw [degree, e, Finset.card_biUnion fun u _ v _ huv => Finset.disjoint_left.2 fun s hs hs' => ?_,
    Finset.card_eq_sum_ones]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hsub := (Finset.mem_filter.1 hu).2
    obtain ⟨c, hc⟩ := exists_label_notMem_face h hw u
    have hin : ∀ i, a i ≠ 0 ∨ b i ≠ 0 → i ∈ range (V u) := fun i hi => by
      obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 (hsub ((hiff i).2 hi))
      exact ⟨b', rfl⟩
    refine card_bandTriangles_side h ha hb hab hseg (fun i hi => hin i (Or.inl hi))
      (fun i hi => hin i (Or.inr hi)) (c := c) ?_ ?_ <;>
      exact not_not.1 fun g => hc ((hiff _).2 (by simp [g]))
  · obtain ⟨hs, -, hlab⟩ := Finset.mem_filter.1 hs
    obtain ⟨k, j, hj, p, hp, rfl⟩ := exists_piece_of_labels h hs hlab
    obtain ⟨c, hc⟩ := exists_label_notMem h.label_injective h.eq_of_range_eq huv.symm
    obtain ⟨z, hz, hzi⟩ := (mem_range_iff_exists_ne_zero h hj hp _).1 ⟨c, rfl⟩
    exact hc ((Finset.mem_filter.1 hs').2.2 z hz _ hzi)

/-- **An edge is a diagonal or a side in a face.** -/
private theorem exists_of_mem_edges {e : Finset (Fin N → ℝ)}
    (he : e ∈ edges (bandTriangles V x)) :
    ∃ a b, e = {a, b} ∧ a ≠ b ∧ a ∈ vertices (bandTriangles V x) ∧
      b ∈ vertices (bandTriangles V x) ∧ segment ℝ a b ⊆ placedBand V x {0} ∧
      ∃ w : Finset (Fin N), (∀ i, i ∈ w ↔ a i ≠ 0 ∨ b i ≠ 0) ∧
        (w.card = 3 ∨ w.card = 4 ∧ degree (bandTriangles V x) {a, b} = 2) := by
  classical
  obtain ⟨h2, s, hs, hes⟩ := Canon.TriangleSurface.mem_edges.1 he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
  have hpc := ((discPieces_spec k).2 p hp).1
  obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 (hes (Finset.mem_insert_self a {b}))
  obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.1
    (hes (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have hne : e₁ ≠ e₂ := fun g => hab (congrArg _ g)
  obtain ⟨hy, hl⟩ := discCorner_mem h.numbers hj (hpc he₁)
  obtain ⟨hy', hl'⟩ := discCorner_mem h.numbers hj (hpc he₂)
  refine ⟨_, _, rfl, hab,
    Canon.TriangleSurface.mem_vertices.2 ⟨_, hs, Finset.mem_image_of_mem _ he₁⟩,
    Canon.TriangleSurface.mem_vertices.2 ⟨_, hs, Finset.mem_image_of_mem _ he₂⟩,
    segment_subset_placedBand hj hy hl hy' hl', ?_⟩
  have hinj := h.label_injective t
  have hlabel : ∀ i, (placedCorner V x t k j e₁ i ≠ 0 ∨ placedCorner V x t k j e₂ i ≠ 0) ↔
      ∃ b, (b = e₁.1 ∨ b = e₁.2 ∨ b = e₂.1 ∨ b = e₂.2) ∧ V t b = i := fun i => by
    rw [placedCorner_ne_zero_iff h hj (hpc he₁), placedCorner_ne_zero_iff h hj (hpc he₂)]
    simp [or_and_right, exists_or, eq_comm (a := i), or_assoc]
  by_cases hc : ∃ c, c ≠ e₁.1 ∧ c ≠ e₁.2 ∧ c ≠ e₂.1 ∧ c ≠ e₂.2
  · obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := hc
    refine ⟨(Finset.univ.erase c).image (V t), fun i => ?_, Or.inl ?_⟩
    · rw [hlabel, Finset.mem_image]
      refine exists_congr fun b => and_congr_left fun _ => ?_
      rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
      refine ⟨eq_end_of_ne k e₁ (hpc he₁) e₂ (hpc he₂) hne c hc₁ hc₂ hc₃ hc₄ b, ?_⟩
      rintro (rfl | rfl | rfl | rfl) g <;> subst g <;> contradiction
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, Fintype.card_fin]
  · push Not at hc
    have hall : ∀ c : Fin 4, c = e₁.1 ∨ c = e₁.2 ∨ c = e₂.1 ∨ c = e₂.2 := fun c => by
      by_contra g
      simp only [not_or] at g
      exact g.2.2.2 (hc c g.1 g.2.1 g.2.2.1)
    refine ⟨Finset.univ.image (V t), fun i => ?_, Or.inr ⟨?_, ?_⟩⟩
    · simp [hlabel, hall]
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← card_discPieces_diagonal k p hp e₁ he₁ e₂ he₂ hne hall, degree]
    refine Eq.trans ?_ (Finset.card_image_of_injOn
      (f := fun q => q.image (placedCorner V x t k j)) ?_)
    · congr 1
      ext s'
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hs', hsub⟩
        obtain ⟨t', k', j', hj', q, hq, rfl⟩ := mem_bandTriangles.1 hs'
        have hrange : ∀ b, V t b ∈ range (V t') := fun b => by
          rcases (hlabel (V t b)).2 ⟨b, hall b, rfl⟩ with g | g
          · exact (mem_range_iff_exists_ne_zero h hj' hq _).2 ⟨_, hsub (by simp), g⟩
          · exact (mem_range_iff_exists_ne_zero h hj' hq _).2 ⟨_, hsub (by simp), g⟩
        obtain rfl : t' = t := by_contra fun g => by
          obtain ⟨c, hc⟩ := exists_label_notMem h.label_injective h.eq_of_range_eq g
          exact hc (hrange c)
        have hqc := ((discPieces_spec k').2 q hq).1
        obtain ⟨d, hd, hde⟩ := Finset.mem_image.1 (hsub (Finset.mem_insert_self _ _))
        obtain ⟨hyd, hld⟩ := discCorner_mem h.numbers hj' (hqc hd)
        rw [placeMap_injective h.label_injective t' hde] at hld
        obtain ⟨rfl, rfl⟩ := eq_of_discLevel_eq h hj' hj hy hld hl
        have hmem : ∀ {d}, d ∈ crossingPairs k' →
            placedCorner V x t' k' j' d ∈ q.image (placedCorner V x t' k' j') → d ∈ q :=
          fun hd hm => by
            obtain ⟨d', hd', hdd⟩ := Finset.mem_image.1 hm
            exact placedCorner_injOn h hj (hqc hd') hd hdd ▸ hd'
        exact ⟨q, ⟨hq, Finset.insert_subset (hmem (hpc he₁) (hsub (by simp)))
          (Finset.singleton_subset_iff.2 (hmem (hpc he₂) (hsub (by simp))))⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hsub⟩, rfl⟩
        refine ⟨mem_bandTriangles.2 ⟨t, k, j, hj, q, hq, rfl⟩, ?_⟩
        have h₁ : e₁ ∈ q := hsub (by simp)
        have h₂ : e₂ ∈ q := hsub (by simp)
        simp [Finset.insert_subset_iff, Finset.mem_image_of_mem _ h₁,
          Finset.mem_image_of_mem _ h₂]
    · intro q hq q' hq' g
      have hq := ((discPieces_spec k).2 q (Finset.mem_filter.1 hq).1).1
      have hq' := ((discPieces_spec k).2 q' (Finset.mem_filter.1 hq').1).1
      refine Finset.coe_injective (((placedCorner_injOn h hj).image_eq_image_iff
        (Finset.coe_subset.2 hq) (Finset.coe_subset.2 hq')).1 ?_)
      simpa using congrArg (fun r : Finset (Fin N → ℝ) => (r : Set (Fin N → ℝ))) g

/-- Two triangles of one tetrahedron at a point are adjacent there. -/
private theorem adj_of_labels {v : Fin N → ℝ} {s s' : Finset (Fin N → ℝ)}
    (hs : s ∈ bandTriangles V x) (hs' : s' ∈ bandTriangles V x) (hv : v ∈ s) (hv' : v ∈ s')
    {u : Fin n} (hu : ∀ z ∈ s, ∀ i, z i ≠ 0 → i ∈ range (V u))
    (hu' : ∀ z ∈ s', ∀ i, z i ≠ 0 → i ∈ range (V u)) :
    Adj (bandTriangles V x) (v ∈ ·) s s' := by
  classical
  obtain ⟨k, j, hj, p, hp, rfl⟩ := exists_piece_of_labels h hs hu
  obtain ⟨k', j', hj', q, hq, rfl⟩ := exists_piece_of_labels h hs' hu'
  have hpc := ((discPieces_spec k).2 p hp).1
  have hqc := ((discPieces_spec k').2 q hq).1
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨e', he', hee⟩ := Finset.mem_image.1 hv'
  obtain ⟨hy, hl⟩ := discCorner_mem h.numbers hj (hpc he)
  obtain ⟨hy', hl'⟩ := discCorner_mem h.numbers hj' (hqc he')
  rw [placeMap_injective h.label_injective u hee] at hl'
  obtain ⟨rfl, rfl⟩ := eq_of_discLevel_eq h hj' hj hy hl' hl
  obtain rfl : e' = e := placedCorner_injOn h hj (hqc he') (hpc he) hee
  obtain ⟨e₂, he₂, hne, he₂'⟩ := exists_common_mem_discPieces k' p hp q hq e' he he'
  refine ⟨hs, hs', {placedCorner V x u k' j' e', placedCorner V x u k' j' e₂},
    Canon.TriangleSurface.mem_edges.2 ⟨Finset.card_pair fun g =>
      hne (placedCorner_injOn h hj (hpc he) (hpc he₂) g).symm, _, hs,
        Finset.insert_subset hv (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ he₂))⟩,
    Finset.mem_insert_self _ _,
    Finset.insert_subset hv (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ he₂)),
    Finset.insert_subset hv' (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ he₂'))⟩

/-- **Two tetrahedra at a face have adjacent triangles at a point of the face.** -/
private theorem exists_adj_across {v : Fin N → ℝ} (hv : v ∈ vertices (bandTriangles V x))
    {w : Finset (Fin N)} (hw : w.card = 3) (hvw : ∀ i, v i ≠ 0 → i ∈ w) {t u : Fin n}
    (ht : w ⊆ Finset.univ.image (V t)) (hu : w ⊆ Finset.univ.image (V u)) :
    ∃ s ∈ bandTriangles V x, ∃ s' ∈ bandTriangles V x, v ∈ s ∧ v ∈ s' ∧
      (∀ z ∈ s, ∀ i, z i ≠ 0 → i ∈ range (V t)) ∧
      (∀ z ∈ s', ∀ i, z i ≠ 0 → i ∈ range (V u)) ∧ Adj (bandTriangles V x) (v ∈ ·) s s' := by
  classical
  obtain ⟨hvb, hv2⟩ := (mem_vertices_bandTriangles h).1 hv
  have hrange : ∀ {t' : Fin n}, w ⊆ Finset.univ.image (V t') → ∀ {i}, i ∈ w → i ∈ range (V t') :=
    fun ht' i hi => by
      obtain ⟨b, -, g⟩ := Finset.mem_image.1 (ht' hi)
      exact ⟨b, g⟩
  obtain ⟨y, hy, rfl, k, j, hj, hl⟩ :=
    exists_disc_of_mem_placedBand h hvb fun i hi => hrange ht (hvw i hi)
  obtain ⟨e, he, hev⟩ := exists_eq_placedCorner h hj hy hl hv2
  rw [← hev] at hv hvb hvw ⊢
  obtain ⟨c, hc⟩ := exists_label_notMem_face h hw t
  obtain ⟨c', hc'⟩ := exists_label_notMem_face h hw u
  have hce : c ≠ e.1 ∧ c ≠ e.2 :=
    ⟨fun g => hc (hvw _ ((placedCorner_ne_zero_iff h hj he _).2 (Or.inl (congrArg _ g)))),
      fun g => hc (hvw _ ((placedCorner_ne_zero_iff h hj he _).2 (Or.inr (congrArg _ g))))⟩
  obtain ⟨e₂, he₂, hne, hc₁, hc₂, -, -⟩ := exists_sideInFace k e he c hce.1 hce.2
  have hqw : ∀ i, placedCorner V x t k j e₂ i ≠ 0 → i ∈ w := fun i hi => by
    rcases (placedCorner_ne_zero_iff h hj he₂ i).1 hi with rfl | rfl
    exacts [mem_face_of_ne h hw ht hc hc₁.symm, mem_face_of_ne h hw ht hc hc₂.symm]
  obtain ⟨p, hp, hep⟩ := exists_discPiece_mem k e₂ he₂
  have hq : placedCorner V x t k j e₂ ∈ vertices (bandTriangles V x) :=
    Canon.TriangleSurface.mem_vertices.2 ⟨_, mem_bandTriangles.2 ⟨t, k, j, hj, p, hp, rfl⟩,
      Finset.mem_image_of_mem _ hep⟩
  obtain ⟨hy₁, hl₁⟩ := discCorner_mem h.numbers hj he
  obtain ⟨hy₂, hl₂⟩ := discCorner_mem h.numbers hj he₂
  have hvq : placedCorner V x t k j e ≠ placedCorner V x t k j e₂ :=
    fun g => hne (placedCorner_injOn h hj he he₂ g).symm
  have hone : ∀ {t' : Fin n} {c'' : Fin 4}, w ⊆ Finset.univ.image (V t') → V t' c'' ∉ w →
      ∃ s ∈ bandTriangles V x, ({placedCorner V x t k j e, placedCorner V x t k j e₂} :
        Finset (Fin N → ℝ)) ⊆ s ∧ ∀ z ∈ s, ∀ i, z i ≠ 0 → i ∈ range (V t') := by
    intro t' c'' ht' hc''
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by
      rw [card_bandTriangles_side h (u := t') hv hq hvq
        (segment_subset_placedBand hj hy₁ hl₁ hy₂ hl₂)
        (fun i hi => hrange ht' (hvw i hi)) (fun i hi => hrange ht' (hqw i hi)) (c := c'')
        (not_not.1 fun g => hc'' (hvw _ g)) (not_not.1 fun g => hc'' (hqw _ g))]
      exact one_pos)
    obtain ⟨hs₁, hs₂, hs₃⟩ := Finset.mem_filter.1 hs
    exact ⟨s, hs₁, hs₂, hs₃⟩
  obtain ⟨s, hs, hsub, hlab⟩ := hone ht hc
  obtain ⟨s', hs', hsub', hlab'⟩ := hone hu hc'
  exact ⟨s, hs, s', hs', hsub (by simp), hsub' (by simp), hlab, hlab', hs, hs', _,
    Canon.TriangleSurface.mem_edges.2 ⟨Finset.card_pair hvq, s, hs, hsub⟩,
    Finset.mem_insert_self _ _, hsub, hsub'⟩

end Sides

/-- **The triangles of a placed surface.**  The flat discs of labelled numbers in a listed
three-manifold are triangulated by their crossing points as a surface of at most `2 * len * w`
triangles, whose boundary is what the discs have in the boundary of the manifold. -/
theorem exists_bandTriangles {w : ℕ} {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ}
    (hd : IsTetrahedronList d)
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) :
    ∃ T : Finset (Finset (Fin (d.1 + 1) → ℝ)),
      IsSurface T ∧ HasUniqueWeights T ∧ T.card ≤ 2 * ((tetraList d).length * w) ∧
      (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand V x {0} ∧
      (∀ z : Fin (d.1 + 1) → ℝ, z ∈ TriangleSurface.vertices T ↔
        z ∈ placedBand V x {0} ∧ ∃ a b, ∀ i, z i ≠ 0 → i = a ∨ i = b) ∧
      (∀ t ∈ T, ∃ u : Fin (tetraList d).length, ∀ z ∈ t, ∀ i, z i ≠ 0 → i ∈ range (V u)) ∧
      (∀ z ∈ TriangleSurface.vertices T, ∀ z' ∈ TriangleSurface.vertices T, z ≠ z' →
        segment ℝ z z' ⊆ placedBand V x {0} →
        (∃ a b c, ∀ i, z i ≠ 0 ∨ z' i ≠ 0 → i = a ∨ i = b ∨ i = c) →
          ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ edges T) ∧
      (∀ e ∈ edges T, e ∈ TriangleSurface.boundary T ↔
        convexHull ℝ (e : Set (Fin (d.1 + 1) → ℝ)) ⊆ edgeSet (tetrahedraSpace d)) ∧
      (⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set (Fin (d.1 + 1) → ℝ))) =
        placedBand V x {0} ∩ edgeSet (tetrahedraSpace d) := by
  classical
  have hinj := hx.label_injective
  have hne := hx.eq_of_range_eq
  have hband : placedBand V x {0} ⊆ tetrahedraSpace d := fun z hz => by
    obtain ⟨t, y, -, rfl⟩ := mem_iUnion.1 hz
    exact iUnion_placeMap_eq_space hd hlab ▸ mem_iUnion.2 ⟨t, _, y.2, rfl⟩
  set T := bandTriangles V x with hT
  have hfill : (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand V x {0} :=
    iUnion_convexHull_bandTriangles hx
  have hlabels : ∀ s ∈ T, ∃ u, ∀ z ∈ s, ∀ i, z i ≠ 0 → i ∈ range (V u) := fun s hs => by
    obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
    exact ⟨t, fun z hz i hi => (mem_range_iff_exists_ne_zero hx hj hp i).2 ⟨z, hz, hi⟩⟩
  have hsurf : IsSurface T := by
    refine ⟨fun s hs => card_eq_three_of_mem_bandTriangles hx hs, fun e he => ?_,
      fun v s hs hvs s' hs' hvs' => ?_⟩
    · obtain ⟨a, b, rfl, hab, ha, hb, hseg, W, hiff, h3 | ⟨-, h2⟩⟩ := exists_of_mem_edges hx he
      · exact (degree_side hx ha hb hab hseg h3 hiff).trans_le
          (card_tetrahedra_at_face_le hd hlab hinj hne hman h3)
      · exact h2.le
    · obtain ⟨t₀, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hvs
      have hec := ((discPieces_spec k).2 p hp).1 he
      have hv : placedCorner V x t₀ k j e ∈ vertices T :=
        Canon.TriangleSurface.mem_vertices.2 ⟨_, hs, hvs⟩
      set v := placedCorner V x t₀ k j e with hvdef
      have hvAB : ∀ i, v i ≠ 0 ↔ i = V t₀ e.1 ∨ i = V t₀ e.2 := placedCorner_ne_zero_iff hx hj hec
      obtain ⟨u, hu⟩ := hlabels s' hs'
      have hwalk := reflTransGen_around_edge hd hlab hinj hne hman
        (fun g => fst_ne_snd_of_mem hec (hinj t₀ g)) ⟨e.1, rfl⟩ ⟨e.2, rfl⟩
        (hu v hvs' _ ((hvAB _).2 (Or.inl rfl))) (hu v hvs' _ ((hvAB _).2 (Or.inr rfl)))
      suffices key : ∀ u, Relation.ReflTransGen (fun t u => ∃ w : Finset (Fin (d.1 + 1)),
          w.card = 3 ∧ V t₀ e.1 ∈ w ∧ V t₀ e.2 ∈ w ∧ w ⊆ Finset.univ.image (V t) ∧
            w ⊆ Finset.univ.image (V u)) t₀ u →
          ∀ s' ∈ T, v ∈ s' → (∀ z ∈ s', ∀ i, z i ≠ 0 → i ∈ range (V u)) →
            Relation.ReflTransGen (Adj T (v ∈ ·)) (p.image (placedCorner V x t₀ k j)) s' from
        key u hwalk s' hs' hvs' hu
      intro u hwalk
      induction hwalk with
      | refl => exact fun s' hs' hvs' hu' => .single (adj_of_labels hx hs hs' hvs hvs'
          (fun z hz i hi => (mem_range_iff_exists_ne_zero hx hj hp i).2 ⟨z, hz, hi⟩) hu')
      | @tail t u _ hstep ih =>
        obtain ⟨W, h3, hA, hB, hWt, hWu⟩ := hstep
        intro s' hs' hvs' hu'
        obtain ⟨s₁, hs₁, s₂, hs₂, hv₁, hv₂, hl₁, hl₂, hadj⟩ := exists_adj_across hx hv h3
          (fun i hi => by rcases (hvAB i).1 hi with rfl | rfl <;> assumption) hWt hWu
        exact ((ih s₁ hs₁ hv₁ hl₁).tail hadj).tail (adj_of_labels hx hs₂ hs' hv₂ hvs' hl₂ hu')
  have hbdry : ∀ e ∈ edges T, e ∈ TriangleSurface.boundary T ↔
      convexHull ℝ (e : Set (Fin (d.1 + 1) → ℝ)) ⊆ edgeSet (tetrahedraSpace d) := by
    intro e he
    obtain ⟨a, b, rfl, hab, ha, hb, hseg, W, hiff, hcase⟩ := exists_of_mem_edges hx he
    rw [Finset.coe_pair, convexHull_pair]
    constructor
    · intro hbd z hz
      rcases hcase with h3 | ⟨-, h2⟩
      · refine mem_edgeSet_of_face hd hlab hinj hne hman h3
          ((degree_side hx ha hb hab hseg h3 hiff).symm.trans
            (TriangleSurface.mem_boundary.1 hbd).2) (hband (hseg hz)) fun i hi => (hiff i).2 ?_
        obtain ⟨r, r', -, -, -, rfl⟩ := hz
        by_contra g
        push Not at g
        simp [g.1, g.2] at hi
      · exact absurd ((TriangleSurface.mem_boundary.1 hbd).2.symm.trans h2) (by norm_num)
    · intro hsub
      obtain ⟨W', h3', hone, hsupp⟩ := exists_boundary_face hd hlab hinj hne hman
        (hsub (midpoint_mem_segment a b))
      have hle : W ⊆ W' := fun i hi => hsupp i ((midpoint_ne_zero_iff
        (hseg (left_mem_segment ℝ a b)) (hseg (right_mem_segment ℝ a b)) i).2 ((hiff i).1 hi))
      rcases hcase with h3 | ⟨h4, -⟩
      · obtain rfl := Finset.eq_of_subset_of_card_le hle (by omega)
        exact TriangleSurface.mem_boundary.2
          ⟨he, (degree_side hx ha hb hab hseg h3 hiff).trans hone⟩
      · have := Finset.card_le_card hle
        omega
  refine ⟨T, hsurf, hasUniqueWeights_bandTriangles hx, card_bandTriangles_le hw, hfill,
    fun z => mem_vertices_bandTriangles hx, hlabels, ?_, hbdry, ?_⟩
  · rintro z hz z' hz' hzz hseg ⟨a, b, c, habc⟩
    obtain ⟨t, ht⟩ := exists_tetrahedron_of_segment hseg
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, V t c₀ ∉ ({a, b, c} : Finset (Fin (d.1 + 1))) := by
      by_contra! hall
      have h₁ := Finset.card_le_card
        (Finset.image_subset_iff.2 fun i (_ : i ∈ Finset.univ) => hall i)
      rw [Finset.card_image_of_injective _ (hinj t), Finset.card_univ, Fintype.card_fin] at h₁
      exact absurd (h₁.trans Finset.card_le_three) (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₀
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by
      rw [card_bandTriangles_side hx hz hz' hzz hseg (fun i hi => ht i (Or.inl hi))
        (fun i hi => ht i (Or.inr hi)) (c := c₀)
        (not_not.1 fun g => hc₀ (habc _ (Or.inl g)))
        (not_not.1 fun g => hc₀ (habc _ (Or.inr g)))]
      exact one_pos)
    obtain ⟨hs₁, hs₂, -⟩ := Finset.mem_filter.1 hs
    exact Canon.TriangleSurface.mem_edges.2 ⟨Finset.card_pair hzz, s, hs₁, hs₂⟩
  · refine subset_antisymm (iUnion₂_subset fun e he => subset_inter ?_
      ((hbdry e (boundary_subset_edges he)).1 he)) ?_
    · obtain ⟨-, s, hs, hes⟩ := Canon.TriangleSurface.mem_edges.1 (boundary_subset_edges he)
      exact (convexHull_mono (Finset.coe_subset.2 hes)).trans
        (hfill ▸ subset_iUnion₂_of_subset s hs subset_rfl)
    rintro z ⟨hz, hzedge⟩
    obtain ⟨W, h3, hone, hsupp⟩ := exists_boundary_face hd hlab hinj hne hman hzedge
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
    have hWt := (Finset.mem_filter.1 ht).2
    obtain ⟨y, hy, rfl, k, j, hj, hl⟩ := exists_disc_of_mem_placedBand hx (t := t) hz fun i hi => by
      obtain ⟨b, -, g⟩ := Finset.mem_image.1 (hWt (hsupp i hi))
      exact ⟨b, g⟩
    obtain ⟨c, hc⟩ := exists_label_notMem_face hx h3 t
    obtain ⟨p, hp, f, hf₀, -, hsum⟩ := exists_discWeights hx.numbers hj hy hl
    have hpc := ((discPieces_spec k).2 p hp).1
    have hy1 := sum_discWeights hx.numbers hj hy hpc hsum
    have hoff : ∀ e ∈ p, f e ≠ 0 → c ≠ e.1 ∧ c ≠ e.2 := by
      intro e he hfe
      have key : ∀ b, b = e.1 ∨ b = e.2 → V t b ∈ W := fun b hb => hsupp _ (by
        rw [placeMap_apply_label hinj, ← hsum, sum_apply_ne_zero_iff (fun i _ => hf₀ i)
          fun i hi => (discCorner_mem hx.numbers hj (hpc hi)).1.1]
        exact ⟨e, he, hfe, (discCorner_ne_zero_iff hx.numbers hj (hpc he) b).2 hb⟩)
      exact ⟨fun g => hc (key c (Or.inl g)), fun g => hc (key c (Or.inr g))⟩
    obtain ⟨e₀, he₀, hfe₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy1.trans_ne one_ne_zero)
    obtain ⟨hc₁, hc₂⟩ := hoff e₀ he₀ hfe₀
    obtain ⟨e₁, he₁, hne₁, hc₃, hc₄, honly, hcard⟩ :=
      exists_sideInFace k e₀ (hpc he₀) c hc₁ hc₂
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (hcard.symm ▸ Nat.one_pos)
    obtain ⟨hq, hqe⟩ := Finset.mem_filter.1 hq
    set a := placedCorner V x t k j e₀ with hadef
    set b := placedCorner V x t k j e₁ with hbdef
    have hab : a ≠ b := fun g => hne₁ (placedCorner_injOn hx hj (hpc he₀) he₁ g).symm
    have hsub : ({a, b} : Finset (Fin (d.1 + 1) → ℝ)) ⊆ q.image (placedCorner V x t k j) :=
      Finset.insert_subset (Finset.mem_image_of_mem _ (hqe (by simp)))
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (hqe (by simp))))
    have hqT : q.image (placedCorner V x t k j) ∈ T :=
      mem_bandTriangles.2 ⟨t, k, j, hj, q, hq, rfl⟩
    have hedge : ({a, b} : Finset (Fin (d.1 + 1) → ℝ)) ∈ edges T :=
      Canon.TriangleSurface.mem_edges.2 ⟨Finset.card_pair hab, _, hqT, hsub⟩
    have hiff : ∀ i, i ∈ W ↔ a i ≠ 0 ∨ b i ≠ 0 := by
      intro i
      rw [placedCorner_ne_zero_iff hx hj (hpc he₀), placedCorner_ne_zero_iff hx hj he₁]
      constructor
      · intro hi
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (hWt hi)
        rcases eq_end_of_ne k e₀ (hpc he₀) e₁ he₁ hne₁.symm c hc₁ hc₂ hc₃ hc₄ c'
          (fun g => hc (g ▸ hi)) with rfl | rfl | rfl | rfl <;> simp
      · rintro ((rfl | rfl) | (rfl | rfl))
        exacts [mem_face_of_ne hx h3 hWt hc hc₁.symm, mem_face_of_ne hx h3 hWt hc hc₂.symm,
          mem_face_of_ne hx h3 hWt hc hc₃.symm, mem_face_of_ne hx h3 hWt hc hc₄.symm]
    have hva : a ∈ vertices T :=
      Canon.TriangleSurface.mem_vertices.2 ⟨_, hqT, hsub (by simp)⟩
    have hvb : b ∈ vertices T :=
      Canon.TriangleSurface.mem_vertices.2 ⟨_, hqT, hsub (by simp)⟩
    obtain ⟨hya, hla⟩ := discCorner_mem hx.numbers hj (hpc he₀)
    obtain ⟨hyb, hlb⟩ := discCorner_mem hx.numbers hj he₁
    have hbd : ({a, b} : Finset (Fin (d.1 + 1) → ℝ)) ∈ TriangleSurface.boundary T :=
      TriangleSurface.mem_boundary.2 ⟨hedge, (degree_side hx hva hvb hab
        (segment_subset_placedBand hj hya hla hyb hlb) h3 hiff).trans hone⟩
    refine mem_iUnion₂.2 ⟨_, hbd, ?_⟩
    rw [← hsum, map_sum, ← Finset.sum_filter_of_ne (p := fun e => f e ≠ 0)
      fun e _ g h0 => g (by rw [h0, zero_smul, map_zero])]
    simp only [map_smul]
    refine (convex_convexHull ℝ _).sum_mem (fun e _ => hf₀ e)
      (by rw [Finset.sum_filter_ne_zero]; exact hy1) fun e he => subset_convexHull ℝ _ ?_
    obtain ⟨hep, hfe⟩ := Finset.mem_filter.1 he
    rcases honly e (hpc hep) (hoff e hep hfe).1 (hoff e hep hfe).2 with rfl | rfl <;>
      simp [hadef, hbdef, placedCorner]

end LowDimensionalTopology.Tower

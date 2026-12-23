/-
The corner of the level set at a vertex of the polyhedron.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.Product
import Canon.Other.Proofs.Lemmas.Topology.DiscReplacement

/-!
# The corner at a vertex

The pieces of an edge and of a triangle meet the piece of a vertex over one point of their
simplices.  The corner of a vertex takes in as well the near halves of the pieces of its edges;
over a triangle it is then the path from the midpoint of one side through the vertex to the
midpoint of the other, times the circle of the triangle.

## Main definitions

* `Canon.ShadowRow.cornerPiece`: the corner;
* `Canon.ShadowRow.facesAt`: the faces at the vertex with a given number of vertices;
* `Canon.ShadowRow.farPlace`, `Canon.ShadowRow.pathPlace`: the places along an edge and along the
  path in a triangle.

## Main results

* `Canon.ShadowRow.bijOn_farPlace`: the near half of the piece of an edge is a product;
* `Canon.ShadowRow.bijOn_pathPlace`: the corner over a triangle is a product;
* `Canon.ShadowRow.mem_cornerPiece_cases`: what makes up a corner.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The faces of the polyhedron at a vertex with `n` vertices. -/
def facesAt (K : SimplicialComplex ℝ E) (X : Set E) (v : E) (n : ℕ) : Set (Finset E) :=
  {s | s ∈ (restrict K X).faces ∧ v ∈ s ∧ s.card = n}

/-- The piece of a vertex with the near halves of the pieces of its edges. -/
def cornerPiece (K : SimplicialComplex ℝ E) (X : Set E) (v : E) : Set E :=
  {x | (∀ u ∈ X, bary K u x ≤ bary K v x) ∧
    (x ∈ levelPiece K X {v} ∨ ∃ e ∈ facesAt K X v 2, x ∈ levelPiece K X e)}

/-- The place along an edge at a vertex, one at the midpoint. -/
def farPlace (K : SimplicialComplex ℝ E) (v : E) (e : Finset E) (x : E) : ℝ :=
  2 * ∑ u ∈ e.erase v, pieceWeight K e x u

/-- The place along the path in a triangle from the midpoint of the side `a` through the common
vertex to the midpoint of the side `c`. -/
def pathPlace (K : SimplicialComplex ℝ E) (t a c : Finset E) (x : E) : ℝ :=
  1 / 2 + ∑ u ∈ c, pieceWeight K t x u - ∑ u ∈ a, pieceWeight K t x u

variable {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {s t e f : Finset E} {x z : E}

omit [DecidableEq E] in
/-- The piece of a vertex is its own fibre. -/
theorem levelFibre_singleton : levelFibre K X {v} = levelPiece K X {v} :=
  Subset.antisymm (fun _ h => h.1) fun _ h =>
    ⟨h, fun u hu w hw => by rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hw]⟩

omit [DecidableEq E] in
theorem mem_of_lt_bary (hx : x ∈ levelPiece K X t) {u : E} (hu : u ∈ X) (h : 1 / 8 < bary K u x) :
    u ∈ t :=
  by_contra fun hn => (hx.2.2 u hu hn).not_gt h

/-- Pieces that meet belong to faces in one face of the polyhedron. -/
theorem union_mem_restrict (hs : s ∈ (restrict K X).faces) (ht : (t : Set E) ⊆ X)
    (hx : x ∈ levelPiece K X s) (hx' : x ∈ levelPiece K X t) :
    s ∪ t ∈ (restrict K X).faces :=
  ⟨union_mem_faces_of_mem_inter ⟨hx, hx'⟩ ((restrict K X).nonempty_of_mem_faces hs), by
    rw [Finset.coe_union]
    exact union_subset hs.2 ht⟩

/-- An edge at a vertex has one other end. -/
theorem exists_eq_pair (he : e ∈ facesAt K X v 2) : ∃ p, p ≠ v ∧ e = {v, p} := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (show (e.erase v).card = 1 by
    rw [Finset.card_erase_of_mem he.2.1, he.2.2])
  exact ⟨p, Finset.ne_of_mem_erase (hp ▸ Finset.mem_singleton_self p),
    by rw [← hp, Finset.insert_erase he.2.1]⟩

variable (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
include hcard

/-- Above one eighth by the weight times the size times the excess of the mean. -/
theorem bary_sub_eq (hs : (s : Set E) ⊆ X) (hne : s.Nonempty) (hx : x ∈ levelPiece K X s)
    (u : E) :
    bary K u x - 1 / 8 = pieceWeight K s x u * (s.card * (meanWeight K s x - 1 / 8)) := by
  rw [pieceWeight, div_mul_cancel₀]
  exact mul_ne_zero (Nat.cast_ne_zero.2 hne.card_pos.ne')
    (sub_pos.2 (lt_meanWeight hs hne hcard hx)).ne'

theorem pieceWeight_le_iff (hs : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hx : x ∈ levelPiece K X s) (u w : E) :
    pieceWeight K s x u ≤ pieceWeight K s x w ↔ bary K u x ≤ bary K w x := by
  rw [← mul_le_mul_iff_left₀ (mul_pos (Nat.cast_pos.2 hne.card_pos)
    (sub_pos.2 (lt_meanWeight hs hne hcard hx))), ← bary_sub_eq hcard hs hne hx,
    ← bary_sub_eq hcard hs hne hx, sub_le_sub_iff_right]

theorem pieceWeight_eq_zero_iff (hs : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hx : x ∈ levelPiece K X s) (u : E) : pieceWeight K s x u = 0 ↔ bary K u x = 1 / 8 := by
  rw [← sub_eq_zero (a := bary K u x), bary_sub_eq hcard hs hne hx, mul_eq_zero,
    or_iff_left (mul_ne_zero (Nat.cast_ne_zero.2 hne.card_pos.ne')
      (sub_pos.2 (lt_meanWeight hs hne hcard hx)).ne')]

theorem sum_pieceWeight (hs : (s : Set E) ⊆ X) (hne : s.Nonempty)
    (hx : x ∈ levelPiece K X s) : ∑ u ∈ s, pieceWeight K s x u = 1 := by
  have h := ((bijOn_piecePoint hs hne hcard).1.mapsTo hx).1.2
  rw [← h, Finset.univ_eq_attach]
  exact (Finset.sum_attach s fun u => pieceWeight K s x u).symm

/-- The pieces of two triangles at the vertex are disjoint. -/
theorem eq_of_mem_inter (hs : s ∈ facesAt K X v 3) (ht : t ∈ facesAt K X v 3)
    (hx : x ∈ levelPiece K X s) (hx' : x ∈ levelPiece K X t) : s = t := by
  have hu := union_mem_restrict hs.1 ht.1.2 hx hx'
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
    ((hcard _ hu).trans_eq hs.2.2.symm)).trans (Finset.eq_of_subset_of_card_le
      Finset.subset_union_right ((hcard _ hu).trans_eq ht.2.2.symm)).symm

/-- In a fibre all the weights of the face are more than one eighth. -/
theorem lt_bary_of_mem_levelFibre (hs : (s : Set E) ⊆ X) (hx : x ∈ levelFibre K X s)
    {u : E} (hu : u ∈ s) : 1 / 8 < bary K u x := by
  have hne : s.Nonempty := ⟨u, hu⟩
  refine lt_of_lt_of_eq (lt_meanWeight hs hne hcard hx.1) ?_
  rw [meanWeight, Finset.sum_congr rfl fun w hw => hx.2 w hw u hu, Finset.sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hne.card_pos.ne')]

omit hcard in
/-- The fibre point of a piece is in the same pieces of bigger faces. -/
theorem fibrePoint_mem_levelPiece_iff (hs : (s : Set E) ⊆ X) (hne : s.Nonempty) (hst : s ⊆ t)
    (hx : x ∈ levelPiece K X s) : fibrePoint K s x ∈ levelPiece K X t ↔ x ∈ levelPiece K X t := by
  obtain ⟨hf, hb⟩ := fibrePoint_spec hs hne hx
  have hm : 1 / 8 ≤ meanWeight K s x := by
    rw [meanWeight, le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)]
    simpa [mul_comm] using Finset.card_nsmul_le_sum s (fun u => bary K u x) (1 / 8) hx.2.1
  refine ⟨fun h => ⟨hx.1, fun u hu => ?_, fun u huX hu => ?_⟩,
    fun h => ⟨hf.1.1, fun u hu => ?_, fun u huX hu => ?_⟩⟩
  · by_cases hus : u ∈ s
    · exact hx.2.1 u hus
    · simpa [hb, hus] using h.2.1 u hu
  · have hus : u ∉ s := fun h' => hu (hst h')
    simpa [hb, hus] using h.2.2 u huX hu
  · rw [hb]
    split_ifs
    exacts [hm, h.2.1 u hu]
  · rw [hb, if_neg fun h' => hu (hst h')]
    exact h.2.2 u huX hu

/-- A corner takes more than one eighth from its vertex. -/
theorem lt_bary_of_mem_cornerPiece (hv : {v} ∈ (restrict K X).faces)
    (hx : x ∈ cornerPiece K X v) : 1 / 8 < bary K v x := by
  obtain ⟨hmax, h | ⟨e, he, h⟩⟩ := hx
  · exact lt_bary_of_mem_levelFibre hcard hv.2 (levelFibre_singleton (K := K) ▸ h)
      (Finset.mem_singleton_self v)
  · have hne : e.Nonempty := ⟨v, he.2.1⟩
    refine (lt_meanWeight he.1.2 hne hcard h).trans_le ?_
    rw [meanWeight, div_le_iff₀ (Nat.cast_pos.2 hne.card_pos), mul_comm]
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul e (fun u => bary K u x) (bary K v x)
      fun u hu => hmax u (he.1.2 hu)

omit [DecidableEq E] hcard in
theorem levelPiece_singleton_subset (hv : {v} ∈ (restrict K X).faces) :
    levelPiece K X {v} ⊆ cornerPiece K X v := by
  refine fun x hx => ⟨fun u hu => ?_, .inl hx⟩
  rcases eq_or_ne u v with rfl | h
  · rfl
  · exact (hx.2.2 u hu (by simpa using h)).trans (hx.2.1 v (Finset.mem_singleton_self v))

omit hcard in
theorem levelFibre_subset_cornerPiece (he : e ∈ facesAt K X v 2) :
    levelFibre K X e ⊆ cornerPiece K X v := by
  refine fun x hx => ⟨fun u hu => ?_, .inr ⟨e, he, hx.1⟩⟩
  by_cases hue : u ∈ e
  · exact (hx.2 u hue v he.2.1).le
  · exact (hx.1.2.2 u hu hue).trans (hx.1.2.1 v he.2.1)

/-- A point of a corner is in the piece of the vertex, or in the near half of the piece of one
edge with more than one eighth at both ends. -/
theorem mem_cornerPiece_cases (hx : x ∈ cornerPiece K X v) :
    x ∈ levelPiece K X {v} ∨
      ∃ e ∈ facesAt K X v 2, x ∈ levelPiece K X e ∧ ∀ u ∈ e, 1 / 8 < bary K u x := by
  refine hx.2.elim .inl fun ⟨e, he, h⟩ => ?_
  by_cases hall : ∀ u ∈ e, 1 / 8 < bary K u x
  · exact .inr ⟨e, he, h, hall⟩
  push Not at hall
  obtain ⟨u, hu, hux⟩ := hall
  have hv : {v} ∈ (restrict K X).faces :=
    (restrict K X).down_closed he.1 (Finset.singleton_subset_iff.2 he.2.1)
      (Finset.singleton_nonempty v)
  have huv : u ≠ v := fun e' => ((lt_bary_of_mem_cornerPiece hcard hv hx).trans_le (e' ▸ hux)).false
  have he2 : e = {v, u} := (Finset.eq_of_subset_of_card_le (by
    simp [Finset.insert_subset_iff, he.2.1, hu]) (by
      rw [he.2.2, Finset.card_pair huv.symm])).symm
  refine .inl ⟨h.1, fun w hw => ?_, fun w hwX hw => ?_⟩
  · rw [Finset.mem_singleton.1 hw]
    exact h.2.1 v he.2.1
  · by_cases hwe : w ∈ e
    · rw [he2, Finset.mem_insert, Finset.mem_singleton] at hwe
      rw [Finset.mem_singleton] at hw
      rw [hwe.resolve_left hw]
      exact hux
    · exact h.2.2 w hwX hwe

omit hcard in
theorem mem_cornerPiece_inter_iff (he : e ∈ facesAt K X v 2) :
    x ∈ cornerPiece K X v ∩ levelPiece K X e ↔
      x ∈ levelPiece K X e ∧ ∀ u ∈ e, bary K u x ≤ bary K v x := by
  refine ⟨fun h => ⟨h.2, fun u hu => h.1.1 u (he.1.2 hu)⟩,
    fun ⟨h, hle⟩ => ⟨⟨fun u hu => ?_, .inr ⟨e, he, h⟩⟩, h⟩⟩
  by_cases hue : u ∈ e
  · exact hle u hue
  · exact (h.2.2 u hu hue).trans (h.2.1 v he.2.1)

/-- The near half of the piece of an edge is a product with the fibre. -/
theorem bijOn_farPlace (he : e ∈ facesAt K X v 2) :
    BijOn (fun x => (fibrePoint K e x, farPlace K v e x)) (cornerPiece K X v ∩ levelPiece K X e)
      (levelFibre K X e ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨⟨heK, heX⟩, hve, hc⟩ := he
  have hne : e.Nonempty := ⟨v, hve⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (e.erase v).card = 1 by
    rw [Finset.card_erase_of_mem hve, hc])
  have hwe : w ∈ e := Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w)
  have hwv : w ≠ v := Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self w)
  have hfar : ∀ x, farPlace K v e x = 2 * pieceWeight K e x w := fun x => by simp [farPlace, hw]
  have hins : insert v {w} = e := by rw [← hw, Finset.insert_erase hve]
  have hnot : v ∉ ({w} : Finset E) := by simpa using hwv.symm
  have hsum : ∀ {x}, x ∈ levelPiece K X e →
      pieceWeight K e x v + pieceWeight K e x w = 1 := fun {x} hx => by
    rw [← sum_pieceWeight hcard heX hne hx]
    conv_rhs => enter [1]; rw [← hins]
    rw [Finset.sum_insert hnot, Finset.sum_singleton]
  obtain ⟨hb, hleft, hright⟩ := bijOn_piecePoint (K := K) heX hne hcard
  have hmem := @mem_cornerPiece_inter_iff E _ _ _ K X v e
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun p hp => ?_⟩
  · refine ⟨(fibrePoint_spec heX hne hx.2).1, ?_, ?_⟩
    · show 0 ≤ farPlace K v e x
      rw [hfar]
      have h0 := (hb.mapsTo hx.2).1.1 ⟨w, hwe⟩
      simp only at h0
      linarith
    · show farPlace K v e x ≤ 1
      rw [hfar]
      have := (pieceWeight_le_iff hcard heX hne hx.2 w v).2 (hx.1.1 w (heX hwe))
      have := hsum hx.2
      linarith
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [hfar, hfar] at h2
    refine hb.injOn hx.2 hy.2 (Prod.ext (funext fun u => ?_) h1)
    have hu : (u : E) ∈ insert v ({w} : Finset E) := by rw [hins]; exact u.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    have := hsum hx.2
    have := hsum hy.2
    rcases hu with h | h <;> simp only [h] <;> linarith
  · obtain ⟨hz, h0, h1⟩ := hp
    obtain ⟨hm, hwt, hfib⟩ := hright (fun u => if u = v then 1 - p.2 / 2 else p.2 / 2)
      (fun u _ => by split_ifs <;> linarith) (by
        rw [← hins, Finset.sum_insert hnot, Finset.sum_singleton, if_pos rfl, if_neg hwv]
        ring) p.1 hz
    refine ⟨_, (hmem ⟨⟨heK, heX⟩, hve, hc⟩).2 ⟨hm, fun u hu => ?_⟩, Prod.ext hfib ?_⟩
    · rw [← pieceWeight_le_iff hcard heX hne hm, hwt u hu, hwt v hve, if_pos rfl]
      split_ifs <;> linarith
    · show farPlace K v e _ = _
      rw [hfar, hwt w hwe, if_neg hwv]
      ring

/-- The corner over a triangle is the path through the vertex times the fibre. -/
theorem bijOn_pathPlace (ht : t ∈ facesAt K X v 3) {a c : Finset E} (ha : a ∈ facesAt K X v 2)
    (hc : c ∈ facesAt K X v 2) (hac : a ∪ c = t) :
    BijOn (fun x => (pathPlace K t a c x, fibrePoint K t x))
      (cornerPiece K X v ∩ levelPiece K X t) (Icc (0 : ℝ) 1 ×ˢ levelFibre K X t) := by
  obtain ⟨⟨htK, htX⟩, hvt, htc⟩ := ht
  have hne : t.Nonempty := ⟨v, hvt⟩
  obtain ⟨p, hpv, rfl⟩ := exists_eq_pair ha
  obtain ⟨q, hqv, rfl⟩ := exists_eq_pair hc
  have hins : insert v ({p, q} : Finset E) = t := by
    rw [← hac]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpq : p ≠ q := by
    rintro rfl
    rw [← hins] at htc
    simp [Finset.card_pair hpv.symm] at htc
  have hnot : v ∉ ({p, q} : Finset E) := by simp [hpv.symm, hqv.symm]
  have hpt : p ∈ t := by simp [← hins]
  have hqt : q ∈ t := by simp [← hins]
  have hplace : ∀ x, pathPlace K t {v, p} {v, q} x =
      1 / 2 + pieceWeight K t x q - pieceWeight K t x p := fun x => by
    rw [pathPlace, Finset.sum_pair hpv.symm, Finset.sum_pair hqv.symm]
    ring
  have hsum : ∀ {x}, x ∈ levelPiece K X t →
      pieceWeight K t x v + (pieceWeight K t x p + pieceWeight K t x q) = 1 := fun {x} hx => by
    rw [← sum_pieceWeight hcard htX hne hx]
    conv_rhs => enter [1]; rw [← hins]
    rw [Finset.sum_insert hnot, Finset.sum_pair hpq]
  obtain ⟨hb, hleft, hright⟩ := bijOn_piecePoint (K := K) htX hne hcard
  -- one of the two other weights vanishes
  have hzero : ∀ {x}, x ∈ cornerPiece K X v → x ∈ levelPiece K X t →
      pieceWeight K t x p = 0 ∨ pieceWeight K t x q = 0 := by
    intro x hx hxt
    simp only [pieceWeight_eq_zero_iff hcard htX hne hxt]
    rcases mem_cornerPiece_cases hcard hx with h | ⟨e, he, h, -⟩
    · exact .inl ((h.2.2 p (htX hpt) (by simpa using hpv)).antisymm (hxt.2.1 p hpt))
    · by_contra! hne'
      have h1 : p ∈ e := mem_of_lt_bary h (htX hpt) ((hxt.2.1 p hpt).lt_of_ne' hne'.1)
      have h2 : q ∈ e := mem_of_lt_bary h (htX hqt) ((hxt.2.1 q hqt).lt_of_ne' hne'.2)
      have := Finset.card_le_card (show insert v {p, q} ⊆ e by
        simp [Finset.insert_subset_iff, he.2.1, h1, h2])
      rw [hins, htc, he.2.2] at this
      omega
  have hnn : ∀ {x}, x ∈ levelPiece K X t →
      0 ≤ pieceWeight K t x p ∧ 0 ≤ pieceWeight K t x q ∧ 0 ≤ pieceWeight K t x v :=
    fun {x} hx => ⟨(hb.mapsTo hx).1.1 ⟨p, hpt⟩, (hb.mapsTo hx).1.1 ⟨q, hqt⟩,
      (hb.mapsTo hx).1.1 ⟨v, hvt⟩⟩
  have hmax : ∀ {x}, x ∈ cornerPiece K X v → x ∈ levelPiece K X t →
      pieceWeight K t x p ≤ pieceWeight K t x v ∧ pieceWeight K t x q ≤ pieceWeight K t x v :=
    fun {x} hx hxt => ⟨(pieceWeight_le_iff hcard htX hne hxt p v).2 (hx.1 p (htX hpt)),
      (pieceWeight_le_iff hcard htX hne hxt q v).2 (hx.1 q (htX hqt))⟩
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun r hr => ?_⟩
  · refine ⟨?_, (fibrePoint_spec htX hne hx.2).1⟩
    show pathPlace K t {v, p} {v, q} x ∈ Icc (0 : ℝ) 1
    rw [hplace]
    have := hmax hx.1 hx.2
    have := hnn hx.2
    have := hsum hx.2
    rcases hzero hx.1 hx.2 with h | h <;> constructor <;> linarith
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [hplace, hplace] at h1
    refine hb.injOn hx.2 hy.2 (Prod.ext (funext fun u => ?_) h2)
    have hu : (u : E) ∈ insert v ({p, q} : Finset E) := by rw [hins]; exact u.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have := hsum hx.2
    have := hsum hy.2
    have := hnn hx.2
    have := hnn hy.2
    rcases hzero hx.1 hx.2 with h | h <;> rcases hzero hy.1 hy.2 with h' | h' <;>
      rcases hu with e | e | e <;> simp only [e] <;> linarith
  · obtain ⟨⟨h0, h1⟩, hz⟩ := hr
    set w : E → ℝ := fun u => if u = v then 1 - |r.1 - 1 / 2| else
      if u = q then max 0 (r.1 - 1 / 2) else max 0 (1 / 2 - r.1)
    have habs : |r.1 - 1 / 2| = max 0 (r.1 - 1 / 2) + max 0 (1 / 2 - r.1) := by
      rcases le_total r.1 (1 / 2) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
    have hle : |r.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hwp : w p = max 0 (1 / 2 - r.1) := by simp only [w, if_neg hpv, if_neg hpq]
    have hwq : w q = max 0 (r.1 - 1 / 2) := by simp only [w, if_neg hqv, if_true]
    obtain ⟨hm, hwt, hfib⟩ := hright w (fun u _ => by
        simp only [w]
        split_ifs
        exacts [by linarith, le_max_left _ _, le_max_left _ _]) (by
        rw [← hins, Finset.sum_insert hnot, Finset.sum_pair hpq, hwp, hwq]
        simp only [w, if_pos rfl]
        linarith) r.2 hz
    set x := piecePoint K t w r.2
    have hwv : w v = 1 - |r.1 - 1 / 2| := if_pos rfl
    have hbound : ∀ u ∈ X, bary K u x ≤ bary K v x := by
      intro u huX
      by_cases hut : u ∈ t
      · rw [← pieceWeight_le_iff hcard htX hne hm, hwt u hut, hwt v hvt, hwv]
        simp only [w]
        split_ifs
        · rfl
        · linarith [le_max_left 0 (1 / 2 - r.1)]
        · linarith [le_max_left 0 (r.1 - 1 / 2)]
      · exact (hm.2.2 u huX hut).trans (hm.2.1 v hvt)
    have hone : ∀ a₁ b₁, insert v {a₁, b₁} = t → w b₁ = 0 → b₁ ∈ t → x ∈ levelPiece K X {v, a₁} := by
      intro a₁ b₁ h' hb1 hbt
      refine ⟨hm.1, fun u hu => hm.2.1 u ?_, fun u huX hu => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [← h']
        rcases hu with rfl | rfl <;> simp
      · by_cases hut : u ∈ t
        · have : u = b₁ := by
            rw [← h'] at hut
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hut hu
            tauto
          rw [this]
          exact ((pieceWeight_eq_zero_iff hcard htX hne hm b₁).1 (by rw [hwt b₁ hbt, hb1])).le
        · exact hm.2.2 u huX hut
    refine ⟨x, ⟨⟨hbound, .inr ?_⟩, hm⟩, Prod.ext ?_ hfib⟩
    · rcases le_total r.1 (1 / 2) with h | h
      · exact ⟨_, ha, hone p q hins (by rw [hwq, max_eq_left (by linarith)]) hqt⟩
      · exact ⟨_, hc, hone q p (by rw [Finset.pair_comm, hins])
          (by rw [hwp, max_eq_left (by linarith)]) hpt⟩
    · show pathPlace K t {v, p} {v, q} x = r.1
      rw [hplace, hwt q hqt, hwt p hpt, hwp, hwq]
      rcases le_total r.1 (1 / 2) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring

omit [DecidableEq E] hcard in
theorem pathPlace_swap (t a c : Finset E) (x : E) :
    pathPlace K t c a x = 1 - pathPlace K t a c x := by
  simp only [pathPlace]
  ring

/-- The end of the path on a side is where it meets the fibre of the side. -/
theorem mem_levelFibre_iff_pathPlace (ht : t ∈ facesAt K X v 3) {a c : Finset E}
    (ha : a ∈ facesAt K X v 2) (hc : c ∈ facesAt K X v 2) (hac : a ∪ c = t)
    (hx : x ∈ cornerPiece K X v ∩ levelPiece K X t) :
    x ∈ levelFibre K X a ↔ pathPlace K t a c x = 0 := by
  obtain ⟨⟨htK, htX⟩, hvt, htc⟩ := ht
  have hne : t.Nonempty := ⟨v, hvt⟩
  obtain ⟨p, hpv, rfl⟩ := exists_eq_pair ha
  obtain ⟨q, hqv, rfl⟩ := exists_eq_pair hc
  have hins : insert v ({p, q} : Finset E) = t := by
    rw [← hac]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpq : p ≠ q := by
    rintro rfl
    rw [← hins] at htc
    simp [Finset.card_pair hpv.symm] at htc
  have hnot : v ∉ ({p, q} : Finset E) := by simp [hpv.symm, hqv.symm]
  have hpt : p ∈ t := by simp [← hins]
  have hqt : q ∈ t := by simp [← hins]
  have hsum : pieceWeight K t x v + (pieceWeight K t x p + pieceWeight K t x q) = 1 := by
    rw [← sum_pieceWeight hcard htX hne hx.2]
    conv_rhs => enter [1]; rw [← hins]
    rw [Finset.sum_insert hnot, Finset.sum_pair hpq]
  have hplace : pathPlace K t {v, p} {v, q} x =
      1 / 2 + pieceWeight K t x q - pieceWeight K t x p := by
    rw [pathPlace, Finset.sum_pair hpv.symm, Finset.sum_pair hqv.symm]
    ring
  have hpv' := (pieceWeight_le_iff hcard htX hne hx.2 p v).2 (hx.1.1 p (htX hpt))
  have hq0 : 0 ≤ pieceWeight K t x q :=
    ((bijOn_piecePoint (K := K) htX hne hcard).1.mapsTo hx.2).1.1 ⟨q, hqt⟩
  rw [hplace]
  constructor
  · intro hxa
    have hq : pieceWeight K t x q = 0 := (pieceWeight_eq_zero_iff hcard htX hne hx.2 q).2
      (le_antisymm (hxa.1.2.2 q (htX hqt) (by simp [hqv, hpq.symm])) (hx.2.2.1 q hqt))
    have he := hxa.2 p (by simp) v (by simp)
    have h1 := (pieceWeight_le_iff hcard htX hne hx.2 v p).2 he.ge
    linarith
  · intro h0
    have hq : pieceWeight K t x q = 0 := by linarith
    have hq8 := (pieceWeight_eq_zero_iff hcard htX hne hx.2 q).1 hq
    have hvp : bary K v x ≤ bary K p x :=
      (pieceWeight_le_iff hcard htX hne hx.2 v p).1 (by linarith)
    have hpv'' : bary K p x ≤ bary K v x := hx.1.1 p (htX hpt)
    refine ⟨⟨hx.2.1, fun u hu => hx.2.2.1 u ?_, fun u huX hu => ?_⟩, fun u hu w hw => ?_⟩
    · rw [← hins]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    · by_cases hut : u ∈ t
      · rw [← hins] at hut
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hut hu
        obtain rfl : u = q := by tauto
        exact hq8.le
      · exact hx.2.2.2 u huX hut
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> linarith

omit hcard in
/-- An edge at the vertex in a triangle is one of two sides that cover it. -/
theorem eq_or_eq_of_subset (he : e ∈ facesAt K X v 2) {a c : Finset E} (ha : a ∈ facesAt K X v 2)
    (hc : c ∈ facesAt K X v 2) (hsub : e ⊆ a ∪ c) : e = a ∨ e = c := by
  obtain ⟨r, hrv, rfl⟩ := exists_eq_pair he
  have h : ∀ f ∈ facesAt K X v 2, r ∈ f → ({v, r} : Finset E) = f := fun f hf hr =>
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hf.2.1, hr])
      (by rw [hf.2.2, Finset.card_pair hrv.symm])
  exact (Finset.mem_union.1 (hsub (by simp))).imp (h a ha) (h c hc)

end Canon.ShadowRow

end

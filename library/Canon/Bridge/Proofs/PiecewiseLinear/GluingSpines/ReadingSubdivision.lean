/-
Readings of gluings pass to subdivisions.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularBlocks
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision

/-!
# Readings of gluings pass to subdivisions

In a subdivision of a triangulated simple polyhedron each wing lies over a wing of the given
complex.  A step of wings lies over a step or a single wing, and conversely steps lift, so a
gluing read from the given complex is read from the subdivision, with the same nodes and with
germs on the edges of the given ones.

## Main results

* `Canon.GluingSpines.exists_linked_over`: linked wings lift.
* `Canon.GluingSpines.exists_isReading_of_isSubdivision`: readings pass to subdivisions.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L L₁ : SimplicialComplex ℝ E}

/-- A wing of a subdivision lies over a wing when edge and triangle do. -/
def WingOver (p₁ p : Finset E × Finset E) : Prop :=
  openFace p₁.1 ⊆ openFace p.1 ∧ openFace p₁.2 ⊆ openFace p.2

/-- Faces with smaller open faces inside those of two faces keep their order. -/
theorem subset_of_openFace_subset {s s' u u' : Finset E} (hu : u ∈ L.faces) (hu' : u' ∈ L.faces)
    (hne : s.Nonempty) (hss' : s ⊆ s') (h : openFace s ⊆ openFace u)
    (h' : openFace s' ⊆ openFace u') : u ⊆ u' := by
  obtain ⟨z, hz⟩ := openFace_nonempty hne
  exact face_subset_of_mem hu hu' (h hz) (convexHull_subset_of_openFace_subset h'
    (convexHull_mono (Finset.coe_subset.2 hss') (openFace_subset_convexHull s hz)))

variable [DecidableEq E]

omit [DecidableEq E] in
/-- A face with open face inside that of another has at most as many vertices. -/
theorem card_le_of_openFace_subset {s u : Finset E} (hs : s ∈ L₁.faces)
    (h : openFace s ⊆ openFace u) : s.card ≤ u.card :=
  AffineIndependent.card_le_card_of_subset_affineSpan (L₁.indep hs)
    (((subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_subset h)).trans
      (convexHull_subset_affineSpan _))

omit [DecidableEq E] in
/-- A vertex of the given complex in a smaller face is a vertex of the face around. -/
theorem mem_of_openFace_subset {s u : Finset E} {w : E} (hu : u ∈ L.faces) (hw : {w} ∈ L.faces)
    (hws : w ∈ s) (h : openFace s ⊆ openFace u) : w ∈ u :=
  Finset.singleton_subset_iff.1 (face_subset_of_mem hw hu
    (show w ∈ openFace ({w} : Finset E) by rw [openFace_singleton]; rfl)
    (convexHull_subset_of_openFace_subset h (subset_convexHull ℝ _ hws)))

/-- On an edge the coordinate at an end is largest there. -/
theorem bary_lt_bary_self {a b z : E} (hab : a ≠ b) (he : ({a, b} : Finset E) ∈ L.faces)
    (hz : z ∈ convexHull ℝ (({a, b} : Finset E) : Set E)) (hza : z ≠ a) :
    bary L a z < bary L a a := by
  have hself : bary L a a = 1 := by
    simpa using (bary_spec (L.down_closed he (by simp) (Finset.singleton_nonempty a))
      (x := a) (by simp)).2.2.1
  obtain ⟨h1, h2⟩ := bary_spec_pair hab he hz
  rw [hself]
  refine ((le_add_of_nonneg_right ((bary_spec he hz).1 b)).trans h1.le).lt_of_ne fun e1 ↦ hza ?_
  rw [← h2, e1, show bary L b z = 0 by linarith, one_smul, zero_smul, add_zero]

/-- Two small edges from a point of an edge towards one end are equal. -/
theorem eq_of_same_side {a b w x x' : E} (hab : a ≠ b) (he : ({a, b} : Finset E) ∈ L.faces)
    (hw : w ∈ convexHull ℝ (({a, b} : Finset E) : Set E))
    (hx : x ∈ convexHull ℝ (({a, b} : Finset E) : Set E))
    (hx' : x' ∈ convexHull ℝ (({a, b} : Finset E) : Set E))
    (hs : ({w, x} : Finset E) ∈ L₁.faces) (hs' : ({w, x'} : Finset E) ∈ L₁.faces)
    (hxw : x ≠ w)
    (hside : 0 < (bary L a x - bary L a w) * (bary L a x' - bary L a w)) : x = x' := by
  set d := bary L a x - bary L a w with hd
  set d' := bary L a x' - bary L a w with hd'
  have hsum : d + d' ≠ 0 := fun h0 ↦ by
    rw [show d' = -d by linarith, mul_neg] at hside
    linarith [mul_self_nonneg d]
  have hpos : 0 < d' / (d + d') ∧ 0 < d / (d + d') := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_pos h2 (by linarith), div_pos h1 (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg h2 (by linarith), div_pos_of_neg_of_neg h1 (by linarith)⟩
  have hle : d' / (d + d') + d / (d + d') = 1 := by
    rw [← add_div, add_comm d', div_self hsum]
  have hface : ∀ (y : E) (l : ℝ), 0 < l → l < 1 → w ≠ y →
      (1 - l) • w + l • y ∈ openFace ({w, y} : Finset E) := fun y l hl hl1 hne ↦
    ⟨fun z ↦ if z = w then 1 - l else l, fun z _ ↦ by dsimp only; split_ifs <;> linarith,
      by simp [Finset.sum_pair hne, hne.symm], by simp [Finset.sum_pair hne, hne.symm]⟩
  have hx'w : w ≠ x' := fun e ↦ by
    rw [hd', ← e, sub_self, mul_zero] at hside
    exact lt_irrefl _ hside
  have h1 := hface x _ hpos.1 (by linarith [hpos.2]) hxw.symm
  have h2 := hface x' _ hpos.2 (by linarith [hpos.1]) hx'w
  have hc := convex_convexHull ℝ (({a, b} : Finset E) : Set E)
  have hz := hc hw hx (show (0 : ℝ) ≤ 1 - d' / (d + d') by linarith [hpos.2]) hpos.1.le (by ring)
  have hz' := hc hw hx' (show (0 : ℝ) ≤ 1 - d / (d + d') by linarith [hpos.1]) hpos.2.le (by ring)
  set z := (1 - d' / (d + d')) • w + (d' / (d + d')) • x
  set z' := (1 - d / (d + d')) • w + (d / (d + d')) • x'
  have hbz : bary L a z = bary L a z' := by
    rw [bary_combination he hw hx (by linarith [hpos.2]) hpos.1.le (by ring) a,
      bary_combination he hw hx' (by linarith [hpos.1]) hpos.2.le (by ring) a,
      show bary L a x = d + bary L a w by linarith, show bary L a x' = d' + bary L a w by linarith]
    ring
  have hzz : z = z' := by
    obtain ⟨e1, e2⟩ := bary_spec_pair hab he hz
    obtain ⟨e1', e2'⟩ := bary_spec_pair hab he hz'
    rw [← e2, ← e2', show bary L b z = bary L b z' by linarith, hbz]
  have heq := face_eq_of_mem_openFace hs hs' h1 (hzz ▸ h2)
  have : x ∈ ({w, x'} : Finset E) := heq ▸ by simp
  simpa [hxw] using this

variable [FiniteDimensional ℝ E] (hL : L.faces.Finite) (hL₁ : L₁.faces.Finite)
  (hsub : IsSubdivision L₁ L) (h : IsSimpleSpine L.space)

include hsub h

/-- A small singular edge lies in a singular edge. -/
theorem exists_singularEdge_over {e₁ : Finset E} (he₁ : IsSingularEdge hL₁ e₁) :
    ∃ e, IsSingularEdge hL e ∧ openFace e₁ ⊆ openFace e := by
  obtain ⟨u, hu, hsubu⟩ := hsub.exists_openFace_subset he₁.1
  obtain ⟨z, hz⟩ := openFace_nonempty (L₁.nonempty_of_mem_faces he₁.1)
  have hzS : z ∈ singularSet hL := by
    rw [← singularSet_eq_of_isSubdivision hL hL₁ hsub h]
    exact (mem_singularSet_openFace_iff hL₁ he₁.1 hz).2 ⟨e₁, he₁.1, he₁.2.1, he₁.2.2, subset_rfl⟩
  obtain ⟨e, he, hec, hed, hue⟩ := (mem_singularSet_openFace_iff hL hu (hsubu hz)).1 hzS
  have := card_le_of_openFace_subset he₁.1 hsubu
  rw [he₁.2.1] at this
  obtain rfl := Finset.eq_of_subset_of_card_le hue (hec.le.trans this)
  exact ⟨u, ⟨he, hec, hed⟩, hsubu⟩

/-- Every wing of the subdivision lies over a wing. -/
theorem exists_wing_over {p₁ : Finset E × Finset E} (hp₁ : IsWing hL₁ p₁) :
    ∃ p, IsWing hL p ∧ WingOver p₁ p := by
  obtain ⟨he₁, he₁c, he₁d, hτ₁⟩ := hp₁
  obtain ⟨e, he, hesub⟩ := exists_singularEdge_over hL hL₁ hsub h ⟨he₁, he₁c, he₁d⟩
  obtain ⟨⟨hτ, hτc⟩, heτ⟩ := (mem_trianglesAt hL₁).1 hτ₁
  obtain ⟨u, hu, husub⟩ := hsub.exists_openFace_subset hτ
  have := card_le_of_openFace_subset hτ husub
  have := card_le_three h hu
  exact ⟨(e, u), ⟨he.1, he.2.1, he.2.2, (mem_trianglesAt hL).2 ⟨⟨hu, by dsimp only; omega⟩,
    subset_of_openFace_subset he.1 hu (L₁.nonempty_of_mem_faces he₁) heτ hesub husub⟩⟩,
    hesub, husub⟩

/-- The numbers of branch vertices at a common vertex agree. -/
theorem card_branch_eq {q : E} (hq : {q} ∈ L.faces) (hq₁ : {q} ∈ L₁.faces) :
    (branchVertices (linkEdges hL₁ q)).card = (branchVertices (linkEdges hL q)).card := by
  obtain ⟨n, hn⟩ := (isSpineComplex_of_isSimpleSpine hL h).link q hq
  obtain ⟨m, hm⟩ := (isSpineComplex_of_isSubdivision hL₁ hsub h).link q hq₁
  rw [hn.card_branch, hm.card_branch]
  have h0 : m ≠ 0 ↔ n ≠ 0 := by
    rw [← mem_singularSet_iff_ne_zero hL₁ hq₁ hm, ← mem_singularSet_iff_ne_zero hL hq hn,
      singularSet_eq_of_isSubdivision hL hL₁ hsub h]
  have h4 : m = 4 ↔ n = 4 := by
    have h1 : q ∈ nodes hL₁ ↔ q ∈ nodes hL := by
      rw [nodes_eq_of_isSubdivision hL hL₁ hsub h]
    exact ⟨fun e ↦ hn.card_branch.symm.trans (h1.1 ⟨hq₁, hm.card_branch.trans e⟩).2,
      fun e ↦ hm.card_branch.symm.trans (h1.2 ⟨hq, hn.card_branch.trans e⟩).2⟩
  rcases hn.count with e | e | e <;> rcases hm.count with e' | e' | e' <;> omega

/-- An end of a small singular edge inside a singular edge has two branch vertices. -/
theorem card_branch_of_mem_openFace {e : Finset E} {u : E} (he : IsSingularEdge hL e)
    (hu : u ∈ openFace e) (hu₁ : {u} ∈ L₁.faces) :
    (branchVertices (linkEdges hL₁ u)).card = 2 ∧ {u} ∉ L.faces := by
  have hnot : ({u} : Finset E) ∉ L.faces := fun hu' ↦ by
    have := congrArg Finset.card (face_eq_of_mem_openFace he.1 hu' hu
      (show u ∈ openFace ({u} : Finset E) by rw [openFace_singleton]; rfl))
    rw [he.2.1, Finset.card_singleton] at this
    omega
  refine ⟨?_, hnot⟩
  obtain ⟨m, hm⟩ := (isSpineComplex_of_isSubdivision hL₁ hsub h).link u hu₁
  have h0 : m ≠ 0 := by
    rw [← mem_singularSet_iff_ne_zero hL₁ hu₁ hm, singularSet_eq_of_isSubdivision hL hL₁ hsub h]
    exact (mem_singularSet_openFace_iff hL he.1 hu).2 ⟨e, he.1, he.2.1, he.2.2, subset_rfl⟩
  have h4 : m ≠ 4 := fun e' ↦ by
    have : u ∈ nodes hL₁ := ⟨hu₁, hm.card_branch.trans e'⟩
    rw [nodes_eq_of_isSubdivision hL hL₁ hsub h] at this
    exact hnot this.1
  rw [hm.card_branch]
  exact (hm.count.resolve_left h0).resolve_right h4

/-- Triangles over link edges on one arc at a singular point are equal or on one arc. -/
theorem eq_or_arcLinked_of_over {w : E} (hS : w ∈ singularSet hL) {f g r r' : Finset E}
    (hlink : ArcLinked (linkEdges hL₁ w) f g) (hr : r ∈ L.faces)
    (hfr : openFace (insert w f) ⊆ openFace r) (hr' : r' ∈ L.faces)
    (hgr' : openFace (insert w g) ⊆ openFace r') :
    r = r' ∨ ({w} ∈ L.faces ∧ ArcLinked (linkEdges hL w) (r.erase w) (r'.erase w)) := by
  induction hlink generalizing r' with
  | refl =>
    obtain ⟨z, hz⟩ := openFace_nonempty (Finset.insert_nonempty w f)
    exact Or.inl (face_eq_of_mem_openFace hr hr' (hfr hz) (hgr' hz))
  | @tail g' g _ hstep ih =>
    obtain ⟨hg', hg, x, hxg', hxg, hd⟩ := hstep
    obtain ⟨hwg', hg'c, hg'f⟩ := (mem_linkEdges hL₁).1 hg'
    obtain ⟨hwg, hgc, hgf⟩ := (mem_linkEdges hL₁).1 hg
    obtain ⟨r'', hr'', hsub''⟩ := hsub.exists_openFace_subset hg'f
    have hxw : x ≠ w := fun e ↦ hwg (e ▸ hxg)
    have hwx : ({w, x} : Finset E) ⊆ insert w g' :=
      Finset.insert_subset_insert w (Finset.singleton_subset_iff.2 hxg')
    have hwx' : ({w, x} : Finset E) ⊆ insert w g :=
      Finset.insert_subset_insert w (Finset.singleton_subset_iff.2 hxg)
    have hwxf := L₁.down_closed hg'f hwx (Finset.insert_nonempty _ _)
    obtain ⟨u, hu, husub⟩ := hsub.exists_openFace_subset hwxf
    have hur'' : u ⊆ r'' := subset_of_openFace_subset hu hr'' (Finset.insert_nonempty _ _) hwx husub
      hsub''
    have hur' : u ⊆ r' := subset_of_openFace_subset hu hr' (Finset.insert_nonempty _ _) hwx' husub
      hgr'
    have hr''3 : r''.card = 3 := by
      have := card_le_of_openFace_subset hg'f hsub''
      rw [Finset.card_insert_of_notMem hwg', hg'c] at this
      have := card_le_three h hr''
      omega
    have hr'3 : r'.card = 3 := by
      have := card_le_of_openFace_subset hgf hgr'
      rw [Finset.card_insert_of_notMem hwg, hgc] at this
      have := card_le_three h hr'
      omega
    have hu2 : 2 ≤ u.card := by
      have := card_le_of_openFace_subset hwxf husub
      rwa [Finset.card_pair hxw.symm] at this
    by_cases hu3 : u.card = 3
    · have e1 : u = r'' := Finset.eq_of_subset_of_card_le hur'' (by omega)
      have e2 : u = r' := Finset.eq_of_subset_of_card_le hur' (by omega)
      rw [← e2, e1]
      exact ih hr'' hsub''
    have hu2' : u.card = 2 := by
      have := Finset.card_le_card hur''
      omega
    -- the common edge is not singular
    have hd₁ : (trianglesAt hL₁ {w, x}).card = 2 := (card_filter_linkEdges hL₁ hxw).symm.trans hd
    have hud : (trianglesAt hL u).card = 2 := by
      refine ((isSpineComplex_of_isSimpleSpine hL h).card_trianglesAt hL hu hu2').resolve_right
        fun hd3 ↦ ?_
      obtain ⟨z, hz⟩ := openFace_nonempty (Finset.insert_nonempty w ({x} : Finset E))
      have hzS : z ∈ singularSet hL₁ := by
        rw [singularSet_eq_of_isSubdivision hL hL₁ hsub h]
        exact (mem_singularSet_openFace_iff hL hu (husub hz)).2 ⟨u, hu, hu2', hd3, subset_rfl⟩
      obtain ⟨e, -, hec, hed, hse⟩ := (mem_singularSet_openFace_iff hL₁ hwxf hz).1 hzS
      rw [← Finset.eq_of_subset_of_card_le hse (by rw [hec, Finset.card_pair hxw.symm])] at hed
      omega
    have hwu : w ∈ convexHull ℝ (u : Set E) :=
      convexHull_subset_of_openFace_subset husub (subset_convexHull ℝ _ (by simp))
    obtain ⟨v, hvu, hvne, hwv⟩ := exists_mem_openFace hwu
    have hv := L.down_closed hu hvu hvne
    obtain ⟨e, -, hec, hed, hve⟩ := (mem_singularSet_openFace_iff hL hv hwv).1 hS
    have hv1 : v.card = 1 := by
      by_contra hv1
      have h1 := Finset.card_le_card hvu
      have h2 := hvne.card_pos
      obtain rfl : v = u := Finset.eq_of_subset_of_card_le hvu (by omega)
      rw [← Finset.eq_of_subset_of_card_le hve (by omega)] at hed
      omega
    obtain ⟨w', rfl⟩ := Finset.card_eq_one.1 hv1
    obtain rfl : w = w' := by rwa [openFace_singleton, mem_singleton_iff] at hwv
    rw [Finset.singleton_subset_iff] at hvu
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1
      (show (u.erase w).card = 1 by rw [Finset.card_erase_of_mem hvu, hu2'])
    have hyu : y ∈ u.erase w := by rw [hy]; exact Finset.mem_singleton_self y
    obtain ⟨hyw, hyu⟩ := Finset.mem_erase.1 hyu
    have hadj : ArcAdj (linkEdges hL w) (r''.erase w) (r'.erase w) := by
      refine ⟨erase_mem_linkEdges hL hr'' hr''3 (hur'' hvu),
        erase_mem_linkEdges hL hr' hr'3 (hur' hvu), y, Finset.mem_erase.2 ⟨hyw, hur'' hyu⟩,
        Finset.mem_erase.2 ⟨hyw, hur' hyu⟩, ?_⟩
      rw [card_filter_linkEdges hL hyw, ← hy, Finset.insert_erase hvu, hud]
    refine Or.inr ⟨hv, ?_⟩
    rcases ih hr'' hsub'' with rfl | ⟨-, hl⟩
    · exact .single hadj
    · exact hl.tail hadj

/-- A wing over a given one is linked, over it, to one at either end. -/
theorem exists_linked_at {p₁ p : Finset E × Finset E} (hp₁ : IsWing hL₁ p₁) (hp : IsWing hL p)
    (hover : WingOver p₁ p) {w : E} (hw : w ∈ p.1) :
    ∃ p', WingLinked hL₁ p₁ p' ∧ IsWing hL₁ p' ∧ WingOver p' p ∧ w ∈ p'.1 := by
  classical
  obtain ⟨hpe, hpc, hpd, hpτ⟩ := hp
  obtain ⟨⟨hpτf, hpτc⟩, hpsub⟩ := (mem_trianglesAt hL).1 hpτ
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1
    (show (p.1.erase w).card = 1 by rw [Finset.card_erase_of_mem hw, hpc])
  have hpair : p.1 = {w, b} := by rw [← Finset.insert_erase hw, hb]
  have hwb : w ≠ b := fun e ↦ by simp [hpair, e] at hpc
  have hwbf : ({w, b} : Finset E) ∈ L.faces := hpair ▸ hpe
  let T := ((hL₁.toFinset ×ˢ hL₁.toFinset) ×ˢ hL₁.toFinset.biUnion id).filter fun x ↦
    WingLinked hL₁ p₁ x.1 ∧ IsWing hL₁ x.1 ∧ WingOver x.1 p ∧ x.2 ∈ x.1.1
  have hmem : ∀ {p' : Finset E × Finset E} {u : E}, WingLinked hL₁ p₁ p' → IsWing hL₁ p' →
      WingOver p' p → u ∈ p'.1 → (p', u) ∈ T := fun {p' u} h1 h2 h3 h4 ↦
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hL₁.mem_toFinset.2 h2.1,
      hL₁.mem_toFinset.2 ((mem_trianglesAt hL₁).1 h2.2.2.2).1.1⟩,
      Finset.mem_biUnion.2 ⟨p'.1, hL₁.mem_toFinset.2 h2.1, h4⟩⟩, h1, h2, h3, h4⟩
  obtain ⟨u₀, hu₀⟩ := L₁.nonempty_of_mem_faces hp₁.1
  obtain ⟨⟨p', u⟩, hT, hmax⟩ :=
    T.exists_max_image (fun x ↦ bary L w x.2) ⟨(p₁, u₀), hmem .refl hp₁ hover hu₀⟩
  obtain ⟨-, hlink, hp', hover', hu⟩ := Finset.mem_filter.1 hT
  dsimp only at hlink hp' hover' hu hmax
  refine ⟨p', hlink, hp', hover', ?_⟩
  by_cases huw : u = w
  · exact huw ▸ hu
  exfalso
  have hull : ∀ {q : Finset E × Finset E}, WingOver q p → ∀ {x}, x ∈ q.1 →
      x ∈ convexHull ℝ (({w, b} : Finset E) : Set E) := fun {q} hq {x} hx ↦
    hpair ▸ convexHull_subset_of_openFace_subset hq.1 (subset_convexHull ℝ _ hx)
  have hinj : ∀ {x y : E}, x ∈ convexHull ℝ (({w, b} : Finset E) : Set E) →
      y ∈ convexHull ℝ (({w, b} : Finset E) : Set E) → bary L w x = bary L w y → x = y := by
    intro x y hx hy hxy
    obtain ⟨h1, h2⟩ := bary_spec_pair hwb hwbf hx
    obtain ⟨h1', h2'⟩ := bary_spec_pair hwb hwbf hy
    rw [← h2, ← h2', hxy, show bary L b x = bary L b y by linarith]
  obtain ⟨z, hz, hzu⟩ := Finset.exists_mem_ne (show 1 < p'.1.card by rw [hp'.2.1]; norm_num) u
  have hp'pair : p'.1 = {u, z} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hz))
    (by rw [hp'.2.1, Finset.card_pair hzu.symm])).symm
  have hzlt : bary L w z < bary L w u :=
    (hmax (p', z) (hmem hlink hp' hover' hz)).lt_of_ne fun e ↦
      hzu (hinj (hull hover' hz) (hull hover' hu) e)
  obtain ⟨hu1, hus⟩ := bary_spec_pair hwb hwbf (hull hover' hu)
  have hupos : 0 < bary L w u := ((bary_spec hwbf (hull hover' hz)).1 w).trans_lt hzlt
  have hubpos : 0 < bary L b u := by
    refine ((bary_spec hwbf (hull hover' hu)).1 b).lt_of_ne fun e ↦ huw ?_
    rw [← hus, ← e, show bary L w u = 1 by linarith, one_smul, zero_smul, add_zero]
  have huo : u ∈ openFace p.1 := by
    rw [hpair]
    refine ⟨fun v ↦ bary L v u, ?_, by rw [Finset.sum_pair hwb]; exact hu1,
      by rw [Finset.sum_pair hwb]; exact hus⟩
    simp [hupos, hubpos]
  have huf₁ : ({u} : Finset E) ∈ L₁.faces :=
    L₁.down_closed hp'.1 (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u)
  obtain ⟨hbr, hnot⟩ := card_branch_of_mem_openFace hL hL₁ hsub h ⟨hpe, hpc, hpd⟩ huo huf₁
  have hS₁ := isSpineComplex_of_isSubdivision hL₁ hsub h
  obtain ⟨m, hm⟩ := hS₁.link u huf₁
  obtain rfl : m = 2 := hm.card_branch.symm.trans hbr
  have hzB : z ∈ branchVertices (linkEdges hL₁ u) := (mem_branchVertices_iff hS₁ huf₁).2
    ⟨hzu, hp'pair ▸ ⟨hp'.1, hp'.2.1, hp'.2.2.1⟩⟩
  obtain ⟨x, hx, hxz⟩ := Finset.exists_mem_ne
    (show 1 < (branchVertices (linkEdges hL₁ u)).card by rw [hbr]; norm_num) z
  obtain ⟨hxu, hxe⟩ := (mem_branchVertices_iff hS₁ huf₁).1 hx
  obtain ⟨⟨hτf, hτc⟩, hτsub⟩ := (mem_trianglesAt hL₁).1 hp'.2.2.2
  have hf₀ := erase_mem_linkEdges hL₁ hτf hτc (hτsub hu)
  obtain ⟨f, ⟨hxf, hflink⟩, -⟩ := hm.existsUnique_edge_at rfl hx hf₀
  obtain ⟨huf, hfc, hff⟩ := (mem_linkEdges hL₁).1 (hflink.mem hf₀)
  have hq : IsWing hL₁ ({u, x}, insert u f) := ⟨hxe.1, hxe.2.1, hxe.2.2,
    (mem_trianglesAt hL₁).2 ⟨⟨hff, by rw [Finset.card_insert_of_notMem huf, hfc]⟩,
      Finset.insert_subset_insert u (Finset.singleton_subset_iff.2 hxf)⟩⟩
  have hne : p'.1 ≠ ({u, x} : Finset E) := fun e ↦ by
    rw [hp'pair] at e
    have hx' : x ∈ ({u, z} : Finset E) := e ▸ by simp
    simp [hxu, hxz] at hx'
  have hstep : WingStep hL₁ p' ({u, x}, insert u f) :=
    ⟨hp', hq, hne, u, hu, Finset.mem_insert_self _ _, hbr,
      by rwa [show (insert u f).erase u = f from Finset.erase_insert huf]⟩
  -- the new wing is over the same wing
  obtain ⟨e, he, hesub⟩ := exists_singularEdge_over hL hL₁ hsub h hxe
  have hpe' : p.1 ⊆ e := face_subset_of_mem hpe he.1 huo
    (convexHull_subset_of_openFace_subset hesub (subset_convexHull ℝ _ (by simp)))
  obtain rfl : p.1 = e := Finset.eq_of_subset_of_card_le hpe' (by rw [hpc, he.2.1])
  obtain ⟨r, hr, hrsub⟩ := hsub.exists_openFace_subset hff
  have hrp : p.2 = r := (eq_or_arcLinked_of_over hL hL₁ hsub h
    ((mem_singularSet_openFace_iff hL hpe huo).2 ⟨p.1, hpe, hpc, hpd, subset_rfl⟩) hflink
    hpτf (by rw [Finset.insert_erase (hτsub hu)]; exact hover'.2) hr hrsub).resolve_right
    fun hh ↦ hnot hh.1
  have hoverq : WingOver ({u, x}, insert u f) p := ⟨hesub, hrp ▸ hrsub⟩
  have hxle : bary L w x ≤ bary L w u :=
    hmax (_, x) (hmem (hlink.tail hstep) hq hoverq (by simp))
  have hxu' : bary L w x ≠ bary L w u := fun e ↦
    hxu (hinj (hull hoverq (by simp)) (hull hover' hu) e)
  refine hxz (eq_of_same_side hwb hwbf (hull hover' hu) (hull hoverq (by simp)) (hull hover' hz)
    hxe.1 (hp'pair ▸ hp'.1) hxu (mul_pos_of_neg_of_neg (sub_neg.2 (hxle.lt_of_ne hxu'))
      (sub_neg.2 hzlt)))

/-- Linked wings lift to the subdivision. -/
theorem exists_linked_over {p₁ p p' : Finset E × Finset E} (hp₁ : IsWing hL₁ p₁)
    (hp : IsWing hL p) (hover : WingOver p₁ p) (hlink : WingLinked hL p p') :
    ∃ p₁', WingLinked hL₁ p₁ p₁' ∧ IsWing hL₁ p₁' ∧ WingOver p₁' p' ∧ IsWing hL p' := by
  induction hlink with
  | refl => exact ⟨p₁, .refl, hp₁, hover, hp⟩
  | @tail q q' _ hstep ih =>
    obtain ⟨q₀, hl₀, hw₀, ho₀, hq⟩ := ih
    obtain ⟨-, hq', hne, w, hwq, hwq', hbr, harc⟩ := hstep
    obtain ⟨q₁, hl₁, hw₁, ho₁, hwq₁⟩ := exists_linked_at hL hL₁ hsub h hw₀ hq ho₀ hwq
    have hwf : ({w} : Finset E) ∈ L.faces :=
      L.down_closed hq.1 (Finset.singleton_subset_iff.2 hwq) (Finset.singleton_nonempty w)
    have hwf₁ : ({w} : Finset E) ∈ L₁.faces :=
      L₁.down_closed hw₁.1 (Finset.singleton_subset_iff.2 hwq₁) (Finset.singleton_nonempty w)
    have hS := isSpineComplex_of_isSimpleSpine hL h
    have hS₁ := isSpineComplex_of_isSubdivision hL₁ hsub h
    have hbr₁ : (branchVertices (linkEdges hL₁ w)).card = 2 :=
      (card_branch_eq hL hL₁ hsub h hwf hwf₁).trans hbr
    obtain ⟨m, hm⟩ := hS₁.link w hwf₁
    obtain rfl : m = 2 := hm.card_branch.symm.trans hbr₁
    obtain ⟨n, hn⟩ := hS.link w hwf
    obtain rfl : n = 2 := hn.card_branch.symm.trans hbr
    have hend : ∀ {K : SimplicialComplex ℝ E} {hK : K.faces.Finite} (_ : IsSpineComplex K)
        {e : Finset E}, IsSingularEdge hK e → w ∈ e → ∃ x, e = {w, x} ∧ x ≠ w ∧
          x ∈ branchVertices (linkEdges hK w) := by
      intro K hK hKS e he hwe
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1
        (show (e.erase w).card = 1 by rw [Finset.card_erase_of_mem hwe, he.2.1])
      have hex : e = {w, x} := by rw [← Finset.insert_erase hwe, hx]
      have hxw : x ≠ w := Finset.ne_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
      exact ⟨x, hex, hxw, (mem_branchVertices_iff hKS
        (K.down_closed he.1 (Finset.singleton_subset_iff.2 hwe) (Finset.singleton_nonempty w))).2
          ⟨hxw, hex ▸ he⟩⟩
    obtain ⟨x₁, hx₁e, hx₁w, hx₁B⟩ := hend hS₁ ⟨hw₁.1, hw₁.2.1, hw₁.2.2.1⟩ hwq₁
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne
      (show 1 < (branchVertices (linkEdges hL₁ w)).card by rw [hbr₁]; norm_num) x₁
    obtain ⟨hyw, hye⟩ := (mem_branchVertices_iff hS₁ hwf₁).1 hy
    obtain ⟨⟨hτf, hτc⟩, hτsub⟩ := (mem_trianglesAt hL₁).1 hw₁.2.2.2
    have hf₀ := erase_mem_linkEdges hL₁ hτf hτc (hτsub hwq₁)
    obtain ⟨f, ⟨hyf, hflink⟩, -⟩ := hm.existsUnique_edge_at rfl hy hf₀
    obtain ⟨hwnf, hfc, hff⟩ := (mem_linkEdges hL₁).1 (hflink.mem hf₀)
    have hnew : IsWing hL₁ ({w, y}, insert w f) := ⟨hye.1, hye.2.1, hye.2.2,
      (mem_trianglesAt hL₁).2 ⟨⟨hff, by rw [Finset.card_insert_of_notMem hwnf, hfc]⟩,
        Finset.insert_subset_insert w (Finset.singleton_subset_iff.2 hyf)⟩⟩
    have hne₁ : q₁.1 ≠ ({w, y} : Finset E) := fun e ↦ by
      rw [hx₁e] at e
      have hy' : y ∈ ({w, x₁} : Finset E) := e ▸ by simp
      simp [hyw, hyx] at hy'
    refine ⟨({w, y}, insert w f), ((hl₀.trans hl₁).tail ⟨hw₁, hnew, hne₁, w, hwq₁,
      Finset.mem_insert_self _ _, hbr₁,
      by rwa [show (insert w f).erase w = f from Finset.erase_insert hwnf]⟩), hnew, ?_, hq'⟩
    -- the edge around the new one is the second edge at the vertex
    obtain ⟨e, he, hesub⟩ := exists_singularEdge_over hL hL₁ hsub h hye
    have hwe : w ∈ e := mem_of_openFace_subset he.1 hwf (by simp) hesub
    obtain ⟨a, hae, haw, haB⟩ := hend hS he hwe
    obtain ⟨c, hce, hcw, hcB⟩ := hend hS ⟨hq.1, hq.2.1, hq.2.2.1⟩ hwq
    obtain ⟨c', hce', hcw', hcB'⟩ := hend hS ⟨hq'.1, hq'.2.1, hq'.2.2.1⟩ hwq'
    have heq : e = q'.1 := by
      have hac : a ≠ c := fun e' ↦ hyx (eq_of_same_side haw.symm (hae ▸ he.1)
        (subset_convexHull ℝ _ (by simp))
        (hae ▸ convexHull_subset_of_openFace_subset hesub (subset_convexHull ℝ _ (by simp)))
        (hae ▸ show x₁ ∈ convexHull ℝ (e : Set E) by
          rw [hae, e', ← hce]
          exact convexHull_subset_of_openFace_subset ho₁.1
            (subset_convexHull ℝ _ (by rw [hx₁e]; simp)))
        hye.1 (hx₁e ▸ hw₁.1) hyw (mul_pos_of_neg_of_neg
          (sub_neg.2 (bary_lt_bary_self haw.symm (hae ▸ he.1)
            (hae ▸ convexHull_subset_of_openFace_subset hesub (subset_convexHull ℝ _ (by simp)))
            hyw))
          (sub_neg.2 (bary_lt_bary_self haw.symm (hae ▸ he.1) (by
            rw [e', ← hce]
            exact convexHull_subset_of_openFace_subset ho₁.1
              (subset_convexHull ℝ _ (by rw [hx₁e]; simp))) hx₁w))))
      have hcc' : c' ≠ c := fun e' ↦ hne (by rw [hce, hce', e'])
      have hB : ({c, c'} : Finset E) = branchVertices (linkEdges hL w) :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hcB
          (Finset.singleton_subset_iff.2 hcB')) (by rw [hbr, Finset.card_pair hcc'.symm])
      have ha : a ∈ ({c, c'} : Finset E) := hB ▸ haB
      simp only [Finset.mem_insert, Finset.mem_singleton, hac, false_or] at ha
      rw [hae, hce', ha]
    subst heq
    refine ⟨hesub, ?_⟩
    obtain ⟨r, hr, hrsub⟩ := hsub.exists_openFace_subset hff
    have hr3 : r.card = 3 := by
      have := card_le_of_openFace_subset hff hrsub
      rw [Finset.card_insert_of_notMem hwnf, hfc] at this
      have := card_le_three h hr
      omega
    obtain ⟨⟨hqτ, hqτc⟩, hqsub⟩ := (mem_trianglesAt hL).1 hq.2.2.2
    obtain ⟨⟨hq'τ, hq'τc⟩, hq'sub⟩ := (mem_trianglesAt hL).1 hq'.2.2.2
    have hq'r : q'.1 ⊆ r := subset_of_openFace_subset he.1 hr (Finset.insert_nonempty _ _)
      (Finset.insert_subset_insert w (Finset.singleton_subset_iff.2 hyf)) hesub hrsub
    have hwS : w ∈ singularSet hL :=
      IsSingularEdge.coe_subset (hK := hL) ⟨hq.1, hq.2.1, hq.2.2.1⟩ hwq
    have hlink' : ArcLinked (linkEdges hL w) (q.2.erase w) (r.erase w) := by
      rcases eq_or_arcLinked_of_over hL hL₁ hsub h hwS hflink hqτ
        (by rw [Finset.insert_erase (hτsub hwq₁)]; exact ho₁.2) hr hrsub with rfl | ⟨-, hl⟩
      exacts [.refl, hl]
    have hac' : a = c' := by
      have ha : a ∈ q'.1 := by rw [hae]; simp
      simpa [hce', haw] using ha
    have hrq : r.erase w = q'.2.erase w :=
      hn.eq_of_linked_at (by norm_num) hcB' (erase_mem_linkEdges hL hr hr3 (hq'r hwq'))
        (Finset.mem_erase.2 ⟨hcw', hq'r (hac' ▸ by rw [hae]; simp)⟩)
        (Finset.mem_erase.2 ⟨hcw', hq'sub (by rw [hce']; simp)⟩)
        ((ArcLinked.symm hlink').trans harc)
    rw [show q'.2 = r by
      rw [← Finset.insert_erase (hq'sub hwq'), ← hrq, Finset.insert_erase (hq'r hwq')]]
    exact hrsub

/-- A branch vertex at a node lies over one. -/
theorem exists_branch_over {q x : E} (hq : {q} ∈ L.faces) (hq₁ : {q} ∈ L₁.faces)
    (hx : x ∈ branchVertices (linkEdges hL₁ q)) :
    ∃ y ∈ branchVertices (linkEdges hL q),
      openFace ({q, x} : Finset E) ⊆ openFace ({q, y} : Finset E) := by
  obtain ⟨-, hxe⟩ := (mem_branchVertices_iff (isSpineComplex_of_isSubdivision hL₁ hsub h) hq₁).1 hx
  obtain ⟨e, he, hesub⟩ := exists_singularEdge_over hL hL₁ hsub h hxe
  have hqe : q ∈ e := mem_of_openFace_subset he.1 hq (by simp) hesub
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1
    (show (e.erase q).card = 1 by rw [Finset.card_erase_of_mem hqe, he.2.1])
  have hey : e = {q, y} := by rw [← Finset.insert_erase hqe, hy]
  exact ⟨y, (mem_branchVertices_iff (isSpineComplex_of_isSimpleSpine hL h) hq).2
    ⟨Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y), hey ▸ he⟩, hey ▸ hesub⟩

/-- The ends of the arc of a triangle at a node lie over those of the triangle around it. -/
theorem mem_arcEnds_over {q x y : E} (hq : {q} ∈ L.faces)
    (hqS : q ∈ singularSet hL) {τ₁ τ : Finset E} (hτ₁ : τ₁ ∈ L₁.faces) (hτ₁c : τ₁.card = 3)
    (hqτ₁ : q ∈ τ₁) (hτ : τ ∈ L.faces) (hover : openFace τ₁ ⊆ openFace τ)
    (hx : x ∈ arcEnds (linkEdges hL₁ q) (τ₁.erase q))
    (hy : y ∈ branchVertices (linkEdges hL q))
    (hxy : openFace ({q, x} : Finset E) ⊆ openFace ({q, y} : Finset E)) :
    y ∈ arcEnds (linkEdges hL q) (τ.erase q) := by
  obtain ⟨-, f, hlink, hxf⟩ := hx
  have hf₀ := erase_mem_linkEdges hL₁ hτ₁ hτ₁c hqτ₁
  obtain ⟨-, -, hff⟩ := (mem_linkEdges hL₁).1 (ArcLinked.mem hlink hf₀)
  obtain ⟨r, hr, hrsub⟩ := hsub.exists_openFace_subset hff
  obtain ⟨hyq, hye⟩ := (mem_branchVertices_iff (isSpineComplex_of_isSimpleSpine hL h) hq).1 hy
  have hyr : y ∈ r := subset_of_openFace_subset hye.1 hr (Finset.insert_nonempty _ _)
    (Finset.insert_subset_insert q (Finset.singleton_subset_iff.2 hxf)) hxy hrsub (by simp)
  refine ⟨hy, r.erase q, ?_, Finset.mem_erase.2 ⟨hyq, hyr⟩⟩
  rcases eq_or_arcLinked_of_over hL hL₁ hsub h hqS hlink hτ
    (by rw [Finset.insert_erase hqτ₁]; exact hover) hr hrsub with rfl | ⟨-, hl⟩
  exacts [.refl, hl]

include hL hL₁ in
/-- A gluing read from a triangulated simple polyhedron is read from each of its subdivisions,
with germs on the edges of the given ones. -/
theorem exists_isReading_of_isSubdivision {σ : Type} {g : TetrahedralGluing σ} {η : σ → E}
    {germ : σ → Fin 4 → E} (hread : IsReading hL g η germ) :
    ∃ germ₁, IsReading hL₁ g η germ₁ ∧
      ∀ t a, germ₁ t a ∈ segment ℝ (η t) (germ t a) := by
  have hS := isSpineComplex_of_isSimpleSpine hL h
  have hS₁ := isSpineComplex_of_isSubdivision hL₁ hsub h
  have hnode : ∀ t, η t ∈ nodes hL := fun t ↦ hread.node_bijOn.mapsTo (mem_univ t)
  have hq : ∀ t, {η t} ∈ L.faces := fun t ↦ (hnode t).1
  have hnodes₁ := nodes_eq_of_isSubdivision hL hL₁ hsub h
  have hq₁ : ∀ t, {η t} ∈ L₁.faces := fun t ↦ (hnodes₁.symm ▸ hnode t : η t ∈ nodes hL₁).1
  have hcard₁ : ∀ t, (branchVertices (linkEdges hL₁ (η t))).card = 4 := fun t ↦
    (hnodes₁.symm ▸ hnode t : η t ∈ nodes hL₁).2
  have hqS : ∀ t, η t ∈ singularSet hL := fun t ↦ by
    obtain ⟨n, hn⟩ := hS.link _ (hq t)
    exact (mem_singularSet_iff_ne_zero hL (hq t) hn).2
      (by rw [← hn.card_branch, (hnode t).2]; norm_num)
  -- the germs of the subdivision
  choose ν hν hνsub using fun t x (hx : x ∈ branchVertices (linkEdges hL₁ (η t))) ↦
    exists_branch_over hL hL₁ hsub h (hq t) (hq₁ t) hx
  have hνinj : ∀ t x hx x' hx', ν t x hx = ν t x' hx' → x = x' := by
    intro t x hx x' hx' e
    obtain ⟨hxq, hxe⟩ := (mem_branchVertices_iff hS₁ (hq₁ t)).1 hx
    obtain ⟨hx'q, hx'e⟩ := (mem_branchVertices_iff hS₁ (hq₁ t)).1 hx'
    obtain ⟨hyq, hye⟩ := (mem_branchVertices_iff hS (hq t)).1 (hν t x hx)
    have hmem : ∀ {s : E}, openFace ({η t, s} : Finset E) ⊆
        openFace ({η t, ν t x hx} : Finset E) →
        s ∈ convexHull ℝ (({η t, ν t x hx} : Finset E) : Set E) := fun hs ↦
      convexHull_subset_of_openFace_subset hs (subset_convexHull ℝ _ (by simp))
    exact eq_of_same_side hyq.symm hye.1 (subset_convexHull ℝ _ (by simp))
      (hmem (hνsub t x hx)) (hmem (e ▸ hνsub t x' hx')) hxe.1 hx'e.1 hxq
      (mul_pos_of_neg_of_neg
        (sub_neg.2 (bary_lt_bary_self hyq.symm hye.1 (hmem (hνsub t x hx)) hxq))
        (sub_neg.2 (bary_lt_bary_self hyq.symm hye.1 (hmem (e ▸ hνsub t x' hx')) hx'q)))
  have hsurj : ∀ t a, ∃ x hx, ν t x hx = germ t a := by
    intro t a
    have hinj : Function.Injective fun x : ↥(branchVertices (linkEdges hL₁ (η t))) ↦
        (⟨ν t x.1 x.2, hν t x.1 x.2⟩ : ↥(branchVertices (linkEdges hL (η t)))) :=
      fun x x' e ↦ Subtype.ext (hνinj t _ _ _ _ (congrArg Subtype.val e))
    obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by
      rw [Fintype.card_coe, Fintype.card_coe, hcard₁ t, (hnode t).2]⟩).2
      ⟨germ t a, Finset.mem_coe.1 ((hread.germ_bijOn t).mapsTo (mem_univ a))⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  choose germ₁ hg₁ hgν using hsurj
  have hbij : ∀ t, BijOn (germ₁ t) univ (branchVertices (linkEdges hL₁ (η t)) : Set E) := by
    intro t
    refine ⟨fun a _ ↦ hg₁ t a, fun a _ b _ e ↦ (hread.germ_bijOn t).injOn (mem_univ a) (mem_univ b)
      (by rw [← hgν t a, ← hgν t b]; congr 1), fun x hx ↦ ?_⟩
    obtain ⟨a, -, ha⟩ := (hread.germ_bijOn t).surjOn (hν t x hx)
    exact ⟨a, mem_univ a, hνinj t _ (hg₁ t a) x hx ((hgν t a).trans ha)⟩
  have hover : ∀ t a, openFace ({η t, germ₁ t a} : Finset E) ⊆
      openFace ({η t, germ t a} : Finset E) := fun t a ↦ hgν t a ▸ hνsub t _ (hg₁ t a)
  have hseg : ∀ t a, germ₁ t a ∈ segment ℝ (η t) (germ t a) := fun t a ↦ by
    have := convexHull_subset_of_openFace_subset (hover t a)
      (subset_convexHull ℝ _ (show germ₁ t a ∈ (({η t, germ₁ t a} : Finset E) : Set E) by simp))
    rwa [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at this
  refine ⟨germ₁, ⟨hnodes₁.symm ▸ hread.node_bijOn, hbij, fun t a b hab τ₁ hτ₁ ↦ ?_⟩, hseg⟩
  obtain ⟨hτ₁T, hends⟩ := hτ₁
  obtain ⟨⟨hτ₁f, hτ₁c⟩, hτ₁sub⟩ := (mem_trianglesAt hL₁).1 hτ₁T
  obtain ⟨hg₁q, hg₁e⟩ := (mem_branchVertices_iff hS₁ (hq₁ t)).1 (hg₁ t a)
  have hw₁ : IsWing hL₁ ({η t, germ₁ t a}, τ₁) := ⟨hg₁e.1, hg₁e.2.1, hg₁e.2.2, hτ₁T⟩
  obtain ⟨p, hp, hpover⟩ := exists_wing_over hL hL₁ hsub h hw₁
  obtain ⟨⟨hpτ, hpτc⟩, hpsub⟩ := (mem_trianglesAt hL).1 hp.2.2.2
  obtain ⟨hgq, hge⟩ := (mem_branchVertices_iff hS (hq t)).1
    ((hread.germ_bijOn t).mapsTo (mem_univ a))
  have hpe : p.1 = {η t, germ t a} := by
    obtain ⟨z, hz⟩ := openFace_nonempty (L₁.nonempty_of_mem_faces hg₁e.1)
    exact face_eq_of_mem_openFace hp.1 hge.1 (hpover.1 hz) (hover t a hz)
  obtain ⟨n, hn⟩ := hS.link _ (hq t)
  obtain rfl : n = 4 := hn.card_branch.symm.trans (hnode t).2
  have hqp : η t ∈ p.2 := hpsub (by rw [hpe]; simp)
  have hpw : IsWingAt hL η germ t a b p.2 := by
    refine ⟨hpe ▸ hp.2.2.2, ?_⟩
    obtain ⟨c, d, hcd, hcd'⟩ :=
      hn.ends (by norm_num) _ (erase_mem_linkEdges hL hpτ hpτc hqp)
    have hmem : ∀ i, germ₁ t i ∈ arcEnds (linkEdges hL₁ (η t)) (τ₁.erase (η t)) →
        germ t i ∈ arcEnds (linkEdges hL (η t)) (p.2.erase (η t)) := fun i hi ↦
      mem_arcEnds_over hL hL₁ hsub h (hq t) (hqS t) hτ₁f hτ₁c (hτ₁sub (by simp)) hpτ
        hpover.2 hi ((hread.germ_bijOn t).mapsTo (mem_univ i)) (hover t i)
    have ha := hmem a (by rw [hends]; simp)
    have hb := hmem b (by rw [hends]; simp)
    have hne : germ t a ≠ germ t b := fun e ↦
      hab ((hread.germ_bijOn t).injOn (mem_univ a) (mem_univ b) e)
    rw [hcd'] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb]
    · rw [ha, hb, pair_comm]
    · exact absurd (ha.trans hb.symm) hne
  obtain ⟨τ', hτ', hlink⟩ := hread.wing t a b hab p.2 hpw
  rw [← hpe] at hlink
  set t' := (g.partner (t, a)).1
  set a' := (g.partner (t, a)).2
  set b' := g.vertexMap (t, a) b
  obtain ⟨q₀, hl₀, hw₀, ho₀, hp'⟩ := exists_linked_over hL hL₁ hsub h hw₁ hp hpover hlink
  obtain ⟨q₁, hl₁, hw₁', ho₁, hq'₁⟩ := exists_linked_at hL hL₁ hsub h hw₀ hp' ho₀
    (show η t' ∈ ({η t', germ t' a'} : Finset E) by simp)
  obtain ⟨⟨hτ'f, hτ'c⟩, hτ'sub⟩ := (mem_trianglesAt hL).1 hτ'.1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1
    (show (q₁.1.erase (η t')).card = 1 by rw [Finset.card_erase_of_mem hq'₁, hw₁'.2.1])
  have hqx : q₁.1 = {η t', x} := by rw [← Finset.insert_erase hq'₁, hx]
  have hxB : x ∈ branchVertices (linkEdges hL₁ (η t')) := (mem_branchVertices_iff hS₁ (hq₁ t')).2
    ⟨Finset.ne_of_mem_erase (hx ▸ Finset.mem_singleton_self x),
      hqx ▸ ⟨hw₁'.1, hw₁'.2.1, hw₁'.2.2.1⟩⟩
  have heq : ∀ i y (hy : y ∈ branchVertices (linkEdges hL₁ (η t'))),
      ν t' y hy = germ t' i → y = germ₁ t' i := fun i y hy e ↦
    hνinj t' _ hy _ (hg₁ t' i) (e.trans (hgν t' i).symm)
  have hxa : x = germ₁ t' a' := heq a' x hxB <| by
    obtain ⟨hyq, hye⟩ := (mem_branchVertices_iff hS (hq t')).1 (hν t' x hxB)
    obtain ⟨z, hz⟩ := openFace_nonempty (L₁.nonempty_of_mem_faces hw₁'.1)
    have := face_eq_of_mem_openFace hp'.1 hye.1 (ho₁.1 hz) (hνsub t' x hxB (hqx ▸ hz))
    have hmem : ν t' x hxB ∈ ({η t', germ t' a'} : Finset E) := by
      rw [show ({η t', germ t' a'} : Finset E) = {η t', ν t' x hxB} from this]
      simp
    simpa [hyq] using hmem
  subst hxa
  obtain ⟨⟨hτ₂f, hτ₂c⟩, hτ₂sub⟩ := (mem_trianglesAt hL₁).1 hw₁'.2.2.2
  refine ⟨q₁.2, ⟨hqx ▸ hw₁'.2.2.2, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := hS₁.link _ (hq₁ t')
    obtain rfl : m = 4 := hm.card_branch.symm.trans (hcard₁ t')
    have hf₂ := erase_mem_linkEdges hL₁ hτ₂f hτ₂c (hτ₂sub hq'₁)
    have hxin : germ₁ t' a' ∈ arcEnds (linkEdges hL₁ (η t')) (q₁.2.erase (η t')) :=
      mem_arcEnds_of_mem hxB (Finset.mem_erase.2
        ⟨((mem_branchVertices_iff hS₁ (hq₁ t')).1 hxB).1, hτ₂sub (by rw [hqx]; simp)⟩)
    obtain ⟨c, d, hcd, hcd'⟩ := hm.ends (by norm_num) _ hf₂
    obtain ⟨y, hy, hyset⟩ : ∃ y, y ≠ germ₁ t' a' ∧
        arcEnds (linkEdges hL₁ (η t')) (q₁.2.erase (η t')) = {germ₁ t' a', y} := by
      rw [hcd'] at hxin ⊢
      rcases hxin with e | e
      · exact ⟨d, e ▸ hcd.symm, by rw [e]⟩
      · exact ⟨c, (mem_singleton_iff.1 e) ▸ hcd, by rw [mem_singleton_iff.1 e, pair_comm]⟩
    have hyin : y ∈ arcEnds (linkEdges hL₁ (η t')) (q₁.2.erase (η t')) := by simp [hyset]
    have hmem := mem_arcEnds_over hL hL₁ hsub h (hq t') (hqS t') hτ₂f hτ₂c
      (hτ₂sub hq'₁) hτ'f ho₁.2 hyin (hν t' y hyin.1) (hνsub t' y hyin.1)
    rw [hτ'.2] at hmem
    have hyb : y = germ₁ t' b' := by
      rcases hmem with e | e
      · exact absurd (heq a' y hyin.1 e) hy
      · exact heq b' y hyin.1 (mem_singleton_iff.1 e)
    rw [hyset, hyb]
  · rw [← hqx]
    exact hl₀.trans hl₁

end Canon.GluingSpines

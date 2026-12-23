import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PuncturedBorderedClopen
import Canon.Lemmas.Surface.PuncturedBorderedComponents
import Canon.Lemmas.Surface.PuncturedBoundary
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryCircles
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.Landing

/-!
# The surface with gaps in the boundary edges outside an end locus

Let `P` be a closed end locus on the boundary of a triangulated marked surface, each component of
which holds a marked point, and let no boundary edge lie in `P`.  Three points of each boundary edge
outside `P` are removed.  What is left cuts the boundary into pieces: one at each marked point and
two inside each boundary edge.  It is a punctured bordered surface with a smooth ideal
triangulation, and boxes at the marked points can be chosen inside it.

## Main results

* `Canon.IdealTriangulation.exists_marked_mem_connectedComponent`;
* `Canon.IdealTriangulation.exists_gapSurface`.
-/

noncomputable section

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

include T in
/-- Every component of a triangulated surface has a marked point. -/
theorem exists_marked_mem_connectedComponent (x : S.carrier) :
    ∃ p ∈ S.marked, p ∈ connectedComponent x := by
  have hedge : ∀ i, ∀ y ∈ (T.edge i).inner, (T.edge i).toFun 0 ∈ connectedComponent y := by
    intro i y hy
    exact (isPreconnected_Icc.image _ (T.edge i).continuousOn).subset_connectedComponent
      (image_mono Ioo_subset_Icc_self hy) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, z, hz, rfl⟩
  · exact ⟨x, h, mem_connectedComponent⟩
  · exact ⟨_, (T.edge i).zero_mem, hedge i x hi⟩
  · have hconv : Convex ℝ stdTriangle := by
      intro u hu v hv a b ha hb hab
      simp only [stdTriangle, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        at hu hv ⊢
      refine ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
        add_nonneg (mul_nonneg ha hu.2.1) (mul_nonneg hb hv.2.1), ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hu.2.2 ha, mul_le_mul_of_nonneg_left hv.2.2 hb]
    have hv : ∀ k, stdTriangleVertex k ∈ stdTriangle := fun k => by
      fin_cases k <;> simp [stdTriangleVertex, stdTriangle]
    obtain ⟨m, hm⟩ : (stdTriangleSide 0).Nonempty :=
      ⟨(1 / 2 : ℝ) • stdTriangleVertex 0 + (1 / 2 : ℝ) • stdTriangleVertex (0 + 1),
        1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmT : m ∈ stdTriangle := hconv.openSegment_subset (hv _) (hv _) hm
    have hzT : z ∈ stdTriangle := stdTriangleInterior_subset hz
    refine ⟨_, (T.edge (T.side f 0)).zero_mem, ?_⟩
    rw [connectedComponent_eq ((hconv.isPreconnected.image _ (T.face_continuousOn f))
      |>.subset_connectedComponent (mem_image_of_mem _ hzT) (mem_image_of_mem _ hmT))]
    exact hedge _ _ ((T.face_side f 0).mapsTo hm)

/-- A marked point on the boundary ends a boundary edge. -/
private lemma exists_isBoundary_end (B : MarkedSurface.ShiftBoxes S) (p : S.marked) :
    ∃ e, (T.edge e).IsBoundary ∧
      ((T.edge e).toFun 0 = (p : S.carrier) ∨ (T.edge e).toFun 1 = (p : S.carrier)) := by
  obtain ⟨s, hb, hmap, -⟩ := B.exists_side_tailPath p T
  refine ⟨_, hb, ?_⟩
  have hcl : (p : S.carrier) ∈ (T.edge (T.side s.1 s.2)).image := by
    rw [← B.tailPath_zero p]
    have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 2) := by
      rw [closure_Ioc two_ne_zero.symm]
      exact left_mem_Icc.2 two_pos.le
    refine closure_minimal ?_
      (isCompact_Icc.image_of_continuousOn (T.edge _).continuousOn).isClosed
      ((B.continuousOn_tailPath p).mono (closure_Ioc two_ne_zero.symm).subset
        |>.image_closure (mem_image_of_mem _ h0))
    rintro _ ⟨y, hy, rfl⟩
    exact image_mono Ioo_subset_Icc_self (hmap hy)
  obtain ⟨t, ht, htp⟩ := hcl
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  exacts [.inl htp, .inr htp, absurd p.2 (htp ▸ (T.edge _).notMem_marked t ht')]

/-- Three parameters in each boundary edge, increasing and outside the end locus. -/
private lemma exists_gapParams {P : Set S.carrier} (hPc : IsClosed P)
    (hPedge : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ P) :
    ∃ g : Fin T.numEdges → Fin 3 → ℝ, ∀ e, (T.edge e).IsBoundary → StrictMono (g e) ∧
      ∀ k, g e k ∈ Ioo (0 : ℝ) 1 ∧ (T.edge e).toFun (g e k) ∉ P := by
  have h : ∀ e, ∃ a : Fin 3 → ℝ, (T.edge e).IsBoundary → StrictMono a ∧
      ∀ k, a k ∈ Ioo (0 : ℝ) 1 ∧ (T.edge e).toFun (a k) ∉ P := fun e => by
    by_cases hb : (T.edge e).IsBoundary
    · obtain ⟨t, ht, htP⟩ := hPedge e hb
      have hopen := ((T.edge e).continuousOn.mono Ioo_subset_Icc_self).isOpen_inter_preimage
        isOpen_Ioo hPc.isOpen_compl
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen t ⟨ht, htP⟩
      refine ⟨fun k => t + δ * (k : ℕ) / 3, fun _ => ⟨fun i j hij => ?_, fun k => ?_⟩⟩
      · have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 hij
        show t + δ * _ / 3 < t + δ * _ / 3
        nlinarith
      · refine hsub ?_
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        have : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (k : ℕ) ≤ 2)
        nlinarith
    · exact ⟨0, fun h => absurd h hb⟩
  choose g hg using h
  exact ⟨g, hg⟩

variable (g : Fin T.numEdges → Fin 3 → ℝ)

/-- The removed points. -/
private def gapSet : Set S.carrier :=
  ⋃ (e) (_ : (T.edge e).IsBoundary), range fun k => (T.edge e).toFun (g e k)

/-- The closed pieces into which the removed points cut the boundary: one at each marked point and
two inside each boundary edge. -/
private def gapPiece : S.marked ⊕ Fin T.numEdges × Fin 2 → Set S.carrier
  | .inl p => {(p : S.carrier)} ∪ ⋃ (e) (_ : (T.edge e).IsBoundary),
      ((⋃ (_ : (T.edge e).toFun 0 = (p : S.carrier)), (T.edge e).toFun '' Icc 0 (g e 0)) ∪
        ⋃ (_ : (T.edge e).toFun 1 = (p : S.carrier)), (T.edge e).toFun '' Icc (g e 2) 1)
  | .inr (e, i) => ⋃ (_ : (T.edge e).IsBoundary),
      (T.edge e).toFun '' Icc (g e i.castSucc) (g e i.succ)

variable {g} (hg : ∀ e, (T.edge e).IsBoundary →
  StrictMono (g e) ∧ ∀ k, g e k ∈ Ioo (0 : ℝ) 1)

include hg

omit hg in
private lemma mem_gapPiece_inl {p : S.marked} {x : S.carrier}
    (h : x ∈ T.gapPiece g (.inl p)) : x = p ∨ ∃ e t, (T.edge e).IsBoundary ∧
      (T.edge e).toFun t = x ∧ (((T.edge e).toFun 0 = (p : S.carrier) ∧ t ∈ Icc 0 (g e 0)) ∨
        ((T.edge e).toFun 1 = (p : S.carrier) ∧ t ∈ Icc (g e 2) 1)) := by
  rcases h with h | h
  · exact .inl h
  · simp only [mem_iUnion] at h
    obtain ⟨e, hb, (h | h)⟩ := h <;> simp only [mem_iUnion] at h <;>
      obtain ⟨hp, t, ht, rfl⟩ := h
    exacts [.inr ⟨e, t, hb, rfl, .inl ⟨hp, ht⟩⟩, .inr ⟨e, t, hb, rfl, .inr ⟨hp, ht⟩⟩]

private lemma isClosed_gapPiece (l) : IsClosed (T.gapPiece g l) := by
  have hI : ∀ e a b, 0 ≤ a → b ≤ 1 → IsClosed ((T.edge e).toFun '' Icc a b) := fun e a b ha hb =>
    (isCompact_Icc.image_of_continuousOn
      ((T.edge e).continuousOn.mono (Icc_subset_Icc ha hb))).isClosed
  rcases l with p | ⟨e, i⟩
  · refine isClosed_singleton.union (isClosed_iUnion_of_finite fun e => ?_)
    refine isClosed_iUnion_of_finite fun hb => .union ?_ ?_ <;>
      refine isClosed_iUnion_of_finite fun _ => ?_
    exacts [hI e _ _ le_rfl ((hg e hb).2 0).2.le, hI e _ _ ((hg e hb).2 2).1.le le_rfl]
  · exact isClosed_iUnion_of_finite fun hb => hI e _ _ ((hg e hb).2 _).1.le ((hg e hb).2 _).2.le

/-- The parameter of a point of a piece in the inner of its edge, and the piece, determine each
other away from the removed points. -/
private lemma gapPiece_unique {x : S.carrier} (hx : x ∉ T.gapSet g) {l l'}
    (hl : x ∈ T.gapPiece g l) (hl' : x ∈ T.gapPiece g l') : l = l' := by
  by_cases hm : x ∈ S.marked
  · have key : ∀ l, x ∈ T.gapPiece g l → l = .inl ⟨x, hm⟩ := by
      rintro (p | ⟨e, i⟩) h
      · rcases T.mem_gapPiece_inl h with rfl | ⟨e, t, hb, rfl, ⟨hp, ht⟩ | ⟨hp, ht⟩⟩
        · rfl
        · rcases ht.1.eq_or_lt with rfl | h0
          · exact congrArg _ (Subtype.ext hp.symm)
          · exact absurd hm ((T.edge e).notMem_marked t
              ⟨h0, ht.2.trans_lt ((hg e hb).2 0).2⟩)
        · rcases ht.2.eq_or_lt with rfl | h1
          · exact congrArg _ (Subtype.ext hp.symm)
          · exact absurd hm ((T.edge e).notMem_marked t
              ⟨((hg e hb).2 2).1.trans_le ht.1, h1⟩)
      · simp only [gapPiece, mem_iUnion] at h
        obtain ⟨hb, t, ht, rfl⟩ := h
        exact absurd hm ((T.edge e).notMem_marked t
          ⟨((hg e hb).2 _).1.trans_le ht.1, ht.2.trans_lt ((hg e hb).2 _).2⟩)
    rw [key l hl, key l' hl']
  -- the label of a parameter
  have key : ∀ l, x ∈ T.gapPiece g l → ∃ e, ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t = x ∧
      ((t < g e 0 ∧ ∃ h, l = .inl ⟨(T.edge e).toFun 0, h⟩) ∨
        (g e 0 < t ∧ t < g e 1 ∧ l = .inr (e, 0)) ∨
        (g e 1 < t ∧ t < g e 2 ∧ l = .inr (e, 1)) ∨
        (g e 2 < t ∧ ∃ h, l = .inl ⟨(T.edge e).toFun 1, h⟩)) ∧ StrictMono (g e) := by
    have hne : ∀ {e t k}, (T.edge e).IsBoundary → (T.edge e).toFun t = x → t ≠ g e k := by
      rintro e t k hb rfl rfl
      exact hx (mem_iUnion₂.2 ⟨e, hb, k, rfl⟩)
    rintro (p | ⟨e, i⟩) h
    · rcases T.mem_gapPiece_inl h with rfl | ⟨e, t, hb, hxe, ⟨hp, ht⟩ | ⟨hp, ht⟩⟩
      · exact absurd p.2 hm
      · have h0 : 0 < t := ht.1.lt_of_ne fun h => hm (hxe ▸ h ▸ (T.edge e).zero_mem)
        exact ⟨e, t, ⟨h0, ht.2.trans_lt ((hg e hb).2 0).2⟩, hxe,
          .inl ⟨ht.2.lt_of_ne (hne hb hxe), hp ▸ p.2, congrArg _ (Subtype.ext hp.symm)⟩,
          (hg e hb).1⟩
      · have h1 : t < 1 := ht.2.lt_of_ne fun h => hm (hxe ▸ h ▸ (T.edge e).one_mem)
        exact ⟨e, t, ⟨((hg e hb).2 2).1.trans_le ht.1, h1⟩, hxe, .inr (.inr (.inr
          ⟨ht.1.lt_of_ne (hne hb hxe).symm, hp ▸ p.2, congrArg _ (Subtype.ext hp.symm)⟩)),
          (hg e hb).1⟩
    · simp only [gapPiece, mem_iUnion] at h
      obtain ⟨hb, t, ht, hxe⟩ := h
      refine ⟨e, t, ⟨((hg e hb).2 _).1.trans_le ht.1, ht.2.trans_lt ((hg e hb).2 _).2⟩, hxe, ?_,
        (hg e hb).1⟩
      fin_cases i
      · exact .inr (.inl ⟨ht.1.lt_of_ne (hne hb hxe).symm, ht.2.lt_of_ne (hne hb hxe), rfl⟩)
      · exact .inr (.inr (.inl ⟨ht.1.lt_of_ne (hne hb hxe).symm, ht.2.lt_of_ne (hne hb hxe),
          rfl⟩))
  obtain ⟨e, t, ht, hxe, hlab, hmono⟩ := key l hl
  obtain ⟨e', t', ht', hxe', hlab', -⟩ := key l' hl'
  obtain rfl : e = e' := by
    by_contra h
    exact (T.edge_disjoint h).notMem_of_mem_left ⟨t, ht, hxe⟩ ⟨t', ht', hxe'⟩
  obtain rfl : t = t' := (T.edge e).injOn ht ht' (hxe.trans hxe'.symm)
  have h01 : g e 0 < g e 1 := hmono (by decide)
  have h12 : g e 1 < g e 2 := hmono (by decide)
  rcases hlab with ⟨a, _, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, _, rfl⟩ <;>
    rcases hlab' with ⟨a', _, rfl⟩ | ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ | ⟨a', _, rfl⟩ <;>
      first | rfl | linarith

omit hg in
private lemma exists_mem_gapPiece {x : S.carrier} (hx : x ∈ S.boundary) :
    ∃ l, x ∈ T.gapPiece g l := by
  by_cases hm : x ∈ S.marked
  · exact ⟨.inl ⟨x, hm⟩, .inl rfl⟩
  obtain ⟨e, he, hb⟩ := T.exists_inner_subset_of_isPreconnected (C := {x}) (singleton_nonempty x)
    isPreconnected_singleton (by simpa using hx) (by simpa using hm)
  obtain ⟨t, ht, rfl⟩ := he rfl
  rcases le_total t (g e 0) with h0 | h0
  · exact ⟨.inl ⟨_, (T.edge e).zero_mem⟩, .inr (mem_iUnion₂.2 ⟨e, hb, .inl
      (mem_iUnion.2 ⟨rfl, t, ⟨ht.1.le, h0⟩, rfl⟩)⟩)⟩
  rcases le_total t (g e 1) with h1 | h1
  · exact ⟨.inr (e, 0), mem_iUnion.2 ⟨hb, t, ⟨h0, h1⟩, rfl⟩⟩
  rcases le_total t (g e 2) with h2 | h2
  · exact ⟨.inr (e, 1), mem_iUnion.2 ⟨hb, t, ⟨h1, h2⟩, rfl⟩⟩
  · exact ⟨.inl ⟨_, (T.edge e).one_mem⟩, .inr (mem_iUnion₂.2 ⟨e, hb, .inr
      (mem_iUnion.2 ⟨rfl, t, ⟨h2, ht.2.le⟩, rfl⟩)⟩)⟩

/-- Two points of a connected set of the boundary without removed points are in one piece. -/
private lemma gapPiece_eq_of_isPreconnected {C : Set S.carrier} (hC : IsPreconnected C)
    (hCb : C ⊆ S.boundary) (hCg : ∀ x ∈ C, x ∉ T.gapSet g) {x y : S.carrier} (hx : x ∈ C)
    (hy : y ∈ C) {l l'} (hl : x ∈ T.gapPiece g l) (hl' : y ∈ T.gapPiece g l') : l = l' := by
  by_contra hne
  obtain ⟨z, hz, hzl, hzo⟩ := isPreconnected_closed_iff.1 hC (T.gapPiece g l)
    (⋃ m : {m // m ≠ l}, T.gapPiece g m) (T.isClosed_gapPiece hg l)
    (isClosed_iUnion_of_finite fun m => T.isClosed_gapPiece hg m)
    (fun z hz => by
      obtain ⟨m, hm⟩ := T.exists_mem_gapPiece (hCb hz)
      rcases eq_or_ne m l with rfl | hml
      exacts [.inl hm, .inr (mem_iUnion.2 ⟨⟨m, hml⟩, hm⟩)])
    ⟨x, hx, hl⟩ ⟨y, hy, mem_iUnion.2 ⟨⟨l', fun h => hne h.symm⟩, hl'⟩⟩
  obtain ⟨⟨m, hm⟩, hzm⟩ := mem_iUnion.1 hzo
  exact hm (T.gapPiece_unique hg (hCg z hz) hzm hzl)

omit hg

/-- **The surface with gaps.**  The surface of an ideal triangulation without suitable three
points of each boundary edge, outside the end locus, and boxes in it. -/
theorem exists_gapSurface (hne : S.marked.Nonempty)
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) {P : Set S.carrier} (hPc : IsClosed P)
    (hPb : P ⊆ S.boundary) (hsub : (S.marked : Set S.carrier) ⊆ P)
    (hcov : ∀ x ∈ P, ∃ p ∈ S.marked, p ∈ connectedComponentIn P x)
    (hPedge : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ P) :
    ∃ (V : Opens S.carrier) (B : MarkedSurface.ShiftBoxes S),
      (∀ x, (𝓡∂ 2).IsInteriorPoint x → x ∈ V) ∧ P ⊆ V ∧
      (∀ x y : V, (x : S.carrier) ∈ P → (y : S.carrier) ∈ P →
        connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
          connectedComponentIn P (x : S.carrier) = connectedComponentIn P (y : S.carrier)) ∧
      (∀ x y : V, (x : S.carrier) ∈ S.marked → (y : S.carrier) ∈ S.marked →
        connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
          x = y) ∧
      (∀ p, ∀ y ∈ Icc (0 : ℝ) 2, B.tailPath p y ∈ V) ∧
      (∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ V) ∧
      (∀ x ∈ (𝓡∂ 2).boundary V,
        ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary V) x)) ∧
      _root_.Surface.IsPuncturedBordered (o.restrictOpens V) ∧
      ∃ (F E : Type) (lam : _root_.Surface.IdealTriangulation V F E),
        lam.IsSmooth (𝓡∂ 2) (o.restrictOpens V) := by
  classical
  obtain ⟨g, hgP⟩ := T.exists_gapParams hPc hPedge
  have hg : ∀ e, (T.edge e).IsBoundary → StrictMono (g e) ∧ ∀ k, g e k ∈ Ioo (0 : ℝ) 1 :=
    fun e hb => ⟨(hgP e hb).1, fun k => ((hgP e hb).2 k).1⟩
  set Q := T.gapSet g
  have hQf : Q.Finite := finite_iUnion fun e => finite_iUnion fun _ => finite_range _
  have hQP : ∀ x ∈ P, x ∉ Q := by
    rintro x hx hxQ
    obtain ⟨e, hb, k, rfl⟩ := mem_iUnion₂.1 hxQ
    exact ((hgP e hb).2 k).2 hx
  have hQb : Q ⊆ S.boundary := iUnion₂_subset fun e hb => range_subset_iff.2 fun k =>
    hb (mem_image_of_mem _ ((hg e hb).2 k))
  -- boxes off the removed points
  obtain ⟨B, hBQ⟩ : ∃ B : MarkedSurface.ShiftBoxes S, ∀ p, Disjoint (B.box p).nbhd Q := by
    obtain ⟨U, hU, hd⟩ := S.marked.finite_toSet.t2_separation
    choose b hb using fun p : S.marked => MarkedSurface.exists_boundaryBox (hPb (hsub p.2))
      ((hU p.1).2.inter hQf.isClosed.isOpen_compl) ⟨(hU p.1).1, hQP _ (hsub p.2)⟩
    have hdisj : Pairwise fun p q => Disjoint (b p).nbhd (b q).nbhd := fun p q hpq =>
      (hd p.2 q.2 fun e => hpq (Subtype.ext e)).mono (fun _ h => (hb p h).1) fun _ h => (hb q h).1
    exact ⟨⟨b, hdisj, fun p q hq hqp => of_not_not fun h => disjoint_left.1
      (hdisj (i := ⟨q, hq⟩) (j := p) fun e => h (congrArg Subtype.val e)) (b ⟨q, hq⟩).mem_nbhd hqp⟩,
      fun p => disjoint_left.2 fun _ h => (hb p h).2⟩
  set V : Opens S.carrier := ⟨Qᶜ, hQf.isClosed.isOpen_compl⟩
  have hPV : P ⊆ (V : Set S.carrier) := hQP
  have hbV : (𝓡∂ 2).boundary V = Subtype.val ⁻¹' S.boundary := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact _root_.Surface.boundary_opens V
  -- connected sets of the boundary of `V` stay in one piece
  have hlab : ∀ A ⊆ (𝓡∂ 2).boundary V, IsPreconnected A → ∀ x ∈ A, ∀ y ∈ A, ∀ l l',
      (x : S.carrier) ∈ T.gapPiece g l → (y : S.carrier) ∈ T.gapPiece g l' → l = l' :=
    fun A hA hAc x hx y hy l l' hl hl' =>
      T.gapPiece_eq_of_isPreconnected hg (hAc.image _ continuous_subtype_val.continuousOn)
        (image_subset_iff.2 (hbV ▸ hA)) (forall_mem_image.2 fun z _ => z.2)
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hl hl'
  have hPcomp : ∀ x : V, (x : S.carrier) ∈ P →
      ∃ p : S.marked, (p : S.carrier) ∈ connectedComponentIn P x ∧
        (x : S.carrier) ∈ T.gapPiece g (.inl p) := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hcov x hx
    obtain ⟨l, hl⟩ := T.exists_mem_gapPiece (hPb hx)
    obtain rfl : l = .inl ⟨p, hp⟩ := T.gapPiece_eq_of_isPreconnected hg
      isPreconnected_connectedComponentIn ((connectedComponentIn_subset P _).trans hPb)
      (fun z hz => hQP z (connectedComponentIn_subset _ _ hz)) (mem_connectedComponentIn hx) hpx
      hl (.inl rfl)
    exact ⟨_, hpx, hl⟩
  have hbd : ∀ x : V, (x : S.carrier) ∈ P → x ∈ (𝓡∂ 2).boundary V := fun x hx => by
    rw [hbV]; exact hPb hx
  -- every boundary circle has a removed point
  have hcirc : ∀ y ∈ S.boundary, (connectedComponentIn S.boundary y ∩ Q).Nonempty := by
    intro y hy
    obtain ⟨p, hp, hpy⟩ := T.exists_marked_mem_boundary hy
    obtain ⟨e, hb, hend⟩ := T.exists_isBoundary_end B ⟨p, hp⟩
    refine ⟨(T.edge e).toFun (g e 0), ?_, mem_iUnion₂.2 ⟨e, hb, 0, rfl⟩⟩
    rw [connectedComponentIn_eq hpy]
    have hsubI : (T.edge e).toFun '' Icc 0 1 ⊆ S.boundary := by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      exacts [hPb (hsub (T.edge e).zero_mem), hPb (hsub (T.edge e).one_mem),
        hb (mem_image_of_mem _ ht')]
    refine (isPreconnected_Icc.image _ (T.edge e).continuousOn).subset_connectedComponentIn ?_
      hsubI (mem_image_of_mem _ (Ioo_subset_Icc_self ((hg e hb).2 0)))
    rcases hend with h | h
    exacts [⟨0, left_mem_Icc.2 zero_le_one, h⟩, ⟨1, right_mem_Icc.2 zero_le_one, h⟩]
  have hV : _root_.Surface.IsPuncturedBordered (o.restrictOpens V) := by
    refine ⟨S.carrier, inferInstance, inferInstance, inferInstance, o, Q, V,
      Diffeomorph.refl _ _ _, inferInstance, inferInstance, hQf, ?_, fun y hy => ?_, rfl,
      _root_.Manifold.Orientation.restrictOpens_preserves _ _⟩
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨e, hb, -⟩ := T.exists_isBoundary_end B ⟨p, hp⟩
      exact ⟨_, mem_iUnion₂.2 ⟨e, hb, 0, rfl⟩⟩
    · exact hcirc y hy
  refine ⟨V, B, fun x hx hQ => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (hQb hQ),
    hPV, fun x y hx hy h => ?_, fun x y hx hy h => ?_, fun p y hy => ?_, fun e hb => ?_, ?_, hV,
    ?_⟩
  · obtain ⟨p, hpx, hlx⟩ := hPcomp x hx
    obtain ⟨q, hqy, hly⟩ := hPcomp y hy
    obtain rfl : p = q := Sum.inl_injective (hlab _ (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn x (mem_connectedComponentIn (hbd x hx)) y
      (h ▸ mem_connectedComponentIn (hbd y hy)) _ _ hlx hly)
    rw [connectedComponentIn_eq hpx, connectedComponentIn_eq hqy]
  · have e := hlab _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn x
      (mem_connectedComponentIn (hbd x (hsub hx))) y
      (h ▸ mem_connectedComponentIn (hbd y (hsub hy))) (Sum.inl (⟨x.1, hx⟩ : S.marked))
      (Sum.inl (⟨y.1, hy⟩ : S.marked)) (.inl rfl) (.inl rfl)
    exact Subtype.ext (congrArg Subtype.val (Sum.inl_injective e) :)
  · exact disjoint_left.1 (hBQ p) (B.tailPath_mem p hy).1
  · exact ⟨g e 0, (hg e hb).2 0, fun h => h (mem_iUnion₂.2 ⟨e, hb, 0, rfl⟩)⟩
  · exact (_root_.Surface.forall_not_isCompact_connectedComponentIn_boundary_iff (S := V)
      (K := S.carrier) hQf V.isOpen.isOpenEmbedding_subtypeVal Subtype.range_coe).2 hcirc
  set o' := o.restrictOpens V
  have := hV.finite_connectedComponents
  have : LocallyConnectedSpace V := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) V
  -- the components of `V` are those of the surface without the removed points
  have hconn : ∀ x y : V, (y : S.carrier) ∈ connectedComponent (x : S.carrier) →
      y ∈ connectedComponent x := by
    intro x y hxy
    have hC : IsOpen (Subtype.val '' connectedComponent x : Set S.carrier) :=
      V.isOpen.isOpenMap_subtype_val _ isOpen_connectedComponent
    have hcl : closure (Subtype.val '' connectedComponent x : Set S.carrier) ⊆
        Subtype.val '' connectedComponent x ∪ Q := fun z hz => by
      by_cases hzQ : z ∈ Q
      · exact .inr hzQ
      refine .inl ⟨⟨z, hzQ⟩, ?_, rfl⟩
      rw [← isClosed_connectedComponent.closure_eq, closure_subtype]
      exact hz
    rcases hcl ((_root_.Surface.isClopen_closure_of_closure_subset_union hQf hC hcl)
        |>.connectedComponent_subset (subset_closure (mem_image_of_mem _ mem_connectedComponent))
        hxy) with ⟨w, hw, hwy⟩ | h
    · exact Subtype.ext hwy ▸ hw
    · exact absurd h y.2
  have hsurj := ConnectedComponents.surjective_coe (α := V)
  let X : ConnectedComponents V → Opens V := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c}, by
      obtain ⟨x, rfl⟩ := hsurj c
      rw [connectedComponents_preimage_singleton]
      exact isOpen_connectedComponent⟩
  have hX : ∀ c, ∃ (F E : Type) (lam : _root_.Surface.IdealTriangulation (X c) F E),
      lam.IsSmooth (𝓡∂ 2) (o'.restrictOpens (X c)) := fun c => by
    obtain ⟨x, rfl⟩ := hsurj c
    have hXset : (X (ConnectedComponents.mk x) : Set V) = connectedComponent x :=
      connectedComponents_preimage_singleton
    obtain ⟨p, hp, hpx⟩ := T.exists_marked_mem_connectedComponent (x : S.carrier)
    obtain ⟨e, hb, hend⟩ := T.exists_isBoundary_end B ⟨p, hp⟩
    set Y := X (ConnectedComponents.mk x)
    have hbY : (𝓡∂ 2).boundary Y = Subtype.val ⁻¹' (𝓡∂ 2).boundary V := by
      rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
      exact TopManifold.boundary_subtype_of_isOpen Y.isOpen
    have hh : ∀ (q : S.carrier) (hq : q ∈ V), q ∈ connectedComponent (x : S.carrier) →
        q ∈ S.boundary → ∃ z : Y, ((z : V) : S.carrier) = q ∧ z ∈ (𝓡∂ 2).boundary Y := by
      intro q hq hqx hqb
      refine ⟨⟨⟨q, hq⟩, ?_⟩, rfl, ?_⟩
      · rw [← SetLike.mem_coe, hXset]; exact hconn x _ hqx
      · rw [hbY, mem_preimage, hbV]; exact hqb
    have hedge : ∀ t ∈ Icc (0 : ℝ) 1,
        (T.edge e).toFun t ∈ connectedComponent (x : S.carrier) := by
      intro t ht
      rw [connectedComponent_eq hpx]
      refine (isPreconnected_Icc.image _ (T.edge e).continuousOn).subset_connectedComponent ?_
        (mem_image_of_mem _ ht)
      rcases hend with h | h
      exacts [⟨0, left_mem_Icc.2 zero_le_one, h⟩, ⟨1, right_mem_Icc.2 zero_le_one, h⟩]
    have hmid : ∀ i : Fin 2, ∃ z : Y, z ∈ (𝓡∂ 2).boundary Y ∧
        ((z : V) : S.carrier) ∈ T.gapPiece g (.inr (e, i)) := by
      intro i
      obtain ⟨hmono, hgI⟩ := hg e hb
      set t := (g e i.castSucc + g e i.succ) / 2
      have hlt : g e i.castSucc < g e i.succ := hmono Fin.castSucc_lt_succ
      have htI : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨by simp only [t]; linarith [(hgI i.castSucc).1, (hgI i.succ).1],
          by simp only [t]; linarith [(hgI i.castSucc).2, (hgI i.succ).2]⟩
      have htV : (T.edge e).toFun t ∈ V := by
        intro hQ
        obtain ⟨e', hb', k, hk⟩ := mem_iUnion₂.1 hQ
        obtain rfl : e' = e := by
          by_contra h
          exact (T.edge_disjoint h).notMem_of_mem_left
            ⟨_, (hg e' hb').2 k, hk⟩ (mem_image_of_mem _ htI)
        have hkt : g e' k = t := (T.edge e').injOn (hgI k) htI hk
        rcases le_or_gt k i.castSucc with h | h
        · have := hmono.monotone h
          simp only [t] at hkt
          linarith
        · have := hmono.monotone (Fin.castSucc_lt_iff_succ_le.1 h)
          simp only [t] at hkt
          linarith
      obtain ⟨z, hz, hzb⟩ := hh _ htV (hedge t (Ioo_subset_Icc_self htI))
        (hb (mem_image_of_mem _ htI))
      refine ⟨z, hzb, mem_iUnion.2 ⟨hb, t, ?_, hz.symm⟩⟩
      constructor <;> simp only [t] <;> linarith
    obtain ⟨z₀, e₀, b₀⟩ := hh p (hPV (hsub hp)) hpx (hPb (hsub hp))
    obtain ⟨z₁, b₁, l₁⟩ := hmid 0
    obtain ⟨z₂, b₂, l₂⟩ := hmid 1
    have l₀ : ((z₀ : V) : S.carrier) ∈ T.gapPiece g (.inl ⟨p, hp⟩) := .inl e₀
    -- no edge holds two of them
    have hno : ∀ A ⊆ (𝓡∂ 2).boundary Y, IsPreconnected A →
        ¬(z₀ ∈ A ∧ z₁ ∈ A) ∧ ¬(z₀ ∈ A ∧ z₂ ∈ A) ∧ ¬(z₁ ∈ A ∧ z₂ ∈ A) := by
      intro A hA hAc
      have key : ∀ z z' : Y, z ∈ A → z' ∈ A → ∀ l l', ((z : V) : S.carrier) ∈ T.gapPiece g l →
          ((z' : V) : S.carrier) ∈ T.gapPiece g l' → l = l' := fun z z' hz hz' =>
        hlab _ (image_subset_iff.2 (hbY ▸ hA)) (hAc.image _ continuous_subtype_val.continuousOn) _
          (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hz')
      exact ⟨fun h => by simpa using key _ _ h.1 h.2 _ _ l₀ l₁,
        fun h => by simpa using key _ _ h.1 h.2 _ _ l₀ l₂,
        fun h => by simpa using key _ _ h.1 h.2 _ _ l₁ l₂⟩
    have hYp := hV.restrictOpens_of_isClosed Y (by rw [hXset]; exact isClosed_connectedComponent)
      ⟨(z₀ : V), z₀.2, by rwa [hbY] at b₀⟩
    have : ConnectedSpace Y := isConnected_iff_connectedSpace.1
      (by rw [hXset]; exact isConnected_connectedComponent)
    rcases hYp.exists_idealTriangulation_isSmooth_or_halfPlane ⟨z₀, b₀⟩
        (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation with
      h | ⟨Φ, -⟩ | ⟨W, Φ, hW, -⟩
    · exact h
    · exfalso
      set A : Set Y := Φ.symm '' {w | w.1 0 = 0}
      have hmem : ∀ z ∈ (𝓡∂ 2).boundary Y, z ∈ A := fun z hz =>
        ⟨Φ z, (Manifold.euclideanHalfSpace_mem_boundary_iff _).1 (by
          rwa [← Φ.isLocalDiffeomorph.preimage_boundary (by simp)] at hz), Φ.symm_apply_apply z⟩
      refine (hno A ?_ ?_).1 ⟨hmem _ b₀, hmem _ b₁⟩
      · rintro _ ⟨w, hw, rfl⟩
        rw [← Φ.isLocalDiffeomorph.preimage_boundary (by simp), mem_preimage, Φ.apply_symm_apply,
          Manifold.euclideanHalfSpace_mem_boundary_iff]
        exact hw
      · refine IsPreconnected.image ?_ _ Φ.symm.continuous.continuousOn
        rw [show ({w : EuclideanHalfSpace 2 | w.1 0 = 0}) =
          range fun u : ℝ => (⟨!₂[0, u], by simp⟩ : EuclideanHalfSpace 2) from
          Set.ext fun w => ⟨fun hw => ⟨w.1 1, Subtype.ext (by
            ext i; fin_cases i <;> simp [hw.out])⟩, by rintro ⟨u, rfl⟩; simp⟩]
        exact isPreconnected_range (by fun_prop)
    · exfalso
      have hb : ∀ z ∈ (𝓡∂ 2).boundary Y, (Φ z : EuclideanHalfSpace 2).1 0 = 0 ∧
          (Φ z : EuclideanHalfSpace 2).1 1 ≠ 0 := by
        intro z hz
        have h0 : (Φ z : EuclideanHalfSpace 2).1 0 = 0 := by
          rw [← Φ.isLocalDiffeomorph.preimage_boundary (by simp), mem_preimage] at hz
          rw [← Manifold.euclideanHalfSpace_mem_boundary_iff]
          rwa [← TopManifold.boundary_eq_modelBoundary, _root_.Surface.boundary_opens] at hz
        refine ⟨h0, fun h1 => ?_⟩
        have h2 : (Φ z : EuclideanHalfSpace 2) ∈ (W : Set (EuclideanHalfSpace 2)) := (Φ z).2
        rw [hW] at h2
        exact h2 (Subtype.ext (by ext i; fin_cases i <;> simp [h0, h1] <;> rfl))
      let A : Set ℝ → Set Y := fun J =>
        {z ∈ (𝓡∂ 2).boundary Y | (Φ z : EuclideanHalfSpace 2).1 1 ∈ J}
      have hA : ∀ J : Set ℝ, IsPreconnected J → 0 ∉ J → IsPreconnected (A J) := by
        intro J hJ h0
        let g : J → Y := fun u => Φ.symm ⟨⟨!₂[0, u], by simp⟩, by
          rw [← SetLike.mem_coe, hW]
          intro e
          refine h0 ?_
          have := congrArg (fun w : EuclideanHalfSpace 2 => w.1 1) e
          have h' : (u : ℝ) = 0 := (by simpa using this : (u : ℝ) = (0 : EuclideanHalfSpace 2).1 1)
          exact h' ▸ u.2⟩
        have hAJ : A J = range g := by
          ext z
          refine ⟨fun ⟨hz, hzJ⟩ => ⟨⟨_, hzJ⟩, ?_⟩, ?_⟩
          · conv_rhs => rw [← Φ.symm_apply_apply z]
            refine congrArg Φ.symm (Subtype.ext (Subtype.ext ?_))
            ext i
            fin_cases i <;> simp [(hb z hz).1]
          · rintro ⟨u, rfl⟩
            refine ⟨?_, by simp [g, u.2]⟩
            rw [← Φ.isLocalDiffeomorph.preimage_boundary (by simp), mem_preimage,
              ← TopManifold.boundary_eq_modelBoundary, _root_.Surface.boundary_opens]
            simp [g, Manifold.euclideanHalfSpace_mem_boundary_iff]
        have : PreconnectedSpace J := Subtype.preconnectedSpace hJ
        rw [hAJ]
        exact isPreconnected_range (by fun_prop)
      have hP := hno (A (Ioi 0)) (fun _ h => h.1) (hA _ isPreconnected_Ioi (by simp))
      have hN := hno (A (Iio 0)) (fun _ h => h.1) (hA _ isPreconnected_Iio (by simp))
      rcases lt_or_gt_of_ne (hb _ b₀).2 with s₀ | s₀ <;>
        rcases lt_or_gt_of_ne (hb _ b₁).2 with s₁ | s₁ <;>
          rcases lt_or_gt_of_ne (hb _ b₂).2 with s₂ | s₂
      all_goals
        first
          | exact hN.1 ⟨⟨b₀, s₀⟩, b₁, s₁⟩
          | exact hP.1 ⟨⟨b₀, s₀⟩, b₁, s₁⟩
          | exact hN.2.1 ⟨⟨b₀, s₀⟩, b₂, s₂⟩
          | exact hP.2.1 ⟨⟨b₀, s₀⟩, b₂, s₂⟩
          | exact hN.2.2 ⟨⟨b₁, s₁⟩, b₂, s₂⟩
          | exact hP.2.2 ⟨⟨b₁, s₁⟩, b₂, s₂⟩
  obtain ⟨F, E, lam, hlam⟩ := _root_.Surface.IdealTriangulation.exists_isSmooth_iUnion
    (o := o') finrank_euclideanSpace_fin X (fun c c' hcc => disjoint_left.2 fun x hx hx' =>
      hcc (hx.symm.trans hx')) ⊤ (by
        ext x
        simp only [Opens.coe_top, mem_univ, mem_iUnion, true_iff]
        exact ⟨_, rfl⟩) hX
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
    (⊤ : Opens V)
  let Φ := hval.diffeomorphOfBijective
    ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  exact ⟨F, E, _, hlam.congr_diffeomorph Φ (o'.restrictOpens_preserves ⊤)⟩
end Canon.IdealTriangulation

end

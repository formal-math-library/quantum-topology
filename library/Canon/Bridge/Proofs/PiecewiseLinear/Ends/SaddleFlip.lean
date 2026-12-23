import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SaddleBall
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SaddleDiscs
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SaddleLevel

/-!
# A saddle which splits off a ball

When a saddle leaves a level of two parts, one of which bounds a ball of its values' nonnegative
side with changed values of one sign, the sides of the other part are those of the level before the
saddle. The two choices of that sign are the same statement for the values and for their negatives.

* `Canon.TriangleSurface.isOpposite_congr`: sets with the same partition of each tetrahedron.
* `Canon.Ends.IsSaddle.exists_bijOn_sides`: the sides, for the values or their negatives.
* `Canon.Ends.IsSaddle.sameRegions`: the same regions as before the saddle.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α] {Q : Finset (Finset α)} {A B q s : Finset α} {u a b : α}

/-- A set is mixed when two of its members lie on different sides. -/
theorem isMixed_iff_exists_ne :
    IsMixed A s ↔ ∃ a ∈ s, ∃ b ∈ s, ¬ (a ∈ A ↔ b ∈ A) := by
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    exact ⟨a, ha.1, b, hb.1, by tauto⟩
  · rintro ⟨a, ha, b, hb, h⟩
    by_cases haA : a ∈ A
    · exact ⟨⟨a, Finset.mem_inter.2 ⟨ha, haA⟩⟩, ⟨b, Finset.mem_sdiff.2 ⟨hb, by tauto⟩⟩⟩
    · exact ⟨⟨b, Finset.mem_inter.2 ⟨hb, by tauto⟩⟩, ⟨a, Finset.mem_sdiff.2 ⟨ha, haA⟩⟩⟩

variable (hAB : ∀ q ∈ Q, ∀ a ∈ q, ∀ b ∈ q, ((a ∈ B ↔ b ∈ B) ↔ (a ∈ A ↔ b ∈ A)))
include hAB

/-- Sets with the same partition of each tetrahedron have the same mixed faces. -/
theorem isMixed_congr (hq : q ∈ Q) (hs : s ⊆ q) : IsMixed B s ↔ IsMixed A s := by
  rw [isMixed_iff_exists_ne, isMixed_iff_exists_ne]
  exact exists_congr fun a => and_congr_right fun ha => exists_congr fun b => and_congr_right
    fun hb => not_congr (hAB q hq a (hs ha) b (hs hb))

/-- Sets with the same partition of each tetrahedron link the same tetrahedra. -/
theorem linked_congr {q' : Finset α} (h : Relation.ReflTransGen (Linked Q A) q q') :
    Relation.ReflTransGen (Linked Q B) q q' := by
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h
  obtain ⟨hx, hy, t, ht, hm, htx, hty⟩ := hxy
  exact ⟨hx, hy, t, ht, (isMixed_congr hAB hx htx).2 hm, htx, hty⟩

/-- Sets with the same partition of each tetrahedron have the same parts of a link. -/
theorem isOpposite_congr {R : Finset (Finset α)} (hR : R ⊆ Q) (hu : ∀ q ∈ R, u ∈ q) :
    (IsOpposite R B u a ↔ IsOpposite R A u a) ∧
      (OppositeAdj R B u a b ↔ OppositeAdj R A u a b) ∧
      oppositeEuler R B u = oppositeEuler R A u := by
  have key : ∀ {x}, (∃ q ∈ R, x ∈ q) → ((x ∈ B ↔ u ∉ B) ↔ (x ∈ A ↔ u ∉ A)) :=
    fun {x} ⟨q, hq, hx⟩ => by
      have := hAB q (hR hq) x hx u (hu q hq)
      tauto
  have hopp : ∀ {x}, IsOpposite R B u x ↔ IsOpposite R A u x := fun {x} =>
    ⟨fun h => ⟨h.1, (key (singleton_mem_linkSimplices.1 h.1).1).1 h.2⟩,
      fun h => ⟨h.1, (key (singleton_mem_linkSimplices.1 h.1).1).2 h.2⟩⟩
  refine ⟨hopp, by simp only [OppositeAdj, hopp], ?_⟩
  refine congrArg (fun G => -alternatingCount G) (filter_congr fun s hs => forall₂_congr
    fun x hx => key ?_)
  obtain ⟨-, ⟨q, hq, hsq⟩, -⟩ := mem_linkSimplices.1 hs
  exact ⟨q, hq, hsq hx⟩

end Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v u : E} {P P₁ P₂ : E → ℝ} {pos : Prop} {hK : K.faces.Finite}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The negative of changed values. -/
theorem changedSign_neg (P : E → ℝ) (u : E) :
    changedSign (fun w ↦ -P w) u = fun w ↦ -changedSign P u w := by
  funext w
  rcases eq_or_ne w u with rfl | hw <;> simp [changedSign, *]

omit [LinearOrder E] in
/-- Negation exchanges the sides and keeps the level. -/
theorem sides_neg (P : E → ℝ) :
    nonnegSet K (fun w ↦ -P w) = nonposSet K P ∧ nonposSet K (fun w ↦ -P w) = nonnegSet K P ∧
      levelSet K (fun w ↦ -P w) = levelSet K P := by
  refine ⟨?_, ?_, ?_⟩ <;> ext y <;> simp [nonnegSet, nonposSet, levelSet, vertexMap_neg]

omit [LinearOrder E] in
/-- Values and their negatives divide the vertices of each face in the same way. -/
theorem same_partition_of_eq_or_neg {Q : E → ℝ} (hQP : Q = P ∨ Q = fun w ↦ -P w)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) :
    ∀ q ∈ topFaces hK 3, ∀ a ∈ q, ∀ b ∈ q,
      ((a ∈ posVertices K Q hK ↔ b ∈ posVertices K Q hK) ↔
        (a ∈ posVertices K P hK ↔ b ∈ posVertices K P hK)) := by
  intro q hq a ha b hb
  have hqK := ((mem_topFaces hK).1 hq).1
  have hmem : ∀ {R : E → ℝ} {w}, w ∈ q → (w ∈ posVertices K R hK ↔ 0 < R w) := fun {R w} hw ↦ by
    rw [mem_posVertices]
    exact ⟨And.right, fun h ↦ ⟨⟨q, hqK, hw⟩, h⟩⟩
  rw [hmem ha, hmem hb, hmem ha, hmem hb]
  rcases hQP with rfl | rfl
  · rfl
  have key : ∀ w ∈ q, (0 < -P w ↔ ¬ 0 < P w) := fun w hw ↦
    ⟨fun h ↦ by linarith, fun h ↦ neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) (hP q hqK w hw))⟩
  simp only [key a ha, key b hb]
  exact not_iff_not

/-- A property of the positive vertices which agrees on adjacent ones holds for all or none when
the nonnegative side is connected. -/
theorem forall_or_forall_not (hK : K.faces.Finite) (h0 : ∀ s ∈ K.faces, ∀ w ∈ s, P₂ w ≠ 0)
    (hΩ : IsPreconnected (nonnegSet K P₂)) {f : E → Prop}
    (hedge : ∀ a b, ({a, b} : Finset E) ∈ K.faces → 0 < P₂ a → 0 < P₂ b → (f a ↔ f b)) :
    (∀ s ∈ K.faces, ∀ w ∈ s, 0 < P₂ w → f w) ∨ ∀ s ∈ K.faces, ∀ w ∈ s, 0 < P₂ w → ¬ f w := by
  by_contra hno
  simp only [not_or, not_forall, not_not] at hno
  obtain ⟨⟨s, hs, a, ha, ha2, hfa⟩, t, ht, b, hb, hb2, hfb⟩ := hno
  let C : (E → Prop) → Set E := fun p ↦
    ⋃ r ∈ {r ∈ K.faces | ∃ w ∈ r, 0 < P₂ w ∧ p w}, convexHull ℝ (r : Set E)
  have hC : ∀ p, IsClosed (C p) := fun p ↦
    (hK.subset fun _ h ↦ h.1).isClosed_biUnion fun r _ ↦ r.finite_toSet.isClosed_convexHull ℝ
  have hpt : ∀ y ∈ nonnegSet K P₂, ∃ r ∈ K.faces, y ∈ openFace r ∧ ∃ w ∈ r, 0 < P₂ w := by
    rintro y ⟨hy, hy2⟩
    obtain ⟨r, hr, hyr⟩ := exists_face_mem_openFace K hy
    refine ⟨r, hr, hyr, ?_⟩
    by_contra hno
    push Not at hno
    rw [vertexMap_eq_sum hr (openFace_subset_convexHull r hyr)] at hy2
    exact (Finset.sum_neg (fun w hw ↦ smul_neg_of_pos_of_neg ((bary_pos_iff hr hyr w).2 hw)
      (lt_of_le_of_ne (hno w hw) (h0 r hr w hw))) (K.nonempty_of_mem_faces hr)).not_ge hy2
  have hcov : nonnegSet K P₂ ⊆ C f ∪ C fun w ↦ ¬ f w := fun y hy ↦ by
    obtain ⟨r, hr, hyr, w, hw, hw2⟩ := hpt y hy
    by_cases hf : f w
    · exact .inl (mem_biUnion (show r ∈ _ from ⟨hr, w, hw, hw2, hf⟩)
        (openFace_subset_convexHull r hyr))
    · exact .inr (mem_biUnion (show r ∈ _ from ⟨hr, w, hw, hw2, hf⟩)
        (openFace_subset_convexHull r hyr))
  have hvert : ∀ {r : Finset E} {w}, r ∈ K.faces → w ∈ r → 0 < P₂ w → w ∈ nonnegSet K P₂ :=
    fun {r w} hr hw hw2 ↦ by
      have h1 := K.down_closed hr (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
      refine ⟨K.convexHull_subset_space h1 (by simp), ?_⟩
      rw [vertexMap_vertex h1 (Finset.mem_singleton_self w)]
      exact hw2.le
  obtain ⟨y, hy, hy1, hy2⟩ := isPreconnected_closed_iff.1 hΩ _ _ (hC f) (hC fun w ↦ ¬ f w) hcov
    ⟨b, hvert ht hb hb2, mem_biUnion (show t ∈ _ from ⟨ht, b, hb, hb2, hfb⟩)
      (subset_convexHull ℝ _ hb)⟩
    ⟨a, hvert hs ha ha2, mem_biUnion (show s ∈ _ from ⟨hs, a, ha, ha2, hfa⟩)
      (subset_convexHull ℝ _ ha)⟩
  obtain ⟨r₁, ⟨hr₁, w₁, hw₁, hw₁2, hf₁⟩, hyr₁⟩ := mem_iUnion₂.1 hy1
  obtain ⟨r₂, ⟨hr₂, w₂, hw₂, hw₂2, hf₂⟩, hyr₂⟩ := mem_iUnion₂.1 hy2
  obtain ⟨r, hr, hyr, w, hw, hw2⟩ := hpt y hy
  have hpair : ∀ {r' : Finset E} {w'}, r' ∈ K.faces → y ∈ convexHull ℝ (r' : Set E) → w' ∈ r' →
      ({w, w'} : Finset E) ∈ K.faces := fun {r' w'} hr' hyr' hw' ↦ K.down_closed hr'
    (Finset.insert_subset (face_subset_of_mem hr hr' hyr hyr' hw)
      (Finset.singleton_subset_iff.2 hw')) (Finset.insert_nonempty _ _)
  exact hf₂ ((hedge w w₂ (hpair hr₂ hyr₂ hw₂) hw2 hw₂2).1
    ((hedge w w₁ (hpair hr₁ hyr₁ hw₁) hw2 hw₁2).2 hf₁))

variable [FiniteDimensional ℝ E]

/-- For the values or their negatives, the sides of the first values are carried onto the old
ones, fixed on the vertex and the base. -/
theorem IsSaddle.exists_bijOn_sides (hs : IsSaddle K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos)
    (hconn : TriangleSurface.IsConnected (levelSurface K P hK))
    {Q : E → ℝ} (hQP : Q = P ∨ Q = fun w ↦ -P w) (hsv : IsSplitValues K Q u P₁ P₂)
    (h₂ : IsSignedSubdivision K₀ K v P₂ False) (hne₁ : (levelSurface K P₁ hK).Nonempty)
    (hcell : IsPLCell 2 (nonnegSet K P₂) (levelSet K P₂))
    (hχ : eulerChar (levelSurface K P₂ hK) = 2)
    (hp : ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = nonnegSet K Q ∧
      levelSet K Q ⊆ plBoundary 3 K'.space)
    (hm : ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = nonposSet K P₁ ∧
      levelSet K P₁ ⊆ plBoundary 3 K'.space) :
    (∃ g, IsPiecewiseAffineBijOn g (nonnegSet K P₁) (nonnegSet K Q) ∧
      g '' levelSet K P₁ = levelSet K Q ∧
        ∀ y ∈ baseSet K₀ v ∪ {v}, y ∈ nonnegSet K P₁ → g y = y) ∧
    ∃ g, IsPiecewiseAffineBijOn g (nonposSet K P₁) (nonposSet K Q) ∧
      g '' levelSet K P₁ = levelSet K Q ∧
        ∀ y ∈ baseSet K₀ v ∪ {v}, y ∈ nonposSet K P₁ → g y = y := by
  classical
  obtain ⟨hR, hpure⟩ := h.isInteriorStar hK₀ hs.vertex_mem hs.ne_vertex hs.notMem_baseSet
  set T := topFaces hK 3
  set R := starTets hK u
  have h4 : ∀ q ∈ T, q.card = 4 := fun q hq ↦ ((mem_topFaces hK).1 hq).2
  have hRT : R ⊆ T := Finset.filter_subset _ _
  have hP' := (h.changedSign hs.ne_vertex hs.notMem_baseSet).ne_zero
  have hQP' : changedSign Q u = changedSign P u ∨
      changedSign Q u = fun w ↦ -changedSign P u w := by
    rcases hQP with rfl | rfl
    exacts [.inl rfl, .inr (changedSign_neg P u)]
  have hpart := same_partition_of_eq_or_neg (hK := hK) hQP h.ne_zero
  have hpart' := same_partition_of_eq_or_neg (hK := hK) hQP' hP'
  have hflipP := isFlip_posVertices (hK := hK) hs.vertex_mem
    (h.ne_zero {u} hs.vertex_mem u (Finset.mem_singleton_self u))
  -- after the change every mixed tetrahedron is linked to one at the vertex
  obtain ⟨a₀, ha₀⟩ := hs.exists_opposite
  obtain ⟨⟨r₀, hr₀, har₀⟩, -⟩ := singleton_mem_linkSimplices.1 ha₀.1
  have hm₀ := (IsInteriorStar.isMixed_iff hr₀ (hR.mem r₀ hr₀)).2 ⟨a₀, har₀, ha₀⟩
  have hlink : ∀ q ∈ T, IsMixed (posVertices K (changedSign Q u) hK) q → ∃ r ∈ R,
      Relation.ReflTransGen (Linked T (posVertices K (changedSign Q u) hK)) q r := fun q hq hm ↦ by
    obtain ⟨r, hr, -, hl⟩ := IsInteriorStar.exists_linked_flip hflipP h4 rfl hconn hr₀ hm₀ hq
      ((isMixed_congr hpart' hq subset_rfl).1 hm)
    exact ⟨r, hr, linked_congr hpart' hl⟩
  have hsplit := hsv.isSplit hK
  have hlink₂ : ∀ q ∈ T, IsMixed (posVertices K P₂ hK) q → ∃ r ∈ R,
      Relation.ReflTransGen (Linked T (posVertices K (changedSign Q u) hK)) q r :=
    fun q hq hm ↦ hlink q hq ((hsplit.isMixed_iff hq subset_rfl).1.2 (.inr hm))
  obtain ⟨r₁, hr₁, hm₁⟩ : ∃ r ∈ R, IsMixed (posVertices K P₁ hK) r := by
    obtain ⟨Y, hY⟩ := hne₁
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨r, hr, hl⟩ := hlink q hq
      ((hsplit.isMixed_iff hq subset_rfl).1.2 (.inl (mem_cells hYq).2.2))
    exact ⟨r, hr, hsplit.linked_left (mem_cells hYq).2.2 hl⟩
  obtain ⟨r₂, hr₂, hm₂⟩ : ∃ r ∈ R, IsMixed (posVertices K P₂ hK) r := by
    obtain ⟨Y, hY⟩ : (levelSurface K P₂ hK).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he] at hχ
      simp [eulerChar, TriangleSurface.edges, TriangleSurface.vertices] at hχ
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    obtain ⟨r, hr, hl⟩ := hlink₂ q hq (mem_cells hYq).2.2
    exact ⟨r, hr, (hsplit.linked_right (mem_cells hYq).2.2 hl).1⟩
  -- the vertex is negative
  have hu : Q u < 0 := by
    have h1 := hsv.eq_of_isMixed_left (mem_starTets.1 hr₁).1.1 subset_rfl hm₁ u (hR.mem r₁ hr₁)
    have h2 := hsv.eq_of_isMixed_right (mem_starTets.1 hr₂).1.1 subset_rfl hm₂ u (hR.mem r₂ hr₂)
    have hpos : 0 < changedSign Q u u := h1.1 ▸ h2.2
    simpa [Ends.changedSign] using hpos
  have hnotMem : u ∉ posVertices K Q hK := fun hm ↦ (mem_posVertices.1 hm).2.not_gt hu
  have hopp : ∀ {a b : E}, _ := fun {a b} ↦ isOpposite_congr (a := a) (b := b) hpart hRT hR.mem
  have hopp' : ∀ {a b : E}, _ := fun {a b} ↦ isOpposite_congr (a := a) (b := b) hpart' hRT hR.mem
  obtain ⟨B, hB2, hB⟩ := hs.exists_classes
  have hss : IsSplitSaddle T R (posVertices K Q hK) (posVertices K (changedSign Q u) hK)
      (posVertices K P₁ hK) (posVertices K P₂ hK) u :=
    { star := hR
      card_eq := h4
      filter_eq := rfl
      flip := isFlip_posVertices hs.vertex_mem hu.ne
      split := hsplit
      notMem := hnotMem
      exists_opposite := ⟨a₀, (hopp (b := a₀)).1.2 ha₀⟩
      connected := fun a b ha hb ↦ Relation.ReflTransGen.mono (fun _ _ ↦ hopp.2.1.2) _ _
        (hs.connected a b ((hopp (b := b)).1.1 ha) ((hopp (b := a)).1.1 hb))
      euler_eq := ((hopp (a := u) (b := u)).2.2).trans hs.euler_eq
      exists_left := ⟨r₁, hr₁, hm₁⟩
      exists_right := ⟨r₂, hr₂, hm₂⟩
      exists_classes := ⟨B, hB2, fun b hb ↦ by
        obtain ⟨c, hc, hco, hbc⟩ := hB b ((hopp' (b := b)).1.1 hb)
        exact ⟨c, hc, (hopp' (b := c)).1.2 hco,
          Relation.ReflTransGen.mono (fun _ _ ↦ hopp'.2.1.2) _ _ hbc⟩⟩ }
  have h10 : ∀ s ∈ K.faces, ∀ w ∈ s, P₁ w ≠ 0 := fun s hs w hw ↦ (hsv.ne_zero' hs hw).1
  obtain ⟨hd₁, hd₂⟩ := hss.isDisc_split
  have hclosed : ∀ t : Finset E, t.card = 3 → IsMixed (posVertices K P₂ hK) t →
      degree T t ≠ 1 := fun t ht hmt hd ↦ by
    obtain ⟨a, ha⟩ := hmt.1
    rw [Finset.mem_inter, mem_posVertices] at ha
    obtain ⟨⟨s, hs', has⟩, ha2⟩ := ha.2
    exact ((h₂.base_sign s hs' a has
      (hK₀.subset_baseSet_of_degree_eq_one h₂.subdivision hK ht hd ha.1)).1 ha2).elim
  -- on the vertex and the base
  have hb0 : ∀ y ∈ baseSet K₀ v ∪ {v}, y ∈ K.space → bary K u y = 0 := by
    rintro y (hy | rfl) hyK
    · obtain ⟨r, hr, hyr⟩ := exists_face_mem_openFace K hyK
      have hsub := (isCellUnion_baseSet.of_isSubdivision h.subdivision).convexHull_subset r hr
        ⟨y, hyr, hy⟩
      exact (bary_spec hr (openFace_subset_convexHull r hyr)).2.1 u
        fun hur ↦ hs.notMem_baseSet (hsub (subset_convexHull ℝ _ hur))
    · exact (bary_spec (singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem)
        (by simp)).2.1 u (by simpa using hs.ne_vertex)
  have hlevP := h.notMem_levelSet hK₀.vertex_mem
  have hQlev : levelSet K Q = levelSet K P := by
    rcases hQP with rfl | rfl
    exacts [rfl, (sides_neg P).2.2]
  refine hsv.exists_bijOn_sides hu (hsv.isPLCell_capped hss hu hpure)
    (hsv.isPLCell_beside hss hpure
      (fun s hs ↦ hK₀.exists_topFace h.subdivision hK hs)
      (hK₀.isSurface_frontier h.subdivision hK _) hχ hclosed hlink₂)
    (isPLCell_starLevel hK h10 hpure hR hd₁)
    (isPLCell_starLevel hK h₂.ne_zero hpure hR hd₂) hcell hp hm
    ((IsConeOnSurface.isClosed_baseSet hK₀.finite).union isClosed_singleton)
    (disjoint_left.2 fun y hy hyW ↦ ?_) (disjoint_left.2 fun y hy hy2 ↦ ?_)
  · obtain ⟨hst, hle, hge⟩ := hyW
    have hyK := closedStar_subset_space hst
    rw [vertexMap_changedSign Q hyK, hb0 y hy hyK, mul_zero, sub_zero] at hge
    have hyl : y ∈ levelSet K P := hQlev ▸ ⟨hyK, le_antisymm hle hge⟩
    exact hy.elim (fun hb ↦ hlevP.2 y hb hyl) fun hv ↦ hlevP.1 (mem_singleton_iff.1 hv ▸ hyl)
  · rcases hy with hy | hy
    · obtain ⟨r, hr, hyr⟩ := exists_face_mem_openFace K hy2.1
      have hsub := (isCellUnion_baseSet.of_isSubdivision h.subdivision).convexHull_subset r hr
        ⟨y, hyr, hy⟩
      have h2 := hy2.2
      rw [vertexMap_eq_sum hr (openFace_subset_convexHull r hyr)] at h2
      exact (Finset.sum_neg (fun w hw ↦ smul_neg_of_pos_of_neg ((bary_pos_iff hr hyr w).2 hw)
        (lt_of_le_of_ne (not_lt.1 fun h' ↦ (h₂.base_sign r hr w hw
          (hsub (subset_convexHull ℝ _ hw))).1 h') (h₂.ne_zero r hr w hw)))
        (K.nonempty_of_mem_faces hr)).not_ge h2
    · obtain rfl := mem_singleton_iff.1 hy
      have hyf := singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
      have h2 := hy2.2
      rw [vertexMap_vertex hyf (Finset.mem_singleton_self _)] at h2
      exact h₂.vertex_neg.not_ge h2

/-- A saddle whose cut off part bounds a ball of one sign leaves the same regions. -/
theorem IsSaddle.sameRegions (hs : IsSaddle K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos)
    (hconn : TriangleSurface.IsConnected (levelSurface K P hK))
    (h₂ : IsSignedSubdivision K₀ K v P₂ False)
    (habs : ∀ s ∈ K.faces, ∀ w ∈ s, |P₂ w| = |changedSign P u w|)
    (h₁ : ∀ s ∈ K.faces, ∀ w ∈ s,
      P₁ w = if 0 < P₂ w then -changedSign P u w else changedSign P u w)
    (hnot : ∀ a b, ({a, b} : Finset E) ∈ K.faces →
      ¬ ((0 < P₁ a ↔ ¬ 0 < P₁ b) ∧ (0 < P₂ a ↔ ¬ 0 < P₂ b)))
    (hsign : ∀ a b, ({a, b} : Finset E) ∈ K.faces → 0 < P₂ a → 0 < P₂ b →
      (0 < changedSign P u a ↔ 0 < changedSign P u b))
    (hne₁ : (levelSurface K P₁ hK).Nonempty)
    (hcell : IsPLCell 2 (nonnegSet K P₂) (levelSet K P₂))
    (hχ : eulerChar (levelSurface K P₂ hK) = 2) :
    IsSignedSubdivision K₀ K v P₁ pos ∧ SameRegions K₀ K v P K P₁ := by
  classical
  have h' := h.changedSign hs.ne_vertex hs.notMem_baseSet
  have hvK : ({v} : Finset E) ∈ K.faces :=
    singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
  have hn₁ : ∀ s ∈ K.faces, ∀ w ∈ s, P₁ w ≠ 0 := fun s hs w hw ↦ by
    rw [h₁ s hs w hw]
    split_ifs <;> simpa using h'.ne_zero s hs w hw
  have hsigned : IsSignedSubdivision K₀ K v P₁ pos :=
    { finite := h.finite
      subdivision := h.subdivision
      ne_zero := hn₁
      vertex_neg := by
        rw [h₁ _ hvK v (Finset.mem_singleton_self v), if_neg h₂.vertex_neg.not_gt]
        exact h'.vertex_neg
      base_sign := fun s hs w hw hwb ↦ by
        rw [h₁ s hs w hw, if_neg fun h2 ↦ (h₂.base_sign s hs w hw hwb).1 h2]
        exact h'.base_sign s hs w hw hwb }
  refine ⟨hsigned, ?_⟩
  obtain ⟨hp, hm⟩ := h.exists_complex hK₀
  obtain ⟨hp₁, hm₁⟩ := hsigned.exists_complex hK₀
  have hvP : vertexMap K P₁ v < 0 := by
    rw [vertexMap_vertex hvK (Finset.mem_singleton_self v)]
    exact hsigned.vertex_neg
  have hvm : v ∈ nonposSet K P₁ := ⟨K.convexHull_subset_space hvK (by simp), hvP.le⟩
  have finish : (∃ g, IsPiecewiseAffineBijOn g (nonposSet K P₁) (nonposSet K P) ∧
      g '' levelSet K P₁ = levelSet K P ∧
        ∀ y ∈ baseSet K₀ v ∪ {v}, y ∈ nonposSet K P₁ → g y = y) →
      (∃ g, IsPiecewiseAffineBijOn g (nonnegSet K P₁) (nonnegSet K P) ∧
        g '' levelSet K P₁ = levelSet K P ∧
          ∀ y ∈ baseSet K₀ v ∪ {v}, y ∈ nonnegSet K P₁ → g y = y) →
      SameRegions K₀ K v P K P₁ := by
    rintro ⟨m, hm, hml, hmv⟩ ⟨k, hk, hkl, hkb⟩
    refine ⟨⟨m, hm, hml, hmv v (.inr rfl) hvm⟩, (nonnegSet K P₁).piecewise k id,
      hk.congr fun x hx ↦ piecewise_eq_of_mem _ _ _ hx, ?_, fun y hy ↦ ?_⟩
    · rw [EqOn.image_eq (f₂ := k) fun x hx ↦ piecewise_eq_of_mem _ _ _
        (show x ∈ nonnegSet K P₁ from ⟨hx.1, hx.2.ge⟩), hkl]
    · by_cases hyn : y ∈ nonnegSet K P₁
      · rw [piecewise_eq_of_mem _ _ _ hyn, hkb y (.inl hy) hyn]
      · rw [piecewise_eq_of_notMem _ _ _ hyn, id]
  obtain ⟨j, hj, -⟩ := id hcell
  have hΩ : IsPreconnected (nonnegSet K P₂) := hj.bijOn.image_eq ▸
    (convex_plBall _).isPreconnected.image j hj.isPiecewiseAffineOn.1
  rcases forall_or_forall_not hK h₂.ne_zero hΩ hsign with hpos | hneg
  · -- the negatives
    have hsv : IsSplitValues K (fun w ↦ -P w) u (fun w ↦ -P₁ w) P₂ := by
      refine ⟨fun s hs w hw ↦ ?_, fun s hs w hw ↦ ?_, fun s hs w hw ↦ ?_, fun a b he hab ↦ ?_,
        fun s hs w hw h2 ↦ ?_⟩ <;> try simp only [changedSign_neg]
      · exact neg_ne_zero.2 (h'.ne_zero s hs w hw)
      · rw [h₁ s hs w hw]
        split_ifs <;> rfl
      · rw [abs_neg, habs s hs w hw]
      · refine hnot a b he ⟨?_, hab.2⟩
        have ha := hn₁ _ he a (Finset.mem_insert_self _ _)
        have hb := hn₁ _ he b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have key : ∀ {x : ℝ}, x ≠ 0 → (0 < -x ↔ ¬ 0 < x) := fun {x} hx ↦
          ⟨fun h ↦ by linarith, fun h ↦ neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hx)⟩
        have := hab.1
        simp only [key ha, key hb] at this
        tauto
      · linarith [hpos s hs w hw h2]
    have hsurf : (levelSurface K (fun w ↦ -P₁ w) hK).Nonempty := by
      obtain ⟨Y, hY⟩ := hne₁
      obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
      obtain ⟨Z, hZ⟩ := Finset.card_pos.1 (show 0 < (cells (posVertices K (fun w ↦ -P₁ w) hK) q).card
        by rcases card_cells ((mem_topFaces hK).1 hq).2 ((isMixed_congr
            (same_partition_of_eq_or_neg (P := P₁) (.inr rfl) hn₁) hq subset_rfl).2
            (mem_cells hYq).2.2) with hc | hc <;> omega)
      exact ⟨Z, mem_frontier.2 ⟨q, hq, hZ⟩⟩
    obtain ⟨⟨k, hk, hkl, hkb⟩, m, hm', hml, hmb⟩ := hs.exists_bijOn_sides hK₀ h hconn
      (.inr rfl) hsv h₂ hsurf hcell hχ (by simpa [sides_neg] using hm)
      (by simpa [sides_neg] using hp₁)
    simp only [sides_neg] at hk hkl hkb hm' hml hmb
    exact finish ⟨k, hk, hkl, hkb⟩ ⟨m, hm', hml, hmb⟩
  · have hsv : IsSplitValues K P u P₁ P₂ := ⟨h'.ne_zero, h₁, habs, hnot, fun s hs w hw h2 ↦
      lt_of_le_of_ne (not_lt.1 (hneg s hs w hw h2)) (h'.ne_zero s hs w hw)⟩
    obtain ⟨hk, hm'⟩ := hs.exists_bijOn_sides hK₀ h hconn (.inl rfl) hsv h₂ hne₁ hcell hχ hp hm₁
    exact finish hm' hk

end Canon.Ends

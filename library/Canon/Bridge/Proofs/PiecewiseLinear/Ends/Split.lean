import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Euler
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Graph
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Potential
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SaddleLevel
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Weight

/-!
# A level in two components

When the mixed tetrahedra of a signed subdivision fall in two classes, each class is cut out by
signs of its own, as cocycles on a subdivided cone are coboundaries.  The two new levels are
connected, their Euler characteristics add up to the old one and their weights are no greater.
One of them avoids the vertex and the base and bounds a part with a single old sign, unless both
separate the vertex from a base of the sign of the vertex.

* `Canon.Ends.IsTwoSided`: two potentials for the two classes.
* `Canon.Ends.exists_split`: the two levels.
-/

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}
  {q q' s : Finset E} {r₁ r₂ : Finset E} {B₁ B₂ : E → Prop}

open Classical in
/-- Values with the old absolute values, positive where the given property holds. -/
noncomputable def signedBy (P : E → ℝ) (B : E → Prop) (w : E) : ℝ :=
  if B w then |P w| else -|P w|

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E] in
/-- The sign is that of the property. -/
theorem signedBy_pos {B : E → Prop} {w : E} (h : P w ≠ 0) : 0 < signedBy P B w ↔ B w := by
  unfold signedBy
  split_ifs with hB <;> simp [hB, h]

omit [LinearOrder E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A difference of truth values with an unchanged first term changes with the second. -/
theorem xor_iff_of_left {p p' q q' : Prop} (h : p ↔ p') :
    ((¬ (p ↔ q)) ↔ ¬ (p' ↔ q')) ↔ (q ↔ q') := by
  by_cases p <;> by_cases q <;> by_cases q' <;> simp_all

omit [LinearOrder E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A difference of truth values with an unchanged second term changes with the first. -/
theorem xor_iff_of_right {p p' q q' : Prop} (h : q ↔ q') :
    ((¬ (p ↔ q)) ↔ ¬ (p' ↔ q')) ↔ (p ↔ p') := by
  by_cases q <;> by_cases p <;> by_cases p' <;> simp_all

/-- Tetrahedra at a mixed face are linked. -/
theorem IsConeOnSurface.linked_of_isMixed [FiniteDimensional ℝ E] (hK₀ : IsConeOnSurface K₀ v)
    (hsub : IsSubdivision K K₀) (hK : K.faces.Finite) {A c : Finset E} (hm : IsMixed A c)
    (hq : q ∈ topFaces hK 3) (hcq : c ⊆ q) (hq' : q' ∈ topFaces hK 3) (hcq' : c ⊆ q') :
    Relation.ReflTransGen (Linked (topFaces hK 3) A) q q' := by
  have h2 : 1 < c.card := by
    obtain ⟨a, ha⟩ := hm.1
    obtain ⟨b, hb⟩ := hm.2
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    exact Finset.one_lt_card.2 ⟨a, ha.1, b, hb.1, fun h ↦ hb.2 (h ▸ ha.2)⟩
  refine Relation.ReflTransGen.mono (fun x y hxy ↦ ?_) _ _
    (hK₀.star_connected hsub hK h2 hq hcq hq' hcq')
  obtain ⟨hx, hy, u, hu, hcu, hux, huy⟩ := hxy
  exact ⟨hx, hy, u, hu, ⟨hm.1.mono (Finset.inter_subset_inter hcu subset_rfl),
    hm.2.mono (Finset.sdiff_subset_sdiff hcu subset_rfl)⟩, hux, huy⟩

omit [LinearOrder E] in
/-- Membership among the positive vertices, for the vertices of a face. -/
theorem mem_posVertices_iff [DecidableEq E] {hK : K.faces.Finite} (hs : s ∈ K.faces) {w : E}
    (hw : w ∈ s) : w ∈ posVertices K P hK ↔ 0 < P w := by
  classical
  simp only [posVertices, Finset.mem_filter, Finset.mem_biUnion, Set.Finite.mem_toFinset, id_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨s, hs, hw⟩, h⟩⟩

/-- A face is mixed when the signs differ on it. -/
theorem isMixed_posVertices_iff {hK : K.faces.Finite} (hs : s ∈ K.faces) :
    IsMixed (posVertices K P hK) s ↔ ∃ a ∈ s, ∃ b ∈ s, ¬ (0 < P a ↔ 0 < P b) := by
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    exact ⟨a, ha.1, b, hb.1, fun h ↦ hb.2 ((mem_posVertices_iff hs hb.1).2
      (h.1 ((mem_posVertices_iff hs ha.1).1 ha.2)))⟩
  · rintro ⟨a, ha, b, hb, h⟩
    wlog hpa : 0 < P a generalizing a b
    · exact this b hb a ha (fun h' ↦ h h'.symm) (by tauto)
    exact ⟨⟨a, Finset.mem_inter.2 ⟨ha, (mem_posVertices_iff hs ha).2 hpa⟩⟩,
      ⟨b, Finset.mem_sdiff.2 ⟨hb, fun hb' ↦ h (iff_of_true hpa
        ((mem_posVertices_iff hs hb).1 hb'))⟩⟩⟩

/-- Two properties of vertices which cut out the two classes of mixed tetrahedra. -/
structure IsTwoSided (K : SimplicialComplex ℝ E) (v : E) (P : E → ℝ) (hK : K.faces.Finite)
    (r₁ r₂ : Finset E) (B₁ B₂ : E → Prop) : Prop where
  mem₁ : r₁ ∈ topFaces hK 3
  mem₂ : r₂ ∈ topFaces hK 3
  mixed₁ : IsMixed (posVertices K P hK) r₁
  mixed₂ : IsMixed (posVertices K P hK) r₂
  all : ∀ q ∈ topFaces hK 3, IsMixed (posVertices K P hK) q →
    Relation.ReflTransGen (Linked (topFaces hK 3) (posVertices K P hK)) q r₁ ∨
      Relation.ReflTransGen (Linked (topFaces hK 3) (posVertices K P hK)) q r₂
  vertex₁ : ¬ B₁ v
  vertex₂ : ¬ B₂ v
  pos_iff : ∀ s ∈ K.faces, ∀ w ∈ s, (0 < P w ↔ ¬ (B₁ w ↔ B₂ w))
  const_or : ∀ q ∈ topFaces hK 3,
    (∀ a ∈ q, ∀ b ∈ q, (B₁ a ↔ B₁ b)) ∨ ∀ a ∈ q, ∀ b ∈ q, (B₂ a ↔ B₂ b)
  const₁ : ∀ q ∈ topFaces hK 3,
    Relation.ReflTransGen (Linked (topFaces hK 3) (posVertices K P hK)) q r₁ →
      ∀ a ∈ q, ∀ b ∈ q, (B₂ a ↔ B₂ b)
  const₂ : ∀ q ∈ topFaces hK 3,
    Relation.ReflTransGen (Linked (topFaces hK 3) (posVertices K P hK)) q r₂ →
      ∀ a ∈ q, ∀ b ∈ q, (B₁ a ↔ B₁ b)

variable [FiniteDimensional ℝ E]

/-- The two potentials exist. -/
theorem exists_twoSided (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
    (hr₁ : r₁ ∈ topFaces h.finite 3) (hr₂ : r₂ ∈ topFaces h.finite 3)
    (hm₁ : IsMixed (posVertices K P h.finite) r₁) (hm₂ : IsMixed (posVertices K P h.finite) r₂)
    (hne : ¬ Relation.ReflTransGen
      (Linked (topFaces h.finite 3) (posVertices K P h.finite)) r₁ r₂)
    (hall : ∀ q ∈ topFaces h.finite 3, IsMixed (posVertices K P h.finite) q →
      Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁ ∨
        Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₂) :
    ∃ B₁ B₂, IsTwoSided K v P h.finite r₁ r₂ B₁ B₂ := by
  classical
  set Q := topFaces h.finite 3
  set A := posVertices K P h.finite
  let C : Finset E → Prop := fun q ↦ Relation.ReflTransGen (Linked Q A) q r₁
  let c : E → E → ZMod 2 := fun a b ↦
    if ∃ q ∈ Q, a ∈ q ∧ b ∈ q ∧ C q ∧ ¬ (0 < P a ↔ 0 < P b) then 1 else 0
  have hcq : ∀ q ∈ Q, ∀ a ∈ q, ∀ b ∈ q,
      c a b = if C q ∧ ¬ (0 < P a ↔ 0 < P b) then 1 else 0 := fun q hq a ha b hb ↦ by
    refine if_congr ⟨?_, fun h' ↦ ⟨q, hq, ha, hb, h'⟩⟩ rfl rfl
    rintro ⟨q', hq', ha', hb', hC, hd⟩
    refine ⟨(hK₀.linked_of_isMixed h.subdivision h.finite (c := {a, b}) ?_ hq
      (by simp [Finset.insert_subset_iff, ha, hb]) hq'
      (by simp [Finset.insert_subset_iff, ha', hb'])).trans hC, hd⟩
    exact (isMixed_posVertices_iff (K.down_closed ((mem_topFaces h.finite).1 hq).1
      (by simp [Finset.insert_subset_iff, ha, hb]) (Finset.insert_nonempty _ _))).2
      ⟨a, by simp, b, by simp, hd⟩
  have hc : IsEdgeCocycle K c := by
    intro s hs x hx y hy z hz
    obtain ⟨q, hq, hsq⟩ := hK₀.exists_topFace h.subdivision h.finite hs
    rw [hcq q hq x (hsq hx) y (hsq hy), hcq q hq y (hsq hy) z (hsq hz),
      hcq q hq x (hsq hx) z (hsq hz)]
    by_cases hC : C q <;> by_cases 0 < P x <;> by_cases 0 < P y <;> by_cases 0 < P z <;>
      simp [*] <;> decide
  obtain ⟨φ, hφv, hφ⟩ := hK₀.exists_potential h.subdivision h.finite hc 0
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hB : ∀ q ∈ Q, ∀ a ∈ q, ∀ b ∈ q,
      ((φ a = 1 ↔ φ b = 1) ↔ ¬ (C q ∧ ¬ (0 < P a ↔ 0 < P b))) := fun q hq a ha b hb ↦ by
    have := (hφ q ((mem_topFaces h.finite).1 hq).1 a ha b hb).symm.trans (hcq q hq a ha b hb)
    rcases h01 (φ a) with h₁ | h₁ <;> rcases h01 (φ b) with h₂ | h₂ <;> rw [h₁, h₂] at this ⊢ <;>
      split_ifs at this with hif <;> first | exact absurd this (by decide) | simp [hif]
  refine ⟨fun a ↦ φ a = 1, fun a ↦ ¬ (0 < P a ↔ φ a = 1),
    ⟨hr₁, hr₂, hm₁, hm₂, hall, by simp [hφv], by simp [hφv, h.vertex_neg.not_gt],
      fun s _ w _ ↦ by tauto, fun q hq ↦ ?_, fun q hq hC a ha b hb ↦ ?_,
      fun q hq hC a ha b hb ↦ ?_⟩⟩
  · by_cases hC : C q
    · refine .inr fun a ha b hb ↦ ?_
      have := hB q hq a ha b hb
      tauto
    · refine .inl fun a ha b hb ↦ ?_
      have := hB q hq a ha b hb
      tauto
  · have := hB q hq a ha b hb
    tauto
  · refine (hB q hq a ha b hb).2 fun hC' ↦ hne ?_
    exact (linked_symm hC'.1).trans hC

namespace IsTwoSided

variable (h : IsSignedSubdivision K₀ K v P pos) (hT : IsTwoSided K v P h.finite r₁ r₂ B₁ B₂)
include hT

omit [FiniteDimensional ℝ E] in
/-- The two classes play the same role. -/
theorem symm : IsTwoSided K v P h.finite r₂ r₁ B₂ B₁ :=
  ⟨hT.mem₂, hT.mem₁, hT.mixed₂, hT.mixed₁, fun q hq hm ↦ (hT.all q hq hm).symm, hT.vertex₂,
    hT.vertex₁, fun s hs w hw ↦ by rw [hT.pos_iff s hs w hw]; exact not_congr iff_comm,
    fun q hq ↦ (hT.const_or q hq).symm, hT.const₂, hT.const₁⟩

omit [FiniteDimensional ℝ E] in
/-- A tetrahedron on which the first property changes is in the first class. -/
theorem linked_of_ne (hq : q ∈ topFaces h.finite 3) {a b : E} (ha : a ∈ q) (hb : b ∈ q)
    (hne : ¬ (B₁ a ↔ B₁ b)) :
    IsMixed (posVertices K P h.finite) q ∧
      Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁ := by
  have hqK := ((mem_topFaces h.finite).1 hq).1
  have h2 := (hT.const_or q hq).resolve_left fun h1 ↦ hne (h1 a ha b hb)
  have hm : IsMixed (posVertices K P h.finite) q := (isMixed_posVertices_iff hqK).2
    ⟨a, ha, b, hb, by
      have := h2 a ha b hb
      rw [hT.pos_iff q hqK a ha, hT.pos_iff q hqK b hb]
      tauto⟩
  exact ⟨hm, (hT.all q hq hm).resolve_right fun h' ↦ hne (hT.const₂ q hq h' a ha b hb)⟩

/-- The new values are signed. -/
theorem signed (hK₀ : IsConeOnSurface K₀ v) {b₀ : E} (hb₀ : {b₀} ∈ K.faces)
    (hb₀B : b₀ ∈ baseSet K₀ v) :
    IsSignedSubdivision K₀ K v (signedBy P B₁) (B₁ b₀) where
  finite := h.finite
  subdivision := h.subdivision
  ne_zero s hs w hw := by
    unfold signedBy
    split_ifs <;> simpa using h.ne_zero s hs w hw
  vertex_neg := by
    simpa [signedBy, hT.vertex₁] using h.vertex_neg.ne
  base_sign s hs w hw hwB := by
    rw [signedBy_pos (h.ne_zero s hs w hw)]
    by_contra hne
    obtain ⟨r, hr, hrB, x, hx, y, hy, hfx, hfy⟩ := exists_face_ne (f := B₁) h.finite
      (isConnected_baseSet hK₀).isPreconnected (isCellUnion_baseSet.of_isSubdivision h.subdivision)
      (K.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)) hwB
      hb₀ hb₀B fun he ↦ hne (iff_of_eq he)
    obtain ⟨q, hq, hrq⟩ := hK₀.exists_topFace h.subdivision h.finite hr
    have hxy : ¬ (B₁ x ↔ B₁ y) := fun h' ↦ hfy ((propext h').symm.trans hfx)
    have hqK := ((mem_topFaces h.finite).1 hq).1
    have h2 := (hT.const_or q hq).resolve_left fun h1 ↦ hxy (h1 x (hrq hx) y (hrq hy))
    have hsame : (0 < P x ↔ 0 < P y) :=
      (h.base_sign r hr x hx (hrB (subset_convexHull ℝ _ hx))).trans
        (h.base_sign r hr y hy (hrB (subset_convexHull ℝ _ hy))).symm
    rw [hT.pos_iff r hr x hx, hT.pos_iff r hr y hy] at hsame
    have := h2 x (hrq hx) y (hrq hy)
    tauto

omit [FiniteDimensional ℝ E] in
/-- Where the second property is constant, a mixed set is mixed for the first. -/
theorem isMixed_of_isMixed (hs : s ∈ K.faces) (hm : IsMixed (posVertices K P h.finite) s)
    (h2 : ∀ a ∈ s, ∀ b ∈ s, (B₂ a ↔ B₂ b)) :
    IsMixed (posVertices K (signedBy P B₁) h.finite) s := by
  obtain ⟨a, ha, b, hb, hab⟩ := (isMixed_posVertices_iff hs).1 hm
  refine (isMixed_posVertices_iff hs).2 ⟨a, ha, b, hb, ?_⟩
  rw [signedBy_pos (h.ne_zero s hs a ha), signedBy_pos (h.ne_zero s hs b hb)]
  rw [hT.pos_iff s hs a ha, hT.pos_iff s hs b hb] at hab
  have := h2 a ha b hb
  tauto

omit [FiniteDimensional ℝ E] in
/-- The first level is connected. -/
theorem isConnected_levelSurface :
    TriangleSurface.IsConnected (levelSurface K (signedBy P B₁) h.finite) := by
  have hr₁K := ((mem_topFaces h.finite).1 hT.mem₁).1
  refine isConnected_frontier_of_linked h.card_eq_four hT.mem₁
    (hT.isMixed_of_isMixed h hr₁K hT.mixed₁ (hT.const₁ r₁ hT.mem₁ .refl)) fun q hq hm ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (isMixed_posVertices_iff ((mem_topFaces h.finite).1 hq).1).1 hm
  rw [signedBy_pos (h.ne_zero q ((mem_topFaces h.finite).1 hq).1 a ha),
    signedBy_pos (h.ne_zero q ((mem_topFaces h.finite).1 hq).1 b hb)] at hab
  obtain ⟨-, hlink⟩ := hT.linked_of_ne h hq ha hb hab
  clear hm ha hb hab
  induction hlink using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hy ih =>
    obtain ⟨hx, hy', t, ht, hmt, htx, hty⟩ := hxy
    have hC := hy.head ⟨hx, hy', t, ht, hmt, htx, hty⟩
    refine Relation.ReflTransGen.head ⟨hx, hy', t, ht, hT.isMixed_of_isMixed h
      (K.down_closed ((mem_topFaces h.finite).1 hx).1 htx (Finset.card_pos.1 (by omega))) hmt
      fun a ha b hb ↦ hT.const₁ x hx hC a (htx ha) b (htx hb), htx, hty⟩ (ih hy')

omit [FiniteDimensional ℝ E] in
/-- The Euler characteristics add up. -/
theorem eulerChar_eq :
    eulerChar (levelSurface K P h.finite) = eulerChar (levelSurface K (signedBy P B₁) h.finite) +
      eulerChar (levelSurface K (signedBy P B₂) h.finite) := by
  simp only [eulerChar_frontier h.card_eq_four, alternatingCount, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hne, q, hq, hsq⟩ := mem_simplices.1 hs
  have hsK := K.down_closed ((mem_topFaces h.finite).1 hq).1 hsq hne
  have hsign : ∀ B : E → Prop, IsMixed (posVertices K (signedBy P B) h.finite) s ↔
      ∃ a ∈ s, ∃ b ∈ s, ¬ (B a ↔ B b) := fun B ↦ by
    rw [isMixed_posVertices_iff hsK]
    refine exists_congr fun a ↦ and_congr_right fun ha ↦ exists_congr fun b ↦
      and_congr_right fun hb ↦ ?_
    rw [signedBy_pos (h.ne_zero s hsK a ha), signedBy_pos (h.ne_zero s hsK b hb)]
  have hP : IsMixed (posVertices K P h.finite) s ↔
      ∃ a ∈ s, ∃ b ∈ s, ¬ ((¬ (B₁ a ↔ B₂ a)) ↔ ¬ (B₁ b ↔ B₂ b)) := by
    rw [isMixed_posVertices_iff hsK]
    refine exists_congr fun a ↦ and_congr_right fun ha ↦ exists_congr fun b ↦
      and_congr_right fun hb ↦ ?_
    rw [hT.pos_iff s hsK a ha, hT.pos_iff s hsK b hb]
  rcases hT.const_or q hq with hc | hc
  · have h1 : ¬ ∃ a ∈ s, ∃ b ∈ s, ¬ (B₁ a ↔ B₁ b) := fun ⟨a, ha, b, hb, hab⟩ ↦
      hab (hc a (hsq ha) b (hsq hb))
    have h2 : IsMixed (posVertices K P h.finite) s ↔ ∃ a ∈ s, ∃ b ∈ s, ¬ (B₂ a ↔ B₂ b) :=
      hP.trans (exists_congr fun a ↦ and_congr_right fun ha ↦ exists_congr fun b ↦
        and_congr_right fun hb ↦ not_congr (xor_iff_of_left (hc a (hsq ha) b (hsq hb))))
    rw [if_neg (mt (hsign B₁).1 h1), zero_add]
    exact if_congr (h2.trans (hsign B₂).symm) rfl rfl
  · have h1 : ¬ ∃ a ∈ s, ∃ b ∈ s, ¬ (B₂ a ↔ B₂ b) := fun ⟨a, ha, b, hb, hab⟩ ↦
      hab (hc a (hsq ha) b (hsq hb))
    have h2 : IsMixed (posVertices K P h.finite) s ↔ ∃ a ∈ s, ∃ b ∈ s, ¬ (B₁ a ↔ B₁ b) :=
      hP.trans (exists_congr fun a ↦ and_congr_right fun ha ↦ exists_congr fun b ↦
        and_congr_right fun hb ↦ not_congr (xor_iff_of_right (hc a (hsq ha) b (hsq hb))))
    rw [if_neg (mt (hsign B₂).1 h1), add_zero]
    exact if_congr (h2.trans (hsign B₁).symm) rfl rfl

/-- The weight is no greater. -/
theorem weight_le (hK₀ : IsConeOnSurface K₀ v) :
    weight K₀ K v (signedBy P B₁) hK₀.finite h.finite ≤ weight K₀ K v P hK₀.finite h.finite := by
  refine weight_le_of_sameSign hK₀.finite h.ne_zero (fun s hs w hw ↦ ?_) fun e he a ha b hb hab ↦ ?_
  · unfold signedBy
    split_ifs <;> simpa using h.ne_zero s hs w hw
  · obtain ⟨q, hq, heq⟩ := hK₀.exists_topFace h.subdivision h.finite he
    rw [signedBy_pos (h.ne_zero e he a ha), signedBy_pos (h.ne_zero e he b hb)]
    rw [hT.pos_iff e he a ha, hT.pos_iff e he b hb] at hab
    rcases hT.const_or q hq with hc | hc
    · exact hc a (heq ha) b (heq hb)
    · exact (xor_iff_of_right (hc a (heq ha) b (heq hb))).1 hab

omit [FiniteDimensional ℝ E] in
/-- The second property is constant on the first class. -/
theorem iff_of_linked (hq : q ∈ topFaces h.finite 3)
    (hl : Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁)
    {a b : E} (ha : a ∈ q) (hb : b ∈ r₁) : B₂ a ↔ B₂ b := by
  induction hl using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl => exact hT.const₁ r₁ hq .refl a ha b hb
  | @head x y hxy hy ih =>
    obtain ⟨hx, hy', t, ht, hmt, htx, hty⟩ := hxy
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
    exact (hT.const₁ x hx (hy.head ⟨hx, hy', t, ht, hmt, htx, hty⟩) a ha z (htx hz)).trans
      (ih hy' (hty hz))

omit [FiniteDimensional ℝ E] in
/-- A tetrahedron of the first class with a vertex off the second side puts the whole class
there. -/
theorem forall_not_of_linked {a : E} (hq : q ∈ topFaces h.finite 3)
    (hl : Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁)
    (ha : a ∈ q) (haB : ¬ B₂ a) :
    ∀ q ∈ topFaces h.finite 3,
      Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁ →
        ∀ w ∈ q, ¬ B₂ w := fun q' hq' hl' w hw hwB ↦ by
  obtain ⟨z, hz⟩ := Finset.card_pos.1
    (show 0 < r₁.card by rw [((mem_topFaces h.finite).1 hT.mem₁).2]; omega)
  exact haB ((hT.iff_of_linked h hq hl ha hz).2 ((hT.iff_of_linked h hq' hl' hw hz).1 hwB))

/-- One of the classes lies off the other side. -/
theorem forall_not_or (hK₀ : IsConeOnSurface K₀ v) :
    (∀ q ∈ topFaces h.finite 3,
      Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁ →
        ∀ w ∈ q, ¬ B₂ w) ∨
    ∀ q ∈ topFaces h.finite 3,
      Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₂ →
        ∀ w ∈ q, ¬ B₁ w := by
  have hr₁K := ((mem_topFaces h.finite).1 hT.mem₁).1
  obtain ⟨a, ha, b, hb, hab⟩ := (isMixed_posVertices_iff hr₁K).1 hT.mixed₁
  rw [hT.pos_iff r₁ hr₁K a ha, hT.pos_iff r₁ hr₁K b hb] at hab
  have hconst := hT.const₁ r₁ hT.mem₁ .refl a ha b hb
  obtain ⟨w, hw, hwB⟩ : ∃ w ∈ r₁, B₁ w := by
    by_cases hBa : B₁ a
    · exact ⟨a, ha, hBa⟩
    · exact ⟨b, hb, by tauto⟩
  have hvK : {v} ∈ K.faces := singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
  have hwK : {w} ∈ K.faces := K.down_closed hr₁K (Finset.singleton_subset_iff.2 hw)
    (Finset.singleton_nonempty w)
  obtain ⟨s, hs, -, x, hx, y, hy, hfx, hfy⟩ := exists_face_ne
    (f := fun a ↦ ¬ B₁ a ∧ ¬ B₂ a) (A := K.space) h.finite
    (h.subdivision.space_eq ▸ hK₀.isPreconnected_space) (isCellUnion_space K)
    hvK (K.convexHull_subset_space hvK (by simp)) hwK (K.convexHull_subset_space hwK (by simp))
    (fun he ↦ ((iff_of_eq he).1 ⟨hT.vertex₁, hT.vertex₂⟩).1 hwB)
  have hx' : ¬ B₁ x ∧ ¬ B₂ x := (iff_of_eq hfx).2 ⟨hT.vertex₁, hT.vertex₂⟩
  have hy' : ¬ (¬ B₁ y ∧ ¬ B₂ y) := fun h' ↦
    hfy (propext (iff_of_true h' ⟨hT.vertex₁, hT.vertex₂⟩))
  obtain ⟨q, hq, hsq⟩ := hK₀.exists_topFace h.subdivision h.finite hs
  by_cases hy1 : B₁ y
  · exact .inl (hT.forall_not_of_linked h hq
      (hT.linked_of_ne h hq (hsq hx) (hsq hy) fun h' ↦ hx'.1 (h'.2 hy1)).2 (hsq hx) hx'.2)
  · exact .inr ((hT.symm h).forall_not_of_linked h hq
      ((hT.symm h).linked_of_ne h hq (hsq hx) (hsq hy) fun h' ↦ hx'.2 (h'.2 (by tauto))).2
      (hsq hx) hx'.1)

/-- When the first property alone holds on the base, the first class lies off the second side. -/
theorem forall_not_of_base (hK₀ : IsConeOnSurface K₀ v) {b₀ : E} (hb₀ : {b₀} ∈ K.faces)
    (h1 : B₁ b₀) (h2 : ¬ B₂ b₀) :
    ∀ q ∈ topFaces h.finite 3,
      Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁ →
        ∀ w ∈ q, ¬ B₂ w := by
  set Q := topFaces h.finite 3
  set A := posVertices K P h.finite
  let R := fun x y ↦ ¬ B₂ x ∧ ¬ B₂ y ∧ ∃ q ∈ Q, x ∈ q ∧ y ∈ q
  -- a mixed set in a tetrahedron of the second class meets both sides
  have hmeet : ∀ q ∈ Q, Relation.ReflTransGen (Linked Q A) q r₂ → ∀ s ⊆ q,
      IsMixed A s → ∃ z ∈ s, ¬ B₂ z := fun q hq hl s hsq hm ↦ by
    have hqK := ((mem_topFaces h.finite).1 hq).1
    have hsne : s.Nonempty := hm.1.mono Finset.inter_subset_left
    obtain ⟨a, ha, b, hb, hab⟩ :=
      (isMixed_posVertices_iff (K.down_closed hqK hsq hsne)).1 hm
    rw [hT.pos_iff q hqK a (hsq ha), hT.pos_iff q hqK b (hsq hb)] at hab
    have := hT.const₂ q hq hl a (hsq ha) b (hsq hb)
    by_cases hBa : B₂ a
    · exact ⟨b, hb, by tauto⟩
    · exact ⟨a, ha, hBa⟩
  obtain ⟨z₀, hz₀, hz₀B⟩ := hmeet r₂ hT.mem₂ .refl r₂ subset_rfl hT.mixed₂
  have hreach : ∀ q, Relation.ReflTransGen (Linked Q A) q r₂ → q ∈ Q → ∀ z ∈ q, ¬ B₂ z →
      Relation.ReflTransGen R z z₀ := by
    intro q hl
    induction hl using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun hq z hz hzB ↦ .single ⟨hzB, hz₀B, r₂, hq, hz, hz₀⟩
    | @head x y hxy hy ih =>
      intro _ z hz hzB
      obtain ⟨hx, hy', t, ht, hmt, htx, hty⟩ := hxy
      obtain ⟨z', hz', hz'B⟩ :=
        hmeet x hx (hy.head ⟨hx, hy', t, ht, hmt, htx, hty⟩) t htx hmt
      exact (ih hy' z' (hty hz') hz'B).head ⟨hzB, hz'B, x, hx, hz, htx hz'⟩
  have hz₀K : {z₀} ∈ K.faces := K.down_closed ((mem_topFaces h.finite).1 hT.mem₂).1
    (Finset.singleton_subset_iff.2 hz₀) (Finset.singleton_nonempty _)
  have hall : ∀ a, {a} ∈ K.faces → ¬ B₂ a → Relation.ReflTransGen R a z₀ := fun a haK haB ↦ by
    by_contra hno
    obtain ⟨s, hs, -, x, hx, y, hy, hfx, hfy⟩ := exists_face_ne
      (f := fun x ↦ ¬ B₂ x ∧ Relation.ReflTransGen R a x) (A := K.space) h.finite
      (h.subdivision.space_eq ▸ hK₀.isPreconnected_space) (isCellUnion_space K)
      haK (K.convexHull_subset_space haK (by simp)) hz₀K
      (K.convexHull_subset_space hz₀K (by simp))
      (fun he ↦ hno ((iff_of_eq he).1 ⟨haB, .refl⟩).2)
    obtain ⟨hxB, hax⟩ := (iff_of_eq hfx).2 ⟨haB, .refl⟩
    obtain ⟨q, hq, hsq⟩ := hK₀.exists_topFace h.subdivision h.finite hs
    by_cases hyB : B₂ y
    · exact hno (hax.trans (hreach q ((hT.symm h).linked_of_ne h hq (hsq hx) (hsq hy)
        fun h' ↦ hxB (h'.2 hyB)).2 hq x (hsq hx) hxB))
    · exact hfy (propext (iff_of_true
        ⟨hyB, hax.tail ⟨hxB, hyB, q, hq, hsq hx, hsq hy⟩⟩ ⟨haB, .refl⟩))
  have hsymm : ∀ {x y}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x :=
    fun {x y} hxy ↦ by
      induction hxy with
      | refl => exact .refl
      | tail _ h' ih =>
        obtain ⟨h₁, h₂, q, hq, hq₁, hq₂⟩ := h'
        exact ih.head ⟨h₂, h₁, q, hq, hq₂, hq₁⟩
  have key : ∀ {y}, Relation.ReflTransGen R v y → B₁ y →
      ∀ q ∈ Q, Relation.ReflTransGen (Linked Q A) q r₁ → ∀ w ∈ q, ¬ B₂ w := by
    intro y hvy
    induction hvy with
    | refl => exact fun hv ↦ absurd hv hT.vertex₁
    | @tail x y _ hxy ih =>
      intro hy
      obtain ⟨hxB, hyB, q, hq, hxq, hyq⟩ := hxy
      by_cases hx : B₁ x
      · exact ih hx
      · exact hT.forall_not_of_linked h hq
          (hT.linked_of_ne h hq hxq hyq fun h' ↦ hx (h'.2 hy)).2 hxq hxB
  exact key ((hall v (singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem) hT.vertex₂).trans
    (hsymm (hall b₀ hb₀ h2))) h1

/-- The second side has one old sign when the first class lies off it. -/
theorem sameSign_of_forall_not (hK₀ : IsConeOnSurface K₀ v)
    (hout : ∀ q ∈ topFaces h.finite 3,
      Relation.ReflTransGen (Linked (topFaces h.finite 3) (posVertices K P h.finite)) q r₁ →
        ∀ w ∈ q, ¬ B₂ w)
    (hs : s ∈ K.faces) {a b : E} (ha : a ∈ s) (hb : b ∈ s) (haB : B₂ a) (hbB : B₂ b) :
    0 < P a ↔ 0 < P b := by
  by_contra hne
  obtain ⟨q, hq, hsq⟩ := hK₀.exists_topFace h.subdivision h.finite hs
  rw [hT.pos_iff s hs a ha, hT.pos_iff s hs b hb] at hne
  exact hout q hq (hT.linked_of_ne h hq (hsq ha) (hsq hb) (by tauto)).2 a (hsq ha) haB

end IsTwoSided

end Canon.Ends

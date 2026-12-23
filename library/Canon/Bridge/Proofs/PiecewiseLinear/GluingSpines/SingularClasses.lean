/-
The classes at the singular faces of a thickened spine are known by what they reach.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassPairs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GraphImage
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularBlocks

/-!
# Classes at singular faces

At a singular edge a class is known by the triangle it avoids, at a vertex with two or four
branch vertices by the arc or branch vertex it avoids, and in either case two triangles on a
singular edge at the vertex are reached by just one class.  So a vertex isomorphism of two
thickened spines gives a bijection of the classes at singular faces that keeps what is reached,
and it respects inclusions.

## Main definitions and results

* `Canon.GluingSpines.IsReachMatch`: classes reaching matched triangles.
* `Canon.GluingSpines.existsUnique_reachMatch`, `IsReachMatch.eq_left`: a bijection.
* `Canon.GluingSpines.IsReachMatch.mono`: it respects inclusions.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E}
  {s t t₁ t₂ e : Finset E} {q : E} {S U U' : Set (Finset E)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K' : SimplicialComplex ℝ F} {c' : Finset F → F} {A' : Set F} {φ : E → F}
  {S' V V' : Set (Finset F)}

/-- The triangle on a link edge. -/
theorem insert_mem_trianglesAt {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) {g : Finset E}
    (hg : g ∈ linkEdges hL q) : insert q g ∈ trianglesAt hL {q} := by
  obtain ⟨hqg, hc, hf⟩ := (mem_linkEdges hL).1 hg
  exact (mem_trianglesAt hL).2
    ⟨⟨hf, by rw [Finset.card_insert_of_notMem hqg, hc]⟩, by simp⟩

/-- The link edge of a triangle. -/
theorem erase_mem_linkEdges_of_mem {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (ht : t ∈ trianglesAt hL s) (hq : q ∈ t) : t.erase q ∈ linkEdges hL q :=
  erase_mem_linkEdges hL ((mem_trianglesAt hL).1 ht).1.1 ((mem_trianglesAt hL).1 ht).1.2 hq

/-- The vertices of a link are vertices. -/
theorem mem_vertexSet_of_branch {L : SimplicialComplex ℝ E} {hL : L.faces.Finite} {x : E}
    (hx : x ∈ branchVertices (linkEdges hL q)) : x ∈ vertexSet L := by
  obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hx).1
  exact linkEdges_subset_vertexSet d hd hxd

variable (hT : IsThickened K c A)
include hT

/-- Two classes at a face reach each of its triangles. -/
theorem ncard_bounds (hs : s ∈ (restrict K A).faces) (ht : t ∈ trianglesAt hT.spine.finite s) :
    {U | IsClassAt K A s U ∧ Bounds U t}.ncard = 2 := by
  classical
  obtain ⟨⟨htL, ht3⟩, hst⟩ := (mem_trianglesAt hT.spine.finite).1 ht
  have hup : ∀ S, IsClassAt K A t S → ∃ U, IsClassAt K A s U ∧ S ⊆ U := fun S hS ↦
    (hS.existsUnique_superset hst).exists
  choose! up hup using hup
  have hinj : InjOn up {S | IsClassAt K A t S} := fun S hS T hT' h ↦
    hT.sides_ne s t hs htL ht3 hst _ S T (hup S hS).1 hS hT' (hup S hS).2 (h ▸ (hup T hT').2)
  rw [← hT.two_sides t htL ht3, ← hinj.ncard_image]
  congr 1
  ext U
  constructor
  · rintro ⟨hU, hb⟩
    obtain ⟨S, hS, hSU⟩ := (bounds_iff_exists_subset hU hst).1 hb
    exact ⟨S, hS, (hS.existsUnique_superset hst).unique (hup S hS) ⟨hU, hSU⟩⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨(hup S hS).1, (bounds_iff_exists_subset (hup S hS).1 hst).2 ⟨S, hS, (hup S hS).2⟩⟩

/-- A class at a singular edge avoids one of its three triangles. -/
theorem exists_avoided (he : IsSingularEdge hT.spine.finite e) (hU : IsClassAt K A e U) :
    ∃ m ∈ trianglesAt hT.spine.finite e,
      ∀ t ∈ trianglesAt hT.spine.finite e, Bounds U t ↔ t ≠ m := by
  classical
  set T := trianglesAt hT.spine.finite e
  have h2 := hT.edge_pair e he.1 he.2.1 U hU
  have hcoe : {t | t ∈ T ∧ Bounds U t} = ↑(T.filter (Bounds U)) := by ext; simp
  rw [hcoe, ncard_coe_finset] at h2
  have hsum := Finset.card_filter_add_card_filter_not (s := T) (Bounds U)
  rw [h2, show T.card = 3 from he.2.2] at hsum
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1
    (show (T.filter fun t ↦ ¬ Bounds U t).card = 1 by omega)
  have hmem : ∀ t, t ∈ T ∧ ¬ Bounds U t ↔ t = m := fun t ↦ by
    rw [← Finset.mem_singleton, ← hm, Finset.mem_filter]
  exact ⟨m, ((hmem m).2 rfl).1, fun t ht ↦
    ⟨fun h h' ↦ ((hmem t).2 h').2 h, fun h ↦ by_contra fun h' ↦ h ((hmem t).1 ⟨ht, h'⟩)⟩⟩

/-- At a singular edge there is just one class avoiding a given triangle. -/
theorem existsUnique_avoiding (he : IsSingularEdge hT.spine.finite e)
    {m : Finset E} (hm : m ∈ trianglesAt hT.spine.finite e) :
    ∃! U, IsClassAt K A e U ∧ ∀ t ∈ trianglesAt hT.spine.finite e, Bounds U t ↔ t ≠ m := by
  classical
  set T := trianglesAt hT.spine.finite e
  have huniq : ∀ U U', IsClassAt K A e U → IsClassAt K A e U' → ∀ m ∈ T,
      (∀ t ∈ T, Bounds U t ↔ t ≠ m) → (∀ t ∈ T, Bounds U' t ↔ t ≠ m) → U = U' := by
    intro U U' hU hU' m hm h h'
    by_contra hne
    obtain ⟨W, W', hWW, hW⟩ := ncard_eq_two.1 (ncard_bounds hT he.1 hm)
    have hW' : IsClassAt K A e W ∧ Bounds W m := hW.ge (.inl rfl)
    obtain ⟨m', hm', hm''⟩ := exists_avoided hT he hW'.1
    obtain ⟨t, ht, htm⟩ := Finset.exists_mem_ne
      (show 1 < (T.erase m').card by rw [Finset.card_erase_of_mem hm', he.2.2]; omega) m
    obtain ⟨htm', ht⟩ := Finset.mem_erase.1 ht
    obtain ⟨X, Y, -, hXY⟩ := ncard_eq_two.1 (ncard_bounds hT he.1 ht)
    have key : ∀ Z, IsClassAt K A e Z → Bounds Z t → Z = X ∨ Z = Y := fun Z hZ hb ↦
      hXY.le (show Z ∈ {U | IsClassAt K A e U ∧ Bounds U t} from ⟨hZ, hb⟩)
    have hWt := (hm'' t ht).2 htm'
    have hUm : ∀ {Z}, (∀ t ∈ T, Bounds Z t ↔ t ≠ m) → W ≠ Z := fun hZ e ↦
      (hZ m hm).1 (e ▸ hW'.2) rfl
    rcases key U hU ((h t ht).2 htm) with rfl | rfl <;>
      rcases key U' hU' ((h' t ht).2 htm) with rfl | rfl <;>
      rcases key W hW'.1 hWt with rfl | rfl <;>
      first
      | exact hne rfl
      | exact hUm h rfl
      | exact hUm h' rfl
  obtain ⟨t, ht, htm⟩ := Finset.exists_mem_ne
    (show 1 < T.card by rw [he.2.2]; omega) m
  obtain ⟨X, Y, hXY, heq⟩ := ncard_eq_two.1 (ncard_bounds hT he.1 ht)
  have hX : IsClassAt K A e X ∧ Bounds X t := heq.ge (.inl rfl)
  have hY : IsClassAt K A e Y ∧ Bounds Y t := heq.ge (.inr rfl)
  obtain ⟨x, hx, hx'⟩ := exists_avoided hT he hX.1
  obtain ⟨y, hy, hy'⟩ := exists_avoided hT he hY.1
  have hxy : x ≠ y := fun h ↦ hXY (huniq X Y hX.1 hY.1 x hx hx' (h ▸ hy'))
  obtain rfl | rfl : m = x ∨ m = y := by
    have hsub : ({x, y} : Finset (Finset E)) ⊆ T.erase t :=
      Finset.insert_subset (Finset.mem_erase.2 ⟨((hx' t ht).1 hX.2).symm, hx⟩)
        (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨((hy' t ht).1 hY.2).symm, hy⟩))
    have := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem ht, he.2.2, Finset.card_pair hxy])
    have hmt : m ∈ T.erase t := Finset.mem_erase.2 ⟨htm.symm, hm⟩
    rw [← this] at hmt
    simpa using hmt
  · exact ⟨X, ⟨hX.1, hx'⟩, fun Z ⟨hZ, hZ'⟩ ↦ huniq Z X hZ hX.1 m hx hZ' hx'⟩
  · exact ⟨Y, ⟨hY.1, hy'⟩, fun Z ⟨hZ, hZ'⟩ ↦ huniq Z Y hZ hY.1 m hy hZ' hy'⟩

/-- The kinds of faces with classes told apart by what they reach. -/
def IsReachFace (s : Finset E) : Prop :=
  (∃ q, s = {q} ∧ {q} ∈ (restrict K A).faces ∧
      (IsSpineLink (linkEdges hT.spine.finite q) 2 ∨ IsSpineLink (linkEdges hT.spine.finite q) 4)) ∨
    IsSingularEdge hT.spine.finite s

/-- A singular face is a branched vertex or a singular edge. -/
theorem isReachFace_of_subset (hfull : IsFullSingular hT.spine.finite)
    (hs : s ∈ (restrict K A).faces) (hsA : ↑s ⊆ singularSet hT.spine.finite) :
    IsReachFace hT s := by
  have h1 := Finset.one_le_card.2 ((restrict K A).nonempty_of_mem_faces hs)
  have h3 := hT.spine.card_le s hs
  rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with h | h | h
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨n, hn⟩ := hT.spine.link q hs
    refine .inl ⟨q, rfl, hs, ?_⟩
    rcases hn.count with rfl | rfl | rfl
    · exact absurd rfl
        ((mem_singularSet_iff_ne_zero hT.spine.finite hs hn).1 (by simpa using hsA))
    · exact .inl hn
    · exact .inr hn
  · exact .inr (isSingularEdge_of_subset hT.spine hfull hs h hsA)
  · exact absurd hsA (not_subset_of_card_three hT.spine hfull hs h)

/-- Classes at a singular face that reach the same triangles are equal. -/
theorem eq_of_same_reach (hs : IsReachFace hT s) (hU : IsClassAt K A s U)
    (hU' : IsClassAt K A s U')
    (h : ∀ t ∈ trianglesAt hT.spine.finite s, Bounds U t ↔ Bounds U' t) : U = U' := by
  rcases hs with ⟨q, rfl, hq, hn | hn⟩ | he
  · obtain ⟨f, hf, hf'⟩ := (hT.vertex_two q hq hn).2 U hU
    refine ((hT.vertex_two q hq hn).1 f hf).unique ⟨hU, hf'⟩ ⟨hU', fun g hg ↦ ?_⟩
    rw [← h _ (insert_mem_trianglesAt _ hg)]
    exact hf' g hg
  · obtain ⟨f, hf, hf'⟩ := (hT.vertex_four q hq hn).2 U hU
    refine ((hT.vertex_four q hq hn).1 f hf).unique ⟨hU, hf'⟩ ⟨hU', fun g hg ↦ ?_⟩
    rw [← h _ (insert_mem_trianglesAt _ hg)]
    exact hf' g hg
  · obtain ⟨m, hm, hm'⟩ := exists_avoided hT he hU
    exact (existsUnique_avoiding hT he hm).unique ⟨hU, hm'⟩
      ⟨hU', fun t ht ↦ (h t ht).symm.trans (hm' t ht)⟩

/-- At a singular vertex two triangles on a singular edge are reached by just one class. -/
theorem eq_of_bounds_two (he : IsSingularEdge hT.spine.finite e) (hqe : q ∈ e)
    (ht₁ : t₁ ∈ trianglesAt hT.spine.finite e) (ht₂ : t₂ ∈ trianglesAt hT.spine.finite e)
    (hne : t₁ ≠ t₂) (hU : IsClassAt K A {q} U) (hU' : IsClassAt K A {q} U')
    (h₁ : Bounds U t₁) (h₂ : Bounds U t₂) (h₁' : Bounds U' t₁) (h₂' : Bounds U' t₂) :
    U = U' := by
  classical
  set hL := hT.spine.finite
  set Γ := linkEdges hL q
  have hq : {q} ∈ (restrict K A).faces :=
    (restrict K A).down_closed he.1 (Finset.singleton_subset_iff.2 hqe)
      (Finset.singleton_nonempty q)
  obtain ⟨n, hn⟩ := hT.spine.link q hq
  have hn0 : n ≠ 0 := (mem_singularSet_iff_ne_zero hL hq hn).1 (he.coe_subset hqe)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1
    (show (e.erase q).card = 1 by rw [Finset.card_erase_of_mem hqe, he.2.1])
  have hey : ({q, y} : Finset E) = e := by rw [← Finset.insert_erase hqe, hy]
  have hyq : y ≠ q := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
  have hyb : y ∈ branchVertices Γ :=
    (mem_branchVertices_iff hT.spine hq).2 ⟨hyq, hey.symm ▸ he⟩
  have hmem : ∀ t ∈ trianglesAt hL e, q ∈ t ∧ t.erase q ∈ Γ.filter (y ∈ ·) := fun t ht ↦ by
    have hsub := ((mem_trianglesAt hL).1 ht).2
    exact ⟨hsub hqe, Finset.mem_filter.2 ⟨erase_mem_linkEdges_of_mem hL ht (hsub hqe),
      Finset.mem_erase.2 ⟨hyq, hsub (hey ▸ by simp)⟩⟩⟩
  obtain ⟨hq₁, hg₁⟩ := hmem t₁ ht₁
  obtain ⟨hq₂, hg₂⟩ := hmem t₂ ht₂
  have hne' : t₁.erase q ≠ t₂.erase q := fun h ↦ hne (by
    rw [← Finset.insert_erase hq₁, h, Finset.insert_erase hq₂])
  obtain ⟨g₃, hg₃⟩ := Finset.card_eq_one.1
    (show (((Γ.filter (y ∈ ·)).erase (t₁.erase q)).erase (t₂.erase q)).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne'.symm, hg₂⟩),
        Finset.card_erase_of_mem hg₁, hn.branch_three y hyb])
  have hthree : ∀ g ∈ Γ.filter (y ∈ ·), g = t₁.erase q ∨ g = t₂.erase q ∨ g = g₃ := by
    intro g hg
    by_contra! h
    exact h.2.2 (Finset.mem_singleton.1 (hg₃ ▸
      Finset.mem_erase.2 ⟨h.2.1, Finset.mem_erase.2 ⟨h.1, hg⟩⟩))
  have hg₃' : g₃ ∈ Γ.filter (y ∈ ·) := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (hg₃ ▸ Finset.mem_singleton_self g₃))
  have hi₁ := (Finset.insert_erase hq₁).symm ▸ h₁
  have hi₂ := (Finset.insert_erase hq₂).symm ▸ h₂
  have hi₁' := (Finset.insert_erase hq₁).symm ▸ h₁'
  have hi₂' := (Finset.insert_erase hq₂).symm ▸ h₂'
  rcases hn.count with rfl | rfl | rfl
  · exact absurd rfl hn0
  · obtain ⟨f, hf, hf'⟩ := (hT.vertex_two q hq hn).2 U hU
    obtain ⟨f', hf₀, hf''⟩ := (hT.vertex_two q hq hn).2 U' hU'
    have hlink : ∀ {f} {W : Set (Finset E)}, f ∈ Γ →
        (∀ g ∈ Γ, Bounds W (insert q g) ↔ ¬ ArcLinked Γ f g) →
        Bounds W (insert q (t₁.erase q)) → Bounds W (insert q (t₂.erase q)) →
        ArcLinked Γ f g₃ := fun {f} {W} hf hW hb₁ hb₂ ↦ by
      obtain ⟨h, ⟨hyh, hfh⟩, -⟩ := hn.existsUnique_edge_at rfl hyb hf
      rcases hthree h (Finset.mem_filter.2 ⟨ArcLinked.mem hfh hf, hyh⟩) with rfl | rfl | rfl
      · exact absurd hfh ((hW _ (Finset.mem_filter.1 hg₁).1).1 hb₁)
      · exact absurd hfh ((hW _ (Finset.mem_filter.1 hg₂).1).1 hb₂)
      · exact hfh
    have hff := (hlink hf₀ hf'' hi₁' hi₂').trans (ArcLinked.symm (hlink hf hf' hi₁ hi₂))
    refine ((hT.vertex_two q hq hn).1 f hf).unique ⟨hU, hf'⟩ ⟨hU', fun g hg ↦ ?_⟩
    rw [hf'' g hg]
    exact not_congr ⟨fun h ↦ (ArcLinked.symm hff).trans h, fun h ↦ hff.trans h⟩
  · obtain ⟨f, hf, hf'⟩ := (hT.vertex_four q hq hn).2 U hU
    obtain ⟨f', hf₀, hf''⟩ := (hT.vertex_four q hq hn).2 U' hU'
    obtain ⟨other, hbij, hother⟩ := hn.arcEnds_at rfl hyb
    have hend : ∀ {f} {W : Set (Finset E)}, f ∈ branchVertices Γ →
        (∀ g ∈ Γ, Bounds W (insert q g) ↔ f ∉ arcEnds Γ g) →
        Bounds W (insert q (t₁.erase q)) → Bounds W (insert q (t₂.erase q)) →
        f = other g₃ := fun {f} {W} hf hW hb₁ hb₂ ↦ by
      have h1 := (hW _ (Finset.mem_filter.1 hg₁).1).1 hb₁
      have h2 := (hW _ (Finset.mem_filter.1 hg₂).1).1 hb₂
      rw [hother _ hg₁] at h1
      rw [hother _ hg₂] at h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1 h2
      obtain ⟨g, hg, hgf⟩ := hbij.surjOn
        (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h1.1, hf⟩))
      rcases hthree g hg with rfl | rfl | rfl
      · exact absurd hgf.symm h1.2
      · exact absurd hgf.symm h2.2
      · exact hgf.symm
    obtain rfl := (hend hf₀ hf'' hi₁' hi₂').trans (hend hf hf' hi₁ hi₂).symm
    exact ((hT.vertex_four q hq hn).1 _ hf).unique ⟨hU, hf'⟩ ⟨hU', hf''⟩

variable (hT' : IsThickened K' c' A') (hφ : IsVertexIso φ (restrict K A) (restrict K' A'))

/-- Classes at a face and at its image that reach matched triangles. -/
def IsReachMatch (φ : E → F) (s : Finset E) (U : Set (Finset E)) (V : Set (Finset F)) : Prop :=
  IsClassAt K A s U ∧ IsClassAt K' A' (s.image φ) V ∧
    ∀ t ∈ trianglesAt hT.spine.finite s, Bounds U t ↔ Bounds V (t.image φ)

include hT' hφ

/-- The link of an image has as many branch vertices. -/
theorem isSpineLink_image {n : ℕ} (hq : {q} ∈ (restrict K A).faces)
    (hn : IsSpineLink (linkEdges hT.spine.finite q) n) :
    IsSpineLink (linkEdges hT'.spine.finite (φ q)) n := by
  obtain ⟨m, hm⟩ := hT'.spine.link (φ q) (by simpa using hφ.image_mem hq)
  convert hm using 1
  rw [← hn.card_branch, ← hm.card_branch, hφ.linkEdges_image (hL := hT.spine.finite) hq,
    branchVertices_image linkEdges_subset_vertexSet hφ.injOn,
    Finset.card_image_of_injOn (hφ.injOn.mono fun x hx ↦ mem_vertexSet_of_branch hx)]

/-- The image of a face with classes told by reach is one. -/
theorem IsReachFace.image (hs : IsReachFace hT s) : IsReachFace hT' (s.image φ) := by
  rcases hs with ⟨q, rfl, hq, hn⟩ | he
  · exact .inl ⟨φ q, Finset.image_singleton φ q, by simpa using hφ.image_mem hq,
      hn.imp (isSpineLink_image hT hT' hφ hq) (isSpineLink_image hT hT' hφ hq)⟩
  · exact .inr ⟨hφ.image_mem he.1, (hφ.card_image he.1).trans he.2.1,
      (hφ.card_trianglesAt_image he.1).trans he.2.2⟩

/-- A class at the face has just one partner. -/
theorem existsUnique_reachMatch (hs : IsReachFace hT s) (hU : IsClassAt K A s U) :
    ∃! V, IsReachMatch (K' := K') (A' := A') hT φ s U V := by
  classical
  have hs' := hs.image hT hT' hφ
  have hsL : s ∈ (restrict K A).faces := by
    rcases hs with ⟨q, rfl, hq, -⟩ | he
    exacts [hq, he.1]
  suffices hex : ∃ V, IsReachMatch (K' := K') (A' := A') hT φ s U V by
    obtain ⟨V, hV⟩ := hex
    refine ⟨V, hV, fun W hW ↦ eq_of_same_reach hT' hs' hW.2.1 hV.2.1 fun t' ht' ↦ ?_⟩
    rw [hφ.trianglesAt_image (hL := hT.spine.finite) hsL, Finset.mem_image] at ht'
    obtain ⟨t, ht, rfl⟩ := ht'
    rw [← hW.2.2 t ht, hV.2.2 t ht]
  have hlinkL : ∀ {q : E}, ∀ t ∈ trianglesAt hT.spine.finite {q},
      q ∈ t ∧ t.erase q ∈ linkEdges hT.spine.finite q := fun {q} t ht ↦ by
    have hqt : q ∈ t := ((mem_trianglesAt _).1 ht).2 (Finset.mem_singleton_self q)
    exact ⟨hqt, erase_mem_linkEdges_of_mem _ ht hqt⟩
  have himg : ∀ {q : E} {t : Finset E}, t ∈ trianglesAt hT.spine.finite {q} →
      t.image φ = insert (φ q) ((t.erase q).image φ) := fun ht ↦ by
    rw [← Finset.image_insert, Finset.insert_erase (hlinkL _ ht).1]
  rcases hs with ⟨q, rfl, hq, hn | hn⟩ | he
  · have hq'L : {φ q} ∈ (restrict K' A').faces := by simpa using hφ.image_mem hq
    have hn' := isSpineLink_image hT hT' hφ hq hn
    obtain ⟨f, hf, hf'⟩ := (hT.vertex_two q hq hn).2 U hU
    have himgΓ := hφ.linkEdges_image (hL := hT.spine.finite) (hL' := hT'.spine.finite) hq
    obtain ⟨V, ⟨hV, hV'⟩, -⟩ := (hT'.vertex_two _ hq'L hn').1 (f.image φ)
      (himgΓ ▸ Finset.mem_image_of_mem _ hf)
    refine ⟨V, hU, by rwa [Finset.image_singleton], fun t ht ↦ ?_⟩
    have hg := (hlinkL t ht).2
    rw [himg ht, hV' _ (himgΓ ▸ Finset.mem_image_of_mem _ hg), himgΓ,
      arcLinked_image_iff linkEdges_subset_vertexSet hφ.injOn hf hg, ← hf' _ hg,
      Finset.insert_erase (hlinkL t ht).1]
  · have hq'L : {φ q} ∈ (restrict K' A').faces := by simpa using hφ.image_mem hq
    have hn' := isSpineLink_image hT hT' hφ hq hn
    obtain ⟨b, hb, hb'⟩ := (hT.vertex_four q hq hn).2 U hU
    have himgΓ := hφ.linkEdges_image (hL := hT.spine.finite) (hL' := hT'.spine.finite) hq
    obtain ⟨V, ⟨hV, hV'⟩, -⟩ := (hT'.vertex_four _ hq'L hn').1 (φ b) (by
      rw [himgΓ, branchVertices_image linkEdges_subset_vertexSet hφ.injOn]
      exact Finset.mem_image_of_mem φ hb)
    refine ⟨V, hU, by rwa [Finset.image_singleton], fun t ht ↦ ?_⟩
    have hg := (hlinkL t ht).2
    rw [himg ht, hV' _ (himgΓ ▸ Finset.mem_image_of_mem _ hg), himgΓ,
      arcEnds_image linkEdges_subset_vertexSet hφ.injOn hg]
    constructor
    · rintro hU₁ ⟨x, hx, hxb⟩
      rw [← Finset.insert_erase (hlinkL t ht).1] at hU₁
      exact (hb' _ hg).1 hU₁
        (hφ.injOn (mem_vertexSet_of_branch hx.1) (mem_vertexSet_of_branch hb) hxb ▸ hx)
    · intro h
      rw [← Finset.insert_erase (hlinkL t ht).1]
      exact (hb' _ hg).2 fun hx ↦ h ⟨b, hx, rfl⟩
  · obtain ⟨m, hm, hm'⟩ := exists_avoided hT he hU
    have he' : IsSingularEdge hT'.spine.finite (s.image φ) :=
      ⟨hφ.image_mem he.1, (hφ.card_image he.1).trans he.2.1,
        (hφ.card_trianglesAt_image he.1).trans he.2.2⟩
    obtain ⟨V, ⟨hV, hV'⟩, -⟩ := existsUnique_avoiding hT' he' (m := m.image φ)
      (hφ.trianglesAt_image (hL := hT.spine.finite) hsL ▸ Finset.mem_image_of_mem _ hm)
    refine ⟨V, hU, hV, fun t ht ↦ ?_⟩
    rw [hm' t ht, hV' _ (hφ.trianglesAt_image (hL := hT.spine.finite) hsL ▸
      Finset.mem_image_of_mem _ ht)]
    exact not_congr ⟨fun h ↦ h ▸ rfl, fun h ↦
      hφ.image_injOn ((mem_trianglesAt _).1 ht).1.1 ((mem_trianglesAt _).1 hm).1.1 h⟩

omit hT' hφ in
/-- A class at the image has at most one partner. -/
theorem IsReachMatch.eq_left (hs : IsReachFace hT s)
    (h : IsReachMatch (K' := K') (A' := A') hT φ s U V)
    (h' : IsReachMatch (K' := K') (A' := A') hT φ s U' V) : U = U' :=
  eq_of_same_reach hT hs h.1 h'.1 fun t ht ↦ (h.2.2 t ht).trans (h'.2.2 t ht).symm

/-- The partners respect inclusions. -/
theorem IsReachMatch.mono (he : IsSingularEdge hT.spine.finite e) (hqe : q ∈ e)
    (h : IsReachMatch (K' := K') (A' := A') hT φ e S S')
    (h' : IsReachMatch (K' := K') (A' := A') hT φ {q} U V) (hSU : S ⊆ U) : S' ⊆ V := by
  classical
  have he' : IsSingularEdge hT'.spine.finite (e.image φ) :=
    ⟨hφ.image_mem he.1, (hφ.card_image he.1).trans he.2.1,
      (hφ.card_trianglesAt_image he.1).trans he.2.2⟩
  obtain ⟨V', ⟨hV', hsub⟩, -⟩ := h.2.1.existsUnique_superset (s := {φ q})
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem φ hqe))
  obtain ⟨m, hm, hm'⟩ := exists_avoided hT he h.1
  obtain ⟨t₁, t₂, hne, hpair⟩ := Finset.card_eq_two.1
    (show ((trianglesAt hT.spine.finite e).erase m).card = 2 by
      rw [Finset.card_erase_of_mem hm, he.2.2])
  have hin : ∀ t ∈ ({t₁, t₂} : Finset (Finset E)), t ∈ trianglesAt hT.spine.finite e ∧
      t.image φ ∈ trianglesAt hT'.spine.finite (e.image φ) ∧
      Bounds V (t.image φ) ∧ Bounds V' (t.image φ) := by
    intro t ht
    rw [← hpair, Finset.mem_erase] at ht
    have hb := (hm' t ht.2).2 ht.1
    have hsubt := ((mem_trianglesAt _).1 ht.2).2
    have hbU : Bounds U t := by
      obtain ⟨σ, hσ, hts⟩ := hb
      exact ⟨σ, hSU hσ, hts⟩
    refine ⟨ht.2, hφ.trianglesAt_image (hL := hT.spine.finite) he.1 ▸
      Finset.mem_image_of_mem _ ht.2, (h'.2.2 t ((mem_trianglesAt _).2
        ⟨((mem_trianglesAt _).1 ht.2).1, Finset.singleton_subset_iff.2 (hsubt hqe)⟩)).1 hbU, ?_⟩
    obtain ⟨σ, hσ, hts⟩ := (h.2.2 t ht.2).1 hb
    exact ⟨σ, hsub hσ, hts⟩
  obtain ⟨ht₁, ht₁', hV₁, hV₁'⟩ := hin t₁ (by simp)
  obtain ⟨ht₂, ht₂', hV₂, hV₂'⟩ := hin t₂ (by simp)
  have hne' : t₁.image φ ≠ t₂.image φ := fun h ↦ hne (hφ.image_injOn
    ((mem_trianglesAt _).1 ht₁).1.1 ((mem_trianglesAt _).1 ht₂).1.1 h)
  rwa [eq_of_bounds_two hT' he' (Finset.mem_image_of_mem φ hqe) ht₁' ht₂' hne'
    (by simpa using h'.2.1) hV' hV₁ hV₂ hV₁' hV₂']

end Canon.GluingSpines

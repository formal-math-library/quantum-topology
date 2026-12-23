import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DiscFlip

/-!
# Saddles of a level

At a vertex where the link part on the other side is connected of Euler characteristic zero and the
part on its own side has at most two classes, a change of sign raises the Euler characteristic of
the level by two and leaves it connected or with exactly two components, each of which reaches the
closed star.

* `Canon.Ends.IsSaddle`: the hypotheses at the vertex.
* `Canon.Ends.IsSaddle.eulerChar_eq`: the Euler characteristic.
* `Canon.Ends.IsSaddle.isConnected_or`: the components.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v u : E} {P : E → ℝ} {pos : Prop} {hK : K.faces.Finite}

/-- A vertex off `v` and the base at which the link part on the other side is connected of Euler
characteristic zero and the part on its side is met by at most two classes. -/
structure IsSaddle (K₀ K : SimplicialComplex ℝ E) (v : E) (P : E → ℝ) (hK : K.faces.Finite)
    (u : E) : Prop where
  vertex_mem : ({u} : Finset E) ∈ K.faces
  ne_vertex : u ≠ v
  notMem_baseSet : u ∉ baseSet K₀ v
  exists_opposite : ∃ a, IsOpposite (starTets hK u) (posVertices K P hK) u a
  exists_own : ∃ b, IsOpposite (starTets hK u) (posVertices K (changedSign P u) hK) u b
  connected : ∀ a b, IsOpposite (starTets hK u) (posVertices K P hK) u a →
    IsOpposite (starTets hK u) (posVertices K P hK) u b →
      Relation.ReflTransGen (OppositeAdj (starTets hK u) (posVertices K P hK) u) a b
  euler_eq : oppositeEuler (starTets hK u) (posVertices K P hK) u = 0
  exists_classes : ∃ B : Finset E, B.card ≤ 2 ∧
    ∀ b, IsOpposite (starTets hK u) (posVertices K (changedSign P u) hK) u b →
      ∃ c ∈ B, IsOpposite (starTets hK u) (posVertices K (changedSign P u) hK) u c ∧
        Relation.ReflTransGen
          (OppositeAdj (starTets hK u) (posVertices K (changedSign P u) hK) u) b c

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Being linked is symmetric. -/
theorem linked_symm {Q : Finset (Finset E)} {A q q' : Finset E}
    (h : Relation.ReflTransGen (Linked Q A) q q') :
    Relation.ReflTransGen (Linked Q A) q' q := by
  induction h with
  | refl => exact .refl
  | tail _ h' ih =>
    obtain ⟨h1, h2, t, ht, hm, ht1, ht2⟩ := h'
    exact Relation.ReflTransGen.head ⟨h2, h1, t, ht, hm, ht2, ht1⟩ ih

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A frontier with linked mixed tetrahedra is connected. -/
theorem isConnected_frontier_of_linked {Q : Finset (Finset E)} {A r : Finset E}
    (h4 : ∀ q ∈ Q, q.card = 4) (hr : r ∈ Q) (hm : IsMixed A r)
    (hall : ∀ q ∈ Q, IsMixed A q → Relation.ReflTransGen (Linked Q A) q r) :
    TriangleSurface.IsConnected (frontier Q A) := by
  obtain ⟨Z, hZ⟩ := Finset.card_pos.1 (show 0 < (cells A r).card by
    rcases card_cells (h4 r hr) hm with h | h <;> omega)
  refine ⟨⟨Z, mem_frontier.2 ⟨r, hr, hZ⟩⟩, fun Y hY Y' hY' ↦ ?_⟩
  have key : ∀ Y ∈ frontier Q A,
      Relation.ReflTransGen (Adj (frontier Q A) fun _ => True) Y Z := fun Y hY ↦ by
    obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    exact reflTransGen_adj_of_linked h4 hq (hall q hq (mem_cells hYq).2.2) hYq hZ
  exact (key Y hY).trans (reflTransGen_adj_symm (key Y' hY'))

variable [FiniteDimensional ℝ E]

/-- The Euler characteristic of the level goes up by two. -/
theorem IsSaddle.eulerChar_eq (hs : IsSaddle K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) :
    eulerChar (levelSurface K (changedSign P u) hK) = eulerChar (levelSurface K P hK) + 2 := by
  obtain ⟨hR, -⟩ := h.isInteriorStar hK₀ hs.vertex_mem hs.ne_vertex hs.notMem_baseSet
  have hflip := isFlip_posVertices (hK := hK) hs.vertex_mem
    (h.ne_zero {u} hs.vertex_mem u (Finset.mem_singleton_self u))
  have h1 := hR.eulerChar_frontier_flip (Q := topFaces hK 3) hflip
    (fun q hq ↦ ((mem_topFaces hK).1 hq).2) rfl
  have h2 := hR.oppositeEuler_add hflip
  rw [hs.euler_eq] at h1 h2
  linarith

/-- The new level is connected, or its tetrahedra fall in two classes with members at the
vertex. -/
theorem IsSaddle.isConnected_or (hs : IsSaddle K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos)
    (hconn : TriangleSurface.IsConnected (levelSurface K P hK)) :
    TriangleSurface.IsConnected (levelSurface K (changedSign P u) hK) ∨
      ∃ r₁ ∈ starTets hK u, ∃ r₂ ∈ starTets hK u,
        IsMixed (posVertices K (changedSign P u) hK) r₁ ∧
        IsMixed (posVertices K (changedSign P u) hK) r₂ ∧
        ¬ Relation.ReflTransGen
          (Linked (topFaces hK 3) (posVertices K (changedSign P u) hK)) r₁ r₂ ∧
        ∀ q ∈ topFaces hK 3, IsMixed (posVertices K (changedSign P u) hK) q →
          Relation.ReflTransGen
              (Linked (topFaces hK 3) (posVertices K (changedSign P u) hK)) q r₁ ∨
            Relation.ReflTransGen
              (Linked (topFaces hK 3) (posVertices K (changedSign P u) hK)) q r₂ := by
  classical
  obtain ⟨hR, -⟩ := h.isInteriorStar hK₀ hs.vertex_mem hs.ne_vertex hs.notMem_baseSet
  have hflip := isFlip_posVertices (hK := hK) hs.vertex_mem
    (h.ne_zero {u} hs.vertex_mem u (Finset.mem_singleton_self u))
  set A' := posVertices K (changedSign P u) hK
  set Q := topFaces hK 3
  have h4 : ∀ q ∈ Q, q.card = 4 := fun q hq ↦ ((mem_topFaces hK).1 hq).2
  obtain ⟨B, hB2, hB⟩ := hs.exists_classes
  set B' := B.filter fun c ↦ IsOpposite (starTets hK u) A' u c
  have hB' : ∀ b, IsOpposite (starTets hK u) A' u b → ∃ c ∈ B',
      Relation.ReflTransGen (OppositeAdj (starTets hK u) A' u) b c := fun b hb ↦
    let ⟨c, hc, hco, hbc⟩ := hB b hb
    ⟨c, Finset.mem_filter.2 ⟨hc, hco⟩, hbc⟩
  -- a tetrahedron at each representative
  have hrep : ∀ c ∈ B', ∃ r ∈ starTets hK u, c ∈ r ∧ IsMixed A' r := fun c hc ↦ by
    have hco := (Finset.mem_filter.1 hc).2
    obtain ⟨⟨r, hr, hcr⟩, -⟩ := singleton_mem_linkSimplices.1 hco.1
    exact ⟨r, hr, hcr,
      (IsInteriorStar.isMixed_iff hr (hR.mem r hr)).2 ⟨c, hcr, hco⟩⟩
  choose r hr hcr hrm using hrep
  have hall : ∀ q ∈ Q, IsMixed A' q → ∃ c, ∃ hc : c ∈ B',
      Relation.ReflTransGen (Linked Q A') q (r c hc) := fun q hq hm ↦ by
    obtain ⟨c, hc, hqc⟩ := hR.exists_linked_opposite_flip hflip h4 rfl hconn
      hs.exists_opposite hB' hq hm
    exact ⟨c, hc, hqc _ (hr c hc) (hcr c hc)⟩
  obtain ⟨b₀, hb₀⟩ := hs.exists_own
  obtain ⟨c₀, hc₀, -⟩ := hB' b₀ hb₀
  by_cases hone : ∀ c, ∀ hc : c ∈ B', Relation.ReflTransGen (Linked Q A') (r c hc) (r c₀ hc₀)
  · exact .inl (isConnected_frontier_of_linked h4 (Finset.mem_filter.1 (hr c₀ hc₀)).1
      (hrm c₀ hc₀) fun q hq hm ↦
        let ⟨c, hc, hqc⟩ := hall q hq hm
        hqc.trans (hone c hc))
  push Not at hone
  obtain ⟨c₁, hc₁, hn⟩ := hone
  have hne : c₁ ≠ c₀ := fun he ↦ hn (by subst he; exact .refl)
  have hBeq : B' = {c₁, c₀} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hc₁, hc₀])
    (by rw [Finset.card_pair hne]; exact (Finset.card_filter_le _ _).trans hB2)).symm
  refine .inr ⟨_, hr c₁ hc₁, _, hr c₀ hc₀, hrm c₁ hc₁, hrm c₀ hc₀, hn, fun q hq hm ↦ ?_⟩
  obtain ⟨c, hc, hqc⟩ := hall q hq hm
  have hc' : c = c₁ ∨ c = c₀ := by simpa [hBeq] using hc
  rcases hc' with rfl | rfl
  exacts [.inl hqc, .inr hqc]

end Canon.Ends

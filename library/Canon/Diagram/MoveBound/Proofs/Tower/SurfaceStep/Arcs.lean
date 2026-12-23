/-
The arc of a letter on a lettered surface and the rims of the cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutMatch

/-!
# The arcs of the letters

The arc of a letter is a path between the two midpoints of that letter on the boundary.  A side of
it is in one component of the cut, so the rim of a component is told by the copies over the
boundary in it.

## Main definitions

* `LowDimensionalTopology.Tower.labelEdges`: the edges of the arc of a letter.

## Main results

* `LowDimensionalTopology.Tower.IsLetteredSurface.exists_arc_ends`: **the arc is a path**.
* `LowDimensionalTopology.Tower.IsLetteredSurface.exists_mem_rim_iff`: **the rim of a component of the cut**.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The edges of the arc of a letter. -/
def labelEdges {α κ : Type*} [DecidableEq α] [DecidableEq κ] (S : Finset (Finset α))
    (M : Finset α) (lab : α → κ) (i : κ) : Finset (Finset α) :=
  (edges S).filter fun e => e ⊆ arcVertices S M ∧ ∀ w ∈ e, lab w = i

variable {α β : Type*} [DecidableEq α] [LinearOrder β] {S : Finset (Finset α)} {M : Finset α}
  {ψ : α → α → FreeGroup (β × β)} {lab : α → β × β} {L : α → β → ZMod 2} {v w : α} {e : Finset α}
  {i : β × β}

/-- The letter is constant on an edge between midpoints. -/
theorem IsLetteredSurface.lab_eq (hA : IsLetteredSurface S M ψ lab L) (he : e ∈ edges S)
    (heM : e ⊆ M) (hv : v ∈ e) (hw : w ∈ e) : lab v = lab w := by
  exact lab_eq_of_curve hA.marked (.single ⟨e, Finset.mem_filter.2 ⟨he, heM⟩, hw, hv⟩)

/-- A point of the arc of a letter is a midpoint of that letter on an arc. -/
theorem mem_arcVertices_of_labelEdges (hv : v ∈ TriangleSurface.vertices (labelEdges S M lab i)) :
    v ∈ arcVertices S M ∧ lab v = i := by
  obtain ⟨e, he, hve⟩ := TriangleSurface.mem_vertices.1 hv
  exact ⟨(Finset.mem_filter.1 he).2.1 hve, (Finset.mem_filter.1 he).2.2 v hve⟩

/-- The edges of the arc at one of its points are the edges between midpoints there. -/
theorem IsLetteredSurface.filter_labelEdges (hA : IsLetteredSurface S M ψ lab L)
    (hv : v ∈ arcVertices S M) :
    (labelEdges S M lab (lab v)).filter (v ∈ ·) = (edges S).filter fun e => v ∈ e ∧ e ⊆ M := by
  ext e
  simp only [labelEdges, Finset.mem_filter]
  refine ⟨fun ⟨⟨he, heA, _⟩, hve⟩ => ⟨he, hve, heA.trans arcVertices_subset⟩,
    fun ⟨he, hve, heM⟩ => ⟨⟨he, subset_arcVertices (Finset.mem_filter.2 ⟨he, heM⟩) hve hv,
      fun w hw => hA.lab_eq he heM hw hve⟩, hve⟩⟩

/-- A point of an arc is joined to a midpoint of its letter on the boundary. -/
theorem IsLetteredSurface.exists_mark_linked (hA : IsLetteredSurface S M ψ lab L)
    (hv : v ∈ arcVertices S M) :
    ∃ b, b ∈ M ∧ b ∈ TriangleSurface.vertices (boundary S) ∧ lab b = lab v ∧
      Relation.ReflTransGen (EdgeLinked (labelEdges S M lab (lab v))) b v := by
  classical
  obtain ⟨-, b, hb, hbb, hlink⟩ := Finset.mem_filter.1 hv
  suffices ∀ q, Relation.ReflTransGen (EdgeLinked (curveEdges S M)) b q →
      q ∈ arcVertices S M ∧ lab b = lab q ∧
        Relation.ReflTransGen (EdgeLinked (labelEdges S M lab (lab b))) b q by
    obtain ⟨-, h, h'⟩ := this v hlink
    exact ⟨b, hb, hbb, h, h ▸ h'⟩
  intro q hq
  induction hq with
  | refl => exact ⟨mem_arcVertices_of_boundary hb hbb, rfl, .refl⟩
  | @tail p q _ hpq ih =>
    obtain ⟨e, he, hp, hq⟩ := hpq
    obtain ⟨he', heM⟩ := Finset.mem_filter.1 he
    have heA := subset_arcVertices he hp ih.1
    exact ⟨heA hq, ih.2.1.trans (hA.lab_eq he' heM hp hq), ih.2.2.tail ⟨e, Finset.mem_filter.2
      ⟨he', heA, fun w hw => (hA.lab_eq he' heM hw hp).trans ih.2.1.symm⟩, hp, hq⟩⟩

/-- **The arc of a letter** is a path between the two midpoints of the letter on the boundary. -/
theorem IsLetteredSurface.exists_arc_ends (hA : IsLetteredSurface S M ψ lab L) {b : α}
    (hbM : b ∈ M) (hb : b ∈ TriangleSurface.vertices (boundary S)) :
    ∃ b', b' ≠ b ∧ b' ∈ M ∧ b' ∈ TriangleSurface.vertices (boundary S) ∧ lab b' = lab b ∧
      (∀ w ∈ M, w ∈ TriangleSurface.vertices (boundary S) → lab w = lab b → w = b ∨ w = b') ∧
      (∀ v, ((labelEdges S M lab (lab b)).filter (v ∈ ·)).card ≤ 2) ∧
      ((labelEdges S M lab (lab b)).filter (b ∈ ·)).card = 1 ∧
      ((labelEdges S M lab (lab b)).filter (b' ∈ ·)).card = 1 ∧
      ∀ v ∈ TriangleSurface.vertices (labelEdges S M lab (lab b)),
        Relation.ReflTransGen (EdgeLinked (labelEdges S M lab (lab b))) b v := by
  classical
  set Z := labelEdges S M lab (lab b) with hZ
  have hcard : ∀ v ∈ arcVertices S M, lab v = lab b →
      (Z.filter (v ∈ ·)).card = if v ∈ TriangleSurface.vertices (boundary S) then 1 else 2 := by
    intro v hv hlab
    rw [hZ, ← hlab, hA.filter_labelEdges hv,
      hA.marked.card_curve_at hA.surface hA.zero (arcVertices_subset hv)]
  have hdeg : ∀ v, (Z.filter (v ∈ ·)).card ≤ 2 := by
    intro v
    rcases Finset.eq_empty_or_nonempty (Z.filter (v ∈ ·)) with h | ⟨e, he⟩
    · simp [h]
    · obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
      obtain ⟨hv, hlab⟩ :=
        mem_arcVertices_of_labelEdges (TriangleSurface.mem_vertices.2 ⟨e, he, hve⟩)
      rw [hcard v hv hlab]
      split_ifs <;> omega
  have hb1 : (Z.filter (b ∈ ·)).card = 1 := by
    rw [hcard b (mem_arcVertices_of_boundary hbM hb) rfl, if_pos hb]
  have h2 : ∀ e ∈ Z, e.card = 2 := fun e he =>
    (TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1).1
  obtain ⟨b', ⟨hne, hb'1, hlink⟩, -⟩ := existsUnique_other_end h2 hdeg hb1
  obtain ⟨hb'A, hb'lab⟩ : b' ∈ arcVertices S M ∧ lab b' = lab b := by
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (Z.filter (b' ∈ ·)).card)
    exact mem_arcVertices_of_labelEdges
      (TriangleSurface.mem_vertices.2 ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩)
  have hb'b : b' ∈ TriangleSurface.vertices (boundary S) := by
    by_contra h
    rw [hcard b' hb'A hb'lab, if_neg h] at hb'1
    omega
  have honly : ∀ w ∈ M, w ∈ TriangleSurface.vertices (boundary S) → lab w = lab b →
      w = b ∨ w = b' := by
    intro w hw hwb hwl
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    have h3 : ({w, b, b'} : Finset α) ⊆
        M.filter fun x => x ∈ TriangleSurface.vertices (boundary S) ∧ lab x = lab b := by
      simp [Finset.insert_subset_iff, hw, hwb, hwl, hbM, hb, arcVertices_subset hb'A, hb'b, hb'lab]
    have := (Finset.card_le_card h3).trans (hA.two (lab b))
    rw [Finset.card_eq_three.2 ⟨w, b, b', h₁, h₂, hne.symm, rfl⟩] at this
    omega
  refine ⟨b', hne, arcVertices_subset hb'A, hb'b, hb'lab, honly, hdeg, hb1, hb'1, fun v hv => ?_⟩
  obtain ⟨hv, hvl⟩ := mem_arcVertices_of_labelEdges hv
  obtain ⟨c, hc, hcb, hcl, hcv⟩ := hA.exists_mark_linked hv
  rw [hvl] at hcl hcv
  rcases honly c hc hcb hcl with rfl | rfl
  exacts [hcv, hlink.trans hcv]

/-- A boundary edge of the cut at a point of a component is one of that component. -/
theorem IsLetteredSurface.mem_boundary_component (hA : IsLetteredSurface S M ψ lab L)
    {u f : Finset (α × Option Bool)} {p : α × Option Bool}
    (hf : f ∈ boundary (cutSurface S M ψ)) (hpf : p ∈ f)
    (hp : p ∈ TriangleSurface.vertices (component (cutSurface S M ψ) u)) :
    f ∈ boundary (component (cutSurface S M ψ) u) := by
  have hsat := (isSurface_cutSurface hA.surface hA.cocycle hA.marked
    hA.zero).isSaturated_component u
  obtain ⟨hc, t, ht, hft⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges hf)
  exact hsat.mem_boundary_iff.2
    ⟨hf, TriangleSurface.mem_edges.2 ⟨hc, t, hsat.2 t ht p (hft hpf) hp, hft⟩⟩

/-- **The rim of a component of the cut**: over the boundary edges whose copies off the midpoints
are in it, and over the arcs of the midpoints on the boundary with a copy in it. -/
theorem IsLetteredSurface.exists_mem_rim_iff (hA : IsLetteredSurface S M ψ lab L)
    {u : Finset (α × Option Bool)} :
    (∃ f ∈ boundary (component (cutSurface S M ψ) u), f.image Prod.fst = e) ↔
      (e ∈ boundary S ∧ ∃ x ∈ e, x ∉ M ∧
        (x, none) ∈ TriangleSurface.vertices (component (cutSurface S M ψ) u)) ∨
      ∃ b ∈ M, b ∈ TriangleSurface.vertices (boundary S) ∧
        (∃ σ, (b, some σ) ∈ TriangleSurface.vertices (component (cutSurface S M ψ) u)) ∧
        e ∈ labelEdges S M lab (lab b) := by
  classical
  have hC := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  have hside : ∀ {b v : α} {σ : Bool}, b ∈ M → b ∈ TriangleSurface.vertices (boundary S) →
      Relation.ReflTransGen (EdgeLinked (labelEdges S M lab (lab b))) b v →
      Relation.ReflTransGen (EdgeLinked (boundary (cutSurface S M ψ))) (b, some σ) (v, some σ) :=
    fun {b v σ} hb hbb h => (reflTransGen_boundary_of_curve hA.surface hA.cocycle hA.marked hA.zero
      (mem_arcVertices_of_boundary hb hbb) (Relation.ReflTransGen.mono (fun p q ⟨f, hf, hp, hq⟩ =>
        ⟨f, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hf).1,
          (Finset.mem_filter.1 hf).2.1.trans arcVertices_subset⟩, hp, hq⟩) _ _ h) σ).2
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hfv : ∀ z ∈ f, z ∈ TriangleSurface.vertices (component (cutSurface S M ψ) u) :=
      fun z hz => vertices_boundary_subset (TriangleSurface.mem_vertices.2 ⟨f, hf, hz⟩)
    obtain ⟨t, -, e, he, -, hor, rfl⟩ := (mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).1
      ((hC.isSaturated_component u).mem_boundary_iff.1 hf).1
    rw [image_fst_cutLift]
    rcases hor with hb | heA
    · obtain ⟨x, hx, hxM⟩ := hA.marked.boundary_old e hb
      refine .inl ⟨hb, x, hx, hxM, ?_⟩
      have := hfv _ (Finset.mem_image_of_mem _ hx)
      rwa [cutLift, if_neg fun h => hxM (arcVertices_subset h)] at this
    · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 he).1]; omega :
        0 < e.card)
      obtain ⟨b, hb, hbb, hlab, hlink⟩ := hA.exists_mark_linked (heA hx)
      rw [← hlab] at hlink
      have hxv := hfv _ (Finset.mem_image_of_mem _ hx)
      rw [cutLift, if_pos (heA hx)] at hxv
      refine .inr ⟨b, hb, hbb, ⟨_, (reflTransGen_boundary_of_isSaturated
        (hC.isSaturated_component u) hxv (reflTransGen_edgeLinked_symm (hside hb hbb hlink))).1⟩,
        Finset.mem_filter.2 ⟨he, heA,
          fun w hw => (hA.lab_eq he (heA.trans arcVertices_subset) hw hx).trans hlab.symm⟩⟩
  · rintro (⟨he, x, hx, hxM, hxu⟩ | ⟨b, hb, hbb, ⟨σ, hσ⟩, he⟩)
    · obtain ⟨t, ht, het⟩ := (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).2
      refine ⟨e.image (cutLift S M ψ t), hA.mem_boundary_component
        ((mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).2
          ⟨t, ht, e, boundary_subset_edges he, het, .inl he, rfl⟩)
        (Finset.mem_image.2 ⟨x, hx, ?_⟩) hxu, image_fst_cutLift e⟩
      rw [cutLift, if_neg fun h => hxM (arcVertices_subset h)]
    · obtain ⟨heS, heA, hlab⟩ := Finset.mem_filter.1 he
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 heS).1]; omega :
        0 < e.card)
      obtain ⟨b', -, -, -, -, -, -, -, -, hlink⟩ := hA.exists_arc_ends hb hbb
      refine ⟨e.image fun w => (w, some σ), hA.mem_boundary_component
        (image_pair_mem_boundary_cutSurface hA.surface hA.cocycle hA.marked hA.zero heS heA σ)
        (Finset.mem_image_of_mem _ hx) (reflTransGen_boundary_of_isSaturated
          (hC.isSaturated_component u) hσ
          (hside hb hbb (hlink x (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)))).1, ?_⟩
      rw [Finset.image_image]
      exact Finset.image_id

omit [LinearOrder β] in
/-- A surface has at most three edges for a triangle. -/
theorem card_edges_le_three_mul (hS : IsSurface S) : (edges S).card ≤ 3 * S.card := by
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun t ht => by
    rw [Finset.card_powersetCard, hS.card_eq t ht]; rfl

end LowDimensionalTopology.Tower

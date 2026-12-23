/-
The components of two matched cuts.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Ends

/-!
# Matched components

Two lettered surfaces with matched boundaries are cut along their arcs, and the components of the
second cut are discs that the classes tell apart.  The ends in one component have one class.  So
the components of the first cut are discs too, their ends are those of the discs, and none has
both sides of an arc.

## Main results

* `LowDimensionalTopology.Tower.IsLetteredSurface.cutClass_eq`: the class of a component.
* `LowDimensionalTopology.Tower.exists_matched_components`: **the match of the components**.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Boundary edges join the vertices of a saturated part along its boundary. -/
theorem reflTransGen_boundary_of_isSaturated {α : Type*} [DecidableEq α]
    {C D : Finset (Finset α)} (hD : IsSaturated C D) {a b : α} (ha : a ∈ vertices D)
    (h : Relation.ReflTransGen (EdgeLinked (boundary C)) a b) :
    b ∈ vertices D ∧ Relation.ReflTransGen (EdgeLinked (boundary D)) a b := by
  induction h with
  | refl => exact ⟨ha, .refl⟩
  | @tail p q _ hpq ih =>
    obtain ⟨e, he, hp, hq⟩ := hpq
    obtain ⟨he2, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    have htD := hD.2 t ht p (het hp) ih.1
    exact ⟨TriangleSurface.mem_vertices.2 ⟨t, htD, het hq⟩, ih.2.tail ⟨e,
      hD.mem_boundary_iff.2 ⟨he, TriangleSurface.mem_edges.2 ⟨he2, t, htD, het⟩⟩, hp, hq⟩⟩

/-- A boundary vertex in a saturated part is on its boundary. -/
theorem mem_vertices_boundary_of_isSaturated {α : Type*} [DecidableEq α]
    {C D : Finset (Finset α)} (hD : IsSaturated C D) {a : α} (ha : a ∈ vertices D)
    (hab : a ∈ vertices (boundary C)) : a ∈ vertices (boundary D) := by
  obtain ⟨e, he, hae⟩ := TriangleSurface.mem_vertices.1 hab
  obtain ⟨he2, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
  exact TriangleSurface.mem_vertices.2 ⟨e, hD.mem_boundary_iff.2
    ⟨he, TriangleSurface.mem_edges.2 ⟨he2, t, hD.2 t ht a (het hae) ha, het⟩⟩, hae⟩

/-- A vertex is a vertex of a component. -/
theorem exists_component_mem_vertices {γ : Type*} [DecidableEq γ] {C : Finset (Finset γ)} {x : γ}
    (hx : x ∈ vertices C) : ∃ u ∈ C, x ∈ vertices (component C u) := by
  obtain ⟨u, hu, hxu⟩ := TriangleSurface.mem_vertices.1 hx
  exact ⟨u, hu, TriangleSurface.mem_vertices.2 ⟨u, mem_component.2 ⟨hu, .refl⟩, hxu⟩⟩

variable {α α' β : Type*} [DecidableEq α] [DecidableEq α'] [LinearOrder β]
  {S : Finset (Finset α)} {W : Finset α} {ψ : α → α → FreeGroup (β × β)} {lab : α → β × β}
  {L : α → β → ZMod 2}

/-- The letter of a midpoint stays along its curve. -/
theorem lab_eq_of_curve (hM : IsMarked S ψ W lab) {a b : α}
    (h : Relation.ReflTransGen (EdgeLinked (curveEdges S W)) a b) : lab b = lab a := by
  induction h with
  | refl => rfl
  | @tail p q _ hpq ih =>
    obtain ⟨e, he, hp, hq⟩ := hpq
    obtain ⟨he, heW⟩ := Finset.mem_filter.1 he
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
    exact ((hM.value t ht p (het hp) (heW hp) q (het hq)).2 (heW hq)).2.trans ih

namespace IsLetteredSurface

variable (hA : IsLetteredSurface S W ψ lab L)
include hA

/-- Both sides of an arc are copies. -/
theorem both_sides {v : α} (hv : v ∈ arcVertices S W) (σ : Bool) :
    (v, some σ) ∈ vertices (boundary (cutSurface S W ψ)) := by
  classical
  obtain ⟨e, he⟩ : ((edges S).filter fun e => v ∈ e ∧ e ⊆ W).Nonempty := Finset.card_pos.1 (by
    rw [hA.marked.card_curve_at hA.surface hA.zero (arcVertices_subset hv)]; split_ifs <;> omega)
  obtain ⟨he, hve, heW⟩ := Finset.mem_filter.1 he
  exact TriangleSurface.mem_vertices.2 ⟨_, image_pair_mem_boundary_cutSurface hA.surface
    hA.cocycle hA.marked hA.zero he
    (subset_arcVertices (Finset.mem_filter.2 ⟨he, heW⟩) hve hv) σ,
    Finset.mem_image_of_mem _ hve⟩

/-- An end has a side exactly over the midpoints. -/
theorem mem_iff_of_isEndLift {z : α × Option Bool} (hz : IsEndLift S W ψ z) :
    z.1 ∈ W ↔ z.2 ≠ none := by
  rw [ne_eq, (hA.isEndLift_iff.1 hz).2, not_not]

/-- An end is on the boundary of the cut. -/
theorem end_mem_boundary {z : α × Option Bool} (hz : IsEndLift S W ψ z) :
    z ∈ vertices (boundary (cutSurface S W ψ)) := by
  obtain ⟨v, o⟩ := z
  obtain ⟨hb, hiff⟩ := And.intro hz.2 (hA.mem_iff_of_isEndLift hz)
  rcases o with _ | σ
  · obtain ⟨e, he, hve⟩ := TriangleSurface.mem_vertices.1 hb
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    refine TriangleSurface.mem_vertices.2 ⟨_,
      (mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).2
        ⟨t, ht, e, boundary_subset_edges he, het, .inl he, rfl⟩,
      Finset.mem_image.2 ⟨v, hve, ?_⟩⟩
    rw [cutLift, if_neg fun h => (hiff.1 (arcVertices_subset h)) rfl]
  · exact hA.both_sides (mem_arcVertices_of_boundary (hiff.2 (by simp)) hb) σ

/-- **The class of a component.** -/
theorem cutClass_eq {u : Finset (α × Option Bool)} (hu : u ∈ cutSurface S W ψ)
    {z₁ z₂ : α × Option Bool} (h₁ : IsEndLift S W ψ z₁) (h₂ : IsEndLift S W ψ z₂)
    (hz₁ : z₁ ∈ vertices (component (cutSurface S W ψ) u))
    (hz₂ : z₂ ∈ vertices (component (cutSurface S W ψ) u)) :
    cutClass L lab z₁ = cutClass L lab z₂ := by
  classical
  have hzero₂ : ∀ e ∈ edges S, (∀ x ∈ e, ∀ y ∈ e, ψ x y = 1) → ∀ i, ∑ x ∈ e, L x i = 0 := by
    intro e he h i
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he).1
    have h' := hA.classes _ he x (by simp) y (by simp)
    rw [h x (by simp) y (by simp), map_one, ofAdd_eq_one] at h'
    rw [Finset.sum_pair hxy]
    exact congrFun h' i
  funext i
  obtain ⟨Φ, hΦ, hΦb⟩ := exists_potential_cutSurface hA.surface hA.cocycle hA.marked hA.zero
    hA.flat (c := fun e => ∑ x ∈ e, L x i)
    (fun t ht => sum_powersetCard_two_sum (fun x => L x i) (hA.surface.card_eq t ht))
    (fun e he h => hzero₂ e he h i)
  have key : ∀ z, IsEndLift S W ψ z → cutClass L lab z i = L z.1 i + Φ z := by
    rintro ⟨v, o⟩ ⟨hz, hb⟩
    simp only [cutClass, Pi.add_apply]
    congr 1
    split_ifs with ho
    · subst ho
      obtain ⟨w, hw, hzw⟩ := TriangleSurface.mem_vertices.1 hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨v', hv, hv'⟩ := Finset.mem_image.1 hzw
      obtain rfl : v' = v := by simpa [cutLift_fst] using congrArg Prod.fst hv'
      have hvW : v' ∈ W := (hA.mem_iff_of_isEndLift ⟨hz, hb⟩).2 (by simp)
      rw [cutLift, if_pos (mem_arcVertices_of_boundary hvW hb)] at hv'
      obtain ⟨x, hx, hxW, hne⟩ : ∃ x ∈ t, x ∉ W ∧ ψ v' x ≠ 1 := by
        simpa [cutSide] using hv'
      have hxv : v' ≠ x := fun e => hxW (e ▸ hvW)
      have he : ({v', x} : Finset α) ∈ edges S := TriangleSurface.mem_edges.2
        ⟨Finset.card_pair hxv, t, ht, by simp [Finset.insert_subset_iff, hv, hx]⟩
      have hcl := hA.classes _ he v' (by simp) x (by simp)
      rw [((hA.marked.value t ht v' hv hvW x hx).1 hxW).resolve_left hne] at hcl
      simp only [letterEnds, FreeGroup.lift_apply_of, EmbeddingLike.apply_eq_iff_eq] at hcl
      rw [(hΦb v' hb (some true)).2 rfl t ht hv hvW x hx hxW hne, Finset.sum_pair hxv]
      exact (congrFun hcl i).symm
    · exact ((hΦb v hb o).1 ho).symm
  rw [key _ h₁, key _ h₂]
  set K := component (cutSurface S W ψ) u
  refine (vertex_induction (isConnected_component hu)
    (P := fun z => L z₁.1 i + Φ z₁ = L z.1 i + Φ z) (fun f hf a ha b hb h => h.trans ?_)
    hz₁ rfl hz₂)
  have hfC := edges_mono (fun w hw => (mem_component.1 hw).1) hf
  have hsum := hΦ f hfC
  obtain ⟨t, -, e, he, -, hfe⟩ := exists_of_mem_edges_cutSurface hfC
  obtain ⟨p, q, hpq, hfpq⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 hfC).1
  have hpq' : p.1 ≠ q.1 := by
    intro h
    have hc : (f.image Prod.fst).card = 2 := by
      rw [hfe, image_fst_cutLift]
      exact (TriangleSurface.mem_edges.1 he).1
    rw [hfpq, Finset.image_insert, Finset.image_singleton, h] at hc
    simp at hc
  simp only [hfpq, Finset.image_insert, Finset.image_singleton, Finset.sum_pair hpq',
    Finset.sum_pair hpq] at hsum
  have hpp : L p.1 i + Φ p = L q.1 i + Φ q := by
    rw [← CharTwo.add_eq_zero, add_add_add_comm, hsum, CharTwo.add_self_eq_zero]
  rw [hfpq] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [rfl, hpp, hpp.symm, rfl]

/-- **Every component has an end.** -/
theorem exists_end_mem {u : Finset (α × Option Bool)} (hu : u ∈ cutSurface S W ψ) :
    (boundary (component (cutSurface S W ψ) u)).Nonempty ∧
      ∃ z, IsEndLift S W ψ z ∧ z ∈ vertices (component (cutSurface S W ψ) u) := by
  classical
  have hcut := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  have hsat := hcut.isSaturated_component u
  set K := component (cutSurface S W ψ) u with hK
  have hne : (boundary K).Nonempty := by
    by_contra hno
    have hedge : ∀ t ∈ S, t.image (cutLift S W ψ t) ∈ K → ∀ e ∈ edges S, e ⊆ t →
        ¬ (e ∈ boundary S ∨ e ⊆ arcVertices S W) := fun t ht htK e he het h =>
      hno ⟨_, hsat.mem_boundary_iff.2
        ⟨(mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).2 ⟨t, ht, e, he, het, h, rfl⟩,
          TriangleSurface.mem_edges.2 ⟨by
            rw [Finset.card_image_of_injective _ cutLift_injective,
              (TriangleSurface.mem_edges.1 he).1], _, htK, Finset.image_subset_image het⟩⟩⟩
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 hu
    have hall : ∀ t ∈ S, t.image (cutLift S W ψ t) ∈ K := by
      intro t ht
      have h := hA.connected.2 t₀ ht₀ t ht
      clear ht
      induction h with
      | refl => exact mem_component.2 ⟨hu, .refl⟩
      | @tail p q _ hpq ih =>
        obtain ⟨hp, hq, e, he, -, hep, heq⟩ := hpq
        have hlift : e.image (cutLift S W ψ p) = e.image (cutLift S W ψ q) :=
          Finset.image_congr fun x hx => cutLift_eq_of_notMem hA.cocycle hA.zero hp hq he hep heq
            (fun harc => hedge p hp ih e he hep (.inr harc)) hx
        refine hsat.mem_of_subset (TriangleSurface.mem_edges.2 ⟨by
          rw [Finset.card_image_of_injective _ cutLift_injective,
            (TriangleSurface.mem_edges.1 he).1], _, ih, Finset.image_subset_image hep⟩)
          (Finset.mem_image_of_mem _ hq) ?_
        rw [hlift]
        exact Finset.image_subset_image heq
    obtain ⟨e, he⟩ := hA.boundary_nonempty
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    exact hedge t ht (hall t ht) e (boundary_subset_edges he) het (.inl he)
  refine ⟨hne, ?_⟩
  obtain ⟨f, hf⟩ := hne
  obtain ⟨hf', hfK⟩ := hsat.mem_boundary_iff.1 hf
  obtain ⟨x, hx⟩ := Finset.card_pos.1
    (by rw [(TriangleSurface.mem_edges.1 hfK).1]; omega : 0 < f.card)
  obtain ⟨z, hz, hlink⟩ := exists_isEndLift_linked hA.surface hA.cocycle hA.marked hA.zero
    (TriangleSurface.mem_vertices.2 ⟨f, hf', hx⟩)
  exact ⟨z, hz, (reflTransGen_boundary_of_isSaturated hsat
    (vertices_boundary_subset (TriangleSurface.mem_vertices.2 ⟨f, hf, hx⟩))
    (reflTransGen_edgeLinked_symm hlink)).1⟩

/-- Two sides of an arc are in different components. -/
theorem injOn_fst_component {u : Finset (α × Option Bool)} (hu : u ∈ cutSurface S W ψ) :
    Set.InjOn Prod.fst
      (vertices (component (cutSurface S W ψ) u) : Set (α × Option Bool)) := by
  classical
  have hcut := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  have hsat := hcut.isSaturated_component u
  set K := component (cutSurface S W ψ) u
  have hform : ∀ z ∈ vertices K, (z.1 ∉ arcVertices S W ∧ z.2 = none) ∨
      (z.1 ∈ arcVertices S W ∧ ∃ σ, z.2 = some σ) := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := TriangleSurface.mem_vertices.1 hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (hsat.1 hw)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hzw
    by_cases hxA : x ∈ arcVertices S W <;> simp [cutLift, hxA]
  rintro ⟨v, o⟩ hz ⟨v', o'⟩ hz' (rfl : v = v')
  rcases hform _ hz with ⟨hv, rfl⟩ | ⟨hv, σ, rfl⟩
  · obtain ⟨-, rfl⟩ := (hform _ hz').resolve_right fun h => hv h.1
    rfl
  obtain ⟨-, σ', rfl⟩ := (hform _ hz').resolve_left fun h => h.1 hv
  by_contra hne
  obtain ⟨hvW, b, hb, hbb, hlink⟩ := Finset.mem_filter.1 hv
  have hbA := mem_arcVertices_of_boundary hb hbb
  have hend : ∀ τ, IsEndLift S W ψ (b, some τ) := fun τ =>
    hA.isEndLift_iff.2 ⟨hbb, by simp [hb]⟩
  have hmem : ∀ τ, (v, some τ) ∈ vertices K → (b, some τ) ∈ vertices K := fun τ hτ =>
    (reflTransGen_boundary_of_isSaturated hsat hτ (reflTransGen_edgeLinked_symm
      (reflTransGen_boundary_of_curve hA.surface hA.cocycle hA.marked hA.zero hbA hlink τ).2)).1
  have h := congrFun (hA.cutClass_eq hu (hend σ) (hend σ') (hmem σ hz) (hmem σ' hz')) (lab b).1
  have hd := hA.distinct b hb hbb
  cases σ <;> cases σ' <;> simp [cutClass, Pi.single_eq_of_ne hd] at h hne

/-- Two midpoints of the boundary with one letter are the ends of an arc. -/
theorem curve_of_lab_eq {a b : α} (ha : a ∈ W) (hab : a ∈ vertices (boundary S)) (hb : b ∈ W)
    (hbb : b ∈ vertices (boundary S)) (hne : a ≠ b) (hlab : lab a = lab b) :
    Relation.ReflTransGen (EdgeLinked (curveEdges S W)) a b := by
  classical
  have hW : ∀ v, (curveEdges S W).filter (v ∈ ·) ≠ ∅ → v ∈ W := fun v hv => by
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hv
    obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
    exact (Finset.mem_filter.1 he).2 hve
  have hcard : ∀ v ∈ W, ((curveEdges S W).filter (v ∈ ·)).card =
      if v ∈ vertices (boundary S) then 1 else 2 := fun v hv => by
    rw [← hA.marked.card_curve_at hA.surface hA.zero hv, curveEdges, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun e _ => and_comm)
  obtain ⟨w, ⟨hwa, hw1, hlink⟩, -⟩ := existsUnique_other_end (Z := curveEdges S W)
    (fun e he => (TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1).1)
    (fun v => by
      by_cases hv : (curveEdges S W).filter (v ∈ ·) = ∅
      · simp [hv]
      · rw [hcard v (hW v hv)]; split_ifs <;> omega)
    (show ((curveEdges S W).filter (a ∈ ·)).card = 1 by rw [hcard a ha, if_pos hab])
  have hwW : w ∈ W := hW w (Finset.card_pos.1 (by omega)).ne_empty
  have hwb : w ∈ vertices (boundary S) := by
    by_contra h
    rw [hcard w hwW, if_neg h] at hw1
    omega
  rcases eq_or_ne w b with rfl | hwb'
  · exact hlink
  have h3 : ({a, b, w} : Finset α) ⊆
      W.filter fun x => x ∈ vertices (boundary S) ∧ lab x = lab a := by
    simp [Finset.insert_subset_iff, ha, hab, hb, hbb, hlab, hwW, hwb,
      (lab_eq_of_curve hA.marked hlink).trans hlab]
  have := (Finset.card_le_card h3).trans (hA.two (lab a))
  rw [Finset.card_eq_three.2 ⟨a, b, w, hne, hwa.symm, hwb'.symm, rfl⟩] at this
  omega

end IsLetteredSurface

variable {S' : Finset (Finset α')} {W' : Finset α'} {ψ' : α' → α' → FreeGroup (β × β)}
  {lab' : α' → β × β} {L' : α' → β → ZMod 2} {h : α → α'}

namespace IsBoundaryMatch

variable (hA : IsLetteredSurface S W ψ lab L) (hB : IsLetteredSurface S' W' ψ' lab' L')
  (hh : IsBoundaryMatch S W ψ lab L S' W' ψ' lab' L' h)
include hA hB hh

/-- Every end is the image of one. -/
theorem exists_isEndLift {z' : α' × Option Bool} (hz : IsEndLift S' W' ψ' z') :
    ∃ z, IsEndLift S W ψ z ∧ (h z.1, z.2) = z' := by
  obtain ⟨v, hv, hvz⟩ := hh.bijOn.surjOn hz.2
  exact ⟨(v, z'.2), (hh.isEndLift_iff hA hB hv).1 (by rwa [hvz]), Prod.ext hvz rfl⟩

omit hB in
/-- The class of an end is kept. -/
theorem cutClass_map {z : α × Option Bool} (hz : IsEndLift S W ψ z) :
    cutClass L' lab' (h z.1, z.2) = cutClass L lab z := by
  obtain ⟨hb, hiff⟩ := And.intro hz.2 (hA.mem_iff_of_isEndLift hz)
  unfold cutClass
  rw [hh.class_eq _ hb]
  split_ifs with ho
  · have ho' : z.2 = some true := ho
    rw [hh.label _ hb (hiff.2 (by simp [ho']))]
  · rfl

/-- The sides at a boundary edge are kept. -/
theorem cutLift_map {x y : α} (he : ({x, y} : Finset α) ∈ boundary S) {t : Finset α} (ht : t ∈ S)
    (het : ({x, y} : Finset α) ⊆ t) {t' : Finset α'} (ht' : t' ∈ S')
    (het' : ({h x, h y} : Finset α') ⊆ t') :
    (h x, (cutLift S W ψ t x).2) = cutLift S' W' ψ' t' (h x) := by
  classical
  have hx : x ∈ vertices (boundary S) := TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩
  have hy : y ∈ vertices (boundary S) := TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩
  by_cases hxW : x ∈ W
  · have hyW : y ∉ W := fun hyW => by
      obtain ⟨a, ha, haW⟩ := hA.marked.boundary_old _ he
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      exact haW (ha.elim (· ▸ hxW) (· ▸ hyW))
    have hxA' := mem_arcVertices_of_boundary ((hh.mark x hx).1 hxW) (hh.bijOn.mapsTo hx)
    have h1 := cutSide_eq hA.cocycle hA.zero ht (het (by simp : x ∈ _)) (het (by simp : y ∈ _))
      hyW
    have h2 := cutSide_eq hB.cocycle hB.zero ht' (het' (by simp : h x ∈ _))
      (het' (by simp : h y ∈ _)) fun hh' => hyW ((hh.mark y hy).2 hh')
    rw [cutLift, if_pos (mem_arcVertices_of_boundary hxW hx), cutLift, if_pos hxA',
      Prod.mk.injEq, Option.some.injEq, Bool.eq_iff_iff, h1, h2, hh.value x y he]
    simp
  · rw [cutLift, if_neg fun h => hxW (arcVertices_subset h), cutLift,
      if_neg fun h' => hxW ((hh.mark x hx).2 (arcVertices_subset h'))]

/-- Ends whose images are ends of one arc on one side are joined along it. -/
theorem linked_of_curve {z z₀ : α × Option Bool} (hz : IsEndLift S W ψ z)
    (hz₀ : IsEndLift S W ψ z₀) (hs : z.2 = z₀.2)
    (hlink : Relation.ReflTransGen (EdgeLinked (curveEdges S' W')) (h z.1) (h z₀.1)) :
    Relation.ReflTransGen (EdgeLinked (boundary (cutSurface S W ψ))) z z₀ := by
  classical
  obtain ⟨hb, hiff⟩ := And.intro hz.2 (hA.mem_iff_of_isEndLift hz)
  obtain ⟨hb₀, hiff₀⟩ := And.intro hz₀.2 (hA.mem_iff_of_isEndLift hz₀)
  by_cases heq : z.1 = z₀.1
  · rw [Prod.ext heq hs]
  obtain ⟨c, ⟨e, he, hze, -⟩, -⟩ :=
    hlink.cases_head.resolve_left fun hh' => heq (hh.bijOn.injOn hb hb₀ hh')
  have hzW : z.1 ∈ W := (hh.mark _ hb).2 ((Finset.mem_filter.1 he).2 hze)
  have hz₀W : z₀.1 ∈ W := hiff₀.2 (hs ▸ hiff.1 hzW)
  have hlab : lab z.1 = lab z₀.1 := by
    rw [← hh.label _ hb hzW, ← hh.label _ hb₀ hz₀W]
    exact (lab_eq_of_curve hB.marked hlink).symm
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 (hiff.1 hzW)
  rw [show z = (z.1, some σ) from Prod.ext rfl hσ,
    show z₀ = (z₀.1, some σ) from Prod.ext rfl (hs.symm.trans hσ)]
  exact (reflTransGen_boundary_of_curve hA.surface hA.cocycle hA.marked hA.zero
    (mem_arcVertices_of_boundary hzW hb) (hA.curve_of_lab_eq hzW hb hz₀W hb₀ heq hlab) σ).2

/-- **Ends over one disc are joined along the boundary.** -/
theorem linked_of_disc {u' : Finset (α' × Option Bool)}
    (hdisc : IsDisc (component (cutSurface S' W' ψ') u')) {z₁ z₂ : α × Option Bool}
    (h₁ : IsEndLift S W ψ z₁) (h₂ : IsEndLift S W ψ z₂)
    (hm₁ : (h z₁.1, z₁.2) ∈ vertices (component (cutSurface S' W' ψ') u'))
    (hm₂ : (h z₂.1, z₂.2) ∈ vertices (component (cutSurface S' W' ψ') u')) :
    Relation.ReflTransGen (EdgeLinked (boundary (cutSurface S W ψ))) z₁ z₂ := by
  classical
  have hcut := isSurface_cutSurface hB.surface hB.cocycle hB.marked hB.zero
  have hsat := hcut.isSaturated_component u'
  set D := component (cutSurface S' W' ψ') u'
  set F : Finset (α' × Option Bool) := (vertices (boundary D)).filter fun x => ∃ z,
    IsEndLift S W ψ z ∧
      Relation.ReflTransGen (EdgeLinked (boundary (cutSurface S W ψ))) z₁ z ∧
      z.2 = x.2 ∧ Relation.ReflTransGen (EdgeLinked (curveEdges S' W')) (h z.1) x.1 with hF
  have hclosed : ∀ f ∈ boundary D, ∀ a ∈ f, ∀ b ∈ f, a ∈ F → b ∈ F := by
    intro f hf a ha b hb haF
    obtain ⟨-, z, hz, hlink, hs, hcurve⟩ := Finset.mem_filter.1 haF
    refine Finset.mem_filter.2 ⟨TriangleSurface.mem_vertices.2 ⟨f, hf, hb⟩, ?_⟩
    obtain ⟨t', ht', e', he', het', hor, rfl⟩ :=
      (mem_boundary_cutSurface hB.cocycle hB.marked hB.zero).1 (hsat.mem_boundary_iff.1 hf).1
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    rw [cutLift_fst] at hcurve
    by_cases harc : e' ⊆ arcVertices S' W'
    · refine ⟨z, hz, hlink, hs.trans ?_, ?_⟩
      · rw [cutLift, if_pos (harc hp), cutLift, if_pos (harc hq),
          cutSide_eq_cutSide hB.cocycle hB.marked hB.zero ht' (het' hp) (het' hq)
            (arcVertices_subset (harc hp)) (arcVertices_subset (harc hq))]
      · rw [cutLift_fst]
        exact hcurve.tail
          ⟨e', Finset.mem_filter.2 ⟨he', harc.trans arcVertices_subset⟩, hp, hq⟩
    rcases eq_or_ne p q with rfl | hpq
    · exact ⟨z, hz, hlink, hs, by rwa [cutLift_fst]⟩
    have hb' : e' ∈ boundary S' := hor.resolve_right harc
    obtain ⟨x, hx, rfl⟩ := hh.bijOn.surjOn (TriangleSurface.mem_vertices.2 ⟨e', hb', hp⟩)
    obtain ⟨y, hy, rfl⟩ := hh.bijOn.surjOn (TriangleSurface.mem_vertices.2 ⟨e', hb', hq⟩)
    have he : ({h x, h y} : Finset α') = e' := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hp, hq])
      (by rw [(TriangleSurface.mem_edges.1 he').1, Finset.card_pair hpq])
    have hxy : ({x, y} : Finset α) ∈ boundary S := (hh.edge x hx y hy).2 (he ▸ hb')
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges hxy)
    have hl := hh.cutLift_map hA hB hxy ht het ht' (he ▸ het')
    have hl' := hh.cutLift_map hA hB (Finset.pair_comm x y ▸ hxy) ht
      (Finset.pair_comm x y ▸ het) ht' (Finset.pair_comm (h x) (h y) ▸ he ▸ het')
    have hedge : EdgeLinked (boundary (cutSurface S W ψ)) (cutLift S W ψ t x)
        (cutLift S W ψ t y) := ⟨_, (mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).2
      ⟨t, ht, _, boundary_subset_edges hxy, het, .inl hxy, rfl⟩,
      Finset.mem_image_of_mem _ (by simp), Finset.mem_image_of_mem _ (by simp)⟩
    have hend : ∀ w ∈ ({x, y} : Finset α), IsEndLift S W ψ (cutLift S W ψ t w) := fun w hw =>
      ⟨TriangleSurface.mem_vertices.2
        ⟨_, Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ (het hw)⟩,
        by rw [cutLift_fst]; exact TriangleSurface.mem_vertices.2 ⟨_, hxy, hw⟩⟩
    refine ⟨cutLift S W ψ t y, hend y (by simp), (hlink.trans ?_).tail hedge,
      congrArg Prod.snd hl', ?_⟩
    · refine hh.linked_of_curve hA hB hz (hend x (by simp)) (hs.trans ?_) ?_
      · exact (congrArg Prod.snd hl).symm
      · rwa [cutLift_fst]
    · rw [cutLift_fst, cutLift_fst]
  have hin : ∀ z, IsEndLift S W ψ z → (h z.1, z.2) ∈ vertices D →
      (h z.1, z.2) ∈ vertices (boundary D) := fun z hz hzD =>
    mem_vertices_boundary_of_isSaturated hsat hzD
      (hB.end_mem_boundary ((hh.isEndLift_iff hA hB hz.2).2 hz))
  have hall := hdisc.eq_vertices_boundary (A := F) (Finset.filter_subset _ _) hclosed
    ⟨_, Finset.mem_filter.2 ⟨hin z₁ h₁ hm₁, z₁, h₁, .refl, rfl, .refl⟩⟩
  have hmem : (h z₂.1, z₂.2) ∈ F := hall ▸ hin z₂ h₂ hm₂
  obtain ⟨-, z, hz, hlink, hs, hcurve⟩ := Finset.mem_filter.1 hmem
  exact hlink.trans (hh.linked_of_curve hA hB hz h₂ hs hcurve)

end IsBoundaryMatch

/-- **The match of the components.**  If the components of the second cut are discs and told
apart by the classes, those of the first are discs with the same ends, and none has both sides
of an arc. -/
theorem exists_matched_components (hA : IsLetteredSurface S W ψ lab L)
    (hB : IsLetteredSurface S' W' ψ' lab' L')
    (hh : IsBoundaryMatch S W ψ lab L S' W' ψ' lab' L' h)
    (hdisc : ∀ u ∈ cutSurface S' W' ψ', IsDisc (component (cutSurface S' W' ψ') u))
    (hsep : ∀ z₁ z₂, IsEndLift S' W' ψ' z₁ → IsEndLift S' W' ψ' z₂ →
      cutClass L' lab' z₁ = cutClass L' lab' z₂ → ∀ u ∈ cutSurface S' W' ψ',
        z₁ ∈ TriangleSurface.vertices (component (cutSurface S' W' ψ') u) →
        z₂ ∈ TriangleSurface.vertices (component (cutSurface S' W' ψ') u)) :
    (∀ z, IsEndLift S W ψ z → IsEndLift S' W' ψ' (h z.1, z.2)) ∧
    (∀ z', IsEndLift S' W' ψ' z' → ∃ z, IsEndLift S W ψ z ∧ (h z.1, z.2) = z') ∧
    (∀ u ∈ cutSurface S W ψ, IsDisc (component (cutSurface S W ψ) u)) ∧
    (∀ u ∈ cutSurface S W ψ, ∃ u' ∈ cutSurface S' W' ψ', ∀ z, IsEndLift S W ψ z →
      (z ∈ TriangleSurface.vertices (component (cutSurface S W ψ) u) ↔
        (h z.1, z.2) ∈ TriangleSurface.vertices (component (cutSurface S' W' ψ') u'))) ∧
    (∀ u' ∈ cutSurface S' W' ψ', ∃ u ∈ cutSurface S W ψ, ∀ z, IsEndLift S W ψ z →
      (z ∈ TriangleSurface.vertices (component (cutSurface S W ψ) u) ↔
        (h z.1, z.2) ∈ TriangleSurface.vertices (component (cutSurface S' W' ψ') u'))) ∧
    ∀ u ∈ cutSurface S W ψ, Set.InjOn Prod.fst
      (TriangleSurface.vertices (component (cutSurface S W ψ) u) : Set (α × Option Bool)) := by
  classical
  have hcut := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  -- the end sets agree at a shared end
  have key : ∀ u ∈ cutSurface S W ψ, ∀ u' ∈ cutSurface S' W' ψ', ∀ z₀, IsEndLift S W ψ z₀ →
      z₀ ∈ vertices (component (cutSurface S W ψ) u) →
      (h z₀.1, z₀.2) ∈ vertices (component (cutSurface S' W' ψ') u') →
      ∀ z, IsEndLift S W ψ z → (z ∈ vertices (component (cutSurface S W ψ) u) ↔
        (h z.1, z.2) ∈ vertices (component (cutSurface S' W' ψ') u')) :=
    fun u hu u' hu' z₀ h₀ hm hm' z hz =>
      ⟨fun hzu => hsep _ _ ((hh.isEndLift_iff hA hB h₀.2).2 h₀) ((hh.isEndLift_iff hA hB hz.2).2 hz)
          (by rw [hh.cutClass_map hA h₀, hh.cutClass_map hA hz]
              exact hA.cutClass_eq hu h₀ hz hm hzu) u' hu' hm',
        fun hzu => (reflTransGen_boundary_of_isSaturated (hcut.isSaturated_component u) hm
          (hh.linked_of_disc hA hB (hdisc u' hu') h₀ hz hm' hzu)).1⟩
  have hfwd : ∀ u ∈ cutSurface S W ψ, ∃ u' ∈ cutSurface S' W' ψ', ∀ z, IsEndLift S W ψ z →
      (z ∈ vertices (component (cutSurface S W ψ) u) ↔
        (h z.1, z.2) ∈ vertices (component (cutSurface S' W' ψ') u')) := fun u hu => by
    obtain ⟨-, z₀, h₀, hm⟩ := hA.exists_end_mem hu
    obtain ⟨u', hu', hm'⟩ := exists_component_mem_vertices ((hh.isEndLift_iff hA hB h₀.2).2 h₀).1
    exact ⟨u', hu', key u hu u' hu' z₀ h₀ hm hm'⟩
  refine ⟨fun z hz => (hh.isEndLift_iff hA hB hz.2).2 hz,
    fun z' hz' => hh.exists_isEndLift hA hB hz',
    fun u hu => ?_, hfwd, fun u' hu' => ?_, fun u hu => hA.injOn_fst_component hu⟩
  · obtain ⟨u', hu', hiff⟩ := hfwd u hu
    have hsat := hcut.isSaturated_component u
    have hend : ∀ x ∈ vertices (boundary (component (cutSurface S W ψ) u)),
        ∃ z, IsEndLift S W ψ z ∧ z ∈ vertices (component (cutSurface S W ψ) u) ∧
          Relation.ReflTransGen (EdgeLinked (boundary (component (cutSurface S W ψ) u))) z x := by
      intro x hx
      obtain ⟨f, hf, hxf⟩ := TriangleSurface.mem_vertices.1 hx
      obtain ⟨z, hz, hlink⟩ := exists_isEndLift_linked hA.surface hA.cocycle hA.marked hA.zero
        (TriangleSurface.mem_vertices.2 ⟨f, (hsat.mem_boundary_iff.1 hf).1, hxf⟩)
      obtain ⟨hzu, hl⟩ := reflTransGen_boundary_of_isSaturated hsat (vertices_boundary_subset hx)
        (reflTransGen_edgeLinked_symm hlink)
      exact ⟨z, hz, hzu, reflTransGen_edgeLinked_symm hl⟩
    refine isDisc_component_cutSurface hA.surface hA.cocycle hA.marked hA.zero hA.flat hu
      (hA.exists_end_mem hu).1 fun x hx y hy => ?_
    obtain ⟨z₁, h₁, hm₁, hl₁⟩ := hend x hx
    obtain ⟨z₂, h₂, hm₂, hl₂⟩ := hend y hy
    exact ((reflTransGen_edgeLinked_symm hl₁).trans (reflTransGen_boundary_of_isSaturated hsat hm₁
      (hh.linked_of_disc hA hB (hdisc u' hu') h₁ h₂ ((hiff z₁ h₁).1 hm₁)
        ((hiff z₂ h₂).1 hm₂))).2).trans hl₂
  · obtain ⟨-, z', hz', hm'⟩ := hB.exists_end_mem hu'
    obtain ⟨z₀, h₀, rfl⟩ := hh.exists_isEndLift hA hB hz'
    obtain ⟨u, hu, hm⟩ := exists_component_mem_vertices h₀.1
    exact ⟨u, hu, key u hu u' hu' z₀ h₀ hm hm'⟩

end LowDimensionalTopology.Tower

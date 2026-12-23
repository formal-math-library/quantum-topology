/-
A surface cut open along the curves that reach its boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Midpoints
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryDegree
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Sides

/-!
# Cutting along the arcs

The curves of the letters that reach the boundary are arcs.  The surface is cut open along them:
each midpoint on an arc gets a copy for either side.  The result is a surface; its boundary edges
are those of the boundary and two copies of every edge of an arc; its Euler characteristic is
larger by the number of arcs, half the number of their ends.

## Main definitions

* `LowDimensionalTopology.Tower.curveEdges`, `LowDimensionalTopology.Tower.arcVertices`,
  `LowDimensionalTopology.Tower.cutLift`, `LowDimensionalTopology.Tower.cutSurface`.

## Main results

* `LowDimensionalTopology.Tower.isSurface_cutSurface`: **the cut is a surface**.
* `LowDimensionalTopology.Tower.mem_boundary_cutSurface`: its boundary.
* `LowDimensionalTopology.Tower.two_mul_eulerChar_cutSurface`: its Euler characteristic.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α κ : Type*} [DecidableEq α]

/-- The edges between midpoints. -/
def curveEdges (S : Finset (Finset α)) (W : Finset α) : Finset (Finset α) :=
  (edges S).filter (· ⊆ W)

open scoped Classical in
/-- The midpoints linked to one on the boundary. -/
def arcVertices (S : Finset (Finset α)) (W : Finset α) : Finset α :=
  W.filter fun w => ∃ b ∈ W, b ∈ vertices (boundary S) ∧
    Relation.ReflTransGen (EdgeLinked (curveEdges S W)) b w

open scoped Classical in
/-- The side of a triangle at a midpoint: whether it is at the head of the letter. -/
def cutSide (W : Finset α) (ψ : α → α → FreeGroup κ) (t : Finset α) (w : α) : Bool :=
  decide (∃ x ∈ t, x ∉ W ∧ ψ w x ≠ 1)

/-- A corner of a triangle in the cut surface. -/
def cutLift (S : Finset (Finset α)) (W : Finset α) (ψ : α → α → FreeGroup κ) (t : Finset α)
    (v : α) : α × Option Bool :=
  if v ∈ arcVertices S W then (v, some (cutSide W ψ t v)) else (v, none)

/-- **The surface cut along the arcs.** -/
def cutSurface (S : Finset (Finset α)) (W : Finset α) (ψ : α → α → FreeGroup κ) :
    Finset (Finset (α × Option Bool)) :=
  S.image fun t => t.image (cutLift S W ψ t)

variable {S : Finset (Finset α)} {W : Finset α} {ψ : α → α → FreeGroup κ} {lab : α → κ}
  {s t : Finset α} {e : Finset α} {v w x : α}

/-- A corner is over its vertex. -/
theorem cutLift_fst : (cutLift S W ψ t v).1 = v := by
  rw [cutLift]; split_ifs <;> rfl

/-- The corners of a triangle are over it. -/
theorem image_fst_cutLift (u : Finset α) : (u.image (cutLift S W ψ t)).image Prod.fst = u := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun x _ => cutLift_fst).trans Finset.image_id

/-- The cut keeps the corners apart. -/
theorem cutLift_injective : Function.Injective (cutLift S W ψ t) := fun a b h => by
  rw [← cutLift_fst (S := S) (W := W) (ψ := ψ) (t := t) (v := a), h, cutLift_fst]

/-- An arc is in the midpoints. -/
theorem arcVertices_subset : arcVertices S W ⊆ W := by
  classical
  exact Finset.filter_subset _ _

/-- An edge between midpoints with one end on an arc is on it. -/
theorem subset_arcVertices (he : e ∈ curveEdges S W) (hv : v ∈ e) (hva : v ∈ arcVertices S W) :
    e ⊆ arcVertices S W := fun x hx => by
  classical
  obtain ⟨-, b, hb, hbb, hbv⟩ := Finset.mem_filter.1 hva
  exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).2 hx, b, hb, hbb, hbv.tail ⟨e, he, hv, hx⟩⟩

variable [DecidableEq κ] (hS : IsSurface S) (hψ : IsCocycle S ψ) (hM : IsMarked S ψ W lab)
  (hzero : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, x ∉ W → y ∉ W → ψ x y = 1)

omit [DecidableEq κ] in
include hψ hzero in
/-- The values at a midpoint agree on the old corners of a triangle. -/
theorem value_eq_of_mem (ht : t ∈ S) (hw : w ∈ t) {x y : α} (hx : x ∈ t) (hy : y ∈ t)
    (hxW : x ∉ W) (hyW : y ∉ W) : ψ w x = ψ w y := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [← hψ.mul t ht w hw x hx y hy, hzero {x, y} (TriangleSurface.mem_edges.2
      ⟨Finset.card_pair hxy, t, ht, by simp [Finset.insert_subset_iff, hx, hy]⟩) x (by simp) y
      (by simp) hxW hyW, mul_one]

omit [DecidableEq κ] in
include hψ hzero in
/-- The side is read at any old corner. -/
theorem cutSide_eq (ht : t ∈ S) (hw : w ∈ t) (hx : x ∈ t) (hxW : x ∉ W) :
    (cutSide W ψ t w = true ↔ ψ w x ≠ 1) := by
  classical
  simp only [cutSide, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, hyW, h⟩ => value_eq_of_mem hψ hzero ht hw hx hy hxW hyW ▸ h,
    fun h => ⟨x, hx, hxW, h⟩⟩

include hψ hM hzero in
/-- Two midpoints of one triangle are on one side. -/
theorem cutSide_eq_cutSide (ht : t ∈ S) (hv : v ∈ t) (hw : w ∈ t) (hvW : v ∈ W) (hwW : w ∈ W) :
    cutSide W ψ t v = cutSide W ψ t w := by
  obtain ⟨x, hx, hxW⟩ := hM.exists_old t ht
  have h : ψ v x = ψ w x := by
    rw [← hψ.mul t ht v hv w hw x hx, ((hM.value t ht v hv hvW w hw).2 hwW).1, one_mul]
  rw [Bool.eq_iff_iff, cutSide_eq hψ hzero ht hv hx hxW,
    cutSide_eq hψ hzero ht hw hx hxW, h]

omit [DecidableEq κ] in
include hψ hzero in
/-- Across an edge off the arcs the corners agree. -/
theorem cutLift_eq_of_notMem (hs : s ∈ S) (ht : t ∈ S) (he : e ∈ edges S) (hes : e ⊆ s)
    (het : e ⊆ t) (harc : ¬ e ⊆ arcVertices S W) (hv : v ∈ e) :
    cutLift S W ψ s v = cutLift S W ψ t v := by
  classical
  by_cases hva : v ∈ arcVertices S W
  swap
  · simp [cutLift, hva]
  obtain ⟨x, hx, hxa⟩ := Finset.not_subset.1 harc
  have hxW : x ∉ W := fun hxW => hxa (subset_arcVertices (Finset.mem_filter.2 ⟨he, fun z hz => by
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hv hx
    have := arcVertices_subset hva
    have hne : v ≠ x := fun e => hxa (e ▸ hva)
    grind⟩) hv hva hx)
  simp only [cutLift, hva, if_true, Prod.mk.injEq, Option.some.injEq, true_and]
  rw [Bool.eq_iff_iff, cutSide_eq hψ hzero hs (hes hv) (hes hx) hxW,
    cutSide_eq hψ hzero ht (het hv) (het hx) hxW]

include hψ hM hzero in
/-- The two triangles at an edge of an arc are on different sides. -/
theorem cutSide_ne (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (he : e ∈ edges S) (hes : e ⊆ s)
    (het : e ⊆ t) (heW : e ⊆ W) (hw : w ∈ e) :
    cutSide W ψ s w ≠ cutSide W ψ t w := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he).1
  obtain ⟨x, hx, hxW⟩ := hM.exists_old s hs
  obtain ⟨y, hy, hyW⟩ := hM.exists_old t ht
  have haW : a ∈ W := heW (by simp)
  have hbW : b ∈ W := heW (by simp)
  have hwW : w ∈ W := heW hw
  rw [cutSide_eq_cutSide hψ hM hzero hs (hes hw) (hes (by simp : a ∈ _)) hwW haW,
    cutSide_eq_cutSide hψ hM hzero ht (het hw) (het (by simp : a ∈ _)) hwW haW, Ne,
    Bool.eq_iff_iff, cutSide_eq hψ hzero hs (hes (by simp)) hx hxW,
    cutSide_eq hψ hzero ht (het (by simp)) hy hyW]
  have hne := hM.sides s hs t ht hst a haW b hbW hab (hes (by simp)) (hes (by simp))
    (het (by simp)) (het (by simp)) x hx y hy hxW hyW
  rcases (hM.value s hs a (hes (by simp)) haW x hx).1 hxW with e₁ | e₁ <;>
    rcases (hM.value t ht a (het (by simp)) haW y hy).1 hyW with e₂ | e₂
  · exact absurd (e₁.trans e₂.symm) hne
  · simp [e₁, e₂, FreeGroup.of_ne_one]
  · simp [e₁, e₂, FreeGroup.of_ne_one]
  · exact absurd (e₁.trans e₂.symm) hne

include hS hψ hM hzero in
/-- An edge between midpoints is in two triangles on opposite sides of it. -/
theorem exists_sides_of_subset (he : e ∈ edges S) (heW : e ⊆ W) :
    ∃ p ∈ S, ∃ q ∈ S, e ⊆ p ∧ e ⊆ q ∧ S.filter (e ⊆ ·) = {p, q} ∧ p ≠ q ∧
      ∀ w ∈ e, cutSide W ψ p w = true ∧ cutSide W ψ q w = false := by
  classical
  have hnb : e ∉ boundary S := fun h => by
    obtain ⟨x, hx, hxW⟩ := hM.boundary_old e h
    exact hxW (heW hx)
  obtain ⟨p, q, hpq, hf⟩ := Finset.card_eq_two.1 (degree_eq_two hS.degree_le
    (Finset.mem_sdiff.2 ⟨he, hnb⟩) : (S.filter (e ⊆ ·)).card = 2)
  have hp := Finset.mem_filter.1 (hf ▸ Finset.mem_insert_self p {q} : p ∈ S.filter (e ⊆ ·))
  have hq := Finset.mem_filter.1 (hf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q) :
    q ∈ S.filter (e ⊆ ·))
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 he).1]; omega :
    0 < e.card)
  have hne := cutSide_ne hψ hM hzero hp.1 hq.1 hpq he hp.2 hq.2 heW hw
  have hall : ∀ {r}, r ∈ S → e ⊆ r → ∀ u ∈ e, cutSide W ψ r u = cutSide W ψ r w :=
    fun hr her u hu => cutSide_eq_cutSide hψ hM hzero hr (her hu) (her hw) (heW hu) (heW hw)
  cases hpw : cutSide W ψ p w with
  | false =>
    refine ⟨q, hq.1, p, hp.1, hq.2, hp.2, by rw [hf, Finset.pair_comm], hpq.symm,
      fun u hu => ⟨?_, (hall hp.1 hp.2 u hu).trans hpw⟩⟩
    rw [hall hq.1 hq.2 u hu]
    simpa [hpw] using hne
  | true =>
    refine ⟨p, hp.1, q, hq.1, hp.2, hq.2, hf, hpq, fun u hu =>
      ⟨(hall hp.1 hp.2 u hu).trans hpw, ?_⟩⟩
    rw [hall hq.1 hq.2 u hu]
    simpa [hpw] using hne

include hS hψ hM hzero in
/-- Round a midpoint the triangles of one side are joined off the curves. -/
theorem joined_of_cutSide_eq (hwW : w ∈ W) (hs : s ∈ S) (ht : t ∈ S) (hws : w ∈ s)
    (hwt : w ∈ t) (hside : cutSide W ψ s w = cutSide W ψ t w) :
    Relation.ReflTransGen (Adj S fun e => w ∈ e ∧ ¬ e ⊆ W) s t := by
  classical
  set St := S.filter (w ∈ ·)
  have hStsub : St ⊆ S := Finset.filter_subset _ _
  have hmem : ∀ u, u ∈ St ↔ u ∈ S ∧ w ∈ u := fun u => Finset.mem_filter
  have hdeg : ∀ e, e.card = 2 → w ∈ e → degree St e = degree S e := fun e _ hwe => by
    rw [degree, degree, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun u _ => ⟨fun h => h.2, fun h => ⟨h hwe, h⟩⟩)
  have hSt : IsSurface St := by
    refine ⟨fun u hu => hS.card_eq u (hStsub hu), fun e he => ?_, fun v u hu hvu u' hu' hvu' => ?_⟩
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ hStsub)).trans
        (hS.degree_le e (edges_mono hStsub he))
    · rcases eq_or_ne v w with rfl | hvw
      · have key : ∀ y, Relation.ReflTransGen (Adj S (v ∈ ·)) u y →
            Relation.ReflTransGen (Adj St (v ∈ ·)) u y := by
          intro y hy
          induction hy with
          | refl => exact .refl
          | @tail a c hua hac ih =>
            obtain ⟨ha, hc, e, he, hve, hea, hec⟩ := hac
            exact ih.tail ⟨(hmem a).2 ⟨ha, hea hve⟩, (hmem c).2 ⟨hc, hec hve⟩, e,
              TriangleSurface.mem_edges.2 ⟨(TriangleSurface.mem_edges.1 he).1, a,
                (hmem a).2 ⟨ha, hea hve⟩, hea⟩, hve, hea, hec⟩
        exact key u' (hS.star_connected v u (hStsub hu) hvu u' (hStsub hu') hvu')
      · exact .single ⟨hu, hu', {w, v}, TriangleSurface.mem_edges.2 ⟨Finset.card_pair hvw.symm, u,
          hu, by simp [Finset.insert_subset_iff, ((hmem u).1 hu).2, hvu]⟩, by simp,
          by simp [Finset.insert_subset_iff, ((hmem u).1 hu).2, hvu],
          by simp [Finset.insert_subset_iff, ((hmem u').1 hu').2, hvu']⟩
  set C := (edges S).filter fun e => w ∈ e ∧ e ⊆ W with hC
  have hCW : ∀ e ∈ C, e ⊆ W := fun e he => (Finset.mem_filter.1 he).2.2
  set G := boundary St ∪ C
  have hCsub : C ⊆ edges St := fun e he => by
    obtain ⟨he, hwe, -⟩ := Finset.mem_filter.1 he
    obtain ⟨he2, u, hu, heu⟩ := TriangleSurface.mem_edges.1 he
    exact TriangleSurface.mem_edges.2 ⟨he2, u, (hmem u).2 ⟨hu, heu hwe⟩, heu⟩
  have hsided : Sided St G fun u => cutSide W ψ u w := by
    refine ⟨hSt, Finset.subset_union_left,
      Finset.union_subset boundary_subset_edges hCsub, fun e he a ha c hc hea hec hac => ?_⟩
    obtain ⟨ha, hwa⟩ := (hmem a).1 ha
    obtain ⟨hc, hwc⟩ := (hmem c).1 hc
    have he' := edges_mono hStsub he
    have he2 := (TriangleSurface.mem_edges.1 he).1
    have hwe : w ∈ e := by
      by_contra hwe
      have h3 : (insert w e).card = 3 := by rw [Finset.card_insert_of_notMem hwe, he2]
      exact hac ((Finset.eq_of_subset_of_card_le (Finset.insert_subset hwa hea)
        (by rw [h3, hS.card_eq a ha])).symm.trans (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hwc hec) (by rw [h3, hS.card_eq c hc])))
    have hnb : e ∉ boundary St := fun h => by
      have h1 := (Finset.mem_filter.1 h).2
      exact hac (Finset.card_le_one.1 h1.le a (Finset.mem_filter.2 ⟨(hmem a).2 ⟨ha, hwa⟩, hea⟩) c
        (Finset.mem_filter.2 ⟨(hmem c).2 ⟨hc, hwc⟩, hec⟩))
    by_cases heC : e ∈ C
    · exact iff_of_true (cutSide_ne hψ hM hzero ha hc hac he' hea hec (hCW e heC) hwe)
        (Finset.mem_union_right _ heC)
    · refine iff_of_false (fun h => h ?_) (by simp [G, hnb, heC])
      obtain ⟨x, hx, hxW⟩ := Finset.not_subset.1 fun h => heC
        (Finset.mem_filter.2 ⟨he', hwe, h⟩)
      rw [Bool.eq_iff_iff, cutSide_eq hψ hzero ha (hea hwe) (hea hx) hxW,
        cutSide_eq hψ hzero hc (hec hwe) (hec hx) hxW]
  have hCne : C.Nonempty := Finset.card_pos.1 (by
    rw [hC, hM.card_curve_at hS hzero hwW]; split_ifs <;> omega)
  obtain ⟨e₀, he₀⟩ := hCne
  have hcard : ∀ σ, (G.filter fun e => w ∈ e ∧ ∃ u ∈ St, e ⊆ u ∧ cutSide W ψ u w = σ).card < 4 := by
    intro σ
    refine lt_of_le_of_lt
      (Finset.card_le_card (t := (boundary S).filter (w ∈ ·) ∪ C) fun e he => ?_)
      (lt_of_le_of_lt (Finset.card_union_le _ _) ?_)
    · obtain ⟨he, hwe, -⟩ := Finset.mem_filter.1 he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨he, h1⟩ := Finset.mem_filter.1 he
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨edges_mono hStsub he, (hdeg e (TriangleSurface.mem_edges.1 he).1 hwe) ▸ h1⟩, hwe⟩)
      · exact Finset.mem_union_right _ he
    · rw [hC, hM.card_curve_at hS hzero hwW]
      split_ifs with hb
      · rw [hS.card_boundary_eq_two hb]; omega
      · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hwe =>
          hb (TriangleSurface.mem_vertices.2 ⟨e, he, hwe⟩))]
        omega
  have h := hsided.joined_at (σ := cutSide W ψ s w) (hcard _)
    ⟨e₀, Finset.mem_union_right _ he₀, (Finset.mem_filter.1 he₀).2.1⟩ ((hmem s).2 ⟨hs, hws⟩)
    ((hmem t).2 ⟨ht, hwt⟩) hws hwt rfl hside.symm
  refine Relation.ReflTransGen.mono (fun a c ⟨ha, hc, e, he, ⟨hwe, heG⟩, hea, hec⟩ =>
    ⟨hStsub ha, hStsub hc, e, edges_mono hStsub he, ⟨hwe, fun h => heG (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨edges_mono hStsub he, hwe, h⟩))⟩, hea, hec⟩)
    _ _ h

omit [DecidableEq κ] in
/-- The cut does not identify triangles. -/
theorem cutSurface_injOn : Set.InjOn (fun t => t.image (cutLift S W ψ t)) (S : Set (Finset α)) :=
  fun a _ b _ h => by
    rw [← image_fst_cutLift (S := S) (W := W) (ψ := ψ) (t := a) a]
    exact (congrArg (Finset.image Prod.fst) h).trans (image_fst_cutLift b)

omit [DecidableEq κ] in
/-- An edge of the cut is an edge of a triangle with the corners of that triangle. -/
theorem exists_of_mem_edges_cutSurface {f : Finset (α × Option Bool)}
    (hf : f ∈ edges (cutSurface S W ψ)) :
    ∃ t ∈ S, ∃ e ∈ edges S, e ⊆ t ∧ f = e.image (cutLift S W ψ t) := by
  obtain ⟨hf2, u, hu, hfu⟩ := TriangleSurface.mem_edges.1 hf
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨e, het, rfl⟩ := Finset.subset_image_iff.1 hfu
  rw [Finset.card_image_of_injective _ cutLift_injective] at hf2
  exact ⟨t, ht, e, TriangleSurface.mem_edges.2 ⟨hf2, t, ht, het⟩, het, rfl⟩

omit [DecidableEq κ] in
/-- The copy of an edge in a triangle. -/
theorem image_mem_edges_cutSurface (ht : t ∈ S) (he : e ∈ edges S) (het : e ⊆ t) :
    e.image (cutLift S W ψ t) ∈ edges (cutSurface S W ψ) :=
  TriangleSurface.mem_edges.2
    ⟨by rw [Finset.card_image_of_injective _ cutLift_injective,
      (TriangleSurface.mem_edges.1 he).1],
      _, Finset.mem_image_of_mem _ ht, Finset.image_subset_image het⟩

omit [DecidableEq κ] in
/-- A triangle of the cut at a copy of an edge is one at the edge with the same corners there. -/
theorem image_subset_image_iff (_hs : e ⊆ s) :
    e.image (cutLift S W ψ s) ⊆ t.image (cutLift S W ψ t) ↔
      e ⊆ t ∧ ∀ x ∈ e, cutLift S W ψ s x = cutLift S W ψ t x := by
  constructor
  · intro h
    have key : ∀ x ∈ e, x ∈ t ∧ cutLift S W ψ s x = cutLift S W ψ t x := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem _ hx))
      obtain rfl : y = x := by
        simpa [cutLift_fst] using congrArg Prod.fst hyx
      exact ⟨hy, hyx.symm⟩
    exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩
  · rintro ⟨het, h⟩ z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact h x hx ▸ Finset.mem_image_of_mem _ (het hx)

include hψ hM hzero in
/-- **Degrees in the cut.**  A copy of an edge of an arc has one triangle, other edges keep
theirs. -/
theorem degree_cutSurface (ht : t ∈ S) (he : e ∈ edges S) (het : e ⊆ t) :
    degree (cutSurface S W ψ) (e.image (cutLift S W ψ t)) =
      if e ⊆ arcVertices S W then 1 else degree S e := by
  classical
  have h : degree (cutSurface S W ψ) (e.image (cutLift S W ψ t)) =
      (S.filter fun u => e ⊆ u ∧ ∀ x ∈ e, cutLift S W ψ t x = cutLift S W ψ u x).card := by
    rw [degree, cutSurface, Finset.filter_image,
      Finset.card_image_of_injOn (cutSurface_injOn.mono (Finset.filter_subset _ _))]
    exact congrArg Finset.card (Finset.filter_congr fun u _ => image_subset_image_iff het)
  rw [h]
  split_ifs with harc
  · refine Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨ht, het, fun _ _ => rfl⟩, fun u hu => ?_⟩⟩
    obtain ⟨hu, heu, hlift⟩ := Finset.mem_filter.1 hu
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 he).1]; omega :
      0 < e.card)
    refine cutSide_ne hψ hM hzero ht hu (fun h => hne h.symm) he het heu
      (harc.trans arcVertices_subset) hx ?_
    simpa [cutLift, harc hx] using hlift x hx
  · exact congrArg Finset.card (Finset.filter_congr fun u hu => ⟨fun h => h.1, fun heu =>
      ⟨heu, fun x hx => cutLift_eq_of_notMem hψ hzero ht hu he het heu harc hx⟩⟩)

include hS hψ hM hzero in
/-- **The cut is a surface.** -/
theorem isSurface_cutSurface : IsSurface (cutSurface S W ψ) := by
  classical
  refine ⟨fun u hu => ?_, fun f hf => ?_, fun z s' hs' hzs t' ht' hzt => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.card_image_of_injective _ cutLift_injective, hS.card_eq t ht]
  · obtain ⟨t, ht, e, he, het, rfl⟩ := exists_of_mem_edges_cutSurface hf
    rw [degree_cutSurface hψ hM hzero ht he het]
    split_ifs
    exacts [by omega, hS.degree_le e he]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht'
    obtain ⟨v, hva, hvz⟩ := Finset.mem_image.1 hzs
    obtain ⟨v', hvc, hvz'⟩ := Finset.mem_image.1 hzt
    obtain rfl : v' = v := by
      have := congrArg Prod.fst (hvz'.trans hvz.symm)
      simpa [cutLift_fst] using this
    -- a path off the arcs round the vertex is a path in the cut
    have lift : ∀ c, Relation.ReflTransGen (Adj S fun e => v' ∈ e ∧ ¬ e ⊆ arcVertices S W) a c →
        Relation.ReflTransGen (Adj (cutSurface S W ψ) (z ∈ ·))
          (a.image (cutLift S W ψ a)) (c.image (cutLift S W ψ c)) ∧ cutLift S W ψ c v' = z := by
      intro c hc
      induction hc with
      | refl => exact ⟨.refl, hvz⟩
      | @tail p q _ hpq ih =>
        obtain ⟨hp, hq, e, he, ⟨hve, harc⟩, hep, heq⟩ := hpq
        have hagree : ∀ x ∈ e, cutLift S W ψ p x = cutLift S W ψ q x := fun x hx =>
          cutLift_eq_of_notMem hψ hzero hp hq he hep heq harc hx
        refine ⟨ih.1.tail ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq, _,
          image_mem_edges_cutSurface hp he hep, ?_, Finset.image_subset_image hep,
          (image_subset_image_iff hep).2 ⟨heq, hagree⟩⟩, (hagree v' hve).symm.trans ih.2⟩
        exact ih.2 ▸ Finset.mem_image_of_mem _ hve
    by_cases hva' : v' ∈ arcVertices S W
    · refine (lift c (Relation.ReflTransGen.mono (fun p q ⟨hp, hq, e, he, ⟨hve, heW⟩, hep, heq⟩ =>
        ⟨hp, hq, e, he, ⟨hve, fun h => heW (h.trans arcVertices_subset)⟩, hep, heq⟩) _ _
          (joined_of_cutSide_eq hS hψ hM hzero (arcVertices_subset hva') ha hc hva hvc ?_))).1
      simpa [cutLift, hva'] using hvz.trans hvz'.symm
    · refine (lift c (Relation.ReflTransGen.mono (fun p q ⟨hp, hq, e, he, hve, hep, heq⟩ =>
        ⟨hp, hq, e, he, ⟨hve, fun h => hva' (h hve)⟩, hep, heq⟩) _ _
          (hS.star_connected v' a ha hva c hc hvc))).1

include hψ hM hzero in
/-- **The boundary of the cut**: the copies of boundary edges and of edges of the arcs. -/
theorem mem_boundary_cutSurface {f : Finset (α × Option Bool)} :
    f ∈ boundary (cutSurface S W ψ) ↔ ∃ t ∈ S, ∃ e ∈ edges S, e ⊆ t ∧
      (e ∈ boundary S ∨ e ⊆ arcVertices S W) ∧ f = e.image (cutLift S W ψ t) := by
  rw [TriangleSurface.mem_boundary]
  constructor
  · rintro ⟨hf, h1⟩
    obtain ⟨t, ht, e, he, het, rfl⟩ := exists_of_mem_edges_cutSurface hf
    rw [degree_cutSurface hψ hM hzero ht he het] at h1
    refine ⟨t, ht, e, he, het, ?_, rfl⟩
    split_ifs at h1 with harc
    exacts [.inr harc, .inl (TriangleSurface.mem_boundary.2 ⟨he, h1⟩)]
  · rintro ⟨t, ht, e, he, het, hor, rfl⟩
    refine ⟨image_mem_edges_cutSurface ht he het, ?_⟩
    rw [degree_cutSurface hψ hM hzero ht he het]
    split_ifs with harc
    · rfl
    · exact (TriangleSurface.mem_boundary.1 (hor.resolve_right harc)).2

include hS hψ hM hzero in
/-- **The Euler characteristic of the cut** grows by half the ends of the arcs. -/
theorem two_mul_eulerChar_cutSurface :
    2 * eulerChar (cutSurface S W ψ) =
      2 * eulerChar S + (W.filter (· ∈ vertices (boundary S))).card := by
  classical
  set A := arcVertices S W
  set EA := (edges S).filter (· ⊆ A)
  have hF : (cutSurface S W ψ).card = S.card := Finset.card_image_of_injOn cutSurface_injOn
  -- both sides occur at every point of an arc
  have both : ∀ v ∈ A, ∀ σ, ∃ t ∈ S, v ∈ t ∧ cutSide W ψ t v = σ := by
    intro v hv σ
    obtain ⟨e, he⟩ : ((edges S).filter fun e => v ∈ e ∧ e ⊆ W).Nonempty := Finset.card_pos.1 (by
      rw [hM.card_curve_at hS hzero (arcVertices_subset hv)]; split_ifs <;> omega)
    obtain ⟨he, hve, heW⟩ := Finset.mem_filter.1 he
    obtain ⟨p, hp, q, hq, hep, heq, -, -, hside⟩ := exists_sides_of_subset hS hψ hM hzero he heW
    cases σ
    · exact ⟨q, hq, heq hve, (hside v hve).2⟩
    · exact ⟨p, hp, hep hve, (hside v hve).1⟩
  have hV : (vertices (cutSurface S W ψ)).card = (vertices S).card + A.card := by
    have h : vertices (cutSurface S W ψ) = (vertices S \ A).image (fun v => (v, none)) ∪
        (A ×ˢ ({some true, some false} : Finset (Option Bool))) := by
      ext ⟨v, o⟩
      simp only [cutSurface, TriangleSurface.mem_vertices, Finset.mem_image, Finset.mem_union,
        Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
        exists_exists_and_eq_and, Prod.mk.injEq]
      constructor
      · rintro ⟨t, ht, x, hx, hxv⟩
        by_cases hxa : x ∈ A
        · rw [cutLift, if_pos hxa, Prod.mk.injEq] at hxv
          obtain ⟨rfl, rfl⟩ := hxv
          refine .inr ⟨hxa, ?_⟩
          cases cutSide W ψ t x <;> simp
        · rw [cutLift, if_neg hxa, Prod.mk.injEq] at hxv
          obtain ⟨rfl, rfl⟩ := hxv
          exact .inl ⟨x, ⟨⟨t, ht, hx⟩, hxa⟩, rfl, rfl⟩
      · rintro (⟨x, ⟨⟨t, ht, hx⟩, hxa⟩, rfl, rfl⟩ | ⟨hv, ho⟩)
        · exact ⟨t, ht, x, hx, if_neg hxa⟩
        · rcases ho with rfl | rfl
          · obtain ⟨t, ht, hvt, hs⟩ := both v hv true
            exact ⟨t, ht, v, hvt, by rw [cutLift, if_pos hv, hs]⟩
          · obtain ⟨t, ht, hvt, hs⟩ := both v hv false
            exact ⟨t, ht, v, hvt, by rw [cutLift, if_pos hv, hs]⟩
    have hAsub : A ⊆ vertices S := fun v hv => by
      obtain ⟨t, ht, hvt, -⟩ := both v hv true
      exact TriangleSurface.mem_vertices.2 ⟨t, ht, hvt⟩
    rw [h, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by
      simpa using h), Finset.card_sdiff_of_subset hAsub, Finset.card_product,
      Finset.card_pair (by simp)]
    · have := Finset.card_le_card hAsub
      omega
    · refine Finset.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_product.1 hz').1
  have hE : (edges (cutSurface S W ψ)).card = (edges S).card + EA.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f.image Prod.fst) (t := edges S)
      (fun f hf => by
        obtain ⟨t, ht, e, he, het, rfl⟩ := exists_of_mem_edges_cutSurface (Finset.mem_coe.1 hf)
        simpa only [Finset.mem_coe, image_fst_cutLift] using he)]
    rw [Finset.card_eq_sum_ones (edges S), Finset.card_filter (fun e => e ⊆ A) (edges S),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hfib : (edges (cutSurface S W ψ)).filter (fun f => f.image Prod.fst = e) =
        (S.filter (e ⊆ ·)).image fun t => e.image (cutLift S W ψ t) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hf, hfe⟩
        obtain ⟨t, ht, e', he', het, rfl⟩ := exists_of_mem_edges_cutSurface hf
        obtain rfl : e' = e := (image_fst_cutLift e').symm.trans hfe
        exact ⟨t, ⟨ht, het⟩, rfl⟩
      · rintro ⟨t, ⟨ht, het⟩, rfl⟩
        exact ⟨image_mem_edges_cutSurface ht he het, image_fst_cutLift e⟩
    rw [hfib]
    split_ifs with harc
    · have hnb : e ∉ boundary S := fun h => by
        obtain ⟨x, hx, hxW⟩ := hM.boundary_old e h
        exact hxW (arcVertices_subset (harc hx))
      rw [Finset.card_image_of_injOn fun a ha c hc h => ?_,
        show (S.filter (e ⊆ ·)).card = 2 from degree_eq_two hS.degree_le
          (Finset.mem_sdiff.2 ⟨he, hnb⟩)]
      obtain ⟨ha, hea⟩ := Finset.mem_filter.1 ha
      obtain ⟨hc, hec⟩ := Finset.mem_filter.1 hc
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 he).1]; omega :
        0 < e.card)
      refine cutSide_ne hψ hM hzero ha hc hne he hea hec (harc.trans arcVertices_subset) hx ?_
      have := ((image_subset_image_iff hea).1 (h.le.trans (Finset.image_subset_image hec))).2 x hx
      have hxA : x ∈ arcVertices S W := harc hx
      simp only [cutLift, hxA, if_true, Prod.mk.injEq, Option.some.injEq, true_and] at this
      exact this
    · obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
      refine Finset.card_eq_one.2 ⟨e.image (cutLift S W ψ t),
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image.2 ⟨t, Finset.mem_filter.2
          ⟨ht, het⟩, rfl⟩, fun f hf => ?_⟩⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hu, heu⟩ := Finset.mem_filter.1 hu
      exact Finset.image_congr fun x hx =>
        cutLift_eq_of_notMem hψ hzero hu ht he heu het harc hx
  have hdeg : ∀ v ∈ A, (EA.filter (v ∈ ·)).card = if v ∈ vertices (boundary S) then 1 else 2 := by
    intro v hv
    rw [← hM.card_curve_at hS hzero (arcVertices_subset hv), Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun e he => ⟨fun h =>
      ⟨h.2, h.1.trans arcVertices_subset⟩, fun h =>
      ⟨subset_arcVertices (Finset.mem_filter.2 ⟨he, h.2⟩) h.1 hv, h.1⟩⟩)
  have hends : A.filter (· ∈ vertices (boundary S)) = W.filter (· ∈ vertices (boundary S)) := by
    ext v
    simp only [Finset.mem_filter, and_congr_left_iff]
    exact fun hb => ⟨fun h => arcVertices_subset h,
      fun h => Finset.mem_filter.2 ⟨h, v, h, hb, .refl⟩⟩
  have hhand : ∑ v ∈ A, (EA.filter (v ∈ ·)).card = 2 * EA.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he, heA⟩ := Finset.mem_filter.1 he
    rw [← Finset.card_filter, ← (TriangleSurface.mem_edges.1 he).1]
    congr 1
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv => heA hv
  have hsplit : ∑ v ∈ A, (if v ∈ vertices (boundary S) then 1 else 2) +
      (A.filter (· ∈ vertices (boundary S))).card = 2 * A.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
  rw [Finset.sum_congr rfl hdeg] at hhand
  rw [hends, hhand] at hsplit
  simp only [eulerChar, hF, hV, hE]
  push_cast
  omega

end LowDimensionalTopology.Tower

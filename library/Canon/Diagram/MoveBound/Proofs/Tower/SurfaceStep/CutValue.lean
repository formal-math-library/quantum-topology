/-
The potential of the values on a surface cut into discs, and the two sides of an arc.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutMatch
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutDiscs
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ComponentMap

/-!
# The values on a cut surface

When the components of the cut of a lettered surface are discs, the values are the differences of
a potential on the cut, and at the boundary of the cut the potential is the inverse letter on the
copies at a head and one elsewhere.  A match of the ends of two components matches their sides of
the arcs.

## Main definitions

* `LowDimensionalTopology.Tower.letterSideValue`: the potential at the boundary.

## Main results

* `LowDimensionalTopology.Tower.IsLetteredSurface.exists_cutPotential`: the potential.
* `LowDimensionalTopology.Tower.IsBoundaryMatch.mem_of_arc`: the sides of an arc.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

section Cut

variable {α β : Type*} [DecidableEq α] {S : Finset (Finset α)} {W : Finset α}

/-- A copy is a corner of a triangle at its vertex. -/
theorem exists_eq_cutLift {κ : Type*} {ψ : α → α → FreeGroup κ} {p : α × Option Bool}
    (hp : p ∈ vertices (cutSurface S W ψ)) :
    ∃ t ∈ S, p.1 ∈ t ∧ p = cutLift S W ψ t p.1 := by
  obtain ⟨f, hf, hpf⟩ := TriangleSurface.mem_vertices.1 hp
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hpf
  exact ⟨t, ht, by rwa [cutLift_fst], by rw [cutLift_fst]⟩

/-- The potential at the boundary of the cut: the inverse letter at a head, one elsewhere. -/
def letterSideValue {κ : Type*} (lab : α → κ) (p : α × Option Bool) : FreeGroup κ :=
  if p.2 = some true then (FreeGroup.of (lab p.1))⁻¹ else 1

variable [LinearOrder β] {ψ : α → α → FreeGroup (β × β)} {lab : α → β × β}
  {L : α → β → ZMod 2} (hA : IsLetteredSurface S W ψ lab L)
include hA

namespace IsLetteredSurface

/-- On the boundary of the cut the values are the differences of the side values. -/
theorem letterSideValue_mul_eq_one {f : Finset (α × Option Bool)}
    (hf : f ∈ boundary (cutSurface S W ψ)) {p q : α × Option Bool} (hp : p ∈ f) (hq : q ∈ f) :
    letterSideValue lab p * ψ p.1 q.1 * (letterSideValue lab q)⁻¹ = 1 := by
  classical
  obtain ⟨t, ht, e, he, het, hor, rfl⟩ :=
    (mem_boundary_cutSurface hA.cocycle hA.marked hA.zero).1 hf
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
  rcases eq_or_ne x y with rfl | hxy
  · simp [hA.cocycle.self]
  have he' : ({x, y} : Finset α) = e := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hx, hy])
    (by rw [(TriangleSurface.mem_edges.1 he).1, Finset.card_pair hxy])
  -- a midpoint against an old corner
  have key : ∀ a ∈ e, ∀ b ∈ e, b ∉ W → a ∈ arcVertices S W →
      letterSideValue lab (cutLift S W ψ t a) * ψ a b = 1 := fun a ha b hb hbW haA => by
    rw [cutLift, if_pos haA, letterSideValue]
    simp only [Option.some.injEq]
    split_ifs with hs
    · rw [((hA.marked.value t ht a (het ha) (arcVertices_subset haA) b (het hb)).1 hbW).resolve_left
        ((cutSide_eq hA.cocycle hA.zero ht (het ha) (het hb) hbW).1 hs), inv_mul_cancel]
    · rw [one_mul]
      by_contra h
      exact hs ((cutSide_eq hA.cocycle hA.zero ht (het ha) (het hb) hbW).2 h)
  have hold : ∀ b, b ∉ W → letterSideValue lab (cutLift S W ψ t b) = 1 := fun b hb => by
    rw [cutLift, if_neg fun h => hb (arcVertices_subset h), letterSideValue]
    simp
  simp only [cutLift_fst]
  rcases hor with hb | harc
  · have hside : ∀ a ∈ e, a ∈ W → a ∈ arcVertices S W := fun a ha haW =>
      mem_arcVertices_of_boundary haW (TriangleSurface.mem_vertices.2 ⟨e, hb, ha⟩)
    obtain ⟨w, hw, hwW⟩ := hA.marked.boundary_old e hb
    rw [← he'] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    by_cases hxW : x ∈ W
    · have hyW : y ∉ W := fun hyW => hwW (hw.elim (fun e => e ▸ hxW) (fun e => e ▸ hyW))
      rw [key x hx y hy hyW (hside x hx hxW), hold y hyW, one_mul, inv_one]
    · rw [hold x hxW, one_mul]
      by_cases hyW : y ∈ W
      · rw [hA.cocycle.inv y x, ← mul_inv_rev, key y hy x hx hxW (hside y hy hyW), inv_one]
      · rw [hA.zero e he x hx y hy hxW hyW, hold y hyW, one_mul, inv_one]
  · have hxW := arcVertices_subset (harc hx)
    have hyW := arcVertices_subset (harc hy)
    obtain ⟨h1, hl⟩ := (hA.marked.value t ht x (het hx) hxW y (het hy)).2 hyW
    rw [h1, mul_one, cutLift, if_pos (harc hx), cutLift, if_pos (harc hy),
      cutSide_eq_cutSide hA.cocycle hA.marked hA.zero ht (het hx) (het hy) hxW hyW, letterSideValue,
      letterSideValue]
    simp only [hl]
    exact mul_inv_cancel _

/-- **The potential on the cut.** -/
theorem exists_cutPotential
    (hdisc : ∀ u ∈ cutSurface S W ψ, IsDisc (component (cutSurface S W ψ) u)) :
    ∃ B : α × Option Bool → FreeGroup (β × β),
      (∀ p ∈ vertices (boundary (cutSurface S W ψ)), B p = letterSideValue lab p) ∧
      ∀ f ∈ cutSurface S W ψ, ∀ p ∈ f, ∀ q ∈ f, ψ p.1 q.1 = (B p)⁻¹ * B q := by
  classical
  set C := cutSurface S W ψ
  have hC : IsSurface C := isSurface_cutSurface hA.surface hA.cocycle hA.marked hA.zero
  let θ : α × Option Bool → α × Option Bool → FreeGroup (β × β) := fun p q =>
    letterSideValue lab p * ψ p.1 q.1 * (letterSideValue lab q)⁻¹
  have hθ : IsCocycle C θ := by
    refine ⟨fun p => by simp [θ, hA.cocycle.self], fun p q => ?_, fun f hf p hp q hq r hr => ?_⟩
    · simp only [θ, hA.cocycle.inv p.1 q.1]
      group
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
      simp only [θ, cutLift_fst, ← hA.cocycle.mul t ht x hx y hy z hz]
      group
  have hP : ∀ D : Finset (Finset (α × Option Bool)), ∃ P : α × Option Bool → FreeGroup (β × β),
      (∃ u ∈ C, D = component C u) → (∀ x ∈ vertices (boundary D), P x = 1) ∧
        ∀ e ∈ edges D, ∀ x ∈ e, ∀ y ∈ e, θ x y = (P x)⁻¹ * P y := fun D => by
    by_cases hD : ∃ u ∈ C, D = component C u
    · obtain ⟨u, hu, rfl⟩ := hD
      have hsat := hC.isSaturated_component u
      obtain ⟨P, hP⟩ := exists_potential_of_isDisc (φ := θ) (hdisc u hu)
        ⟨hθ.self, hθ.inv, fun t ht => hθ.mul t (hsat.1 ht)⟩
        fun e he x hx y hy => hA.letterSideValue_mul_eq_one (hsat.mem_boundary_iff.1 he).1 hx hy
      exact ⟨P, fun _ => hP⟩
    · exact ⟨1, fun h => absurd h hD⟩
  choose P hPD using hP
  have huniq : ∀ p, ∃ D, p ∈ vertices C →
      (∃ u ∈ C, D = component C u) ∧ p ∈ vertices D := fun p => by
    by_cases hp : p ∈ vertices C
    · obtain ⟨u, hu, hpu⟩ := exists_component_mem_vertices hp
      exact ⟨_, fun _ => ⟨⟨u, hu, rfl⟩, hpu⟩⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose D hD using huniq
  refine ⟨fun p => P (D p) p * letterSideValue lab p, fun p hp => ?_, fun f hf p hp q hq => ?_⟩
  · obtain ⟨⟨u, hu, hDu⟩, hpD⟩ := hD p (vertices_boundary_subset hp)
    dsimp only
    rw [(hPD (D p) ⟨u, hu, hDu⟩).1 p ?_, one_mul]
    rw [hDu] at hpD ⊢
    exact mem_vertices_boundary_of_isSaturated (hC.isSaturated_component u) hpD hp
  · rcases eq_or_ne p q with rfl | hpq
    · simp [hA.cocycle.self]
    have hmem : ∀ r ∈ f, D r = component C f := fun r hr => by
      obtain ⟨⟨u, -, hDu⟩, hrD⟩ := hD r (TriangleSurface.mem_vertices.2 ⟨f, hf, hr⟩)
      rw [hDu] at hrD ⊢
      exact component_eq_of_mem_vertices hC hrD
        (TriangleSurface.mem_vertices.2 ⟨f, mem_component.2 ⟨hf, .refl⟩, hr⟩)
    have h := (hPD _ ⟨f, hf, rfl⟩).2 {p, q} (TriangleSurface.mem_edges.2 ⟨Finset.card_pair hpq, f,
      mem_component.2 ⟨hf, .refl⟩, by simp [Finset.insert_subset_iff, hp, hq]⟩) p (by simp) q
      (by simp)
    dsimp only
    rw [hmem p hp, hmem q hq, mul_inv_rev, mul_assoc, ← mul_assoc (P _ p)⁻¹, ← h]
    simp only [θ]
    group

end IsLetteredSurface

omit hA in
/-- **The potential between anchors**: on the cut the values between the anchors are the
differences of a potential. -/
theorem IsLetteredSurface.exists_anchorPotential {φ : α → α → FreeGroup (β × β)} {ρ : α → α}
    {ω : α → FreeGroup (β × β)} (hA : IsLetteredSurface S W (transfer φ ρ ω) lab L)
    (hdisc : ∀ u ∈ cutSurface S W (transfer φ ρ ω),
      IsDisc (component (cutSurface S W (transfer φ ρ ω)) u)) :
    ∃ A : α × Option Bool → FreeGroup (β × β),
      (∀ p ∈ vertices (boundary (cutSurface S W (transfer φ ρ ω))),
        A p = ω p.1 * (letterSideValue lab p)⁻¹) ∧
      ∀ f ∈ cutSurface S W (transfer φ ρ ω), ∀ p ∈ f, ∀ q ∈ f,
        φ (ρ p.1) (ρ q.1) = A p * (A q)⁻¹ := by
  obtain ⟨B, hBb, hB⟩ := hA.exists_cutPotential hdisc
  refine ⟨fun p => ω p.1 * (B p)⁻¹, fun p hp => by simp only [hBb p hp], fun f hf p hp q hq => ?_⟩
  have h : φ (ρ p.1) (ρ q.1) = ω p.1 * ((B p)⁻¹ * B q) * (ω q.1)⁻¹ := by
    rw [← hB f hf p hp q hq, transfer]
    group
  rw [h]
  group

variable {α' : Type*} [DecidableEq α'] {S' : Finset (Finset α')} {W' : Finset α'}
  {ψ' : α' → α' → FreeGroup (β × β)} {lab' : α' → β × β} {L' : α' → β → ZMod 2} {h : α → α'}
  (hh : IsBoundaryMatch S W ψ lab L S' W' ψ' lab' L' h)

namespace IsBoundaryMatch

include hh in
/-- The side value of an end is kept. -/
theorem letterSideValue_map {z : α × Option Bool} (hz : IsEndLift S W ψ z) :
    letterSideValue lab' (h z.1, z.2) = letterSideValue lab z := by
  simp only [letterSideValue]
  split_ifs with ho
  · rw [hh.label _ hz.2 ((hA.mem_iff_of_isEndLift hz).2 (by simp [ho]))]
  · rfl

include hh in
/-- **The sides of an arc.**  Matched components have the same sides of the arcs of one letter. -/
theorem mem_of_arc (hB : IsLetteredSurface S' W' ψ' lab' L')
    {D : Finset (Finset (α × Option Bool))} {D' : Finset (Finset (α' × Option Bool))}
    (hD : IsSaturated (cutSurface S W ψ) D) (hD' : IsSaturated (cutSurface S' W' ψ') D')
    (hends : ∀ z, IsEndLift S W ψ z → (z ∈ vertices D ↔ (h z.1, z.2) ∈ vertices D'))
    {x : α} {y : α'} (hx : x ∈ arcVertices S W) (hy : y ∈ arcVertices S' W')
    (hlab : lab' y = lab x) {σ : Bool} (hxD : (x, some σ) ∈ vertices D) :
    (y, some σ) ∈ vertices D' := by
  classical
  obtain ⟨-, b, hb, hbb, hlink⟩ := Finset.mem_filter.1 hx
  obtain ⟨-, b', hb', hbb', hlink'⟩ := Finset.mem_filter.1 hy
  have hbD : (b, some σ) ∈ vertices D :=
    (reflTransGen_boundary_of_isSaturated hD hxD (reflTransGen_edgeLinked_symm
      (reflTransGen_boundary_of_curve hA.surface hA.cocycle hA.marked hA.zero
        (mem_arcVertices_of_boundary hb hbb) hlink σ).2)).1
  have hend : IsEndLift S W ψ (b, some σ) := hA.isEndLift_iff.2 ⟨hbb, by simp [hb]⟩
  have hhb : h b ∈ vertices (boundary S') := hh.bijOn.mapsTo hbb
  have hhbW : h b ∈ W' := (hh.mark b hbb).1 hb
  have hcurve : Relation.ReflTransGen (EdgeLinked (curveEdges S' W')) (h b) y := by
    refine Relation.ReflTransGen.trans ?_ hlink'
    rcases eq_or_ne (h b) b' with e | hne
    · rw [e]
    refine hB.curve_of_lab_eq hhbW hhb hb' hbb' hne ?_
    rw [hh.label b hbb hb, ← lab_eq_of_curve hA.marked hlink, ← hlab,
      lab_eq_of_curve hB.marked hlink']
  exact (reflTransGen_boundary_of_isSaturated hD' ((hends _ hend).1 hbD)
    (reflTransGen_boundary_of_curve hB.surface hB.cocycle hB.marked hB.zero
      (mem_arcVertices_of_boundary hhbW hhb) hcurve σ).2).1

end IsBoundaryMatch

end Cut

end LowDimensionalTopology.Tower

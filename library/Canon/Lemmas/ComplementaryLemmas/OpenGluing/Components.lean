/-
Components and special points of bordered surfaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# Components and special points

An open and closed part of a surface has the same components as the surface, with the same genera.
The special points of a bordered surface with nodes are its marked points and the branches of its
nodes.

## Main results

* `hasGenus_image`: the genus of a component.
* `apply_mem_connectedComponent`: two points of the part lie in one component in either sense.
* `three_le_ncard_special`: a disc with a node has at least three special points.
-/

open Set Topology

namespace ComplementaryLemmas.GluingStage

open StableMappingClass.Moduli (image_connectedComponent_eq)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphic components have the same genus. -/
theorem hasGenus_image {φ : X → Y} (hφ : IsOpenEmbedding φ) (hc : IsClosed (range φ)) (x : X)
    (g : ℕ) : Surface.HasGenus (connectedComponent (φ x)) g ↔
      Surface.HasGenus (connectedComponent x) g := by
  let e : connectedComponent x ≃ₜ connectedComponent (φ x) :=
    (hφ.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (image_connectedComponent_eq hφ hc x))
  exact ⟨fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.trans f⟩⟩, fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.symm.trans f⟩⟩⟩

/-- A point lies in the component of another in an open and closed piece iff it does so there. -/
theorem apply_mem_connectedComponent {φ : X → Y} (hφ : IsOpenEmbedding φ)
    (hc : IsClosed (range φ)) (x y : X) :
    φ y ∈ connectedComponent (φ x) ↔ y ∈ connectedComponent x := by
  rw [← image_connectedComponent_eq hφ hc, hφ.injective.mem_set_image]

theorem isClosed_range_inl : IsClosed (range (Sum.inl : X → X ⊕ Y)) :=
  IsClosedEmbedding.inl.isClosed_range

theorem isClosed_range_inr : IsClosed (range (Sum.inr : Y → X ⊕ Y)) :=
  IsClosedEmbedding.inr.isClosed_range

theorem inr_notMem_connectedComponent_inl (x : X) (y : Y) :
    (.inr y : X ⊕ Y) ∉ connectedComponent (.inl x) := by
  rw [← image_connectedComponent_eq .inl isClosed_range_inl]
  rintro ⟨z, -, h⟩
  exact Sum.inl_ne_inr h

theorem inl_notMem_connectedComponent_inr (x : X) (y : Y) :
    (.inl x : X ⊕ Y) ∉ connectedComponent (.inr y) := by
  rw [← image_connectedComponent_eq .inr isClosed_range_inr]
  rintro ⟨z, -, h⟩
  exact Sum.inr_ne_inl h

/-- The part of a surface outside some of its components is closed. -/
theorem isClosed_of_range_eq [ChartedSpace ℂ X] {Z I : Type*} {e : Z → X} {K : Set I} {c : I → X}
    (h : range e = {x | ∀ i ∈ K, x ∉ connectedComponent (c i)}) : IsClosed (range e) := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have hU : (range e)ᶜ = ⋃ i ∈ K, connectedComponent (c i) := by
    rw [h]
    ext x
    simp
  rw [← isOpen_compl_iff, hU]
  exact isOpen_biUnion fun i _ => isOpen_connectedComponent

/-- The centres of the holes are distinct. -/
theorem injective_point [ChartedSpace ℂ X] {n : ℕ} (c : BoundaryCoordinates X n) :
    Function.Injective c.point := by
  have h : ∀ i, c.point i ∈ (c.coord i).symm '' Metric.closedBall 0 1 := fun i =>
    ⟨0, Metric.mem_closedBall_self zero_le_one, by
      rw [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)]⟩
  intro i j hij
  by_contra hne
  exact disjoint_left.1 (c.pairwise_disjoint hne) (h i) (hij ▸ h j)

open BorderedNodalSurface (specialPoints)

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The special points of a surface: its marked points and the branches of its nodes. -/
theorem mem_range_specialPoints (S : BorderedNodalSurface α β)
    (p : Fin S.holes × Circle) : p ∈ range (specialPoints S.openIn S.openOut S.node) ↔
      p ∈ range S.openIn ∨ p ∈ range S.openOut ∨ ∃ k, p = (S.node k).1 ∨ p = (S.node k).2 := by
  constructor
  · rintro ⟨a | b | ⟨k, b⟩, rfl⟩
    · exact .inl ⟨a, rfl⟩
    · exact .inr (.inl ⟨b, rfl⟩)
    · refine .inr (.inr ⟨k, ?_⟩)
      cases b
      exacts [.inl rfl, .inr rfl]
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨k, rfl | rfl⟩)
    exacts [⟨.inl a, rfl⟩, ⟨.inr (.inl b), rfl⟩, ⟨.inr (.inr (k, false)), rfl⟩,
      ⟨.inr (.inr (k, true)), rfl⟩]

/-- A disc of a stable surface that carries a branch of a node has at least three special points. -/
theorem three_le_ncard_special (S : BorderedNodalSurface α β)
    {i : Fin S.holes} (h0 : Surface.HasGenus (connectedComponent (S.coords.point i)) 0)
    (h1 : ∀ j, S.coords.point j ∈ connectedComponent (S.coords.point i) → j = i)
    (k : Fin S.nodes) (hk : (S.node k).1.1 = i ∨ (S.node k).2.1 = i) :
    3 ≤ {p | p.1 = i ∧ p ∈ range (specialPoints S.openIn S.openOut S.node)}.ncard := by
  refine (S.stable i h0 h1 (hk.elim (fun h => ⟨.inr (.inr (k, false)), ⟨(k, false), rfl⟩, h⟩)
    fun h => ⟨.inr (.inr (k, true)), ⟨(k, true), rfl⟩, h⟩)).trans_eq ?_
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun s => ⟨specialPoints S.openIn S.openOut S.node s.1, s.2, s.1, rfl⟩) ⟨fun s t h => ?_, ?_⟩)
  · exact Subtype.ext (S.injective_special (congrArg Subtype.val h))
  · rintro ⟨-, h, s, rfl⟩
    exact ⟨⟨s, h⟩, rfl⟩

end ComplementaryLemmas.GluingStage

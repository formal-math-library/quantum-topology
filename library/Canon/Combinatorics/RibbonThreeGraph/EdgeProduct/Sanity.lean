import Canon.Combinatorics.RibbonThreeGraph.EdgeProduct
import Canon.Combinatorics.RibbonThreeGraph.Sanity
import Canon.Lemmas.RibbonThreeGraph.EdgeProduct

/-!
# Tests for the edge product of 3-graphs

* General facts: the circle is a unit, the relation is symmetric in the two factors, it depends
  on the result up to isomorphism only, the degree of an edge product is the sum of the degrees,
  and an edge product of two 3-graphs without loops has no loop.
* Example: multiplying by the theta graph inserts a bubble into an edge. The necklace with two
  bubbles is an edge product of the planar theta graph with itself, and it has degree `2`.
* Non-examples: the tetrahedron, which has no double edge, is not an edge product of the planar
  theta graph with any 3-graph; the dumbbell with a bubble in its bridge is not an edge product
  of two planar theta graphs, since it has loops.
-/

namespace RibbonThreeGraph

open FockGoncharov

/-- In an edge product the loose ends of the second factor are joined to those of the first in
the way inverse to the way the loose ends of the first are joined to those of the second. -/
theorem otherEnd_apply_inr_of_forall {E₁ E₂ E : Type*} {e₁ : E₁} {e₂ : E₂} {c : Bool}
    {f : (E₁ × Bool) ⊕ (E₂ × Bool) ≃ E × Bool}
    (h : ∀ b, otherEnd (f (.inl (e₁, b))) = f (.inr (e₂, xor b c))) (b : Bool) :
    otherEnd (f (.inr (e₂, b))) = f (.inl (e₁, xor b c)) := by
  have h1 := h (xor b c)
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h1
  rw [← h1, RibbonGraphSanity.otherEnd_otherEnd]

section General

variable {E₁ E₂ E E' : Type*} [Finite E₁] [Finite E₂] [Finite E] [Finite E']

/-- Isomorphic 3-graphs have the same number of edges. -/
theorem IsIso.card_edge_eq {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'} (h : G.IsIso G') :
    Nat.card E = Nat.card E' := by
  rw [G.card_edge, G'.card_edge, h.degree_eq]

/-- If the first factor is the circle, the edge products are the 3-graphs isomorphic to the
second factor. -/
theorem isEdgeProduct_iff_of_isEmpty_left [IsEmpty E₁] (G₁ : RibbonThreeGraph E₁)
    (G₂ : RibbonThreeGraph E₂) (G : RibbonThreeGraph E) :
    IsEdgeProduct G₁ G₂ G ↔ G₂.IsIso G := by
  constructor
  · rintro (⟨-, h⟩ | ⟨hE₂, h⟩ | ⟨e₁, -⟩)
    · exact h
    · have hE : IsEmpty E := by
        have h0 := h.card_edge_eq
        rw [Nat.card_of_isEmpty] at h0
        exact (Nat.card_eq_zero.1 h0.symm).resolve_right (not_infinite_iff_finite.2 inferInstance)
      exact isIso_of_isEmpty G₂ G
    · exact isEmptyElim e₁
  · exact fun h => Or.inl ⟨inferInstance, h⟩

/-- The circle is a unit for the edge product: every 3-graph is an edge product of a 3-graph
without edges and itself. -/
theorem isEdgeProduct_of_isEmpty_left [IsEmpty E₁] (G₁ : RibbonThreeGraph E₁)
    (G : RibbonThreeGraph E) : IsEdgeProduct G₁ G G :=
  Or.inl ⟨inferInstance, isIso_refl G⟩

/-- Every 3-graph is an edge product of the circle and itself. -/
theorem isEdgeProduct_circle_left (G : RibbonThreeGraph E) : IsEdgeProduct circle G G :=
  isEdgeProduct_of_isEmpty_left circle G

/-- The edge product does not depend on the order of the two factors. -/
theorem IsEdgeProduct.symm {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂}
    {G : RibbonThreeGraph E} (h : IsEdgeProduct G₁ G₂ G) : IsEdgeProduct G₂ G₁ G := by
  rcases h with h | h | ⟨e₁, e₂, c, f, hr₁, hr₂, he₁, he₂, hc⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨e₂, e₁, c, (Equiv.sumComm _ _).trans f, hr₂, hr₁, he₂, he₁,
      otherEnd_apply_inr_of_forall hc⟩)

/-- Being an edge product is symmetric in the two factors. -/
theorem isEdgeProduct_comm (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂)
    (G : RibbonThreeGraph E) : IsEdgeProduct G₁ G₂ G ↔ IsEdgeProduct G₂ G₁ G :=
  ⟨IsEdgeProduct.symm, IsEdgeProduct.symm⟩

/-- A 3-graph isomorphic to an edge product of two 3-graphs is an edge product of them. -/
theorem IsEdgeProduct.of_isIso {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂}
    {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'} (h : IsEdgeProduct G₁ G₂ G)
    (h' : G.IsIso G') : IsEdgeProduct G₁ G₂ G' := by
  rcases h with ⟨hE, h⟩ | ⟨hE, h⟩ | ⟨e₁, e₂, c, f, hr₁, hr₂, he₁, he₂, hc⟩
  · exact Or.inl ⟨hE, h.trans h'⟩
  · exact Or.inr (Or.inl ⟨hE, h.trans h'⟩)
  · obtain ⟨g, hg, hgr⟩ := h'
    refine Or.inr (Or.inr ⟨e₁, e₂, c, f.trans g, fun d => ?_, fun d => ?_, fun d hd => ?_,
      fun d hd => ?_, fun b => ?_⟩)
    · simp [hr₁, hgr]
    · simp [hr₂, hgr]
    · simp [he₁ d hd, hg]
    · simp [he₂ d hd, hg]
    · simp [← hc, hg]

/-- The number of edges of an edge product is the sum of the numbers of edges of the factors. -/
theorem IsEdgeProduct.card_edge_eq {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂}
    {G : RibbonThreeGraph E} (h : IsEdgeProduct G₁ G₂ G) :
    Nat.card E = Nat.card E₁ + Nat.card E₂ := by
  rcases h with ⟨hE, h⟩ | ⟨hE, h⟩ | ⟨-, -, -, f, -⟩
  · have h1 := h.card_edge_eq
    have h2 := Nat.card_of_isEmpty (α := E₁)
    omega
  · have h1 := h.card_edge_eq
    have h2 := Nat.card_of_isEmpty (α := E₂)
    omega
  · have h1 := Nat.card_congr f
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h1
    omega

/-- The degree of an edge product is the sum of the degrees of the factors. -/
theorem IsEdgeProduct.degree_eq {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂}
    {G : RibbonThreeGraph E} (h : IsEdgeProduct G₁ G₂ G) : G.degree = G₁.degree + G₂.degree := by
  have h1 := h.card_edge_eq
  rw [G.card_edge, G₁.card_edge, G₂.card_edge] at h1
  omega

/-- An edge product of two 3-graphs without loops has no loop. A loop is an edge whose two
half-edges lie at one vertex, where they follow each other. -/
theorem IsEdgeProduct.forall_rot_ne_otherEnd {G₁ : RibbonThreeGraph E₁}
    {G₂ : RibbonThreeGraph E₂} {G : RibbonThreeGraph E} (h : IsEdgeProduct G₁ G₂ G)
    (h₁ : ∀ d, G₁.rot d ≠ otherEnd d) (h₂ : ∀ d, G₂.rot d ≠ otherEnd d) (d : E × Bool) :
    G.rot d ≠ otherEnd d := by
  intro hd
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨e₁, e₂, c, f, hr₁, hr₂, he₁, he₂, hc⟩
  · obtain ⟨x, hx⟩ := h.symm.exists_rot_eq_otherEnd ⟨d, hd⟩
    exact h₂ x hx
  · obtain ⟨x, hx⟩ := h.symm.exists_rot_eq_otherEnd ⟨d, hd⟩
    exact h₁ x hx
  · obtain ⟨x, rfl⟩ := f.surjective d
    rcases x with ⟨e, b⟩ | ⟨e, b⟩
    · by_cases he : e = e₁
      · subst he
        rw [← hr₁, hc] at hd
        exact Sum.inl_ne_inr (f.injective hd)
      · rw [← hr₁, ← he₁ (e, b) he] at hd
        exact h₁ _ (Sum.inl_injective (f.injective hd))
    · by_cases he : e = e₂
      · subst he
        rw [← hr₂, otherEnd_apply_inr_of_forall hc] at hd
        exact Sum.inr_ne_inl (f.injective hd)
      · rw [← hr₂, ← he₂ (e, b) he] at hd
        exact h₂ _ (Sum.inr_injective (f.injective hd))

end General

section Examples

/-- The necklace with two bubbles is the graph of a 3-graph. -/
def necklace : RibbonThreeGraph (Fin 6) :=
  ⟨TrivalentRibbonGraph.necklace, fun _ => TrivalentRibbonGraph.necklace_isConnected⟩

/-- The dumbbell with a bubble in its bridge is the graph of a 3-graph. -/
def bubbleDumbbell : RibbonThreeGraph (Fin 6) :=
  ⟨TrivalentRibbonGraph.bubbleDumbbell,
    fun _ => TrivalentRibbonGraph.bubbleDumbbell_isConnected⟩

/-- Multiplying by the theta graph inserts a bubble into an edge: a 3-graph whose graph is the
necklace with two bubbles is an edge product of two 3-graphs whose graph is the planar theta
graph. -/
theorem isEdgeProduct_of_eq_planarTheta_of_eq_necklace (G₁ G₂ : RibbonThreeGraph (Fin 3))
    (G : RibbonThreeGraph (Fin 6))
    (h₁ : G₁.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta)
    (h₂ : G₂.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta)
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.necklace) : IsEdgeProduct G₁ G₂ G := by
  have hr₁ : ∀ d, TrivalentRibbonGraph.thetaThetaEquiv
      (.inl (TrivalentRibbonGraph.planarTheta.rot d)) = TrivalentRibbonGraph.necklace.rot
        (TrivalentRibbonGraph.thetaThetaEquiv (.inl d)) := by decide
  have hr₂ : ∀ d, TrivalentRibbonGraph.thetaThetaEquiv
      (.inr (TrivalentRibbonGraph.planarTheta.rot d)) = TrivalentRibbonGraph.necklace.rot
        (TrivalentRibbonGraph.thetaThetaEquiv (.inr d)) := by decide
  have he₁ : ∀ d : Fin 3 × Bool, d.1 ≠ 0 → TrivalentRibbonGraph.thetaThetaEquiv
      (.inl (otherEnd d)) = otherEnd (TrivalentRibbonGraph.thetaThetaEquiv (.inl d)) := by decide
  have he₂ : ∀ d : Fin 3 × Bool, d.1 ≠ 0 → TrivalentRibbonGraph.thetaThetaEquiv
      (.inr (otherEnd d)) = otherEnd (TrivalentRibbonGraph.thetaThetaEquiv (.inr d)) := by decide
  have hc : ∀ b, otherEnd (TrivalentRibbonGraph.thetaThetaEquiv (.inl (0, b))) =
      TrivalentRibbonGraph.thetaThetaEquiv (.inr (0, xor b false)) := by decide
  have hP₁ : ∀ d, G₁.rot d = TrivalentRibbonGraph.planarTheta.rot d := fun d => by rw [h₁]
  have hP₂ : ∀ d, G₂.rot d = TrivalentRibbonGraph.planarTheta.rot d := fun d => by rw [h₂]
  have hN : ∀ d, G.rot d = TrivalentRibbonGraph.necklace.rot d := fun d => by rw [h]
  refine Or.inr (Or.inr ⟨0, 0, false, TrivalentRibbonGraph.thetaThetaEquiv, fun d => ?_,
    fun d => ?_, he₁, he₂, hc⟩)
  · rw [hP₁, hN]
    exact hr₁ d
  · rw [hP₂, hN]
    exact hr₂ d

/-- The necklace with two bubbles is an edge product of the planar theta graph with itself. -/
theorem isEdgeProduct_planarTheta_planarTheta_necklace :
    IsEdgeProduct planarTheta planarTheta necklace :=
  isEdgeProduct_of_eq_planarTheta_of_eq_necklace _ _ _ rfl rfl rfl

/-- The necklace with two bubbles has degree `2`, the sum of the degrees of two theta graphs. -/
theorem necklace_degree : necklace.degree = 2 := by
  rw [isEdgeProduct_planarTheta_planarTheta_necklace.degree_eq, degree_of_eq_planarTheta _ rfl]

/-- A 3-graph whose graph is the dumbbell with a bubble in its bridge is not an edge product of
two 3-graphs whose graph is the planar theta graph: it has loops, and the theta graph has
none. -/
theorem not_isEdgeProduct_of_eq_planarTheta_of_eq_bubbleDumbbell
    (G₁ G₂ : RibbonThreeGraph (Fin 3)) (G : RibbonThreeGraph (Fin 6))
    (h₁ : G₁.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta)
    (h₂ : G₂.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta)
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.bubbleDumbbell) :
    ¬IsEdgeProduct G₁ G₂ G := by
  intro hprod
  have hno : ∀ d : Fin 3 × Bool, TrivalentRibbonGraph.planarTheta.rot d ≠ otherEnd d := by decide
  refine hprod.forall_rot_ne_otherEnd (fun d => ?_) (fun d => ?_) (4, false) ?_
  · rw [h₁]
    exact hno d
  · rw [h₂]
    exact hno d
  · rw [h]
    rfl

/-- A 3-graph whose graph is the tetrahedron is not an edge product of a 3-graph whose graph is
the planar theta graph and any other 3-graph: multiplying by the theta graph inserts a bubble
into an edge, and the tetrahedron has no double edge. -/
theorem not_isEdgeProduct_of_eq_planarTheta_of_eq_tetrahedron {E₂ : Type*} [Finite E₂]
    (G₁ : RibbonThreeGraph (Fin 3)) (G₂ : RibbonThreeGraph E₂) (G : RibbonThreeGraph (Fin 6))
    (h₁ : G₁.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta)
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.tetrahedron) :
    ¬IsEdgeProduct G₁ G₂ G := by
  have htet : ∀ d d' : Fin 6 × Bool, TrivalentRibbonGraph.tetrahedron.rot d = d' →
      TrivalentRibbonGraph.tetrahedron.rot (otherEnd d') ≠ otherEnd d := by decide
  have hG : ∀ d d' : Fin 6 × Bool, G.rot d = d' → G.rot (otherEnd d') ≠ otherEnd d := by
    intro d d'
    rw [h]
    exact htet d d'
  have hP : ∀ d, G₁.rot d = TrivalentRibbonGraph.planarTheta.rot d := fun d => by rw [h₁]
  have hne : ∀ e : Fin 3, e + 1 ≠ e ∧ e + 2 ≠ e := by decide
  have hrot : ∀ e : Fin 3,
      TrivalentRibbonGraph.planarTheta.rot (e + 1, false) = (e + 2, false) ∧
        TrivalentRibbonGraph.planarTheta.rot (e + 2, true) = (e + 1, true) := by decide
  rintro (⟨hE, -⟩ | ⟨-, hiso⟩ | ⟨e₁, e₂, c, f, hr₁, -, he₁, -, -⟩)
  · exact hE.false 0
  · have h2 := hiso.card_edge_eq
    rw [Nat.card_fin, Nat.card_fin] at h2
    omega
  · refine hG (f (.inl (e₁ + 1, false))) (f (.inl (e₁ + 2, false))) ?_ ?_
    · rw [← hr₁, hP, (hrot e₁).1]
    · rw [← he₁ (e₁ + 2, false) (hne e₁).2, ← he₁ (e₁ + 1, false) (hne e₁).1, ← hr₁, hP]
      exact congrArg (fun x => f (Sum.inl x)) (hrot e₁).2

end Examples

end RibbonThreeGraph

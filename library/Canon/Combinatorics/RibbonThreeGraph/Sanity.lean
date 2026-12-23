import Canon.Combinatorics.RibbonThreeGraph
import Canon.FockGoncharov.RibbonGraph.Sanity
import Canon.Lemmas.RibbonThreeGraph.Examples

/-!
# Tests for 3-graphs

* General facts: the number of vertices is twice the degree, a 3-graph of degree `n` has `3 n`
  edges, three half-edges meet at every vertex, isomorphism is an equivalence relation,
  isomorphic 3-graphs have the same degree and the same number of holes, and the labelling of
  the half-edges is immaterial up to isomorphism.
* The circle: the 3-graph without edges has degree `0`, and the 3-graphs of degree `0` are the
  3-graphs without edges, all isomorphic to it.
* The source's examples: the three 3-graphs of degree `1`, namely the planar theta graph, the
  twisted theta graph and the dumbbell, are 3-graphs of degree `1`, no two of them are
  isomorphic, and every 3-graph of degree `1` is isomorphic to one of them. The tetrahedron is
  a 3-graph of degree `2`.
* Non-examples: the disjoint union of two theta graphs is not a 3-graph; no 3-graph has one,
  two or four edges.
-/

namespace RibbonThreeGraph

open FockGoncharov

section General

variable {E E' E'' : Type*} [Finite E] [Finite E'] [Finite E'']

/-- A trivalent ribbon graph with finitely many edges is the graph of a 3-graph exactly when it
has no edge or is connected. -/
theorem exists_toTrivalentRibbonGraph_eq_iff (Γ : TrivalentRibbonGraph E) :
    (∃ G : RibbonThreeGraph E, G.toTrivalentRibbonGraph = Γ) ↔ IsEmpty E ∨ Γ.IsConnected := by
  constructor
  · rintro ⟨G, rfl⟩
    rcases isEmpty_or_nonempty E with h | h
    · exact Or.inl h
    · exact Or.inr (G.isConnected_of_nonempty h)
  · rintro (h | h)
    · exact ⟨⟨Γ, fun hE => (h.false hE.some).elim⟩, rfl⟩
    · exact ⟨⟨Γ, fun _ => h⟩, rfl⟩

/-- The number of vertices of a 3-graph is even: it is twice the degree. -/
theorem two_mul_degree (G : RibbonThreeGraph E) : 2 * G.degree = Nat.card G.Vertex := by
  have h := RibbonGraphSanity.two_mul_card_edges G.toTrivalentRibbonGraph
  change 2 * Nat.card E = 3 * Nat.card G.Vertex at h
  unfold degree
  omega

/-- A 3-graph of degree `n` has `3 n` edges. -/
theorem card_edge (G : RibbonThreeGraph E) : Nat.card E = 3 * G.degree := by
  have h := RibbonGraphSanity.two_mul_card_edges G.toTrivalentRibbonGraph
  change 2 * Nat.card E = 3 * Nat.card G.Vertex at h
  have h2 := G.two_mul_degree
  omega

/-- Every vertex of a 3-graph has valence three: exactly three half-edges meet at it. -/
theorem ncard_vertex (G : RibbonThreeGraph E) (v : G.Vertex) :
    {d : E × Bool | Quotient.mk (Equiv.Perm.SameCycle.setoid G.rot) d = v}.ncard = 3 := by
  induction v using Quotient.inductionOn with
  | _ d₀ =>
    rw [← RibbonGraphSanity.ncard_vertex G.toTrivalentRibbonGraph d₀]
    congr 1
    ext d
    exact ⟨fun hd => (Quotient.exact hd).symm, fun hd => Quotient.sound hd.symm⟩

/-- The 3-graphs of degree `0` are the 3-graphs without edges. -/
theorem degree_eq_zero_iff (G : RibbonThreeGraph E) : G.degree = 0 ↔ IsEmpty E := by
  have h := G.card_edge
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (Nat.card_eq_zero.1 h).resolve_right (not_infinite_iff_finite.2 inferInstance)
  · intro hE
    rw [Nat.card_of_isEmpty] at h
    omega

/-- A 3-graph is isomorphic to itself. -/
theorem isIso_refl (G : RibbonThreeGraph E) : G.IsIso G :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Isomorphism of 3-graphs is symmetric. -/
theorem IsIso.symm {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'} (h : G.IsIso G') :
    G'.IsIso G := by
  obtain ⟨f, hend, hrot⟩ := h
  refine ⟨f.symm, fun d => ?_, fun d => ?_⟩
  · rw [Equiv.symm_apply_eq, hend, Equiv.apply_symm_apply]
  · rw [Equiv.symm_apply_eq, hrot, Equiv.apply_symm_apply]

/-- Isomorphism of 3-graphs is transitive. -/
theorem IsIso.trans {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'}
    {G'' : RibbonThreeGraph E''} (h : G.IsIso G') (h' : G'.IsIso G'') : G.IsIso G'' := by
  obtain ⟨f, hend, hrot⟩ := h
  obtain ⟨g, hend', hrot'⟩ := h'
  exact ⟨f.trans g, fun d => by simp [hend, hend'], fun d => by simp [hrot, hrot']⟩

/-- Isomorphic 3-graphs have the same number of vertices. -/
theorem IsIso.card_vertex_eq {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'}
    (h : G.IsIso G') : Nat.card G.Vertex = Nat.card G'.Vertex := by
  obtain ⟨f, -, hrot⟩ := h
  exact card_quotient_sameCycle_eq_of_semiconj f G.rot G'.rot hrot

/-- Isomorphic 3-graphs have the same degree. -/
theorem IsIso.degree_eq {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'} (h : G.IsIso G') :
    G.degree = G'.degree := by
  unfold degree
  rw [h.card_vertex_eq]

/-- Isomorphic 3-graphs have the same number of holes: an isomorphism of 3-graphs extends to
their surfaces, because it respects the cyclic orders. -/
theorem IsIso.card_hole_eq {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'}
    (h : G.IsIso G') : Nat.card G.Hole = Nat.card G'.Hole := by
  obtain ⟨f, hend, hrot⟩ := h
  refine card_quotient_sameCycle_eq_of_semiconj f G.left G'.left fun d => ?_
  have hinv : ∀ x, f (G.rot⁻¹ x) = G'.rot⁻¹ (f x) := fun x => by
    apply G'.rot.injective
    rw [← hrot, Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  change f (G.rot⁻¹ (otherEnd d)) = G'.rot⁻¹ (otherEnd (f d))
  rw [hinv, hend]

/-- An isomorphism of 3-graphs carries a loop whose two half-edges follow each other at its
vertex to such a loop. -/
theorem IsIso.exists_rot_eq_otherEnd {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'}
    (h : G.IsIso G') (hG : ∃ d, G.rot d = otherEnd d) : ∃ d, G'.rot d = otherEnd d := by
  obtain ⟨f, hend, hrot⟩ := h
  obtain ⟨d, hd⟩ := hG
  exact ⟨f d, by rw [← hrot, hd, hend]⟩

/-- The labelling of the half-edges is immaterial: a bijection `g` from the half-edges of a
3-graph onto `E' × Bool` that sends the two half-edges of an edge to the two half-edges of an
edge carries the 3-graph to a 3-graph with edges indexed by `E'`, isomorphic to it. In
particular the edges may be renamed and the two half-edges of any edge may be exchanged. -/
theorem exists_isIso_of_equiv (G : RibbonThreeGraph E) (g : E × Bool ≃ E' × Bool)
    (hg : ∀ d, g (otherEnd d) = otherEnd (g d)) :
    ∃ G' : RibbonThreeGraph E', (∀ d, G'.rot (g d) = g (G.rot d)) ∧ G.IsIso G' := by
  have hrot : ∀ d, g.permCongr G.rot (g d) = g (G.rot d) := fun d => by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  refine ⟨⟨⟨g.permCongr G.rot, fun d => ?_, fun d hd => ?_⟩, fun hE' => ⟨?_, fun d d' => ?_⟩⟩,
    hrot, g, hg, fun d => (hrot d).symm⟩
  · simp [Equiv.permCongr_apply, G.rot_rot_rot]
  · rw [Equiv.permCongr_apply] at hd
    exact G.rot_ne (g.symm d) (g.injective (by rw [hd, Equiv.apply_symm_apply]))
  · exact hE'
  · have hE : Nonempty E := hE'.map fun e' => (g.symm (e', false)).1
    have h := Relation.ReflTransGen.lift (r := fun a b => b = G.rot a ∨ b = otherEnd a)
      (p := fun a b => b = g.permCongr G.rot a ∨ b = otherEnd a) g (fun a b hab => by
        rcases hab with rfl | rfl
        · exact Or.inl (hrot a).symm
        · exact Or.inr (hg a)) (g.symm d) (g.symm d')
      ((G.isConnected_of_nonempty hE).2 (g.symm d) (g.symm d'))
    simpa only [Function.onFun, Equiv.apply_symm_apply] using h

end General

section Circle

/-- The circle without vertices: the 3-graph without edges. -/
def circle : RibbonThreeGraph Empty where
  rot := Equiv.refl _
  rot_rot_rot := fun d => d.1.elim
  rot_ne := fun d => d.1.elim
  isConnected_of_nonempty := fun h => h.some.elim

/-- There is a 3-graph without edges, the circle. -/
theorem nonempty_empty : Nonempty (RibbonThreeGraph Empty) :=
  ⟨circle⟩

/-- The circle has degree `0`. -/
theorem circle_degree : circle.degree = 0 :=
  (degree_eq_zero_iff circle).2 inferInstance

/-- Any two 3-graphs without edges are isomorphic: there is one circle. -/
theorem isIso_of_isEmpty {E E' : Type*} [Finite E] [Finite E'] [IsEmpty E] [IsEmpty E']
    (G : RibbonThreeGraph E) (G' : RibbonThreeGraph E') : G.IsIso G' :=
  ⟨Equiv.equivOfIsEmpty _ _, fun d => isEmptyElim d.1, fun d => isEmptyElim d.1⟩

/-- The 3-graphs of degree `0` are the 3-graphs isomorphic to the circle. -/
theorem isIso_circle_iff {E : Type*} [Finite E] (G : RibbonThreeGraph E) :
    G.IsIso circle ↔ G.degree = 0 := by
  constructor
  · intro h
    rw [h.degree_eq, circle_degree]
  · intro h
    have := (degree_eq_zero_iff G).1 h
    exact isIso_of_isEmpty G circle

end Circle

section Examples

/-- The planar theta graph is the graph of a 3-graph. -/
def planarTheta : RibbonThreeGraph (Fin 3) :=
  ⟨TrivalentRibbonGraph.planarTheta, fun _ => TrivalentRibbonGraph.planarTheta_isConnected⟩

/-- The twisted theta graph is the graph of a 3-graph. -/
def twistedTheta : RibbonThreeGraph (Fin 3) :=
  ⟨TrivalentRibbonGraph.twistedTheta, fun _ => TrivalentRibbonGraph.twistedTheta_isConnected⟩

/-- The dumbbell graph is the graph of a 3-graph. -/
def dumbbell : RibbonThreeGraph (Fin 3) :=
  ⟨TrivalentRibbonGraph.dumbbell, fun _ => TrivalentRibbonGraph.dumbbell_isConnected⟩

/-- The tetrahedron graph is the graph of a 3-graph. -/
def tetrahedron : RibbonThreeGraph (Fin 6) :=
  ⟨TrivalentRibbonGraph.tetrahedron, fun _ => TrivalentRibbonGraph.tetrahedron_isConnected⟩

/-- A 3-graph whose graph is the planar theta graph has degree `1`. -/
theorem degree_of_eq_planarTheta (G : RibbonThreeGraph (Fin 3))
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta) : G.degree = 1 := by
  have h2 : Nat.card G.Vertex = 2 := by
    change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.toTrivalentRibbonGraph.rot)) = 2
    rw [h, TrivalentRibbonGraph.planarTheta_card_vertex]
  unfold degree
  rw [h2]

/-- A 3-graph whose graph is the twisted theta graph has degree `1`. -/
theorem degree_of_eq_twistedTheta (G : RibbonThreeGraph (Fin 3))
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.twistedTheta) : G.degree = 1 := by
  have h2 : Nat.card G.Vertex = 2 := by
    change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.toTrivalentRibbonGraph.rot)) = 2
    rw [h, TrivalentRibbonGraph.twistedTheta_card_vertex]
  unfold degree
  rw [h2]

/-- A 3-graph whose graph is the dumbbell graph has degree `1`. -/
theorem degree_of_eq_dumbbell (G : RibbonThreeGraph (Fin 3))
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.dumbbell) : G.degree = 1 := by
  have h2 : Nat.card G.Vertex = 2 := by
    change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.toTrivalentRibbonGraph.rot)) = 2
    rw [h, TrivalentRibbonGraph.dumbbell_card_vertex]
  unfold degree
  rw [h2]

/-- A 3-graph whose graph is the tetrahedron graph has degree `2`: the tetrahedron has four
vertices. -/
theorem degree_of_eq_tetrahedron (G : RibbonThreeGraph (Fin 6))
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.tetrahedron) : G.degree = 2 := by
  have h2 : Nat.card G.Vertex = 4 := by
    change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.toTrivalentRibbonGraph.rot)) = 4
    rw [h, TrivalentRibbonGraph.tetrahedron_card_vertex]
  unfold degree
  rw [h2]

/-- The twisted theta graph and the planar theta graph are not isomorphic 3-graphs, although
their graphs are the same and only the cyclic order at one vertex differs: the surface of the
first has one hole, that of the second three. -/
theorem not_isIso_of_eq_twistedTheta_of_eq_planarTheta (G G' : RibbonThreeGraph (Fin 3))
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.twistedTheta)
    (h' : G'.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta) : ¬G.IsIso G' := by
  intro hiso
  have h1 := hiso.card_hole_eq
  rw [h, h', TrivalentRibbonGraph.twistedTheta_card_hole,
    TrivalentRibbonGraph.planarTheta_card_hole] at h1
  omega

/-- The dumbbell and the planar theta graph are not isomorphic 3-graphs: the dumbbell has a
loop. -/
theorem not_isIso_of_eq_dumbbell_of_eq_planarTheta (G G' : RibbonThreeGraph (Fin 3))
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.dumbbell)
    (h' : G'.toTrivalentRibbonGraph = TrivalentRibbonGraph.planarTheta) : ¬G.IsIso G' := by
  intro hiso
  obtain ⟨d, hd⟩ := hiso.exists_rot_eq_otherEnd ⟨(0, false), by
    rw [h]
    rfl⟩
  have hd' : TrivalentRibbonGraph.planarTheta.rot d = otherEnd d := by
    rw [← h']
    exact hd
  have hno : ∀ d : Fin 3 × Bool, TrivalentRibbonGraph.planarTheta.rot d ≠ otherEnd d := by decide
  exact hno d hd'

/-- The dumbbell and the twisted theta graph are not isomorphic 3-graphs. -/
theorem not_isIso_of_eq_dumbbell_of_eq_twistedTheta (G G' : RibbonThreeGraph (Fin 3))
    (h : G.toTrivalentRibbonGraph = TrivalentRibbonGraph.dumbbell)
    (h' : G'.toTrivalentRibbonGraph = TrivalentRibbonGraph.twistedTheta) : ¬G.IsIso G' := by
  intro hiso
  obtain ⟨d, hd⟩ := hiso.exists_rot_eq_otherEnd ⟨(0, false), by
    rw [h]
    rfl⟩
  have hd' : TrivalentRibbonGraph.twistedTheta.rot d = otherEnd d := by
    rw [← h']
    exact hd
  have hno : ∀ d : Fin 3 × Bool, TrivalentRibbonGraph.twistedTheta.rot d ≠ otherEnd d := by decide
  exact hno d hd'

/-- The planar theta graph, the twisted theta graph and the dumbbell are three 3-graphs of
degree `1`, no two of them isomorphic. -/
theorem degree_one_examples :
    planarTheta.degree = 1 ∧ twistedTheta.degree = 1 ∧ dumbbell.degree = 1 ∧
      ¬twistedTheta.IsIso planarTheta ∧ ¬dumbbell.IsIso planarTheta ∧
        ¬dumbbell.IsIso twistedTheta :=
  ⟨degree_of_eq_planarTheta _ rfl, degree_of_eq_twistedTheta _ rfl, degree_of_eq_dumbbell _ rfl,
    not_isIso_of_eq_twistedTheta_of_eq_planarTheta _ _ rfl rfl,
    not_isIso_of_eq_dumbbell_of_eq_planarTheta _ _ rfl rfl,
    not_isIso_of_eq_dumbbell_of_eq_twistedTheta _ _ rfl rfl⟩

/-- The source's example: up to isomorphism there are three 3-graphs of degree `1`. Every
3-graph of degree `1` is isomorphic to the planar theta graph, to the twisted theta graph or to
the dumbbell. -/
theorem isIso_of_degree_eq_one {E : Type*} [Finite E] (G : RibbonThreeGraph E)
    (h : G.degree = 1) : G.IsIso planarTheta ∨ G.IsIso twistedTheta ∨ G.IsIso dumbbell := by
  have hcard : Nat.card E = 3 := by rw [G.card_edge, h]
  have e : E ≃ Fin 3 := Finite.equivFinOfCardEq hcard
  let g : E × Bool ≃ Fin 3 × Bool := e.prodCongr (Equiv.refl Bool)
  have hg : ∀ d, g (otherEnd d) = otherEnd (g d) := fun d => rfl
  let Γ : TrivalentRibbonGraph (Fin 3) :=
    { rot := g.permCongr G.rot
      rot_rot_rot := fun d => by simp [Equiv.permCongr_apply, G.rot_rot_rot]
      rot_ne := fun d hd => G.rot_ne (g.symm d) (by
        rw [Equiv.permCongr_apply] at hd
        exact g.injective (by rw [hd, Equiv.apply_symm_apply])) }
  have hΓ : ∀ d, g (G.rot d) = Γ.rot (g d) := fun d => by
    change _ = g.permCongr G.rot (g d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  obtain ⟨f, hf, hcase⟩ := TrivalentRibbonGraph.exists_equiv_of_fin_three Γ
  have key : ∀ T : RibbonThreeGraph (Fin 3), (∀ d, f (Γ.rot d) = T.rot (f d)) → G.IsIso T :=
    fun T hT => ⟨g.trans f, fun d => by simp [hg, hf], fun d => by simp [hΓ, hT]⟩
  rcases hcase with h1 | h1 | h1
  · exact Or.inl (key planarTheta h1)
  · exact Or.inr (Or.inl (key twistedTheta h1))
  · exact Or.inr (Or.inr (key dumbbell h1))

/-- The tetrahedron is a 3-graph of degree `2`. -/
theorem tetrahedron_degree : tetrahedron.degree = 2 :=
  degree_of_eq_tetrahedron _ rfl

end Examples

section NonExamples

/-- The disjoint union of two theta graphs is not the graph of a 3-graph: it is not
connected. -/
theorem toTrivalentRibbonGraph_ne_twoThetas (G : RibbonThreeGraph (Fin 6)) :
    G.toTrivalentRibbonGraph ≠ TrivalentRibbonGraph.twoThetas := fun h =>
  TrivalentRibbonGraph.not_twoThetas_isConnected (h ▸ G.isConnected_of_nonempty ⟨0⟩)

/-- The number of edges of a 3-graph is a multiple of three. -/
theorem three_dvd_card_edge {E : Type*} [Finite E] (G : RibbonThreeGraph E) : 3 ∣ Nat.card E :=
  ⟨G.degree, G.card_edge⟩

/-- No 3-graph has exactly one edge: a loop alone has a vertex of valence two. -/
theorem isEmpty_fin_one : IsEmpty (RibbonThreeGraph (Fin 1)) :=
  ⟨fun G => by have := three_dvd_card_edge G; rw [Nat.card_fin] at this; omega⟩

/-- No 3-graph has exactly two edges. -/
theorem isEmpty_fin_two : IsEmpty (RibbonThreeGraph (Fin 2)) :=
  ⟨fun G => by have := three_dvd_card_edge G; rw [Nat.card_fin] at this; omega⟩

/-- No 3-graph has exactly four edges. -/
theorem isEmpty_fin_four : IsEmpty (RibbonThreeGraph (Fin 4)) :=
  ⟨fun G => by have := three_dvd_card_edge G; rw [Nat.card_fin] at this; omega⟩

end NonExamples

end RibbonThreeGraph

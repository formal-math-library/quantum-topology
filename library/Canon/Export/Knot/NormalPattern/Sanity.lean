import Canon.Export.Knot.NormalPattern
import Canon.Lemmas.Export.Knot.PatternComplexes
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Tests for arc patterns

* A tetrahedron, two tetrahedra on a triangle and a row of tetrahedra returning to a vertex are
  pseudomanifolds; nothing, two tetrahedra at a vertex, three tetrahedra on a triangle, a row
  returning to an edge, a lone triangle and an endless row are not.
* In a triangle, nested arcs round each of the three corners are possible and crossing ones are
  not.
* Copies of the vertex links form a normal reduced pattern, and so does the curve of length four
  round two opposite edges; a returning pair is not normal and an octagon on a tetrahedron is
  normal but not reduced.
* The link of a vertex is not acyclic in a hollow tetrahedron; in two tetrahedra on a triangle it
  is acyclic although its long cycle lies in neither of them.
-/

namespace Export

open Finset

namespace ArcPatternTest

variable {V : Type*} [LinearOrder V] {T : Finset (Finset V)}

omit [LinearOrder V] in
/-- Two generators with a common triangle at `e` are adjacent at `e`. -/
theorem isAdjacentAt_of_mem (h4 : ∀ t ∈ T, t.card = 4) {e u w F : Finset V} (hu : u ∈ T)
    (hw : w ∈ T) (hF : F ∈ u.powersetCard 3) (he : e ⊆ F) (hFw : F ⊆ w) :
    IsAdjacentAt (complexOf (T : Set (Finset V))) e u w :=
  ⟨((mem_tetrahedra_iff h4).2 hu).1, h4 u hu, ((mem_tetrahedra_iff h4).2 hw).1, h4 w hw, F,
    (mem_powersetCard.1 hF).2, he, (mem_powersetCard.1 hF).1, hFw⟩

/-- A criterion: at most two tetrahedra at each triangle, all joined to one of them across
triangles, and any two at an edge joined by at most two steps at that edge. -/
theorem isPseudomanifold_complexOf (h4 : ∀ t ∈ T, t.card = 4) {t₀ : Finset V} (ht₀ : t₀ ∈ T)
    (h2 : ∀ F ∈ T.biUnion (powersetCard 3), (T.filter (F ⊆ ·)).card ≤ 2)
    (hj : ∀ t ∈ T, Relation.EqvGen (IsAdjacentAt (complexOf (T : Set (Finset V))) ∅) t₀ t)
    (hc : ∀ s ∈ T, ∀ t ∈ T, ∀ e ∈ s.powersetCard 2, e ⊆ t → s = t ∨
      (∃ F ∈ s.powersetCard 3, e ⊆ F ∧ F ⊆ t) ∨
      ∃ w ∈ T, (∃ F ∈ s.powersetCard 3, e ⊆ F ∧ F ⊆ w) ∧
        ∃ F ∈ w.powersetCard 3, e ⊆ F ∧ F ⊆ t) :
    IsPseudomanifold (complexOf (T : Set (Finset V))) where
  finite_faces := (T.biUnion powerset).finite_toSet.subset fun s ⟨_, t, ht, hst⟩ =>
    mem_coe.2 (mem_biUnion.2 ⟨t, ht, mem_powerset.2 hst⟩)
  nonempty := ⟨t₀, ((mem_tetrahedra_iff h4).2 ht₀).1⟩
  exists_tetrahedron := fun _ ⟨_, t, ht, hst⟩ =>
    ⟨t, ((mem_tetrahedra_iff h4).2 ht).1, h4 t ht, hst⟩
  ncard_tetrahedra_le := by
    rintro F ⟨-, t, ht, hFt⟩ hF
    have he : {u | u ∈ (complexOf (T : Set (Finset V))).faces ∧ u.card = 4 ∧ F ⊆ u} =
        (T.filter (F ⊆ ·) : Finset (Finset V)) := by
      ext u
      simp only [Set.mem_ofPred_eq, coe_filter]
      rw [← and_assoc, mem_tetrahedra_iff h4]
    rw [he, Set.ncard_coe_finset]
    exact h2 F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, hF⟩⟩)
  strongly_connected s hs hs4 t ht ht4 :=
    .trans _ t₀ _ (.symm _ _ (hj s ((mem_tetrahedra_iff h4).1 ⟨hs, hs4⟩)))
      (hj t ((mem_tetrahedra_iff h4).1 ⟨ht, ht4⟩))
  connected_at_edge := by
    intro e _ he s hs hs4 hes t ht ht4 het
    have hs' := (mem_tetrahedra_iff h4).1 ⟨hs, hs4⟩
    have ht' := (mem_tetrahedra_iff h4).1 ⟨ht, ht4⟩
    rcases hc s hs' t ht' e (mem_powersetCard.2 ⟨hes, he⟩) het with
      rfl | ⟨F, hF, heF, hFt⟩ | ⟨w, hw, ⟨F, hF, heF, hFw⟩, G, hG, heG, hGt⟩
    · exact .refl _
    · exact .rel _ _ (isAdjacentAt_of_mem h4 hs' ht' hF heF hFt)
    · exact .trans _ w _ (.rel _ _ (isAdjacentAt_of_mem h4 hs' hw hF heF hFw))
        (.rel _ _ (isAdjacentAt_of_mem h4 hw ht' hG heG hGt))

/-- The other end in a list of arcs, each given by its triangle and two ends. -/
def partnerOf (arcs : List (Finset V × (Finset V × ℤ) × (Finset V × ℤ))) (F : Finset V)
    (x : Finset V × ℤ) : Finset V × ℤ :=
  match arcs.find? fun a => a.1 = F ∧ (a.2.1 = x ∨ a.2.2 = x) with
  | none => x
  | some a => if a.2.1 = x then a.2.2 else a.2.1

/-- A pattern from a list of arcs, checked on the finitely many points and triangles. -/
def patternOf (T : Finset (Finset V)) (pts : Finset (Finset V × ℤ))
    (arcs : List (Finset V × (Finset V × ℤ) × (Finset V × ℤ)))
    (hpts : ∀ x ∈ pts, x.1.card = 2 ∧ ∃ t ∈ T, x.1 ⊆ t)
    (harcs : ∀ a ∈ arcs, a.1 ∈ T.biUnion (powersetCard 3) ∧
      a.2.1 ∈ pts.filter (·.1 ⊆ a.1) ∧ a.2.2 ∈ pts.filter (·.1 ⊆ a.1))
    (hrim : ∀ F ∈ T.biUnion (powersetCard 3), ∀ x ∈ pts.filter (·.1 ⊆ F),
      partnerOf arcs F x ∈ pts.filter (·.1 ⊆ F) ∧ partnerOf arcs F x ≠ x ∧
      partnerOf arcs F (partnerOf arcs F x) = x ∧
      ∀ z ∈ pts.filter (·.1 ⊆ F), rimPlace F x < rimPlace F z →
        rimPlace F z < rimPlace F (partnerOf arcs F x) →
        rimPlace F x < rimPlace F (partnerOf arcs F z) ∧
          rimPlace F (partnerOf arcs F z) < rimPlace F (partnerOf arcs F x)) :
    ArcPattern (complexOf (T : Set (Finset V))) where
  points := pts
  edge_mem x hx := by
    obtain ⟨h2, t, ht, hxt⟩ := hpts x hx
    exact ⟨⟨card_pos.1 (by omega), t, ht, hxt⟩, h2⟩
  partner := partnerOf arcs
  partner_mem F x := fun ⟨hF, h3, hx, hxF⟩ => by
    obtain ⟨_, t, ht, hFt⟩ := id hF
    have h := (hrim F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x
      (mem_filter.2 ⟨hx, hxF⟩)).1
    exact ⟨hF, h3, (mem_filter.1 h).1, (mem_filter.1 h).2⟩
  partner_ne F x := fun ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩ =>
    (hrim F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x
      (mem_filter.2 ⟨hx, hxF⟩)).2.1
  partner_partner F x := fun ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩ =>
    (hrim F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x
      (mem_filter.2 ⟨hx, hxF⟩)).2.2.1
  partner_eq_self F x h := by
    unfold partnerOf
    split
    · rfl
    · next a ha =>
      exfalso
      have hp := List.find?_some ha
      simp only [decide_eq_true_eq] at hp
      obtain ⟨hF, hx⟩ := hp
      obtain ⟨hT, h1, h2⟩ := harcs a (List.mem_of_find?_eq_some ha)
      obtain ⟨t, ht, hFt⟩ := mem_biUnion.1 hT
      obtain ⟨hFt, h3⟩ := mem_powersetCard.1 hFt
      subst hF
      have hface : a.1 ∈ (complexOf (T : Set (Finset V))).faces :=
        ⟨card_pos.1 (by omega), t, ht, hFt⟩
      rcases hx with rfl | rfl
      · exact h ⟨hface, h3, (mem_filter.1 h1).1, (mem_filter.1 h1).2⟩
      · exact h ⟨hface, h3, (mem_filter.1 h2).1, (mem_filter.1 h2).2⟩
  not_crossing F x z := fun ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩ ⟨_, _, hz, hzF⟩ =>
    (hrim F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x
      (mem_filter.2 ⟨hx, hxF⟩)).2.2.2 z (mem_filter.2 ⟨hz, hzF⟩)

/-- A point set with even multiplicities, closed under the arcs, is a cycle. -/
theorem isCycle_mk {K : PreAbstractSimplicialComplex V} {P : ArcPattern K}
    {A : Finset (Finset V × Finset V × ℤ)} (h1 : ∀ a ∈ A, IsRimPoint K P.points a.1 a.2)
    (h2 : ∀ a ∈ A, (a.1, P.partner a.1 a.2) ∈ A)
    (h3 : ∀ x ∈ P.points, Even {a ∈ A | a.2 = x}.card) : P.IsCycle A := by
  refine ⟨h1, h2, fun x => ?_⟩
  by_cases hx : x ∈ P.points
  · exact h3 x hx
  · rw [show {a ∈ A | a.2 = x} = ∅ from
      filter_eq_empty_iff.2 fun a ha he => hx (he ▸ (h1 a ha).2.2.1)]
    exact ⟨0, rfl⟩

set_option synthInstance.maxSize 1024 in
/-- A tetrahedron is a pseudomanifold. -/
theorem isPseudomanifold_solid : IsPseudomanifold (complexOf (solid : Set (Finset (Fin 4)))) :=
  isPseudomanifold_complexOf (by decide +kernel) (mem_singleton_self _) (by decide +kernel)
    (fun t ht => by rw [mem_singleton.1 ht]; exact .refl _) (by decide +kernel)

set_option synthInstance.maxSize 1024 in
/-- Two tetrahedra glued along a triangle form a pseudomanifold. -/
theorem isPseudomanifold_pair : IsPseudomanifold (complexOf (pair : Set (Finset (Fin 5)))) :=
  isPseudomanifold_complexOf (by decide +kernel) (mem_insert_self _ _) (by decide +kernel)
    (fun t ht => by
      rcases mem_insert.1 ht with rfl | ht'
      · exact .refl _
      · obtain rfl := mem_singleton.1 ht'
        exact .rel _ _ (isAdjacentAt_of_mem (by decide +kernel) (mem_insert_self _ _)
          (mem_insert_of_mem (mem_singleton_self _)) (F := {0, 1, 2}) (by decide +kernel)
          (empty_subset _) (by decide +kernel)))
    (by decide +kernel)

/-- Five tetrahedra in a row of which the last comes back to a vertex of the first. -/
abbrev pinched : Finset (Finset (Fin 7)) :=
  {{0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {0, 4, 5, 6}}

set_option synthInstance.maxSize 1024 in
/-- A row of tetrahedra returning to a vertex is a pseudomanifold: vertices may be singular. -/
theorem isPseudomanifold_pinched :
    IsPseudomanifold (complexOf (pinched : Set (Finset (Fin 7)))) := by
  have h4 : ∀ t ∈ pinched, t.card = 4 := by decide +kernel
  have step : ∀ u ∈ pinched, ∀ w ∈ pinched, (∃ F ∈ u.powersetCard 3, F ⊆ w) →
      Relation.EqvGen (IsAdjacentAt (complexOf (pinched : Set (Finset (Fin 7)))) ∅) u w :=
    fun u hu w hw ⟨_, hF, hFw⟩ =>
      .rel _ _ (isAdjacentAt_of_mem h4 hu hw hF (empty_subset _) hFw)
  have s₁ := step {0, 1, 2, 3} (by decide) {1, 2, 3, 4} (by decide) (by decide +kernel)
  have s₂ := step {1, 2, 3, 4} (by decide) {2, 3, 4, 5} (by decide) (by decide +kernel)
  have s₃ := step {2, 3, 4, 5} (by decide) {3, 4, 5, 6} (by decide) (by decide +kernel)
  have s₄ := step {3, 4, 5, 6} (by decide) {0, 4, 5, 6} (by decide) (by decide +kernel)
  refine isPseudomanifold_complexOf h4 (t₀ := {0, 1, 2, 3}) (by decide) (by decide +kernel)
    (fun t ht => ?_) (by decide +kernel)
  simp only [pinched, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact .refl _
  · exact s₁
  · exact .trans _ _ _ s₁ s₂
  · exact .trans _ _ _ s₁ (.trans _ _ _ s₂ s₃)
  · exact .trans _ _ _ s₁ (.trans _ _ _ s₂ (.trans _ _ _ s₃ s₄))

omit [LinearOrder V] in
/-- A pseudomanifold is a simplicial complex in the classical sense: it consists of the nonempty
subsets of its tetrahedra, so with every tetrahedron come its four triangles, six edges and four
vertices. -/
theorem IsPseudomanifold.faces_eq {K : PreAbstractSimplicialComplex V} (hK : IsPseudomanifold K) :
    K.faces = {s | s.Nonempty ∧ ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t} := by
  ext s
  exact ⟨fun hs => ⟨(K.isRelLowerSet_faces hs).1, hK.exists_tetrahedron s hs⟩,
    fun ⟨hne, _, ht, _, hst⟩ => (K.isRelLowerSet_faces ht).2 hst hne⟩

omit [LinearOrder V] in
/-- Joining across common triangles stays inside any set closed under them. -/
theorem eqvGen_mem {K : PreAbstractSimplicialComplex V} {e : Finset V} {S : Set (Finset V)}
    (hS : ∀ u w, IsAdjacentAt K e u w → (u ∈ S ↔ w ∈ S)) {s t : Finset V}
    (h : Relation.EqvGen (IsAdjacentAt K e) s t) : s ∈ S ↔ t ∈ S := by
  induction h with
  | rel u w huw => exact hS u w huw
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two tetrahedra with only a vertex in common are not a pseudomanifold: strong connectivity
fails. -/
theorem not_isPseudomanifold_wedge : ¬ IsPseudomanifold
    (complexOf (({{0, 1, 2, 3}, {0, 4, 5, 6}} : Finset (Finset (Fin 7))) :
      Set (Finset (Fin 7)))) := by
  intro h
  set T : Finset (Finset (Fin 7)) := {{0, 1, 2, 3}, {0, 4, 5, 6}}
  have h4 : ∀ t ∈ T, t.card = 4 := by decide +kernel
  have hs : ({0, 1, 2, 3} : Finset (Fin 7)) ∈ T := by simp [T]
  have ht : ({0, 4, 5, 6} : Finset (Fin 7)) ∈ T := by simp [T]
  have key : ∀ u ∈ T, ∀ w ∈ T, ∀ F ∈ u.powersetCard 3, F ⊆ w → u = w := by decide +kernel
  have hst := h.strongly_connected _ ((mem_tetrahedra_iff h4).2 hs).1 rfl
    _ ((mem_tetrahedra_iff h4).2 ht).1 rfl
  refine absurd ((eqvGen_mem (S := {{0, 1, 2, 3}}) (fun u w huw => ?_) hst).1 rfl :
    ({0, 4, 5, 6} : Finset (Fin 7)) = {0, 1, 2, 3}) (by decide)
  obtain ⟨hu, hu4, hw, hw4, F, hF, -, hFu, hFw⟩ := huw
  rw [key u ((mem_tetrahedra_iff h4).1 ⟨hu, hu4⟩) w ((mem_tetrahedra_iff h4).1 ⟨hw, hw4⟩)
    F (mem_powersetCard.2 ⟨hFu, hF⟩) hFw]

/-- The empty complex is not a pseudomanifold. -/
theorem not_isPseudomanifold_empty :
    ¬ IsPseudomanifold (complexOf (∅ : Set (Finset (Fin 1)))) := fun h => by
  obtain ⟨s, -, t, ht, -⟩ := h.nonempty
  exact ht

/-- A triangle by itself is no three-dimensional pseudomanifold. -/
theorem not_isPseudomanifold_triangle :
    ¬ IsPseudomanifold (complexOf (({{0, 1, 2}} : Finset (Finset (Fin 3))) :
      Set (Finset (Fin 3)))) := by
  intro h
  obtain ⟨t, -, ht, -⟩ := h.exists_tetrahedron {0, 1, 2}
    ⟨⟨0, by simp⟩, {0, 1, 2}, mem_singleton_self _, Subset.refl _⟩
  have : t.card ≤ Fintype.card (Fin 3) := card_le_univ t
  simp [ht] at this

/-- Three tetrahedra on one triangle do not form a pseudomanifold. -/
theorem not_isPseudomanifold_three_on_triangle :
    ¬ IsPseudomanifold
      (complexOf (({{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}} : Finset (Finset (Fin 6))) :
        Set (Finset (Fin 6)))) := by
  intro h
  set T : Finset (Finset (Fin 6)) := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}}
  have h4 : ∀ t ∈ T, t.card = 4 := by decide +kernel
  have hF := h.ncard_tetrahedra_le {0, 1, 2} ⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp [T], by decide⟩ rfl
  have he : {t | t ∈ (complexOf (T : Set (Finset (Fin 6)))).faces ∧ t.card = 4 ∧
      ({0, 1, 2} : Finset (Fin 6)) ⊆ t} = (T : Set (Finset (Fin 6))) := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_coe]
    rw [← and_assoc, mem_tetrahedra_iff h4]
    exact ⟨And.left, fun hu => ⟨hu,
      (by decide +kernel : ∀ t ∈ T, ({0, 1, 2} : Finset (Fin 6)) ⊆ t) u hu⟩⟩
  rw [he, Set.ncard_coe_finset] at hF
  exact absurd hF (by decide +kernel)

/-- A row of tetrahedra whose last comes back to an edge of the first. -/
abbrev pinchedEdge : Finset (Finset (Fin 7)) :=
  {{0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {1, 4, 5, 6}, {0, 1, 5, 6}}

/-- Tetrahedra joined across triangles that pinch an edge do not form a pseudomanifold. -/
theorem not_isPseudomanifold_pinched_edge :
    ¬ IsPseudomanifold (complexOf (pinchedEdge : Set (Finset (Fin 7)))) := by
  intro h
  have h4 : ∀ t ∈ pinchedEdge, t.card = 4 := by decide +kernel
  have hs : ({0, 1, 2, 3} : Finset (Fin 7)) ∈ pinchedEdge := by simp [pinchedEdge]
  have ht : ({0, 1, 5, 6} : Finset (Fin 7)) ∈ pinchedEdge := by simp [pinchedEdge]
  have key : ∀ u ∈ pinchedEdge, ∀ w ∈ pinchedEdge, ∀ F ∈ u.powersetCard 3,
      ({0, 1} : Finset (Fin 7)) ⊆ F → F ⊆ w → u = w := by decide +kernel
  have hst := h.connected_at_edge {0, 1} ⟨⟨0, by simp⟩, _, hs, by decide⟩ rfl _
    ((mem_tetrahedra_iff h4).2 hs).1 rfl (by decide) _
    ((mem_tetrahedra_iff h4).2 ht).1 rfl (by decide)
  refine absurd ((eqvGen_mem (S := {{0, 1, 2, 3}}) (fun u w huw => ?_) hst).1 rfl :
    ({0, 1, 5, 6} : Finset (Fin 7)) = {0, 1, 2, 3}) (by decide)
  obtain ⟨hu, hu4, hw, hw4, F, hF, heF, hFu, hFw⟩ := huw
  rw [key u ((mem_tetrahedra_iff h4).1 ⟨hu, hu4⟩) w ((mem_tetrahedra_iff h4).1 ⟨hw, hw4⟩)
    F (mem_powersetCard.2 ⟨hFu, hF⟩) heF hFw]

/-- An endless row of tetrahedra, each glued to the next, is not a pseudomanifold. -/
theorem not_isPseudomanifold_infinite :
    ¬ IsPseudomanifold (complexOf (Set.range fun n : ℕ => Finset.Icc n (n + 3))) := by
  intro h
  refine Set.infinite_range_of_injective (f := fun n : ℕ => ({n} : Finset ℕ)) ?_
    (h.finite_faces.subset ?_)
  · exact fun a b hab => singleton_inj.1 hab
  · rintro _ ⟨n, rfl⟩
    exact ⟨singleton_nonempty _, _, ⟨n, rfl⟩, by simp⟩

/-- The order round a triangle: each corner is met by two consecutive runs, the one round the
least vertex across the start. -/
theorem rimPlace_order :
    let F : Finset (Fin 3) := {0, 1, 2}
    rimPlace F ({0, 1}, -7) < rimPlace F ({0, 1}, 7) ∧
      rimPlace F ({0, 1}, 7) < rimPlace F ({1, 2}, -7) ∧
      rimPlace F ({1, 2}, -7) < rimPlace F ({1, 2}, 7) ∧
      rimPlace F ({1, 2}, 7) < rimPlace F ({0, 2}, 7) ∧
      rimPlace F ({0, 2}, 7) < rimPlace F ({0, 2}, -7) := by
  decide +kernel

section Corners

variable {K : PreAbstractSimplicialComplex (Fin 3)} (P : ArcPattern K)

/-- Two arcs round the least vertex cannot cross. -/
theorem not_crossing_at_least (h : {0, 1, 2} ∈ K.faces)
    (hp : ({0, 1}, 0) ∈ P.points) (hq : ({0, 1}, 1) ∈ P.points)
    (h0 : P.partner {0, 1, 2} ({0, 1}, 0) = ({0, 2}, 1))
    (h1 : P.partner {0, 1, 2} ({0, 1}, 1) = ({0, 2}, 0)) : False := by
  have hc := P.not_crossing {0, 1, 2} ({0, 1}, 0) ({0, 1}, 1) ⟨h, rfl, hp, by decide⟩
    ⟨h, rfl, hq, by decide⟩
  rw [h0, h1] at hc
  exact absurd (hc (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- Two arcs round the greatest vertex cannot cross. -/
theorem not_crossing_at_greatest (h : {0, 1, 2} ∈ K.faces)
    (hp : ({1, 2}, 0) ∈ P.points) (hq : ({1, 2}, 1) ∈ P.points)
    (h0 : P.partner {0, 1, 2} ({1, 2}, 0) = ({0, 2}, 1))
    (h1 : P.partner {0, 1, 2} ({1, 2}, 1) = ({0, 2}, 0)) : False := by
  have hc := P.not_crossing {0, 1, 2} ({1, 2}, 0) ({1, 2}, 1) ⟨h, rfl, hp, by decide⟩
    ⟨h, rfl, hq, by decide⟩
  rw [h0, h1] at hc
  exact absurd (hc (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- Two returning arcs on one side cannot interleave. -/
theorem not_crossing_on_side (h : {0, 1, 2} ∈ K.faces)
    (hp : ({0, 2}, 2) ∈ P.points) (hq : ({0, 2}, 1) ∈ P.points)
    (h0 : P.partner {0, 1, 2} ({0, 2}, 2) = ({0, 2}, 0))
    (h1 : P.partner {0, 1, 2} ({0, 2}, 1) = ({0, 2}, -1)) : False := by
  have hc := P.not_crossing {0, 1, 2} ({0, 2}, 2) ({0, 2}, 1) ⟨h, rfl, hp, by decide⟩
    ⟨h, rfl, hq, by decide⟩
  rw [h0, h1] at hc
  exact absurd (hc (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end Corners

/-- The point of the `k`-th copy of the link of `v` on the edge from `v` to `w`. -/
abbrev linkPoint (v w : Fin 4) (k : ℤ) : Finset (Fin 4) × ℤ :=
  ({v, w}, if v < w then k else 3 - k)

/-- The arcs of two copies of each vertex link of a tetrahedron. -/
abbrev linkArcs : List (Finset (Fin 4) × (Finset (Fin 4) × ℤ) × (Finset (Fin 4) × ℤ)) :=
  ([(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 0, 2), (1, 0, 3), (1, 2, 3), (2, 0, 1), (2, 0, 3),
    (2, 1, 3), (3, 0, 1), (3, 0, 2), (3, 1, 2)] : List (Fin 4 × Fin 4 × Fin 4)).flatMap
      fun q => [({q.1, q.2.1, q.2.2}, linkPoint q.1 q.2.1 0, linkPoint q.1 q.2.2 0),
        ({q.1, q.2.1, q.2.2}, linkPoint q.1 q.2.1 1, linkPoint q.1 q.2.2 1)]

/-- Two nested copies of each of the four vertex links. -/
def links : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))) :=
  patternOf solid
    (((univ : Finset (Fin 4)).powersetCard 2) ×ˢ ({0, 1, 2, 3} : Finset ℤ)) linkArcs
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The weight of the eight links is twenty-four. -/
theorem weight_links : links.weight = 24 := by decide +kernel

/-- They meet each edge four times and nothing else. -/
theorem count_links : links.count {1, 3} = 4 ∧ links.count {1} = 0 := by decide +kernel

/-- Arcs round corners are normal. -/
theorem isNormal_links : links.IsNormal := by
  have key : ∀ F ∈ solid.biUnion (powersetCard 3), ∀ x ∈ links.points, x.1 ⊆ F →
      (links.partner F x).1 ≠ x.1 := by decide +kernel
  rintro F x ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩
  exact key F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x hx hxF

/-- Vertex links meet each edge once, so they are reduced. -/
theorem isReduced_links : links.IsReduced := by
  let f : Finset (Fin 4) × ℤ → Finset (Fin 4) × ℤ := fun x =>
    if x.2 ≤ 1 then (x.1.filter fun v => ∀ w ∈ x.1, v ≤ w, x.2)
    else (x.1.filter fun v => ∀ w ∈ x.1, w ≤ v, 3 - x.2)
  have key : ∀ F ∈ solid.biUnion (powersetCard 3), ∀ x ∈ links.points, x.1 ⊆ F →
      f (links.partner F x) = f x := by decide +kernel
  have inj : ∀ x ∈ links.points, ∀ y ∈ links.points, f x = f y → x.1 = y.1 → x = y := by
    decide +kernel
  intro t _ _ x hx y hy hxt hxy he
  refine inj x hx y hy ?_ he
  clear he hx hy hxt
  induction hxy with
  | rel a b hab =>
    obtain ⟨F, -, ⟨⟨-, u, hu, hFu⟩, h3, ha, haF⟩, rfl⟩ := hab
    exact (key F (mem_biUnion.2 ⟨u, hu, mem_powersetCard.2 ⟨hFu, h3⟩⟩) a ha haF).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Every pattern on a single tetrahedron is acyclic. -/
theorem isAcyclic_solid (P : ArcPattern (complexOf (solid : Set (Finset (Fin 4))))) :
    P.IsAcyclic := fun A hA =>
  ⟨{A}, fun B hB => by
    obtain rfl := mem_singleton.1 hB
    exact ⟨hA, {0, 1, 2, 3}, ⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, Subset.refl _⟩, rfl,
      fun a _ => (Subset.antisymm (subset_univ _) (by decide) :
        (univ : Finset (Fin 4)) = {0, 1, 2, 3}) ▸ subset_univ _⟩,
    fun a => by by_cases ha : a ∈ A <;> simp [filter_singleton, ha]⟩

/-- Two points of one edge joined by returning arcs in both of its triangles. -/
def returning : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))) :=
  patternOf solid {({0, 1}, 0), ({0, 1}, 1)}
    [({0, 1, 2}, ({0, 1}, 0), ({0, 1}, 1)), ({0, 1, 3}, ({0, 1}, 0), ({0, 1}, 1))]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Returning arcs are not normal. -/
theorem not_isNormal_returning : ¬ returning.IsNormal := fun h =>
  h {0, 1, 2} ({0, 1}, 0) ⟨⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, by decide⟩, rfl,
    by decide +kernel, by decide⟩ (by decide +kernel)

/-- Returning arcs are not reduced. -/
theorem not_isReduced_returning : ¬ returning.IsReduced := fun h =>
  absurd (h {0, 1, 2, 3} ⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, Subset.refl _⟩ rfl
    ({0, 1}, 0) (by decide +kernel) ({0, 1}, 1) (by decide +kernel) (by decide)
    (.rel _ _ ⟨{0, 1, 2}, by decide, ⟨⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, by decide⟩, rfl,
      by decide +kernel, by decide⟩, by decide +kernel⟩) rfl) (by decide)

/-- The weight and the counts of the returning pair. -/
theorem count_returning :
    returning.weight = 2 ∧ returning.count {0, 1} = 2 ∧ returning.count {2, 3} = 0 := by
  decide +kernel

/-- The closed normal curve of length eight on a tetrahedron. -/
def octagon : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))) :=
  patternOf solid
    {({0, 1}, 0), ({0, 1}, 1), ({2, 3}, 0), ({2, 3}, 1), ({0, 2}, 0), ({0, 3}, 0), ({1, 2}, 0),
      ({1, 3}, 0)}
    [({0, 1, 2}, ({0, 1}, 0), ({0, 2}, 0)), ({0, 1, 2}, ({0, 1}, 1), ({1, 2}, 0)),
      ({0, 1, 3}, ({0, 1}, 0), ({0, 3}, 0)), ({0, 1, 3}, ({0, 1}, 1), ({1, 3}, 0)),
      ({0, 2, 3}, ({0, 2}, 0), ({2, 3}, 0)), ({0, 2, 3}, ({0, 3}, 0), ({2, 3}, 1)),
      ({1, 2, 3}, ({1, 2}, 0), ({2, 3}, 0)), ({1, 2, 3}, ({1, 3}, 0), ({2, 3}, 1))]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The octagon is normal. -/
theorem isNormal_octagon : octagon.IsNormal := by
  have key : ∀ F ∈ solid.biUnion (powersetCard 3), ∀ x ∈ octagon.points, x.1 ⊆ F →
      (octagon.partner F x).1 ≠ x.1 := by decide +kernel
  rintro F x ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩
  exact key F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x hx hxF

/-- The octagon meets two edges twice on one curve, so it is not reduced. -/
theorem not_isReduced_octagon : ¬ octagon.IsReduced := by
  intro h
  have step : ∀ F ∈ solid.biUnion (powersetCard 3), ∀ x ∈ octagon.points, x.1 ⊆ F →
      ∀ y, octagon.partner F x = y → octagon.OnSameCurve {0, 1, 2, 3} x y := by
    intro F hF x hx hxF y hy
    obtain ⟨t, ht, hF⟩ := mem_biUnion.1 hF
    obtain ⟨hFt, h3⟩ := mem_powersetCard.1 hF
    obtain rfl := mem_singleton.1 ht
    exact .rel _ _ ⟨F, hFt, ⟨⟨card_pos.1 (by omega), _, ht, hFt⟩, h3, hx, hxF⟩, hy⟩
  have hxy : octagon.OnSameCurve {0, 1, 2, 3} ({0, 1}, 0) ({0, 1}, 1) :=
    .trans _ ({0, 3}, 0) _
      (step {0, 1, 3} (by decide +kernel) _ (by decide +kernel) (by decide) _
        (by decide +kernel))
      (.trans _ ({2, 3}, 1) _
        (step {0, 2, 3} (by decide +kernel) _ (by decide +kernel) (by decide) _
          (by decide +kernel))
        (.trans _ ({1, 3}, 0) _
          (step {1, 2, 3} (by decide +kernel) _ (by decide +kernel) (by decide) _
            (by decide +kernel))
          (step {0, 1, 3} (by decide +kernel) _ (by decide +kernel) (by decide) _
            (by decide +kernel))))
  exact absurd (h {0, 1, 2, 3} ⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, Subset.refl _⟩ rfl _
    (by decide +kernel) _ (by decide +kernel) (by decide) hxy rfl) (by decide)

/-- The link of the vertex `0` in the hollow tetrahedron. -/
def hollowLink : ArcPattern (complexOf (hollow : Set (Finset (Fin 4)))) :=
  patternOf hollow {({0, 1}, 0), ({0, 2}, 0), ({0, 3}, 0)}
    [({0, 1, 2}, ({0, 1}, 0), ({0, 2}, 0)), ({0, 1, 3}, ({0, 1}, 0), ({0, 3}, 0)),
      ({0, 2, 3}, ({0, 2}, 0), ({0, 3}, 0))]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Without the solid tetrahedron the link of a vertex is a cycle that bounds nothing. -/
theorem not_isAcyclic_hollowLink : ¬ hollowLink.IsAcyclic := by
  intro h
  let A := (hollow.biUnion fun F => (hollowLink.points.filter (·.1 ⊆ F)).image (F, ·))
  have key : ∀ a ∈ A, a.1.card = 3 ∧ a.2 ∈ hollowLink.points ∧ a.2.1 ⊆ a.1 ∧ a.1 ∈ hollow := by
    decide +kernel
  have hcl : ∀ a ∈ A, (a.1, hollowLink.partner a.1 a.2) ∈ A := by decide +kernel
  have hev : ∀ x ∈ hollowLink.points, Even {a ∈ A | a.2 = x}.card := by decide +kernel
  obtain ⟨𝓑, h𝓑, hA⟩ := h A (isCycle_mk (fun a ha => by
    obtain ⟨h3, hx, hxF, hF⟩ := key a ha
    exact ⟨⟨card_pos.1 (by omega), a.1, hF, Subset.refl _⟩, h3, hx, hxF⟩) hcl hev)
  have hempty : 𝓑 = ∅ := eq_empty_of_forall_notMem fun B hB => by
    obtain ⟨-, t, ⟨-, u, hu, htu⟩, ht, -⟩ := h𝓑 B hB
    have hle := card_le_card htu
    have h3 := (by decide +kernel : ∀ u ∈ hollow, u.card = 3) u (mem_coe.1 hu)
    rw [ht, h3] at hle
    omega
  have hmem : (({0, 1, 2}, ({0, 1}, 0)) :
      Finset (Fin 4) × Finset (Fin 4) × ℤ) ∈ A := by decide +kernel
  have := (hA _).1 hmem
  simp [hempty] at this

/-- The link of the vertex `0` in two tetrahedra on a triangle: a disc of two triangles. -/
def pairLink : ArcPattern (complexOf (pair : Set (Finset (Fin 5)))) :=
  patternOf pair {({0, 1}, 0), ({0, 2}, 0), ({0, 3}, 0), ({0, 4}, 0)}
    [({0, 1, 2}, ({0, 1}, 0), ({0, 2}, 0)), ({0, 1, 3}, ({0, 1}, 0), ({0, 3}, 0)),
      ({0, 2, 3}, ({0, 2}, 0), ({0, 3}, 0)), ({0, 1, 4}, ({0, 1}, 0), ({0, 4}, 0)),
      ({0, 2, 4}, ({0, 2}, 0), ({0, 4}, 0))]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- All ends of arcs of the link in two tetrahedra. -/
abbrev pairEnds : Finset (Finset (Fin 5) × Finset (Fin 5) × ℤ) :=
  (pair.biUnion (powersetCard 3)).biUnion fun F =>
    (pairLink.points.filter (·.1 ⊆ F)).image (F, ·)

/-- A subset of the ends, closed under arcs and even at every point, is a cycle. -/
theorem isCycle_pairLink {A : Finset (Finset (Fin 5) × Finset (Fin 5) × ℤ)} (h1 : A ⊆ pairEnds)
    (h2 : ∀ a ∈ A, (a.1, pairLink.partner a.1 a.2) ∈ A)
    (h3 : ∀ x ∈ pairLink.points, Even {a ∈ A | a.2 = x}.card) : pairLink.IsCycle A := by
  refine isCycle_mk (fun a ha => ?_) h2 h3
  obtain ⟨F, hF, h⟩ := mem_biUnion.1 (h1 ha)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 h
  obtain ⟨t, ht, hF⟩ := mem_biUnion.1 hF
  obtain ⟨hFt, hF3⟩ := mem_powersetCard.1 hF
  exact ⟨⟨card_pos.1 (hF3.symm ▸ Nat.succ_pos 2), t, ht, hFt⟩, hF3, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

set_option synthInstance.maxSize 1024 in
/-- The link in two tetrahedra is acyclic. -/
theorem isAcyclic_pairLink : pairLink.IsAcyclic := by
  intro A hA
  have hsub : A ⊆ pairEnds := fun a ha => by
    obtain ⟨⟨-, t, ht, hFt⟩, h3, hx, hxF⟩ := hA.1 a ha
    exact mem_biUnion.2 ⟨a.1, mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩,
      mem_image.2 ⟨a.2, mem_filter.2 ⟨hx, hxF⟩, rfl⟩⟩
  let C₁ := pairEnds.filter fun a => a.1 ⊆ {0, 1, 2, 3}
  let C₂ := pairEnds.filter fun a => a.1 ⊆ {0, 1, 2, 4}
  have key : ∀ S ∈ pairEnds.powerset, (∀ a ∈ S, (a.1, pairLink.partner a.1 a.2) ∈ S) →
      (∀ x ∈ pairLink.points, {a ∈ S | a.2 = x}.card % 2 = 0) →
      ∃ 𝓑 ∈ ({C₁, C₂} : Finset (Finset _)).powerset,
        ∀ a ∈ pairEnds, (a ∈ S ↔ {B ∈ 𝓑 | a ∈ B}.card % 2 = 1) := by decide +kernel
  obtain ⟨𝓑, h𝓑, hS⟩ := key A (mem_powerset.2 hsub) hA.2.1 fun x _ => Nat.even_iff.1 (hA.2.2 x)
  refine ⟨𝓑, fun B hB => ?_, fun a => ?_⟩
  · rcases mem_insert.1 (mem_powerset.1 h𝓑 hB) with rfl | hB'
    · exact ⟨isCycle_pairLink (filter_subset _ _) (by decide +kernel) (by decide +kernel),
        {0, 1, 2, 3}, ⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, Subset.refl _⟩, rfl,
        fun a ha => (mem_filter.1 ha).2⟩
    · obtain rfl := mem_singleton.1 hB'
      exact ⟨isCycle_pairLink (filter_subset _ _) (by decide +kernel) (by decide +kernel),
        {0, 1, 2, 4}, ⟨⟨0, by simp⟩, {0, 1, 2, 4}, by simp, Subset.refl _⟩, rfl,
        fun a ha => (mem_filter.1 ha).2⟩
  · by_cases ha : a ∈ pairEnds
    · exact (hS a ha).trans Nat.odd_iff.symm
    · have : {B ∈ 𝓑 | a ∈ B} = ∅ := filter_eq_empty_iff.2 fun B hB haB => ha (by
        rcases mem_insert.1 (mem_powerset.1 h𝓑 hB) with rfl | hB'
        · exact (mem_filter.1 haB).1
        · obtain rfl := mem_singleton.1 hB'
          exact (mem_filter.1 haB).1)
      simp only [this, card_empty, Nat.not_odd_zero, iff_false]
      exact fun h => ha (hsub h)

/-- Acyclicity needs sums: the long cycle of the link lies in neither tetrahedron. -/
theorem exists_isCycle_in_no_tetrahedron :
    ∃ A, pairLink.IsCycle A ∧ ∀ t ∈ pair, ∃ a ∈ A, ¬ a.1 ⊆ t :=
  ⟨pairEnds.filter fun a => a.1 ≠ {0, 1, 2},
    isCycle_pairLink (filter_subset _ _) (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩

/-- Where every face lies in a tetrahedron, reduced patterns are normal. -/
theorem isNormal_of_isReduced {K : PreAbstractSimplicialComplex V} (hK : IsPseudomanifold K)
    {P : ArcPattern K} (h : P.IsReduced) : P.IsNormal := by
  intro F x hx he
  obtain ⟨t, ht, ht4, hFt⟩ := hK.exists_tetrahedron F hx.1
  exact P.partner_ne F x hx (h t ht ht4 x hx.2.2.1 _ (P.partner_mem F x hx).2.2.1
    (hx.2.2.2.trans hFt) (.rel _ _ ⟨F, hFt, hx, rfl⟩) he.symm).symm

/-- A complex without edges carries only the empty pattern. -/
theorem weight_eq_zero_of_vertex
    (P : ArcPattern (complexOf (({{0}} : Finset (Finset (Fin 1))) : Set (Finset (Fin 1))))) :
    P.weight = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_)
  obtain ⟨-, h2⟩ := P.edge_mem x hx
  have : x.1.card ≤ Fintype.card (Fin 1) := card_le_univ x.1
  simp [h2] at this

/-- Nested arcs are possible round each of the three corners of a triangle. -/
theorem exists_nested : ∃ P : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))),
    (({0, 1}, 0) ∈ P.points ∧ ({0, 1}, 1) ∈ P.points ∧
      P.partner {0, 1, 2} ({0, 1}, 0) = ({0, 2}, 0) ∧
        P.partner {0, 1, 2} ({0, 1}, 1) = ({0, 2}, 1)) ∧
    (({0, 1}, 2) ∈ P.points ∧ ({0, 1}, 3) ∈ P.points ∧
      P.partner {0, 1, 2} ({0, 1}, 3) = ({1, 2}, 0) ∧
        P.partner {0, 1, 2} ({0, 1}, 2) = ({1, 2}, 1)) ∧
    (({1, 2}, 2) ∈ P.points ∧ ({1, 2}, 3) ∈ P.points ∧
      P.partner {0, 1, 2} ({1, 2}, 3) = ({0, 2}, 3) ∧
        P.partner {0, 1, 2} ({1, 2}, 2) = ({0, 2}, 2)) :=
  ⟨links, by decide +kernel⟩

/-- Some reduced normal pattern on the tetrahedron has weight twenty-four. -/
theorem exists_weight : ∃ P : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))),
    P.IsNormal ∧ P.IsReduced ∧ P.weight = 24 :=
  ⟨links, isNormal_links, isReduced_links, weight_links⟩

/-- The curve that separates the edge `{0, 1}` of a tetrahedron from the edge `{2, 3}`. -/
def quad : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))) :=
  patternOf solid {({0, 2}, 0), ({0, 3}, 0), ({1, 2}, 0), ({1, 3}, 0)}
    [({0, 1, 2}, ({0, 2}, 0), ({1, 2}, 0)), ({0, 1, 3}, ({0, 3}, 0), ({1, 3}, 0)),
      ({0, 2, 3}, ({0, 2}, 0), ({0, 3}, 0)), ({1, 2, 3}, ({1, 2}, 0), ({1, 3}, 0))]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The quadrilateral is normal. -/
theorem isNormal_quad : quad.IsNormal := by
  have key : ∀ F ∈ solid.biUnion (powersetCard 3), ∀ x ∈ quad.points, x.1 ⊆ F →
      (quad.partner F x).1 ≠ x.1 := by decide +kernel
  rintro F x ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩
  exact key F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x hx hxF

/-- The quadrilateral meets each of its four edges once, so it is reduced. -/
theorem isReduced_quad : quad.IsReduced := fun _ _ _ x hx y hy _ _ he =>
  (by decide +kernel : ∀ x ∈ quad.points, ∀ y ∈ quad.points, x.1 = y.1 → x = y) x hx y hy he

/-- The quadrilateral is one curve through two opposite edges. -/
theorem onSameCurve_quad : quad.OnSameCurve {0, 1, 2, 3} ({0, 2}, 0) ({1, 3}, 0) :=
  .trans _ ({0, 3}, 0) _
    (.rel _ _ ⟨{0, 2, 3}, by decide, ⟨⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, by decide⟩, rfl,
      by decide +kernel, by decide⟩, by decide +kernel⟩)
    (.rel _ _ ⟨{0, 1, 3}, by decide, ⟨⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, by decide⟩, rfl,
      by decide +kernel, by decide⟩, by decide +kernel⟩)

/-- Besides the triangles round the vertices a reduced pattern can have quadrilaterals: it may
meet four edges once, missing two opposite ones, and be normal. -/
theorem exists_isReduced_quad : ∃ P : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))),
    P.IsReduced ∧ P.IsNormal ∧ P.weight = 4 ∧ P.count {0, 1} = 0 ∧ P.count {2, 3} = 0 ∧
      P.count {0, 2} = 1 :=
  ⟨quad, isReduced_quad, isNormal_quad, by decide +kernel⟩

/-- A pattern can put two points on an edge, none of them on a vertex. -/
theorem exists_count : ∃ P : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))),
    P.weight = 2 ∧ P.count {0, 1} = 2 ∧ P.count {0} = 0 :=
  ⟨returning, by decide +kernel⟩

/-- Not every pattern is normal. -/
theorem exists_not_isNormal : ∃ P : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))),
    ¬ P.IsNormal :=
  ⟨returning, not_isNormal_returning⟩

/-- A normal pattern need not be reduced. -/
theorem exists_isNormal_not_isReduced :
    ∃ P : ArcPattern (complexOf (solid : Set (Finset (Fin 4)))), P.IsNormal ∧ ¬ P.IsReduced :=
  ⟨octagon, isNormal_octagon, not_isReduced_octagon⟩

/-- An acyclic pattern may have a cycle that lies in no single tetrahedron. -/
theorem exists_isAcyclic_long_cycle :
    ∃ P : ArcPattern (complexOf (pair : Set (Finset (Fin 5)))), P.IsAcyclic ∧
      ∃ A, P.IsCycle A ∧ ∀ t ∈ pair, ∃ a ∈ A, ¬ a.1 ⊆ t :=
  ⟨pairLink, isAcyclic_pairLink, exists_isCycle_in_no_tetrahedron⟩

/-- A pattern on the hollow tetrahedron can fail to be acyclic. -/
theorem exists_not_isAcyclic :
    ∃ P : ArcPattern (complexOf (hollow : Set (Finset (Fin 4)))), ¬ P.IsAcyclic :=
  ⟨hollowLink, not_isAcyclic_hollowLink⟩

end ArcPatternTest

end Export

/-
The polygons of a polygonal link and the components of its diagram.
-/
import Canon.Diagram.Polygonal
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Diagram.NextOnCircle
import Canon.Lemmas.Diagram.Polygon

/-!
# Components of a polygonal link and of its diagram

A family of vertex lists `v j`, `j : Fin k`, whose closed polygons are simple and pairwise
disjoint, draws a polygonal link with `k` components.  This file relates the number `k` of
polygons to the topology of the link and to the code of its diagram.

* `Diagram.polygonCarrier_eq_iUnion`: the link is the union of its polygons.
* `Diagram.isPolygonalLink_polygonCarrier`: it is a polygonal link with `k` components.
* `Diagram.isConnected_polygonCarrier_iff`: it is connected exactly when `k = 1`.
* `Diagram.PD.IsDiagramOfPolygons.loops_eq`, `Diagram.PD.IsDiagramOfPolygons.shadow_injOn`,
  `Diagram.PD.isDiagramOfPolygons_of_shadow_injOn`: the links with a diagram without crossings
  are those whose vertical projection is injective, and the diagram has one loop for each polygon.
* `Diagram.PD.IsDiagramOfPolygons.loops_lt`: a diagram with a crossing has fewer loops than the
  link has polygons.
* `Diagram.PD.IsDiagramOfPolygons.two_le_of_edge`: if both arcs leaving a crossing along one
  strand end on one strand of another crossing, the link has at least two polygons.
* `Diagram.eq_one_iff_of_ambientIsotopic`: ambient isotopic polygonal links are both knots or
  both not.
* `Diagram.PD.IsDiagramOfPolygons.eq_one_of_ambientIsotopic`: a polygonal link that is ambient
  isotopic to a link whose diagram is a single loop without crossings has one polygon.
-/

open Set

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

/-- The link drawn by a family of vertex lists is the union of the closed polygons of the
lists. -/
theorem polygonCarrier_eq_iUnion (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    polygonCarrier v = ⋃ j, Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  ext x
  simp only [polygonCarrier, mem_image, mem_iUnion]
  constructor
  · rintro ⟨⟨⟨j, i⟩, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨j, (i, s), ⟨mem_univ _, hs⟩, rfl⟩
  · rintro ⟨j, ⟨i, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(⟨j, i⟩, s), ⟨mem_univ _, hs⟩, rfl⟩

/-- If the polygons of a family are simple and pairwise disjoint, each of them is simple. -/
theorem injOn_polygonPath_of_injOn {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) (j : Fin k) :
    InjOn (Knot.polygonPath (v j)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨i', s'⟩ ⟨-, hs'⟩ hp
  have key := @h (⟨j, i⟩, s) ⟨mem_univ _, hs⟩ (⟨j, i'⟩, s') ⟨mem_univ _, hs'⟩ hp
  simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at key
  exact Prod.ext key.1 key.2

/-- If the polygons of a family are simple and pairwise disjoint, each of them is a polygonal
knot. -/
theorem isPolygonal_polygonPath_image
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) (j : Fin k) :
    Knot.IsPolygonal (Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1)) :=
  ⟨m j, v j, injOn_polygonPath_of_injOn h j, rfl⟩

/-- If the polygons of a family are simple and pairwise disjoint, two different ones have no
common point. -/
theorem disjoint_polygonPath_image {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) {j j' : Fin k} (hne : j ≠ j') :
    Disjoint (Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1))
      (Knot.polygonPath (v j') '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩ ⟨⟨i', s'⟩, ⟨-, hs'⟩, hp⟩
  have key := @h (⟨j', i'⟩, s') ⟨mem_univ _, hs'⟩ (⟨j, i⟩, s) ⟨mem_univ _, hs⟩ hp
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at key
  exact hne key.1.1.symm

/-- A family of `k` simple, pairwise disjoint closed polygons draws a polygonal link with `k`
components. -/
theorem isPolygonalLink_polygonCarrier
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    Knot.IsPolygonalLink (polygonCarrier v) k :=
  ⟨fun j => Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1),
    isPolygonal_polygonPath_image h, fun _ _ hne => disjoint_polygonPath_image h hne,
    polygonCarrier_eq_iUnion v⟩

/-- A link made of simple, pairwise disjoint closed polygons is connected exactly when it has one
polygon. -/
theorem isConnected_polygonCarrier_iff
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    IsConnected (polygonCarrier v) ↔ k = 1 := by
  constructor
  · intro hconn
    by_contra hk
    rcases Nat.lt_or_gt_of_ne hk with h0 | h2
    · -- no polygon: the link is empty
      obtain ⟨x, hx⟩ := hconn.nonempty
      rw [polygonCarrier_eq_iUnion, mem_iUnion] at hx
      obtain ⟨j, -⟩ := hx
      exact absurd j.2 (by omega)
    · -- two polygons: the first one and the union of the others separate the link
      have hpre := isPreconnected_closed_iff.1 hconn.isPreconnected
      let j0 : Fin k := ⟨0, by omega⟩
      let j1 : Fin k := ⟨1, h2⟩
      have hne : j1 ≠ j0 := by
        intro e
        have := congrArg Fin.val e
        simp [j0, j1] at this
      have hcl : ∀ j, IsClosed (Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1)) := fun j =>
        (isPolygonal_polygonPath_image h j).isClosed
      have hcl' : IsClosed (⋃ j ∈ ({j0}ᶜ : Set (Fin k)),
          Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1)) :=
        (Set.toFinite _).isClosed_biUnion fun j _ => hcl j
      have hsub : polygonCarrier v ⊆ Knot.polygonPath (v j0) '' (univ ×ˢ Ico (0 : ℝ) 1) ∪
          ⋃ j ∈ ({j0}ᶜ : Set (Fin k)), Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1) := by
        rw [polygonCarrier_eq_iUnion]
        intro x hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        by_cases e : j = j0
        · exact Or.inl (e ▸ hj)
        · exact Or.inr (mem_biUnion (show j ∈ ({j0}ᶜ : Set (Fin k)) from e) hj)
      have hmem : ∀ j, Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1) ⊆ polygonCarrier v := by
        intro j x hx
        rw [polygonCarrier_eq_iUnion]
        exact mem_iUnion.2 ⟨j, hx⟩
      have hne0 : (polygonCarrier v ∩
          Knot.polygonPath (v j0) '' (univ ×ˢ Ico (0 : ℝ) 1)).Nonempty := by
        obtain ⟨x, hx⟩ := (isPolygonal_polygonPath_image h j0).nonempty
        exact ⟨x, hmem j0 hx, hx⟩
      have hne1 : (polygonCarrier v ∩ ⋃ j ∈ ({j0}ᶜ : Set (Fin k)),
          Knot.polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1)).Nonempty := by
        obtain ⟨x, hx⟩ := (isPolygonal_polygonPath_image h j1).nonempty
        exact ⟨x, hmem j1 hx, mem_biUnion (show j1 ∈ ({j0}ᶜ : Set (Fin k)) from hne) hx⟩
      obtain ⟨x, -, hx0, hx1⟩ := hpre _ _ (hcl j0) hcl' hsub hne0 hne1
      simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop] at hx1
      obtain ⟨j, hj, hxj⟩ := hx1
      exact Set.disjoint_left.1 (disjoint_polygonPath_image h hj) hxj hx0
  · rintro rfl
    have : polygonCarrier v = Knot.polygonPath (v 0) '' (univ ×ˢ Ico (0 : ℝ) 1) := by
      rw [polygonCarrier_eq_iUnion]
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ => by rwa [Subsingleton.elim j 0] at hj, fun hx => ⟨0, hx⟩⟩
    rw [this]
    exact (isPolygonal_polygonPath_image h 0).isConnected

/-- The place of a parameter of a polygon lies in the period of that polygon. -/
theorem polygonPlace_mem_Ico (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) (hp : p.2 ∈ Ico (0 : ℝ) 1) :
    polygonPlace p ∈ Ico (0 : ℝ) ((m p.1.1 : ℝ) + 1) := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  have hi : ((i : ℕ) : ℝ) ≤ m j := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [polygonPlace, mem_Ico] at hp ⊢
  constructor <;> linarith [hp.1, hp.2]

/-- Two parameters of the same polygon at the same place are equal. -/
theorem eq_of_polygonPlace_eq {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) (hq : q.2 ∈ Ico (0 : ℝ) 1) (hj : p.1.1 = q.1.1)
    (h : polygonPlace p = polygonPlace q) : p = q := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain ⟨⟨j', i'⟩, s'⟩ := q
  obtain rfl : j = j' := hj
  simp only [polygonPlace, mem_Ico] at hp hq h
  have h1 : ((i : ℕ) : ℝ) < ((i' : ℕ) : ℝ) + 1 := by linarith [hp.1, hq.2]
  have h2 : ((i' : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by linarith [hq.1, hp.2]
  have h1' : (i : ℕ) < (i' : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (i' : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
  obtain rfl : i = i' := Fin.ext (by omega)
  obtain rfl : s = s' := by linarith
  rfl

/-- Two parameters of the same polygon whose places differ by a multiple of the period of the
polygon are equal. -/
theorem eq_of_polygonPlace_eq_add {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) (hq : q.2 ∈ Ico (0 : ℝ) 1) (hj : p.1.1 = q.1.1) {n : ℤ}
    (h : polygonPlace p = polygonPlace q + n * ((m p.1.1 : ℝ) + 1)) : p = q := by
  have hp' := polygonPlace_mem_Ico p hp
  have hq' := polygonPlace_mem_Ico q hq
  rw [← hj] at hq'
  have hT : (0 : ℝ) < (m p.1.1 : ℝ) + 1 := by positivity
  simp only [mem_Ico] at hp' hq'
  have hn : n = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith
  subst hn
  exact eq_of_polygonPlace_eq hp hq hj (by simpa using h)

namespace PD

variable {D : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- The diagram of a polygonal link has at most one loop for each polygon. -/
theorem IsDiagramOfPolygons.loops_le (h : D.IsDiagramOfPolygons v) : D.loops ≤ k := by
  obtain ⟨-, a, b, ε, -, -, -, -, hl⟩ := h
  rw [hl]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The diagram without crossings of a polygonal link has one loop for each polygon. -/
theorem IsDiagramOfPolygons.loops_eq (h : D.IsDiagramOfPolygons v) (h0 : D.numCrossings = 0) :
    D.loops = k := by
  obtain ⟨-, a, b, ε, -, -, -, -, hl⟩ := h
  have : IsEmpty (Fin D.numCrossings) := by
    rw [h0]
    infer_instance
  rw [hl, Finset.filter_true_of_mem fun j _ c => isEmptyElim c]
  simp

/-- If the diagram of a polygonal link has a crossing, it has fewer loops than the link has
polygons: some polygon passes through the crossing. -/
theorem IsDiagramOfPolygons.loops_lt (h : D.IsDiagramOfPolygons v) (hc : 0 < D.numCrossings) :
    D.loops < k := by
  obtain ⟨-, a, b, ε, -, -, -, -, hl⟩ := h
  rw [hl]
  have hlt : (Finset.univ.filter fun j : Fin k => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card <
      (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨(a ⟨0, hc⟩).1.1, Finset.mem_univ _, ?_⟩
    intro hmem
    exact ((Finset.mem_filter.1 hmem).2 ⟨0, hc⟩).1 rfl
  simpa using hlt

/-- A polygonal link whose diagram has no crossings has an injective vertical projection. -/
theorem IsDiagramOfPolygons.shadow_injOn (h : D.IsDiagramOfPolygons v)
    (h0 : D.numCrossings = 0) :
    InjOn (fun p => polygonShadow (polygonPoint v p)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  obtain ⟨-, a, b, ε, -, -, hall, -, -⟩ := h
  have : IsEmpty (Fin D.numCrossings) := by
    rw [h0]
    infer_instance
  intro p hp q hq hpq
  by_contra hne
  obtain ⟨c, -⟩ := hall p hp q hq hne hpq
  exact isEmptyElim c

/-- A family of `k` closed polygons whose vertical projection is injective has as its diagram
every code with no crossings and `k` loops. -/
theorem isDiagramOfPolygons_of_shadow_injOn (h0 : D.numCrossings = 0) (hl : D.loops = k)
    (hs : InjOn (fun p => polygonShadow (polygonPoint v p)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    D.IsDiagramOfPolygons v := by
  have : IsEmpty (Fin D.numCrossings) := by
    rw [h0]
    infer_instance
  refine ⟨fun p hp q hq hpq => hs hp hq (congrArg polygonShadow hpq), isEmptyElim, isEmptyElim,
    isEmptyElim, ?_, isEmptyElim, ?_, ?_, ?_⟩
  · rintro (c | c) <;> exact isEmptyElim c
  · intro p hp q hq hne hpq
    exact absurd (hs hp hq hpq) hne
  · rintro ⟨c, -⟩
    exact isEmptyElim c
  · rw [hl, Finset.filter_true_of_mem fun j _ c => isEmptyElim c]
    simp

/-- If the two arcs that leave a crossing `c` along the strand of its darts `0` and `2` both end
on the same strand of another crossing, then the polygon through that strand of `c` meets no
further passage, so the link has at least two polygons. -/
theorem IsDiagramOfPolygons.two_le_of_edge (h : D.IsDiagramOfPolygons v)
    {c c' : Fin D.numCrossings} (hc : c ≠ c') {i : ZMod 4} (h0 : D.edge (c, 0) = (c', i))
    (h2 : D.edge (c, 2) = (c', i + 2)) : 2 ≤ k := by
  obtain ⟨-, a, b, ε, hinj, hpass, -, hdart, -⟩ := h
  -- the passage of the crossing `c'` reached from both ends of the passage `a c`
  have hy : dartPassage a b (c', i + 2) = dartPassage a b (c', i) := by
    have hi : ∀ i : ZMod 4, (i + 2 = 0 ∨ i + 2 = 2) ↔ (i = 0 ∨ i = 2) := by decide
    simp only [dartPassage, hi i]
  have hy' : dartPassage a b (c', i) = a c' ∨ dartPassage a b (c', i) = b c' := by
    unfold dartPassage
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have d0 := (hdart (c, 0)).2.2
  have d2 := (hdart (c, 2)).2.2
  rw [h0, dartPassage_zero, dartDirection_zero] at d0
  rw [h2, hy, dartPassage_two, dartDirection_two] at d2
  -- the other passage of `c` lies on another polygon
  have hne : (b c).1.1 ≠ (a c).1.1 := by
    intro hj
    have hT : (0 : ℝ) < (m (a c).1.1 : ℝ) + 1 := by positivity
    have hxS : polygonPlace (a c) ∈
        polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (a c).1.1} :=
      ⟨a c, ⟨⟨c, Or.inl rfl⟩, rfl⟩, rfl⟩
    have hbS : polygonPlace (b c) ∈
        polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (a c).1.1} :=
      ⟨b c, ⟨⟨c, Or.inr rfl⟩, hj⟩, rfl⟩
    have key : (∃ n : ℤ, polygonPlace (b c) = polygonPlace (a c) + n * ((m (a c).1.1 : ℝ) + 1)) ∨
        ∃ n : ℤ, polygonPlace (b c) =
          polygonPlace (dartPassage a b (c', i)) + n * ((m (a c).1.1 : ℝ) + 1) := by
      rcases Int.units_eq_one_or (ε c) with he | he
      · rw [he] at d0 d2
        exact NextOnCircle.subset_of_both hT hxS d0 d2 hbS
      · have e1 : ((-1 : ℤˣ) : ℤ) = -1 := rfl
        have e2 : -((-1 : ℤˣ) : ℤ) = 1 := rfl
        rw [he, e1] at d0
        rw [he, e2] at d2
        exact NextOnCircle.subset_of_both hT hxS d2 d0 hbS
    have hbc := Ioo_subset_Ico_self (hpass c).2.1
    have hac := Ioo_subset_Ico_self (hpass c).1
    rcases key with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [← hj] at hn
      have e := eq_of_polygonPlace_eq_add hbc hac hj hn
      have := @hinj (Sum.inr c) (Sum.inl c) e
      simp at this
    · have hj' : (dartPassage a b (c', i)).1.1 = (a c).1.1 := by
        have := (hdart (c, 0)).1
        rwa [h0, dartPassage_zero] at this
      rw [← hj] at hn
      rcases hy' with e' | e'
      · rw [e'] at hn hj'
        have e := eq_of_polygonPlace_eq_add hbc (Ioo_subset_Ico_self (hpass c').1)
          (hj.trans hj'.symm) hn
        have := @hinj (Sum.inr c) (Sum.inl c') e
        simp at this
      · rw [e'] at hn hj'
        have e := eq_of_polygonPlace_eq_add hbc (Ioo_subset_Ico_self (hpass c').2.1)
          (hj.trans hj'.symm) hn
        have := @hinj (Sum.inr c) (Sum.inr c') e
        simp only [Sum.inr.injEq] at this
        exact hc this
  -- two different polygons
  by_contra hk
  have hk1 : k ≤ 1 := by omega
  exact hne (Fin.ext (by
    have h1 := (b c).1.1.2
    have h2 := (a c).1.1.2
    omega))

end PD

section Isotopy

variable {k' : ℕ} {m' : Fin k' → ℕ}

/-- A set ambient isotopic to a connected set is connected. -/
theorem isConnected_of_ambientIsotopic {M : Type*} [TopologicalSpace M] {K K' : Set M}
    (h : Knot.AmbientIsotopic K K') (hK : IsConnected K) : IsConnected K' := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  exact hK.image f f.continuous.continuousOn

/-- Two ambient isotopic links made of simple, pairwise disjoint closed polygons: the first is a
single polygon exactly when the second is. -/
theorem eq_one_iff_of_ambientIsotopic
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hv' : InjOn (polygonPoint v') (univ ×ˢ Ico (0 : ℝ) 1))
    (h : Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v')) : k = 1 ↔ k' = 1 := by
  rw [← isConnected_polygonCarrier_iff hv, ← isConnected_polygonCarrier_iff hv']
  exact ⟨isConnected_of_ambientIsotopic h, isConnected_of_ambientIsotopic h.symm⟩

/-- A polygonal link that is ambient isotopic to a link whose diagram is a single loop without
crossings consists of one polygon. -/
theorem PD.IsDiagramOfPolygons.eq_one_of_ambientIsotopic {D D' : PD}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : D.IsDiagramOfPolygons v) (h' : D'.IsDiagramOfPolygons v') (h0 : D'.numCrossings = 0)
    (h1 : D'.loops = 1) (hiso : Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v')) :
    k = 1 :=
  (eq_one_iff_of_ambientIsotopic h.1 h'.1 hiso).2 ((h'.loops_eq h0).symm.trans h1)

end Isotopy

end Diagram

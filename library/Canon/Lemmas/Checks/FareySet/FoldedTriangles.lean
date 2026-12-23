/-
Self-folded triangles of an ideal triangulation, seen in the surface.
-/
import Canon.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.PunctureFan
import Canon.QuantumTeichmuller.ClusterSeed

/-!
# Self-folded triangles in the surface

On a Farey set a self-folded triangle is a lifted face with two sides over one edge.  This file
shows that it is the self-folded triangle of the sources, which is a triangle in the surface: the
closure of a component of the complement of the arcs, two of whose three sides have the same image.

## Main definitions and results

* `Checks.FoldedTriangles.IsLift`: the triangulation on the Farey set is the lift of an ideal
  triangulation of the surface; there is one (`exists_isLift`).
* `Checks.FoldedTriangles.IsLift.isSelfFoldedTriangle_iff`: a face is self-folded exactly when two
  of its sides have the same image in the surface.
* `Checks.FoldedTriangles.IsLift.isFoldedEdge_iff`: an edge is folded exactly when a triangle of the
  surface has it as two of its sides.
* `Checks.FoldedTriangles.IsLift.edgeSet_enclosingEdge`: the edge which stands for a folded edge is
  the remaining side of that triangle.
* `Checks.FoldedTriangles.isFoldedEdge_iff_forall_label`: an edge is folded exactly when it is the
  only one that leads to some puncture.
* `Checks.FoldedTriangles.exists_turnsOnce`: the edge which stands for a folded edge is the loop
  around it.
* `Checks.FoldedTriangles.not_isSelfFoldedTriangle`: without punctures no triangle is self-folded.
-/

open Filter Topology

namespace Checks.FoldedTriangles

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F ι : Type*}

/-- The side `k` of the ideal triangle, from the vertex `k` to the vertex `k + 1`. -/
def idealSide (k : Fin 3) : Set Surface.idealTriangle :=
  {x | (x : Fin 3 → ℝ) (k + 2) = 0}

section Surface

variable (T₀ : Surface.IdealTriangulation S F ι)

/-- The image of a side of a triangle in the surface is the edge on which this side lies. -/
theorem image_idealSide (f : F) (k : Fin 3) :
    T₀.faceMap f '' idealSide k = T₀.edgeSet (T₀.side f k) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact T₀.faceMap_mem_edgeSet hx
  · rintro s ⟨f', k', x, hside, hx, rfl⟩
    by_cases h : (f', k') = (f, k)
    · rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨x, hx, rfl⟩
    · obtain ⟨y, hy, -, hys⟩ := Surface.IdealTriangulation.IsSidePoint.opposite h hside
        ⟨x, hx, rfl, rfl⟩
      exact ⟨y, hy, hys⟩

/-- Different edges are different arcs of the surface. -/
theorem edgeSet_injective : Function.Injective T₀.edgeSet := by
  intro i j h
  by_contra hne
  have h1 := T₀.edgeSet_disjoint hne
  rw [h, disjoint_self] at h1
  exact (T₀.edgeSet_nonempty j).ne_empty h1

end Surface

variable {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*}
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- The triangulation `T` on the Farey set is the lift of the ideal triangulation `T₀` of the
surface: `π` sends the corners of the lifted faces to those of the faces of `T₀`, the vertex `k` of
the face `f` being written `(f, k)`. -/
structure IsLift (T : IdealTriangulation G p cusp ι) (T₀ : Surface.IdealTriangulation S F ι)
    (π : C × C × C → F × Fin 3) : Prop where
  /-- The first side of a lifted corner is a lift of the edge on which its image lies. -/
  label_eq : ∀ v x y : C, IsCorner T.label v x y →
    T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)
  /-- The next corner of a face goes to the next corner. -/
  rotate : ∀ v x y : C, IsCorner T.label v x y →
    π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)
  /-- Every corner of a face of the surface has a lift. -/
  surjective : ∀ c : F × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c
  /-- Two lifts of one corner differ by a deck transformation. -/
  eq_iff : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
    (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))
  /-- The characteristic map of the face below a lifted corner has a lift to the universal cover
  which runs into the three cusps of this corner. -/
  exists_lift : ∀ v x y : C, IsCorner T.label v x y → ∃ L : Surface.idealTriangle → E,
    Continuous L ∧ (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (vertexFilter (π (v, x, y)).2) (cusp v) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 1)) (cusp x) ∧
      Tendsto L (vertexFilter ((π (v, x, y)).2 + 2)) (cusp y)

/-- Every triangulation on a Farey set is the lift of an ideal triangulation of the surface. -/
theorem exists_isLift (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3),
      IsLift T T₀ π := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  exact ⟨n, T₀, π, h1, h2, h3, h4, h5⟩

namespace IsLift

variable {T : IdealTriangulation G p cusp ι} {T₀ : Surface.IdealTriangulation S F ι}
  {π : C × C × C → F × Fin 3}

/-- The three sides of a lifted face are lifts of the three sides of the face below. -/
theorem label_sides (h : IsLift T T₀ π) {a b c : C} (hc : IsCorner T.label a b c) :
    T.label s(a, b) = some (T₀.side (π (a, b, c)).1 (π (a, b, c)).2) ∧
      T.label s(b, c) = some (T₀.side (π (a, b, c)).1 ((π (a, b, c)).2 + 1)) ∧
      T.label s(c, a) = some (T₀.side (π (a, b, c)).1 ((π (a, b, c)).2 + 2)) := by
  have h1 := h.rotate _ _ _ hc
  have h2 := h.rotate _ _ _ hc.rotate
  refine ⟨h.label_eq _ _ _ hc, ?_, ?_⟩
  · rw [h.label_eq _ _ _ hc.rotate, h1]
  · rw [h.label_eq _ _ _ hc.rotate.rotate, h2, h1]
    simp only [add_assoc]
    rfl

/-- **Self-folded triangles.**  The face spanned by the cusps `a`, `b`, `c` is self-folded exactly
when two different sides of the triangle below it have the same image in the surface. -/
theorem isSelfFoldedTriangle_iff (h : IsLift T T₀ π) {a b c : C} (hc : IsCorner T.label a b c) :
    T.IsSelfFoldedTriangle a b c ↔ ∃ k l : Fin 3, k ≠ l ∧
      T₀.faceMap (π (a, b, c)).1 '' idealSide k = T₀.faceMap (π (a, b, c)).1 '' idealSide l := by
  obtain ⟨h1, h2, h3⟩ := h.label_sides hc
  simp only [image_idealSide, (edgeSet_injective T₀).eq_iff]
  constructor
  · rintro ⟨-, -, -, -, hl⟩
    rw [h1, h2, h3] at hl
    simp only [Option.some.injEq] at hl
    rcases hl with hl | hl | hl
    exacts [⟨_, _, by simp, hl⟩, ⟨_, _, by simp, hl⟩, ⟨_, _, by simp, hl⟩]
  · rintro ⟨k, l, hkl, hl⟩
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_⟩
    rw [h1, h2, h3]
    simp only [Option.some.injEq]
    rcases (by decide : ∀ m k l : Fin 3, k ≠ l → (k = m ∧ l = m + 1) ∨ (k = m + 1 ∧ l = m + 2) ∨
      (k = m + 2 ∧ l = m) ∨ (l = m ∧ k = m + 1) ∨ (l = m + 1 ∧ k = m + 2) ∨ (l = m + 2 ∧ k = m))
      (π (a, b, c)).2 k l hkl with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl hl, Or.inr (Or.inl hl), Or.inr (Or.inr hl), Or.inl hl.symm,
      Or.inr (Or.inl hl.symm), Or.inr (Or.inr hl.symm)]

/-- A corner of a face between two sides on one edge lies below a corner of the lifted triangulation
between two lifts of this edge. -/
theorem exists_mem_cornerSet (h : IsLift T T₀ π) {f : F} {k : Fin 3} {i : ι}
    (h1 : T₀.side f k = i) (h2 : T₀.side f (k + 1) = i) :
    ∃ v x y : C, (v, x, y) ∈ T.cornerSet i i ∧ IsCorner T.label v x y ∧
      T.label s(x, y) = some (T₀.side f (k + 2)) := by
  obtain ⟨v, x, y, hc, hπ⟩ := h.surjective (f, k + 1)
  obtain ⟨l1, l2, l3⟩ := h.label_sides hc
  rw [hπ] at l1 l2 l3
  dsimp only at l1 l2 l3
  have e1 : k + 1 + 2 = k := (by decide : ∀ k : Fin 3, k + 1 + 2 = k) k
  have e2 : k + 1 + 1 = k + 2 := (by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2) k
  rw [h2] at l1
  rw [e2] at l2
  rw [e1, h1, Sym2.eq_swap] at l3
  exact ⟨v, x, y, ⟨hc.1, l1, l3, hc.2.2.1⟩, hc, l2⟩

/-- Of two different sides of a triangle one follows the other. -/
theorem exists_consecutive {side : Fin 3 → ι} {i : ι} {k l m : Fin 3} (hkl : k ≠ l) (hkm : k ≠ m)
    (hlm : l ≠ m) (hk : side k = i) (hl : side l = i) :
    ∃ j, side j = i ∧ side (j + 1) = i ∧ m = j + 2 := by
  rcases (by decide : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m →
    (l = k + 1 ∧ m = k + 2) ∨ (k = l + 1 ∧ m = l + 2)) k l m hkl hkm hlm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨k, hk, hl, rfl⟩, ⟨l, hl, hk, rfl⟩]

/-- **Folded edges.**  The edge `i` is folded exactly when some triangle of the surface has the arc
`i` as two of its sides. -/
theorem isFoldedEdge_iff (h : IsLift T T₀ π) (i : ι) :
    T.IsFoldedEdge i ↔ ∃ (f : F) (k l : Fin 3), k ≠ l ∧
      T₀.faceMap f '' idealSide k = T₀.edgeSet i ∧ T₀.faceMap f '' idealSide l = T₀.edgeSet i := by
  simp only [image_idealSide, (edgeSet_injective T₀).eq_iff]
  constructor
  · rintro ⟨⟨v, x, y⟩, hs, h1, h2, h3⟩
    dsimp only at hs h1 h2 h3
    have h2' : T.label s(y, v) = some i := by rw [Sym2.eq_swap]; exact h2
    have hc : IsCorner T.label v x y := ⟨hs, by rw [h1]; rfl, h3, by rw [h2']; rfl⟩
    obtain ⟨l1, -, l3⟩ := h.label_sides hc
    exact ⟨_, _, _, by simp, Option.some_injective _ (l1.symm.trans h1),
      Option.some_injective _ (l3.symm.trans h2')⟩
  · rintro ⟨f, k, l, hkl, hk, hl⟩
    obtain ⟨m, hkm, hlm⟩ : ∃ m : Fin 3, k ≠ m ∧ l ≠ m :=
      (by decide : ∀ k l : Fin 3, ∃ m, k ≠ m ∧ l ≠ m) k l
    obtain ⟨j, hj, hj', -⟩ := exists_consecutive hkl hkm hlm hk hl
    obtain ⟨v, x, y, hm, -⟩ := h.exists_mem_cornerSet hj hj'
    exact ⟨_, hm⟩

/-- **The edge which stands for a folded edge.**  If a triangle of the surface is folded along the
arc `i`, its remaining side is the edge which stands for `i`. -/
theorem edgeSet_enclosingEdge (h : IsLift T T₀ π) {i : ι} {f : F} {k l m : Fin 3} (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m) (hk : T₀.faceMap f '' idealSide k = T₀.edgeSet i)
    (hl : T₀.faceMap f '' idealSide l = T₀.edgeSet i) :
    T₀.edgeSet (T.enclosingEdge i) = T₀.faceMap f '' idealSide m := by
  rw [image_idealSide] at hk hl ⊢
  obtain ⟨j, hj, hj', rfl⟩ := exists_consecutive hkl hkm hlm (edgeSet_injective T₀ hk)
    (edgeSet_injective T₀ hl)
  obtain ⟨v, x, y, hm, -, he⟩ := h.exists_mem_cornerSet hj hj'
  rw [T.enclosingEdge_eq hm he]

/-- If no triangle of the surface is folded along the arc `i`, this edge stands for itself. -/
theorem enclosingEdge_eq_self (h : IsLift T T₀ π) {i : ι}
    (hi : ∀ (f : F) (k l : Fin 3), k ≠ l → T₀.faceMap f '' idealSide k = T₀.edgeSet i →
      T₀.faceMap f '' idealSide l ≠ T₀.edgeSet i) : T.enclosingEdge i = i := by
  refine T.enclosingEdge_of_not_isFoldedEdge fun h' => ?_
  obtain ⟨f, k, l, hkl, hk, hl⟩ := (h.isFoldedEdge_iff i).1 h'
  exact hi f k l hkl hk hl

end IsLift

variable (T : IdealTriangulation G p cusp ι)

/-- **The only edge at a puncture.**  An edge is folded exactly when it is the only edge that leads
to a certain puncture. -/
theorem isFoldedEdge_iff_forall_label (i : ι) :
    T.IsFoldedEdge i ↔ ∃ v : C, (∃ x, T.label s(v, x) = some i) ∧
      ∀ (x : C) (j : ι), T.label s(v, x) = some j → j = i := by
  have := T.isFareyAction
  constructor
  · rintro ⟨⟨v, x, y⟩, hs, h1, h2, h3⟩
    dsimp only at hs h1 h2 h3
    have hc : IsCorner T.label v x y :=
      ⟨hs, by rw [h1]; rfl, h3, by rw [Sym2.eq_swap, h2]; rfl⟩
    obtain ⟨g, hg, rfl, -⟩ := exists_turnsOnce_of_corner hc (h1.trans h2.symm)
    refine ⟨v, ⟨x, h1⟩, fun z j hz => ?_⟩
    have hvz : z ≠ v := (T.isEdge_of_label_eq_some hz).ne.symm
    obtain ⟨n, rfl | hn⟩ := hg.exists_between z hvz
    · have h4 := T.label_smul (g ^ n) s(v, x)
      rw [Sym2.map_mk, hg.zpow_smul, hz, h1] at h4
      exact Option.some_injective _ h4
    · -- the edge to `z` would cross a translate of the far side
      have h4 : T.IsEdge s(g ^ n • x, g ^ (n + 1) • x) := by
        have h5 := (T.isEdge_smul_iff (g ^ n)).2 h3
        rwa [← mul_smul, ← zpow_add_one] at h5
      have h6 : sbtw v (g ^ n • x) (g ^ (n + 1) • x) := by
        have h7 := (sbtw_smul_iff (g ^ n)).2 hg.sbtw
        rwa [hg.zpow_smul, ← mul_smul, ← zpow_add_one] at h7
      refine absurd ⟨_, _, z, v, rfl, rfl, hn, h6.cyclic_right⟩ (T.not_crosses _ _ h4 ?_)
      rw [Sym2.eq_swap, hz]
      rfl
  · rintro ⟨v, -, hv⟩
    obtain ⟨x, y, hc⟩ : ∃ x y, IsCorner T.label v x y := by
      obtain ⟨a, b, c, hc, rfl | rfl | rfl⟩ := exists_isCorner_of_cusp T.not_crosses
        T.finite_crosses T.exists_crosses T.exists_three v
      exacts [⟨_, _, hc⟩, ⟨_, _, hc.rotate⟩, ⟨_, _, hc.rotate.rotate⟩]
    have hlab : ∀ z, T.IsEdge s(v, z) → T.label s(v, z) = some i := fun z hz => by
      obtain ⟨j, hj⟩ := T.isEdge_iff_exists.mp hz
      rw [hj, hv z j hj]
    exact ⟨(v, x, y), hc.1, hlab x hc.2.1, hlab y (by rw [Sym2.eq_swap]; exact hc.2.2.2), hc.2.2.1⟩

/-- **The loop around a folded edge.**  A folded edge `i` leads to a puncture, below the cusp `v`,
and the edge which stands for it is the loop around it: if `g` turns once around `v` and the edge
lifts to the pair of `v` and `x`, the loop lifts to the pair of `x` and `g x`. -/
theorem exists_turnsOnce {i : ι} (h : T.IsFoldedEdge i) :
    ∃ (v x : C) (g : G), TurnsOnce g v x ∧ T.label s(v, x) = some i ∧
      T.label s(x, g • x) = some (T.enclosingEdge i) ∧ ∀ k : G, k • v ≠ x := by
  have := T.isFareyAction
  obtain ⟨⟨v, x, y⟩, hm⟩ := h
  obtain ⟨hs, h1, h2, h3⟩ := hm
  dsimp only at hs h1 h2 h3
  have hc : IsCorner T.label v x y := ⟨hs, by rw [h1]; rfl, h3, by rw [Sym2.eq_swap, h2]; rfl⟩
  obtain ⟨g, hg, rfl, hk⟩ := exists_turnsOnce_of_corner hc (h1.trans h2.symm)
  obtain ⟨j, hj⟩ := T.isEdge_iff_exists.mp h3
  exact ⟨v, x, g, hg, h1, by rw [T.enclosingEdge_eq ⟨hs, h1, h2, h3⟩ hj, hj], hk⟩

/-- **Marked points on the boundary.**  If every marked point lies on the boundary, so that every
cusp is an end of a lift of a boundary edge, no triangle is self-folded. -/
theorem not_isSelfFoldedTriangle
    (hP : ∀ c : C, ∃ x i, T.label s(c, x) = some i ∧ ¬ T.IsInnerEdge i) (a b c : C) :
    ¬ T.IsSelfFoldedTriangle a b c := by
  have := T.isFareyAction
  intro h
  obtain ⟨n, T₀, π, h₀⟩ := exists_isLift T
  have hc : IsCorner T.label a b c := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨k, l, hkl, he⟩ := (h₀.isSelfFoldedTriangle_iff hc).1 h
  obtain ⟨v, x, g, hg, -⟩ := exists_turnsOnce T
    ((h₀.isFoldedEdge_iff _).2 ⟨_, k, l, hkl, image_idealSide T₀ _ k, he ▸ image_idealSide T₀ _ k⟩)
  obtain ⟨y, i, hi, hni⟩ := hP v
  exact hni (T.isPunctureCusp_iff.1 hg.isPunctureCusp y i hi)

end Checks.FoldedTriangles

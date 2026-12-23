/-
Signings of normal colourings and signings of coloured gluings.
-/
import Canon.Export.Surface.Signing
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.KeyInequality

/-!
# Signings of colourings and of coloured gluings

A colouring of the edges of a triangulation by corner arcs is the same as a colour at each corner,
and the signings of the one are the signings of the other read through the labels of edges and
faces.

## Main results

* `Export.isCornerColouring_of_edgeSum`, `Export.cornerArcNumber_eq`
* `Export.isSigning_of_isColourSigning`, `Export.isDominatedColourSigning_of_isDominatedSigning`
-/

noncomputable section

open Finset

namespace Export

open Canon Canon.TriangleGluing

variable {E₀ F₀ E F : Type*} {G : TriangleGluing E₀ F₀} {eE : E₀ ≃ E} {eF : F₀ ≃ F}
  {side : F → Fin 3 → E} {c : F₀ × Fin 3 → ℕ} {col : E → ℕ}
  (hside : ∀ f k, eE (G.side f k) = side (eF f) k)
  (hc : G.IsCornerData fun l => (c l : ℤ))
  (hcol : ∀ e, G.edgeSum (fun l => (c l : ℤ)) e = col (eE e))

include hside hc hcol

/-- The colour of a side is the number of its places. -/
lemma col_side_eq_sideCount (f : F₀) (k : Fin 3) :
    col (side (eF f) k) = sideCount c (f, k) := by
  have h := hcol (G.side f k)
  rw [edgeSum_side hc (f, k), hside] at h
  simp only [sideCount]
  omega

/-- The colours of the sides of a face come from its corners. -/
lemma col_side_add (f : F₀) (k : Fin 3) :
    col (side (eF f) k) = c (f, k) + c (f, k + 2) ∧
      col (side (eF f) (k + 1)) = c (f, k + 1) + c (f, k) ∧
      col (side (eF f) (k + 2)) = c (f, k + 2) + c (f, k + 1) := by
  have h := col_side_eq_sideCount hside hc hcol f
  refine ⟨h k, ?_, ?_⟩
  · rw [h, sideCount, prevSide, add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero]
  · rw [h, sideCount, prevSide, add_assoc, show (2 : Fin 3) + 2 = 1 by decide]

/-- The number of arcs at a corner is its colour. -/
lemma cornerArcNumber_eq (f : F₀) (k : Fin 3) :
    cornerArcNumber side col (eF f) k = c (f, k) := by
  obtain ⟨h0, h1, h2⟩ := col_side_add hside hc hcol f k
  rw [cornerArcNumber, h0, h1, h2]
  omega

/-- A colour at each corner gives a colouring of the edges by corner arcs. -/
theorem isCornerColouring_of_edgeSum : IsCornerColouring side col := fun f k => by
  obtain ⟨f, rfl⟩ := eF.surjective f
  obtain ⟨h0, h1, h2⟩ := col_side_add hside hc hcol f k
  rw [h0, h1, h2]
  exact ⟨⟨c (f, k) + c (f, k + 1) + c (f, k + 2), by ring⟩, by omega⟩

omit hc hcol in
/-- A side lies on the boundary exactly when no other side has its label. -/
lemma isBoundarySide_iff (f : F₀) (k : Fin 3) :
    G.IsBoundarySide (f, k) ↔
      ∀ g l, side g l = side (eF f) k → g = eF f ∧ l = k := by
  rw [TriangleGluing.IsBoundarySide, IsBoundaryEdge, Set.ncard_eq_one]
  constructor
  · rintro ⟨a, ha⟩ g l hgl
    obtain ⟨g, rfl⟩ := eF.surjective g
    rw [← hside, ← hside, eE.apply_eq_iff_eq] at hgl
    have h1 : (g, l) = a := ha.subset (show (g, l) ∈ G.incidences (G.side f k) from hgl)
    have h2 : (f, k) = a := ha.subset (show (f, k) ∈ G.incidences (G.side f k) from rfl)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (h1.trans h2.symm)
    exact ⟨congrArg eF h3, h4⟩
  · intro h
    refine ⟨(f, k), Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun ⟨g, l⟩ hgl => ?_⟩⟩
    obtain ⟨h3, h4⟩ := h (eF g) l (by rw [← hside, ← hside]; exact congrArg eE hgl)
    exact Prod.ext (eF.injective h3) h4

variable {N : F → Fin 3 → ℕ → Prop} {K K' : F₀ × Fin 3 → ℕ → Prop}

/-- Compatible negative places which are positive on the boundary are glued and positive there. -/
lemma glue_and_boundary_of_isEdgeCompatible (h : IsEdgeCompatible side col N)
    (hp' : IsPositiveOnBoundary side col N) :
    (∀ a d, G.NextCorner a d → ∀ p < sideCount c a,
      (N (eF a.1) a.2 p ↔ N (eF (nextSide d).1) (nextSide d).2 (sideCount c a - 1 - p))) ∧
      ∀ a, G.IsBoundarySide a → ∀ p < sideCount c a, ¬N (eF a.1) a.2 p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, k⟩ ⟨g, l⟩ ⟨he, hne⟩ p hp
    have h1 := h (eF f) k (eF g) (l + 1) (by rw [← hside, ← hside]; exact congrArg eE he.symm)
      (fun e => hne (by
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
        exact Prod.ext (eF.injective e1).symm e2.symm))
      p (by rw [col_side_eq_sideCount hside hc hcol]; exact hp)
    rw [col_side_eq_sideCount hside hc hcol] at h1
    exact h1
  · rintro ⟨f, k⟩ hb p hp
    exact hp' (eF f) k ((isBoundarySide_iff hside f k).1 hb) p
      (by rw [col_side_eq_sideCount hside hc hcol]; exact hp)

/-- Glued negative places which are positive on the boundary are compatible. -/
lemma isEdgeCompatible_of_glue
    (hglue : ∀ a d, G.NextCorner a d → ∀ p < sideCount c a,
      (K a p ↔ K (nextSide d) (sideCount c a - 1 - p)))
    (hbd : ∀ a, G.IsBoundarySide a → ∀ p < sideCount c a, ¬K a p) :
    IsEdgeCompatible side col (fun f k => K (eF.symm f, k)) ∧
      IsPositiveOnBoundary side col fun f k => K (eF.symm f, k) := by
  refine ⟨fun f k g l he hne p hp => ?_, fun f k hb p hp => ?_⟩
  · obtain ⟨f, rfl⟩ := eF.surjective f
    obtain ⟨g, rfl⟩ := eF.surjective g
    rw [← hside, ← hside, eE.apply_eq_iff_eq] at he
    rw [col_side_eq_sideCount hside hc hcol] at hp ⊢
    simp only [Equiv.symm_apply_apply]
    have hn := hglue (f, k) (prevSide (g, l))
    rw [nextSide_prevSide] at hn
    refine hn ⟨?_, fun e => hne ?_⟩ p hp
    · simp only [prevSide, add_assoc, show (2 : Fin 3) + 1 = 0 by decide, add_zero]
      exact he.symm
    · simp only [prevSide, add_assoc, show (2 : Fin 3) + 1 = 0 by decide, add_zero] at e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      rfl
  · obtain ⟨f, rfl⟩ := eF.surjective f
    rw [col_side_eq_sideCount hside hc hcol] at hp
    simpa using hbd (f, k) ((isBoundarySide_iff hside f k).2 hb) p hp

/-- **A signing of the colouring is a signing of the coloured gluing.** -/
theorem isSigning_of_isColourSigning (h : IsColourSigning side col N)
    (hp : IsPositiveOnBoundary side col N) :
    G.IsSigning c fun a p => N (eF a.1) a.2 p := by
  obtain ⟨hg, hb⟩ := glue_and_boundary_of_isEdgeCompatible hside hc hcol h.2.1 hp
  refine ⟨hg, hb, ?_⟩
  rintro ⟨f, k⟩ j hj hN
  refine h.2.2 (eF f) k j (by rw [cornerArcNumber_eq hside hc hcol]; exact hj) ?_
  rw [col_side_eq_sideCount hside hc hcol]
  exact hN

open Classical in
/-- **A dominated signing of the coloured gluing is one of the colouring.** -/
theorem isDominatedColourSigning_of_isDominatedSigning (h : G.IsDominatedSigning c K K')
    (hchain : ∀ l, Relation.ReflTransGen (IsSimplePositiveMove (sideCount c l))
      ((range (sideCount c l)).filter (K l)) ((range (sideCount c l)).filter (K' l))) :
    IsDominatedColourSigning side col (fun f k => K (eF.symm f, k)) ∧
      IsPositiveOnBoundary side col fun f k => K (eF.symm f, k) := by
  obtain ⟨hE, hP⟩ := isEdgeCompatible_of_glue hside hc hcol h.glue h.boundary
  refine ⟨⟨isCornerColouring_of_edgeSum hside hc hcol, hE,
    fun f k => K' (eF.symm f, k), fun f k j hj hN => ?_, fun f k => ?_⟩, hP⟩
  · obtain ⟨f, rfl⟩ := eF.surjective f
    rw [cornerArcNumber_eq hside hc hcol] at hj
    simp only [Equiv.symm_apply_apply] at hN ⊢
    rw [col_side_eq_sideCount hside hc hcol] at hN
    exact h.out_of_in (f, k) j hj hN
  · obtain ⟨f, rfl⟩ := eF.surjective f
    simp only [negativePlaces, Equiv.symm_apply_apply, col_side_eq_sideCount hside hc hcol]
    exact hchain (f, k)

end Export

end

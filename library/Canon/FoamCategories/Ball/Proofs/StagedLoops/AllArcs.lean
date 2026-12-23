/-
All crossings and all arcs of a drawing as points of its link.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Places

/-!
# All crossings and all arcs

Every crossing of a drawing lies under a double point of its link, and every arc piece either
carries no dot or is placed at a point that is not double.  So a loop that is carried between
these points is carried with all crossings marked and all arc pieces tracked.

## Main results

* `FloerLinks.Sweep.exists_arcPoints`: the points that stand for all crossings and arcs.
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- An arc piece of thickness other than one has no dot. -/
theorem dotValue_eq_zero_of_isArcPiece {D : DrawnDiagram} (hD : D.IsUncoloured) {q : D.Piece}
    (hq : IsArcPiece q) (hthin : ¬ IsThinPiece D q) (x : Coloured N D) : dotValue x q = 0 := by
  have h0 : D.pieceThickness x.1 q = 0 := by
    rcases q with e | ⟨c, j⟩
    · have he : ¬ D.IsPlain e := fun he => hthin (isThinPiece_of_isPlain hD he)
      simp [DrawnDiagram.pieceThickness, he]
    · exact absurd (fun r => thickness_end hD r c
        (hq.elim Or.inl fun h => Or.inr (Or.inl h))) hthin
  rw [dotValue, Finset.card_eq_zero.1 (((isPieceColouring_pigments x).card q).trans h0),
    Finset.sum_empty, map_zero]

/-- **More pieces are tracked** if each of them is tracked already or has no dot at either end. -/
theorem IsCarriedIsotopy.extend {a : SameLink.Drawing L} {b : SameLink.Drawing L'}
    {α P Q : Type*} {m : α → Fin a.diagram.numCrossings} {m' : α → Fin b.diagram.numCrossings}
    {π : P → a.diagram.Piece} {π' : P → b.diagram.Piece} {ρ : Q → a.diagram.Piece}
    {ρ' : Q → b.diagram.Piece} {f : Link.Isotopy L L'}
    (h : IsCarriedIsotopy N k a b m m' π π' f)
    (hρ : ∀ q, (∃ p, π p = ρ q ∧ π' p = ρ' q) ∨
      (∀ x : Coloured N a.diagram, dotValue x (ρ q) = 0) ∧
        ∀ y : Coloured N b.diagram, dotValue y (ρ' q) = 0) :
    IsCarriedIsotopy N k a b m m' ρ ρ' f := by
  obtain ⟨F, ⟨g, hg, hmark, hslide⟩, hp, hS⟩ := h
  refine ⟨F, ⟨g, hg, hmark, fun q => ?_⟩, hp, hS⟩
  rcases hρ q with ⟨p, hp₁, hp₂⟩ | ⟨h₁, h₂⟩
  · exact hp₁ ▸ hp₂ ▸ hslide p
  · exact slidesTo_of_agree fun x y _ => (h₁ x).trans (h₂ y).symm

/-- A crossing lies under a double point. -/
theorem exists_point_of_crossing (a : SameLink.Drawing L) (c : Fin a.diagram.numCrossings) :
    ∃ x : Fin n × ℝ, IsDouble L (L x.1 x.2) ∧
      ∀ q, Placement.IsCrossPoint a.diagram c q → a.chart q = planeProj (L x.1 x.2) := by
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
  obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := Placement.isDouble_crossPoint a.draws hp
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
  exact ⟨(i, θ), ⟨mem_iUnion.2 ⟨i, θ, rfl⟩, y, hy, hxy.symm, ey.trans ex.symm⟩,
    fun q hq => by rw [Placement.crossPoint_unique hq hp, ex]⟩

/-- An arc piece of thickness one is placed at a point that is not double. -/
theorem exists_point_of_arcPiece (a : SameLink.Drawing L)
    {α : Type*} (m : α → Fin a.diagram.numCrossings) {q : a.diagram.Piece}
    (hq : IsArcPiece q) (hthin : IsThinPiece a.diagram q) :
    ∃ x : Fin n × ℝ, ¬ IsDouble L (L x.1 x.2) ∧
      IsPiecePlace a m q (planeProj (L x.1 x.2)) := by
  obtain ⟨e, he, hqe⟩ : ∃ e, a.diagram.IsPlain e ∧
      Relation.EqvGen (IsPassage m) q (.inl e) := by
    rcases q with e | ⟨c, j⟩
    · refine ⟨e, by_contra fun he => ?_, .refl _⟩
      have := hthin fun c => ⟨0, Nat.succ_pos _⟩
      simp [DrawnDiagram.pieceThickness, he] at this
    · obtain ⟨l, ht⟩ : ∃ l, a.diagram.pieceTail (.inr (c, j)) =
          a.diagram.tail (a.diagram.strand (c, l)) := by
        have hq : j = 0 ∨ j = 1 := hq
        rcases hq with rfl | rfl
        exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
      obtain ⟨g, hg, -⟩ := a.diagram.existsUnique_prev (a.diagram.strand (c, l))
      have hgp := (a.apart g _ hg.symm).resolve_right (a.diagram.not_isPlain_strand _)
      exact ⟨g, hgp, .symm _ _ (.rel _ _ (.meet (isThinPiece_of_isPlain a.uncoloured hgp) hthin
        (e := g) rfl (ht.trans hg.symm)))⟩
  obtain ⟨comp, u, H⟩ := exists_isTracing a.draws
  have hz : a.diagram.tail e ∈ freeSupport a.diagram :=
    plainSupport_subset_freeSupport (mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩)
  have hproj : planeProj (L (comp e) (u e 0)) = a.chart (a.diagram.tail e) := by
    simpa using H.proj e 0 (left_mem_Icc.2 zero_le_one)
  exact ⟨(comp e, u e 0),
    (planeProj_mem_image_freeSupport a).1 (hproj.symm ▸ mem_image_of_mem _ hz), e, he, hqe,
    a.diagram.tail e, left_mem_segment ℝ _ _,
    hproj.symm ▸ JoinedIn.refl (mem_image_of_mem _ hz)⟩

/-- **The points that stand for all crossings and all arcs**: a loop carried between them is
carried with all crossings marked and all arc pieces tracked. -/
theorem exists_arcPoints (a : SameLink.Drawing L) :
    ∃ (P : Type) (_ : Finite P) (M : Fin a.diagram.numCrossings → Fin n × ℝ) (τ : P → Fin n × ℝ),
      (∀ c, IsDouble L (L (M c).1 (M c).2)) ∧ (∀ p, ¬ IsDouble L (L (τ p).1 (τ p).2)) ∧
      ∀ f : Link.Isotopy L L, IsCarriedBetween N k f M M τ τ →
        ∃ (P' : Type) (π : P' → a.diagram.Piece),
          (∀ q, IsArcPiece q → ∃ p, π p = q) ∧ IsCarriedIsotopy N k a a id id π π f := by
  classical
  choose M hM hMq using exists_point_of_crossing a
  choose τ hτ hplace using fun p : {q : a.diagram.Piece // IsArcPiece q ∧
    IsThinPiece a.diagram q} => exists_point_of_arcPiece a id p.2.1 p.2.2
  refine ⟨_, inferInstance, M, τ, hM, hτ, fun f hf =>
    ⟨{q : a.diagram.Piece // IsArcPiece q}, Subtype.val,
    fun q hq => ⟨⟨q, hq⟩, rfl⟩, ?_⟩⟩
  have hpl : IsPlacedAt a id Subtype.val M τ := ⟨hMq, hplace⟩
  refine (hf hpl hpl).extend fun q => ?_
  by_cases h : IsThinPiece a.diagram q.1
  · exact .inl ⟨⟨q.1, q.2, h⟩, rfl, rfl⟩
  · exact .inr ⟨dotValue_eq_zero_of_isArcPiece a.uncoloured q.2 h,
      dotValue_eq_zero_of_isArcPiece a.uncoloured q.2 h⟩

end FloerLinks.Sweep

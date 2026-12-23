/-
Lifting a diagram of smooth points to dg algebras.
-/
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Diagrams of smooth points and smooth maps lift to the smooth dg points

When dg algebras model animated algebras, a diagram of points of a prestack indexed by a category,
with smooth maps at all its arrows and points that stay smooth under equivalences, is naturally
equivalent to a diagram of smooth dg points.

## Main results

* `DerivedGeometry.Prestack.isSmooth_of_areNaturallyEquivalent`
* `DerivedGeometry.Prestack.exists_lift_smoothPoints`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat (IsInvertibleEdge AreNaturallyEquivalent)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}}

/-- Naturally equivalent diagrams have, up to invertible edges at both ends, the same edges in
the homotopy category. -/
theorem exists_homMk_map_eq {X : SSet.{u + 1}} [Quasicategory X] {F G : K ⟶ X}
    (h : AreNaturallyEquivalent F G) {x y : K _⦋0⦌} (e : Edge x y) :
    ∃ (i : Edge (G.app _ x) (F.app _ x)) (j : Edge (F.app _ y) (G.app _ y)),
      IsInvertibleEdge i ∧ IsInvertibleEdge j ∧
        HomotopyCategory.homMk (V := (truncation 2).obj X) (e.map G).toTruncated =
          HomotopyCategory.homMk (V := (truncation 2).obj X) i.toTruncated ≫
            HomotopyCategory.homMk (V := (truncation 2).obj X) (e.map F).toTruncated ≫
              HomotopyCategory.homMk (V := (truncation 2).obj X) j.toTruncated := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hc : ∀ z, IsInvertibleEdge (InfinityCat.MapEdge.component H h₀ h₁ z) := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ H))) rfl (hH z)
  have hx : IsIso (HomotopyCategory.homMk (V := (truncation 2).obj X)
      (InfinityCat.MapEdge.component H h₀ h₁ x).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hc x))
  obtain ⟨i, hi⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (inv (HomotopyCategory.homMk (V := (truncation 2).obj X)
      (InfinityCat.MapEdge.component H h₀ h₁ x).toTruncated))
  have hinv : IsInvertibleEdge i := by
    refine (InfinityCat.isInvertibleEdge_iff_edge _).2
      ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_)
    rw [hi]
    infer_instance
  refine ⟨i, _, hinv, hc y, ?_⟩
  rw [hi, ← InfinityCat.homMk_component_square H h₀ h₁ e, IsIso.inv_hom_id_assoc]

/-- Naturally equivalent diagrams of algebras have the same smooth edges. -/
theorem isSmooth_of_areNaturallyEquivalent {F G : K ⟶ animatedAlgebras k}
    (h : AreNaturallyEquivalent F G) {x y : K _⦋0⦌} (e : Edge x y)
    (he : animatedAlgebras.IsSmooth (e.map F).edge) :
    animatedAlgebras.IsSmooth (e.map G).edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨i, j, hi, hj, hij⟩ := exists_homMk_map_eq h e
  exact animatedAlgebras.IsSmooth.of_homMk_eq hi hj hij he

/-- Naturally equivalent maps have equivalent values. -/
private theorem exists_invertible_edge {X : SSet.{u + 1}} {F G : K ⟶ X}
    (h : AreNaturallyEquivalent F G) (a : K _⦋0⦌) :
    ∃ e : Edge (F.app _ a) (G.app _ a), IsInvertibleEdge e := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨InfinityCat.MapEdge.component H h₀ h₁ a, InfinityCat.isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ H))) rfl (hH a)⟩

/-- **A diagram of smooth points and smooth maps lifts to the smooth dg points**, up to natural
equivalence. -/
theorem exists_lift_smoothPoints (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
    {J : Type (u + 1)} [SmallCategory J] (L : (nerve J : SSet.{u + 1}) ⟶ Y.points)
    (hpoint : ∀ (a : (nerve J : SSet.{u + 1}) _⦋0⦌) {y : Y.points _⦋0⦌}
      (e : Edge (L.app _ a) y), IsInvertibleEdge e → IsSmoothPoint Y y)
    (hedge : ∀ {a b : (nerve J : SSet.{u + 1}) _⦋0⦌} (e : Edge a b),
      animatedAlgebras.IsSmooth ((L ≫ Y.proj).app _ e.edge)) :
    ∃ j : (nerve J : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}),
      AreNaturallyEquivalent L (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y) := by
  obtain ⟨hX, hY, G, -, hG⟩ := isEquivalence_dgPoints_fst hT Y
  let l := L ≫ G
  have hl : AreNaturallyEquivalent (l ≫ dgPoints.point Y) L := by
    have := hG.comp_left L
    rwa [Category.comp_id, ← Category.assoc] at this
  have hl' := hl.symm
  have hr : Subcomplex.range l ≤ smoothPoints Y := by
    rintro d _ ⟨z, rfl⟩ e
    rw [← NatTrans.naturality_apply l e.op z]
    obtain ⟨a, ha⟩ : ∃ a : Edge ((nerve J : SSet.{u + 1}).δ 1 ((nerve J).map e.op z))
        ((nerve J : SSet.{u + 1}).δ 0 ((nerve J).map e.op z)),
        a.edge = (nerve J).map e.op z := ⟨Edge.mk' _, rfl⟩
    rw [← ha]
    refine ⟨?_, ?_, ?_⟩
    · rw [← δ_naturality_apply l, a.src_eq]
      obtain ⟨i, hi⟩ := exists_invertible_edge hl' ((nerve J).δ 1 ((nerve J).map e.op z))
      exact hpoint _ i hi
    · rw [← δ_naturality_apply l, a.tgt_eq]
      obtain ⟨i, hi⟩ := exists_invertible_edge hl' ((nerve J).δ 0 ((nerve J).map e.op z))
      exact hpoint _ i hi
    · exact isSmooth_of_areNaturallyEquivalent (hl'.comp_right Y.proj) a (hedge a)
  exact ⟨Subcomplex.lift l hr, by rw [← Category.assoc, Subcomplex.lift_ι]; exact hl'⟩

end DerivedGeometry.Prestack

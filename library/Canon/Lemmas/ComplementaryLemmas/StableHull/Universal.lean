import Canon.Lemmas.ComplementaryLemmas.StableHull.Hull
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare
import Canon.Lemmas.InfinityCat.Stable.CornerChange

/-!
# Universal exact triangles and equivalences

For a class of squares and a class of edges of an ∞-category there is a universal functor to a
stable ∞-category that takes the squares to exact triangles and the edges to equivalences. It is the
stable hull for all figures that every such functor takes to zero objects and pushout squares.

## Main results

* `ComplementaryLemmas.StableHull.exists_realization`
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  InfinityCat

noncomputable section

namespace ComplementaryLemmas.StableHull

variable {C D : SSet.{u}} (Q : Set (((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌)) (W : Set (C _⦋1⦌))

/-- The functor `z` takes the squares in `Q` to exact triangles and the edges in `W` to
equivalences. -/
def Realizes (z : C ⟶ D) : Prop :=
  (∀ N ∈ Q, IsExactTriangle D (((ihom _).map z).app _ N)) ∧ ∀ s ∈ W, IsEquivalenceEdge (z.app _ s)

/-- A square goes to an exact triangle when its lower left corner goes to a zero object and the
square to a pushout square. -/
theorem isExactTriangle_map_iff (hD : IsStableCategory D) (z : C ⟶ D)
    (N : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) : IsExactTriangle D (((ihom _).map z).app _ N) ↔
      IsExactFigure ((figures shape).map z ⟨true, SSet.yonedaEquiv.symm (squareCorner C N 0 1)⟩) ∧
        IsExactFigure ((figures shape).map z ⟨false, SSet.homOfVertex N⟩) := by
  have := hD.quasicategory
  rw [IsExactTriangle, squareCorner, InfinityCat.homOfVertex_map,
    isPullbackSquare_iff_isPushoutSquare_of_stable hD, isPushoutSquare_iff_isInitialExtension]
  refine and_congr_left' (iff_of_eq (congrArg (IsZeroVertex D) ?_))
  exact ((SSet.yonedaEquiv_comp _ z).trans (congrArg (z.app _) (Equiv.apply_symm_apply _ _))).symm

/-- Every edge is the lower side of a square whose upper side is an identity. A functor takes the
edge to an equivalence when it takes the square to a pushout square. -/
theorem exists_square_isEquivalenceEdge_iff [Quasicategory C] (s : C _⦋1⦌) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, ∀ {D : SSet.{u}} [Quasicategory D] (z : C ⟶ D),
      IsEquivalenceEdge (z.app _ s) ↔ IsInitialExtension squareSpan.ι (w ≫ z) := by
  obtain ⟨w, h₀, -, -, h₁⟩ := exists_square_of_homMk_eq (Edge.id _) (Edge.mk' s) (Edge.id _)
    (Edge.mk' s) rfl
  refine ⟨w, fun {D} _ z => ?_⟩
  have hs : IsEquivalenceEdge (z.app _ s) ↔ D.IsInvertibleEdge (z.app _ s) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk (Edge.mk' _)).symm
  have h₀' : D.IsInvertibleEdge ((w ≫ z).app _ (unitSquareEdge 0 0 1 0).edge) :=
    ⟨((Edge.InvStruct.invStructId _).map z).ofEq (congrArg (z.app _) h₀).symm⟩
  have h₁' : (w ≫ z).app _ (unitSquareEdge 0 1 1 1).edge = z.app _ s := congrArg (z.app _) h₁
  rw [hs, ← isPushoutSquare_iff_isInitialExtension, ← h₁']
  refine ⟨fun h => isPushoutSquare_of_invertible_horizontal _ fun a => ?_, fun h =>
    (SSet.isInvertibleEdge_iff_isIso_homMk _).2 (isIso_homMk_bottom (w ≫ z) h
      ((SSet.isInvertibleEdge_iff_isIso_homMk _).1 h₀'))⟩
  fin_cases a
  exacts [h₀', h]

/-- **The universal stable ∞-category with prescribed exact triangles and equivalences.** For a
class `Q` of squares and a class `W` of edges of an ∞-category `C` there is a functor to a stable
∞-category that realizes `Q` and `W`; each other such functor factors over it by an exact functor,
which is unique up to equivalence. -/
theorem exists_realization [Quasicategory C] : ∃ (F : SSet.{u}) (i : C ⟶ F), IsStableCategory F ∧
    Realizes Q W i ∧ ∀ {D : SSet.{u}}, IsStableCategory D →
      (∀ z : C ⟶ D, Realizes Q W z → ∃ G : F ⟶ D, SSet.IsExactFunctor G ∧ i ≫ G = z) ∧
      ∀ G G' : F ⟶ D, SSet.IsExactFunctor G → SSet.IsExactFunctor G' →
        Nonempty (hoObj (diagramVertex (i ≫ G)) ≅ hoObj (diagramVertex (i ≫ G'))) →
          Nonempty (hoObj (diagramVertex G) ≅ hoObj (diagramVertex G')) := by
  let X : Marked shape.{u} :=
    { left := {x : (figures shape).obj C // ∀ {D : SSet.{u}} (z : C ⟶ D), IsStableCategory D →
        Realizes Q W z → IsExactFigure ((figures shape).map z x)}
      right := C
      hom := ↾Subtype.val }
  obtain ⟨F, i, hF, hi, h⟩ := exists_universal X
  have := hF.quasicategory
  refine ⟨F, i, hF, ⟨fun N hN => (isExactTriangle_map_iff hF i N).2 ⟨?_, ?_⟩, fun s hs => ?_⟩,
    fun {D} hD => ⟨fun z hz => (h hD).1 z fun t => t.2 z hD hz, (h hD).2⟩⟩
  · exact hi ⟨_, fun z hD hz => ((isExactTriangle_map_iff hD z N).1 (hz.1 N hN)).1⟩
  · exact hi ⟨_, fun z hD hz => ((isExactTriangle_map_iff hD z N).1 (hz.1 N hN)).2⟩
  · obtain ⟨w, hw⟩ := exists_square_isEquivalenceEdge_iff s
    refine (hw i).2 (hi ⟨⟨false, w⟩, fun z hD hz => ?_⟩)
    have := hD.quasicategory
    exact (hw z).1 (hz.2 s hs)

end ComplementaryLemmas.StableHull

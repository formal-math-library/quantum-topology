import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Hull
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.ShapeFamilies
import Canon.Lemmas.InfinityCat.KanExtension.ContractionNerve
import Canon.Lemmas.InfinityCat.KanExtension.TerminalExtension

/-!
# Free families on the collage
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat InfinityCat.SectionKan

noncomputable section

namespace Checks.MoritaMapping

open OverInterval (hull toHull)

/-- The projection of the collage to the objects over the interval. -/
abbrev collageProj : nerve Collage.{u} ⟶ interval.{u} := nerveMap (Stage.proj _ _)

/-- The inert edges of the collage that do not go from an object at time `0` to an object at time
`1` with both ends. -/
def collageEdges : Set ((nerve Collage.{u}) _⦋1⦌) :=
  {e | collageProj.app _ e ∈ inertEdges.{u} ∧
    (((e : ComposableArrows Collage.{u} 1).obj 0).time =
        ((e : ComposableArrows Collage.{u} 1).obj 1).time ∨
      IsEnd ((e : ComposableArrows Collage.{u} 1).obj 1).obj)}

/-- The map from the hull at time `0`. -/
def fromHullArrow (x : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ) :
    (⟨op (hull x.unop), 0, fun _ => not_isEnd_hull _⟩ : Collage.{u}) ⟶
      ⟨x, 1, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩ :=
  ⟨(toHull x.unop).op, Fin.zero_le _, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)}

/-- A map on the collage is free if it sends the maps from the hulls to coCartesian edges. -/
def IsFree (p : C ⟶ NDelta.{u} (m + 1)) (F : nerve Collage.{u} ⟶ C) : Prop :=
  ∀ x, ¬ IsEnd x → IsCoCartesianEdge p (F.app _ (nerve.edgeMk (fromHullArrow.{u} x)).edge)

/-- The map from the hull, as an object of the gap part over an object at time `1`. -/
def belowHull (x : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ) :
    KanExtension.Below.{0, u} Collage.IsGap.{u}
      ⟨x, 1, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩ :=
  CostructuredArrow.mk (Y := (⟨⟨op (hull x.unop), 0, fun _ => not_isEnd_hull _⟩, Or.inl rfl⟩ :
    Collage.IsGap.{u}.FullSubcategory)) (fromHullArrow x)

/-- The hull is terminal in the gap part over an object with both ends. -/
def isTerminalBelowHull {x : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ} (hx : ¬ IsEnd x) :
    IsTerminal (belowHull x) := by
  have hs (s : KanExtension.Below.{0, u} Collage.IsGap.{u}
      ⟨x, 1, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩) : ¬ IsEnd s.left.obj.obj :=
    fun h => hx (h.of_hom s.hom.1)
  refine IsTerminal.ofUniqueHom (fun s => CostructuredArrow.homMk (ObjectProperty.homMk
    ⟨(existsUnique_hull (hs s) s.hom.1).choose,
      (s.left.property.resolve_right (hs s)).le,
      fun _ => (existsUnique_hull (hs s) s.hom.1).choose_spec.1.1⟩) ?_) fun s g => ?_
  · exact Stage.hom_ext (existsUnique_hull (hs s) s.hom.1).choose_spec.1.2
  · refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Stage.hom_ext ?_))
    refine (existsUnique_hull (hs s) s.hom.1).choose_spec.2 _ ⟨g.left.hom.2.2 rfl, ?_⟩
    exact congrArg Subtype.val (CostructuredArrow.w g)

/-- A free map has colimit cones at the objects outside the gap part. -/
theorem IsFree.isColimitOver [InnerFibration p] {F : nerve Collage.{u} ⟶ C} (hF : IsFree p F)
    {q : Collage.{u}} (hq : ¬ Collage.IsGap q) :
    NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone Collage.IsGap (ComposableArrows.mk₀ q)) ≫ F) := by
  obtain ⟨x, t, h⟩ := q
  obtain ⟨h₀, hx⟩ := not_or.1 hq
  obtain rfl : t = 1 := by
    have key : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
    exact key t h₀
  refine NerveCone.isColimitOver_of_isTerminal (isTerminalBelowHull hx)
    ((congrArg (fun e => IsCoCartesianEdge p (F.app _ e)) ?_).mpr (hF x hx))
  refine ComposableArrows.ext₁ rfl rfl (Stage.hom_ext ?_)
  exact (Category.comp_id (toHull x.unop).op).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end Checks.MoritaMapping

end

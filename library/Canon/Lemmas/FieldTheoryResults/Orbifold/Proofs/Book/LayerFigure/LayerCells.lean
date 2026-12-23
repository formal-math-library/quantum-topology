/-
The tetrahedra of the straight collar of the double.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerBends
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerPoles

/-!
# The tetrahedra of the straight collar of the double

The straight collar of the double consists of the cylinder of the flags under both roofs and, for
each triangle and sheet, one straight tetrahedron at the pole on the side of the triangle.

## Main definitions

* `FieldTheoryResults.Orbifold.SurfacePattern.coreIndex`: the tetrahedra under the roofs.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.cell_straightCollar_core`: the tetrahedra under the roofs.
* `FieldTheoryResults.Orbifold.doubleCollar_cases`, `exists_doubleCollar_layer`: the straight tetrahedra.
* `FieldTheoryResults.Orbifold.SurfacePattern.range_shrink_comp`: they fill the part under the roofs.
-/

open Set Function DefectTQFT
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S) (above below : S.carrier)

/-- The tetrahedra of the flags in the straight collar. -/
def coreIndex (b : Fin P.flagCylinder.card) : Fin (P.straightCollar above below).card :=
  P.layerIndex above (T := P.innerLayer below)
    (.inl (P.layerIndex below (T := P.flagCylinder) (.inl b)))

/-- A tetrahedron of the flags in the straight collar is moved under both roofs. -/
theorem cell_straightCollar_core (b : Fin P.flagCylinder.card) (y : stdSimplex ℝ (Fin 4)) :
    (P.straightCollar above below).cell (P.coreIndex above below b) y =
      P.shrink above (P.shrink below (P.flagCell b y)) := by
  show P.layerCell above false (T := P.innerLayer below)
    (P.layerIndex above (T := P.innerLayer below) (.inl _)) y = _
  rw [layerCell, Equiv.symm_apply_apply]
  show P.shrink above (P.layerCell below true (T := P.flagCylinder)
    (P.layerIndex below (T := P.flagCylinder) (.inl b)) y) = _
  rw [layerCell, Equiv.symm_apply_apply]
  rfl

/-- A tetrahedron of the outer layer. -/
theorem cell_straightCollar_outer (c : P.CornersAt above) (y : stdSimplex ℝ (Fin 4)) :
    (P.straightCollar above below).cell (P.layerIndex above (T := P.innerLayer below) (.inr c)) y =
      P.layerPoint false c.1 y := by
  show P.layerCell above false (T := P.innerLayer below)
    (P.layerIndex above (T := P.innerLayer below) (.inr c)) y = _
  rw [layerCell, Equiv.symm_apply_apply]
  rfl

/-- A tetrahedron of the inner layer. -/
theorem cell_straightCollar_inner (c : P.CornersAt below) (y : stdSimplex ℝ (Fin 4)) :
    (P.straightCollar above below).cell
        (P.layerIndex above (T := P.innerLayer below)
          (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c)))) y =
      P.shrink above (P.layerPoint true c.1 y) := by
  show P.layerCell above false (T := P.innerLayer below)
    (P.layerIndex above (T := P.innerLayer below) (.inl _)) y = _
  rw [layerCell, Equiv.symm_apply_apply]
  show P.shrink above (P.layerCell below true (T := P.flagCylinder)
    (P.layerIndex below (T := P.flagCylinder) (.inr c)) y) = _
  rw [layerCell, Equiv.symm_apply_apply]
  rfl

/-- The tetrahedra of the flags fill the part under the two roofs. -/
theorem range_shrink_comp :
    range (P.shrink above ∘ P.shrink below) =
      ⋃ b, range ((P.straightCollar above below).cell (P.coreIndex above below b)) := by
  refine Subset.antisymm ?_ (iUnion_subset fun b => ?_)
  · rintro _ ⟨p, rfl⟩
    obtain ⟨b, y, rfl⟩ := P.flagCell_surjective p
    exact mem_iUnion.2 ⟨b, y, P.cell_straightCollar_core above below b y⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨P.flagCell b y, (P.cell_straightCollar_core above below b y).symm⟩

end SurfacePattern

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- Whether a tetrahedron of the straight collar of the double is one of the flags. -/
def IsCollarCore (t : Fin (doubleCollar hδ hK).card) : Prop :=
  t ∈ range ((doublePattern hδ hK).coreIndex (doublePole g δ true) (doublePole g δ false))

/-- **The straight tetrahedra**: every other one is a straight tetrahedron over a triangle on a
sheet, at the pole on the side of the triangle. -/
theorem doubleCollar_cases (t : Fin (doubleCollar hδ hK).card) (ht : ¬ IsCollarCore hδ hK t) :
    ∃ x c, ∀ y, (doubleCollar hδ hK).cell t y =
      (doublePattern hδ hK).layerPoint (!regionAbove x)
        (doubleIndex g (x, c), poleIdx (regionAbove x)) y := by
  obtain ⟨u, rfl⟩ := ((doublePattern hδ hK).layerIndex (doublePole g δ true)
    (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))).surjective t
  rcases u with t | a
  · obtain ⟨u, rfl⟩ := ((doublePattern hδ hK).layerIndex (doublePole g δ false)
      (T := (doublePattern hδ hK).flagCylinder)).surjective t
    rcases u with b | a
    · exact absurd ⟨b, rfl⟩ ht
    · obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
      refine ⟨x, c, fun y => ?_⟩
      rw [hx]
      exact ((doublePattern hδ hK).cell_straightCollar_inner _ _ a y).trans
        ((doublePattern_shrink_layerPoint hδ hK a y).trans
          (congrArg (fun p => (doublePattern hδ hK).layerPoint true p y) ha))
  · obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
    refine ⟨x, c, fun y => ?_⟩
    rw [hx]
    exact ((doublePattern hδ hK).cell_straightCollar_outer _ _ a y).trans
      (congrArg (fun p => (doublePattern hδ hK).layerPoint false p y) ha)

/-- Every triangle on every sheet has one. -/
theorem exists_doubleCollar_layer (x : RegionIndex g) (c : Bool) :
    ∃ t, ¬ IsCollarCore hδ hK t ∧ ∀ y, (doubleCollar hδ hK).cell t y =
      (doublePattern hδ hK).layerPoint (!regionAbove x)
        (doubleIndex g (x, c), poleIdx (regionAbove x)) y := by
  have hp := doublePattern_vertex_pole hδ hK x c
  rcases hx : regionAbove x with _ | _
  · let a : (doublePattern hδ hK).CornersAt (doublePole g δ false) :=
      ⟨(doubleIndex g (x, c), poleIdx false), by rw [← hx]; exact hp⟩
    refine ⟨(doublePattern hδ hK).layerIndex (doublePole g δ true)
      (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))
      (.inl ((doublePattern hδ hK).layerIndex (doublePole g δ false)
        (T := (doublePattern hδ hK).flagCylinder) (.inr a))), ?_,
      fun y => ((doublePattern hδ hK).cell_straightCollar_inner _ _ a y).trans
        (doublePattern_shrink_layerPoint hδ hK a y)⟩
    rintro ⟨b, hb⟩
    exact absurd (((doublePattern hδ hK).layerIndex _).injective
      (Sum.inl.inj (((doublePattern hδ hK).layerIndex _).injective hb))) Sum.inl_ne_inr
  · let a : (doublePattern hδ hK).CornersAt (doublePole g δ true) :=
      ⟨(doubleIndex g (x, c), poleIdx true), by rw [← hx]; exact hp⟩
    refine ⟨(doublePattern hδ hK).layerIndex (doublePole g δ true)
      (T := (doublePattern hδ hK).innerLayer (doublePole g δ false)) (.inr a), ?_,
      fun y => (doublePattern hδ hK).cell_straightCollar_outer _ _ a y⟩
    rintro ⟨b, hb⟩
    exact absurd (((doublePattern hδ hK).layerIndex _).injective hb) Sum.inl_ne_inr

/-- The centre of a face between two straight tetrahedra, or of a free one, is off the part under
the roofs. -/
theorem doubleCollar_faceMap_notMem {a : Fin (doubleCollar hδ hK).card × Fin 4}
    (ha : ¬ IsCollarCore hδ hK a.1)
    (hm : ∀ b, (doubleCollar hδ hK).mate a = some b → ¬ IsCollarCore hδ hK b.1) :
    (doubleCollar hδ hK).faceMap a 0 ∉
      range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
        (doublePattern hδ hK).shrink (doublePole g δ false)) := by
  rw [SurfacePattern.range_shrink_comp]
  intro h
  obtain ⟨b, hb⟩ := mem_iUnion.1 h
  exact faceMap_notMem_range (doubleCollar hδ hK) (fun e => ha ⟨b, e⟩)
    (fun d hd e => hm d hd ⟨b, e⟩) hb

end FieldTheoryResults.Orbifold

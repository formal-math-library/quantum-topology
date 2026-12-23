import Canon.CobordismGeneral.Generation.Proofs.Legs.LineStagesNatural
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineSweep
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarLinks

/-!
# The links from natural line data to straight data

Line data over the simplices of the star part which agree on faces and keep the sign of the slope
go by growing, raising, following, straightening and normalising to standard data with a straight
fold.  Each of these stages is a link, as it changes neither the profile nor the last two
intervals.  So a path of links to the families of such data gives a straightening, to straight data
whose last vectors are orthogonal to the others.

## Main definitions

* `CobordismGeneral.Generation.axisStarPart`: the star part with the condition along the axis.
* `CobordismGeneral.Generation.IsLineFamily`: natural line data over the star part.

## Main results

* `CobordismGeneral.Generation.IsLineFamily.starLink`: stages over line data are links.
* `CobordismGeneral.Generation.IsLineFamily.transGen_normalised`: the five stages as links.
* `CobordismGeneral.Generation.IsLineFamily.exists_isStarStraightening`: the straightening.
-/

open CategoryTheory Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open Relation (TransGen)
open scoped Matrix unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ}

/-- The star part with the condition along the axis. -/
abbrev axisStarPart (p : Fin (j + 2)) (d : Local.Index (j + 2)) :
    ((fieldBord (labelType (j + 2))).obj d).Subcomplex :=
  starPart p (fun J : CriticalData (j + 1 + 1) ↦
    J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d

variable {p : Fin (j + 2)} {d : Local.Index (j + 2)}

/-- **Natural line data over the star part**, with the signs of the slope of the given chart. -/
structure IsLineFamily
    (Y : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
      LineData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card p) : Prop where
  /-- They are line data of a star. -/
  line : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L), IsLineData (Y x)
  /-- They agree on faces. -/
  face : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (axisStarPart p d : SSet.{0}).obj L),
    Y ((axisStarPart p d : SSet.{0}).map f x) = (Y x).comap (Canon.TopologicalSimplex.map f.unop)
  /-- Without critical points in the given chart there are none. -/
  rise : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L) (s),
    (∀ X ∈ (starChart x).foldSet s, deriv (fun Z ↦ (starChart x).profile (Z, s)) X ≠ 0) →
      ∀ X ∈ spanFold (lastTwoGrid (Y x).grid) (Y x).profile s,
        deriv (fun Z ↦ (Y x).profile (Z, s)) X ≠ 0
  /-- Where the given chart descends the fold does. -/
  fall : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L) (s),
    (∃ X ∈ (starChart x).foldSet s, deriv (fun Z ↦ (starChart x).profile (Z, s)) X < 0) →
      ∃ X ∈ spanFold (lastTwoGrid (Y x).grid) (Y x).profile s,
        deriv (fun Z ↦ (Y x).profile (Z, s)) X < 0

namespace IsLineFamily

variable {Y : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
    LineData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card p}
  (hY : IsLineFamily Y)

/-- The families of line data. -/
def values : StarValues p
    (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d :=
  fun L x ↦ (hY.line x).family (a := L.unop) (ContinuousMap.id _)

include hY

/-- **A stage over line data is a link**: data over a time which agree on faces and have the
profile and the last two intervals of the line data. -/
theorem starLink {Z : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
      LineData (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card p}
    (hZ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L), IsLineData (Z x))
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (axisStarPart p d : SSet.{0}).obj L),
      Z ((axisStarPart p d : SSet.{0}).map f x) =
        (Z x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)))
    (hμ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      (Z x).profile = fun z ↦ (Y x).profile (z.1, z.2.1))
    (hD : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      lastTwoGrid (Z x).grid = (lastTwoGrid (Y x).grid).comap ContinuousMap.fst) :
    StarLink
      (fun L x ↦ ((hZ x).comap (atTime 0)).family (a := L.unop) (ContinuousMap.id _) :
        StarValues p
          (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d)
      fun L x ↦ ((hZ x).comap (atTime 1)).family (a := L.unop) (ContinuousMap.id _) := by
  refine ⟨lineSweep hZ hface, keepsStarClasses_lineSweep hZ hface (fun L x q hno X hX ↦ ?_)
    (fun L x q hneg ↦ ?_),
    fun L x ↦ ((hZ x).family_comap (atTime 0) (a := L.unop) (ContinuousMap.id _)).symm,
    fun L x ↦ ((hZ x).family_comap (atTime 1) (a := L.unop) (ContinuousMap.id _)).symm⟩
  · rw [hD, hμ] at hX
    rw [hμ]
    exact hY.rise x q.1 hno X hX
  · obtain ⟨X, hX, hd⟩ := hY.fall x q.1 hneg
    refine ⟨X, ?_, ?_⟩
    · rw [hD, hμ]
      exact hX
    · rw [hμ]
      exact hd

/-- A stage of line data which commutes with pulling back agrees on faces along natural line
data. -/
theorem stage_face
    {S : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ ⦃X : LineData (Canon.TopologicalSimplex L.unop.len)
      (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card p⦄, IsLineData X →
        LineData (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
          (Bridge.toCanonGamma.obj d.1).card p}
    (hS : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') ⦃X⦄ (h : IsLineData X)
      (h' : IsLineData (X.comap (Canon.TopologicalSimplex.map f.unop))), S (L := L') h' =
        (S h).comap ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)))
    ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (axisStarPart p d : SSet.{0}).obj L) :
    S (hY.line ((axisStarPart p d : SSet.{0}).map f x)) =
      (S (hY.line x)).comap
        ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)) := by
  generalize hY.line ((axisStarPart p d : SSet.{0}).map f x) = h'
  revert h'
  rw [hY.face f x]
  exact hS f (hY.line x)

/-- **Growing, raising, following, straightening and normalising prolong a path of links** from
natural line data to their normalised data. -/
theorem transGen_normalised
    (h : TransGen StarLink (fun _ x ↦ x.1 : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d)
      hY.values) :
    TransGen StarLink (fun _ x ↦ x.1 : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d)
      fun L x ↦ ((hY.line x).isLineData_normalising.comap (atTime 1)).family (a := L.unop)
        (ContinuousMap.id _) := by
  have hG := hY.starLink (fun _ x ↦ (hY.line x).isLineData_growing)
    (hY.stage_face (S := fun _ _ h ↦ h.growing) fun _ _ _ _ h h' ↦ h.growing_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_growingRate
  have hR := hY.starLink (fun _ x ↦ (hY.line x).isLineData_raising)
    (hY.stage_face (S := fun _ _ h ↦ h.raising) fun _ _ _ _ h h' ↦ h.raising_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have hF := hY.starLink (fun _ x ↦ (hY.line x).isLineData_following)
    (hY.stage_face (S := fun _ _ h ↦ h.following) fun _ _ _ _ h h' ↦ h.following_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have hS := hY.starLink (fun _ x ↦ (hY.line x).isLineData_straightening)
    (hY.stage_face (S := fun _ _ h ↦ h.straightening) fun _ _ _ _ h h' ↦
      h.straightening_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have hN := hY.starLink (fun _ x ↦ (hY.line x).isLineData_normalising)
    (hY.stage_face (S := fun _ _ h ↦ h.normalising) fun _ _ _ _ h h' ↦ h.normalising_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have e₀ : (fun L x ↦ ((hY.line x).isLineData_growing.comap (atTime 0)).family (a := L.unop)
      (ContinuousMap.id _) : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d) =
      hY.values :=
    funext fun L ↦ funext fun x ↦ (hY.line x).family_congr _ (hY.line x).growing_start _
  rw [← e₀] at h
  have h₁ := h.tail hG
  rw [show (fun L x ↦ ((hY.line x).isLineData_growing.comap (atTime 1)).family (a := L.unop)
      (ContinuousMap.id _) : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d) = _
    from funext fun L ↦ funext fun x ↦ (((hY.line x).isLineData_growing.comap _).family_congr
      ((hY.line x).isLineData_raising.comap (atTime 0)) (hY.line x).raising_start _).symm] at h₁
  have h₂ := h₁.tail hR
  rw [show (fun L x ↦ ((hY.line x).isLineData_raising.comap (atTime 1)).family (a := L.unop)
      (ContinuousMap.id _) : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d) = _
    from funext fun L ↦ funext fun x ↦ (((hY.line x).isLineData_raising.comap _).family_congr
      ((hY.line x).isLineData_following.comap (atTime 0)) (hY.line x).following_start _).symm]
    at h₂
  have h₃ := h₂.tail hF
  rw [show (fun L x ↦ ((hY.line x).isLineData_following.comap (atTime 1)).family (a := L.unop)
      (ContinuousMap.id _) : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d) = _
    from funext fun L ↦ funext fun x ↦ (((hY.line x).isLineData_following.comap _).family_congr
      ((hY.line x).isLineData_straightening.comap (atTime 0))
      (hY.line x).straightening_start _).symm] at h₃
  have h₄ := h₃.tail hS
  rw [show (fun L x ↦ ((hY.line x).isLineData_straightening.comap (atTime 1)).family (a := L.unop)
      (ContinuousMap.id _) : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d) = _
    from funext fun L ↦ funext fun x ↦ (((hY.line x).isLineData_straightening.comap _).family_congr
      ((hY.line x).isLineData_normalising.comap (atTime 0))
      (hY.line x).normalising_start _).symm] at h₄
  exact h₄.tail hN

/-- **A path of links to natural line data gives a straightening** to straight data whose last
vectors are orthogonal to the others. -/
theorem exists_isStarStraightening
    (h : TransGen StarLink (fun _ x ↦ x.1 : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d)
      hY.values) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
        Sweep (axisStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
      (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
        StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
          (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)),
      IsStarStraightening H T ∧
        ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L) (s) (b : Fin (p : ℕ)),
          ((T x).framing s).1 b.castSucc ⬝ᵥ ((T x).framing s).1 (Fin.last (p : ℕ)) = 0 := by
  have hfin : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      IsLineData ((hY.line x).normalising.comap (atTime 1)) :=
    fun _ x ↦ (hY.line x).isLineData_normalising.comap _
  have hnat : StraightData.IsNatural fun L (x : (axisStarPart p d : SSet.{0}).obj L) ↦
      ((hY.line x).normalising.comap (atTime 1)).straightData
        (hY.line x).isStraightBirth_normalising :=
    LineData.isNatural_straightData _ fun _ _ f x ↦ by
      rw [hY.stage_face (S := fun _ _ h ↦ h.normalising)
        (fun _ _ _ _ h h' ↦ h.normalising_comap _ h') f x]
      rfl
  obtain ⟨n, H, hH⟩ := exists_isStarStraightening_of_transGen (hY.transGen_normalised h) (fun L x ↦
    ((hfin x).family_straightData (hY.line x).normalising_finish.1
      (hY.line x).normalising_finish.2.1 (hY.line x).normalising_finish.2.2
      (hY.line x).isStraightBirth_normalising _).symm) hnat
  exact ⟨n, H, _, hH, fun L x s b ↦ (hfin x).orth_last (hY.line x).normalising_finish.1
    (hY.line x).normalising_finish.2.1 (hY.line x).normalising_finish.2.2 s b⟩

end IsLineFamily

end CobordismGeneral.Generation

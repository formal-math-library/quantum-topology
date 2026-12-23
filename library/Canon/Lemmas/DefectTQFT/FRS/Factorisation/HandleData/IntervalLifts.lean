/-
The lifts of the half-discs and of the band of an interval to the doubles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutMarks
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Interval
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble

/-!
# The half-discs of an interval cut on the double

The round sphere doubles the flat disc, so a local diffeomorphism of a part of the disc to a world
sheet lifts to the part of the sphere over it: the half-discs of an interval cut give caps in the
double of the cut sheet and the band of the collar gives a band in the double of the sheet.

## Main results

* `DefectTQFT.FRS.isDoubling_flatIncl`: the sphere over the disc.
* `DefectTQFT.FRS.IntervalCut.exists_capLift`: the caps.
* `DefectTQFT.FRS.IsIntervalCollar.exists_bandLift`: the band.
-/

open CategoryTheory BordismB
open DefectTQFT.FlatDisc DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The round sphere over the flat disc is a doubling. -/
theorem isDoubling_flatIncl :
    IsDoubling planarDisc.orientation flatHeight (ClosedOrientedManifold.sphere 2) flatIncl :=
  ⟨isBoundaryDefining_flatHeight, contMDiff_flatIncl, injective_flatIncl,
    injective_mfderiv_flatIncl, range_flatIncl, fun s h => (orientation_flatProj s).1 h,
    fun s h => (orientation_flatProj s).2 h⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

/-- A double of a sheet with a point has a point. -/
theorem Double.nonempty_surface (D : Double X) (y : X.carrier) :
    Nonempty D.surface.surface.carrier := by
  classical
  obtain ⟨s, -⟩ := D.isDoubling.exists_over (y := y)
    (σ := if y ∈ (𝓡∂ 2).boundary X.carrier then 0 else 1) (by split_ifs with h <;> simp [h])
  exact ⟨s⟩

variable {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}

/-- The band of a collar lifts to the double. -/
theorem IsIntervalCollar.exists_bandLift (hf : IsIntervalCollar X f r M N) (D : Double X) :
    ∃ a : S2 → D.surface.surface.carrier, ∀ u, |(planeLin (spacePoint u)).2| < r →
      (D.incl (a u)).1 = f (planeLin (spacePoint u)) ∧
        SignType.sign (D.incl (a u)).2 = SignType.sign (flatSide u) ∧
        ContMDiffAt (𝓡 2) (𝓡 2) ∞ a u ∧
        (ClosedOrientedManifold.sphere 2).orientation.PreservesAt D.surface.surface.orientation
          a u := by
  have : Nonempty D.surface.surface.carrier := D.nonempty_surface (f (0, 0))
  obtain ⟨a, ha⟩ := isDoubling_flatIncl.exists_lift D.isDoubling
    (U := {x : Carrier | |(flatCoord x).2| < r})
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp contMDiff_flatCoord.continuous))
      continuous_const) fun x hx => hf.spec hx
  refine ⟨a, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ha u (show |(flatCoord (flatProj u)).2| < r by rwa [flatCoord_flatProj])
  exact ⟨h1.trans (congrArg f (flatCoord_flatProj u)), h2, h3⟩

variable {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (Y : IntervalCut X f r M N U U' ψ ψ')

/-- A half-disc, read on the flat disc, preserves orientation. -/
theorem IntervalCut.preservesAt_cap (b : Bool) {x : Carrier} (hx : flatCoord x ∈ discCap r b) :
    planarDisc.orientation.PreservesAt Y.sheet.orientation (Y.cap b ∘ flatCoord) x := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ discCap r b, flatPt p = x :=
    ⟨flatCoord x, hx, flatPt_flatCoord x⟩
  have hO : IsOpen {q : ℝ × ℝ | -r < side b * q.2} := isOpen_lt continuous_const (by fun_prop)
  refine preservesAt_of_isPositivePair
    (isPositivePair_flatPt (v := (0, 1)) (w := (1, 0)) hp.1 hO hp.2 (by norm_num)) ?_
  have e := fun v => (Y.mfderiv_cap b hp _).trans
    (congrArg _ (flatDeriv_mfderivWithin hp.1 hO hp.2 v))
  have hpt : (Y.cap b ∘ flatCoord) (flatPt p) = Y.cap b p := by
    rw [Function.comp_apply, flatCoord_flatPt hp.1]
  refine (isPositivePair_congr hpt one_pos one_pos ?_ ?_).2
    ((Y.cap_positive b p hp).2 (0, 1) (1, 0) (by norm_num))
  · exact (e _).trans (one_smul ℝ _).symm
  · exact (e _).trans (one_smul ℝ _).symm

/-- The half-discs lift to caps in the double of the cut sheet. -/
theorem IntervalCut.exists_capLift (E : Double Y.sheet) (b : Bool) :
    ∃ c : S2 → E.surface.surface.carrier, ∀ u, planeLin (spacePoint u) ∈ discCap r b →
      (E.incl (c u)).1 = Y.cap b (planeLin (spacePoint u)) ∧
        SignType.sign (E.incl (c u)).2 = SignType.sign (flatSide u) ∧
        ContMDiffAt (𝓡 2) (𝓡 2) ∞ c u ∧
        (ClosedOrientedManifold.sphere 2).orientation.PreservesAt E.surface.surface.orientation
          c u := by
  have : Nonempty E.surface.surface.carrier := E.nonempty_surface (Y.cap b (0, 0))
  have hiff : ∀ x : Carrier, flatCoord x ∈ discCap r b ↔ -r < side b * (flatCoord x).2 :=
    fun x => ⟨fun h => h.2, fun h => ⟨flatCoord_mem x, h⟩⟩
  obtain ⟨c, hc⟩ := isDoubling_flatIncl.exists_lift E.isDoubling (φ := Y.cap b ∘ flatCoord)
    (U := {x : Carrier | flatCoord x ∈ discCap r b})
    (by
      rw [show {x : Carrier | flatCoord x ∈ discCap r b} = _ from Set.ext hiff]
      exact isOpen_lt continuous_const
        (continuous_const.mul (continuous_snd.comp contMDiff_flatCoord.continuous)))
    fun x hx => ⟨flatPt_flatCoord x ▸ Y.isLocalDiffeomorphAt_cap b hx, Y.preservesAt_cap b hx⟩
  refine ⟨c, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc u
    (show flatCoord (flatProj u) ∈ discCap r b by rwa [flatCoord_flatProj])
  exact ⟨h1.trans (congrArg (Y.cap b) (flatCoord_flatProj u)), h2, h3⟩

end DefectTQFT.FRS

end

/-
Proved special cases of the slice-ribbon conjecture.
-/
import Canon.Bridge.Proofs.Knot.GenusZeroUnknot
import Canon.Bridge.Proofs.Knot.LiscaAssembly
import Canon.Knot.SliceRibbon.Proofs.TwoBridge
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Knot.PretzelRibbon.Main
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry
import Canon.Lemmas.Lee.KnotValues

/-!
# Special cases of the slice-ribbon conjecture

Fox's conjecture itself is open.  Here it is proved for the knots whose genus is detected by
Rasmussen's invariant, in particular for positive knots and for torus knots, and the general
conjecture is reduced to knots that are outside these classes and have bridge number at least
three.

## Main results

* `ConjectureProofs.SliceRibbon.isRibbonKnot_of_isSlice_of_genus_eq_zero`: genus zero.
* `ConjectureProofs.SliceRibbon.isRibbonKnot_of_isSlice_of_rasmussenS`: knots whose invariant
  `s` is twice the genus up to sign.
* `ConjectureProofs.SliceRibbon.isSlice_iff_isRibbonKnot_of_isPositive`: positive knots.
* `ConjectureProofs.SliceRibbon.isSlice_iff_isRibbonKnot_torusKnot`: positive torus knots.
* `ConjectureProofs.SliceRibbon.forall_isRibbonKnot_of_isSlice_iff`: the reduction.
-/

open scoped Manifold
open Metric Knot

namespace ConjectureProofs.SliceRibbon

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot of genus zero is ribbon: it is the unknot. -/
theorem isRibbonKnot_of_isSlice_of_genus_eq_zero (h : genus K = 0) : IsRibbonKnot K :=
  isRibbonKnot_toSphere_unknot.of_isotopicB (isotopicB_unknot_toSphere_of_genus_eq_zero K h).symm

/-- The invariant `s` of every diagram of a slice knot is zero. -/
theorem rasmussenS_eq_zero_of_isSlice (hK : IsSlice K) {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) : KhovanovB.rasmussenS D o = 0 := by
  have hb := KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere hD
  rw [show sliceGenus K = 0 from hK] at hb
  exact abs_eq_zero.1 (le_antisymm (by simpa using hb) (abs_nonneg _))

/-- **The conjecture for knots whose genus is detected by `s`.**  A slice knot with a diagram
whose invariant `s` is twice the genus up to sign is ribbon. -/
theorem isRibbonKnot_of_isSlice_of_rasmussenS {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hs : |KhovanovB.rasmussenS D o| = 2 * (genus K : ℤ))
    (hK : IsSlice K) : IsRibbonKnot K := by
  rw [rasmussenS_eq_zero_of_isSlice hK hD, abs_zero] at hs
  exact isRibbonKnot_of_isSlice_of_genus_eq_zero (by omega)

/-- **The conjecture for positive knots**: such a knot is slice exactly when it is ribbon, and
then it is the unknot. -/
theorem isSlice_iff_isRibbonKnot_of_isPositive (hP : IsPositive K) :
    IsSlice K ↔ IsRibbonKnot K := by
  refine ⟨fun hK => ?_, isSlice_of_ribbon⟩
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  have h := (KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere hP hD).2
  exact isRibbonKnot_of_isSlice_of_genus_eq_zero (h.symm.trans hK)

/-- **The conjecture for mirror images of positive knots.** -/
theorem isRibbonKnot_sphereMirror_of_isSlice_of_isPositive (hP : IsPositive K)
    (hK : IsSlice K) : IsRibbonKnot K.sphereMirror :=
  isRibbonKnot_sphereMirror_iff.2 ((isSlice_iff_isRibbonKnot_of_isPositive hP).1 hK)

/-- A torus knot `T(p, q)` with `p, q` positive is slice exactly when it is ribbon. -/
theorem isSlice_iff_isRibbonKnot_torusKnot {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    IsSlice (torusKnot (p : ℤ) (q : ℤ) h) ↔ IsRibbonKnot (torusKnot (p : ℤ) (q : ℤ) h) := by
  refine ⟨fun hK => ?_, isSlice_of_ribbon⟩
  obtain ⟨F, hF, hg⟩ := exists_isSeifertSurface_torusKnot hp hq h
  have h2 := two_mul_sliceGenus_torusKnot hp hq h
  rw [show sliceGenus (torusKnot (p : ℤ) (q : ℤ) h) = 0 from hK, mul_zero] at h2
  rw [← h2, Nat.zero_div] at hg
  exact isRibbonKnot_of_isSlice_of_genus_eq_zero (Nat.le_zero.1 (genus_le hF hg))

/-- **The reduction of the conjecture.**  It holds exactly when it holds for the knots that are
not positive, whose genus is not detected by `s`, and all whose models in `ℝ³` have bridge
number at least three. -/
theorem forall_isRibbonKnot_of_isSlice_iff :
    (∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsSlice K → IsRibbonKnot K) ↔
      ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsSlice K → ¬ IsPositive K → genus K ≠ 0 →
          (∀ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
            K.IsotopicB K₀.toSphere → 3 ≤ bridgeNumber K₀) →
          IsRibbonKnot K := by
  refine ⟨fun h K hK _ _ _ => h K hK, fun h K hK => ?_⟩
  by_cases hP : IsPositive K
  · exact (isSlice_iff_isRibbonKnot_of_isPositive hP).1 hK
  by_cases hg : genus K = 0
  · exact isRibbonKnot_of_isSlice_of_genus_eq_zero hg
  by_cases hb : ∀ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K₀.toSphere → 3 ≤ bridgeNumber K₀
  · exact h K hK hP hg hb
  · push Not at hb
    obtain ⟨K₀, hiso, hlt⟩ := hb
    exact isRibbonKnot_of_isSlice_of_bridgeNumber_le_two_proved K K₀ hiso (by omega) hK

end ConjectureProofs.SliceRibbon

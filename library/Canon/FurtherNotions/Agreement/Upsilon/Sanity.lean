/-
Tests for the invariant Υ of a knot.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.Lemmas.FurtherNotions.Upsilon.Degrees
import Canon.Models.FurtherNotions.Upsilon.Trefoil
import Canon.FurtherNotions.Agreement.Upsilon

/-!
# Tests for Υ of a knot

* `ofPath_iff_isUpsilon_ofPath`: the definition of `KnotFloer.IsUpsilon` by the levels of `CFK^∞`
  gives the same function, for a path with the laws of generic paths.
* `ofPath_unknot_iff`: the function `0` of the unknot.
* `ofPath_rightTrefoil_iff`, `ofPath_leftTrefoil_iff`: the functions `-1 + |1 - t|` and
  `1 - |1 - t|` of the two trefoils.
* `eq_of_isUpsilonOfKnot_rightTrefoil`, `not_isUpsilonOfKnot_rightTrefoil_zero`: the right-handed
  trefoil has no other `Υ`.
-/

noncomputable section

namespace FurtherNotions.UpsilonOfKnotSanity

open Set HeegaardFloer Upsilon
open scoped Manifold ContDiff

/-! ### The other definition -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The levels of `CFK^∞`** give the same function, for a path with the laws of generic paths. -/
theorem ofPath_iff_isUpsilon_ofPath {f : Icc (0 : ℝ) 2 → ℝ}
    (h : ∀ M A, IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A →
      PathLaws a b w z J M A) :
    IsUpsilonOfKnot.OfPath a b w z J f ↔ KnotFloer.IsUpsilon.OfPath a b w z J f :=
  exists₂_congr fun M A => and_congr_right fun hMA => (h M A hMA).isFunctionOfComplex_iff.symm

/-! ### The unknot -/

section Unknot

open HeegaardFloer.TorusModel Real

/-- On the diagram of genus one with one crossing the function is `0`. -/
theorem ofPath_unknot_iff {x₀ y₀ : ℝ} {w z : AngleTorus}
    (hw : LinkComplexSanity.OffAxes x₀ y₀ w) (hz : LinkComplexSanity.OffAxes x₀ y₀ z)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    (f : Icc (0 : ℝ) 2 → ℝ) : IsUpsilonOfKnot.OfPath (meridian (Circle.exp y₀))
      (longitude (Circle.exp x₀)) w z J f ↔ f = 0 := by
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := x₀) (y₀ := y₀)
  have hδ : minusDifferential (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) ![w, z] J =
      0 := VanishingDifferential.minusDifferential_eq_zero J
      (fun x y φ hφ => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 hφ)) _
  have key := @UpsilonOfComplexSanity.isUpsilonOfComplex_point_iff _ 0 0 hU f
  simp only [Pi.zero_apply, Int.cast_zero, Rat.cast_zero, mul_zero, sub_zero] at key
  constructor
  · rintro ⟨M, A, hMA, hf⟩
    obtain ⟨rfl, rfl⟩ := (LinkComplexSanity.isGrading_angleTorus_iff _ _ J hw hz M A).1 hMA
    rw [hδ] at hf
    exact key.1 hf
  · refine fun hf => ⟨0, 0, (LinkComplexSanity.isGrading_angleTorus_iff _ _ J hw hz 0 0).2
      ⟨rfl, rfl⟩, ?_⟩
    rw [hδ]
    exact key.2 hf

end Unknot

/-! ### The trefoils -/

section Trefoil

open FurtherTheory.TrefoilDiagram TrefoilUpsilon

variable {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
  TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}

/-- **The right-handed trefoil** has `Υ(t) = -1 + |1 - t|` for every generic path on its diagram of
genus one. -/
theorem ofPath_rightTrefoil_iff (hJ : IsRegularPath J) (f : Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfKnot.OfPath (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J f ↔
      f = fun t : Icc (0 : ℝ) 2 => -1 + |1 - (t : ℝ)| := by
  rw [← isUpsilonOfComplex_iff hJ]
  refine ⟨fun ⟨M, A, hMA, hf⟩ => ?_, fun hf => ⟨_, _, (isGrading_iff hJ).2 ⟨rfl, rfl⟩, hf⟩⟩
  obtain ⟨rfl, rfl⟩ := (isGrading_iff hJ).1 hMA
  exact hf

/-- **The left-handed trefoil** has `Υ(t) = 1 - |1 - t|`: its diagram is that of the right-handed
one with the two curves exchanged. -/
theorem ofPath_leftTrefoil_iff (hJ : IsRegularPath J) (f : Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfKnot.OfPath (range ∘ upperCurve) (range ∘ lowerCurve) wPoint zPoint (reversed J) f ↔
      f = fun t : Icc (0 : ℝ) 2 => 1 - |1 - (t : ℝ)| := by
  constructor
  · rintro ⟨M, A, hMA, hf⟩
    obtain ⟨hM, hA⟩ := (isGrading_dual_iff hJ).1 hMA
    exact (isUpsilonOfComplex_dual_iff hJ hM hA f).1 hf
  · obtain ⟨M, A, hMA, hM, hA⟩ := exists_isGrading_dual hJ
    exact fun hf => ⟨M, A, hMA, (isUpsilonOfComplex_dual_iff hJ hM hA f).2 hf⟩

/-- **Value.**  `Υ` of the right-handed trefoil can only be `-1 + |1 - t|`. -/
theorem eq_of_isUpsilonOfKnot_rightTrefoil {f : Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilonOfKnot Manifold3.TrefoilDiagram.knot f) :
    f = fun t : Icc (0 : ℝ) 2 => -1 + |1 - (t : ℝ)| := by
  obtain ⟨A, -⟩ := exists_analyticData
  have h : KnotFloer.IsUpsilon.IsData (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint
      A.marked A.nearDiagonal A.metric Manifold3.TrefoilDiagram.knot :=
    ⟨isDiagramOf, A.meetsEveryRegion, A.disjoint_closure, A.exists_isNearlySymmetric⟩
  obtain ⟨J, hJ, hJf⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath
    (KnotFloer.holdsForGenericPath_isRegularPath h.2.1 h.2.2.1 h.2.2.2)
    (hf.2 _ _ _ _ _ _ _ _ _ _ _ _ _ h)
  exact (ofPath_rightTrefoil_iff hJ f).1 hJf

/-- **Non-example.**  The function `0` of the unknot is not `Υ` of the right-handed trefoil. -/
theorem not_isUpsilonOfKnot_rightTrefoil_zero :
    ¬ IsUpsilonOfKnot Manifold3.TrefoilDiagram.knot 0 := fun h => by
  simpa using congrFun (eq_of_isUpsilonOfKnot_rightTrefoil h) ⟨1, by simp⟩

end Trefoil

end FurtherNotions.UpsilonOfKnotSanity

end

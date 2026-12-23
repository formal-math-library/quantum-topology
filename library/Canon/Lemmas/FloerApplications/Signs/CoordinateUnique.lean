/-
Two coordinate systems of orientations differ by signs at the generators.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.FloerApplications.Signs.Coordinates.LoopSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.LoopCharacter
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula

/-!
# Uniqueness of the coordinate system of orientations

The systems of orientations that coordinate frames of the tori of two families of circles give are
unique up to signs at the generators: over a disc from a generator to itself any two of them agree.

## Main results

* `FarFloer.Signs.exists_hasSignRatio_of_isCoordinateSystem`: two coordinate systems differ by signs
  at the generators.
* `FarFloer.Signs.IsCoordinateSystem.exists_hasSignRatio`: the same on a pointed diagram.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation
  FloerTheory.TwistedInfinity
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section Families

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  [NeZero d] {a b : Fin d → Circle → S}

/-- **Uniqueness for two families of circles.**  Two coordinate systems of orientations of discs
differ by signs at the generators. -/
theorem exists_hasSignRatio_of_isCoordinateSystem (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    {o o' : CoherentOrientation
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J} (torus (range ∘ a))
      (torus (range ∘ b))} (ho : IsCoordinateSystem o) (ho' : IsCoordinateSystem o') :
    ∃ μ : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤˣ,
      ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))) (φ : WhitneyClass (torus (range ∘ a))
        (torus (range ∘ b)) (x : SymmetricProductSpace S d) y),
        HasSignRatio o o' φ (μ x * μ y) := by
  by_cases hJ : ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
    IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J
  swap
  · exact ⟨1, fun _ _ _ J _ h => (hJ ⟨J, h⟩).elim⟩
  have hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexPath d (SymmetricProductSpace S d)) := hJ.choose_spec.complex
  obtain ⟨sgn, hs, hn, F, hF, μ, hα, hβ, hμ⟩ := ho
  obtain ⟨sgn', hs', hn', F', hF', μ', hα', hβ', hμ'⟩ := ho'
  set O := orientationOfSigns (P := {J | IsTamedPath _ _ J}) hs hn hF fun _ h => h
  set O' := orientationOfSigns (P := {J | IsTamedPath _ _ J}) hs' hn' hF' fun _ h => h
  obtain ⟨χ, hχ, hmul, -⟩ := exists_ratio_character ha hb hab has hbs (fun _ h => h)
    (fun _ h₀ _ h₁ => exists_joiningPath_of_tamed h₀ h₁) hI (fun _ _ _ => rfl) O O'
  obtain ⟨ν, hν⟩ := exists_signs_of_loops hmul fun x φ => by
    obtain ⟨-, R, r, -, hr, hst, -⟩ := exists_isOver_static (hasFlatCharts_tori ha hb hab has hbs)
      hF x.2 x.2 φ 0
    obtain ⟨b, hb⟩ := hI.exists_framing hF hr
    refine IsRatioAt.unique (hχ φ _ r hI hr) (isRatioAt_of_framing hI hr hb ?_) hI hr hb
    rw [Units.val_one, one_mul]
    exact orientationSign_eq_of_isCoordinateFrame hs hn hs' hn' hα hβ hα' hβ' hF hF' hr hst hI b
  refine ⟨fun x => μ x * μ' x * ν x, fun x y φ J r hJ hr b hb => ?_⟩
  have e : o.sign φ J r b = (μ x * μ y : ℤˣ) * O.sign φ J r b := hμ x y φ J r hJ hr b hb
  have e' : o'.sign φ J r b = (μ' x * μ' y : ℤˣ) * O'.sign φ J r b := hμ' x y φ J r hJ hr b hb
  rw [e', e, hχ φ J r hJ hr b hb, hν]
  push_cast
  linear_combination (-(μ' x * μ' y * ν x * ν y * O.sign φ J r b * μ y ^ 2 : ℤ)) *
    Int.units_coe_mul_self (μ x) - (μ' x * μ' y * ν x * ν y * O.sign φ J r b : ℤ) *
      Int.units_coe_mul_self (μ y)

end Families

variable {P : PointedDiagram}

/-- **Uniqueness.**  Two coordinate systems of orientations of a pointed diagram differ by signs at
the generators. -/
theorem IsCoordinateSystem.exists_hasSignRatio {o o' : TamedSystem P} (ho : IsCoordinateSystem o)
    (ho' : IsCoordinateSystem o') :
    ∃ μ : P.Generator → ℤˣ, ∀ (x y : P.Generator) (φ : Cls P.lower P.upper x y),
      HasSignRatio (x := x) (y := y) o o' φ (μ x * μ y) :=
  have : NeZero P.d := ⟨P.d_pos.ne'⟩
  exists_hasSignRatio_of_isCoordinateSystem P.isCurveFamily_lower P.isCurveFamily_upper P.crosses
    P.contMDiff_lower P.contMDiff_upper ho ho'

end FarFloer.Signs

end

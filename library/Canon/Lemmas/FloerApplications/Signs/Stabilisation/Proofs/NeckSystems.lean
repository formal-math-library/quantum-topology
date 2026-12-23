/-
The ratio of two systems of orientations of a diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockOrientation
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossedDiskSign
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckCharacters
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio

/-!
# The ratio of two systems of a diagram

Two systems of the diagram differ by a sign of the classes that multiplies and sees only the
domain up to a constant.

## Main results

* `FarFloer.Signs.exists_pointedRatioCharacter`: the sign of the classes.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Orientation

open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {A : AnalyticData D}

/-- The ratio of two systems of a diagram is a sign of the classes that multiplies and sees only
the domain up to a constant. -/
theorem exists_pointedRatioCharacter
    (o o' : CoherentOrientation {L | A.IsPath L} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄,
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → ℤˣ,
      (∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        HasSignRatio (x := x) (y := y) o o' φ (χ φ)) ∧
      (∀ ⦃x y z : D.Generator⦄
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
        χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ') ∧
      ∀ ⦃x y : D.Generator⦄
        (φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (F F' : D.Surface → ℤ) (k : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' F' →
        (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), F' q = F q + k) → χ φ' = χ φ := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨χ, hr, hmul, hconst⟩ := exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper
    (fun _ h => isTamedPath_of_isPath h) (fun J₀ h₀ J₁ h₁ => by
      obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
      exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
        (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
        hK0 _ (by norm_num), hK1 _ (by norm_num)⟩)
    A.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl) o o'
  exact ⟨χ, fun x y φ => hr φ, hmul, fun x y φ φ' F F' k hF hF' hk => character_eq_of_isDomain
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hmul hconst φ φ' F F' k hF hF' hk⟩

end FarFloer.Signs

end

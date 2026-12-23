/-
A triangle with a bijective linearised operator has a sign.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique

/-!
# The sign of a rigid triangle

The empty border frames the linearised operator of a rigid triangle when this operator is a
bijection.  So the triangle has a sign, `1` or `-1`, and is counted with it.

## Main results

* `FarFloer.Signs.exists_hasTriangleSign`: a triangle with bijective operator has a sign.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The border with no unknown and no equation frames a bijective operator. -/
theorem isFraming_of_bijOn {r : StripRep d X}
    (hbij : BijOn (triangleOperator r K) (triangleSections d) (triangleTargets d)) :
    Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : StripBorder d)
      (triangleOperator r K) (triangleSections d) (triangleTargets d) (triangleForms d) := by
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f hf w => ?_⟩
  obtain ⟨ξ, hξ, hξf⟩ := hbij.surjOn hf
  refine ⟨(ξ, 0), ⟨hξ, Prod.ext ?_ (funext fun i => i.elim0)⟩, ?_⟩
  · show triangleOperator r K ξ + ∑ j : Fin 0, (0 : Fin 0 → ℝ) j • (Fin.elim0 j : ℝ × ℝ → _) = f
    rw [Finset.sum_eq_zero fun j _ => j.elim0, add_zero, hξf]
  · rintro ⟨η, q⟩ ⟨hη, hηe⟩
    refine Prod.ext (hbij.injOn hη hξ ?_) (funext fun i => i.elim0)
    have h1 : triangleOperator r K η + ∑ j : Fin 0, q j • (Fin.elim0 j : ℝ × ℝ → _) = f :=
      congrArg Prod.fst hηe
    rwa [Finset.sum_eq_zero fun j _ => j.elim0, add_zero, ← hξf] at h1

/-- **A triangle whose linearised operator is a bijection has a sign**, and is counted with `1` or
with `-1`. -/
theorem exists_hasTriangleSign (hmem : K ∈ 𝒦)
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) {r : StripRep d X}
    (hr : IsOverTriangle r K ψ)
    (hmap : ∀ p ∈ ContactIndependence.triangleStrip, r.map p = diskExtension u (stripPoint p))
    (hlin : IsTriangleLinearization r K)
    (hbij : BijOn (triangleOperator r K) (triangleSections d) (triangleTargets d)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ o.HasTriangleSign K ψ u ε ∧ o.triangleSign K ψ u = ε := by
  let b : StripBorder d := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) := isFraming_of_bijOn hbij
  have h : o.HasTriangleSign K ψ u (o.sign ψ K r b) :=
    ⟨hmem, hu, r, b, hr, hmap, hlin, rfl, rfl, hb, rfl⟩
  exact ⟨_, o.sign_eq_one_or ψ K r b hmem hr hb, h, o.triangleSign_eq h⟩

end FarFloer.Signs

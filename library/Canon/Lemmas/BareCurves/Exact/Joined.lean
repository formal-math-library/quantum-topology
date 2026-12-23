/-
Lemmas only: structures along curves near tamed ones are joined with them.
-/
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.SheetStructures

/-!
# Structures near a tamed one are joined with it

## Main result

* `BareCurves.HasCurveLimits.isJoined`
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {L : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {m : ℤ} {A : Set T} {ε ε₁ : ℝ}

/-- **Structures near a tamed one** are joined with it along their curves. -/
theorem HasCurveLimits.isJoined (h : HasCurveLimits σ J 𝒜 m A ε₁) (hε : 0 ≤ ε) (hε₁ : 4 * ε ≤ ε₁)
    {t : T} (hJ : IsAlmostComplexStructure (J t)) (hσ : (σ t).IsTamed (J t)) {u : BareMap L}
    {J' : u.carrier → EndoField E X} (hu : IsCurveWithin σ J 𝒜 m A ε t u J') (p : u.carrier) :
    IsJoined (σ t) (u.toFun p) (J t (u.toFun p)) (J' p (u.toFun p)) := by
  have h1 : IsCurveWithin σ J 𝒜 m A ε₁ t u J' :=
    { hu with isWithin := fun p => isWithin_mono hσ hε (by linarith) (hu.isWithin p) }
  have h2 : ∀ v : TangentSpace 𝓘(ℝ, E) (u.toFun p), v ≠ 0 →
      0 < (σ t).toFun (u.toFun p) ![v, J' p (u.toFun p) v] :=
    fun v hv => h.apply_pos hσ h1 p (h1.isWithin p) hv
  exact ⟨h2, fun s hs v hv => cayleyPath_pos (E := E) (f := (σ t).toFun (u.toFun p))
    (A := J t (u.toFun p)) (B := J' p (u.toFun p))
    (fun v => congrArg (· v) (hJ.comp_self (u.toFun p))) (hσ _)
    (fun v => congrArg (· v) (hu.comp_self p (u.toFun p))) h2 hs hv⟩

end BareCurves

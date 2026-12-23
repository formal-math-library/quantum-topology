/-
Lemmas only: the signed degeneration count does not depend on the system of orientations.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPairs
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.Proofs.NeckSystems
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension

/-!
# The signed count and the orientations

Two systems of orientations for the paths of one choice of data differ by a sign of the classes
that multiplies under juxtaposition and sees the domain only up to a constant.  It is one on a
class that covers the surface once from a generator to itself, as it is also that of its square, so
the signed count of the pairs over these classes is the same for both systems.

## Main results

* `FarFloer.Signs.Degeneration.signedFull_eq_of_orientations`: equality, for systems on any sets
  holding the paths of the data.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer
open FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Orientation (HasSignRatio)

noncomputable section

namespace FarFloer.Signs.Degeneration

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o o' : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β))}
  (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- Systems that differ by a multiplicative sign of the classes that is one on full loops have one
signed count. -/
theorem signedFull_eq_of_character {χ : ∀ ⦃x y : Gen α β⦄, Cls α β x y → ℤˣ}
    (hr : ∀ (x y : Gen α β) (φ : Cls α β x y), HasSignRatio (x := x) (y := y) o o' φ (χ φ))
    (hmul : ∀ ⦃x y z : Gen α β⦄ (φ : Cls α β x y) (ψ : Cls α β y z),
      χ (x := x) (y := z) (juxtapose φ ψ) = χ φ * χ ψ)
    (hfull : ∀ (x : Gen α β) (φ : Cls α β x x), IsFull α β φ → χ (x := x) (y := x) φ = 1)
    (x : Gen α β) : signedFull α β o' J x = signedFull α β o J x := by
  refine finsum_congr fun t => ?_
  obtain ⟨⟨c, hc⟩, y, ⟨φ, hφ⟩, ⟨ψ, hψ⟩, O₁, O₂⟩ := t
  have hsign : χ (x := x) (y := y) φ * χ (x := y) (y := x) ψ = 1 := by
    rw [← hmul φ ψ, hψ.2]
    exact hfull x c hc
  have h₁ := diskSign_eq_mul_of_hasSignRatio (hr x y φ) J O₁.1
  have h₂ := diskSign_eq_mul_of_hasSignRatio (hr y x ψ) J O₂.1
  have hu : ((χ (x := x) (y := y) φ : ℤˣ) : ℤ) * (χ (x := y) (y := x) ψ : ℤˣ) = 1 :=
    (Units.val_mul _ _).symm.trans (congrArg Units.val hsign)
  show o'.diskSign J φ O₁.1 * o'.diskSign J ψ O₂.1 = o.diskSign J φ O₁.1 * o.diskSign J ψ O₂.1
  rw [h₁, h₂, mul_mul_mul_comm, hu, one_mul]

end General

/-- **The signed count does not depend on the orientations.** -/
theorem signedFull_eq_of_orientations {D : PointedDiagram} (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J)
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥) (h𝒥' : ∀ K, A.IsPath K → K ∈ 𝒥')
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (o' : CoherentOrientation 𝒥' (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (x : D.Generator) :
    signedFull D.lower D.upper o' J x = signedFull D.lower D.upper o J x := by
  obtain ⟨χ, hr, hmul, hdom⟩ := exists_pointedRatioCharacter
    (restrictPaths (𝒥 := {L | A.IsPath L}) o h𝒥) (restrictPaths (𝒥 := {L | A.IsPath L}) o' h𝒥')
  have hrestrict : ∀ {𝒥₀ : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d))}
      (o₀ : CoherentOrientation 𝒥₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
      (h : {L | A.IsPath L} ⊆ 𝒥₀),
      signedFull D.lower D.upper (restrictPaths o₀ h) J x =
        signedFull D.lower D.upper o₀ J x := fun o₀ h => finsum_congr fun t => by
    exact congrArg₂ (· * ·)
      (diskSign_eq_of_sign_eq (o := o₀) (o' := restrictPaths o₀ h) (h hJ) hJ
        (fun _ _ _ _ => rfl) _)
      (diskSign_eq_of_sign_eq (o := o₀) (o' := restrictPaths o₀ h) (h hJ) hJ
        (fun _ _ _ _ => rfl) _)
  rw [← hrestrict o' h𝒥', ← hrestrict o h𝒥]
  refine signedFull_eq_of_character J hr hmul (fun y φ hφ => ?_) x
  have hdom₁ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun _ => 1 := fun q hq n =>
    ⟨fun hn => (existsUnique_mult φ hq).unique hn (hφ q hq), fun hn => hn ▸ hφ q hq⟩
  have hdom₂ : IsDomain (range ∘ D.lower) (range ∘ D.upper) (juxtapose φ φ) fun _ => 2 :=
    fun q hq n =>
      have h2 := isClassMultiplicity_juxtapose hq y.2 y.2 y.2 (hφ q hq) (hφ q hq)
      ⟨fun hn => (existsUnique_mult (x := y) (y := y) (juxtapose φ φ) hq).unique hn h2,
        fun hn => hn ▸ h2⟩
  have h := hdom (x := y) (y := y) φ (juxtapose φ φ) _ _ 1 hdom₁ hdom₂ fun _ _ => rfl
  rw [hmul] at h
  exact mul_eq_left.1 h

end FarFloer.Signs.Degeneration

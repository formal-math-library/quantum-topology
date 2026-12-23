/-
The puncture invariant of a representation is read on one small loop.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Skein.ClassicalShadow

/-!
# The puncture invariant on one small loop

`Skein.IsPunctureInvariant` asks that every small loop around the puncture act by the given
number.  The sources choose one small loop and read the number on it.  The two agree: small loops
exist around every puncture, and all of them have the same class in the skein algebra.

## Main results

* `Checks.BonahonWong.isPunctureInvariant_iff_curveClass`: the invariant is the scalar by which any
  given small loop acts.
* `Checks.BonahonWong.isPunctureInvariant_iff_exists_curveClass`: it is a number by which some small
  loop acts.
-/

open scoped Manifold ContDiff

namespace Checks.BonahonWong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {A : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V}
  {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ} {v : Sbar} {p : ℂ}

/-- On a small loop around a puncture of a punctured surface, the puncture invariants are the
scalars by which this one loop acts. -/
theorem isPunctureInvariant_iff_curveClass (hS : Surface.IsPuncturedSurface ι g s)
    (hv : v ∉ Set.range ι) (γ : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hγ : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ)) :
    Skein.IsPunctureInvariant o A ρ ι v p ↔
      ρ (Skein.curveClass o ℂ A (Set.range γ)) = p • (1 : Module.End ℂ V) := by
  refine ⟨fun h => h.2.2 γ hinj hsm hreg hint hγ, fun h => ⟨⟨g, s, hS⟩, hv, ?_⟩⟩
  intro δ hinjδ hsmδ hregδ hintδ hδ
  rw [Skein.KCF.curveClass_eq_of_isPeripheralLoopAround o A ι hS hv δ γ hinjδ hsmδ hregδ hintδ hδ
    hinj hsm hreg hint hγ, h]

/-- A number is the puncture invariant at a puncture of a punctured surface exactly when some small
loop around the puncture acts by it. -/
theorem isPunctureInvariant_iff_exists_curveClass (hS : Surface.IsPuncturedSurface ι g s)
    (hv : v ∉ Set.range ι) :
    Skein.IsPunctureInvariant o A ρ ι v p ↔
      ∃ γ : C(Circle, S), Function.Injective γ ∧
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
        (∀ z, I.IsInteriorPoint (γ z)) ∧
        Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ) ∧
        ρ (Skein.curveClass o ℂ A (Set.range γ)) = p • (1 : Module.End ℂ V) := by
  constructor
  · intro h
    obtain ⟨γ, hinj, hsm, hreg, hint, f, hf, hC, hV, -⟩ :=
      Skein.KCF.exists_smooth_isPeripheralLoopAround o ι hS hv (U := Set.univ) Filter.univ_mem
    have hγ : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ) :=
      Surface.isPeripheralLoopAround_iff.2
        ⟨fun h => hv (Set.image_subset_range _ _ h), f, hf, hC, hV⟩
    exact ⟨γ, hinj, hsm, hreg, hint, hγ, h.2.2 γ hinj hsm hreg hint hγ⟩
  · rintro ⟨γ, hinj, hsm, hreg, hint, hγ, h⟩
    exact (isPunctureInvariant_iff_curveClass hS hv γ hinj hsm hreg hint hγ).2 h

end Checks.BonahonWong

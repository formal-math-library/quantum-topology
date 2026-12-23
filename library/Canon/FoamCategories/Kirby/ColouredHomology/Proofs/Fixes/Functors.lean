/-
Cabling functors of two fixes of functoriality are isomorphic.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.CobordismAction
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Fixes.Tube
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Fixes.TubularHandle
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Births
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Strip.Basic
import Canon.Lemmas.FoamCategories.Kirby.CablingRelations.Presentations2.Transport
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Choices
import Canon.Lemmas.FurtherNotions.KirbyFixes.Signs

/-!
# Cabling functors of two fixes of functoriality

The annuli born or dying between parallels and the handled cylinders keep in the tube, so the maps
that two lasagna algebras of `gl₂` Khovanov–Rozansky homology give them agree up to signs.  Such
signs can be absorbed, so the cabling functors of the two algebras are isomorphic.

## Main results

* `FoamCat.KirbyColour.nonempty_natIso_of_isKhRTwo`: the functors are isomorphic.
-/

open CategoryTheory Lasagna
open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}

/-- The framed cables are made of parallels at real places. -/
theorem isFlippedPair_framedCable (T : Knot.Tube L) (m : Fin n → ℕ) :
    IsFlippedPair T.toSphere (framedCable T m) (framedCable T m) :=
  ⟨Parallel m, inferInstance, _, _, _, _, fun _ => Complex.ofReal_im _,
    fun _ => norm_copyRadius_lt_one _, isPlaced_framedCable T m, isPlaced_framedCable T m⟩

variable {k : Type} [Field k] [CharZero k] {A A' : Theory.{0} k 2} {Φ Φ' : MultilinearFunctor k n}

/-- **The cabling functors of two fixes of functoriality are isomorphic.** -/
theorem nonempty_natIso_of_isKhRTwo (hA : A.IsKhRTwo) (hA' : A'.IsKhRTwo)
    (hΦ : ActsByCobordisms A T Φ) (hΦ' : ActsByCobordisms A' T Φ') :
    Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := exists_tubeComparison hA hA'
    (fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)) T.toSphere
  let θ (m : Fin n → ℕ) (q : ℤ × ℤ) :
      A.space (framedCable T m) q ≃ₗ[k] A'.space (framedCable T m) q :=
    θ₀ _ (isFlippedPair_framedCable T m) q
  have hθ : ∀ {m m' : Fin n → ℕ} (E : Diagram (fun _ : Unit => framedCable T m) (framedCable T m')),
      E.IsTubularShell T.toSphere → ∃ s : kˣ, ∀ {p q : ℤ × ℤ} (x : A.space (framedCable T m) p)
        (y : A.space (framedCable T m') q), IsShellImage E x y →
          IsShellImage E (θ m p x) ((s : k) • θ m' q y) := fun {m m'} E hE => by
    obtain ⟨s, hs, h⟩ := hθ₀ _ _ (isFlippedPair_framedCable T m) (isFlippedPair_framedCable T m')
      E hE
    rcases hs with rfl | rfl
    · exact ⟨1, h⟩
    · exact ⟨-1, fun {p q} x y hxy => by simpa using h x y hxy⟩
  obtain ⟨η, hu, ha, hh⟩ := hΦ
  obtain ⟨η', hu', ha', hh'⟩ := hΦ'
  let e (t : Fin n → ℤ) (m : Fin n → ℕ) :
      Φ.toFunctor.obj (powers k t m) ≅ Φ'.toFunctor.obj (powers k t m) :=
    GradedObject.isoMk _ _ fun p => ((η t m p).trans ((θ m _).trans (η' t m p).symm)).toModuleIso
  have square : ∀ {t t' : Fin n → ℤ} {m m' : Fin n → ℕ} (f : powers k t m ⟶ powers k t' m')
      (s : kˣ), (∀ p x, (s : k) • θ m' _ (η t' m' p ((Φ.toFunctor.map f p).hom x)) =
        η' t' m' p ((Φ'.toFunctor.map f p).hom ((η' t m p).symm (θ m _ (η t m p x))))) →
      Φ.toFunctor.map f ≫ (e t' m').hom = ((s⁻¹ : kˣ) : k) • ((e t m).hom ≫ Φ'.toFunctor.map f) :=
    fun {t t' m m'} f s h => funext fun p => ModuleCat.hom_ext (LinearMap.ext fun x => by
      have h' := congrArg (fun v => ((s⁻¹ : kˣ) : k) • (η' t' m' p).symm v) (h p x)
      simp only [map_smul, smul_smul, Units.inv_mul, one_smul, LinearEquiv.symm_apply_apply] at h'
      exact h')
  refine FurtherNotions.KirbyFixes.nonempty_iso_of_generatorMaps e (fun t m i j hj => ?_)
    (fun t m i j hj => ?_) fun m i h => ?_
  · obtain ⟨-, -, -, -, S, E, hS, hE, -⟩ := exists_birth_shell A T hj
    obtain ⟨s, hs⟩ := hθ E (isTubularShell_of_isPairBirth hS hE)
    refine ⟨s⁻¹, square _ s fun p x => ?_⟩
    have h' := hu' t m i j hj p ((η' t m p).symm (θ m _ (η t m p x))) S hS E hE
    rw [LinearEquiv.apply_symm_apply] at h'
    exact KhovanovStudies.eq_of_isShellImage (hs _ _ (hu t m i j hj p x S hS E hE)) h'
  · obtain ⟨-, -, -, -, S, E, hS, hE, -⟩ := exists_death_shell A T hj
    obtain ⟨s, hs⟩ := hθ E (isTubularShell_of_isPairDeath hS hE)
    refine ⟨s⁻¹, square _ s fun p x => ?_⟩
    have h' := ha' t m i j hj p ((η' t (addPair m i) p).symm
      (θ (addPair m i) _ (η t (addPair m i) p x))) S hS E hE
    rw [LinearEquiv.apply_symm_apply] at h'
    exact KhovanovStudies.eq_of_isShellImage (hs _ _ (ha t m i j hj p x S hS E hE)) h'
  · obtain ⟨E, hE, hmap⟩ := exists_tubularHandle T m ⟨i, ⟨0, h⟩⟩
    obtain ⟨s, hs⟩ := hθ E hE
    obtain ⟨S, E₀, hS, hE₀, -⟩ := exists_isHandledCylinder_shell T m ⟨i, ⟨0, h⟩⟩
    refine ⟨s⁻¹, fun t => square _ s fun p x => ?_⟩
    have h₁ := hs _ _ ((hh t m ⟨i, ⟨0, h⟩⟩ p x S hS E₀ hE₀).congr (hmap A hA S E₀ hS hE₀).symm)
    have h₂ := (hh' t m ⟨i, ⟨0, h⟩⟩ p ((η' t m p).symm (θ m _ (η t m p x))) S hS E₀ hE₀).congr
      (hmap A' hA' S E₀ hS hE₀).symm
    rw [LinearEquiv.apply_symm_apply] at h₂
    have h₃ := KhovanovStudies.eq_of_isShellImage h₁ h₂
    rw [← two_smul k, ← two_smul k, map_smul, smul_comm] at h₃
    exact smul_right_injective _ (two_ne_zero : (2 : k) ≠ 0) h₃

end FoamCat.KirbyColour

end

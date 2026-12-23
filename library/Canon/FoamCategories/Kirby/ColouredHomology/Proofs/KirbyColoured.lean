/-
Kirby-coloured Khovanov homology: existence and uniqueness.
-/
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Proofs.Unique

/-!
# Kirby-coloured Khovanov homology is well defined

In functorial `gl₂` Khovanov–Rozansky homology every framed link has a Kirby-coloured homology, for
every sublink that keeps one strand and every regrading, and any two are isomorphic.

## Main results

* `FoamCat.KirbyColour.exists_isKirbyColouredKhR`: existence.
* `FoamCat.KirbyColour.nonempty_iso_of_isKirbyColouredKhR`: uniqueness.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Lasagna.Theory.{0} k 2}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Every framed link has a Kirby-coloured Khovanov homology.** -/
theorem exists_isKirbyColouredKhR (hA : IsFoamKhRAlgebra A)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L₁ : Finset (Fin n)) (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    ∃ H, IsKirbyColouredKhR A L H L₁ d := by
  obtain ⟨K, T, hK, hT⟩ := exists_tube_framing L
  obtain ⟨Φ, hΦ⟩ :=
    exists_isCablingFunctor_isKhRTwo (Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA) T d
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
  exact ⟨_, K, T, hK, hT, Φ, hΦ, Ψ, hΨ, fun _ => ⟨Iso.refl _⟩⟩

/-- **The Kirby-coloured Khovanov homology is unique** up to isomorphism, whatever tube, cabling
functor and extension to colours give it. -/
theorem nonempty_iso_of_isKirbyColouredKhR (hA : IsFoamKhRAlgebra A)
    {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    {d : (Fin n → ZMod 2) → ℤ × ℤ} (hH : IsKirbyColouredKhR A L H L₁ d)
    (hH' : IsKirbyColouredKhR A L H' L₁ d) (p : ℤ × ℤ) : Nonempty (H p ≅ H' p) := by
  obtain ⟨K, T, hK, hT, Φ, hΦ, Ψ, hΨ, value⟩ := hH
  obtain ⟨K', T', hK', hT', Φ', hΦ', Ψ', hΨ', value'⟩ := hH'
  have hA' := Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA
  obtain ⟨x, -, hcap⟩ := exists_isHandleValue hA'
  obtain ⟨α, -⟩ := (hΦ.of_linkingNumber_eq
    (Knot.Link.isotopic_toSphere_iff.1 (hK.trans hK'.symm)) fun i =>
      (hT i).trans (hT' i).symm).exists_natIso (hasUniqueGeneratorShells_of_cap hA' hcap T') hΦ'
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  obtain ⟨β⟩ := KhovanovStudies.nonempty_iso_of_isColourExtension hΨ hΨ' α
  exact ⟨(value p).some ≪≫ (GradedObject.eval p).mapIso (β.app _) ≪≫ (value' p).some.symm⟩

end FoamCat.KirbyColour

end

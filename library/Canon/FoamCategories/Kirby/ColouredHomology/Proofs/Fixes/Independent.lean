/-
Coloured Khovanov homology does not depend on the fix of functoriality.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Fixes.Functors
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Proofs.Unique

/-!
# Coloured Khovanov homology does not depend on the fix of functoriality

Several lasagna algebras may stand for `gl₂` Khovanov–Rozansky homology.  Their cabling functors
are isomorphic, so a framed link has one homology in each colour, and one homology of its satellite
by the Kirby colour, whichever algebra is used.

## Main results

* `FoamCat.KirbyColour.nonempty_iso_of_isColouredKhR`: coloured homologies agree.
* `FoamCat.KirbyColour.nonempty_equiv_of_isRenormalizedKirbyKhR`: homologies of satellites agree.
-/

open CategoryTheory Lasagna
open scoped Manifold

noncomputable section

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A A' : Theory.{0} k 2}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The homology of a coloured framed link does not depend on the fix of functoriality**: those
taken from two lasagna algebras of `KhR₂` are isomorphic in every bidegree. -/
theorem nonempty_iso_of_isColouredKhR {X : Fin n → AnnularColour k}
    {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} (hH : IsColouredKhR A L X H)
    (hH' : IsColouredKhR A' L X H') (p : ℤ × ℤ) : Nonempty (H p ≅ H' p) := by
  obtain ⟨K, T, hK, hT, Φ, Ψ, hΦ, hact, hΨ, value⟩ := hH
  have hA' : IsFoamKhRAlgebra A' := by
    obtain ⟨_, _, -, -, _, _, h, -⟩ := hH'
    exact h.isFoamKhRAlgebra
  obtain ⟨Φ', hΦ'⟩ :=
    exists_isCablingFunctor_isKhRTwo (GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA') T 0
  obtain ⟨Ψ', hΨ'⟩ := exists_isColourExtension_multilinear Φ'
  have h : IsKhovanovCablingFunctor A' T Φ' :=
    ⟨hA', exists_isCableIso_congr (fun t m p => by simp [cableDegree]) hΦ'.exists_cableIso⟩
  obtain ⟨α⟩ := nonempty_natIso_of_isKhRTwo hΦ.isKhRTwo h.isKhRTwo hact h.actsByCobordisms
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  obtain ⟨β⟩ := KhovanovStudies.nonempty_iso_of_isColourExtension hΨ hΨ' α
  obtain ⟨e⟩ := KhovanovStudies.nonempty_iso_of_isColouredKhR (H := Ψ'.obj X)
    ⟨K, T, hK, hT, Φ', Ψ', h, h.actsByCobordisms, hΨ', fun _ => ⟨Iso.refl _⟩⟩ hH' p
  obtain ⟨e₀⟩ := value p
  exact ⟨e₀ ≪≫ (GradedObject.eval p).mapIso (β.app X) ≪≫ e⟩

/-- **The renormalized homology of the satellite of a framed link by the Kirby colour does not
depend on the fix of functoriality.** -/
theorem nonempty_equiv_of_isRenormalizedKirbyKhR {H H' : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    {L₁ : Finset (Fin n)} (hH : IsRenormalizedKirbyKhR A L H L₁)
    (hH' : IsRenormalizedKirbyKhR A' L H' L₁) (P : ℚ × ℚ) : Nonempty (H P ≃ₗ[k] H' P) := by
  obtain ⟨G, hG, value⟩ := hH
  obtain ⟨G', hG', value'⟩ := hH'
  exact ⟨((value P).some.trans (LinearEquiv.piCongrRight fun i =>
    (nonempty_iso_of_isColouredKhR (hG i.1.1) (hG' i.1.1) i.1.2).some.toLinearEquiv)).trans
      (value' P).some.symm⟩

end FoamCat.KirbyColour

end

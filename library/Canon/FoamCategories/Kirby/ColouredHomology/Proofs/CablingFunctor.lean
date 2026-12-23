/-
The cabling functor of Khovanov homology: existence and uniqueness.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.ColouredValues
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Fixes.Functors

/-!
# Cabling in Khovanov homology

Along every tube of a link of space functorial `gl₂` Khovanov–Rozansky homology has a cabling
functor, and only one up to isomorphism, whichever algebra of this homology is taken.

## Main results

* `FoamCat.KirbyColour.exists_isKhovanovCablingFunctor`: existence.
* `FoamCat.KirbyColour.IsKhovanovCablingFunctor.nonempty_natIso`: uniqueness.
-/

noncomputable section

open CategoryTheory Lasagna
open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A A' : Theory.{0} k 2}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Every tube has a cabling functor** of functorial `gl₂` Khovanov–Rozansky homology. -/
theorem exists_isKhovanovCablingFunctor (hA : IsFoamKhRAlgebra A) (T : Knot.Tube L) :
    ∃ Φ : MultilinearFunctor k n, IsKhovanovCablingFunctor A T Φ :=
  let ⟨Φ, hΦ⟩ := exists_isCablingFunctor_isKhRTwo (GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA) T 0
  ⟨Φ, hA, exists_isCableIso_congr (fun t m p => by simp [cableDegree]) hΦ.exists_cableIso⟩

/-- **The cabling functor is unique** up to isomorphism; the algebra does not matter. -/
theorem IsKhovanovCablingFunctor.nonempty_natIso {T : Knot.Tube L} {Φ Φ' : MultilinearFunctor k n}
    (h : IsKhovanovCablingFunctor A T Φ) (h' : IsKhovanovCablingFunctor A' T Φ') :
    Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) :=
  nonempty_natIso_of_isKhRTwo h.isKhRTwo h'.isKhRTwo h.actsByCobordisms h'.actsByCobordisms

end FoamCat.KirbyColour

end

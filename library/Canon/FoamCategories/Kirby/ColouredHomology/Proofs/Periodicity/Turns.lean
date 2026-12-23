/-
Turning one copy of a component, up to scalars.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Operators
import Canon.Lemmas.Lasagna.CabledHomology.Periodicity.FlipStrand

/-!
# Turns

A turn is a family of isomorphisms from the cables of a class with a copy of the `i`-th component
directed like it to the cables with this copy turned against it.  It moves the bidegree by
`(δ, -δ)` and commutes up to scalars with bare annuli, dots and the braids that keep the copy.
Khovanov homology has turns since reversing a component of a diagram only shifts the bidegree and
keeps the maps of cobordisms up to sign.  The periodicity of the cabled homology needs no more
about reversed components.

## Main definitions

* `Lasagna.IsTurn`: a turn.
* `Lasagna.HasTurns`: turns with the shifts `δ`.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- Isomorphisms that turn the first copy of the `i`-th component in the cables of class `α`,
moving the bidegree by `(δ, -δ)`. -/
structure IsTurn (A : Theory.{0} F 2) (T : Knot.Tube L) (α : Fin m → ℤ) (i : Fin m) (δ : ℤ)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))
    (θ : ∀ k : Multiplicity α, 1 ≤ k.1.1 i →
      CableSpaces A T k.1 ≃ₗ[F] CableSpaces A T (flipIndex i k.1)) : Prop where
  /-- The bidegree moves by `(δ, -δ)`. -/
  degree : ∀ k h d (v : A.space (cable T k.1) d), ∃ w,
    θ k h (DirectSum.of (fun d => A.space (cable T k.1) d) d v) =
      DirectSum.of (fun d => A.space (cable T (flipIndex i k.1)) d) (d + (δ, -δ)) w
  /-- Bare annuli are kept up to scalars. -/
  bare : ∀ k h j, ∃ c : F, c ≠ 0 ∧ ∀ v,
    (⟨_, θ (k.addPair j) (le_addPair_fst h) (A.bareMap T k.1 j v)⟩ :
        Σ l : (Fin m → ℕ) × (Fin m → ℕ), CableSpaces A T l) =
      ⟨_, c • A.bareMap T (flipIndex i k.1) j (θ k h v)⟩
  /-- Dots are kept up to scalars. -/
  dot : ∀ k h a, ∃ c : F, c ≠ 0 ∧ ∀ v,
    θ k h (A.strandDot T a x v) = c • A.strandDot T (Strand.flip h a) x (θ k h v)
  /-- Braids that keep the copy are kept up to scalars. -/
  braid : ∀ (k : Multiplicity α) h (b : CableBraid k.1) (b' : CableBraid (flipIndex i k.1))
    (E : Diagram (fun _ : Unit => cable T k.1) (cable T k.1))
    (E' : Diagram (fun _ : Unit => cable T (flipIndex i k.1)) (cable T (flipIndex i k.1))),
    E.IsBraid T b → E'.IsBraid T b' → b.perm.onStrands (Strand.first h) = Strand.first h →
    (∀ a, b'.perm.onStrands (Strand.flip h a) = Strand.flip h (b.perm.onStrands a)) →
    ∃ c : F, c ≠ 0 ∧ ∀ v, θ k h (A.totalMap E v) = c • A.totalMap E' (θ k h v)

/-- Every class has turns, with the shifts `δ`. -/
def HasTurns (A : Theory.{0} F 2) (T : Knot.Tube L) (δ : (Fin m → ℤ) → Fin m → ℤ)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) : Prop :=
  ∀ α i, ∃ θ, IsTurn A T α i (δ α i) x θ

end Lasagna

end

/-
Universal families of torsors with a frame of the sections of a twist.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Mathlib.RingTheory.FinitePresentation

/-!
# Universal framed families

For a twist `m` and a number `a` the families of torsors without first cohomology at `m - 1` with
a frame of `a` sections at `m` are covered by finitely presented universal ones: over every ring
of parameters there are elements generating the unit ideal, and the locus where one of them is
invertible is where the family is, uniquely, a base change of the corresponding universal family.

* `ClassicalLanglands.BunG.UniversalFrames`: such a system of universal families.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

/-- A system of universal families with a frame of the twist `m` with `a` members. -/
structure UniversalFrames {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    (C : TwoChartCurve k) {n : ℕ} (c : Fin n → Fin n → H) (m : ℤ) (a : ℕ) where
  /-- The index of the universal families. -/
  ι : Type u
  /-- Their parameters. -/
  B : ι → Type u
  [commRing : ∀ i, CommRing (B i)]
  [algebra : ∀ i, Algebra k (B i)]
  finitePresentation : ∀ i, Algebra.FinitePresentation k (B i)
  /-- The families. -/
  U : ∀ i, TwoChartTorsor H C (B i)
  /-- Their frames. -/
  v : ∀ i, Fin a → (U i).P₀.rows c × (U i).P₁.rows c
  surjective_cech : ∀ i, Function.Surjective ((U i).cech c (m - 1))
  isFrame : ∀ i, (U i).IsFrame c m (v i)
  cover : ∀ (R : Type u) [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R)
    (w : Fin a → T.P₀.rows c × T.P₁.rows c), Function.Surjective (T.cech c (m - 1)) →
    T.IsFrame c m w → ∃ g : ι → R, Ideal.span (Set.range g) = ⊤ ∧
      ∀ (i : ι) (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
        (T' : TwoChartTorsor H C R') (h : TwoChartTorsor.Hom f T T'),
        IsUnit (f (g i)) ↔ ∃ (ψ : B i →ₐ[k] R') (h' : TwoChartTorsor.Hom ψ (U i) T'),
          ∀ j, h'.mapPair (v i j) = h.mapPair (w j)
  ext : ∀ (i : ι) (R' : Type u) [CommRing R'] [Algebra k R'] (T' : TwoChartTorsor H C R')
    (ψ ψ' : B i →ₐ[k] R') (h : TwoChartTorsor.Hom ψ (U i) T')
    (h' : TwoChartTorsor.Hom ψ' (U i) T'), (∀ j, h.mapPair (v i j) = h'.mapPair (v i j)) →
      ψ = ψ' ∧ h.map₀ = h'.map₀ ∧ h.map₁ = h'.map₁ ∧ h.map = h'.map

namespace UniversalFrames

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

instance instCommRing (F : UniversalFrames C c m a) (i : F.ι) : CommRing (F.B i) :=
  F.commRing i

instance instAlgebra (F : UniversalFrames C c m a) (i : F.ι) : Algebra k (F.B i) :=
  F.algebra i

end UniversalFrames

end ClassicalLanglands.BunG

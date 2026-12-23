import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.TensorProduct.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring


open TensorProduct

namespace SteenrodAlgebra

inductive Generator : Type
  | bockstein : Generator
  | power (i : ℕ) : Generator
  deriving DecidableEq

def Generator.degree (p : ℕ) : Generator → ℕ
  | .bockstein => 1
  | .power i => if p = 2 then i else 2 * (p - 1) * i

open FreeAlgebra in
inductive AdemRel (p : ℕ) : FreeAlgebra (ZMod p) Generator → FreeAlgebra (ZMod p) Generator → Prop
  | power_zero : AdemRel p (ι _ (.power 0)) 1
  | bockstein_two : p = 2 → AdemRel p (ι _ .bockstein) (ι _ (.power 1))
  | adem_two (a b : ℕ) : p = 2 → 0 < a → a < 2 * b →
      AdemRel p (ι _ (.power a) * ι _ (.power b)) (∑ j ∈ Finset.range (a / 2 + 1),
        ((b - 1 - j).choose (a - 2 * j) : ZMod p) • (ι _ (.power (a + b - j)) * ι _ (.power j)))
  | bockstein_sq : p ≠ 2 → AdemRel p (ι _ .bockstein * ι _ .bockstein) 0
  | adem_odd (a b : ℕ) : p ≠ 2 → 0 < a → a < p * b →
      AdemRel p (ι _ (.power a) * ι _ (.power b)) (∑ i ∈ Finset.range (a / p + 1),
        ((-1 : ZMod p) ^ (a + i) * (((p - 1) * (b - i) - 1).choose (a - p * i) : ZMod p)) •
          (ι _ (.power (a + b - i)) * ι _ (.power i)))
  | adem_odd_bockstein (a b : ℕ) : p ≠ 2 → 0 < a → a ≤ p * b →
      AdemRel p (ι _ (.power a) * ι _ .bockstein * ι _ (.power b))
        ((∑ i ∈ Finset.range (a / p + 1),
          ((-1 : ZMod p) ^ (a + i) * (((p - 1) * (b - i)).choose (a - p * i) : ZMod p)) •
            (ι _ .bockstein * ι _ (.power (a + b - i)) * ι _ (.power i))) +
         ∑ i ∈ Finset.range ((a + p - 1) / p),
          ((-1 : ZMod p) ^ (a + i + 1) *
            (((p - 1) * (b - i) - 1).choose (a - p * i - 1) : ZMod p)) •
            (ι _ (.power (a + b - i)) * ι _ .bockstein * ι _ (.power i)))

end SteenrodAlgebra

abbrev SteenrodAlgebra (p : ℕ) [Fact p.Prime] : Type := RingQuot (SteenrodAlgebra.AdemRel p)

namespace SteenrodAlgebra

variable (p : ℕ) [Fact p.Prime]

def bockstein : SteenrodAlgebra p :=
  RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) .bockstein)

def power (i : ℕ) : SteenrodAlgebra p :=
  RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) (.power i))

def homogeneous (n : ℕ) : Submodule (ZMod p) (SteenrodAlgebra p) :=
  Submodule.span (ZMod p) {x | ∃ l : List Generator, (l.map (Generator.degree p)).sum = n ∧
    RingQuot.mkAlgHom (ZMod p) (AdemRel p) (l.map (FreeAlgebra.ι (ZMod p))).prod = x}

abbrev GradedDual : Type := DirectSum ℕ fun n => Module.Dual (ZMod p) (homogeneous p n)

noncomputable def milnorXi {σ : Type} (v : ℕ → σ) : ℕ → MvPolynomial σ (ZMod p)
  | 0 => 1
  | n + 1 => MvPolynomial.X (v n)

abbrev DualTwo : Type := MvPolynomial ℕ (ZMod 2)

noncomputable def DualTwo.xi (n : ℕ) : DualTwo := milnorXi 2 id n

def DualTwo.degree (n : ℕ) : ℕ := 2 ^ (n + 1) - 1

def DualTwo.homogeneous (n : ℕ) : Submodule (ZMod 2) DualTwo :=
  MvPolynomial.weightedHomogeneousSubmodule (ZMod 2) DualTwo.degree n

noncomputable def DualTwo.comul : DualTwo →ₐ[ZMod 2] DualTwo ⊗[ZMod 2] DualTwo :=
  MvPolynomial.aeval fun k =>
    ∑ j ∈ Finset.range (k + 2), (DualTwo.xi (k + 1 - j) ^ 2 ^ j) ⊗ₜ DualTwo.xi j

noncomputable def DualTwo.counit : DualTwo →ₐ[ZMod 2] ZMod 2 := MvPolynomial.aeval fun _ => 0

abbrev DualOdd (σ : Type) : Type :=
  ExteriorAlgebra (MvPolynomial σ (ZMod p)) (σ →₀ MvPolynomial σ (ZMod p))

noncomputable def DualOdd.tau {σ : Type} (s : σ) : DualOdd p σ :=
  ExteriorAlgebra.ι _ (Finsupp.single s 1)

noncomputable def DualOdd.comulPoly :
    MvPolynomial ℕ (ZMod p) →ₐ[ZMod p] MvPolynomial (ℕ ⊕ ℕ) (ZMod p) :=
  MvPolynomial.aeval fun k => ∑ j ∈ Finset.range (k + 2),
    milnorXi p Sum.inl (k + 1 - j) ^ p ^ j * milnorXi p Sum.inr j

noncomputable def DualOdd.comulTau (k : ℕ) : ℕ ⊕ ℕ →₀ MvPolynomial (ℕ ⊕ ℕ) (ZMod p) :=
  Finsupp.single (Sum.inl k) 1 + ∑ j ∈ Finset.range (k + 1),
    Finsupp.single (Sum.inr j) (milnorXi p Sum.inl (k - j) ^ p ^ j)

noncomputable def DualOdd.comul : DualOdd p ℕ →+* DualOdd p (ℕ ⊕ ℕ) :=
  letI : Algebra (MvPolynomial ℕ (ZMod p)) (DualOdd p (ℕ ⊕ ℕ)) :=
    ((algebraMap (MvPolynomial (ℕ ⊕ ℕ) (ZMod p)) (DualOdd p (ℕ ⊕ ℕ))).comp
      (comulPoly p).toRingHom).toAlgebra' fun c x => Algebra.commutes (comulPoly p c) x
  (ExteriorAlgebra.lift _ ⟨Finsupp.linearCombination _ fun k => ExteriorAlgebra.ι _ (comulTau p k),
    fun m => by
      obtain ⟨w, hw⟩ : ∃ w, Finsupp.linearCombination (MvPolynomial ℕ (ZMod p))
          (fun k => ExteriorAlgebra.ι (MvPolynomial (ℕ ⊕ ℕ) (ZMod p)) (comulTau p k)) m =
            ExteriorAlgebra.ι _ w :=
        ⟨m.sum fun k c => comulPoly p c • comulTau p k, by
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
          exact Finset.sum_congr rfl fun k _ =>
            (Algebra.smul_def (m k) _).trans (Algebra.smul_def (A := DualOdd p (ℕ ⊕ ℕ))
              (comulPoly p (m k)) (ExteriorAlgebra.ι _ (comulTau p k))).symm⟩
      rw [hw, ExteriorAlgebra.ι_sq_zero]⟩).toRingHom

end SteenrodAlgebra

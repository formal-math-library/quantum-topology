import Canon.BMW.RootOfUnity
import Canon.Subfactor.BratteliDiagram
import Canon.Subfactor.GeneratedAlgebra
import Canon.Subfactor.Index
import Canon.Subfactor.IsSubfactor
import Canon.Subfactor.RadicalQuotient
import Canon.Subfactor.TowerGNS
import Canon.VonNeumann.Hyperfinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Wenzl's subfactors of types B, C and D
-/

namespace BWMAlgebra

/-- Catalogue: qt-thm-w-wenzl-s-subfactors-of-types-b-c-d-from-bmw-algeb

Wenzl's theorem on the Birman–Murakami–Wenzl algebras at roots of unity.  For a group `t` of
either series with `m = t.2 ≥ 3` (`m` even for the symplectic one) and all `ℓ` above a bound,
with `q = exp (π i / ℓ)` and `r` the parameter of the series, the loop value `x` is nonzero and:

* there is exactly one Markov trace `tr` on the algebras `C_n`, and with respect to the
  anti-involutions `g ↦ g⁻¹`, `e ↦ e` it is positive semidefinite;
* in the GNS representation of the tower for `tr` the kernel on `C_n` is the radical of `tr`, so the quotients by the radicals are finite-dimensional C*-algebras, and the
  inclusions descend to them;
* the weak closure `M` is the hyperfinite II₁ factor and the von Neumann algebra `P` of the
  generators of index at least two is a subfactor of finite Jones index;
* the Bratteli diagram of the quotients is given by the tensor products with the vector
  representation inside the alcove.

Convention: for `Sp(m)` the root of unity has `ℓ` even: for odd `ℓ` the trace is not positive.
First proved or stated (we believe): Wenzl (1990), Quantum groups and subfactors of type B, C, and D. -/
theorem wenzl_subfactor_types_BCD (t : ClassicalGroup) (hm : 3 ≤ t.2)
    (ht : t.1 = true → Even t.2) :
    ∃ bound : ℕ, ∀ ℓ : ℕ, bound < ℓ → (t.1 = true → Even ℓ) →
    ∀ q r : ℂˣ, (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ) → r = t.parameter q →
    loopValue (r : ℂ) q ≠ 0 ∧
    ∃ (tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ)
      (st : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
        BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n),
      IsMarkovTrace r q tr ∧ (∀ tr', IsMarkovTrace r q tr' → tr' = tr) ∧
      (∀ n, IsUnitaryAdjoint r q n (st n)) ∧
      (∀ n a, 0 ≤ (tr n (st n a * a)).re ∧ (tr n (st n a * a)).im = 0) ∧
      (∀ (n : ℕ) (ι : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ]
          BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 1)),
        (∀ i : Fin (n - 1),
          ι (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
              g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i) ∧
            ι (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
              e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i)) →
        ∀ a, (∀ b, tr n (a * b) = 0) ↔ ∀ b, tr (n + 1) (ι a * b) = 0) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H))
        (Ω : H) (M P : VonNeumannAlgebra H),
        (∃ j : ∀ n, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ]
            BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 1),
          (∀ n (i : Fin (n - 1)),
            j n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
                g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                  (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i) ∧
              j n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
                e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                  (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i)) ∧
          Subfactor.IsTowerGNS j st tr π Ω) ∧
        (∀ n, Subfactor.IsRadicalCStarQuotient (tr n) (st n) (π n)) ∧
        ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
          closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, ((π n).range : Set (H →L[ℂ] H))) ∧
        M.IsHyperfiniteB ∧ M.IsIIOneFactor ∧
        P.IsGeneratedBy {x | ∃ (n : ℕ) (i : Fin (n - 1)), 1 ≤ i.val ∧
          (x = π n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
              BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) ∨
            x = π n (e r _ _ i))} ∧
        P.IsIIOneFactor ∧ Subfactor.IsSubfactor P M ∧ VonNeumannAlgebra.jonesIndex P M ≠ ⊤ ∧
        Subfactor.IsBratteliDiagram (fun n => (π n).range) (fusionLevel t ℓ)
          (fun lam mu => {nu | FusionAdj t ℓ lam nu}.indicator (fun _ => 1) mu) := sorry

end BWMAlgebra

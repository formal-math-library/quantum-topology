import Canon.ClassicalLanglands.AffineDeRham
import Canon.ClassicalLanglands.ExponentialDModule
import Canon.RingTheory.WeylAlgebra.Holonomic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The exponential D-module: statement
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

universe u v

namespace AffineDModule

/-- The exponential D-module on the line is holonomic, simple and not the structure sheaf; its
pullback along addition is its external square, compatibly with the evident identification at the
origin; and its pullback along a non-zero linear functional on a vector space, in the coordinates
of any basis, has no de Rham cohomology.
Catalogue: qt-thm-w-gl-exponential-d-module
First proved or stated (we believe): Standard. -/
theorem exponential_holonomic_simple_character (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] :
    WeylAlgebra.holonomic k (Fin 1) (exponential k) ∧
      IsSimpleModule (WeylAlgebra k (Fin 1)) (exponential k) ∧
      IsEmpty (exponential k ≅ structureSheaf k (Fin 1)) ∧
      (∃ φ : pullback (fun _ : Fin 1 => (X (Sum.inl 0) + X (Sum.inr 0) :
            MvPolynomial (Fin 1 ⊕ Fin 1) k)) (exponential k) ≅
          externalProduct (exponential k) (exponential k),
        φ.hom (pullbackSection (fun _ : Fin 1 => (X (Sum.inl 0) + X (Sum.inr 0) :
              MvPolynomial (Fin 1 ⊕ Fin 1) k)) (exponential k) (1 : MvPolynomial (Fin 1) k)) -
            externalProductSection (exponential k) (exponential k) (1 : MvPolynomial (Fin 1) k)
              (1 : MvPolynomial (Fin 1) k) ∈
          vanishingAt 0 (externalProduct (exponential k) (exponential k))) ∧
      ∀ (V : Type v) [AddCommGroup V] [Module k V] (n : ℕ) (b : Module.Basis (Fin n) k V)
        (ℓ : Module.Dual k V), ℓ ≠ 0 → ∀ m : ℤ,
          IsZero (deRhamCohomology
            (pullback (fun _ : Fin 1 => ∑ i, C (ℓ (b i)) * X i) (exponential k)) m) := sorry

end AffineDModule

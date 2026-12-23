/-
Filtered chain homotopy equivalence of filtered complexes over a polynomial ring.
-/
import Canon.Grid.Filtered

/-!
# Filtered chain homotopy equivalence over a polynomial ring

The invariants of knot Floer theory are filtered chain homotopy types: classes of filtered chain
complexes over a polynomial ring under the relation defined here.

## Main definitions

* `FloerAnalysis.FilteredHomotopyEquivalent`: two filtered chain complexes over `k[U_i : i ∈ σ]`
  are filtered chain homotopy equivalent.
-/

universe u v v' w w'

namespace FloerAnalysis

/-- The data `(gradeA, levelA, dA)` and `(gradeB, levelB, dB)` on two modules `A`, `B` over the
polynomial ring `k[U_i : i ∈ σ]` are *filtered chain homotopy equivalent*, or have the same
filtered chain homotopy type.  Both are filtered chain complexes, for the degrees `g` of the
variables, and there are

* chain maps `φ : A → B` and `ψ : B → A`, linear over the polynomial ring, that keep the degree
  and carry every level of the filtration into the level with the same index;
* maps `H : A → A` and `H' : B → B`, linear over the polynomial ring, that raise the degree by
  one and keep every level, with `dH + Hd = ψφ - 1` and `dH' + H'd = φψ - 1`.

See more: most-combinatorial-link-floer p.5 ; ozsvath-szabo-knot-invariants p.15
Convention: stated as a relation between two complexes, whose laws are part of it; `k` is any commutative ring and the complexes need not be finitely generated, as for `Grid.IsFilteredComplex`. -/
def FilteredHomotopyEquivalent {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'}
    (g : σ → ι → ℚ) {A : Type v} {B : Type v'} [AddCommGroup A] [Module (MvPolynomial σ k) A]
    [AddCommGroup B] [Module (MvPolynomial σ k) B]
    (gradeA : ℤ → AddSubgroup A) (levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A)
    (dA : A →ₗ[MvPolynomial σ k] A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B) (dB : B →ₗ[MvPolynomial σ k] B) :
    Prop :=
  Grid.IsFilteredComplex g gradeA levelA dA ∧ Grid.IsFilteredComplex g gradeB levelB dB ∧
  ∃ (φ : A →ₗ[MvPolynomial σ k] B) (ψ : B →ₗ[MvPolynomial σ k] A)
    (H : A →ₗ[MvPolynomial σ k] A) (H' : B →ₗ[MvPolynomial σ k] B),
    (∀ e, ∀ a ∈ gradeA e, φ a ∈ gradeB e) ∧ (∀ e, ∀ b ∈ gradeB e, ψ b ∈ gradeA e) ∧
    (∀ e, ∀ a ∈ gradeA e, H a ∈ gradeA (e + 1)) ∧
    (∀ e, ∀ b ∈ gradeB e, H' b ∈ gradeB (e + 1)) ∧
    (∀ s, ∀ a ∈ levelA s, φ a ∈ levelB s) ∧ (∀ s, ∀ b ∈ levelB s, ψ b ∈ levelA s) ∧
    (∀ s, ∀ a ∈ levelA s, H a ∈ levelA s) ∧ (∀ s, ∀ b ∈ levelB s, H' b ∈ levelB s) ∧
    φ ∘ₗ dA = dB ∘ₗ φ ∧ ψ ∘ₗ dB = dA ∘ₗ ψ ∧
    dA ∘ₗ H + H ∘ₗ dA = ψ ∘ₗ φ - LinearMap.id ∧
    dB ∘ₗ H' + H' ∘ₗ dB = φ ∘ₗ ψ - LinearMap.id

end FloerAnalysis

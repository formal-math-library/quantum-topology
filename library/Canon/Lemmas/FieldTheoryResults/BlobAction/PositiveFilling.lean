/-
Chain maps into a complex whose cycles of positive degree have linear fillings.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy

/-!
# Null homotopies from linear fillings

A complex of modules has linear fillings if a submodule of its degree zero lifts linearly to degree
one and linear maps send every cycle of positive degree to a chain that it bounds.  No module has
to be projective for the comparison of chain maps into such a complex.

## Main results

* `FieldTheoryResults.BlobAction.nonempty_homotopy_of_filling`: two chain maps into such a complex that
  differ in degree zero by elements of the submodule are homotopic.
-/

open CategoryTheory

universe v u

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {R : Type u} [CommRing R] {X Y : ChainComplex (ModuleCat.{v} R) ℕ}

/-- A chain map into a complex with linear fillings is null homotopic if its values in degree zero
lie in the submodule that lifts to degree one. -/
theorem nonempty_homotopy_zero_of_filling (P : Submodule R (Y.X 0)) (g : P →ₗ[R] Y.X 1)
    (hg : ∀ p, Y.d 1 0 (g p) = p.1) (h : ∀ m, Y.X (m + 1) →ₗ[R] Y.X (m + 2))
    (hh : ∀ m z, Y.d (m + 1) m z = 0 → Y.d (m + 2) (m + 1) (h m z) = z)
    (f : X ⟶ Y) (hf : ∀ x, f.f 0 x ∈ P) : Nonempty (Homotopy f 0) := by
  let zero : X.X 0 ⟶ Y.X 1 := ModuleCat.ofHom (g ∘ₗ (f.f 0).hom.codRestrict P hf)
  have hzero : f.f 0 = zero ≫ Y.d 1 0 := by
    ext x
    exact (hg ⟨_, hf x⟩).symm
  have fill : ∀ (n : ℕ) (φ : X.X (n + 1) ⟶ Y.X (n + 1)), φ ≫ Y.d (n + 1) n = 0 →
      ∃ ψ : X.X (n + 1) ⟶ Y.X (n + 2), φ = ψ ≫ Y.d (n + 2) (n + 1) := fun n φ hφ =>
    ⟨φ ≫ ModuleCat.ofHom (h n), by
      ext x
      exact (hh n (φ x) congr($hφ x)).symm⟩
  obtain ⟨one, hone⟩ := fill 0 (f.f 1 - X.d 1 0 ≫ zero) (by
    rw [Preadditive.sub_comp, Category.assoc, ← hzero, f.comm, sub_self])
  have step : ∀ (n : ℕ) (p : Σ' (k : X.X n ⟶ Y.X (n + 1)) (k' : X.X (n + 1) ⟶ Y.X (n + 2)),
      f.f (n + 1) = X.d (n + 1) n ≫ k + k' ≫ Y.d (n + 2) (n + 1)),
      ∃ k'' : X.X (n + 2) ⟶ Y.X (n + 3),
        f.f (n + 2) = X.d (n + 2) (n + 1) ≫ p.2.1 + k'' ≫ Y.d (n + 3) (n + 2) := fun n p => by
    obtain ⟨k'', hk⟩ := fill (n + 1) (f.f (n + 2) - X.d (n + 2) (n + 1) ≫ p.2.1) (by
      rw [Preadditive.sub_comp, f.comm, Category.assoc, sub_eq_zero]
      refine (congrArg (X.d (n + 2) (n + 1) ≫ ·) p.2.2).trans ?_
      rw [Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc, Limits.zero_comp, zero_add])
    exact ⟨k'', by rw [← hk, add_sub_cancel]⟩
  choose next hnext using step
  exact ⟨Homotopy.mkInductive f zero hzero one (by rw [← hone, add_sub_cancel])
    fun n p => ⟨next n p, hnext n p⟩⟩

/-- Two chain maps into a complex with linear fillings are homotopic if they differ in degree zero
by elements of the submodule that lifts to degree one. -/
theorem nonempty_homotopy_of_filling (P : Submodule R (Y.X 0)) (g : P →ₗ[R] Y.X 1)
    (hg : ∀ p, Y.d 1 0 (g p) = p.1) (h : ∀ m, Y.X (m + 1) →ₗ[R] Y.X (m + 2))
    (hh : ∀ m z, Y.d (m + 1) m z = 0 → Y.d (m + 2) (m + 1) (h m z) = z)
    (f f' : X ⟶ Y) (hf : ∀ x, f.f 0 x - f'.f 0 x ∈ P) : Nonempty (Homotopy f f') :=
  (nonempty_homotopy_zero_of_filling P g hg h hh (f - f') hf).map Homotopy.equivSubZero.symm

end FieldTheoryResults.BlobAction

end

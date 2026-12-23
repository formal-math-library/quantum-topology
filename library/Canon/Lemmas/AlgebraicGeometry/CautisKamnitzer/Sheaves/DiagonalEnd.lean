/-
Endomorphisms of the kernel of the identity.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusFunctions
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.StructureSheaf

/-!
# Endomorphisms of the kernel of the identity

An endomorphism of the structure sheaf of the diagonal is a number, so the kernel of the identity
has no idempotents but zero and the identity.  Hence an invertible kernel is no sum of two nonzero
ones, as used in the proof of the third Reidemeister move of Cautis and Kamnitzer.

## Main results

* `CautisKamnitzer.exists_eq_smul_id_diagonalSheaf`
* `CautisKamnitzer.eq_zero_or_eq_id_single_diagonalSheaf`: in the derived category.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- **The endomorphisms of the structure sheaf of the diagonal are numbers.** -/
theorem exists_eq_smul_id_diagonalSheaf (φ : diagonalSheaf hn d w ⟶ diagonalSheaf hn d w) :
    ∃ c : ℂ, φ = c • 𝟙 _ :=
  exists_eq_smul_id_of_forall_const (X := (chartDiagram hn d w).prod (chartDiagram hn d w))
    (hI := fun h x hx => res_mem_locusIdeal hn hn _ h x hx)
    (fun x _ hx => exists_sub_algebraMap_mem_diagonal (x := x) fun U V h => hx U V h) φ

/-- The kernel of the identity has only the trivial idempotents. -/
theorem eq_zero_or_eq_id_single_diagonalSheaf
    (e : (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w) ⟶
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w)) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 _ := by
  obtain ⟨g, rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective e
  rw [← Functor.map_comp] at he
  rcases eq_zero_or_eq_id_of_forall_const (exists_eq_smul_id_diagonalSheaf hn d w) g
      ((DerivedCategory.singleFunctor _ 0).map_injective he) with rfl | rfl
  · exact .inl (CategoryTheory.Functor.map_zero _ _ _)
  · exact .inr (CategoryTheory.Functor.map_id _ _)

end CautisKamnitzer

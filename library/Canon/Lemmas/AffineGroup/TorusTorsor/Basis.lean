import Canon.Lemmas.AffineGroup.TorusTorsor.OfLines
import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Lattice
import Mathlib.RingTheory.PicardGroup

/-!
# Torus torsors from tuples of lines

The braiding of an invertible module with itself is the identity, so any tuple of invertible
modules gives the parts at a basis of a strongly graded algebra over a lattice, unique up to a
unique equivalence of families: bundles for a split torus of rank `n` are `n`-tuples of lines.

* `ModuleCat.braiding_self_of_invertible`: the self-braiding of a line.
* `CategoryTheory.MulFamily.exists_stronglyGraded_lattice`: the torsor of a tuple of lines.
-/

open TensorProduct CategoryTheory MonoidalCategory

universe u

variable {R : Type u} [CommRing R]

/-- The braiding of an invertible module with itself is the identity. -/
theorem ModuleCat.braiding_self_of_invertible (M : ModuleCat.{u} R) [Module.Invertible R M] :
    (β_ M M).hom = 𝟙 _ :=
  ModuleCat.MonoidalCategory.tensor_ext fun x y =>
    (Module.Invertible.tmul_comm : y ⊗ₜ[R] x = x ⊗ₜ y)

/-- A tuple of invertible modules consists of the parts at the standard vectors of a strongly
graded algebra over the lattice, with part of degree zero the base. -/
theorem CategoryTheory.MulFamily.exists_stronglyGraded_lattice {n : ℕ}
    (L : Fin n → ModuleCat.{u} R) [∀ i, Module.Invertible R (L i)] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (𝒜 : (Fin n → ℤ) → Submodule R A)
      (_ : GradedAlgebra 𝒜), GradedAlgebra.IsStronglyGraded 𝒜 ∧ 𝒜 0 ≤ 1 ∧
        Function.Injective (algebraMap R A) ∧
        ∀ i, Nonempty (L i ≃ₗ[R] 𝒜 (Pi.single i 1)) := by
  obtain ⟨F, hF, hi⟩ := exists_isComm_lattice L
    (fun i => ModuleCat.of R (Module.Dual R (L i)))
    (fun i => (Module.Invertible.linearEquiv R (L i)).toModuleIso)
    fun i => ModuleCat.braiding_self_of_invertible (L i)
  obtain ⟨A, _, _, 𝒜, _, hs, h0, hinj, e, -⟩ := F.exists_stronglyGraded hF
  exact ⟨A, inferInstance, inferInstance, 𝒜, inferInstance, hs, h0, hinj, fun i =>
    ⟨(hi i).some.toLinearEquiv.symm ≪≫ₗ e (Pi.single i 1)⟩⟩

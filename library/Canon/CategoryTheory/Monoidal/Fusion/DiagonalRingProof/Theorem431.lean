import Canon.CategoryTheory.Monoidal.Fusion.DiagonalRingProof.MultiringReduced
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Module

universe w v u

namespace CategoryTheory.IsMultiringCategory

open MonoidalCategory

section Comm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Eckmann–Hilton: endomorphisms of the unit object commute under composition. -/
theorem comp_comm_tensorUnit (a b : 𝟙_ C ⟶ 𝟙_ C) : a ≫ b = b ≫ a := by
  have h := leftUnitAction_naturality a b
  rw [leftUnitAction_tensorUnit] at h
  exact h.symm

/-- The commutative ring `End(𝟙)` of a preadditive monoidal category (its ring structure is the
one of `End`, with commutativity from `comp_comm_tensorUnit`). Not an instance: used locally. -/
abbrev endTensorUnitCommRing [Preadditive C] : CommRing (End (𝟙_ C)) :=
  { (inferInstance : Ring (End (𝟙_ C))) with
    mul_comm := fun a b => comp_comm_tensorUnit b a }

end Comm

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- EGNO Theorem 4.3.1: for a multiring category `C` over an algebraically closed field `k`,
`End(𝟙)` is a semisimple ring, isomorphic as a `k`-algebra to `k^m` for some finite `m` (the type
of the library's `IsMultiringCategory.isSemisimpleRing_end_tensorUnit`). -/
theorem semisimple_end_tensorUnit [IsAlgClosed k] [hC : IsMultiringCategory k C] :
    IsSemisimpleRing (End (𝟙_ C)) ∧ ∃ m : ℕ, Nonempty (End (𝟙_ C) ≃ₐ[k] (Fin m → k)) := by
  let _ : CommRing (End (𝟙_ C)) := endTensorUnitCommRing
  have : FiniteDimensional k (End (𝟙_ C)) := hC.finiteDimensional_hom (𝟙_ C) (𝟙_ C)
  have : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite k (End (𝟙_ C))
  have : IsReduced (End (𝟙_ C)) := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha =>
    eq_zero_of_comp_self_eq_zero k a (by rw [pow_two] at ha; exact ha)
  refine ⟨IsArtinianRing.isSemisimpleRing_of_isReduced (End (𝟙_ C)), ?_⟩
  have hb : ∀ I : MaximalSpectrum (End (𝟙_ C)),
      Function.Bijective (algebraMap k (End (𝟙_ C) ⧸ I.asIdeal)) := fun _ =>
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin (MaximalSpectrum (End (𝟙_ C)))
  exact ⟨m, ⟨((IsArtinianRing.equivPi (End (𝟙_ C))).restrictScalars k).trans
    ((AlgEquiv.piCongrRight fun I => (AlgEquiv.ofBijective (Algebra.ofId k _) (hb I)).symm).trans
      (AlgEquiv.piCongrLeft' k (fun _ => k) σ))⟩⟩

end CategoryTheory.IsMultiringCategory

/-
Conjugation of a torus by the points of a group that contains it.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.InvariantTheory.Restriction.Image
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Conjugation of a torus

Let `φ : H → k[X]` give a homomorphism from a torus `T = Spec k[X]` to `G = Spec H`.  The points of
`T` separate its functions, so a point of `G` that carries the points of `T` into `T` preserves the
ideal of `T`, and its adjoint action preserves `Lie T`; a point that commutes with them fixes
`Lie T`.

## Main results

* `HopfAlgebra.adjoint_mem_range_of_conj`: the adjoint action preserves `Lie T`.
* `HopfAlgebra.adjoint_eq_self_of_conj`: the adjoint action fixes `Lie T`.
-/

noncomputable section

open Coalgebra WithConv

universe u v w

namespace HopfAlgebra

section Pull

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The differential of a closed embedding is injective. -/
theorem map_injective_of_surjective {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    {φ : H →ₐc[k] H'} (hφ : Function.Surjective φ) :
    Function.Injective (PointDerivation.map φ) := fun x y h => PointDerivation.ext fun a => by
  obtain ⟨a, rfl⟩ := hφ a
  exact LinearMap.congr_fun (congrArg (PointDerivation.toForm k H) h) a

/-- The value of a conjugate point. -/
theorem apply_conj (g n : WithConv (H →ₐ[k] k)) (a : H) :
    (g * n * g⁻¹).ofConv a = n.ofConv (pointConjugation g.ofConv a) := by
  rw [pointConjugation, AlgHom.comp_apply, apply_leftShift, apply_rightShift]
  rfl

end Pull

section Torus

variable {k : Type u} [Field k] {X : Type w} [AddCommGroup X] [Module.Finite ℤ X]

variable (k X) in
/-- The functions on a torus form an algebra of finite type. -/
theorem finiteType_addMonoidAlgebra : Algebra.FiniteType k (AddMonoidAlgebra k X) := by
  have : AddMonoid.FG X := by
    rw [← AddGroup.fg_iff_addMonoid_fg, ← Module.Finite.iff_addGroup_fg]
    infer_instance
  infer_instance

variable [IsAlgClosed k] [Module.Free ℤ X]

/-- A function on a torus that vanishes at all points is zero. -/
theorem eq_zero_of_forall_torus_point {a : AddMonoidAlgebra k X}
    (h : ∀ s : AddMonoidAlgebra k X →ₐ[k] k, s a = 0) : a = 0 := by
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  have := finiteType_addMonoidAlgebra k X
  exact MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero h

variable {H : Type v} [CommRing H] [HopfAlgebra k H] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {g : H →ₐ[k] k}

/-- A point that carries the points of a closed torus into the torus acts on its functions. -/
theorem exists_algHom_of_conj (hφ : Function.Surjective φ)
    (hg : ∀ s : AddMonoidAlgebra k X →ₐ[k] k, ∃ t : AddMonoidAlgebra k X →ₐ[k] k,
      ∀ a, s (φ (pointConjugation g a)) = t (φ a)) :
    ∃ c : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X,
      ∀ a, c (φ a) = φ (pointConjugation g a) := by
  have hker : RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) ≤
      RingHom.ker ((φ : H →ₐ[k] AddMonoidAlgebra k X).comp (pointConjugation g)) :=
    fun a ha => eq_zero_of_forall_torus_point fun s => by
      obtain ⟨t, ht⟩ := hg s
      exact (ht a).trans ((congrArg t ha).trans (map_zero t))
  exact ⟨AlgHom.liftOfSurjective (φ : H →ₐ[k] AddMonoidAlgebra k X) hφ _ hker,
    AlgHom.liftOfSurjective_apply _ hφ _ hker⟩

/-- A point that carries the points of a closed torus into the torus preserves its Lie algebra. -/
theorem adjoint_mem_range_of_conj (hφ : Function.Surjective φ)
    (hg : ∀ s : AddMonoidAlgebra k X →ₐ[k] k, ∃ t : AddMonoidAlgebra k X →ₐ[k] k,
      ∀ a, s (φ (pointConjugation g a)) = t (φ a))
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    PointDerivation.adjoint g (PointDerivation.map φ x) ∈
      LinearMap.range (PointDerivation.map φ).toLinearMap := by
  obtain ⟨c, hc⟩ := exists_algHom_of_conj hφ hg
  have hε : ∀ b, counit (R := k) (c b) = counit (R := k) b := fun b => by
    obtain ⟨a, rfl⟩ := hφ b
    rw [hc, CoalgHomClass.counit_comp_apply, counit_pointConjugation,
      CoalgHomClass.counit_comp_apply]
  exact ⟨PointDerivation.mk (PointDerivation.toForm k _ x ∘ₗ c.toLinearMap) fun a b => by
    simp [PointDerivation.toForm_mul, hε], PointDerivation.ext fun a =>
      congrArg (PointDerivation.toForm k _ x) (hc a)⟩

/-- A point that commutes with the points of a torus fixes its Lie algebra. -/
theorem adjoint_eq_self_of_conj
    (hg : ∀ (s : AddMonoidAlgebra k X →ₐ[k] k) (a : H), s (φ (pointConjugation g a)) = s (φ a))
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    PointDerivation.adjoint g (PointDerivation.map φ x) = PointDerivation.map φ x := by
  refine PointDerivation.ext fun a => congrArg (PointDerivation.toForm k _ x)
    (sub_eq_zero.1 (eq_zero_of_forall_torus_point fun s => ?_))
  rw [map_sub, sub_eq_zero]
  exact hg s a

end Torus

end HopfAlgebra

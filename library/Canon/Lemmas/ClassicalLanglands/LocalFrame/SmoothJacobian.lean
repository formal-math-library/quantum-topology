import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Basic

/-!
# The Jacobian of a smooth map in coordinates

For a formally smooth map `A → B` of algebras with coordinates the sequence
`0 → B ⊗ Ω_A → Ω_B → Ω_(B/A) → 0` is split exact, so the matrix of derivatives of the coordinates
of `A` has a left inverse.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_leftInverse_jacobian`.
-/

universe u

open TensorProduct KaehlerDifferential

namespace DerivedGeometry.CoordinateSystem

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [Algebra.FormallySmooth A B]

/-- **The Jacobian of a formally smooth map has a left inverse.** -/
theorem exists_leftInverse_jacobian {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (c : CoordinateSystem k A ι) (e : CoordinateSystem k B κ) :
    ∃ a : ι → κ → B, ∀ l l',
      ∑ i, a l i * e.deriv i (algebraMap A B (c.coord l')) = if l = l' then 1 else 0 := by
  let g := mapBaseChange k A B
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (KaehlerDifferential.map k A B B)
    LinearMap.id (KaehlerDifferential.map_surjective k A B)
  have hmem : ∀ y, y - s (KaehlerDifferential.map k A B B y) ∈ LinearMap.range g := fun y => by
    refine (exact_mapBaseChange_map k A B _).1 ?_
    rw [map_sub, ← LinearMap.comp_apply (KaehlerDifferential.map k A B B) s, hs,
      LinearMap.id_apply, sub_self]
  let r : Ω[B⁄k] →ₗ[B] B ⊗[A] Ω[A⁄k] := (LinearEquiv.ofInjective g hg).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range g)
      (LinearMap.id - s ∘ₗ KaehlerDifferential.map k A B B) hmem
  have hr : ∀ z, r (g z) = z := fun z => by
    refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
    have h0 : KaehlerDifferential.map k A B B (g z) = 0 :=
      (exact_mapBaseChange_map k A B _).2 ⟨z, rfl⟩
    simp [h0]
  let b := c.basis.baseChange B
  refine ⟨fun l i => b.coord l (r (e.basis i)), fun l l' => ?_⟩
  have hD : ∑ i, e.deriv i (algebraMap A B (c.coord l')) • e.basis i = g (b l') := by
    simp only [deriv_apply, e.basis.sum_repr]
    simp [g, b, c.basis_apply]
  have h := congrArg (fun z => b.coord l (r z)) hD
  simp only [map_sum, map_smul, hr, smul_eq_mul] at h
  rw [show b.coord l (b l') = if l = l' then 1 else 0 by
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end DerivedGeometry.CoordinateSystem

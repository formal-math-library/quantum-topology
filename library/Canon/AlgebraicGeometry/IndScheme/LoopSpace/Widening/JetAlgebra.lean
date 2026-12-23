import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

noncomputable section

open AlgebraicGeometry

namespace LoopSpaceWidening.JetAlgebra

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]

/-- `O_X` as a `D_X`-algebra, `∇_ξ = ξ`, over any chart `Spec B` over `k`.

See more: beilinson-drinfeld-hitchin, section 2.6.3.
Catalogue: rt-def-jet-scheme-arc-space-construction. -/
def tautologicalDAlgebra : Algebra.DAlgebra k B B where
  conn :=
    { toFun := fun ξ => (ξ : B →ₗ[k] B)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  conn_algebraMap _ _ := rfl
  conn_mul ξ x y := by
    change ξ (x * y) = ξ x * y + x * ξ y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  conn_lie _ _ := Derivation.commutator_coe_linear_map

/-- `J(O_X) = O_X` over any chart: `O_X` is the initial commutative `D_X`-algebra.

See more: beilinson-drinfeld-hitchin, section 2.6.3.
Catalogue: rt-def-jet-scheme-arc-space-construction. -/
theorem isJetAlgebra_self :
    IsJetAlgebra k B B B (tautologicalDAlgebra k B) (AlgHom.id B B) := by
  intro C _ _ _ _ DC
  refine ⟨fun f g _ => Subtype.ext (Subsingleton.elim _ _), fun g => ⟨⟨g, fun ξ y => ?_⟩, ?_⟩⟩
  · have e : ∀ z, g z = algebraMap B C z := fun z => g.commutes z
    rw [e, e]
    exact (DC.conn_algebraMap ξ y).symm
  · exact AlgHom.comp_id g

/-- Fact (1), `IsJetAlgebra` at the instance: over the chart `Spec 𝔽₂` over `Spec ℤ`,
`J(O_X) = O_X`.
See more: beilinson-drinfeld-hitchin, section 2.6.3.
Catalogue: rt-def-jet-scheme-arc-space-construction. -/
theorem isJetAlgebra_zmod_two :
    IsJetAlgebra ℤ (ZMod 2) (ZMod 2) (ZMod 2) (tautologicalDAlgebra ℤ (ZMod 2))
      (AlgHom.id (ZMod 2) (ZMod 2)) :=
  isJetAlgebra_self ℤ (ZMod 2)

/-- The universal property bites at the instance: over `Spec 𝔽₂ → Spec ℤ`, `O_X` with
`u = ev_0` is not `J(A¹_X)` (the `O_X`-algebra map `ev_1` has no `D_X`-preimage).
See more: beilinson-drinfeld-hitchin, section 2.6.3.
Catalogue: rt-def-jet-scheme-arc-space-construction. -/
theorem not_isJetAlgebra_polynomial_zmod_two :
    ¬ IsJetAlgebra ℤ (ZMod 2) (Polynomial (ZMod 2)) (ZMod 2) (tautologicalDAlgebra ℤ (ZMod 2))
      (Polynomial.aeval 0) := by
  intro h
  obtain ⟨f, hf⟩ := (h (ZMod 2) (tautologicalDAlgebra ℤ (ZMod 2))).2 (Polynomial.aeval 1)
  have h1 := congrArg (fun g : Polynomial (ZMod 2) →ₐ[ZMod 2] ZMod 2 => g Polynomial.X) hf
  simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_zero] at h1
  exact zero_ne_one h1

/-- Fact (1), `JetSchemePoints` at the instance: over the point `id : Spec 𝔽₂ → Spec 𝔽₂` of the
chart `Spec 𝔽₂` over `Spec ℤ`, the jets of `A¹_X` are the functions on the formal disc `D_x`.
See more: beilinson-drinfeld-hitchin, section 2.6.3.
Catalogue: rt-def-jet-scheme-arc-space-construction. -/
theorem jetSchemePoints_polynomial_zmod_two :
    Nonempty (JetSchemePoints ℤ (ZMod 2) (Polynomial (ZMod 2)) (AlgHom.id ℤ (ZMod 2)) ≃
      MeromorphicJets.FormalDisc (AlgHom.id ℤ (ZMod 2))) :=
  ⟨{ toFun := fun f => f Polynomial.X
     invFun := fun a => Polynomial.aeval a
     left_inv := fun _ => Polynomial.algHom_ext (Polynomial.aeval_X _)
     right_inv := fun a => Polynomial.aeval_X a }⟩

/-- Fact (2), the dropped assumption fails at the instance: `Spec 𝔽₂ → Spec ℤ` is not smooth.
A smooth algebra is flat, and on a flat `ℤ`-module `2 • ·` is injective; on `𝔽₂` it sends
`1` and `0` both to `0`.
See more: beilinson-drinfeld-hitchin, section 2.6.3.
Catalogue: rt-def-jet-scheme-arc-space-construction. -/
theorem not_smooth_zmod_two : ¬ Algebra.Smooth ℤ (ZMod 2) := by
  intro _
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  have h : (1 : ZMod 2) = 0 := hreg (by decide)
  exact one_ne_zero h

/-- The printed case given back: a point `Spec ℂ` is smooth over `ℂ`, and there `J(O_X) = O_X`.
See more: beilinson-drinfeld-hitchin, section 2.6.3.
Catalogue: rt-def-jet-scheme-arc-space-construction. -/
theorem smooth_complex_isJetAlgebra :
    Algebra.Smooth ℂ ℂ ∧
      IsJetAlgebra ℂ ℂ ℂ ℂ (tautologicalDAlgebra ℂ ℂ) (AlgHom.id ℂ ℂ) :=
  ⟨inferInstance, isJetAlgebra_self ℂ ℂ⟩

end LoopSpaceWidening.JetAlgebra

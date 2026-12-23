import Canon.QuantumGroup.SymmetricPairClassical.Proofs.Symmetrised

/-!
# The involution of a symmetric pair

In finite type the automorphism `θ(X, τ)` of an admissible pair is an involution, and the two orders
in which the sources compose its factors give the same map, as `τ ∘ ω` commutes with `Ad m_X`. On
the Cartan subalgebra, identified with its dual by the invariant form, it is the map `Θ` of the root
lattice.
-/

noncomputable section

open QuantumGroup QuantumGroup.CartanDatum FurtherTheory.ClassicalLimit
open Finsupp (single)

namespace Checks

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {X : Set I}
  {τ : Equiv.Perm I} {s : I → ℂ}

section

variable {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}

/-- In finite type `θ(X, τ)` has square one. -/
theorem involutive_of_isSymmetricPairInvolution (hC : C.IsFiniteType)
    (h : C.IsSymmetricPairInvolution X τ s θ) : Function.Involutive θ := by
  let D := C.symmetrise h.1.isDiagramAutomorphism
  have hF : D.IsFormAdmissiblePair X τ := h.1.symmetrise
  have hD : D.IsFiniteType := hC.symmetrise C h.1.isDiagramAutomorphism
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation (C := D) hD
  have hsD : D.IsTwistingCharacter X τ s := (isTwistingCharacter_symmetrise C _).2 h.2.1
  exact ((isSymmetricPairInvolution_iff (θ := θ) hD hsp hF.d_apply).1
    ⟨hF.toIsAdmissiblePair, hsD, h.2.2⟩).2.2.1

/-- When `τ` preserves the symmetrizers, `θ(X, τ)` acts on the Cartan subalgebra as `Θ`, where the
invariant form identifies the simple root `α_i` with `d_i h_i`. -/
theorem apply_H_of_isSymmetricPairInvolution (hC : C.IsFiniteType)
    (hd : ∀ i, C.d (τ i) = C.d i) (h : C.IsSymmetricPairInvolution X τ s θ) (i : I) :
    (C.d i : ℂ) • θ (C.serreGenerator (.H i)) =
      ∑ j, ((C.satakeTheta X τ (single i 1) j : ℂ) * (C.d j : ℂ)) • C.serreGenerator (.H j) := by
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation (C := C) hC
  exact ((isSymmetricPairInvolution_iff hC hsp hd).1 h).2.2.2.2.1 i

end

/-- In finite type `τ ∘ ω` commutes with `Ad m_X`, the composite of the classical braid operators
along a reduced word of `w_X`, when `τ` preserves the symmetrizers. -/
theorem foldr_diagramLift_chevalley_of_form (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ)
    {ω π : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    {T : I → (Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan)}
    (hω : C.IsChevalleyInvolution ω) (hπ : C.IsDiagramLift τ π)
    (hT : ∀ j ∈ X, C.IsClassicalBraidOperator j (T j)) {w : List I} (hw : C.IsLongestWordIn X w)
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    w.foldr (fun j y => T j y) (π (ω x)) = π (ω (w.foldr (fun j y => T j y) x)) := by
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation (C := C) hC
  have eω : ω = C.chevalleyLieHom := C.lieHom_ext_serre
    (fun i => (hω i).1.trans (C.chevalleyLieHom_gen i).2.1.symm)
    fun i => (hω i).2.1.trans (C.chevalleyLieHom_gen i).2.2.symm
  have eπ : π = C.permLieHom hadm.isFormAutomorphism := C.lieHom_ext_serre
    (fun i => (hπ i).1.trans (C.permLieHom_gen hadm.isFormAutomorphism i).2.1.symm)
    fun i => (hπ i).2.1.trans (C.permLieHom_gen hadm.isFormAutomorphism i).2.2.symm
  rw [foldr_eq_braidLieWord hC hw.1 hT, foldr_eq_braidLieWord hC hw.1 hT, eω, eπ,
    braidLieWord_map_chevalley, braidLieWord_map_perm]
  exact C.braidLieWord_eq_of_isLongestWordIn hC hsp hw
    (hw.map hadm.isDiagramAutomorphism hadm.apply_mem_iff) _

/-- In finite type `τ ∘ ω` commutes with `Ad m_X` for every admissible pair. -/
theorem foldr_diagramLift_chevalley (hC : C.IsFiniteType) (hadm : C.IsAdmissiblePair X τ)
    {ω π : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    {T : I → (Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan)}
    (hω : C.IsChevalleyInvolution ω) (hπ : C.IsDiagramLift τ π)
    (hT : ∀ j ∈ X, C.IsClassicalBraidOperator j (T j)) {w : List I} (hw : C.IsLongestWordIn X w)
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    w.foldr (fun j y => T j y) (π (ω x)) = π (ω (w.foldr (fun j y => T j y) x)) :=
  foldr_diagramLift_chevalley_of_form (C := C.symmetrise hadm.isDiagramAutomorphism)
    (hC.symmetrise C hadm.isDiagramAutomorphism) hadm.symmetrise hω hπ hT hw x

/-- In finite type `θ(X, τ)` is also the composite `Ad s ∘ τ ∘ ω ∘ Ad m_X`. -/
theorem isSymmetricPairInvolution_iff_comp (hC : C.IsFiniteType)
    {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan} :
    C.IsSymmetricPairInvolution X τ s θ ↔
      C.IsAdmissiblePair X τ ∧ C.IsTwistingCharacter X τ s ∧
        ∃ (ω π a : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan)
          (T : I → (Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan)),
          C.IsChevalleyInvolution ω ∧ C.IsDiagramLift τ π ∧ C.IsCharacterAction s a ∧
            (∀ j ∈ X, C.IsClassicalBraidOperator j (T j)) ∧
            ∀ w, C.IsLongestWordIn X w →
              ∀ x, θ x = a (π (ω (w.foldr (fun j y => T j y) x))) := by
  refine and_congr_right fun hadm => and_congr_right fun _ => exists_congr fun ω =>
    exists_congr fun π => exists_congr fun a => exists_congr fun T => and_congr_right fun hω =>
      and_congr_right fun hπ => and_congr_right fun _ => and_congr_right fun hT =>
        forall_congr' fun w => forall_congr' fun hw => forall_congr' fun x => ?_
  rw [foldr_diagramLift_chevalley hC hadm hω hπ hT hw]

end Checks

end

/-
Maps of a quantum group that permute its generators preserve the symmetrizers.
-/
import Canon.QuantumGroup.DiagramTwist
import Canon.Lemmas.QuantumGroup.GeneratorNonzero
import Canon.Lemmas.QuantumGroup.WeylModule

/-!
# The symmetrizers under a map that permutes the generators

Let `σ` be an automorphism of a Dynkin diagram, and let `q` be no root of unity.  The map
`QuantumGroup.Uq.diagramHom` with the values `E_i ↦ E_(σ i)`, `F_i ↦ F_(σ i)`, `K_μ ↦ K_(σ μ)` is
defined when `σ` preserves the symmetrizers `d_i`.  This is needed: the relation between `K_i` and
`E_i` has the scalar `q ^ (2 d_i)`, so an algebra map with these values exists only in that case.
-/

namespace Checks.QuantumGroup

open _root_.QuantumGroup Uq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {σ : Equiv.Perm I}

/-- If an algebra map carries `E_i` to `E_(σ i)` and `K_i` to `K_(σ i)`, and `q` is no root of
unity, then `d_(σ i) = d_i`. -/
theorem d_apply_eq_of_map_E_K (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) (i : I)
    (hE : φ (E k q _ i) = E k q _ (σ i))
    (hK : φ (K k q _ (Finsupp.single i 1)) = K k q _ (Finsupp.single (σ i) 1)) :
    C.d (σ i) = C.d i := by
  have hroot : (RootDatum.rootLattice C).root (σ i) ≠ -(RootDatum.rootLattice C).root (σ i) := by
    intro h
    simpa [RootDatum.rootLattice] using DFunLike.congr_fun h (σ i)
  have h := congrArg φ (K_mul_E (k := k) (q := q) (R := RootDatum.rootLattice C)
    (Finsupp.single i 1) i)
  rw [map_mul, map_smul, map_mul, hE, hK] at h
  have h1 := Units.ext (eq_of_K_mul_E_eq_smul k q _ (σ i) _ _
    (val_pow_sub_inv_ne_zero hq (C.d_pos (σ i))) hroot h)
  have hinj : Function.Injective fun n : ℤ => q ^ n :=
    injective_zpow_iff_not_isOfFinOrder.2 fun h0 => by
      obtain ⟨n, hn, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 h0
      exact hq n hn.ne' h2
  have h2 : (C.d i : ℤ) * C.cartan i i = C.d (σ i) * C.cartan (σ i) (σ i) := by
    simpa [RootDatum.rootLattice] using hinj h1
  rw [C.cartan_diag, C.cartan_diag] at h2
  omega

/-- For `q` no root of unity, an automorphism `σ` of the diagram gives an algebra map with the
values `E_i ↦ E_(σ i)`, `F_i ↦ F_(σ i)`, `K_μ ↦ K_(σ μ)` exactly when it preserves the
symmetrizers. -/
theorem exists_hom_iff_d_apply_eq (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hσ : C.IsDiagramAutomorphism σ) :
    (∃ φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C),
      (∀ i, φ (E k q _ i) = E k q _ (σ i)) ∧ (∀ i, φ (F k q _ i) = F k q _ (σ i)) ∧
        ∀ μ, φ (K k q _ μ) = K k q _ (μ.mapDomain σ)) ↔
      ∀ i, C.d (σ i) = C.d i := by
  refine ⟨fun ⟨φ, hE, _, hK⟩ i => d_apply_eq_of_map_E_K hq φ i (hE i) ?_, fun hd =>
    ⟨diagramHom k q σ hσ hd, diagramHom_E hσ hd, diagramHom_F hσ hd, diagramHom_K hσ hd⟩⟩
  rw [hK, Finsupp.mapDomain_single]

end Checks.QuantumGroup

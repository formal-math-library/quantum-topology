/-
The p-DG nilHecke algebra acts on its polynomial module by all symmetric-linear endomorphisms.
-/
import Canon.Lemmas.NilHecke.SmallPlus.Data
import Canon.Lemmas.NilHecke.Staircase
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# The endomorphisms of the polynomial module

Khovanov and Qi (p. 30) define `NH_n` a second time as the algebra of the endomorphisms of `Pol_n`
that are linear over the symmetric polynomials.  Here this is shown for every module with
`NilHecke.IsPolynomialModule`.
-/

noncomputable section

open MvPolynomial

namespace Checks.NilHecke

open _root_.NilHecke

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ}

/-- The operators on polynomials that are linear over the symmetric ones come from `NH_n`. -/
theorem exists_strandRepHom_eq {Φ : Module.End k (MvPolynomial (Fin n) k)}
    (hΦ : ∀ s ∈ symmetricSubalgebra (Fin n) k, ∀ P, Φ (s * P) = s * Φ P) :
    ∃ x, strandRepHom k n x = Φ := by
  rcases n with _ | m
  · obtain ⟨c, hc⟩ := C_surjective (R := k) (Fin 0) (Φ 1)
    refine ⟨algebraMap k _ c, LinearMap.ext fun P => ?_⟩
    have h := hΦ P ((mem_symmetricSubalgebra P).2 fun σ => by
      rw [Subsingleton.elim σ 1]; exact rename_id_apply P) 1
    rw [AlgHom.commutes, Module.algebraMap_end_apply, smul_eq_C_mul, hc, mul_comm, ← h, mul_one]
  rw [← mem_adjoin_operators_iff k m, ← range_polynomialRep] at hΦ
  obtain ⟨b, rfl⟩ := hΦ
  refine ⟨(strandEquiv k m).symm b, ?_⟩
  rw [← strandRepHom_unique (ρ := (NilHeckeAlgebra.polynomialRep k m).comp
    (strandEquiv k m).toAlgHom) (fun i => ?_) fun j P => ?_]
  · simp
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandEquiv_dot,
      ← NilHeckeAlgebra.polynomialInclusion_X_eq_x,
      NilHeckeAlgebra.polynomialRep_polynomialInclusion]
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandEquiv_crossing,
      NilHeckeAlgebra.polynomialRep_u_eq_divDiff]
    exact mul_divDiff_eq_sub_rename k j P

/-- The operators of `NH_n` are linear over the symmetric polynomials. -/
theorem strandRepHom_symmetric_mul (x : StrandAlgebra k n) {s : MvPolynomial (Fin n) k}
    (hs : s ∈ symmetricSubalgebra (Fin n) k) (P : MvPolynomial (Fin n) k) :
    strandRepHom k n x (s * P) = s * strandRepHom k n x P := by
  have hx : x ∈ Algebra.adjoin k (Set.range (dot (n := n) k) ∪ Set.range (crossing (n := n) k)) :=
    adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction generalizing P with
  | mem x hx =>
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := hx
    · simp only [strandRepHom_dot, LinearMap.mulLeft_apply]
      ring
    · refine mul_left_cancel₀ (sub_ne_zero.2 ((X_injective (R := k)).ne
        (Fin.ne_of_val_ne (by simp [leftStrand, rightStrand]) : leftStrand j ≠ rightStrand j))) ?_
      rw [strandRepHom_crossing, mul_left_comm, strandRepHom_crossing, map_mul,
        (mem_symmetricSubalgebra s).1 hs]
      ring
  | algebraMap r => simp [AlgHom.commutes, Module.algebraMap_end_apply]
  | add x y _ _ hx hy => simp [hx, hy, mul_add]
  | mul x y _ _ hx hy => simp [hx, hy]

variable {p : ℕ} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} {α : Fin n → k}
  {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}

/-- The algebra acts on a polynomial module as `NH_n` does on polynomials. -/
theorem apply_smul (hP : IsPolynomialModule φ α P e) (x : StrandAlgebra k n) (v : P.carrier) :
    e (φ x • v) = strandRepHom k n x (e v) := by
  rw [← strandRepHom_unique (ρ := ((e.conjAlgEquiv k).toAlgHom.comp
    (Algebra.lsmul k k P.carrier)).comp φ.toAlgHom) (fun i => LinearMap.ext fun Q => ?_)
    fun j Q => ?_]
  · simp [LinearEquiv.conjAlgEquiv_apply]
  · simp [LinearEquiv.conjAlgEquiv_apply, hP.dot_smul]
  · simpa [LinearEquiv.conjAlgEquiv_apply] using hP.crossing_smul j (e.symm Q)

/-- On a polynomial module the actions of elements of the algebra are the endomorphisms that are
linear over the symmetric polynomials, and each of these is the action of only one element. -/
theorem existsUnique_smul_eq_iff (hP : IsPolynomialModule φ α P e)
    (Φ : P.carrier →ₗ[k] P.carrier) :
    (∃! a : A.carrier, ∀ v, a • v = Φ v) ↔
      ∀ s ∈ symmetricSubalgebra (Fin n) k, ∀ v, Φ (e.symm (s * e v)) = e.symm (s * e (Φ v)) := by
  constructor
  · rintro ⟨a, ha, -⟩ s hs v
    obtain ⟨x, rfl⟩ := φ.surjective a
    apply e.injective
    rw [← ha, ← ha, apply_smul hP, apply_smul hP, e.apply_symm_apply, e.apply_symm_apply,
      strandRepHom_symmetric_mul x hs]
  · intro h
    obtain ⟨x, hx⟩ := exists_strandRepHom_eq (k := k) (Φ := e.conjAlgEquiv k Φ) fun s hs Q => by
      simpa [LinearEquiv.conjAlgEquiv_apply] using congrArg e (h s hs (e.symm Q))
    refine ⟨φ x, fun v => e.injective ?_, fun b hb => ?_⟩
    · simp [apply_smul hP, hx, LinearEquiv.conjAlgEquiv_apply]
    · obtain ⟨y, rfl⟩ := φ.surjective b
      refine congrArg φ (strandRepHom_injective k n (LinearMap.ext fun Q => ?_))
      have h1 := apply_smul hP y (e.symm Q)
      rw [hb, e.apply_symm_apply] at h1
      rw [← h1, hx]
      simp [LinearEquiv.conjAlgEquiv_apply]

end Checks.NilHecke

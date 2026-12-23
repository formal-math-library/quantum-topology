/-
Semisimple representations in SL_n and the points of the character variety.
-/
import Canon.Lemmas.Checks.CharacterVariety.SLnPoints
import Canon.Lemmas.Checks.SemisimpleTraces
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RepresentationTheory.Semisimple

/-!
# Semisimple representations and the points of an `SL_n`-character variety

For a finitely generated group `G` and an algebraically closed field `K` of characteristic zero,
every homomorphism from the coordinate ring of the `SL_n(K)`-character variety to `K` is the
evaluation at a semisimple representation, which is unique up to conjugation.  This is the part of
Proposition 2.1 of Sikora that is not in `Checks.CharacterPoints.bijOn_character`.

## Main results

* `Checks.CharacterPoints.exists_conjugate_eq`: semisimple representations with the same character
  are conjugate.
* `Checks.CharacterPoints.exists_isSemisimple`: every character is that of a semisimple
  representation.
* `Checks.CharacterPoints.exists_isSemisimple_eq_eval`: the correspondence.
-/

open Matrix Skein.SLnWeb Module
open scoped MatrixGroups MonoidAlgebra

noncomputable section

namespace Checks.CharacterPoints

variable {K : Type*} [Field K] {n : ℕ} {G : Type*} [Group G]

/-- The representation of `G` on `Kⁿ` by the matrices `ρ g`. -/
def standardRep (ρ : G →* SL(n, K)) : Representation K G (Fin n → K) where
  toFun g := Matrix.toLin' (ρ g).1
  map_one' := by rw [map_one]; exact Matrix.toLin'_one
  map_mul' g h := by rw [map_mul]; exact Matrix.toLin'_mul _ _

/-- The trace of an element of the group algebra is determined by the character. -/
theorem trace_lsmul_eq {ρ σ : G →* SL(n, K)} (h : ∀ g, (ρ g).1.trace = (σ g).1.trace) (a : K[G]) :
    LinearMap.trace K (standardRep ρ).asModule (Algebra.lsmul K K _ a) =
      LinearMap.trace K (standardRep σ).asModule (Algebra.lsmul K K _ a) := by
  have key : ∀ (τ : G →* SL(n, K)) (a : K[G]),
      LinearMap.trace K (standardRep τ).asModule (Algebra.lsmul K K _ a) =
        LinearMap.trace K (Fin n → K) ((standardRep τ).asAlgebraHom a) := fun τ a => by
    rw [← LinearMap.trace_conj' _ (standardRep τ).asModuleEquiv]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    exact (standardRep τ).asModuleEquiv_map_smul a _
  rw [key, key]
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    simpa [standardRep] using h g
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

/-- **Semisimple representations with the same character are conjugate.** -/
theorem exists_conjugate_eq [IsAlgClosed K] [CharZero K] {ρ σ : G →* SL(n, K)}
    (hρ : (standardRep ρ).IsSemisimpleRepresentation)
    (hσ : (standardRep σ).IsSemisimpleRepresentation)
    (h : ∀ g, (ρ g).1.trace = (σ g).1.trace) : ∃ A : SL(n, K), σ = conjugate A ρ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, MonoidHom.ext fun g => Subtype.ext (Subsingleton.elim _ _)⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ
  obtain ⟨e⟩ := SemisimpleTraces.nonempty_linearEquiv_of_trace_eq (K := K) (trace_lsmul_eq h)
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) := (standardRep ρ).asModuleEquiv.symm.trans
    ((e.restrictScalars K).trans (standardRep σ).asModuleEquiv)
  have hL : ∀ g v, L (standardRep ρ g v) = standardRep σ g (L v) := fun g v => by
    change (standardRep σ).asModuleEquiv (e ((standardRep ρ).asModuleEquiv.symm _)) = _
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_of]
    rfl
  let P : GL (Fin n) K := ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' L.symm,
    by rw [← LinearMap.toMatrix'_comp, L.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, L.symm_comp, LinearMap.toMatrix'_id]⟩
  have hP : ∀ g, P.1 * (ρ g).1 = (σ g).1 * P.1 := fun g => by
    refine Matrix.toLin'.injective ?_
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => hL g v
  obtain ⟨A, hA⟩ := exists_conj_eq P
  refine ⟨A, MonoidHom.ext fun g => Subtype.ext ?_⟩
  change (σ g).1 = A.1 * (ρ g).1 * (A⁻¹ : SL(n, K)).1
  rw [hA, hP, mul_assoc, Units.mul_inv, mul_one]

/-- **Every character is the character of a semisimple representation.** -/
theorem exists_isSemisimple [CharZero K] (ρ : G →* SL(n, K)) :
    ∃ σ : G →* SL(n, K), (standardRep σ).IsSemisimpleRepresentation ∧
      ∀ g, (σ g).1.trace = (ρ g).1.trace := by
  obtain ⟨N, _, _, _, _, _, hN, hrank, hdet⟩ :=
    SemisimpleTraces.exists_isSemisimpleModule (K := K) (A := K[G]) (standardRep ρ).asModule
  have hn : finrank K N = n := hrank.trans
    ((standardRep ρ).asModuleEquiv.finrank_eq.trans (Module.finrank_fin_fun K))
  let b : Basis (Fin n) K N := Module.finBasisOfFinrankEq K N hn
  have hρ : ∀ g, Algebra.lsmul K K (standardRep ρ).asModule (MonoidAlgebra.of K G g) =
      (standardRep ρ).asModuleEquiv.symm.conj (Matrix.toLin' (ρ g).1) := fun g =>
    LinearMap.ext fun v => ((standardRep ρ).asModuleEquiv_symm_map_rho g
      ((standardRep ρ).asModuleEquiv v)).symm
  let σ : G →* SL(n, K) := MonoidHom.mk'
    (fun g => ⟨LinearMap.toMatrix b b (Algebra.lsmul K K N (MonoidAlgebra.of K G g)), by
      rw [LinearMap.det_toMatrix, hdet, hρ, LinearEquiv.conj_apply, LinearMap.comp_assoc,
        LinearMap.det_conj, LinearMap.det_toLin']
      exact (ρ g).2⟩) fun g h => Subtype.ext (by
      change LinearMap.toMatrix b b _ = LinearMap.toMatrix b b _ * LinearMap.toMatrix b b _
      rw [map_mul, map_mul, ← LinearMap.toMatrix_mul])
  refine ⟨σ, ?_, fun g => ?_⟩
  · rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    let f : N →ₗ[K] (standardRep σ).asModule :=
      (b.equivFun.trans (standardRep σ).asModuleEquiv.symm).toLinearMap
    have hf : ∀ (g : G) (v : N), f (MonoidAlgebra.single g (1 : K) • v) =
        MonoidAlgebra.single g (1 : K) • f v := fun g v => by
      have h1 := (standardRep σ).asModuleEquiv_symm_map_rho g (b.equivFun v)
      refine Eq.trans (congrArg (standardRep σ).asModuleEquiv.symm ?_) h1
      exact (LinearMap.toMatrix_mulVec_repr b b
        (Algebra.lsmul K K N (MonoidAlgebra.of K G g)) v).symm
    exact .of_surjective (MonoidAlgebra.equivariantOfLinearOfComm f hf)
      (b.equivFun.trans (standardRep σ).asModuleEquiv.symm).surjective
  · change (LinearMap.toMatrix b b _).trace = _
    rw [← LinearMap.trace_eq_matrix_trace, SemisimpleTraces.trace_eq_of_det_eq hdet, hρ,
      LinearMap.trace_conj', ← Matrix.trace_toLin'_eq]

/-- **Semisimple representations and the points of the character variety** (Sikora,
Proposition 2.1): every homomorphism from the coordinate ring to the ground field is the evaluation
at a semisimple representation, and only at its conjugates among the semisimple ones. -/
theorem exists_isSemisimple_eq_eval [IsAlgClosed K] [CharZero K] [Group.FG G]
    (φ : characterRing K n G →ₐ[K] K) :
    ∃ ρ : G →* SL(n, K), (standardRep ρ).IsSemisimpleRepresentation ∧ (∀ f, φ f = f.1 ρ) ∧
      ∀ σ : G →* SL(n, K), (standardRep σ).IsSemisimpleRepresentation → (∀ f, φ f = f.1 σ) →
        ∃ A : SL(n, K), σ = conjugate A ρ := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_eq_eval φ
  obtain ⟨ρ, hρ, htr⟩ := exists_isSemisimple ρ₀
  have hφ : φ = (Pi.evalAlgHom K _ ρ).comp (characterRing K n G).val :=
    bijOn_character.injOn (Set.mem_univ _) (Set.mem_univ _)
      (funext fun g => (hρ₀ (traceFun K n g)).trans (htr g).symm)
  refine ⟨ρ, hρ, fun f => congrArg (fun ψ => ψ f) hφ, fun σ hσ h => exists_conjugate_eq hρ hσ
    fun g => ?_⟩
  exact (congrArg (fun ψ => ψ (traceFun K n g)) hφ).symm.trans (h (traceFun K n g))

end Checks.CharacterPoints

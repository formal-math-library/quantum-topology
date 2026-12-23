import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Incidence with a point of the Grassmannian

For a submodule of `A^ι` with projective quotient, the change of ring after which given vectors lie
in it, or after which it is stable under a given matrix, is decided by an ideal of `A`.

## Main results

* `Grassmannian.projective_quotient_extendSubmodule`
* `Grassmannian.exists_ideal_mem_extendSubmodule`
* `Grassmannian.exists_ideal_stable_extendSubmodule`
-/

open scoped Matrix

universe u v w

namespace Grassmannian

variable {A : Type u} [CommRing A] {ι : Type w} [Fintype ι] (N : Submodule A (ι → A))

/-- A submodule with projective quotient is, after every change of ring, the kernel of the
extension of one idempotent matrix. -/
theorem exists_matrix_forall_extendSubmodule_eq_ker [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ e : Matrix ι ι A, e * e = e ∧ ∀ (B : Type v) [CommRing B] [Algebra A B],
      extendSubmodule B N = LinearMap.ker (e.map (algebraMap A B)).mulVecLin := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  have hs' : ∀ v, N.mkQ (s (N.mkQ v)) = N.mkQ v := fun v => LinearMap.congr_fun hs (N.mkQ v)
  let e : Matrix ι ι A := LinearMap.toMatrix' (s ∘ₗ N.mkQ)
  have he : ∀ v, e *ᵥ v = s (N.mkQ v) := fun v => LinearMap.toMatrix'_mulVec _ _
  have hidem : e * e = e := Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec, he, he, hs']
  refine ⟨e, hidem, fun B _ _ => ?_⟩
  have hmap : ∀ v, e.map (algebraMap A B) *ᵥ vectorMap B v = vectorMap B (s (N.mkQ v)) := by
    intro v
    funext i
    rw [vectorMap_apply, ← he, RingHom.map_mulVec]
    rfl
  apply le_antisymm
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hmap,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 hv, map_zero, map_zero]
  · intro x hx
    have hsingle : ∀ i : ι, (Pi.single i 1 : ι → B) = vectorMap B (Pi.single i (1 : A)) := fun i =>
      funext fun j => by simp [Pi.single_apply, apply_ite (algebraMap A B)]
    have key : x = ∑ i, x i • vectorMap B (Pi.single i (1 : A) - s (N.mkQ (Pi.single i 1))) := by
      simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib, ← hmap, ← hsingle]
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
      rw [← pi_eq_sum_univ' x, show e.map (algebraMap A B) *ᵥ x = 0 from hx, sub_zero]
    rw [key]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (vectorMap_mem_extendSubmodule ?_)
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact (hs' _).symm

/-- A change of ring keeps a projective quotient. -/
theorem projective_quotient_extendSubmodule [Module.Projective A ((ι → A) ⧸ N)] (B : Type v)
    [CommRing B] [Algebra A B] : Module.Projective B ((ι → B) ⧸ extendSubmodule B N) := by
  obtain ⟨e, hidem, he⟩ := exists_matrix_forall_extendSubmodule_eq_ker.{u, v} N
  let e' := e.map (algebraMap A B)
  have hidem' : e' * e' = e' := by rw [← Matrix.map_mul, hidem]
  refine Module.Projective.of_split
    ((extendSubmodule B N).liftQ e'.mulVecLin (he B).le) (extendSubmodule B N).mkQ ?_
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  show (extendSubmodule B N).mkQ (e' *ᵥ x) = (extendSubmodule B N).mkQ x
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, he B,
    LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hidem',
    sub_self]

/-- **An ideal decides when given vectors lie in the submodule.** -/
theorem exists_ideal_mem_extendSubmodule [Module.Projective A ((ι → A) ⧸ N)]
    (S : Set (ι → A)) :
    ∃ I : Ideal A, ∀ (B : Type v) [CommRing B] [Algebra A B],
      (∀ v ∈ S, vectorMap B v ∈ extendSubmodule B N) ↔ I ≤ RingHom.ker (algebraMap A B) := by
  obtain ⟨e, -, he⟩ := exists_matrix_forall_extendSubmodule_eq_ker.{u, v} N
  refine ⟨Ideal.span {a | ∃ v ∈ S, ∃ i, a = (e *ᵥ v) i}, fun B _ _ => ?_⟩
  have hv : ∀ v : ι → A, e.map (algebraMap A B) *ᵥ vectorMap B v = vectorMap B (e *ᵥ v) :=
    fun v => funext fun i => (RingHom.map_mulVec (algebraMap A B) e v i).symm
  simp only [he B, LinearMap.mem_ker, Matrix.mulVecLin_apply, hv, funext_iff, vectorMap_apply,
    Pi.zero_apply, Ideal.span_le]
  constructor
  · rintro h _ ⟨v, hvS, i, rfl⟩
    exact RingHom.mem_ker.2 (h v hvS i)
  · intro h v hvS i
    exact RingHom.mem_ker.1 (h ⟨v, hvS, i, rfl⟩)

/-- **An ideal decides when the submodule is stable under given matrices.** -/
theorem exists_ideal_stable_extendSubmodule [Module.Projective A ((ι → A) ⧸ N)]
    (Φ : Set (Matrix ι ι A)) :
    ∃ I : Ideal A, ∀ (B : Type v) [CommRing B] [Algebra A B],
      (∀ φ ∈ Φ, ∀ x ∈ extendSubmodule B N, φ.map (algebraMap A B) *ᵥ x ∈ extendSubmodule B N) ↔
        I ≤ RingHom.ker (algebraMap A B) := by
  obtain ⟨I, hI⟩ := exists_ideal_mem_extendSubmodule.{u, v} N
    {w | ∃ φ ∈ Φ, ∃ v ∈ N, w = φ *ᵥ v}
  refine ⟨I, fun B _ _ => Iff.trans ?_ (hI B)⟩
  have hv : ∀ (φ : Matrix ι ι A) (v : ι → A),
      φ.map (algebraMap A B) *ᵥ vectorMap B v = vectorMap B (φ *ᵥ v) :=
    fun φ v => funext fun i => (RingHom.map_mulVec (algebraMap A B) φ v i).symm
  constructor
  · rintro h _ ⟨φ, hφ, v, hvN, rfl⟩
    rw [← hv]
    exact h φ hφ _ (vectorMap_mem_extendSubmodule hvN)
  · intro h φ hφ x hx
    have hle : extendSubmodule B N ≤
        (extendSubmodule B N).comap (φ.map (algebraMap A B)).mulVecLin := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨v, hvN, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hv]
      exact h _ ⟨φ, hφ, v, hvN, rfl⟩
    exact hle hx

end Grassmannian

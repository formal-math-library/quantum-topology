import Canon.Analysis.CStarAlgebra.MinTensor
import Canon.Analysis.CStarAlgebra.Universal
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Universal C*-algebras of unitary matrices

Relations that make a matrix of generators unitary are bounded, as the entries of a unitary
matrix over a C*-algebra have norm at most one.  A product `(u ⊗ 1) (1 ⊗ u)` of the two legs of a
unitary matrix is again unitary, which is how comultiplications of matrix quantum groups arise.
-/

noncomputable section

open scoped ComplexOrder

universe u v

namespace Matrix

variable {X : Type u} {n : ℕ}

/-- The relations that make a matrix of `*`-polynomials unitary. -/
def unitaryRelations (U : Matrix (Fin n) (Fin n) (FreeStarAlgebra X)) : Set (FreeStarAlgebra X) :=
  (Set.range fun p : Fin n × Fin n => (star U * U - 1) p.1 p.2) ∪
    Set.range fun p : Fin n × Fin n => (U * star U - 1) p.1 p.2

variable {B : Type v} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

omit [StarModule ℂ B] in
theorem star_map_starHom (φ : FreeStarAlgebra X →⋆ₐ[ℂ] B)
    (U : Matrix (Fin n) (Fin n) (FreeStarAlgebra X)) : (star U).map φ = star (U.map φ) :=
  Matrix.ext fun _ _ => map_star φ _

omit [StarModule ℂ B] in
/-- A `*`-homomorphism kills the unitary relations exactly when it makes the matrix unitary. -/
theorem forall_unitaryRelations_iff (φ : FreeStarAlgebra X →⋆ₐ[ℂ] B)
    (U : Matrix (Fin n) (Fin n) (FreeStarAlgebra X)) :
    (∀ r ∈ unitaryRelations U, φ r = 0) ↔ U.map φ ∈ unitary (Matrix (Fin n) (Fin n) B) := by
  have h : ∀ V W : Matrix (Fin n) (Fin n) (FreeStarAlgebra X),
      (∀ r ∈ Set.range fun p : Fin n × Fin n => (V * W - 1) p.1 p.2, φ r = 0) ↔
        V.map φ * W.map φ = 1 := by
    intro V W
    rw [← Matrix.map_mul, Set.forall_mem_range, ← Matrix.ext_iff, Prod.forall]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [Matrix.sub_apply, map_sub, sub_eq_zero, Matrix.map_apply, Matrix.one_apply,
      Matrix.one_apply, apply_ite φ, map_one, map_zero]
  rw [unitaryRelations, Unitary.mem_iff, ← star_map_starHom, ← h, ← h]
  simp only [Set.mem_union]
  exact ⟨fun H => ⟨fun r hr => H r (.inl hr), fun r hr => H r (.inr hr)⟩,
    fun H r hr => hr.elim (H.1 r) (H.2 r)⟩

/-- The entries of a unitary matrix over a C*-algebra have norm at most one. -/
theorem norm_entry_le_one {A : Type v} [CStarAlgebra A] {u : Matrix (Fin n) (Fin n) A}
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A)) (i j : Fin n) : ‖u i j‖ ≤ 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h := congrFun (congrFun (Unitary.mem_iff.1 hu).1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.star_apply] at h
  have hle : star (u i j) * u i j ≤ 1 :=
    (Finset.single_le_sum (fun k _ => star_mul_self_nonneg (u k j)) (Finset.mem_univ i)).trans h.le
  have := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg (u i j))).2 hle
  rw [CStarRing.norm_star_mul_self, ← sq] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

/-- Relations that make a matrix of `*`-polynomials unitary are bounded when every generator is
one of its entries. -/
theorem isBoundedRelations_of_unitary {R : Set (FreeStarAlgebra X)}
    (U : Matrix (Fin n) (Fin n) (FreeStarAlgebra X)) (hR : unitaryRelations U ⊆ R)
    (hU : ∀ x, ∃ i j, U i j = FreeStarAlgebra.gen x) : CStarSeminorm.IsBoundedRelations R :=
  CStarSeminorm.isBoundedRelations_of_gen (fun _ => 1) fun p x => by
    obtain ⟨i, j, hij⟩ := hU x
    have hu := (forall_unitaryRelations_iff p.1.toCompletion U).1 fun r hr =>
      norm_eq_zero.1 ((p.1.norm_toCompletion r).trans (p.2 r (hR hr)))
    rw [← p.1.norm_toCompletion, ← hij]
    exact norm_entry_le_one hu i j

section Legs

variable {A : Type v} [CStarAlgebra A]

/-- The product `(u ⊗ 1) (1 ⊗ u)` of the legs of a matrix, with entries `∑ k, u_ik ⊗ u_kj`. -/
def legProduct (u : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) (CStarMinTensor A A) :=
  u.map (CStarMinTensor.inl A A) * u.map (CStarMinTensor.inr A A)

theorem legProduct_apply (u : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    legProduct u i j = ∑ k, CStarMinTensor.tmul (u i k) (u k j) := by
  simp [legProduct, Matrix.mul_apply, CStarMinTensor.inl_mul_inr]

theorem map_mem_unitary {A' : Type*} [Ring A'] [Algebra ℂ A'] [StarRing A']
    (φ : A →⋆ₐ[ℂ] A') {u : Matrix (Fin n) (Fin n) A}
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A)) :
    u.map φ ∈ unitary (Matrix (Fin n) (Fin n) A') := by
  have hs : (star u).map φ = star (u.map φ) := Matrix.ext fun _ _ => map_star φ _
  have h1 : (1 : Matrix (Fin n) (Fin n) A).map φ = 1 :=
    Matrix.map_one φ (map_zero φ) (map_one φ)
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [← hs, ← Matrix.map_mul, (Unitary.mem_iff.1 hu).1, h1]
  · rw [← hs, ← Matrix.map_mul, (Unitary.mem_iff.1 hu).2, h1]

theorem legProduct_mem_unitary {u : Matrix (Fin n) (Fin n) A}
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A)) :
    legProduct u ∈ unitary (Matrix (Fin n) (Fin n) (CStarMinTensor A A)) :=
  mul_mem (map_mem_unitary _ hu) (map_mem_unitary _ hu)

/-- The entrywise adjoint of a product of legs is the product of the entrywise adjoints. -/
theorem map_star_legProduct (u : Matrix (Fin n) (Fin n) A) :
    (legProduct u).map star = legProduct (u.map star) := by
  ext i j
  simp only [legProduct_apply, Matrix.map_apply, star_sum, CStarMinTensor.star_tmul]

end Legs

end Matrix

namespace UniversalCStarAlgebra

variable {X : Type u} {R : Set (FreeStarAlgebra X)} (hR : CStarSeminorm.IsBoundedRelations R)

/-- The generators of a universal C*-algebra generate a dense `*`-subalgebra. -/
theorem dense_of_gen_mem (S : StarSubalgebra ℂ (UniversalCStarAlgebra hR))
    (h : ∀ x, gen hR x ∈ S) : Dense (S : Set (UniversalCStarAlgebra hR)) := by
  refine (denseRange_mk hR).mono ?_
  rintro _ ⟨a, rfl⟩
  induction a using FreeStarAlgebra.induction with
  | word w =>
    induction w using FreeMonoid.inductionOn with
    | one => rw [map_one, map_one]; exact one_mem S
    | of g =>
      obtain ⟨x, i⟩ := g
      fin_cases i
      · exact h x
      · change mk hR (FreeStarAlgebra.word (.of (x, 1))) ∈ S
        rw [← FreeStarAlgebra.star_gen, map_star]
        exact star_mem (h x)
    | mul v w hv hw => rw [map_mul, map_mul]; exact mul_mem hv hw
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a ha => rw [map_smul]; exact SMulMemClass.smul_mem c ha

/-- A universal C*-algebra with a one-dimensional representation is not zero. -/
theorem nontrivial_of_char (b : X → ℂ) (hb : ∀ r ∈ R, FreeStarAlgebra.eval b r = 0) :
    Nontrivial (UniversalCStarAlgebra hR) :=
  nontrivial_of_ne 1 0 fun h => by simpa using congrArg (lift hR b hb) h

end UniversalCStarAlgebra

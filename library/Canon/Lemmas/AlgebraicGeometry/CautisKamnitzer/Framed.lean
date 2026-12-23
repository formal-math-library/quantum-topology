/-
Submodules of free modules framed by a family of coordinates.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Framed submodules

A submodule `L` of `A^ι` is framed by `s : κ → ι` when it is the column space of a matrix whose
rows at `s` form the identity matrix.  These submodules form the standard affine charts of a
Grassmannian.
-/

open Matrix

namespace Submodule

variable {A : Type*} [CommRing A] {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `M` is the matrix of the submodule `L` in the frame `s`: the columns of `M` span `L` and its
rows at `s` form the identity matrix. -/
def IsFrameMatrix (L : Submodule A (ι → A)) (s : κ → ι) (M : Matrix ι κ A) : Prop :=
  M.submatrix s id = 1 ∧ L = LinearMap.range M.mulVecLin

/-- The submodule `L` is framed by `s`. -/
def IsFramed (L : Submodule A (ι → A)) (s : κ → ι) : Prop :=
  ∃ M, L.IsFrameMatrix s M

variable {L : Submodule A (ι → A)} {s t : κ → ι} {M M' : Matrix ι κ A}

theorem IsFrameMatrix.mulVec_comp (h : L.IsFrameMatrix s M) (a : κ → A) :
    (M *ᵥ a) ∘ s = a := by
  have : (M *ᵥ a) ∘ s = M.submatrix s id *ᵥ a := rfl
  rw [this, h.1, one_mulVec]

theorem IsFrameMatrix.mem_iff (h : L.IsFrameMatrix s M) {v : ι → A} :
    v ∈ L ↔ M *ᵥ (v ∘ s) = v := by
  constructor
  · intro hv
    rw [h.2] at hv
    obtain ⟨a, rfl⟩ := hv
    simp only [mulVecLin_apply, h.mulVec_comp]
  · intro hv
    rw [h.2]
    exact ⟨v ∘ s, hv⟩

theorem IsFrameMatrix.mulVec_mem (h : L.IsFrameMatrix s M) (a : κ → A) : M *ᵥ a ∈ L := by
  rw [h.2]
  exact ⟨a, rfl⟩

theorem IsFrameMatrix.col_mem (h : L.IsFrameMatrix s M) (b : κ) : (fun c => M c b) ∈ L := by
  convert h.mulVec_mem (Pi.single b 1) using 1
  simp [mulVec_single, col_def, Matrix.transpose]
  rfl

theorem IsFrameMatrix.eq_zero_of_comp (h : L.IsFrameMatrix s M) {v : ι → A} (hv : v ∈ L)
    (h0 : v ∘ s = 0) : v = 0 := by
  rw [← h.mem_iff.1 hv, h0, mulVec_zero]

theorem IsFrameMatrix.eq_mul_submatrix (h : L.IsFrameMatrix s M) {μ : Type*} [Fintype μ]
    [DecidableEq μ] {K : Matrix ι μ A} (hK : ∀ b, (fun c => K c b) ∈ L) :
    M * K.submatrix s id = K := by
  ext c b
  exact congrFun (h.mem_iff.1 (hK b)) c

theorem IsFrameMatrix.unique (h : L.IsFrameMatrix s M) (h' : L.IsFrameMatrix s M') : M = M' := by
  have := h.eq_mul_submatrix h'.col_mem
  rwa [h'.1, Matrix.mul_one] at this

theorem IsFrameMatrix.isUnit_det (h : L.IsFrameMatrix s M) (h' : L.IsFrameMatrix t M') :
    IsUnit (M.submatrix t id).det := by
  have h1 := congrArg (fun K : Matrix ι κ A => K.submatrix s id) (h'.eq_mul_submatrix h.col_mem)
  simp only [Matrix.submatrix_mul _ _ s id id Function.bijective_id, submatrix_id_id] at h1
  rw [h.1] at h1
  exact (isUnit_det_of_left_inverse h1)

/-- Change of frame. -/
theorem IsFrameMatrix.change (h : L.IsFrameMatrix s M) (ht : IsUnit (M.submatrix t id).det) :
    L.IsFrameMatrix t (M * (M.submatrix t id)⁻¹) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.submatrix_mul _ _ t id id Function.bijective_id, submatrix_id_id,
      mul_nonsing_inv _ ht]
  · rw [h.2, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
    rw [LinearMap.range_eq_top]
    intro a
    refine ⟨M.submatrix t id *ᵥ a, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ ht, one_mulVec]

theorem IsFrameMatrix.isFramed_iff (h : L.IsFrameMatrix s M) :
    L.IsFramed t ↔ IsUnit (M.submatrix t id).det :=
  ⟨fun ⟨_, h'⟩ => h.isUnit_det h', fun ht => ⟨_, h.change ht⟩⟩

/-- The entries of the matrix are minors. -/
theorem IsFrameMatrix.det_update [DecidableEq ι] (h : L.IsFrameMatrix s M) (r : κ) (c : ι) :
    (M.submatrix (Function.update s r c) id).det = M c r := by
  have hm : M.submatrix (Function.update s r c) id = (1 : Matrix κ κ A).updateRow r (M c) := by
    ext a b
    by_cases ha : a = r
    · subst ha; simp [updateRow_self]
    · rw [updateRow_ne ha, ← h.1]
      simp [Function.update_of_ne ha]
  rw [hm, ← cramer_transpose_apply, transpose_one, cramer_one]
  rfl

/-- The frame is injective. -/
theorem IsFrameMatrix.injective [Nontrivial A] (h : L.IsFrameMatrix s M) :
    Function.Injective s := by
  intro a b hab
  by_contra hne
  have h1 : (M.submatrix s id) a a = (M.submatrix s id) b a := by simp [hab]
  rw [h.1] at h1
  simp [one_apply, Ne.symm hne] at h1

/-- The projection onto the coordinates outside the frame along `L`. -/
def frameProj [Fintype ι] [DecidableEq ι] (M : Matrix ι κ A) (s : κ → ι) :
    (ι → A) →ₗ[A] ({c : ι // ∀ a, s a ≠ c} → A) :=
  LinearMap.funLeft A A Subtype.val ∘ₗ
    (LinearMap.id - M.mulVecLin ∘ₗ LinearMap.funLeft A A s)

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq κ] in
theorem frameProj_apply (v : ι → A) (c : {c : ι // ∀ a, s a ≠ c}) :
    frameProj M s v c = v c - (M *ᵥ (v ∘ s)) c := rfl

theorem IsFrameMatrix.ker_frameProj (h : L.IsFrameMatrix s M) :
    LinearMap.ker (frameProj M s) = L := by
  ext v
  rw [LinearMap.mem_ker, h.mem_iff]
  constructor
  · intro hv
    funext c
    by_cases hc : ∀ a, s a ≠ c
    · have := congrFun hv ⟨c, hc⟩
      rw [frameProj_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    · push Not at hc
      obtain ⟨a, rfl⟩ := hc
      exact congrFun (h.mulVec_comp (v ∘ s)) a
  · intro hv
    funext c
    rw [frameProj_apply, hv, sub_self, Pi.zero_apply]

omit [DecidableEq κ] in
theorem frameProj_surjective : Function.Surjective (frameProj M s) := by
  intro w
  refine ⟨fun c => if hc : ∀ a, s a ≠ c then w ⟨c, hc⟩ else 0, ?_⟩
  funext c
  have h0 : ((fun c => if hc : ∀ a, s a ≠ c then w ⟨c, hc⟩ else 0) ∘ s : κ → A) = 0 := by
    funext a
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [dif_neg]
    exact fun hc => hc a rfl
  rw [frameProj_apply, h0, mulVec_zero, Pi.zero_apply, sub_zero, dif_pos c.2]

/-- The quotient by a framed submodule is free on the coordinates outside the frame. -/
noncomputable def IsFrameMatrix.quotientEquiv (h : L.IsFrameMatrix s M) :
    ((ι → A) ⧸ L) ≃ₗ[A] ({c : ι // ∀ a, s a ≠ c} → A) :=
  (Submodule.quotEquivOfEq _ _ h.ker_frameProj).symm ≪≫ₗ
    (frameProj M s).quotKerEquivOfSurjective frameProj_surjective

theorem IsFramed.finite_quotient (h : L.IsFramed s) : Module.Finite A ((ι → A) ⧸ L) :=
  let ⟨_, h⟩ := h; Module.Finite.equiv h.quotientEquiv.symm

theorem IsFramed.projective_quotient (h : L.IsFramed s) : Module.Projective A ((ι → A) ⧸ L) :=
  let ⟨_, h⟩ := h; Module.Projective.of_equiv h.quotientEquiv.symm

theorem IsFramed.rankAtStalk_quotient (h : L.IsFramed s) (q : PrimeSpectrum A) :
    Module.rankAtStalk ((ι → A) ⧸ L) q + Fintype.card κ = Fintype.card ι := by
  obtain ⟨M, h⟩ := h
  have : Nontrivial A := ⟨⟨0, 1, fun he => q.2.ne_top <| by
    rw [Ideal.eq_top_iff_one, ← he]; exact zero_mem _⟩⟩
  rw [Module.rankAtStalk_eq_of_equiv h.quotientEquiv, Module.rankAtStalk_eq_finrank_of_free]
  simp only [Pi.natCast_apply, Nat.cast_id, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card {c : ι // ∀ a, s a ≠ c} =
      Fintype.card ι - Fintype.card (Set.range s) := by
    rw [← Fintype.card_subtype_compl]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp [Set.mem_range])
  rw [hcard, Set.card_range_of_injective h.injective]
  have := Fintype.card_le_of_injective s h.injective
  omega

end Submodule

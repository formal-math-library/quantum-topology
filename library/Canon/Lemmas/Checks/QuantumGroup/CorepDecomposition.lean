import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepFrames
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepIso

/-!
# Corepresentations are direct sums of irreducible ones

A nonzero unitary corepresentation is irreducible exactly if its intertwiners with itself are the
line spanned by the identity.  Every finite-dimensional unitary corepresentation is isomorphic to a
direct sum of irreducible ones: a Hermitian intertwiner that is not a scalar has an eigenspace
which splits off.
-/

noncomputable section

namespace Checks.CorepDecomposition

open Matrix CategoryTheory FreeOrth

universe u

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- A nonzero corepresentation is irreducible exactly if the identity spans its intertwiners with
itself. -/
theorem isIrreducible_iff_intertwiners_eq_span (V : UnitaryCorep G) :
    V.IsIrreducible ↔ V.dim ≠ 0 ∧ UnitaryCorep.intertwiners V V = Submodule.span ℂ {1} := by
  refine and_congr_right fun _ => ⟨fun h => le_antisymm (fun T hT => ?_) ?_, fun h f => ?_⟩
  · obtain ⟨c, hc⟩ := h ⟨T, hT⟩
    exact Submodule.mem_span_singleton.2 ⟨c, (congrArg Subtype.val hc).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (UnitaryCorep.one_mem_intertwiners V)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ▸ f.2 : f.1 ∈ Submodule.span ℂ {1})
    exact ⟨c, Subtype.ext hc.symm⟩

/-- Some Hermitian intertwiner of a nonzero reducible corepresentation has two eigenvalues. -/
theorem exists_isHermitian (V : UnitaryCorep G) (h0 : V.dim ≠ 0) (h : ¬ V.IsIrreducible) :
    ∃ (T : Matrix (Fin V.dim) (Fin V.dim) ℂ) (hT : T.IsHermitian), T ∈ intertwiners V.mat V.mat ∧
      ∃ i j, hT.eigenvalues i ≠ hT.eigenvalues j := by
  by_contra! hc
  have hs : ∀ T : Matrix (Fin V.dim) (Fin V.dim) ℂ, T.IsHermitian →
      T ∈ intertwiners V.mat V.mat → ∃ a : ℂ, T = a • 1 := fun T hT hm => by
    refine ⟨(hT.eigenvalues ⟨0, Nat.pos_of_ne_zero h0⟩ : ℂ), ?_⟩
    have hd : diagonal (RCLike.ofReal ∘ hT.eigenvalues : Fin V.dim → ℂ) =
        (hT.eigenvalues ⟨0, Nat.pos_of_ne_zero h0⟩ : ℂ) • 1 := by
      rw [← diagonal_one, ← diagonal_smul]
      congr 1
      funext i
      simp [hc T hT hm i ⟨0, Nat.pos_of_ne_zero h0⟩]
    conv_lhs => rw [hT.spectral_theorem, hd, map_smul, map_one]
  refine h ⟨h0, fun f => ?_⟩
  have hf : f.1 ∈ intertwiners V.mat V.mat := f.2
  have hf' := conjTranspose_mem_intertwiners V.mat_mem_unitary V.mat_mem_unitary hf
  obtain ⟨a, ha⟩ := hs (f.1 + f.1ᴴ) (isHermitian_add_transpose_self f.1) (add_mem hf hf')
  obtain ⟨b, hb⟩ := hs (Complex.I • (f.1 - f.1ᴴ)) (by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      ← neg_sub f.1, smul_neg, ← neg_smul]
    simp) (Submodule.smul_mem _ _ (sub_mem hf hf'))
  refine ⟨(a - Complex.I * b) / 2, Subtype.ext ?_⟩
  change f.1 = _ • (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ)
  have h1 : (2 : ℂ) • f.1 = (f.1 + f.1ᴴ) - Complex.I • (Complex.I • (f.1 - f.1ᴴ)) := by
    rw [smul_smul, Complex.I_mul_I]
    module
  rw [ha, hb] at h1
  rw [← inv_smul_smul₀ (two_ne_zero (α := ℂ)) f.1, h1]
  module

/-- The eigenvectors of a Hermitian intertwiner with eigenvalues in a set span a
subcorepresentation. -/
theorem exists_frame (V : UnitaryCorep G) {T : Matrix (Fin V.dim) (Fin V.dim) ℂ}
    (hT : T.IsHermitian) (hm : T ∈ intertwiners V.mat V.mat) (s : Set ℝ) [DecidablePred (· ∈ s)] :
    ∃ (W : UnitaryCorep G) (S : Matrix (Fin V.dim) (Fin W.dim) ℂ),
      W.dim = Fintype.card {k // hT.eigenvalues k ∈ s} ∧ S ∈ intertwiners W.mat V.mat ∧
      Sᴴ * S = 1 ∧
      S * Sᴴ = Unitary.conjStarAlgAut ℂ _ hT.eigenvectorUnitary
        (diagonal fun k => if hT.eigenvalues k ∈ s then 1 else 0) := by
  set U : Matrix (Fin V.dim) (Fin V.dim) ℂ := hT.eigenvectorUnitary.1
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
  let e := (Fintype.equivFin {k // hT.eigenvalues k ∈ s}).symm
  let S : Matrix (Fin V.dim) (Fin (Fintype.card {k // hT.eigenvalues k ∈ s})) ℂ :=
    U.submatrix id fun k => (e k).1
  have h1 : Sᴴ * S = 1 := by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, hU]
    exact submatrix_one _ (Subtype.val_injective.comp e.injective)
  have h2 : S * Sᴴ = Unitary.conjStarAlgAut ℂ _ hT.eigenvectorUnitary
      (diagonal fun k => if hT.eigenvalues k ∈ s then 1 else 0) := by
    ext i j
    rw [Unitary.conjStarAlgAut_apply, mul_apply, mul_apply]
    simp only [S, submatrix_apply, conjTranspose_apply, mul_diagonal, id]
    rw [Equiv.sum_comp e fun k => U i k.1 * star (U j k.1), ← Finset.sum_subtype
      (Finset.univ.filter fun k => hT.eigenvalues k ∈ s) (by simp) fun k => U i k * star (U j k),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [mul_one, star_apply]
    · rw [mul_zero, zero_mul]
  have hP : S * Sᴴ ∈ intertwiners V.mat V.mat := h2 ▸ adjoin_le_intertwiners hm
    (conjDiagonal_mem_adjoin hT fun x => if x ∈ s then 1 else 0)
  obtain ⟨hW, hS⟩ := (IsCorepMat.of_comul V.mat_mem_unitary V.comul_mat).compress h1 hP
  exact ⟨hW.toUnitaryCorep, S, rfl, hS, h1, h2⟩

/-- The composite of two isometries is an isometry. -/
theorem conjTranspose_mul_mul_eq_one {a b c : ℕ} {S : Matrix (Fin a) (Fin b) ℂ}
    {R : Matrix (Fin b) (Fin c) ℂ} (hS : Sᴴ * S = 1) (hR : Rᴴ * R = 1) :
    (S * R)ᴴ * (S * R) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS, Matrix.one_mul, hR]

/-- A cover of the source of a matrix `S` gives one of `S Sᴴ`. -/
theorem sum_mul_conjTranspose {a b : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ}
    (S : Matrix (Fin a) (Fin b) ℂ) (R : ∀ i, Matrix (Fin b) (Fin (d i)) ℂ)
    (hR : ∑ i, R i * (R i)ᴴ = 1) : ∑ i, S * R i * (S * R i)ᴴ = S * Sᴴ := by
  calc ∑ i, S * R i * (S * R i)ᴴ = S * (∑ i, R i * (R i)ᴴ) * Sᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = S * Sᴴ := by rw [hR, Matrix.mul_one]

/-- Isometric intertwiners from irreducible corepresentations cover a finite-dimensional unitary
corepresentation. -/
theorem exists_irreducible_frames (V : UnitaryCorep G) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Σ W : UnitaryCorep G, Matrix (Fin V.dim) (Fin W.dim) ℂ),
      (∀ i, (P i).1.IsIrreducible ∧ (P i).2 ∈ intertwiners (P i).1.mat V.mat ∧
        (P i).2ᴴ * (P i).2 = 1) ∧ ∑ i, (P i).2 * (P i).2ᴴ = 1 := by
  by_cases h0 : V.dim = 0
  · have : IsEmpty (Fin V.dim) := h0 ▸ inferInstance
    exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, Subsingleton.elim _ _⟩
  by_cases h : V.IsIrreducible
  · refine ⟨Unit, inferInstance, fun _ => ⟨V, 1⟩, fun _ => ⟨h, one_mem_intertwiners _, ?_⟩,
      ?_⟩ <;> simp
  obtain ⟨T, hT, hm, i, j, hij⟩ := exists_isHermitian V h0 h
  classical
  obtain ⟨W₁, S₁, d₁, m₁, h₁, p₁⟩ := exists_frame V hT hm {hT.eigenvalues i}
  obtain ⟨W₂, S₂, d₂, m₂, h₂, p₂⟩ := exists_frame V hT hm {hT.eigenvalues i}ᶜ
  have l₁ : W₁.dim < V.dim := by
    rw [d₁]
    exact (Fintype.card_subtype_lt (x := j) hij.symm).trans_eq (Fintype.card_fin _)
  have l₂ : W₂.dim < V.dim := by
    rw [d₂]
    exact (Fintype.card_subtype_lt (x := i) (by simp)).trans_eq (Fintype.card_fin _)
  have hp : S₁ * S₁ᴴ + S₂ * S₂ᴴ = 1 := by
    rw [p₁, p₂, ← map_add, diagonal_add, ← map_one (Unitary.conjStarAlgAut ℂ
      (Matrix (Fin V.dim) (Fin V.dim) ℂ) hT.eigenvectorUnitary), ← diagonal_one]
    congr 2
    funext k
    by_cases hk : hT.eigenvalues k = hT.eigenvalues i <;> simp [hk]
  obtain ⟨ι₁, _, P₁, hP₁, s₁⟩ := exists_irreducible_frames W₁
  obtain ⟨ι₂, _, P₂, hP₂, s₂⟩ := exists_irreducible_frames W₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim (fun a => ⟨(P₁ a).1, S₁ * (P₁ a).2⟩)
    fun a => ⟨(P₂ a).1, S₂ * (P₂ a).2⟩, ?_, ?_⟩
  · exact Sum.rec
      (fun a => ⟨(hP₁ a).1, mul_mem_intertwiners m₁ (hP₁ a).2.1,
        conjTranspose_mul_mul_eq_one h₁ (hP₁ a).2.2⟩)
      fun a => ⟨(hP₂ a).1, mul_mem_intertwiners m₂ (hP₂ a).2.1,
        conjTranspose_mul_mul_eq_one h₂ (hP₂ a).2.2⟩
  · rw [Fintype.sum_sum_type, ← hp]
    exact congrArg₂ _ (sum_mul_conjTranspose S₁ _ s₁) (sum_mul_conjTranspose S₂ _ s₂)
termination_by V.dim

/-- Every finite-dimensional unitary corepresentation is isomorphic to a direct sum of irreducible
ones. -/
theorem exists_iso_directSum (V : UnitaryCorep G) :
    ∃ (N : ℕ) (W : Fin N → UnitaryCorep G), (∀ i, (W i).IsIrreducible) ∧
      Nonempty (UnitaryCorep.directSum W ≅ V) := by
  obtain ⟨ι, _, P, hP, hs⟩ := exists_irreducible_frames V
  let e := (Fintype.equivFin ι).symm
  let W : Fin (Fintype.card ι) → UnitaryCorep G := fun i => (P (e i)).1
  refine ⟨Fintype.card ι, W, fun i => (hP _).1, ?_⟩
  let U : Matrix (Fin V.dim) (Σ i, Fin (W i).dim) ℂ := fun a p => (P (e p.1)).2 a p.2
  have h1 : U * Uᴴ = 1 := by
    rw [← hs, ← Equiv.sum_comp e]
    ext a b
    rw [mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
    rfl
  have hd : ∑ i, (W i).dim = V.dim := by
    have h := congrArg Matrix.trace hs
    simp only [trace_sum, trace_mul_comm _ ((P _).2ᴴ), (hP _).2.2, trace_one, Fintype.card_fin]
      at h
    rw [← Equiv.sum_comp e] at h
    exact_mod_cast h
  have h2 : Uᴴ * U = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp [hd])).1 h1
  have hU : U ∈ intertwiners (blockDiagonal' fun i => (W i).mat) V.mat := by
    rw [mem_intertwiners]
    ext a ⟨j, l⟩
    have h := congrFun (congrFun (mem_intertwiners.1 (hP (e j)).2.1) a) l
    rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp only [blockDiagonal'_apply_eq]
      exact h
    · intro i _ hij
      simp [blockDiagonal'_apply_ne _ _ _ hij]
    · simp
  let f := (finSigmaFinEquiv (n := fun i => (W i).dim)).symm
  have hU' := submatrix_mem_intertwiners f (Equiv.refl _) hU
  have h1' : U.submatrix id f * (U.submatrix id f)ᴴ = 1 := by
    rw [conjTranspose_submatrix]
    exact submatrix_mul_submatrix_eq_one (Equiv.refl _) f h1
  have h2' : (U.submatrix id f)ᴴ * U.submatrix id f = 1 := by
    rw [conjTranspose_submatrix]
    exact submatrix_mul_submatrix_eq_one f (Equiv.refl _) h2
  exact ⟨isoOfUnitary (V := UnitaryCorep.directSum W) (W := V) _ hU' h2' h1'⟩

end Checks.CorepDecomposition

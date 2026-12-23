/-
Tests for stabilizations of a symmetry type, for the stable symmetry group and for the stable
homomorphism to the stable orthogonal group.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs.Sanity
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization
import Canon.Lemmas.SymmetryType.StableGroup
import Canon.Lemmas.SymmetryType.StableOrthogonal
import Canon.Lemmas.SymmetryType.Tower

/-!
# Tests for stabilizations of a symmetry type and for the stable symmetry group

The block embedding `A ↦ diag(1, A)` in small sizes, its determinant, its image.  The towers
`O(n) ⊂ O(n + 1) ⊂ ⋯` and `SO(n) ⊂ SO(n + 1) ⊂ ⋯` are stabilizations.  In every stabilization the
homomorphisms `i_m` are closed embeddings, the image of `i_m` is the preimage of the stabilizer of
the first basis vector, the kernels of the `ρ_m` correspond, determinants are preserved, and the
quotient of `H_{m+1}` by `H_m` is the sphere of dimension `m` for `m ≥ 1`.  The constant tower has
commuting pullback squares and is no stabilization.

The tests of the second part are about:

* the stable orthogonal group `O`: the groups `O(m)` embed in it and exhaust it, `A` and
  `diag(1, A)` have the same class, two classes are equal when the matrices agree in a larger
  group, the universal property, the determinant, an element of order two, the isomorphism with
  the stable orthogonal group `StableOrthogonalGroup` formed along `A ↦ diag(A, 1)`, the
  colimit topology, for which the determinant is continuous and `O` is a topological group;
* the stable symmetry group `H` of a stabilization: the groups `H_m` embed in it and exhaust it,
  `h` and `i_m(h)` have the same class, the universal property, the colimit topology, for which
  `H` is a topological group, the colimit of the topological groups `H_m`;
* the stable homomorphism `ρ : H → O`: its values, its continuity, its kernel and its image;
* the stabilizations of `O(n)` and `SO(n)`: the stable symmetry groups are `O`, as a space too,
  and `SO`.
-/

namespace SymmetryType.StabilizationSanity

open Matrix

/-! ### The block embedding -/

/-- For a matrix of size `1`, `diag(1, a)` has the new coordinate first. -/
theorem succDiag_fin_one (a : ℝ) : succDiag !![a] = !![1, 0; 0, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [succDiag]

/-- For a matrix of size `2`, the block `A` is the lower right block of `diag(1, A)`. -/
theorem succDiag_fin_two (a b c d : ℝ) :
    succDiag !![a, b; c, d] = !![1, 0, 0; 0, a, b; 0, c, d] := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [succDiag_zero_succ]
      fin_cases j <;> rfl
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [succDiag_succ_zero]
      fin_cases i <;> rfl
    | succ j =>
      rw [succDiag_succ_succ]
      fin_cases i <;> fin_cases j <;> rfl

/-- The matrix `diag(1, A)` fixes the first basis vector. -/
theorem succDiag_mulVec_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    succDiag A *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  ext i
  rw [mulVec_single_one, col_apply]
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_ne_zero]

/-- The determinant of `diag(1, A)` is the determinant of `A`. -/
theorem det_succDiag' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (succDiag A).det = A.det :=
  det_succDiag A

/-- The block embedding `O(n) → O(n + 1)` is injective and continuous. -/
theorem succEmbedding_injective_and_continuous (n : ℕ) :
    Function.Injective (orthogonalGroup.succEmbedding n) ∧
      Continuous (orthogonalGroup.succEmbedding n) :=
  ⟨orthogonalGroup.succEmbedding_injective n, orthogonalGroup.continuous_succEmbedding n⟩

/-- The image of the block embedding is the stabilizer of the first basis vector. -/
theorem mem_range_succEmbedding_iff' {n : ℕ} (g : orthogonalGroup (Fin (n + 1)) ℝ) :
    g ∈ Set.range (orthogonalGroup.succEmbedding n) ↔
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [orthogonalGroup.mem_range_succEmbedding_iff]
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := orthogonalGroup.mem_range_succEmbedding_iff.2 h
    exact succDiag_mulVec_single _
  · intro h
    have h0 := congrFun h 0
    rwa [mulVec_single_one, col_apply, Pi.single_eq_same] at h0

/-- The block embedding is not surjective: the matrix `-1` is not in its image. -/
theorem not_surjective_succEmbedding (n : ℕ) :
    ¬Function.Surjective (orthogonalGroup.succEmbedding n) := by
  intro h
  have hA : (-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ orthogonalGroup (Fin (n + 1)) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp
  have h1 := orthogonalGroup.mem_range_succEmbedding_iff.1 (h ⟨-1, hA⟩)
  simp at h1
  norm_num at h1

/-- From size `1` on there are orthogonal matrices of determinant `-1`. -/
theorem exists_orthogonalGroup_det_eq_neg_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : orthogonalGroup (Fin m) ℝ, (A : Matrix (Fin m) (Fin m) ℝ).det = -1 := by
  refine ⟨⟨diagonal (Function.update (fun _ => 1) ⟨0, hm⟩ (-1)), ?_⟩, ?_⟩
  · rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = ⟨0, hm⟩
    · rw [h]; simp
    · simp [Function.update_of_ne h]
  · rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp

/-! ### The stabilizations of `O(n)` and `SO(n)` -/

/-- The symmetry type `O(n)` has a stabilization, with the groups `O(n + k)`, the identity
homomorphisms and the block embeddings. -/
theorem exists_stabilization_full (n : ℕ) :
    ∃ T : (SymmetryType.full n).Stabilization,
      (∀ k, T.group k = orthogonalGroup (Fin (n + k)) ℝ) ∧
        ∀ k (A : T.group k),
          (T.ρ (k + 1) (T.incl k A) : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) =
            succDiag (T.ρ k A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) :=
  ⟨Stabilization.full n, fun _ => rfl, fun _ _ => rfl⟩

/-- The symmetry type `SO(n)` has a stabilization, with the groups `SO(n + k)`. -/
theorem exists_stabilization_special (n : ℕ) :
    ∃ T : (SymmetryType.special n).Stabilization,
      ∀ k, T.group k = specialOrthogonalGroup (Fin (n + k)) ℝ :=
  ⟨Stabilization.special n, fun _ => rfl⟩

/-- In the stabilization of `SO(n)` every `ρ_m` takes its values in the matrices of
determinant `1`. -/
theorem det_ρ_special (n k : ℕ) (A : (Stabilization.special n).group k) :
    ((Stabilization.special n).ρ k A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1 :=
  (mem_specialOrthogonalGroup_iff.1 A.2).2

/-- In the stabilization of `O(n)` every `ρ_m` is surjective. -/
theorem surjective_ρ_full (n k : ℕ) : Function.Surjective ((Stabilization.full n).ρ k) :=
  fun A => ⟨A, rfl⟩

/-- In the stabilization of `O(n)` the pair `(H_{n+k}, ρ_{n+k})` is the symmetry type
`O(n + k)`. -/
theorem symmetryType_full (n k : ℕ) :
    (Stabilization.full n).symmetryType k (SymmetryType.full (n + k)).exists_lorentzianRealForm =
      SymmetryType.full (n + k) :=
  rfl

/-- In the stabilization of `SO(n)` the pair `(H_{n+k}, ρ_{n+k})` is the symmetry type
`SO(n + k)`. -/
theorem symmetryType_special (n k : ℕ) :
    (Stabilization.special n).symmetryType k
        (SymmetryType.special (n + k)).exists_lorentzianRealForm =
      SymmetryType.special (n + k) :=
  rfl

/-! ### Properties of every stabilization -/

section

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}

/-- The composite of the given group to `O(n + 1)` through the group of index `1` is
`h ↦ diag(1, ρ h)`. -/
theorem ρ_incl_equiv (T : S.Stabilization) (h : H) :
    (T.ρ 1 (T.incl 0 (T.equiv h)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      succDiag (S.ρ h : Matrix (Fin n) (Fin n) ℝ) := by
  rw [T.coe_ρ_incl 0, T.ρ_equiv]

/-- A pair `(H_m, ρ_m)` of a stabilization is a symmetry type as soon as `ρ_m` has a Lorentzian
real form: the group `H_m` is a compact Lie group, and `ρ_m` is continuous with `SO(m)` in its
image. -/
theorem symmetryType_ρ (T : S.Stabilization) (k : ℕ)
    (h : Nonempty (LorentzianRealForm (T.ρ k))) : (T.symmetryType k h).ρ = T.ρ k :=
  rfl

/-- Symmetry types `(H_m, ρ_m)` in all dimensions `m ≥ n`, with homomorphisms `i_m` over the
block embeddings whose squares are pullbacks, form a stabilization, and the pairs of that
stabilization are the given symmetry types. -/
theorem symmetryType_ofSymmetryType (G : ℕ → Type) [∀ k, Group (G k)]
    [∀ k, TopologicalSpace (G k)] (S' : ∀ k, SymmetryType (n + k) (G k)) (e : H ≃* G 0)
    (i : ∀ k, G k →* G (k + 1)) (he : ∀ h, (S' 0).ρ (e h) = S.ρ h)
    (hi : ∀ k h, (S' (k + 1)).ρ (i k h) = orthogonalGroup.succEmbedding (n + k) ((S' k).ρ h))
    (hpb : ∀ k (g : G (k + 1)) (A : orthogonalGroup (Fin (n + k)) ℝ),
      (S' (k + 1)).ρ g = orthogonalGroup.succEmbedding (n + k) A →
        ∃! h, i k h = g ∧ (S' k).ρ h = A)
    (hce : Continuous e) (hci : ∀ k, Continuous (i k)) (k : ℕ) :
    (Stabilization.ofSymmetryType G S' e i he hi hpb hce hci).symmetryType k
        (S' k).exists_lorentzianRealForm = S' k :=
  rfl

/-- The matrix `ρ_{m+1}(i_m(h))` has the entry `1` in row and column `0`: the new coordinate of
the block embedding is the first one. -/
theorem ρ_incl_apply_zero_zero (T : S.Stabilization) (k : ℕ) (h : T.group k) :
    (T.ρ (k + 1) (T.incl k h) : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 = 1 := by
  rw [T.coe_ρ_incl]
  exact succDiag_zero_zero _

/-- The groups `H_m` of a stabilization are compact Hausdorff topological groups, and the
homomorphisms `ρ_m` are continuous. -/
theorem compactSpace_and_t2Space_and_continuous_ρ (T : S.Stabilization) (k : ℕ) :
    CompactSpace (T.group k) ∧ T2Space (T.group k) ∧ IsTopologicalGroup (T.group k) ∧
      Continuous (T.ρ k) :=
  ⟨inferInstance, inferInstance, inferInstance, T.continuous_ρ k⟩

/-- Every `ρ_m` has the matrices of determinant `1` in its image. -/
theorem exists_ρ_eq_of_det_eq_one (T : S.Stabilization) (k : ℕ)
    (A : orthogonalGroup (Fin (n + k)) ℝ)
    (hA : (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1) : ∃ h, T.ρ k h = A :=
  T.exists_ρ_eq_of_det_eq_one k A hA

/-- The homomorphisms `i_m` are injective. -/
theorem incl_injective (T : S.Stabilization) (k : ℕ) : Function.Injective (T.incl k) :=
  T.incl_injective k

/-- The homomorphisms `i_m` are closed embeddings. -/
theorem isClosedEmbedding_incl (T : S.Stabilization) (k : ℕ) :
    Topology.IsClosedEmbedding (T.incl k) :=
  T.isClosedEmbedding_incl k

/-- The image of `i_m` is the preimage under `ρ_{m+1}` of the stabilizer of the first basis
vector. -/
theorem mem_range_incl_iff (T : S.Stabilization) (k : ℕ) (g : T.group (k + 1)) :
    g ∈ Set.range (T.incl k) ↔
      (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 = 1 :=
  T.mem_range_incl_iff k

/-- The kernel of `ρ_{m+1}` is the image under `i_m` of the kernel of `ρ_m`: the internal
symmetry group is the same in all dimensions. -/
theorem ρ_eq_one_iff_exists_incl (T : S.Stabilization) (k : ℕ) (g : T.group (k + 1)) :
    T.ρ (k + 1) g = 1 ↔ ∃ h, T.ρ k h = 1 ∧ T.incl k h = g := by
  constructor
  · exact T.exists_incl_eq_of_ρ_eq_one k
  · rintro ⟨h, hh, rfl⟩
    exact (T.ρ_incl_eq_one_iff k h).2 hh

/-- The homomorphisms `i_m` preserve the determinant of `ρ`. -/
theorem det_ρ_incl (T : S.Stabilization) (k : ℕ) (h : T.group k) :
    (T.ρ (k + 1) (T.incl k h) : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ).det =
      (T.ρ k h : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det := by
  rw [T.coe_ρ_incl, det_succDiag]

/-- The image of `ρ_m` is `SO(m)` or `O(m)`: either every `ρ_m h` has determinant `1`, or `ρ_m`
is surjective. -/
theorem det_ρ_eq_one_or_surjective (T : S.Stabilization) (k : ℕ) :
    (∀ h, (T.ρ k h : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1) ∨
      Function.Surjective (T.ρ k) := by
  by_cases hdet : ∀ h, (T.ρ k h : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1
  · exact Or.inl hdet
  · right
    obtain ⟨h₀, hh₀⟩ := not_forall.mp hdet
    have hsq : ∀ A : orthogonalGroup (Fin (n + k)) ℝ,
        (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = 1 ∨
          (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = -1 := by
      intro A
      have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin (n + k)) ℝ).1 A.2)
      rw [det_mul, det_transpose, det_one] at h
      exact mul_self_eq_one_iff.1 h
    intro A
    rcases hsq A with hA | hA
    · exact T.exists_ρ_eq_of_det_eq_one k A hA
    · have h0 : (T.ρ k h₀ : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = -1 :=
        (hsq _).resolve_left hh₀
      obtain ⟨h, hh⟩ := T.exists_ρ_eq_of_det_eq_one k (A * (T.ρ k h₀)⁻¹) (by
        have h1 : ((A * (T.ρ k h₀)⁻¹ : orthogonalGroup (Fin (n + k)) ℝ) :
            Matrix (Fin (n + k)) (Fin (n + k)) ℝ) =
              (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) *
                (T.ρ k h₀ : Matrix (Fin (n + k)) (Fin (n + k)) ℝ)ᵀ := rfl
        rw [h1, det_mul, det_transpose, hA, h0]
        norm_num)
      exact ⟨h * h₀, by rw [map_mul, hh, inv_mul_cancel_right]⟩

/-- If `ρ_m` takes a value of determinant `-1`, then `ρ_{m+1}` is surjective: a symmetry type
with a reflection has reflections in all higher dimensions. -/
theorem surjective_ρ_succ (T : S.Stabilization) (k : ℕ) (h : T.group k)
    (hh : (T.ρ k h : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = -1) :
    Function.Surjective (T.ρ (k + 1)) := by
  refine (det_ρ_eq_one_or_surjective T (k + 1)).resolve_left fun h1 => ?_
  have h2 := h1 (T.incl k h)
  rw [det_ρ_incl, hh] at h2
  norm_num at h2

/-- From dimension `2` on, the group `H_{m+1}` is transitive on the unit sphere of `ℝ^{m+1}`
through `ρ_{m+1}`: every unit vector is the image of the first basis vector. -/
theorem exists_ρ_mulVec_single_eq (T : S.Stabilization) (k : ℕ) (hk : 1 ≤ n + k)
    (v : Fin (n + k + 1) → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ g : T.group (k + 1),
      (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ Pi.single 0 1 = v := by
  obtain ⟨A, hA, hAv⟩ := exists_mem_orthogonalGroup_mulVec_eq_single v 0
  rw [hv, Real.sqrt_one] at hAv
  have hB : Aᵀ *ᵥ Pi.single 0 1 = v := by
    rw [← hAv, mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin (n + k + 1)) ℝ).1 hA, one_mulVec]
  have hBmem : Aᵀ ∈ orthogonalGroup (Fin (n + k + 1)) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin (n + k + 1)) ℝ).1 hA
  have hdet : Aᵀ.det * Aᵀ.det = 1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin (n + k + 1)) ℝ).1 hBmem)
    rwa [det_mul, det_transpose Aᵀ, det_one] at h
  rcases mul_self_eq_one_iff.1 hdet with h | h
  · obtain ⟨g, hg⟩ := T.exists_ρ_eq_of_det_eq_one (k + 1) ⟨Aᵀ, hBmem⟩ h
    exact ⟨g, by rw [hg]; exact hB⟩
  · obtain ⟨R, hR⟩ := exists_orthogonalGroup_det_eq_neg_one hk
    obtain ⟨g, hg⟩ := T.exists_ρ_eq_of_det_eq_one (k + 1)
      (⟨Aᵀ, hBmem⟩ * orthogonalGroup.succEmbedding (n + k) R) (by
        rw [Submonoid.coe_mul, det_mul, orthogonalGroup.det_succEmbedding, hR]
        show Aᵀ.det * -1 = 1
        rw [h]
        norm_num)
    refine ⟨g, ?_⟩
    rw [hg, Submonoid.coe_mul, ← mulVec_mulVec]
    show Aᵀ *ᵥ (succDiag (R : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) *ᵥ Pi.single 0 1) = v
    rw [succDiag_mulVec_single]
    exact hB

/-- Two elements of `H_{m+1}` move the first basis vector to the same vector exactly when they
differ by an element of the image of `H_m`.  With the transitivity, the quotient of `H_{m+1}` by
`H_m` is the sphere of dimension `m`. -/
theorem ρ_mulVec_single_eq_iff (T : S.Stabilization) (k : ℕ) (g g' : T.group (k + 1)) :
    (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ Pi.single 0 1 =
        (T.ρ (k + 1) g' : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) *ᵥ Pi.single 0 1 ↔
      g⁻¹ * g' ∈ Set.range (T.incl k) := by
  rw [T.mem_range_incl_iff k, ← orthogonalGroup.mem_range_succEmbedding_iff,
    mem_range_succEmbedding_iff', map_mul, map_inv, Submonoid.coe_mul, ← mulVec_mulVec]
  have h1 : ((T.ρ (k + 1) g)⁻¹ : orthogonalGroup (Fin (n + k + 1)) ℝ) * T.ρ (k + 1) g = 1 :=
    inv_mul_cancel _
  have h2 : T.ρ (k + 1) g * ((T.ρ (k + 1) g)⁻¹ : orthogonalGroup (Fin (n + k + 1)) ℝ) = 1 :=
    mul_inv_cancel _
  have h1' := congrArg (fun M : orthogonalGroup (Fin (n + k + 1)) ℝ =>
    (M : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ)) h1
  have h2' := congrArg (fun M : orthogonalGroup (Fin (n + k + 1)) ℝ =>
    (M : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ)) h2
  simp only [Submonoid.coe_mul, OneMemClass.coe_one] at h1' h2'
  constructor
  · intro h
    rw [← h, mulVec_mulVec, h1', one_mulVec]
  · intro h
    have h3 := congrArg (fun w => (T.ρ (k + 1) g : Matrix (Fin (n + k + 1))
      (Fin (n + k + 1)) ℝ) *ᵥ w) h
    simp only [mulVec_mulVec] at h3
    rw [← Matrix.mul_assoc, h2', Matrix.one_mul] at h3
    exact h3.symm

/-- The identification of the given group with the group of index `0` is a homeomorphism. -/
theorem isHomeomorph_equiv (T : S.Stabilization) : IsHomeomorph T.equiv :=
  haveI := S.compactSpace
  (isHomeomorph_iff_continuous_bijective (f := T.equiv)).2 ⟨T.continuous_equiv, T.equiv.bijective⟩

/-! ### The constant tower is no stabilization -/

/-- The homomorphisms of the constant tower over a symmetry type: the given group at every level,
with `ρ_{m+1} = diag(1, ρ_m)`. -/
def constantTowerHom (S : SymmetryType n H) : ∀ k, H →* orthogonalGroup (Fin (n + k)) ℝ
  | 0 => S.ρ
  | k + 1 => (orthogonalGroup.succEmbedding (n + k)).comp (constantTowerHom S k)

/-- The constant tower over a symmetry type of dimension `n ≥ 1` (the given group at every level,
the identity from each level to the next) has commuting squares, and they are pullbacks; but the
image of its `ρ_{n+1}` misses a rotation.  So the constant tower is no stabilization, and only
the clause on the special orthogonal groups excludes it. -/
theorem constantTowerHom_succ_and_existsUnique_and_exists_ne (S : SymmetryType n H) (hn : 1 ≤ n) :
    (∀ k h, constantTowerHom S (k + 1) (MonoidHom.id H h) =
        orthogonalGroup.succEmbedding (n + k) (constantTowerHom S k h)) ∧
      (∀ k (g : H) (A : orthogonalGroup (Fin (n + k)) ℝ),
        constantTowerHom S (k + 1) g = orthogonalGroup.succEmbedding (n + k) A →
          ∃! h, MonoidHom.id H h = g ∧ constantTowerHom S k h = A) ∧
        ∃ A ∈ specialOrthogonalGroup (Fin (n + 1)) ℝ,
          ∀ h, (constantTowerHom S 1 h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≠ A := by
  refine ⟨fun _ _ => rfl, fun k g A hA => ⟨g, ⟨rfl, ?_⟩, fun h hh => hh.1⟩, ?_⟩
  · exact orthogonalGroup.succEmbedding_injective (n + k) hA
  · obtain ⟨g, hg⟩ := exists_ρ_mulVec_single_eq (Stabilization.special n) 0 (by omega)
      (Pi.single ⟨1, by omega⟩ 1) (by simp)
    refine ⟨((Stabilization.special n).ρ 1 g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      mem_specialOrthogonalGroup_iff.2 ⟨((Stabilization.special n).ρ 1 g).2,
        det_ρ_special n 1 g⟩, fun h hh => ?_⟩
    have h1 : (constantTowerHom S 1 h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1 =
        Pi.single 0 1 :=
      succDiag_mulVec_single _
    rw [hh] at h1
    have h2 := congrFun (hg.symm.trans h1) 0
    simp [Fin.ext_iff] at h2

/-- In a stabilization no homomorphism `i_m` with `m ≥ 1` is onto: a stabilization is never
constant from some level on. -/
theorem not_surjective_incl (T : S.Stabilization) (k : ℕ) (hk : 1 ≤ n + k) :
    ¬Function.Surjective (T.incl k) := by
  intro hs
  obtain ⟨g, hg⟩ := exists_ρ_mulVec_single_eq T k hk (Pi.single ⟨1, by omega⟩ 1) (by simp)
  obtain ⟨h, rfl⟩ := hs g
  rw [T.coe_ρ_incl k, succDiag_mulVec_single] at hg
  have h2 := congrFun hg 0
  simp [Fin.ext_iff] at h2

end

end SymmetryType.StabilizationSanity

namespace SymmetryType.StableGroupSanity

open Matrix

universe u

/-! ### The stable orthogonal group -/

/-- The matrices `A` and `diag(1, A)` have the same class in `O`. -/
theorem toStable_succEmbedding (m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    orthogonalGroup.toStable (m + 1) (orthogonalGroup.succEmbedding m A) =
      orthogonalGroup.toStable m A :=
  orthogonalGroup.toStable_succEmbedding m A

/-- The groups `O(m)` embed in `O`. -/
theorem toStable_injective (m : ℕ) : Function.Injective (orthogonalGroup.toStable m) :=
  orthogonalGroup.toStable_injective m

/-- Every element of `O` is the class of a matrix. -/
theorem exists_toStable_eq (x : orthogonalGroup.Stable) :
    ∃ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ), orthogonalGroup.toStable m A = x :=
  orthogonalGroup.exists_toStable_eq x

/-- The class of the matrix `(-1)` of size `1` is an element of order two of `O`: the stable
orthogonal group is not trivial. -/
theorem toStable_neg_one_ne_one :
    orthogonalGroup.toStable 1 (-1) ≠ 1 ∧
      orthogonalGroup.toStable 1 (-1) * orthogonalGroup.toStable 1 (-1) = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [← map_one (orthogonalGroup.toStable 1)] at h
    have h1 := congrArg (fun A : orthogonalGroup (Fin 1) ℝ => (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
      (orthogonalGroup.toStable_injective 1 h)
    norm_num [Unitary.coe_neg] at h1
  · rw [← map_mul, neg_mul_neg, one_mul, map_one]

/-- The class of the matrix `(-1)` of size `1` is the class of `diag(1, -1)`, and not the class
of `diag(-1, 1)`: the block embeddings put the new coordinate first. -/
theorem toStable_neg_one_eq :
    orthogonalGroup.toStable 1 (-1) =
        orthogonalGroup.toStable 2 (orthogonalGroup.succEmbedding 1 (-1)) ∧
      ((orthogonalGroup.succEmbedding 1 (-1) : orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by
  refine ⟨(orthogonalGroup.toStable_succEmbedding 1 (-1)).symm, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [succDiag, Unitary.coe_neg]

/-- Two matrices of the same size have the same class in `O` only if they are equal; matrices of
sizes `m` and `m + 1` have the same class exactly when the second is `diag(1, A)`. -/
theorem toStable_eq_toStable_succ_iff (m : ℕ) (A : orthogonalGroup (Fin m) ℝ)
    (B : orthogonalGroup (Fin (m + 1)) ℝ) :
    orthogonalGroup.toStable m A = orthogonalGroup.toStable (m + 1) B ↔
      (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = succDiag (A : Matrix (Fin m) (Fin m) ℝ) := by
  rw [← orthogonalGroup.toStable_succEmbedding m A]
  constructor
  · intro h
    rw [← orthogonalGroup.toStable_injective (m + 1) h]
    rfl
  · intro h
    exact congrArg _ (Subtype.ext h.symm)

/-- The universal property of `O`: compatible homomorphisms on the groups `O(m)` extend uniquely
to `O`. -/
theorem existsUnique_lift_stable {G : Type*} [Group G]
    (f : ∀ m, orthogonalGroup (Fin m) ℝ →* G)
    (hf : ∀ m A, f (m + 1) (orthogonalGroup.succEmbedding m A) = f m A) :
    ∃! F : orthogonalGroup.Stable →* G, ∀ m A, F (orthogonalGroup.toStable m A) = f m A :=
  orthogonalGroup.existsUnique_lift_stable f hf

/-- The determinant is defined on `O`, and it takes the value `-1`. -/
theorem existsUnique_det_stable :
    (∃! d : orthogonalGroup.Stable →* ℝ, ∀ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
      d (orthogonalGroup.toStable m A) = (A : Matrix (Fin m) (Fin m) ℝ).det) ∧
    ∀ d : orthogonalGroup.Stable →* ℝ, (∀ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
      d (orthogonalGroup.toStable m A) = (A : Matrix (Fin m) (Fin m) ℝ).det) →
        d (orthogonalGroup.toStable 1 (-1)) = -1 := by
  refine ⟨orthogonalGroup.existsUnique_det_stable, fun d hd => ?_⟩
  rw [hd]
  simp [Unitary.coe_neg]

/-- The stable orthogonal group is not commutative. -/
theorem exists_mul_ne_mul : ∃ x y : orthogonalGroup.Stable, x * y ≠ y * x := by
  have hA : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hB : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨orthogonalGroup.toStable 2 ⟨_, hA⟩, orthogonalGroup.toStable 2 ⟨_, hB⟩, fun h => ?_⟩
  rw [← map_mul, ← map_mul] at h
  have h1 := congrArg (fun A : orthogonalGroup (Fin 2) ℝ => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
    (orthogonalGroup.toStable_injective 2 h)
  simp at h1
  norm_num at h1

/-- The stable orthogonal group formed along the block embeddings `A ↦ diag(1, A)` is the stable
orthogonal group `StableOrthogonalGroup`, which is formed along `A ↦ diag(A, 1)`: an
isomorphism carries the class of a matrix to the class of the matrix with its coordinates
reversed. -/
theorem exists_stable_mulEquiv :
    ∃ e : orthogonalGroup.Stable ≃* _root_.StableOrthogonalGroup,
      ∀ (m : ℕ) (A B : orthogonalGroup (Fin m) ℝ),
        (B : Matrix (Fin m) (Fin m) ℝ) =
            (A : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev Fin.rev →
          e (orthogonalGroup.toStable m A) = (⟦⟨m, B⟩⟧ : _root_.StableOrthogonalGroup) := by
  obtain ⟨e, he⟩ := orthogonalGroup.exists_stable_mulEquiv
  refine ⟨e, fun m A B hB => ?_⟩
  rw [he]
  exact congrArg (fun C => (⟦⟨m, C⟩⟧ : _root_.StableOrthogonalGroup)) (Subtype.ext hB.symm)

/-- The homomorphisms `O(m) → O` are continuous, and a subset of `O` is open exactly when its
preimages in all the groups `O(m)` are open: the topology of `O` is the colimit topology. -/
theorem isOpen_stable_iff (U : Set orthogonalGroup.Stable) :
    (∀ m, Continuous (orthogonalGroup.toStable m)) ∧
      (IsOpen U ↔ ∀ m, IsOpen (orthogonalGroup.toStable m ⁻¹' U)) :=
  ⟨orthogonalGroup.continuous_toStable, orthogonalGroup.isOpen_stable_iff⟩

/-- The determinant is a continuous homomorphism on `O`.  So the topology of `O` is not the
coarsest one: the classes of `(1)` and of `(-1)` are separated by a continuous function. -/
theorem exists_continuous_det_stable :
    ∃ d : orthogonalGroup.Stable →ₜ* ℝ, ∀ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
      d (orthogonalGroup.toStable m A) = (A : Matrix (Fin m) (Fin m) ℝ).det :=
  orthogonalGroup.exists_continuous_det_stable

/-- The stable orthogonal group is a topological group for the colimit topology: the product of
`O` with itself is the colimit of the products `O(m) × O(m)`, so that the multiplication of `O`,
which is continuous on each of them, is continuous. -/
theorem isTopologicalGroup_stable :
    IsTopologicalGroup orthogonalGroup.Stable ∧
      ∀ W : Set (orthogonalGroup.Stable × orthogonalGroup.Stable),
        IsOpen W ↔ ∀ m, IsOpen
          (Prod.map (orthogonalGroup.toStable m) (orthogonalGroup.toStable m) ⁻¹' W) :=
  ⟨inferInstance, fun _ => orthogonalGroup.isOpen_prod_stable_iff⟩

/-! ### The stable symmetry group of a stabilization -/

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- An element of `H_m` and its image under `i_m` have the same class in `H`. -/
theorem toStableGroup_incl (k : ℕ) (x : T.group k) :
    T.toStableGroup (k + 1) (T.incl k x) = T.toStableGroup k x :=
  T.toStableGroup_incl k x

/-- The groups `H_m` embed in the stable symmetry group; so does the given group `H`. -/
theorem toStableGroup_injective (k : ℕ) :
    Function.Injective (T.toStableGroup k) ∧
      Function.Injective ((T.toStableGroup 0).comp T.equiv.toMonoidHom) :=
  ⟨T.toStableGroup_injective k, (T.toStableGroup_injective 0).comp T.equiv.injective⟩

/-- Every element of the stable symmetry group is the class of an element of some `H_m`. -/
theorem exists_toStableGroup_eq (x : T.stableGroup) :
    ∃ (k : ℕ) (h : T.group k), T.toStableGroup k h = x :=
  T.exists_toStableGroup_eq x

/-- Elements of `H_m` and of `H_{m+1}` have the same class in `H` exactly when the second is the
image of the first under `i_m`. -/
theorem toStableGroup_eq_toStableGroup_succ_iff (k : ℕ) (x : T.group k) (y : T.group (k + 1)) :
    T.toStableGroup k x = T.toStableGroup (k + 1) y ↔ T.incl k x = y := by
  rw [← T.toStableGroup_incl k x]
  exact (T.toStableGroup_injective (k + 1)).eq_iff

/-- The universal property of the stable symmetry group: homomorphisms on the groups `H_m` that
are compatible with the homomorphisms `i_m` extend uniquely to `H`. -/
theorem existsUnique_lift_stableGroup {G : Type*} [Group G] (f : ∀ k, T.group k →* G)
    (hf : ∀ k x, f (k + 1) (T.incl k x) = f k x) :
    ∃! F : T.stableGroup →* G, ∀ k x, F (T.toStableGroup k x) = f k x :=
  T.existsUnique_lift_stableGroup f hf

/-- The homomorphisms `H_m → H` are continuous, and a subset of `H` is open exactly when its
preimages in all the groups `H_m` are open: the topology of the stable symmetry group is the
colimit topology. -/
theorem isOpen_stableGroup_iff (U : Set T.stableGroup) :
    (∀ k, Continuous (T.toStableGroup k)) ∧
      (IsOpen U ↔ ∀ k, IsOpen (T.toStableGroup k ⁻¹' U)) :=
  ⟨T.continuous_toStableGroup, T.isOpen_stableGroup_iff⟩

/-- A map from the stable symmetry group to a space is continuous exactly when its restrictions
to the groups `H_m` are continuous. -/
theorem continuous_stableGroup_iff {X : Type*} [TopologicalSpace X] (f : T.stableGroup → X) :
    Continuous f ↔ ∀ k, Continuous (f ∘ T.toStableGroup k) :=
  T.continuous_stableGroup_iff

/-- The stable symmetry group is a topological group for the colimit topology: the product of
`H` with itself is the colimit of the products `H_m × H_m`, so that the multiplication of `H`,
which is continuous on each of them, is continuous. The colimit of the groups, with the colimit
topology of the underlying spaces, is thus a colimit of topological groups. -/
theorem isTopologicalGroup_stableGroup :
    IsTopologicalGroup T.stableGroup ∧
      ∀ W : Set (T.stableGroup × T.stableGroup),
        IsOpen W ↔ ∀ k, IsOpen (Prod.map (T.toStableGroup k) (T.toStableGroup k) ⁻¹' W) :=
  ⟨inferInstance, fun _ => T.isOpen_prod_stableGroup_iff⟩

/-- The universal property of the stable symmetry group among topological groups: a family of
continuous homomorphisms from the groups `H_m` to a topological group that is compatible with the
homomorphisms `i_m` extends uniquely to a continuous homomorphism on `H`. -/
theorem existsUnique_continuousMonoidHom_lift_stableGroup {G : Type*} [Group G]
    [TopologicalSpace G] (f : ∀ k, T.group k →ₜ* G)
    (hf : ∀ k x, f (k + 1) (T.incl k x) = f k x) :
    ∃! F : T.stableGroup →ₜ* G, ∀ k x, F (T.toStableGroup k x) = f k x :=
  T.existsUnique_continuousMonoidHom_lift_stableGroup f hf

/-- The groups `H_m` are not open in the stable symmetry group: for the stabilization of `O(1)`
the image of `H_1 = O(1)` is not open, because `O(1)` is not open in `O(2)`. -/
theorem not_isOpen_range_toStableGroup_full :
    ¬IsOpen (Set.range ((Stabilization.full 1).toStableGroup 0)) := by
  intro h
  have h1 := (Stabilization.full 1).isOpen_stableGroup_iff.1 h 1
  have h2 : Set.range (orthogonalGroup.succEmbedding 1) =
      (Stabilization.full 1).toStableGroup 1 ⁻¹'
        Set.range ((Stabilization.full 1).toStableGroup 0) := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, ((Stabilization.full 1).toStableGroup_incl 0 a).symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, (Stabilization.full 1).toStableGroup_injective 1
        (((Stabilization.full 1).toStableGroup_incl 0 a).trans ha)⟩
  exact orthogonalGroup.not_isOpen_range_succEmbedding_one (h2 ▸ h1)

/-! ### The stable homomorphism -/

/-- The stable homomorphism is continuous. -/
theorem continuous_stableHom : Continuous T.stableHom :=
  T.stableHom.continuous_toFun

/-- The stable homomorphism sends the class of `h` in `H_{n+k}` to the class of the matrix
`ρ_{n+k}(h)`, and the class of an element `h` of the given group to the class of `ρ(h)`. -/
theorem stableHom_toStableGroup (k : ℕ) (h : T.group k) (h₀ : H) :
    T.stableHom (T.toStableGroup k h) = orthogonalGroup.toStable (n + k) (T.ρ k h) ∧
      T.stableHom (T.toStableGroup 0 (T.equiv h₀)) = orthogonalGroup.toStable n (S.ρ h₀) :=
  ⟨rfl, congrArg (orthogonalGroup.toStable n) (T.ρ_equiv h₀)⟩

/-- The new coordinate of the block embedding is the first one: for the stabilization of `O(1)`
the stable homomorphism sends the class of the matrix `(-1)` to the class of `diag(1, -1)`, which
is not the class of `diag(-1, 1)`. -/
theorem stableHom_full_neg_one :
    (Stabilization.full 1).stableHom
        ((Stabilization.full 1).toStableGroup 0 (-1 : orthogonalGroup (Fin (1 + 0)) ℝ)) =
        orthogonalGroup.toStable 2 (orthogonalGroup.succEmbedding 1 (-1)) ∧
      (Stabilization.full 1).stableHom
        ((Stabilization.full 1).toStableGroup 0 (-1 : orthogonalGroup (Fin (1 + 0)) ℝ)) ≠
        orthogonalGroup.toStable 2 (orthogonalGroup.stabilize 1 (-1)) := by
  have h1 : (Stabilization.full 1).stableHom
      ((Stabilization.full 1).toStableGroup 0 (-1 : orthogonalGroup (Fin (1 + 0)) ℝ)) =
      orthogonalGroup.toStable 2 (orthogonalGroup.succEmbedding 1 (-1)) :=
    ((Stabilization.full 1).stableHom_toStableGroup 0 _).trans
      (orthogonalGroup.toStable_succEmbedding 1 (-1)).symm
  refine ⟨h1, fun h => ?_⟩
  have h2 := congrArg (fun A : orthogonalGroup (Fin 2) ℝ => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (orthogonalGroup.toStable_injective 2 (h1.symm.trans h))
  have h3 : ((orthogonalGroup.stabilize 1 (-1) : orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by
    rw [orthogonalGroup.coe_stabilize, blockOne_apply, dif_pos ⟨by simp, by simp⟩]
    simp [Unitary.coe_neg]
  have h4 : ((orthogonalGroup.succEmbedding 1 (-1) : orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 :=
    succDiag_zero_zero _
  rw [h3] at h2
  rw [h4] at h2
  norm_num at h2

/-- The stable homomorphism is the only homomorphism `H → O` that restricts to the homomorphisms
`ρ_m` on the groups `H_m`. -/
theorem existsUnique_stableHom :
    ∃! F : T.stableGroup →* orthogonalGroup.Stable,
      ∀ k h, F (T.toStableGroup k h) = orthogonalGroup.toStable (n + k) (T.ρ k h) := by
  refine ⟨T.stableHom, fun k h => rfl, fun F hF => ?_⟩
  ext x
  obtain ⟨k, h, rfl⟩ := T.exists_toStableGroup_eq x
  exact hF k h

/-- The kernel of the stable homomorphism is the image of the kernel of `ρ`, the internal
symmetry group. -/
theorem stableHom_eq_one_iff (x : T.stableGroup) :
    T.stableHom x = 1 ↔ ∃ h : H, S.ρ h = 1 ∧ T.toStableGroup 0 (T.equiv h) = x := by
  rw [T.stableHom_eq_one_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨T.equiv.symm h, ?_, by rw [MulEquiv.apply_symm_apply]⟩
    rw [← T.ρ_equiv, MulEquiv.apply_symm_apply]
    exact hh
  · rintro ⟨h, hh, rfl⟩
    exact ⟨T.equiv h, (T.ρ_equiv h).trans hh, rfl⟩

/-- The stable homomorphism is injective exactly when `ρ` is. -/
theorem stableHom_injective_iff : Function.Injective T.stableHom ↔ Function.Injective S.ρ := by
  rw [T.stableHom_injective_iff]
  have h : ∀ x, T.ρ 0 (T.equiv x) = S.ρ x := T.ρ_equiv
  constructor
  · intro hinj a b hab
    exact T.equiv.injective (hinj ((h a).trans (hab.trans (h b).symm)))
  · intro hinj a b hab
    obtain ⟨a, rfl⟩ := T.equiv.surjective a
    obtain ⟨b, rfl⟩ := T.equiv.surjective b
    rw [h, h] at hab
    rw [hinj hab]

/-- The image of the stable homomorphism contains the class of every orthogonal matrix of
determinant `1`, of any size. -/
theorem exists_stableHom_eq_of_det_eq_one (m : ℕ) (A : orthogonalGroup (Fin m) ℝ)
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).det = 1) :
    ∃ x, T.stableHom x = orthogonalGroup.toStable m A := by
  have hdet : ((orthogonalGroup.succEmbeddingLE m (n + m) (Nat.le_add_left m n) A :
      orthogonalGroup (Fin (n + m)) ℝ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ).det = 1 := by
    rw [orthogonalGroup.det_succEmbeddingLE, hA]
  obtain ⟨x, hx⟩ := T.exists_stableHom_eq_of_det_eq_one m _ hdet
  exact ⟨x, hx.trans (orthogonalGroup.toStable_succEmbeddingLE _ A)⟩

/-- The stable homomorphism is surjective exactly when all the homomorphisms `ρ_m` are. -/
theorem stableHom_surjective_iff :
    Function.Surjective T.stableHom ↔ ∀ k, Function.Surjective (T.ρ k) :=
  T.stableHom_surjective_iff

/-! ### The stabilizations of `O(n)` and of `SO(n)` -/

/-- For the stabilization `O(n) ⊂ O(n + 1) ⊂ ⋯`, the stable symmetry group is the stable
orthogonal group: the stable homomorphism is an isomorphism, and a homeomorphism. -/
theorem bijective_stableHom_full (n : ℕ) :
    Function.Bijective (Stabilization.full n).stableHom ∧
      IsHomeomorph (Stabilization.full n).stableHom :=
  ⟨Stabilization.bijective_stableHom_full n, Stabilization.isHomeomorph_stableHom_full n⟩

/-- For the stabilization `SO(n) ⊂ SO(n + 1) ⊂ ⋯`, the stable symmetry group is `SO`: the stable
homomorphism is injective, and its image consists of the classes of the matrices of determinant
`1`.  It is not surjective. -/
theorem stableHom_special (n : ℕ) :
    Function.Injective (Stabilization.special n).stableHom ∧
      (∀ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
        orthogonalGroup.toStable m A ∈ Set.range (Stabilization.special n).stableHom ↔
          (A : Matrix (Fin m) (Fin m) ℝ).det = 1) ∧
      ¬Function.Surjective (Stabilization.special n).stableHom := by
  refine ⟨Stabilization.injective_stableHom_special n,
    Stabilization.toStable_mem_range_stableHom_special_iff n, fun h => ?_⟩
  have h1 := (Stabilization.toStable_mem_range_stableHom_special_iff n 1 (-1)).1 (h _)
  norm_num [Unitary.coe_neg] at h1

/-- The stable symmetry groups of the stabilizations of `SO(n)` do not depend on `n`: each is
carried isomorphically onto the same subgroup of `O` by its stable homomorphism. -/
theorem range_stableHom_special (n n' : ℕ) :
    Set.range (Stabilization.special n).stableHom =
      Set.range (Stabilization.special n').stableHom := by
  ext x
  obtain ⟨m, A, rfl⟩ := orthogonalGroup.exists_toStable_eq x
  rw [Stabilization.toStable_mem_range_stableHom_special_iff,
    Stabilization.toStable_mem_range_stableHom_special_iff]

end SymmetryType.StableGroupSanity

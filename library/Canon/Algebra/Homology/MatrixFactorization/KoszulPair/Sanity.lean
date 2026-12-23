import Canon.Algebra.Homology.MatrixFactorization.KoszulPair
import Canon.Algebra.Homology.MatrixFactorization.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Rat

section KoszulPairTests

open CategoryTheory

/-- `((1, 1), (1, -1))` is orthogonal over `ℤ` although no single product `aᵢ bᵢ` vanishes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 14, prose.
Catalogue: qt-def-orthogonal-pair-a-b. -/
theorem isOrthogonalPair_one_one_one_neg_one : IsOrthogonalPair (R := ℤ) ![1, 1] ![1, -1] := by
  simp [IsOrthogonalPair, Fin.sum_univ_two]

/-- `((1), (1))` is not orthogonal over `ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 14, prose.
Catalogue: qt-def-orthogonal-pair-a-b. -/
theorem not_isOrthogonalPair_one_one : ¬ IsOrthogonalPair (R := ℤ) ![1] ![1] := by
  simp [IsOrthogonalPair]

/-- Degenerate case: the empty pair (`m = 0`) is orthogonal over any ring.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 14, prose.
Catalogue: qt-def-orthogonal-pair-a-b. -/
theorem isOrthogonalPair_empty {R : Type*} [CommRing R] (a b : Fin 0 → R) :
    IsOrthogonalPair a b := by
  simp [IsOrthogonalPair]


/-- The swap `aᵢ ↔ bᵢ` lies in `H`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-group-h-z2-m-acting-on-pairs-a-b-by-swapping-entries. -/
theorem swap_mem_swapSubgroup (m : ℕ) (i : Fin m) :
    Equiv.swap (Sum.inl i) (Sum.inr i) ∈ KoszulPair.swapSubgroup m :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- The swap `a₀ ↔ a₁` is not in `H` (for `m = 2`): `H` preserves every block `{aᵢ, bᵢ}`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-group-h-z2-m-acting-on-pairs-a-b-by-swapping-entries. -/
theorem swap_inl_inl_not_mem_swapSubgroup :
    Equiv.swap (Sum.inl 0) (Sum.inl 1) ∉ KoszulPair.swapSubgroup 2 := by
  have key : ∀ σ ∈ KoszulPair.swapSubgroup 2, ∀ x, Sum.elim id id (σ x) = Sum.elim id id x := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      intro x
      rcases x with j | j <;> simp only [Equiv.swap_apply_def] <;> split_ifs <;> simp_all
    | one => simp
    | mul σ τ _ _ h1 h2 => intro x; simp [h1, h2]
    | inv σ _ h => intro x; simpa using (h (σ⁻¹ x)).symm
  intro h
  have := key _ h (Sum.inl 0)
  simp at this

/-- `H` acts by swapping entries: the swap `a₀ ↔ b₀` sends `((1, 2), (3, 4))` to `((3, 2), (1, 4))`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-group-h-z2-m-acting-on-pairs-a-b-by-swapping-entries. -/
theorem permute_swap :
    KoszulPair.permute (Equiv.swap (Sum.inl 0) (Sum.inr 0))
      ((![1, 2], ![3, 4]) : (Fin 2 → ℤ) × (Fin 2 → ℤ)) = (![3, 2], ![1, 4]) := by
  decide

/-- `permute` is a left action: the 3-cycle `a₀ ↦ a₁ ↦ b₀ ↦ a₀` moves the entry at `x` to `σ x`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-group-h-z2-m-acting-on-pairs-a-b-by-swapping-entries. -/
theorem permute_threeCycle :
    KoszulPair.permute (Equiv.swap (Sum.inl 0) (Sum.inr 0) * Equiv.swap (Sum.inl 0) (Sum.inl 1))
      ((![1, 2], ![3, 4]) : (Fin 2 → ℤ) × (Fin 2 → ℤ)) = (![3, 1], ![2, 4]) := by
  decide

/-- `GL(N, R)` preserves the symmetric form `a ⬝ b' + a' ⬝ b` on `N ⊕ N*`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-gl-n-n-r-generated-by-gl-n-r-and-h-preserving. -/
theorem glEmbedding_preserves_pairingMatrix {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) :
    (KoszulPair.glEmbedding g).val.transpose * KoszulPair.pairingMatrix R m *
      (KoszulPair.glEmbedding g).val = KoszulPair.pairingMatrix R m := by
  simp only [KoszulPair.glEmbedding, KoszulPair.pairingMatrix, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_transpose,
    Matrix.transpose_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    Units.inv_mul, ← Matrix.transpose_mul, Matrix.transpose_one]

/-- The swap `aᵢ ↔ bᵢ`, as a permutation matrix, lies in `G'`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-gl-n-n-r-generated-by-gl-n-r-and-h-preserving. -/
theorem permGL_swap_mem_symmetryGroup {R : Type*} [CommRing R] {m : ℕ} (i : Fin m) :
    KoszulPair.permGL (Equiv.swap (Sum.inl i) (Sum.inr i)) ∈ KoszulPair.symmetryGroup R m := by
  rw [KoszulPair.symmetryGroup]
  exact Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨i, rfl⟩))

open Matrix in
/-- `permGL σ` acts on the vector `Sum.elim a b` of `N ⊕ N*` as `permute σ` acts on `(a, b)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-gl-n-n-r-generated-by-gl-n-r-and-h-preserving. -/
theorem permGL_mulVec {R : Type*} [CommRing R] {m : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin m))
    (a b : Fin m → R) :
    (KoszulPair.permGL (R := R) σ).val *ᵥ Sum.elim a b =
      Sum.elim (KoszulPair.permute σ (a, b)).1 (KoszulPair.permute σ (a, b)).2 := by
  simp only [KoszulPair.permGL, KoszulPair.permute]
  simp [Matrix.permMatrix_mulVec]
  funext y
  rcases y with y | y <;> rfl

open Matrix in
/-- Every element of `G'` preserves the form, `xᵀ P x = P`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-gl-n-n-r-generated-by-gl-n-r-and-h-preserving. -/
theorem symmetryGroup_preserves {R : Type*} [CommRing R] {m : ℕ} (x : GL (Fin m ⊕ Fin m) R)
    (hx : x ∈ KoszulPair.symmetryGroup R m) :
    x.valᵀ * KoszulPair.pairingMatrix R m * x.val = KoszulPair.pairingMatrix R m := by
  set P := KoszulPair.pairingMatrix R m
  let O : Subgroup (GL (Fin m ⊕ Fin m) R) :=
    { carrier := {x | x.valᵀ * P * x.val = P}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at *
        rw [Units.val_mul]
        calc (x.val * y.val)ᵀ * P * (x.val * y.val)
            = y.valᵀ * (x.valᵀ * P * x.val) * y.val := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = P := by rw [hx, hy]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, Units.val_one, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at *
        calc (x⁻¹).valᵀ * P * (x⁻¹).val
            = (x⁻¹).valᵀ * (x.valᵀ * P * x.val) * (x⁻¹).val := by rw [hx]
          _ = (x.val * (x⁻¹).val)ᵀ * P * (x.val * (x⁻¹).val) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = P := by
              simp only [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] }
  have hle : KoszulPair.symmetryGroup R m ≤ O := by
    unfold KoszulPair.symmetryGroup
    refine sup_le ?_ ?_
    · rintro _ ⟨g, rfl⟩
      show (KoszulPair.glEmbedding g).valᵀ * P * (KoszulPair.glEmbedding g).val = P
      have h1 : (g.val)⁻¹ * g.val = 1 := by
        rw [← Matrix.coe_units_inv]; exact g.inv_mul
      have h2 : (g.val)ᵀ * ((g.val)⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      simp [P, KoszulPair.glEmbedding, KoszulPair.pairingMatrix, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, h1, h2]
    · rw [Subgroup.map_le_iff_le_comap]
      unfold KoszulPair.swapSubgroup
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      show (KoszulPair.permGL (R := R) (Equiv.swap (Sum.inl i) (Sum.inr i))).valᵀ * P
        * (KoszulPair.permGL (R := R) (Equiv.swap (Sum.inl i) (Sum.inr i))).val = P
      have hv : (KoszulPair.permGL (R := R) (Equiv.swap (Sum.inl i) (Sum.inr i))).val =
          (Equiv.swap (Sum.inl i) (Sum.inr i)).toPEquiv.toMatrix := by
        simp [KoszulPair.permGL]
      rw [hv, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul,
        PEquiv.mul_toMatrix_toPEquiv]
      ext x y
      simp only [Matrix.submatrix_apply, id, Equiv.symm_swap]
      rcases x with j | j <;> rcases y with k | k <;> simp only [Equiv.swap_apply_def] <;>
        split_ifs <;> simp_all [P, KoszulPair.pairingMatrix, Matrix.one_apply] <;>
        exact fun h => absurd h.symm ‹¬k = i›
  exact hle hx

/-- `G ⊂ G'`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-g-of-products-with-even-total-permutation. -/
theorem evenSymmetryGroup_le_symmetryGroup {R : Type*} [CommRing R] {m : ℕ} :
    KoszulPair.evenSymmetryGroup R m ≤ KoszulPair.symmetryGroup R m := by
  intro x hx
  rw [KoszulPair.evenSymmetryGroup, Subgroup.mem_comap] at hx
  refine sup_le (c := (KoszulPair.symmetryGroup R m).comap (MonoidHom.fst _ ℤˣ)) ?_ ?_ hx
  · rintro _ ⟨g, rfl⟩
    rw [Subgroup.mem_comap, KoszulPair.symmetryGroup]
    exact Subgroup.mem_sup_left ⟨g, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [Subgroup.mem_comap, KoszulPair.symmetryGroup]
    exact Subgroup.mem_sup_right ⟨σ, hσ, rfl⟩

/-- Over `ℤ` every element of `G` has determinant `1` (each `GL(N)` factor has determinant `1`
on `N ⊕ N*`, each `σ ∈ H` determinant `sign σ`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-g-of-products-with-even-total-permutation. -/
theorem det_eq_one_of_mem_evenSymmetryGroup {m : ℕ} (x : GL (Fin m ⊕ Fin m) ℤ)
    (hx : x ∈ KoszulPair.evenSymmetryGroup ℤ m) : Matrix.GeneralLinearGroup.det x = 1 := by
  rw [KoszulPair.evenSymmetryGroup, Subgroup.mem_comap] at hx
  have key : ((KoszulPair.glEmbedding (m := m) (R := ℤ)).prod 1).range ⊔
      (KoszulPair.swapSubgroup m).map (KoszulPair.permGL.prod Equiv.Perm.sign) ≤
      (Matrix.GeneralLinearGroup.det.comp (MonoidHom.fst _ _)).eqLocus (MonoidHom.snd _ ℤˣ) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨g, rfl⟩
      change Matrix.GeneralLinearGroup.det (KoszulPair.glEmbedding g) = 1
      ext
      simp only [Matrix.GeneralLinearGroup.val_det_apply, KoszulPair.glEmbedding,
        MonoidHom.coe_mk, OneHom.coe_mk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose,
        ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, Units.val_one]
    · rintro _ ⟨σ, -, rfl⟩
      change Matrix.GeneralLinearGroup.det (KoszulPair.permGL σ) = Equiv.Perm.sign σ
      ext
      simp [KoszulPair.permGL, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_permutation]
  exact key hx

/-- A single swap `a₀ ↔ b₀` (an odd permutation) is not in `G` over `ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-g-of-products-with-even-total-permutation. -/
theorem permGL_swap_not_mem_evenSymmetryGroup :
    KoszulPair.permGL (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr 0)) ∉
      KoszulPair.evenSymmetryGroup ℤ 1 := by
  intro h
  have h1 := det_eq_one_of_mem_evenSymmetryGroup _ h
  have h2 : Matrix.GeneralLinearGroup.det
      (KoszulPair.permGL (R := ℤ) (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr 0))) = -1 := by
    ext
    simp [KoszulPair.permGL, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_permutation]
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- The product of the two swaps `a₀ ↔ b₀`, `a₁ ↔ b₁` (an even permutation) is in `G`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-g-of-products-with-even-total-permutation. -/
theorem permGL_swap_mul_swap_mem_evenSymmetryGroup :
    KoszulPair.permGL (R := ℤ) (Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inr 0)) *
      KoszulPair.permGL (Equiv.swap (Sum.inl 1) (Sum.inr 1)) ∈
      KoszulPair.evenSymmetryGroup ℤ 2 := by
  rw [KoszulPair.evenSymmetryGroup, Subgroup.mem_comap]
  have e : MonoidHom.inl _ ℤˣ (KoszulPair.permGL (R := ℤ)
      (Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inr 0)) *
        KoszulPair.permGL (Equiv.swap (Sum.inl 1) (Sum.inr 1))) =
      (KoszulPair.permGL.prod Equiv.Perm.sign) (Equiv.swap (Sum.inl 0) (Sum.inr 0)) *
        (KoszulPair.permGL.prod Equiv.Perm.sign) (Equiv.swap (Sum.inl 1) (Sum.inr 1)) :=
    Prod.ext (by simp) (by simp)
  rw [e]
  exact mul_mem
    (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨0, rfl⟩)))
    (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨1, rfl⟩)))

/-- Every `GL(N, R)` element lies in `G` (no permutation, total permutation even).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 17, prose.
Catalogue: qt-con-the-subgroup-g-g-of-products-with-even-total-permutation. -/
theorem glEmbedding_mem_evenSymmetryGroup {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) :
    KoszulPair.glEmbedding g ∈ KoszulPair.evenSymmetryGroup R m := by
  rw [KoszulPair.evenSymmetryGroup, Subgroup.mem_comap]
  exact Subgroup.mem_sup_left ⟨g, rfl⟩

/-- `{a, b}` is the tensor product of the rank-one factorizations `{aᵢ, bᵢ}`: the factorization
for `m + 1` entries is that for the first `m` tensored with `R --aₘ--> R{kₘ} --bₘ--> R`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 14-15, prose.
Catalogue: qt-con-koszul-factorization-a-b-periodic-cyclic-koszul-complex-when. -/
theorem koszul_succ_eq_tensor_rankOne {R : Type*} [CommRing R] (m : ℕ)
    (a b : Fin (m + 1) → R) (k : Fin (m + 1) → ℤ) :
    FreeFactorization.koszul (m + 1) a b k =
      ((FreeFactorization.koszul m (Fin.init a) (Fin.init b) (Fin.init k)).tensor
        (FreeFactorization.rankOne (a (Fin.last m)) (b (Fin.last m))
          (k (Fin.last m)))).congrPotential (Fin.sum_univ_castSucc fun i => a i * b i).symm :=
  rfl

/-- The Koszul factorization `{a, b}` has a nonempty basis (it has rank `2ᵐ`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 14-15, prose.
Catalogue: qt-con-koszul-factorization-a-b-periodic-cyclic-koszul-complex-when. -/
theorem nonempty_koszul_ι {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (a b : Fin m → R) (k : Fin m → ℤ), Nonempty (FreeFactorization.koszul m a b k).ι
  | 0, _, _, _ => ⟨()⟩
  | m + 1, a, b, k => ⟨((nonempty_koszul_ι m (Fin.init a) (Fin.init b) (Fin.init k)).some,
      (0 : Fin 2))⟩

/-- Agreement with the source: `{a, b}` is a 2-complex (`d² = 0`) iff `(a, b)` is orthogonal, and
then it is the periodic (cyclic) Koszul complex of `(a, b)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 14-15, prose.
Catalogue: qt-con-koszul-factorization-a-b-periodic-cyclic-koszul-complex-when. -/
theorem koszul_d_mul_d_eq_zero_iff {R : Type*} [CommRing R] (m : ℕ) (a b : Fin m → R)
    (k : Fin m → ℤ) :
    (FreeFactorization.koszul m a b k).d * (FreeFactorization.koszul m a b k).d = 0 ↔
      IsOrthogonalPair a b := by
  obtain ⟨i⟩ := nonempty_koszul_ι m a b k
  rw [FreeFactorization.d_mul_d, IsOrthogonalPair]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  simpa using congrFun (congrFun h i) i

end KoszulPairTests

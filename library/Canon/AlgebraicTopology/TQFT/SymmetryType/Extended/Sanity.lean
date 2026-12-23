/-
Tests for the extended symmetry groups.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization.Sanity
import Canon.AlgebraicTopology.TQFT.SymmetryType.Extended
import Canon.Lemmas.SymmetryType.ExtendedGroup
import Canon.Lemmas.SymmetryType.ExtendedKernel

/-!
# Tests for the extended symmetry groups

The block matrices `diag(A, c·I₃)` in small sizes and their determinants.  The extended group
`Ĥ_m` of a stabilization is the fibre product of `ρ_{m+3}` and of `β`: it has the universal
property, `φ_m` is injective, `ρ̂_m` has the same kernel as `ρ_{m+3}` and takes every value
`(det A, A)`, the sign `-1` is attained from dimension `1` on, and the kernel of the sign is a copy
of `H_m`.  For the tower of the groups
`SO(m)` the extended group is `O(m)` with the determinant as sign; for the tower of the groups
`O(m)` it is `{±1} × O(m)`.
-/

namespace SymmetryType.ExtendedSanity

open Matrix

/-! ### The block matrices `diag(A, c·I₃)` -/

/-- For a matrix of size `1`, the number `c` fills the last three places of the diagonal. -/
theorem blockDiagThree_fin_one (a c : ℝ) :
    blockDiagThree !![a] c = !![a, 0, 0, 0; 0, c, 0, 0; 0, 0, c, 0; 0, 0, 0, c] := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_castAdd_castAdd]
      fin_cases i; fin_cases j; rfl
    | right j =>
      rw [blockDiagThree_castAdd_natAdd]
      fin_cases i; fin_cases j <;> rfl
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_natAdd_castAdd]
      fin_cases i <;> fin_cases j <;> rfl
    | right j =>
      rw [blockDiagThree_natAdd_natAdd]
      fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `diag(A, c·I₃)` is `det A · c³`. -/
theorem det_blockDiagThree' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (blockDiagThree A c).det = A.det * c ^ 3 :=
  det_blockDiagThree A c

/-- The matrix `diag(A, c·I₃)` multiplies the last basis vector by `c`. -/
theorem blockDiagThree_mulVec_single_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    blockDiagThree A c *ᵥ Pi.single (Fin.natAdd n 2) 1 = Pi.single (Fin.natAdd n 2) c := by
  ext i
  rw [mulVec_single_one, col_apply]
  induction i using Fin.addCases with
  | left i =>
    rw [blockDiagThree_castAdd_natAdd, Pi.single_eq_of_ne]
    exact Fin.ne_of_val_ne (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
  | right i =>
    rw [blockDiagThree_natAdd_natAdd]
    by_cases h : i = 2
    · rw [h]; simp
    · rw [if_neg h, Pi.single_eq_of_ne]
      exact fun h' => h (Fin.natAdd_injective _ _ h')

/-! ### The homomorphism `β` -/

/-- The determinant of `β(ε, A)` is `ε · det A`. -/
theorem det_signBlock {n : ℕ} (ε : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) :
    (signBlock n (ε, A) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det =
      ((ε : ℤ) : ℝ) * (A : Matrix (Fin n) (Fin n) ℝ).det := by
  rw [coe_signBlock, det_blockDiagThree]
  rcases Int.units_eq_one_or ε with h | h
  · simp [h]
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring

/-- The homomorphism `β` is injective. -/
theorem signBlock_injective' (n : ℕ) : Function.Injective (signBlock n) :=
  signBlock_injective n

/-- The matrix `β(ε, A)` multiplies the last basis vector by `ε`. -/
theorem signBlock_mulVec_single_last {n : ℕ} (ε : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) :
    (signBlock n (ε, A) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) *ᵥ Pi.single (Fin.natAdd n 2) 1 =
      Pi.single (Fin.natAdd n 2) ((ε : ℤ) : ℝ) :=
  blockDiagThree_mulVec_single_last _ _

/-! ### The extended group of a stabilization -/

section

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}

/-- A triple `(h, (ε, A))` lies in `Ĥ_m` exactly when `ρ_{m+3}(h)` is the matrix
`diag(A, ε·I₃)`. -/
theorem mem_extendedGroup_iff_coe (T : S.Stabilization) (k : ℕ) (h : T.group (k + 3)) (ε : ℤˣ)
    (A : orthogonalGroup (Fin (n + k)) ℝ) :
    (h, ε, A) ∈ T.extendedGroup k ↔
      (T.ρ (k + 3) h : Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ) =
        blockDiagThree (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) ((ε : ℤ) : ℝ) :=
  (T.mem_extendedGroup_iff k).trans Subtype.ext_iff

/-- For `k = 0` this is the group `Ĥ_n` of the symmetry type itself: the triples `(h, (ε, A))` in
`H_{n+3} × ({±1} × O(n))` with `ρ_{n+3}(h) = diag(A, ε·I₃)`. -/
theorem mem_extendedGroup_zero_iff (T : S.Stabilization) (h : T.group 3) (ε : ℤˣ)
    (A : orthogonalGroup (Fin n) ℝ) :
    (h, ε, A) ∈ T.extendedGroup 0 ↔
      (T.ρ 3 h : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) =
        blockDiagThree (A : Matrix (Fin n) (Fin n) ℝ) ((ε : ℤ) : ℝ) :=
  mem_extendedGroup_iff_coe T 0 h ε A

/-- The triple `(1, (-1, 1))` is not in `Ĥ_m`: the sign is tied to the element of `H_{m+3}`. -/
theorem one_neg_one_notMem_extendedGroup (T : S.Stabilization) (k : ℕ) :
    ((1 : T.group (k + 3)), ((-1 : ℤˣ), (1 : orthogonalGroup (Fin (n + k)) ℝ))) ∉
      T.extendedGroup k := by
  intro h
  have h1 := congrArg (fun M : orthogonalGroup (Fin (n + k + 3)) ℝ =>
    (M : Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ) (Fin.natAdd (n + k) 0)
      (Fin.natAdd (n + k) 0)) ((T.mem_extendedGroup_iff k).1 h)
  simp only [map_one, coe_signBlock] at h1
  rw [blockDiagThree_natAdd_natAdd] at h1
  norm_num at h1

/-- The square of the projections commutes: `ρ_{m+3}(φ_m(g))` is the matrix `diag(A, ε·I₃)` for
`ρ̂_m(g) = (ε, A)`. -/
theorem coe_ρ_extendedFst (T : S.Stabilization) (k : ℕ) (g : T.extendedGroup k) :
    (T.ρ (k + 3) (T.extendedFst k g) : Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ) =
      blockDiagThree ((T.extendedHom k g).2 : Matrix (Fin (n + k)) (Fin (n + k)) ℝ)
        (((T.extendedHom k g).1 : ℤ) : ℝ) :=
  congrArg Subtype.val (T.ρ_extendedFst k g)

/-- For `g` in `Ĥ_m` with `ρ̂_m(g) = (ε, A)`, the matrix `ρ_{m+3}(φ_m(g))` multiplies the last
basis vector by `ε`: the sign fills all three new places of the diagonal, and not only the
first of them. -/
theorem ρ_extendedFst_mulVec_single_last (T : S.Stabilization) (k : ℕ) (g : T.extendedGroup k) :
    (T.ρ (k + 3) (T.extendedFst k g) : Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ) *ᵥ
        (Pi.single (Fin.natAdd (n + k) 2) 1 : Fin (n + k + 3) → ℝ) =
      (Pi.single (Fin.natAdd (n + k) 2) (((T.extendedHom k g).1 : ℤ) : ℝ) :
        Fin (n + k + 3) → ℝ) := by
  rw [coe_ρ_extendedFst]
  exact blockDiagThree_mulVec_single_last _ _

/-- The universal property of the fibre product: two homomorphisms to `H_{m+3}` and to
`{±1} × O(m)` that agree in `O(m + 3)` factor through `Ĥ_m` in exactly one way. -/
theorem existsUnique_lift (T : S.Stabilization) (k : ℕ) {G : Type} [Group G]
    (f : G →* T.group (k + 3)) (p : G →* ℤˣ × orthogonalGroup (Fin (n + k)) ℝ)
    (hfp : ∀ x, T.ρ (k + 3) (f x) = signBlock (n + k) (p x)) :
    ∃! u : G →* T.extendedGroup k,
      (∀ x, T.extendedFst k (u x) = f x) ∧ ∀ x, T.extendedHom k (u x) = p x := by
  refine ⟨(f.prod p).codRestrict (T.extendedGroup k) hfp, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro v hv
  ext x : 1
  exact Subtype.ext (Prod.ext (hv.1 x) (hv.2 x))

/-- The determinant of `ρ_{m+3}(φ_m(g))` is `ε · det A` for `ρ̂_m(g) = (ε, A)`. -/
theorem det_ρ_extendedFst (T : S.Stabilization) (k : ℕ) (g : T.extendedGroup k) :
    (T.ρ (k + 3) (T.extendedFst k g) : Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ).det =
      (((T.extendedHom k g).1 : ℤ) : ℝ) *
        ((T.extendedHom k g).2 : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det := by
  rw [T.ρ_extendedFst k g, det_signBlock]

/-- The projection `φ_m` is injective: `Ĥ_m` is a subgroup of `H_{m+3}`. -/
theorem extendedFst_injective' (T : S.Stabilization) (k : ℕ) :
    Function.Injective (T.extendedFst k) :=
  T.extendedFst_injective k

/-- The image of `φ_m` is the preimage under `ρ_{m+3}` of the image of `β`. -/
theorem mem_range_extendedFst_iff (T : S.Stabilization) (k : ℕ) (h : T.group (k + 3)) :
    h ∈ Set.range (T.extendedFst k) ↔ T.ρ (k + 3) h ∈ Set.range (signBlock (n + k)) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨T.extendedHom k g, (T.ρ_extendedFst k g).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨(h, p), (T.mem_extendedGroup_iff k).2 hp.symm⟩, rfl⟩

/-- The projections `ρ̂_m` and `ρ_{m+3} ∘ φ_m` have the same kernel. -/
theorem extendedHom_eq_one_iff (T : S.Stabilization) (k : ℕ) (g : T.extendedGroup k) :
    T.extendedHom k g = 1 ↔ T.ρ (k + 3) (T.extendedFst k g) = 1 := by
  rw [T.ρ_extendedFst k g]
  exact ⟨fun h => by rw [h, map_one], fun h => signBlock_injective (n + k) (h.trans (map_one _).symm)⟩

/-- The projection `φ_m` maps the kernel of `ρ̂_m` onto the kernel of `ρ_{m+3}`: the extended group
has the same internal symmetry group. -/
theorem exists_extendedFst_eq_of_ρ_eq_one (T : S.Stabilization) (k : ℕ) (h : T.group (k + 3))
    (hh : T.ρ (k + 3) h = 1) : ∃ g, T.extendedFst k g = h ∧ T.extendedHom k g = 1 :=
  ⟨⟨(h, 1), (T.mem_extendedGroup_iff k).2 (hh.trans (map_one (signBlock (n + k))).symm)⟩, rfl, rfl⟩

/-- Every pair `(det A, A)` is a value of `ρ̂_m`. -/
theorem exists_extendedHom_eq_det (T : S.Stabilization) (k : ℕ) (ε : ℤˣ)
    (A : orthogonalGroup (Fin (n + k)) ℝ)
    (h : ((ε : ℤ) : ℝ) = (A : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det) :
    ∃ g, T.extendedHom k g = (ε, A) :=
  T.exists_extendedHom_eq k ε A h

/-- From dimension `1` on the sign `-1` is attained: the homomorphism `Ĥ_m → {±1}` is
surjective. -/
theorem exists_extendedHom_fst_eq_neg_one (T : S.Stabilization) (k : ℕ) (hk : 1 ≤ n + k) :
    ∃ g, (T.extendedHom k g).1 = -1 := by
  obtain ⟨A, hA⟩ := StabilizationSanity.exists_orthogonalGroup_det_eq_neg_one hk
  obtain ⟨g, hg⟩ := T.exists_extendedHom_eq k (-1) A (by rw [hA]; simp)
  exact ⟨g, by rw [hg]⟩

/-- The extended group `Ĥ_m` is an extension of `{±1}` by `H_m`: some injective homomorphism
`j : H_m → Ĥ_m` over `A ↦ (1, A)` has the kernel of the sign as its image. -/
theorem exists_hom_range_eq_ker_sign (T : S.Stabilization) (k : ℕ) :
    ∃ j : T.group k →* T.extendedGroup k, Function.Injective j ∧
      (∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) ∧
        ∀ g, g ∈ Set.range j ↔ (T.extendedHom k g).1 = 1 := by
  obtain ⟨j, hinj, -, hj, hsurj⟩ := T.exists_extendedGroup_hom k
  refine ⟨j, hinj, hj, fun g => ⟨?_, hsurj g⟩⟩
  rintro ⟨h, rfl⟩
  rw [hj]

/-- The projection `ρ̂_m` is surjective exactly when `ρ_{m+3}` is. -/
theorem surjective_extendedHom_iff (T : S.Stabilization) (k : ℕ) :
    Function.Surjective (T.extendedHom k) ↔ Function.Surjective (T.ρ (k + 3)) := by
  constructor
  · intro h B
    obtain ⟨g, hg⟩ := h (-1, 1)
    have hg' : (T.ρ (k + 3) (T.extendedFst k g) :
        Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ).det = -1 := by
      rw [det_ρ_extendedFst, hg]
      simp
    refine (StabilizationSanity.det_ρ_eq_one_or_surjective T (k + 3)).resolve_left
      (fun h1 => ?_) B
    have h2 := h1 (T.extendedFst k g)
    rw [hg'] at h2
    norm_num at h2
  · intro h p
    obtain ⟨x, hx⟩ := h (signBlock (n + k) p)
    exact ⟨⟨(x, p), (T.mem_extendedGroup_iff k).2 hx⟩, rfl⟩

/-- The extended group is compact, and its projections are continuous. -/
theorem compactSpace_and_continuous (T : S.Stabilization) (k : ℕ) :
    CompactSpace (T.extendedGroup k) ∧ Continuous (T.extendedFst k) ∧
      Continuous (T.extendedHom k) :=
  ⟨inferInstance, T.continuous_extendedFst k, T.continuous_extendedHom k⟩

/-! ### The homomorphisms between the extended groups -/

/-- The homomorphism `î_m` lies over `i_{m+3}` and over `(ε, A) ↦ (ε, diag(1, A))`. -/
theorem extendedIncl_apply (T : S.Stabilization) (k : ℕ) (g : T.extendedGroup k) :
    T.extendedFst (k + 1) (T.extendedIncl k g) = T.incl (k + 3) (T.extendedFst k g) ∧
      (T.extendedHom (k + 1) (T.extendedIncl k g)).1 = (T.extendedHom k g).1 ∧
        ((T.extendedHom (k + 1) (T.extendedIncl k g)).2 :
          Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) =
          succDiag ((T.extendedHom k g).2 : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) :=
  ⟨rfl, rfl, rfl⟩

/-- The homomorphism `î_m` is injective and continuous. -/
theorem extendedIncl_injective_and_continuous (T : S.Stabilization) (k : ℕ) :
    Function.Injective (T.extendedIncl k) ∧ Continuous (T.extendedIncl k) :=
  ⟨T.extendedIncl_injective k, T.continuous_extendedIncl k⟩

/-- The image of `î_m` consists of the elements whose component in `O(m + 1)` fixes the first
basis vector. -/
theorem mem_range_extendedIncl_iff' (T : S.Stabilization) (k : ℕ) (g : T.extendedGroup (k + 1)) :
    g ∈ Set.range (T.extendedIncl k) ↔
      ((T.extendedHom (k + 1) g).2 : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 = 1 :=
  T.mem_range_extendedIncl_iff k

end

/-! ### The towers of the groups `SO(m)` and `O(m)` -/

/-- For the tower of the groups `SO(m)`, the sign of an element of the extended group is the
determinant of its component in `O(m)`. -/
theorem extendedHom_fst_special (n k : ℕ) (g : (Stabilization.special n).extendedGroup k) :
    ((((Stabilization.special n).extendedHom k g).1 : ℤ) : ℝ) =
      (((Stabilization.special n).extendedHom k g).2 :
        Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det := by
  have h1 := det_ρ_extendedFst (Stabilization.special n) k g
  rw [StabilizationSanity.det_ρ_special] at h1
  rcases Int.units_eq_one_or ((Stabilization.special n).extendedHom k g).1 with h | h
  · rw [h] at h1 ⊢
    simp only [Units.val_one, Int.cast_one, one_mul] at h1 ⊢
    exact h1
  · rw [h] at h1 ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1 ⊢
    linarith

/-- For the tower of the groups `SO(m)`, the extended group `Ĥ_m` is `O(m)`: the component of
`ρ̂_m` in `O(m)` is a bijection. -/
theorem bijective_extendedHom_snd_special (n k : ℕ) :
    Function.Bijective fun g : (Stabilization.special n).extendedGroup k =>
      ((Stabilization.special n).extendedHom k g).2 := by
  refine ⟨fun g g' h => ?_, (Stabilization.special n).exists_extendedHom_snd_eq k⟩
  have h' : ((Stabilization.special n).extendedHom k g).2 =
      ((Stabilization.special n).extendedHom k g').2 := h
  have hε : ((Stabilization.special n).extendedHom k g).1 =
      ((Stabilization.special n).extendedHom k g').1 := by
    apply Units.ext
    have h1 := extendedHom_fst_special n k g
    rw [h', ← extendedHom_fst_special n k g'] at h1
    exact_mod_cast h1
  apply (Stabilization.special n).extendedFst_injective k
  apply specialOrthogonalGroup.toOrthogonalGroup_injective (n + (k + 3))
  exact ((Stabilization.special n).ρ_extendedFst k g).trans
    ((congrArg (signBlock (n + k)) (Prod.ext hε h')).trans
      ((Stabilization.special n).ρ_extendedFst k g').symm)

/-- For the tower of the groups `SO(m)`, the pair `(-1, 1)` is not a value of `ρ̂_m`. -/
theorem not_exists_extendedHom_special (n k : ℕ) :
    ¬∃ g, (Stabilization.special n).extendedHom k g = (-1, 1) := by
  rintro ⟨g, hg⟩
  have h := extendedHom_fst_special n k g
  rw [hg] at h
  simp at h
  norm_num at h

/-- For the tower of the groups `O(m)`, the extended group `Ĥ_m` is `{±1} × O(m)`: the
homomorphism `ρ̂_m` is a bijection. -/
theorem bijective_extendedHom_full (n k : ℕ) :
    Function.Bijective ((Stabilization.full n).extendedHom k) := by
  refine ⟨fun g g' h => ?_, (surjective_extendedHom_iff (Stabilization.full n) k).2
    (StabilizationSanity.surjective_ρ_full n (k + 3))⟩
  apply (Stabilization.full n).extendedFst_injective k
  exact ((Stabilization.full n).ρ_extendedFst k g).trans
    ((congrArg (signBlock (n + k)) h).trans ((Stabilization.full n).ρ_extendedFst k g').symm)

end SymmetryType.ExtendedSanity

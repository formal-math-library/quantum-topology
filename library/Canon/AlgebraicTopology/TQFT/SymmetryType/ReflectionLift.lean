import Canon.AlgebraicTopology.TQFT.SymmetryType.Extended
import Canon.Lemmas.SymmetryType.CentralLift
import Canon.Lemmas.SymmetryType.ExtendedGroup
import Canon.Lemmas.SymmetryType.SignedPermutation
import Canon.Topology.MilnorJoin
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Splitting off a reflection

Let `(H_j, ρ_j, i_j)` be a stabilization of a symmetry type in dimension `n = m + 1`. The source
fixes an auxiliary direction in `ℝⁿ`, here the coordinate `e` of index `n - 1`, writes `H_{n-1}`
for the stabilizer of `e` and extends its inclusion in the extended symmetry group to a
homomorphism `φ : H_{n-1} × {±1} → Ĥ_n` that takes `-1` to a lift of the reflection in `e`
(Freed–Hopkins, (3.25), (3.31) and §8.1.1).

The lift is the element of `Ĥ_n` over `(-1, r)`, for the reflection `r` in `e`, whose image in
`H_{n+3}` is `[e a₁ a₂ a₃]`, for the three further coordinates `a₁, a₂, a₃` in the definition of
`Ĥ_n`. That image is described without Pin groups. An element of `H_{n+3}` is central when it
commutes with the internal symmetries; central elements over the rotations of `SO(n+3)` are the
products of elements of the image of the spin group and of central internal symmetries, so their
commutators are the commutators of that image. The quarter turn in the plane of `e, a₁` and the
half turn in the plane of `a₁, a₂` have the commutator `[e a₁]`, up to a sign that the conjugate
`[a₂ a₃]` by the double transposition `e ↔ a₂`, `a₁ ↔ a₃` shares. In particular the lift is
unique.

## Main definitions

* `SymmetryType.Stabilization.lowerGroup T k`: the group `H_{n+k-1}` inside `Ĥ_{n+k}`;
  `lowerRep T k`: its homomorphism to `O(n + k - 1)`.
* `SymmetryType.Stabilization.ReflectionLift T`: the lift of the reflection, with its two
  projections; `ReflectionLift.element L k`: its image in `Ĥ_{n+k}`;
  `ReflectionLift.splitting L k`: the homomorphism `φ : H_{n+k-1} × {±1} → Ĥ_{n+k}`;
  `ReflectionLift.splittingMap L k`: the splitting map of classifying spaces.
-/

open Matrix

universe u

namespace SymmetryType.Stabilization

section Coordinates

variable (m : ℕ)

/-- The four coordinates `e, a₁, a₂, a₃` of `ℝ^{n+3}` that the splitting uses, for `n = m + 1`:
the indices `m, m + 1, m + 2, m + 3`. -/
def splittingCoord (i : Fin 4) : Fin (m + 1 + 3) :=
  ⟨m + i, by omega⟩

/-- The quarter turn `e ↦ a₁`, `a₁ ↦ -e` of `ℝ^{n+3}`. -/
def quarterTurn : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ :=
  signedPerm (Equiv.swap (splittingCoord m 0) (splittingCoord m 1))
    fun j => if (j : ℕ) = m + 1 then -1 else 1

/-- The half turn of `ℝ^{n+3}` in the plane of `a₁` and `a₂`. -/
def halfTurn : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ :=
  signedPerm 1 fun j => if (j : ℕ) = m + 1 ∨ (j : ℕ) = m + 2 then -1 else 1

/-- The double transposition `e ↔ a₂`, `a₁ ↔ a₃` of the coordinates of `ℝ^{n+3}`, of determinant
`1`. -/
def planeSwap : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ :=
  signedPerm (Equiv.swap (splittingCoord m 0) (splittingCoord m 2) *
    Equiv.swap (splittingCoord m 1) (splittingCoord m 3)) 1

/-- The reflection of `ℝ^N` in the hyperplane orthogonal to the coordinate vector of the last
index. -/
def lastReflection (N : ℕ) : orthogonalGroup (Fin N) ℝ :=
  ⟨diagonal fun i => if (i : ℕ) + 1 = N then -1 else 1, by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num⟩

/-- Adding a coordinate in front carries the reflection in the last coordinate to the reflection
in the last coordinate. -/
theorem succEmbedding_lastReflection (N : ℕ) (hN : 0 < N) :
    orthogonalGroup.succEmbedding N (lastReflection N) = lastReflection (N + 1) := by
  refine Subtype.ext ?_
  ext i j
  simp only [orthogonalGroup.coe_succEmbedding, lastReflection]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [hN.ne]
    | succ j => simp [(Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simp [diagonal_apply]

variable {m}

theorem supportedFrom_quarterTurn : SupportedFrom m (quarterTurn m) := by
  intro i j hij
  simp only [quarterTurn, signedPerm_apply, Equiv.swap_apply_def, splittingCoord, Fin.ext_iff]
  split_ifs <;> simp_all

theorem supportedFrom_halfTurn : SupportedFrom m (halfTurn m) := by
  intro i j hij
  simp only [halfTurn, signedPerm_apply, Equiv.Perm.coe_one, id_eq, Fin.ext_iff]
  split_ifs <;> simp_all; omega

theorem supportedFrom_planeSwap : SupportedFrom m (planeSwap m) := by
  intro i j hij
  simp only [planeSwap, signedPerm_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    splittingCoord, Fin.ext_iff, Pi.one_apply]
  split_ifs <;> simp_all

/-- The half turn inverts the quarter turn by conjugation. -/
theorem halfTurn_mul_quarterTurn_mul :
    halfTurn m * quarterTurn m * (halfTurn m)ᵀ = (quarterTurn m)ᵀ := by
  rw [halfTurn, quarterTurn, transpose_signedPerm, transpose_signedPerm, signedPerm_mul,
    signedPerm_mul, Equiv.swap_inv, inv_one, one_mul, mul_one]
  congr 1
  funext j
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def, splittingCoord, Fin.ext_iff]
  split_ifs <;> simp_all

/-- The commutator of the quarter turn and the half turn is the half turn in the plane of `e` and
`a₁`. -/
theorem commutator_quarterTurn_halfTurn :
    quarterTurn m * halfTurn m * (quarterTurn m)ᵀ * (halfTurn m)ᵀ =
      signedPerm 1 fun j => if (j : ℕ) = m ∨ (j : ℕ) = m + 1 then -1 else 1 := by
  rw [halfTurn, quarterTurn, transpose_signedPerm, transpose_signedPerm, signedPerm_mul,
    signedPerm_mul, signedPerm_mul, Equiv.swap_inv, inv_one, mul_one, mul_one,
    Equiv.swap_mul_self]
  congr 1
  funext j
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def, splittingCoord, Fin.ext_iff]
  split_ifs <;> simp_all

/-- The double transposition carries the half turn in the plane of `e` and `a₁` to that in the
plane of `a₂` and `a₃`. -/
theorem planeSwap_mul_signedPerm_mul :
    planeSwap m *
        (signedPerm 1 fun j => if (j : ℕ) = m ∨ (j : ℕ) = m + 1 then (-1 : ℝ) else 1) *
        (planeSwap m)ᵀ =
      signedPerm 1 fun j => if (j : ℕ) = m + 2 ∨ (j : ℕ) = m + 3 then -1 else 1 := by
  rw [planeSwap, transpose_signedPerm, signedPerm_mul, signedPerm_mul, mul_one, mul_inv_cancel]
  congr 1
  funext j
  simp only [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def, splittingCoord, Fin.ext_iff, Pi.one_apply]
  split_ifs <;> simp_all

/-- The product of the two half turns is the reflection `diag(r, -I₃)` of (3.25). -/
theorem signedPerm_mul_signedPerm_eq :
    signedPerm 1 (fun j : Fin (m + 1 + 3) => if (j : ℕ) = m ∨ (j : ℕ) = m + 1 then -1 else 1) *
        signedPerm 1 (fun j => if (j : ℕ) = m + 2 ∨ (j : ℕ) = m + 3 then -1 else 1) =
      blockDiagThree (lastReflection (m + 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (-1) := by
  rw [signedPerm_mul, mul_one, signedPerm_one]
  ext i j
  simp only [lastReflection, Equiv.Perm.coe_one, id_eq]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_castAdd_castAdd]
      simp only [diagonal_apply, Fin.ext_iff, Fin.val_castAdd]
      split_ifs <;> simp_all <;>
        first | omega | rw [if_neg (by omega), if_pos (by omega)]
    | right j =>
      rw [blockDiagThree_castAdd_natAdd, diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega)]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_natAdd_castAdd, diagonal_apply_ne _ (by simp [Fin.ext_iff]; omega)]
    | right j =>
      rw [blockDiagThree_natAdd_natAdd]
      simp only [diagonal_apply, Fin.ext_iff, Fin.val_natAdd]
      split_ifs <;> simp_all <;> omega

/-- A matrix `diag(A, I₃)` with `A` supported below `m + k` is supported below `m + k`. -/
theorem supportedBelow_blockDiagThree {k : ℕ} {A : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ}
    (hA : SupportedBelow (m + k) A) : SupportedBelow (m + k) (blockDiagThree A 1) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_castAdd_castAdd, hA i j (by simpa using hij)]
      simp [Fin.ext_iff]
    | right j =>
      rw [blockDiagThree_castAdd_natAdd, if_neg (by simp [Fin.ext_iff]; omega)]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_natAdd_castAdd, if_neg (by simp [Fin.ext_iff]; omega)]
    | right j =>
      rw [blockDiagThree_natAdd_natAdd]
      simp [Fin.ext_iff]

/-- Adding a coordinate in front shifts the support by one. -/
theorem supportedFrom_succDiag {N r : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : SupportedFrom r A) :
    SupportedFrom (r + 1) (succDiag A) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [(Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => rw [succDiag_succ_succ, hA i j (by simpa using hij)]; simp

end Coordinates

variable {m : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The group `H_{n+k-1} = ρ_{n+k}⁻¹(O(n+k-1))` inside `H_{n+k}`, for `n = m + 1`: the stabilizer
of the auxiliary direction, with `H_{n+k}` taken as the kernel of the sign in its coextension
`Ĥ_{n+k}`; see `SymmetryType.Stabilization.exists_lowerGroup_eq_stabilizer`. So it consists of the
elements of sign `1` whose matrix in `O(n + k)` is `diag(A, 1)`; its homomorphism `ρ_{n+k-1}` to
`O(n + k - 1)` is `lowerRep`, the block `A`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.63
See more: standard textbooks
Convention: `e` is the last basis vector, kept last by `A ↦ diag(1, A)`, so `O(n+k-1)` is `diag(A, 1)`, the stabilizer of `e`, conjugate to (2.18) in `O(n+k)`; `H_{n+k}` is the kernel of the sign of `Ĥ_{n+k}`, isomorphic to it over `O(n+k)` by (3.15). -/
def lowerGroup (k : ℕ) : Subgroup (T.extendedGroup k) where
  carrier := {x | (T.extendedHom k x).1 = 1 ∧
    SupportedBelow (m + k) ((T.extendedHom k x).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)}
  mul_mem' {x y} hx hy :=
    ⟨by rw [map_mul, Prod.fst_mul, hx.1, hy.1, one_mul], by
      rw [map_mul, Prod.snd_mul, Submonoid.coe_mul]; exact hx.2.mul hy.2⟩
  one_mem' := ⟨by simp, by
    rw [map_one, Prod.snd_one, OneMemClass.coe_one]; exact supportedBelow_one _⟩
  inv_mem' {x} hx := ⟨by rw [map_inv, Prod.fst_inv, hx.1, inv_one], by
    rw [map_inv, Prod.snd_inv]; exact hx.2.transpose⟩

/-- The sum over `Fin (N + 1)`, for an index type `Fin M` with `M = N + 1`, splits off the last
index. -/
theorem submatrix_castLE_mul {k : ℕ} {A B : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ}
    (hA : SupportedBelow (m + k) A) :
    (A * B).submatrix (Fin.castLE (by omega : m + k ≤ m + 1 + k))
        (Fin.castLE (by omega : m + k ≤ m + 1 + k)) =
      A.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) *
        B.submatrix (Fin.castLE (by omega : m + k ≤ m + 1 + k))
          (Fin.castLE (by omega : m + k ≤ m + 1 + k)) := by
  have h : m + 1 + k = m + k + 1 := by omega
  ext i j
  rw [submatrix_apply, mul_apply, mul_apply, ← (finCongr h.symm).sum_comp, Fin.sum_univ_castSucc]
  have h0 : A (Fin.castLE (by omega) i) (finCongr h.symm (Fin.last (m + k))) = 0 := by
    rw [hA _ _ (Or.inr (by simp)), if_neg (by simp [Fin.ext_iff]; omega)]
  rw [h0, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun l _ => rfl

/-- The homomorphism `ρ_{n+k-1} : H_{n+k-1} → O(n + k - 1)`, the block of the matrix on the
coordinates other than the auxiliary one. -/
def lowerRep (k : ℕ) : T.lowerGroup k →ₜ* orthogonalGroup (Fin (m + k)) ℝ where
  toFun x := ⟨((T.extendedHom k x.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ).submatrix
      (Fin.castLE (by omega)) (Fin.castLE (by omega)), by
    rw [mem_orthogonalGroup_iff, transpose_submatrix, ← submatrix_castLE_mul x.2.2,
      (mem_orthogonalGroup_iff _ ℝ).1 (T.extendedHom k x.1).2.2,
      submatrix_one _ (Fin.castLE_injective _)]⟩
  map_one' := Subtype.ext (by simp [submatrix_one _ (Fin.castLE_injective _)])
  map_mul' x y := Subtype.ext (by
    simp only [Subgroup.coe_mul, map_mul, Prod.snd_mul, Submonoid.coe_mul]
    exact submatrix_castLE_mul x.2.2)
  continuous_toFun := Continuous.subtype_mk (Continuous.matrix_submatrix
    (continuous_subtype_val.comp (continuous_snd.comp
      ((T.continuous_extendedHom k).comp continuous_subtype_val))) _ _) _

/-- The lift of the reflection `r` in the auxiliary direction `e`: the element `ĥ` of `Ĥ_n` with
`ρ̂_n(ĥ) = (-1, r)` whose image `φ_n(ĥ)` in `H_{n+3}` is `[e a₁ a₂ a₃]`; it is the element that
(3.25) describes in `Spin_{n+3} × K / ⟨(-1, k₀)⟩`
(`SymmetryType.Stabilization.ReflectionLift.eq_lift_iff`). Here `[e a₁ a₂ a₃]` is `c (p c p⁻¹)`
for the commutator `c` of central lifts of the quarter turn `e ↦ a₁` and of the half turn in the
plane of `a₁, a₂`, and a central lift `p` of the double transposition `e ↔ a₂`, `a₁ ↔ a₃`, central
meaning that it commutes with the internal symmetries. Every stabilization has exactly one
(`SymmetryType.Stabilization.existsUnique_splitting`).

See more: freed-hopkins-reflection-positivity-invertible-phases p.23
Convention: `σ = r` reflects in the hyperplane orthogonal to the last basis vector `e`, lifted to Pin⁺ by `+e`, so (3.25)'s element maps to `[e a₁ a₂ a₃]`, new coordinates `aᵢ`. Pin-free: central over rotations is spin × central internal, so `c = ±[e a₁]` and `p c p⁻¹ = ±[a₂ a₃]`, with the same sign. -/
structure ReflectionLift where
  /-- The element `ĥ` of the extended group. -/
  lift : T.extendedGroup 0
  extendedHom_lift : T.extendedHom 0 lift = (-1, lastReflection (m + 1))
  exists_extendedFst_lift : ∃ x y p : T.group 3,
    ((T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m ∧
      (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m ∧
      (T.ρ 3 p : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m) ∧
    ((T.ρ 3).CentralisesKer x ∧ (T.ρ 3).CentralisesKer y ∧ (T.ρ 3).CentralisesKer p) ∧
    T.extendedFst 0 lift = x * y * x⁻¹ * y⁻¹ * (p * (x * y * x⁻¹ * y⁻¹) * p⁻¹)

namespace ReflectionLift

variable {T}

/-- The matrix of the inverse of an element is the transpose of its matrix. -/
theorem coe_ρ_inv (k : ℕ) (g : T.group k) :
    (T.ρ k g⁻¹ : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) = (T.ρ k g).1ᵀ := by
  rw [map_inv]
  rfl

variable {x y p : T.group 3}

/-- The commutator of lifts of the quarter turn and the half turn lies over the half turn in the
plane of `e` and `a₁`. -/
theorem ρ_commutator
    (hx : (T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m)
    (hy : (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m) :
    (T.ρ 3 (x * y * x⁻¹ * y⁻¹) : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) =
      signedPerm 1 fun j => if (j : ℕ) = m ∨ (j : ℕ) = m + 1 then -1 else 1 := by
  simp only [map_mul, Submonoid.coe_mul, coe_ρ_inv, hx, hy]
  exact commutator_quarterTurn_halfTurn

/-- The conjugate of that commutator by a lift of the double transposition lies over the half turn
in the plane of `a₂` and `a₃`. -/
theorem ρ_conj_commutator
    (hx : (T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m)
    (hy : (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m)
    (hp : (T.ρ 3 p : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m) :
    (T.ρ 3 (p * (x * y * x⁻¹ * y⁻¹) * p⁻¹) : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) =
      signedPerm 1 fun j => if (j : ℕ) = m + 2 ∨ (j : ℕ) = m + 3 then -1 else 1 := by
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_ρ_inv, hp, ρ_commutator hx hy]
  exact planeSwap_mul_signedPerm_mul

/-- The product of the commutator and of its conjugate lies over `diag(r, -I₃)`. -/
theorem ρ_commutator_mul_conj
    (hx : (T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m)
    (hy : (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m)
    (hp : (T.ρ 3 p : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m) :
    T.ρ 3 (x * y * x⁻¹ * y⁻¹ * (p * (x * y * x⁻¹ * y⁻¹) * p⁻¹)) =
      signBlock (m + 1) (-1, lastReflection (m + 1)) := by
  refine Subtype.ext ?_
  rw [map_mul, Submonoid.coe_mul, ρ_commutator hx hy, ρ_conj_commutator hx hy hp, coe_signBlock]
  simpa using signedPerm_mul_signedPerm_eq

/-- The lift of the reflection given by central lifts of the three rotations. -/
def ofLifts (x y p : T.group 3)
    (hx : (T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m)
    (hy : (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m)
    (hp : (T.ρ 3 p : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m)
    (cx : (T.ρ 3).CentralisesKer x) (cy : (T.ρ 3).CentralisesKer y)
    (cp : (T.ρ 3).CentralisesKer p) : T.ReflectionLift where
  lift := ⟨(x * y * x⁻¹ * y⁻¹ * (p * (x * y * x⁻¹ * y⁻¹) * p⁻¹), -1, lastReflection (m + 1)),
    ρ_commutator_mul_conj hx hy hp⟩
  extendedHom_lift := rfl
  exists_extendedFst_lift := ⟨x, y, p, ⟨hx, hy, hp⟩, ⟨cx, cy, cp⟩, rfl⟩

/-- Two lifts of the reflection are equal: neither depends on the choice of the three central
lifts of rotations. -/
theorem lift_eq (L L' : T.ReflectionLift) : L.lift = L'.lift := by
  obtain ⟨x, y, p, ⟨hx, hy, hp⟩, ⟨cx, cy, cp⟩, h⟩ := L.exists_extendedFst_lift
  obtain ⟨x', y', p', ⟨hx', hy', hp'⟩, ⟨cx', cy', cp'⟩, h'⟩ := L'.exists_extendedFst_lift
  have hc : x' * y' * x'⁻¹ * y'⁻¹ = x * y * x⁻¹ * y⁻¹ :=
    MonoidHom.commutator_eq_of_apply_eq cx cx' cy' (Subtype.ext (hx'.trans hx.symm))
      (Subtype.ext (hy'.trans hy.symm))
  have hpc : p' * (x * y * x⁻¹ * y⁻¹) * p'⁻¹ = p * (x * y * x⁻¹ * y⁻¹) * p⁻¹ :=
    MonoidHom.conj_eq_of_apply_eq (((cx.mul cy).mul cx.inv).mul cy.inv)
      (Subtype.ext (hp'.trans hp.symm))
  exact T.extendedFst_injective 0 (by rw [h, h', hc, hpc])

/-- The lift of the reflection is unique. -/
instance : Subsingleton T.ReflectionLift := by
  refine ⟨fun L L' => ?_⟩
  have he := lift_eq L L'
  cases L
  cases L'
  cases he
  rfl

variable (L : T.ReflectionLift)

/-- The image of the lift of the reflection in `Ĥ_{n+k}`. -/
def element : ∀ k, T.extendedGroup k
  | 0 => L.lift
  | k + 1 => T.extendedIncl k (element k)

theorem extendedHom_element : ∀ k, T.extendedHom k (L.element k) =
    (-1, lastReflection (m + 1 + k))
  | 0 => L.extendedHom_lift
  | k + 1 => by
    rw [element, T.extendedHom_extendedIncl, extendedHom_element k,
      succEmbedding_lastReflection _ (by omega)]
    rfl

/-- The images of the three lifts in `H_{n+k+3}` are central and act on the last four coordinates
alone. -/
theorem exists_lifts : ∀ k, ∃ x y p : T.group (k + 3),
    ((T.ρ (k + 3)).CentralisesKer x ∧ (T.ρ (k + 3)).CentralisesKer y ∧
      (T.ρ (k + 3)).CentralisesKer p) ∧
    (SupportedFrom (m + k) (T.ρ (k + 3) x).1 ∧ SupportedFrom (m + k) (T.ρ (k + 3) y).1 ∧
      SupportedFrom (m + k) (T.ρ (k + 3) p).1) ∧
    T.extendedFst k (L.element k) =
      x * y * x⁻¹ * y⁻¹ * (p * (x * y * x⁻¹ * y⁻¹) * p⁻¹)
  | 0 => by
    obtain ⟨x, y, p, ⟨hx, hy, hp⟩, hc, he⟩ := L.exists_extendedFst_lift
    exact ⟨x, y, p, hc, ⟨by rw [hx]; exact supportedFrom_quarterTurn,
      by rw [hy]; exact supportedFrom_halfTurn, by rw [hp]; exact supportedFrom_planeSwap⟩, he⟩
  | k + 1 => by
    obtain ⟨x, y, p, ⟨hx, hy, hp⟩, ⟨sx, sy, sp⟩, he⟩ := exists_lifts k
    have hc : ∀ a, (T.ρ (k + 3)).CentralisesKer a →
        (T.ρ (k + 1 + 3)).CentralisesKer (T.incl (k + 3) a) := fun a ha z hz => by
      obtain ⟨w, hw, rfl⟩ := T.exists_incl_eq_of_ρ_eq_one (k + 3) hz
      exact (ha w hw).map (T.incl (k + 3))
    have hs : ∀ a, SupportedFrom (m + k) (T.ρ (k + 3) a).1 →
        SupportedFrom (m + (k + 1)) (T.ρ (k + 1 + 3) (T.incl (k + 3) a)).1 := fun a ha => by
      show SupportedFrom (m + k + 1) (T.ρ (k + 3 + 1) (T.incl (k + 3) a)).1
      rw [T.ρ_incl]
      exact supportedFrom_succDiag ha
    refine ⟨T.incl (k + 3) x, T.incl (k + 3) y, T.incl (k + 3) p,
      ⟨hc x hx, hc y hy, hc p hp⟩, ⟨hs x sx, hs y sy, hs p sp⟩, ?_⟩
    rw [element, T.extendedFst_extendedIncl, he]
    simp only [map_mul, map_inv]

/-- The lift of the reflection is an involution. -/
theorem element_mul_self (k : ℕ) : L.element k * L.element k = 1 := by
  induction k with
  | zero =>
    obtain ⟨x, y, p, ⟨hx, hy, hp⟩, ⟨cx, cy, cp⟩, he'⟩ := L.exists_extendedFst_lift
    refine T.extendedFst_injective 0 ?_
    rw [element, map_mul, map_one, he']
    set c := x * y * x⁻¹ * y⁻¹ with hc
    have hcK : T.ρ 3 (c * c) = 1 := Subtype.ext (by
      rw [map_mul, Submonoid.coe_mul, hc, ρ_commutator hx hy, signedPerm_mul, mul_one, signedPerm_one,
        OneMemClass.coe_one, ← diagonal_one]
      congr 1
      funext j
      simp only [Equiv.Perm.coe_one, id_eq]
      split_ifs <;> simp_all)
    have hflip : y * c * y⁻¹ = c⁻¹ := by
      have hρ : T.ρ 3 (y * x * y⁻¹) = T.ρ 3 x⁻¹ := Subtype.ext (by
        simp only [map_mul, Submonoid.coe_mul, coe_ρ_inv, hx, hy]
        exact halfTurn_mul_quarterTurn_mul)
      obtain ⟨w, hw, he⟩ := MonoidHom.exists_eq_mul_ker hρ
      have hwx : Commute x⁻¹ w := cx.inv w hw
      have hwy : Commute y w := cy w hw
      calc y * c * y⁻¹
          = (y * x * y⁻¹) * y * (y * x * y⁻¹)⁻¹ *
              y⁻¹ := by rw [hc]; group
        _ = x⁻¹ * (w * y) * (x⁻¹ * w)⁻¹ * y⁻¹ := by rw [he]; group
        _ = x⁻¹ * (y * w) * (x⁻¹ * w)⁻¹ * y⁻¹ := by rw [hwy.eq]
        _ = x⁻¹ * (y * x * y⁻¹) := by group
        _ = x⁻¹ * (x⁻¹ * w) := by rw [he]
        _ = (x⁻¹ * w) * x⁻¹ := by rw [← mul_assoc, mul_assoc x⁻¹ w, ← hwx.eq,
              mul_assoc]
        _ = (y * x * y⁻¹) * x⁻¹ := by rw [he]
        _ = c⁻¹ := by rw [hc]; group
    have hsq : c * c * (c * c) = 1 := by
      have h := cy _ hcK
      have : c⁻¹ * c⁻¹ = c * c := by
        rw [← hflip]
        calc y * c * y⁻¹ * (y * c * y⁻¹) = y * (c * c) * y⁻¹ := by
              group
          _ = c * c := by rw [h.eq]; group
      calc c * c * (c * c) = c * c * (c⁻¹ * c⁻¹) := by rw [this]
        _ = 1 := by group
    have hconj : (p * c * p⁻¹) * c * (p * c * p⁻¹)⁻¹ = c := by
      refine MonoidHom.conj_commutator cx cy ?_ ?_
      · refine Subtype.ext ?_
        simp only [Submonoid.coe_mul, hc, ρ_conj_commutator hx hy hp, hx, quarterTurn,
          signedPerm_mul, one_mul, mul_one]
        congr 1
        funext j
        simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def, splittingCoord, Fin.ext_iff]
        split_ifs <;> simp_all
      · refine Subtype.ext ?_
        simp only [Submonoid.coe_mul, hc, ρ_conj_commutator hx hy hp, hy, halfTurn,
          signedPerm_mul, one_mul]
        congr 1
        funext j
        simp only [Equiv.Perm.coe_one, id_eq]
        exact mul_comm _ _
    have hcd : Commute (p * c * p⁻¹) c := mul_inv_eq_iff_eq_mul.1 hconj
    have hd : (p * c * p⁻¹) * (p * c * p⁻¹) = c * c := by
      calc p * c * p⁻¹ * (p * c * p⁻¹) = p * (c * c) * p⁻¹ := by
            group
        _ = c * c := by rw [(cp _ hcK).eq]; group
    rw [hcd.mul_mul_mul_comm, hd, hsq]
  | succ k ih => rw [element, ← map_mul, ih, map_one]

/-- The lift of the reflection commutes with `H_{n+k-1}`. -/
theorem commute_element (k : ℕ) (g : T.lowerGroup k) :
    Commute (g : T.extendedGroup k) (L.element k) := by
  obtain ⟨x, y, p, ⟨hx, hy, hp⟩, ⟨sx, sy, sp⟩, he⟩ := L.exists_lifts k
  have hg : SupportedBelow (m + k) (T.ρ (k + 3) (T.extendedFst k g.1)).1 := by
    rw [T.ρ_extendedFst, coe_signBlock, g.2.1]
    simpa using supportedBelow_blockDiagThree g.2.2
  have hcomm : ∀ a, SupportedFrom (m + k) (T.ρ (k + 3) a).1 →
      Commute (T.ρ (k + 3) (T.extendedFst k g.1)) (T.ρ (k + 3) a) := fun a ha =>
    Subtype.ext (hg.commute ha)
  refine T.extendedFst_injective k ?_
  rw [map_mul, map_mul, he]
  set γ := T.extendedFst k g.1 with hγ
  set c := x * y * x⁻¹ * y⁻¹ with hc
  have h1 : γ * c * γ⁻¹ = c := MonoidHom.conj_commutator hx hy (hcomm x sx) (hcomm y sy)
  have hcK : (T.ρ (k + 3)).CentralisesKer c := ((hx.mul hy).mul hx.inv).mul hy.inv
  have h2 : γ * (p * c * p⁻¹) * γ⁻¹ = p * c * p⁻¹ := by
    calc γ * (p * c * p⁻¹) * γ⁻¹
        = (γ * p * γ⁻¹) * (γ * c * γ⁻¹) * (γ * p * γ⁻¹)⁻¹ := by group
      _ = (γ * p * γ⁻¹) * c * (γ * p * γ⁻¹)⁻¹ := by rw [h1]
      _ = p * c * p⁻¹ := MonoidHom.conj_eq_of_apply_eq hcK (by
          rw [map_mul, map_mul, map_inv, (hcomm p sp).eq, mul_inv_cancel_right])
  calc γ * (c * (p * c * p⁻¹)) = (γ * c * γ⁻¹) * (γ * (p * c * p⁻¹) * γ⁻¹) * γ := by group
    _ = c * (p * c * p⁻¹) * γ := by rw [h1, h2]

/-- The homomorphism `{±1} → Ĥ_{n+k}` that takes `-1` to the lift of the reflection. -/
def signHom (k : ℕ) : ℤˣ →* T.extendedGroup k where
  toFun s := if s = 1 then 1 else L.element k
  map_one' := if_pos rfl
  map_mul' s t := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [show (-1 : ℤˣ) ≠ 1 by decide, L.element_mul_self]

theorem signHom_neg_one (k : ℕ) : L.signHom k (-1) = L.element k := by
  show (if (-1 : ℤˣ) = 1 then 1 else L.element k) = L.element k
  exact if_neg (by decide)

/-- The splitting homomorphism `φ : H_{n+k-1} × {±1} → Ĥ_{n+k}` of §8.1.1: on the first factor
the inclusion of the stabilizer `H_{n+k-1}` of the auxiliary direction, with `φ(1, -1)` the lift
`ε` of the reflection in that direction. Every stabilization has exactly one such lift, and `φ` is
the only continuous homomorphism with these values
(`SymmetryType.Stabilization.existsUnique_splitting`). It is the middle vertical homomorphism of the
diagram (3.31).

See more: freed-hopkins-reflection-positivity-invertible-phases p.63
See more: standard textbooks
Convention: `ε` is the argument `L`, the lift by `+e`: every stabilization has exactly one (`nonempty_unique_reflectionLift`), so `φ` is canonical. The auxiliary direction, any by (3.25), is the last coordinate, kept last by `A ↦ diag(1, A)`. The properties of `φ` in Proposition 3.30 are theorems about it. -/
def splitting (k : ℕ) : T.lowerGroup k × ℤˣ →ₜ* T.extendedGroup k where
  toFun p := p.1.1 * L.signHom k p.2
  map_one' := by simp
  map_mul' p q := by
    have h : Commute (q.1 : T.extendedGroup k) (L.signHom k p.2) := by
      rcases Int.units_eq_one_or p.2 with h | h <;> rw [h]
      · simp
      · rw [L.signHom_neg_one]; exact L.commute_element k q.1
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    exact h.mul_mul_mul_comm p.1.1 (L.signHom k q.2)
  continuous_toFun := by
    refine (continuous_subtype_val.comp continuous_fst).mul ?_
    exact (continuous_of_discreteTopology (f := L.signHom k)).comp continuous_snd

/-- The splitting map `Bφ : BH_{n+k-1} × B{±1} → BĤ_{n+k}`, the map of classifying spaces
induced by the splitting homomorphism.

See more: freed-hopkins-reflection-positivity-invertible-phases p.63
See more: freed-hopkins-reflection-positivity-invertible-phases p.25
See more: freed-hopkins-reflection-positivity-invertible-phases p.63
Convention: classifying spaces are Milnor's, `B(H_{n+k-1} × {±1})` the model of `BH_{n+k-1} × B{±1}`; the auxiliary direction is the last coordinate; `ε` is the argument `L`, the lift by `+e`, of which every stabilization has exactly one, so that the map is canonical. -/
noncomputable def splittingMap (k : ℕ) :
    C(MilnorJoin.Base (T.lowerGroup k × ℤˣ), MilnorJoin.Base (T.extendedGroup k)) where
  toFun := Quotient.lift (MilnorJoin.proj _ ∘ MilnorJoin.mapFun (L.splitting k).toMonoidHom)
    fun x y h => by
      obtain ⟨g, rfl⟩ : ∃ g, g • y = x := h
      exact Quotient.sound ⟨L.splitting k g, (MilnorJoin.mapFun_smul _ g y).symm⟩
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (MilnorJoin.continuous_mapFun (L.splitting k).continuous_toFun))

end ReflectionLift

end SymmetryType.Stabilization

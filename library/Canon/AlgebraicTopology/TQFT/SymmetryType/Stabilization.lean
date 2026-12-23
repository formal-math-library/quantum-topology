/-
Stabilizations of a symmetry type: towers of groups over the tower of orthogonal groups, their
stable symmetry group and its homomorphism to the stable orthogonal group.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Stabilizations of a symmetry type and the stable symmetry group

The orthogonal group `O(m)` is a subgroup of `O(m + 1)` through the block embedding
`A ↦ diag(1, A)`.  A stabilization of a symmetry type `(H_n, ρ_n)` in dimension `n` extends it to
all dimensions `m ≥ n`: it consists of compact Lie groups `H_m` with homomorphisms
`ρ_m : H_m → O(m)` whose images contain `SO(m)`, and of homomorphisms `i_m : H_m → H_{m+1}` over
the block embeddings, such that every square

```
H_m  ──i_m──▶  H_{m+1}
 │ρ_m            │ρ_{m+1}
 ▼               ▼
O(m) ─────────▶ O(m + 1)
```

is a pullback.  Freed and Hopkins prove that a stabilization exists for `n ≥ 3`.

A stabilization is a sequence of groups `H_n → H_{n+1} → H_{n+2} → ⋯` over the sequence
`O(n) → O(n + 1) → O(n + 2) → ⋯` of orthogonal groups.  The colimit of the first sequence is the
stable symmetry group `H`, the colimit of the second one is the stable orthogonal group `O`, and
the homomorphisms `ρ_m` induce the stable homomorphism `ρ : H → O`.  The pair `(H, ρ)` does not
depend on the dimension in which the symmetry type is given, and it is used in its place.  Both
colimits are colimits of groups, and they carry the colimit topology: a subset is open when its
preimages in all the groups of the sequence are open.  The stable homomorphism is continuous.

## Main definitions

* `Matrix.succDiag A`: the block matrix `diag(1, A)`.
* `Matrix.orthogonalGroup.succEmbedding n`: the embedding `O(n) → O(n + 1)`, `A ↦ diag(1, A)`.
* `SymmetryType.Stabilization S`: the stabilizations of the symmetry type `S`.
* `Matrix.orthogonalGroup.Stable`: the stable orthogonal group `O`, the colimit of the groups
  `O(m)` along the block embeddings `A ↦ diag(1, A)`.
* `Matrix.orthogonalGroup.toStable m`: the homomorphism `O(m) → O`.
* `SymmetryType.Stabilization.stableGroup T`: the stable symmetry group `H`.
* `SymmetryType.Stabilization.toStableGroup T k`: the homomorphism `H_{n+k} → H`.
* `SymmetryType.Stabilization.stableHom T`: the stable homomorphism `ρ : H → O`, a continuous
  homomorphism.
-/

open Matrix

universe u

namespace Matrix

/-- The block matrix `diag(1, A)` of size `n + 1`, for a square matrix `A` of size `n`: the row
of index `0` is the first basis vector, and the row of index `i + 1` is `0` followed by the row
of index `i` of `A`.  The new coordinate is the first one. -/
def succDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 1)
    fun i => Fin.cons (α := fun _ => ℝ) 0 (A i))

section succDiag

variable {n : ℕ}

@[simp]
theorem succDiag_zero_zero (A : Matrix (Fin n) (Fin n) ℝ) : succDiag A 0 0 = 1 := by
  simp [succDiag]

@[simp]
theorem succDiag_zero_succ (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    succDiag A 0 j.succ = 0 := by
  simp [succDiag, Fin.succ_ne_zero]

@[simp]
theorem succDiag_succ_zero (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    succDiag A i.succ 0 = 0 := by
  simp [succDiag]

@[simp]
theorem succDiag_succ_succ (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    succDiag A i.succ j.succ = A i j := by
  simp [succDiag]

theorem succDiag_one : succDiag (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [(Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simp [Matrix.one_apply]

theorem succDiag_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    succDiag (A * B) = succDiag A * succDiag B := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem succDiag_transpose (A : Matrix (Fin n) (Fin n) ℝ) : succDiag Aᵀ = (succDiag A)ᵀ := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp
  | succ i =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp

end succDiag

/-- The block embedding `O(n) → O(n + 1)` of orthogonal groups, `A ↦ diag(1, A)`.  Its image is
the group of the orthogonal matrices of size `n + 1` that fix the first basis vector. -/
def orthogonalGroup.succEmbedding (n : ℕ) :
    orthogonalGroup (Fin n) ℝ →* orthogonalGroup (Fin (n + 1)) ℝ where
  toFun A := ⟨succDiag (A : Matrix (Fin n) (Fin n) ℝ), by
    rw [mem_orthogonalGroup_iff, ← succDiag_transpose, ← succDiag_mul,
      (mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2, succDiag_one]⟩
  map_one' := Subtype.ext succDiag_one
  map_mul' A B := Subtype.ext (succDiag_mul _ _)

@[simp]
theorem orthogonalGroup.coe_succEmbedding {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) :
    (orthogonalGroup.succEmbedding n A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      succDiag (A : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

end Matrix

namespace SymmetryType

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H]

/-- A **stabilization** of the symmetry type `(H, ρ)` in dimension `n`: the diagram (2.20) of
Freed–Hopkins, whose existence for `n ≥ 3` is their Theorem 2.19 and which they take as given in
low dimensions.  The stabilizations of `S` are exactly these diagrams of compact Lie groups with
pullback squares, with `H_{m+1}` acting transitively on the `m`-sphere for `m ≥ 1`
(`SymmetryType.Stabilization.bijOn_diagram`).  For `n ≥ 3` a stabilization exists
(`FurtherNotions.nonempty_stabilization`) and is unique up to isomorphism
(`FurtherNotions.exists_stabilization_isomorphism`).  For `m ≥ 1` the quotient `H_{m+1} / H_m` is the
unit sphere of `ℝ^{m+1}` (`SymmetryType.Stabilization.exists_quotient_homeomorph_sphere`).

Convention: the notion is the diagram (2.20) of Theorem 2.19 with pullback squares, as data, indexed by `k = m - n`, with an isomorphism of the given group to H_n; compact Lie: compact, faithful in some GL(N, ℂ); each image contains SO(n + k), as in Definition 2.4 and Remark 2.23 (the constant tower fails). 

It consists of

* for every `k`, a compact Lie group `H_{n+k}` and a continuous homomorphism
  `ρ_{n+k} : H_{n+k} → O(n + k)` whose image contains `SO(n + k)`,
* an isomorphism of topological groups from `H` to `H_n` that carries `ρ` to `ρ_n`,
* for every `k`, a continuous homomorphism `i_{n+k} : H_{n+k} → H_{n+k+1}`,

such that `ρ_{n+k+1} ∘ i_{n+k}` is `ρ_{n+k}` followed by the block embedding `A ↦ diag(1, A)` of
`O(n + k)` in `O(n + k + 1)`, and such that each of these commuting squares is a pullback: for
`g` in `H_{n+k+1}` and `A` in `O(n + k)` with `ρ_{n+k+1}(g) = diag(1, A)` there is exactly one
`h` in `H_{n+k}` with `i_{n+k}(h) = g` and `ρ_{n+k}(h) = A`.

The compact groups with a faithful representation, of which the code speaks, are the compact Lie
groups (`LieGroup.exists_lieGroup_iff_exists_injective`).  Only the given pair `(H, ρ)` is asked to
be a symmetry type: no Lorentzian real form is asked of the pairs `(H_{n+k}, ρ_{n+k})`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.14
See more: freed-hopkins-reflection-positivity-invertible-phases p.13 -/
structure Stabilization (S : SymmetryType n H) where
  /-- The group `H_{n+k}`. -/
  (group : ℕ → Type u)
  /-- The group structure of `H_{n+k}`. -/
  [instGroup : ∀ k, Group (group k)]
  /-- The topology of `H_{n+k}`. -/
  [instTopologicalSpace : ∀ k, TopologicalSpace (group k)]
  /-- The homomorphism `ρ_{n+k} : H_{n+k} → O(n + k)`. -/
  (ρ : ∀ k, MonoidHom (group k) (orthogonalGroup (Fin (n + k)) ℝ))
  /-- The identification of the given group `H` with `H_n`. -/
  equiv : H ≃* group 0
  /-- The homomorphism `i_{n+k} : H_{n+k} → H_{n+k+1}`. -/
  (incl : ∀ k, MonoidHom (group k) (group (k + 1)))
  /-- The identification of `H` with `H_n` carries `ρ` to `ρ_n`. -/
  ρ_equiv : ∀ h, ρ 0 (equiv h) = S.ρ h
  /-- The squares commute: `ρ_{n+k+1} ∘ i_{n+k}` is `ρ_{n+k}` followed by `A ↦ diag(1, A)`. -/
  ρ_incl : ∀ k h, ρ (k + 1) (incl k h) = orthogonalGroup.succEmbedding (n + k) (ρ k h)
  /-- The squares are pullbacks. -/
  existsUnique_incl_eq : ∀ k (g : group (k + 1)) (A : orthogonalGroup (Fin (n + k)) ℝ),
    ρ (k + 1) g = orthogonalGroup.succEmbedding (n + k) A →
      ∃! h, incl k h = g ∧ ρ k h = A
  /-- The group operations of `H_{n+k}` are continuous. -/
  isTopologicalGroup : ∀ k, IsTopologicalGroup (group k)
  /-- The group `H_{n+k}` is compact. -/
  compactSpace : ∀ k, CompactSpace (group k)
  /-- The group `H_{n+k}` has a faithful continuous complex representation of finite dimension. -/
  exists_faithful : ∀ k, ∃ (N : ℕ) (f : group k →* GL (Fin N) ℂ),
    Continuous f ∧ Function.Injective f
  /-- The homomorphisms `ρ_{n+k}` are continuous. -/
  continuous_ρ : ∀ k, Continuous (ρ k)
  /-- The image of `ρ_{n+k}` contains the special orthogonal group. -/
  specialOrthogonal_le : ∀ k, ∀ A ∈ specialOrthogonalGroup (Fin (n + k)) ℝ,
    ∃ h, (ρ k h : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) = A
  /-- The identification of `H` with `H_n` is continuous. -/
  continuous_equiv : Continuous equiv
  /-- The homomorphisms `i_{n+k}` are continuous. -/
  continuous_incl : ∀ k, Continuous (incl k)

namespace Stabilization

variable {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ)

instance instGroupGroup : Group (T.group k) :=
  T.instGroup k

instance instTopologicalSpaceGroup : TopologicalSpace (T.group k) :=
  T.instTopologicalSpace k

instance instIsTopologicalGroupGroup : IsTopologicalGroup (T.group k) :=
  T.isTopologicalGroup k

instance instCompactSpaceGroup : CompactSpace (T.group k) :=
  T.compactSpace k

end Stabilization

end SymmetryType

namespace Matrix.orthogonalGroup

/-- The block embedding `O(i) → O(j)`, `A ↦ diag(1, …, 1, A)`, for `i ≤ j`: the composite of the
block embeddings `A ↦ diag(1, A)` of `O(k)` in `O(k + 1)` for `i ≤ k < j`. -/
def succEmbeddingLE (i j : ℕ) (h : i ≤ j) :
    orthogonalGroup (Fin i) ℝ →* orthogonalGroup (Fin j) ℝ :=
  Nat.leRecOn (C := fun j => orthogonalGroup (Fin i) ℝ →* orthogonalGroup (Fin j) ℝ) h
    (fun {k} g => (succEmbedding k).comp g) (MonoidHom.id _)

theorem succEmbeddingLE_self (i : ℕ) : succEmbeddingLE i i le_rfl = MonoidHom.id _ :=
  Nat.leRecOn_self _

theorem succEmbeddingLE_succ {i j : ℕ} (h : i ≤ j) :
    succEmbeddingLE i (j + 1) (h.trans (Nat.le_succ j)) =
      (succEmbedding j).comp (succEmbeddingLE i j h) :=
  Nat.leRecOn_succ h _

instance : DirectedSystem (fun m => orthogonalGroup (Fin m) ℝ)
    fun _ _ h => succEmbeddingLE _ _ h where
  map_self i x := by rw [succEmbeddingLE_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [succEmbeddingLE_self]; rfl
    | succ k hjk ih => simp_all [succEmbeddingLE_succ hjk, succEmbeddingLE_succ (hij.trans hjk)]

/-- The stable orthogonal group `O`: the colimit of the groups `O(m)`, `m ≥ 0`, along the block
embeddings `A ↦ diag(1, A)` of `O(m)` in `O(m + 1)`.  Its elements are the classes of orthogonal
matrices of all sizes, a matrix `A` being identified with `diag(1, A)`.  Reversing the order of
the coordinates identifies it with the group `StableOrthogonalGroup`, the colimit along
the block embeddings `A ↦ diag(A, 1)`. -/
def Stable : Type :=
  DirectLimit (fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE

noncomputable instance instGroupStable : Group Stable :=
  inferInstanceAs (Group (DirectLimit (fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE))

/-- The canonical homomorphism `O(m) → O` to the stable orthogonal group, which sends a matrix to
its class. -/
noncomputable def toStable (m : ℕ) : orthogonalGroup (Fin m) ℝ →* Stable where
  toFun A := (⟦⟨m, A⟩⟧ : DirectLimit (fun m => orthogonalGroup (Fin m) ℝ) succEmbeddingLE)
  map_one' := (DirectLimit.one_def (f := succEmbeddingLE) m).symm
  map_mul' A B := (DirectLimit.mul_def (f := succEmbeddingLE) m A B).symm

/-- The colimit topology of the stable orthogonal group: the finest topology for which the
homomorphisms `O(m) → O` are continuous.  A subset is open when its preimages in all the groups
`O(m)` are open. -/
noncomputable instance instTopologicalSpaceStable : TopologicalSpace Stable :=
  ⨆ m, TopologicalSpace.coinduced (toStable m) inferInstance

theorem continuous_toStable (m : ℕ) : Continuous (toStable m) :=
  continuous_iSup_rng continuous_coinduced_rng

end Matrix.orthogonalGroup

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The homomorphism `H_{n+i} → H_{n+j}` of a stabilization, for `i ≤ j`: the composite of the
homomorphisms `i_m : H_m → H_{m+1}` for `n + i ≤ m < n + j`. -/
def inclLE (i j : ℕ) (h : i ≤ j) : T.group i →* T.group j :=
  Nat.leRecOn (C := fun j => T.group i →* T.group j) h
    (fun {k} g => (T.incl k).comp g) (MonoidHom.id _)

theorem inclLE_self (i : ℕ) : T.inclLE i i le_rfl = MonoidHom.id _ :=
  Nat.leRecOn_self _

theorem inclLE_succ {i j : ℕ} (h : i ≤ j) :
    T.inclLE i (j + 1) (h.trans (Nat.le_succ j)) = (T.incl j).comp (T.inclLE i j h) :=
  Nat.leRecOn_succ h _

instance : DirectedSystem T.group fun _ _ h => T.inclLE _ _ h where
  map_self i x := by rw [inclLE_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [inclLE_self]; rfl
    | succ k hjk ih => simp_all [T.inclLE_succ hjk, T.inclLE_succ (hij.trans hjk)]

/-- The colimit topology of the colimit of the groups `H_n → H_{n+1} → H_{n+2} → ⋯` of a
stabilization: the finest topology for which the maps from the groups `H_{n+k}` to the colimit are
continuous.  A subset is open when its preimages in all the groups `H_{n+k}` are open. -/
@[instance_reducible]
noncomputable def colimitTopology : TopologicalSpace (DirectLimit T.group T.inclLE) :=
  ⨆ k, TopologicalSpace.coinduced
    (fun h : T.group k => (⟦⟨k, h⟩⟧ : DirectLimit T.group T.inclLE)) inferInstance

/-- The **stable symmetry group** `H` of a stabilization `(H_m, ρ_m, i_m)` of a symmetry type in
dimension `n`: the colimit of the sequence of groups `H_n → H_{n+1} → H_{n+2} → ⋯` along the
homomorphisms `i_m`.  Its elements are the classes of the elements of the groups `H_m`, an
element of `H_m` being identified with its image under `i_m`.

It is a group, with the colimit topology: a subset is open when its preimages in all the groups
`H_m` are open.

See more: freed-hopkins-reflection-positivity-invertible-phases p.14
See more: freed-hopkins-reflection-positivity-invertible-phases p.14
See more: freed-hopkins-reflection-positivity-invertible-phases p.13
Convention: the colimit is the colimit of the groups, with the colimit topology of the underlying spaces. -/
def stableGroup : Type u :=
  (@TopCat.of (DirectLimit T.group T.inclLE) T.colimitTopology : TopCat.{u})

noncomputable instance instGroupStableGroup : Group T.stableGroup :=
  inferInstanceAs (Group (DirectLimit T.group T.inclLE))

/-- The canonical homomorphism `H_{n+k} → H` from a group of a stabilization to the stable
symmetry group, which sends an element to its class. -/
noncomputable def toStableGroup (k : ℕ) : T.group k →* T.stableGroup where
  toFun h := (⟦⟨k, h⟩⟧ : DirectLimit T.group T.inclLE)
  map_one' := (DirectLimit.one_def (f := T.inclLE) k).symm
  map_mul' a b := (DirectLimit.mul_def (f := T.inclLE) k a b).symm

/-- The topology of the stable symmetry group is the colimit topology: the finest topology for
which the homomorphisms `H_{n+k} → H` are continuous. -/
noncomputable instance instTopologicalSpaceStableGroup : TopologicalSpace T.stableGroup :=
  T.colimitTopology

theorem continuous_toStableGroup (k : ℕ) : Continuous (T.toStableGroup k) :=
  continuous_iSup_rng continuous_coinduced_rng

theorem ρ_inclLE {i j : ℕ} (h : i ≤ j) (x : T.group i) :
    T.ρ j (T.inclLE i j h x) =
      orthogonalGroup.succEmbeddingLE (n + i) (n + j) (Nat.add_le_add_left h n) (T.ρ i x) := by
  induction j, h using Nat.le_induction with
  | base => rw [inclLE_self, orthogonalGroup.succEmbeddingLE_self]; rfl
  | succ j h ih =>
    rw [T.inclLE_succ h, MonoidHom.comp_apply, T.ρ_incl, ih]
    exact (DFunLike.congr_fun
      (orthogonalGroup.succEmbeddingLE_succ (Nat.add_le_add_left h n)) (T.ρ i x)).symm

theorem toStable_ρ_inclLE {i j : ℕ} (h : i ≤ j) (x : T.group i) :
    orthogonalGroup.toStable (n + j) (T.ρ j (T.inclLE i j h x)) =
      orthogonalGroup.toStable (n + i) (T.ρ i x) := by
  rw [T.ρ_inclLE h]
  exact DirectLimit.mk_apply (F := fun m => orthogonalGroup (Fin m) ℝ)
    (f := orthogonalGroup.succEmbeddingLE) (n + i) (n + j) (T.ρ i x) (Nat.add_le_add_left h n)

/-- The **stable homomorphism** `ρ : H → O` of a stabilization `(H_m, ρ_m, i_m)` of a symmetry
type in dimension `n`, from the stable symmetry group `H = colim_m H_m` to the stable orthogonal
group `O = colim_m O(m)`: the homomorphism induced on the colimits by the homomorphisms
`ρ_m : H_m → O(m)`.  It sends the class of an element `h` of `H_m` to the class of the matrix
`ρ_m(h)`, and it is continuous for the colimit topologies.  The pair `(H, ρ)` is used as the
symmetry type in place of `(H_n, ρ_n)`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.14
See more: freed-hopkins-reflection-positivity-invertible-phases p.13
See more: freed-hopkins-reflection-positivity-invertible-phases p.14
Convention: the stable orthogonal group is the colimit of the groups O(m), m ≥ 0, along the block embeddings A ↦ diag(1, A) over which the stabilization lies; both colimits are colimits of groups and carry the colimit topology of the underlying spaces. -/
noncomputable def stableHom : T.stableGroup →ₜ* orthogonalGroup.Stable where
  toFun := DirectLimit.lift T.inclLE (fun k h => orthogonalGroup.toStable (n + k) (T.ρ k h))
    fun _ _ h x => (T.toStable_ρ_inclLE h x).symm
  map_one' := by
    change DirectLimit.lift T.inclLE _ _ (1 : DirectLimit T.group T.inclLE) = 1
    rw [DirectLimit.one_def 0]
    exact (congrArg (orthogonalGroup.toStable (n + 0)) (map_one (T.ρ 0))).trans (map_one _)
  map_mul' x y := by
    induction x, y using DirectLimit.induction₂ with
    | _ k a b =>
      change DirectLimit.lift T.inclLE _ _
        ((⟦⟨k, a⟩⟧ : DirectLimit T.group T.inclLE) * ⟦⟨k, b⟩⟧) = _
      rw [DirectLimit.mul_def]
      exact (congrArg (orthogonalGroup.toStable (n + k)) (map_mul (T.ρ k) a b)).trans
        (map_mul _ _ _)
  continuous_toFun := continuous_iSup_dom.2 fun k => continuous_coinduced_dom.2
    ((orthogonalGroup.continuous_toStable (n + k)).comp (T.continuous_ρ k))

end SymmetryType.Stabilization

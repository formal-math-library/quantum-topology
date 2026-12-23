/-
A module with two weights over the quantum group of rank zero, and its lattice.
-/
import Canon.Crystal.Lattice
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.Crystal.Residue
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.QuantumGroup.WeightModule
import Mathlib.Algebra.Algebra.Pi
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# A module with two weights over a quantum group of rank zero

For the Cartan datum without indices and the lattice `ℤ`, the quantum group has no generators
`E_i`, `F_i`: it is the algebra of the torus, spanned by the `K_μ`, `μ : ℤ`.  The plane `ℚ(q)²`
on which `K_μ` acts as the diagonal matrix with entries `1`, `q ^ μ` is a module with two weights,
`0` and the identity of `ℤ`, whose weight spaces are the coordinate lines.  There are no operators
of Kashiwara on it, so that the conditions on a crystal basis are the conditions on the lattice
and on the weights alone.

## Main definitions and results

* `QuantumGroup.torusDatum`: the lattice data of rank zero with lattice `ℤ`.
* `QuantumGroup.TorusPlane`: the plane as a module over the quantum group of `torusDatum`.
* `QuantumGroup.TorusPlane.lattice`: the lattice spanned by the two basis vectors.
* `QuantumGroup.TorusPlane.isCrystalBasis_lattice`: for operators without index, the lattice
  with the classes of `e₀ + c e₁` and `e₁`, `c` rational, meets the conditions on a crystal basis
  as soon as the two vectors lie in members of the family of subspaces and the lattice is the sum
  of its parts.
* `QuantumGroup.TorusPlane.eq_zero_or_eq_zero_of_mem_weightSpace`: a weight vector of the plane
  lies on a coordinate line.
* `QuantumGroup.TorusPlane.latticeVec`, `QuantumGroup.TorusPlane.isCrystalBasis_lattice_image`:
  the same for classes taken in the lattice modulo `q`.
-/

namespace QuantumGroup

open scoped Pointwise

/-- The lattice data of rank zero with lattice `ℤ`: there is no simple root, and the quantum
group is spanned by the elements `K_μ`, `μ : ℤ`. -/
def torusDatum : LatticeDatum (CartanDatum.typeA 0) ℤ :=
  LatticeDatum.mk (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

/-- The plane `ℚ(q)²`, to be regarded as a module over the quantum group of `torusDatum` on which
`K_μ` acts as the diagonal matrix with entries `1` and `q ^ μ`. -/
def TorusPlane : Type :=
  Fin 2 → RatFunc ℚ

namespace TorusPlane

/-- The addition of the plane. -/
noncomputable instance : AddCommGroup TorusPlane :=
  inferInstanceAs (AddCommGroup (Fin 2 → RatFunc ℚ))

/-- The scalar multiplication of the plane. -/
noncomputable instance : Module (RatFunc ℚ) TorusPlane :=
  inferInstanceAs (Module (RatFunc ℚ) (Fin 2 → RatFunc ℚ))

/-- The rational scalar multiplication of the plane. -/
noncomputable instance : Module ℚ TorusPlane :=
  inferInstanceAs (Module ℚ (Fin 2 → RatFunc ℚ))

/-- The character of the torus on the `j`-th coordinate line: `K_μ ↦ q ^ (j μ)`. -/
noncomputable def character (j : Fin 2) :
    Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum →ₐ[RatFunc ℚ]
      RatFunc ℚ :=
  Uq.ofCharacter (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum
    (fun μ => ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (((j : ℕ) : ℤ) * μ) :
      (RatFunc ℚ)ˣ) : RatFunc ℚ))
    (by rw [mul_zero, zpow_zero, Units.val_one])
    (fun μ ν => by rw [← Units.val_mul, ← zpow_add, mul_add])
    (fun i => i.elim0)

/-- The representation of the quantum group of rank zero on the plane: `u` multiplies the `j`-th
coordinate by `character j u`. -/
noncomputable def rep :
    Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (Fin 2 → RatFunc ℚ) :=
  (Algebra.lmul (RatFunc ℚ) (Fin 2 → RatFunc ℚ)).comp (AlgHom.pi character)

/-- The action of the quantum group of rank zero on the plane. -/
noncomputable instance :
    Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum)
      TorusPlane :=
  Module.compHom (Fin 2 → RatFunc ℚ) rep.toRingHom

/-- The action of the quantum group is compatible with the scalars. -/
instance :
    IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum)
      TorusPlane :=
  ⟨fun a u (x : Fin 2 → RatFunc ℚ) => by
    change rep (a • u) x = a • rep u x
    rw [map_smul]
    rfl⟩

/-- An element `u` of the quantum group multiplies the `j`-th coordinate by `character j u`. -/
theorem smul_apply
    (u : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum)
    (x : TorusPlane) (j : Fin 2) : (u • x) j = character j u * x j :=
  rfl

/-- `K_μ` multiplies the `j`-th coordinate by `q ^ (j μ)`. -/
theorem K_smul_apply (μ : ℤ) (x : TorusPlane) (j : Fin 2) :
    (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum μ • x) j =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (((j : ℕ) : ℤ) * μ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) * x j := by
  rw [smul_apply, character, Uq.ofCharacter_K]

/-! ### Coordinates and weights -/

/-- The vector of the plane with coordinates `a`, `b`. -/
def vec (a b : RatFunc ℚ) : TorusPlane :=
  ![a, b]

/-- The first coordinate of `vec a b`. -/
@[simp]
theorem vec_apply_zero (a b : RatFunc ℚ) : vec a b 0 = a :=
  rfl

/-- The second coordinate of `vec a b`. -/
@[simp]
theorem vec_apply_one (a b : RatFunc ℚ) : vec a b 1 = b :=
  rfl

/-- Two vectors of the plane with the same coordinates are equal. -/
theorem ext {x y : TorusPlane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext j
  fin_cases j
  · exact h0
  · exact h1

/-- The coordinates of a sum. -/
theorem add_apply (x y : TorusPlane) (j : Fin 2) : (x + y) j = x j + y j :=
  rfl

/-- The coordinates of a difference. -/
theorem sub_apply (x y : TorusPlane) (j : Fin 2) : (x - y) j = x j - y j :=
  rfl

/-- The coordinates of a multiple. -/
theorem smul_apply' (a : RatFunc ℚ) (x : TorusPlane) (j : Fin 2) : (a • x) j = a * x j :=
  rfl

/-- The coordinates of a rational multiple. -/
theorem rat_smul_apply (c : ℚ) (x : TorusPlane) (j : Fin 2) :
    (c • x) j = algebraMap ℚ (RatFunc ℚ) c * x j :=
  Algebra.smul_def c (x j)

/-- The vectors on the first coordinate line have weight `0`. -/
theorem vec_mem_weightSpace_zero (a : RatFunc ℚ) :
    vec a 0 ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum
      TorusPlane 0 := by
  intro μ
  refine ext ?_ ?_
  · rw [K_smul_apply, smul_apply', vec_apply_zero, AddMonoidHom.zero_apply, Fin.val_zero,
      Nat.cast_zero, zero_mul]
  · rw [K_smul_apply, smul_apply', vec_apply_one, mul_zero, mul_zero]

/-- The vectors on the second coordinate line have the weight `μ ↦ μ`. -/
theorem vec_mem_weightSpace_id (b : RatFunc ℚ) :
    vec 0 b ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum
      TorusPlane (AddMonoidHom.id ℤ) := by
  intro μ
  refine ext ?_ ?_
  · rw [K_smul_apply, smul_apply', vec_apply_zero, mul_zero, mul_zero]
  · rw [K_smul_apply, smul_apply', vec_apply_one, AddMonoidHom.id_apply, Fin.val_one,
      Nat.cast_one, one_mul]

/-- A weight vector of the plane lies on a coordinate line: `K_1` multiplies the two coordinates
by `1` and by `q`, which are different. -/
theorem eq_zero_or_eq_zero_of_mem_weightSpace {wt : ℤ →+ ℤ} {x : TorusPlane}
    (hx : x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum
      TorusPlane wt) : x 0 = 0 ∨ x 1 = 0 := by
  by_contra hne
  rw [not_or] at hne
  have h0 := congrFun (hx 1) 0
  have h1 := congrFun (hx 1) 1
  rw [K_smul_apply, smul_apply', Fin.val_zero, Nat.cast_zero, zero_mul, zpow_zero,
    Units.val_one] at h0
  rw [K_smul_apply, smul_apply', Fin.val_one, Nat.cast_one, one_mul, zpow_one, Units.val_mk0]
    at h1
  have e0 := mul_right_cancel₀ hne.1 h0
  have e1 := mul_right_cancel₀ hne.2 h1
  have e2 : (RatFunc.X : RatFunc ℚ) = 1 := e1.trans e0.symm
  have e3 := congrArg RatFunc.intDegree e2
  rw [RatFunc.intDegree_X, RatFunc.intDegree_one] at e3
  exact one_ne_zero e3

/-! ### The lattice -/

/-- The lattice of the plane: the span of the two basis vectors over the ring of rational
functions regular at `0`. -/
noncomputable def lattice : Submodule Crystal.regularAtZero TorusPlane :=
  Submodule.span Crystal.regularAtZero {vec 1 0, vec 0 1}

/-- A vector lies in the lattice exactly when both coordinates are regular at `0`. -/
theorem mem_lattice_iff (x : TorusPlane) : x ∈ lattice ↔ ∀ j, x j ∈ Crystal.regularAtZero := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => ∀ j, x j ∈ Crystal.regularAtZero)
      ?_ ?_ ?_ ?_ hx
    · rintro _ (rfl | rfl) j
      · fin_cases j
        · exact one_mem _
        · exact zero_mem _
      · fin_cases j
        · exact zero_mem _
        · exact one_mem _
    · intro j
      exact zero_mem _
    · intro a b _ _ ha hb j
      exact add_mem (ha j) (hb j)
    · intro a b _ hb j
      exact Crystal.regularAtZero.mul_mem a.2 (hb j)
  · intro hx
    have e : x = (⟨x 0, hx 0⟩ : Crystal.regularAtZero) • vec 1 0 +
        (⟨x 1, hx 1⟩ : Crystal.regularAtZero) • vec 0 1 := by
      refine ext ?_ ?_
      · change x 0 = x 0 * 1 + x 1 * 0
        rw [mul_one, mul_zero, add_zero]
      · change x 1 = x 0 * 0 + x 1 * 1
        rw [mul_one, mul_zero, zero_add]
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- A vector lies in `q` times the lattice exactly when both coordinates are `q` times a
rational function regular at `0`. -/
theorem mem_X_smul_lattice_iff (x : TorusPlane) :
    x ∈ (RatFunc.X : RatFunc ℚ) • lattice ↔
      ∀ j, ∃ s ∈ Crystal.regularAtZero, x j = RatFunc.X * s := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    exact ⟨z j, (mem_lattice_iff z).1 hz j, rfl⟩
  · intro h
    choose s hs hxs using h
    exact ⟨s, (mem_lattice_iff s).2 hs, by funext j; rw [hxs j]; rfl⟩

/-- The lattice is the sum of its parts in the weight spaces of the plane. -/
theorem lattice_le_iSup_weightSpace :
    lattice ≤ ⨆ wt : ℤ →+ ℤ, lattice ⊓
      (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum
        TorusPlane wt).restrictScalars Crystal.regularAtZero := by
  intro x hx
  rw [mem_lattice_iff] at hx
  have e : x = vec (x 0) 0 + vec 0 (x 1) := by
    refine ext ?_ ?_
    · rw [add_apply, vec_apply_zero, vec_apply_zero, add_zero]
    · rw [add_apply, vec_apply_one, vec_apply_one, zero_add]
  rw [e]
  refine add_mem (Submodule.mem_iSup_of_mem 0 ⟨?_, vec_mem_weightSpace_zero (x 0)⟩)
    (Submodule.mem_iSup_of_mem (AddMonoidHom.id ℤ) ⟨?_, vec_mem_weightSpace_id (x 1)⟩)
  · rw [SetLike.mem_coe, mem_lattice_iff]
    intro j
    fin_cases j
    · exact hx 0
    · exact zero_mem _
  · rw [SetLike.mem_coe, mem_lattice_iff]
    intro j
    fin_cases j
    · exact zero_mem _
    · exact hx 1

/-! ### Classes modulo `q` -/

/-- A rational combination of the classes of `vec 1 c` and `vec 0 1`, `c` rational, vanishes
only when both coefficients vanish. -/
theorem rat_smul_mk_add_eq_zero (c g h : ℚ)
    (e : g • (Submodule.Quotient.mk (vec 1 (algebraMap ℚ (RatFunc ℚ) c)) :
        TorusPlane ⧸ (RatFunc.X : RatFunc ℚ) • lattice) +
      h • (Submodule.Quotient.mk (vec 0 1) : TorusPlane ⧸ (RatFunc.X : RatFunc ℚ) • lattice) = 0) :
    g = 0 ∧ h = 0 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero, mem_X_smul_lattice_iff] at e
  obtain ⟨s0, hs0, e0⟩ := e 0
  obtain ⟨s1, hs1, e1⟩ := e 1
  rw [add_apply, rat_smul_apply, rat_smul_apply, vec_apply_zero, vec_apply_zero, mul_one, mul_zero,
    add_zero] at e0
  have hg := Crystal.rat_eq_zero_of_eq_X_mul hs0 e0
  rw [add_apply, rat_smul_apply, rat_smul_apply, vec_apply_one, vec_apply_one, mul_one, hg,
    map_zero, zero_mul, zero_add] at e1
  exact ⟨hg, Crystal.rat_eq_zero_of_eq_X_mul hs1 e1⟩

/-- The class of a vector of the lattice is a rational combination of the classes of `vec 1 c`
and `vec 0 1`, `c` rational. -/
theorem mk_mem_span (c : ℚ) {x : TorusPlane} (hx : x ∈ lattice) :
    (Submodule.Quotient.mk x : TorusPlane ⧸ (RatFunc.X : RatFunc ℚ) • lattice) ∈
      Submodule.span ℚ {Submodule.Quotient.mk (vec 1 (algebraMap ℚ (RatFunc ℚ) c)),
        Submodule.Quotient.mk (vec 0 1)} := by
  rw [mem_lattice_iff] at hx
  obtain ⟨a0, y0, hy0, e0⟩ := Crystal.exists_rat_add_X_mul (hx 0)
  obtain ⟨a1, y1, hy1, e1⟩ := Crystal.exists_rat_add_X_mul (hx 1)
  have e : (Submodule.Quotient.mk x : TorusPlane ⧸ (RatFunc.X : RatFunc ℚ) • lattice) =
      a0 • Submodule.Quotient.mk (vec 1 (algebraMap ℚ (RatFunc ℚ) c)) +
        (a1 - a0 * c) • Submodule.Quotient.mk (vec 0 1) := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.eq, mem_X_smul_lattice_iff]
    intro j
    fin_cases j
    · refine ⟨y0, hy0, ?_⟩
      change (x - (a0 • vec 1 (algebraMap ℚ (RatFunc ℚ) c) + (a1 - a0 * c) • vec 0 1)) 0 = _
      rw [sub_apply, add_apply, rat_smul_apply, rat_smul_apply, vec_apply_zero, vec_apply_zero,
        mul_one, mul_zero, add_zero, e0, add_sub_cancel_left]
    · refine ⟨y1, hy1, ?_⟩
      change (x - (a0 • vec 1 (algebraMap ℚ (RatFunc ℚ) c) + (a1 - a0 * c) • vec 0 1)) 1 = _
      rw [sub_apply, add_apply, rat_smul_apply, rat_smul_apply, vec_apply_one, vec_apply_one,
        mul_one, e1, map_sub, map_mul]
      ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- A vector with the class of `vec 1 1` modulo `q` times the lattice has two non-zero
coordinates. -/
theorem apply_ne_zero_of_mk_eq {x : TorusPlane}
    (h : (Submodule.Quotient.mk x : TorusPlane ⧸ (RatFunc.X : RatFunc ℚ) • lattice) =
      Submodule.Quotient.mk (vec 1 1)) (j : Fin 2) : x j ≠ 0 := by
  intro hj
  rw [Submodule.Quotient.eq, mem_X_smul_lattice_iff] at h
  obtain ⟨s, hs, e⟩ := h j
  have e' : algebraMap ℚ (RatFunc ℚ) (-1) = RatFunc.X * s := by
    rw [← e, sub_apply, hj, map_neg, map_one, zero_sub]
    fin_cases j
    · rfl
    · rfl
  have h1 := Crystal.rat_eq_zero_of_eq_X_mul hs e'
  norm_num at h1

/-! ### The conditions on a crystal basis -/

/-- For two families of operators without index and a family of subspaces `W μ`, the lattice of
the plane with the classes of `vec 1 c` and `vec 0 1`, `c` rational, meets the conditions on a
crystal basis as soon as these two vectors lie in members of the family and the lattice lies in
the sum of its parts in the members of the family. -/
theorem isCrystalBasis_lattice (c : ℚ) {ω ι : Type*} [IsEmpty ι]
    (W : ω → Submodule (RatFunc ℚ) TorusPlane) (e f : ι → Module.End (RatFunc ℚ) TorusPlane)
    (hW0 : ∃ μ, vec 1 (algebraMap ℚ (RatFunc ℚ) c) ∈ W μ) (hW1 : ∃ μ, vec 0 1 ∈ W μ)
    (hsum : lattice ≤ ⨆ μ, lattice ⊓ (W μ).restrictScalars Crystal.regularAtZero) :
    Crystal.IsCrystalBasis W e f lattice
      {Submodule.Quotient.mk (vec 1 (algebraMap ℚ (RatFunc ℚ) c)),
        Submodule.Quotient.mk (vec 0 1)} where
  lattice := by
    have hne : vec 1 0 ≠ vec 0 1 := fun h => one_ne_zero (congrFun h 0)
    refine ⟨{vec 1 0, vec 0 1}, (LinearIndepOn.pair_iff id hne).mpr fun a b hab => ?_, ?_, rfl⟩
    · have h0 := congrFun hab 0
      have h1 := congrFun hab 1
      change a * 1 + b * 0 = 0 at h0
      change a * 0 + b * 1 = 0 at h1
      rw [mul_one, mul_zero, add_zero] at h0
      rw [mul_one, mul_zero, zero_add] at h1
      exact ⟨h0, h1⟩
    · rw [eq_top_iff]
      intro x _
      have e : x = x 0 • vec 1 0 + x 1 • vec 0 1 := by
        refine ext ?_ ?_
        · change x 0 = x 0 * 1 + x 1 * 0
          rw [mul_one, mul_zero, add_zero]
        · change x 1 = x 0 * 0 + x 1 * 1
          rw [mul_one, mul_zero, zero_add]
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  basis_indep := by
    have hne : (Submodule.Quotient.mk (vec 1 (algebraMap ℚ (RatFunc ℚ) c)) :
        TorusPlane ⧸ (RatFunc.X : RatFunc ℚ) • lattice) ≠ Submodule.Quotient.mk (vec 0 1) := by
      intro h
      have h1 := (rat_smul_mk_add_eq_zero c 1 (-1) (by rw [one_smul, neg_smul, one_smul, h,
        add_neg_cancel])).1
      exact one_ne_zero h1
    exact (LinearIndepOn.pair_iff id hne).mpr fun g h => rat_smul_mk_add_eq_zero c g h
  basis_span := fun x hx => mk_mem_span c hx
  basis_mem := by
    obtain ⟨μ0, h0⟩ := hW0
    obtain ⟨μ1, h1⟩ := hW1
    rintro b (rfl | rfl)
    · refine ⟨μ0, _, (mem_lattice_iff _).2 fun j => ?_, h0, rfl⟩
      fin_cases j
      · exact one_mem _
      · exact Subalgebra.algebraMap_mem _ c
    · refine ⟨μ1, _, (mem_lattice_iff _).2 fun j => ?_, h1, rfl⟩
      fin_cases j
      · exact zero_mem _
      · exact one_mem _
  weight_sum := le_antisymm hsum (iSup_le fun _ => inf_le_left)
  stable_e := fun i => isEmptyElim i
  stable_f := fun i => isEmptyElim i
  e_basis := fun i => isEmptyElim i
  f_basis := fun i => isEmptyElim i
  f_eq_iff := fun i => isEmptyElim i

/-! ### Classes in the lattice modulo `q` -/

/-- The vector with coordinates `a`, `b` regular at `0`, as an element of the lattice. -/
noncomputable def latticeVec (a b : Crystal.regularAtZero) : ↥lattice :=
  ⟨vec a b, (mem_lattice_iff _).2 fun j => by
    fin_cases j
    · exact a.2
    · exact b.2⟩

/-- The form of `isCrystalBasis_lattice` for classes in the lattice modulo `q`: for two families
of operators without index and a family of subspaces `W μ`, the lattice of the plane with the
image, in the plane modulo `q` times the lattice, of the classes of `(1, c)` and `(0, 1)`, `c`
rational, meets the conditions on a crystal basis as soon as these two vectors lie in members of
the family and the lattice lies in the sum of its parts in the members of the family. -/
theorem isCrystalBasis_lattice_image (c : ℚ) {ω ι : Type*} [IsEmpty ι]
    (W : ω → Submodule (RatFunc ℚ) TorusPlane) (e f : ι → Module.End (RatFunc ℚ) TorusPlane)
    (hW0 : ∃ μ, vec 1 (algebraMap ℚ (RatFunc ℚ) c) ∈ W μ) (hW1 : ∃ μ, vec 0 1 ∈ W μ)
    (hsum : lattice ≤ ⨆ μ, lattice ⊓ (W μ).restrictScalars Crystal.regularAtZero) :
    Crystal.IsCrystalBasis W e f lattice
      (Crystal.toAmbient lattice ''
        {Submodule.Quotient.mk (latticeVec 1 (algebraMap ℚ Crystal.regularAtZero c)),
          Submodule.Quotient.mk (latticeVec 0 1)}) := by
  rw [Set.image_pair]
  exact isCrystalBasis_lattice c W e f hW0 hW1 hsum

end TorusPlane

end QuantumGroup

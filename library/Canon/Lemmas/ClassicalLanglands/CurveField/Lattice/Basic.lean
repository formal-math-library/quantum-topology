/-
Lattice families over a curve field and their two cohomology spaces.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lattice families

A vector bundle on a curve is, in its generic fibre `V`, the family of its lattices at the places:
at each place the span over the local ring of a basis of `V`, and at almost all places that of
one basis.  Its sections are the intersection of the lattices, its first cohomology is the adeles
modulo the bounded ones and the diagonal.

## Main definitions

* `CurveField.regular`, `CurveField.basisLattice`, `CurveField.IsLatticeFamily`.
* `CurveField.adeles`, `CurveField.boundedAdeles`, `CurveField.diag`, `CurveField.H0`,
  `CurveField.H1`, `CurveField.chi`, `CurveField.genus`.

## Main results

* `CurveField.finite_setOf_basisLattice_ne`: almost all lattices of two bases agree.
* `CurveField.diag_mem_adeles`, `CurveField.adeles_congr`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- The ring of a place as a `k`-subspace of the field. -/
def regular (x : Place k K) : Submodule k K where
  carrier := x.ring
  add_mem' := add_mem
  zero_mem' := zero_mem x.ring
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    exact mul_mem (x.algebraMap_mem c) hf

/-- Membership in the ring. -/
@[simp]
theorem mem_regular {x : Place k K} {f : K} : f ∈ regular x ↔ f ∈ x.ring :=
  Iff.rfl

section Module

variable [Module K V] [IsScalarTower k K V]

/-- The lattice of a basis at a place: the vectors with regular coordinates. -/
def basisLattice {ι : Type*} (b : Basis ι K V) (x : Place k K) : Submodule k V where
  carrier := {v | ∀ i, b.repr v i ∈ x.ring}
  add_mem' hv hw i := by rw [map_add, Finsupp.add_apply]; exact add_mem (hv i) (hw i)
  zero_mem' i := by rw [map_zero]; exact zero_mem x.ring
  smul_mem' c v hv i := by
    rw [← algebraMap_smul K c v, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem (x.algebraMap_mem c) (hv i)

/-- Membership in the lattice of a basis. -/
@[simp]
theorem mem_basisLattice {ι : Type*} {b : Basis ι K V} {x : Place k K} {v : V} :
    v ∈ basisLattice b x ↔ ∀ i, b.repr v i ∈ x.ring :=
  Iff.rfl

/-- The lattice of a basis is stable under regular elements. -/
theorem smul_mem_basisLattice {ι : Type*} (b : Basis ι K V) {x : Place k K} {f : K}
    (hf : f ∈ x.ring) {v : V} (hv : v ∈ basisLattice b x) : f • v ∈ basisLattice b x := fun i => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_mem hf (hv i)

/-- The members of a basis lie in its lattice. -/
theorem self_mem_basisLattice {ι : Type*} (b : Basis ι K V) (x : Place k K) (i : ι) :
    b i ∈ basisLattice b x := fun j => by
  classical
  rw [b.repr_self, Finsupp.single_apply]
  split
  · exact one_mem x.ring
  · exact zero_mem x.ring

/-- The lattice of a basis is least among stable subspaces containing the basis. -/
theorem basisLattice_le {ι : Type*} [Fintype ι] (b : Basis ι K V) (x : Place k K)
    {M : Submodule k V} (hM : ∀ f ∈ x.ring, ∀ v ∈ M, f • v ∈ M) (hb : ∀ i, b i ∈ M) :
    basisLattice b x ≤ M := fun v hv => by
  rw [← b.sum_repr v]
  exact M.sum_mem fun i _ => hM _ (hv i) _ (hb i)

/-- A lattice family: at each place the lattice of a basis, at almost every place that of one. -/
structure IsLatticeFamily (L : Place k K → Submodule k V) : Prop where
  /-- Each member is the lattice of a basis. -/
  exists_basis : ∀ x, ∃ b : Basis (Fin (finrank K V)) K V, L x = basisLattice b x
  /-- Almost all members are those of one basis. -/
  exists_generic : ∃ b : Basis (Fin (finrank K V)) K V, {x | L x ≠ basisLattice b x}.Finite

end Module

/-- The adeles of a family: the functions lying almost everywhere in it. -/
def adeles (L : Place k K → Submodule k V) : Submodule k (Place k K → V) where
  carrier := {a | {x | a x ∉ L x}.Finite}
  add_mem' {a b} ha hb := (ha.union hb).subset fun x hx => by
    by_contra h
    exact hx (Submodule.add_mem _ (not_not.1 fun h' => h (Or.inl h')) (not_not.1 fun h' => h (Or.inr h')))
  zero_mem' := Set.finite_empty.subset fun x hx => hx (zero_mem _)
  smul_mem' c a ha := ha.subset fun x hx h => hx (Submodule.smul_mem _ c h)

/-- Membership in the adeles. -/
theorem mem_adeles {L : Place k K → Submodule k V} {a : Place k K → V} :
    a ∈ adeles L ↔ {x | a x ∉ L x}.Finite :=
  Iff.rfl

/-- The adeles lying in the family everywhere. -/
def boundedAdeles (L : Place k K → Submodule k V) : Submodule k (Place k K → V) :=
  Submodule.pi Set.univ L

/-- Membership in the bounded adeles. -/
@[simp]
theorem mem_boundedAdeles {L : Place k K → Submodule k V} {a : Place k K → V} :
    a ∈ boundedAdeles L ↔ ∀ x, a x ∈ L x := by
  simp [boundedAdeles, Submodule.mem_pi]

/-- The bounded adeles are adeles. -/
theorem boundedAdeles_le_adeles (L : Place k K → Submodule k V) : boundedAdeles L ≤ adeles L :=
  fun _ ha => Set.finite_empty.subset fun x hx => hx (mem_boundedAdeles.1 ha x)

variable (k K V) in
/-- The diagonal. -/
def diag : V →ₗ[k] Place k K → V :=
  LinearMap.pi fun _ => LinearMap.id

/-- The diagonal takes one value. -/
@[simp]
theorem diag_apply (v : V) (x : Place k K) : diag k K V v x = v :=
  rfl

/-- The sections of a family. -/
def H0 (L : Place k K → Submodule k V) : Submodule k V :=
  ⨅ x, L x

/-- The bounded and the diagonal adeles. -/
def principalPart (L : Place k K → Submodule k V) : Submodule k (Place k K → V) :=
  boundedAdeles L ⊔ (diag k K V).range

/-- The first cohomology of a family. -/
abbrev H1 (L : Place k K → Submodule k V) : Type _ :=
  adeles L ⧸ (principalPart L).comap (adeles L).subtype

/-- The Euler characteristic of a family. -/
noncomputable def chi (L : Place k K → Submodule k V) : ℤ :=
  (finrank k (H0 L) : ℤ) - finrank k (H1 L)

variable (k K) in
/-- The genus of a curve field: the dimension of the first cohomology of the rings. -/
noncomputable def genus : ℕ :=
  finrank k (H1 (regular : Place k K → Submodule k K))

/-- Families that agree almost everywhere have the same adeles. -/
theorem adeles_congr {L L' : Place k K → Submodule k V} (h : {x | L x ≠ L' x}.Finite) :
    adeles L = adeles L' := by
  ext a
  constructor <;> intro ha <;> refine (ha.union h).subset fun x hx => ?_ <;> by_contra hn
  · exact hx ((not_not.1 fun h' => hn (Or.inr h') : L x = L' x) ▸ not_not.1 fun h' => hn (Or.inl h'))
  · exact hx ((not_not.1 fun h' => hn (Or.inr h') : L x = L' x) ▸ not_not.1 fun h' => hn (Or.inl h'))

section Basis

variable [Module K V] [IsScalarTower k K V]

/-- The family of one basis is a lattice family. -/
theorem isLatticeFamily_basisLattice {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    IsLatticeFamily fun x : Place k K => basisLattice b x := by
  let e : ι ≃ Fin (finrank K V) :=
    (Fintype.equivFin ι).trans (finCongr (finrank_eq_card_basis b).symm)
  have he : ∀ x : Place k K, basisLattice b x = basisLattice (b.reindex e) x := fun x => by
    ext v
    simp only [mem_basisLattice, Basis.repr_reindex_apply]
    exact ⟨fun h i => h _, fun h i => by simpa using h (e i)⟩
  exact ⟨fun x => ⟨_, he x⟩, b.reindex e, Set.finite_empty.subset fun x hx => hx (he x)⟩

/-- The rings are a lattice family. -/
theorem isLatticeFamily_regular : IsLatticeFamily (regular : Place k K → Submodule k K) := by
  have h : (regular : Place k K → Submodule k K) =
      fun x => basisLattice (Basis.singleton (Fin 1) K) x := by
    funext x
    ext f
    simp
  exact h ▸ isLatticeFamily_basisLattice (Basis.singleton (Fin 1) K)

variable [IsAlgClosed k] [IsCurveField k K]

/-- The coordinates of a vector are regular almost everywhere. -/
theorem finite_setOf_notMem_basisLattice {ι : Type*} [Finite ι] (b : Basis ι K V) (v : V) :
    {x : Place k K | v ∉ basisLattice b x}.Finite := by
  refine (Set.finite_iUnion fun i => finite_setOf_notMem (k := k) (b.repr v i)).subset fun x hx => ?_
  simpa using hx

/-- **The lattices of two bases agree almost everywhere.** -/
theorem finite_setOf_basisLattice_ne {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Basis ι K V)
    (b' : Basis ι' K V) : {x : Place k K | basisLattice b x ≠ basisLattice b' x}.Finite := by
  refine ((Set.finite_iUnion fun i => finite_setOf_notMem_basisLattice b' (b i)).union
    (Set.finite_iUnion fun i => finite_setOf_notMem_basisLattice b (b' i))).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
  exact hx (le_antisymm (basisLattice_le b x (fun f hf v hv => smul_mem_basisLattice b' hf hv) hn.1)
    (basisLattice_le b' x (fun f hf v hv => smul_mem_basisLattice b hf hv) hn.2))

/-- A lattice family agrees almost everywhere with every basis. -/
theorem IsLatticeFamily.finite_setOf_ne {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    {ι : Type*} [Fintype ι] (b : Basis ι K V) : {x | L x ≠ basisLattice b x}.Finite := by
  obtain ⟨b₀, hb₀⟩ := hL.exists_generic
  exact (hb₀.union (finite_setOf_basisLattice_ne b₀ b)).subset fun x hx => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hx (hn.1.trans hn.2)

/-- The constant functions are adeles. -/
theorem diag_mem_adeles {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) (v : V) :
    diag k K V v ∈ adeles L := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  refine (hb.union (finite_setOf_notMem_basisLattice b v)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  exact hx (hn.1 ▸ hn.2)

/-- The bounded and diagonal adeles are adeles. -/
theorem principalPart_le_adeles {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    principalPart L ≤ adeles L :=
  sup_le (boundedAdeles_le_adeles L) (by rintro _ ⟨v, rfl⟩; exact diag_mem_adeles hL v)

end Basis

end CurveField

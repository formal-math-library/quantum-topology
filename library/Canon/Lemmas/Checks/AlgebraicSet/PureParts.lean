/-
The decomposition of an affine algebraic set into parts of pure dimension.
-/
import Canon.Lemmas.AlgebraicSet.PurePart
import Canon.Lemmas.Checks.AlgebraicSet.PureComponents

/-!
# The parts of pure dimension of an affine algebraic set

Garoufalidis writes an affine subvariety `V` of the complex plane as a disjoint union of
subvarieties `V₀`, `V₁`, `V₂` of `V`, where `Vᵢ` has pure dimension `i`.  The library defines
`MvPolynomial.purePart K d V` as a union of zero loci of minimal primes.  This file proves that
the decomposition of the source exists and is unique, with the sets `purePart K 0 V`,
`purePart K 1 V` and `purePart K 2 V` as its members.  Irreducible components and their dimensions
are those of the Zariski topology here, with no reference to ideals.

## Main results

* `Checks.PureParts.mem_purePart_iff`: the part of pure dimension `d` of a set is the union of the
  irreducible components of dimension `d` of its closure.
* `Checks.PureParts.eq_purePart_iUnion`: disjoint algebraic sets of pure dimensions `0, …, n - 1`
  are the parts of these dimensions of their union.
* `Checks.PureParts.isPure_and_disjoint_and_iUnion_eq_iff`: the decomposition of a plane
  algebraic set.
-/

noncomputable section

open Topology MvPolynomial

namespace Checks.PureParts

open PureComponents

variable (K σ : Type*) [Field K]

/-- The algebra of polynomial functions on the affine space `σ → K`. -/
def polynomialFunctions : Subalgebra K ((σ → K) → K) :=
  (aeval fun (i : σ) (x : σ → K) => x i).range

/-- The Zariski topology of affine space. -/
@[instance_reducible]
def zariski : TopologicalSpace (σ → K) :=
  AlgebraicSet.zariskiTopology (polynomialFunctions K σ)

attribute [local instance] zariski

variable {K σ}

/-- The value of a polynomial function is the value of the polynomial. -/
theorem aeval_apply (p : MvPolynomial σ K) (x : σ → K) :
    aeval (fun (i : σ) (x : σ → K) => x i) p x = eval x p :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (fun (i : σ) (x : σ → K) => x i)
    (Pi.evalAlgHom K (fun _ : σ → K => K) x)) p

/-- Affine space is the open subset where the polynomial `1` is not zero. -/
theorem isBasicOpen : IsBasicOpen id 1 (polynomialFunctions K σ) where
  injective := Function.injective_id
  range_eq := by simp
  mem_iff F := by
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨0, p, fun u => by simpa using aeval_apply p u⟩
    · rintro ⟨n, p, hp⟩
      exact ⟨p, funext fun u => (aeval_apply p u).trans (by simpa using (hp u).symm)⟩

/-- An irreducible subset of a union of finitely many closed sets lies in one of them. -/
theorem exists_mem_subset {S : Set (Set (σ → K))} (hS : S.Finite) (hcl : ∀ W ∈ S, IsClosed W)
    {Z : Set (σ → K)} (hZ : IsIrreducible Z) (h : Z ⊆ ⋃₀ S) : ∃ W ∈ S, Z ⊆ W :=
  (isIrreducible_iff_sUnion_isClosed.1 hZ hS.toFinset (by simpa using hcl) (by simpa using h)).imp
    fun _ hW => ⟨hS.mem_toFinset.1 hW.1, hW.2⟩

/-- An algebraic set of pure dimension `d`: all its irreducible components have dimension `d`. -/
def IsPure (d : ℕ) (W : Set (σ → K)) : Prop :=
  IsClosed W ∧ ∀ Z, IsClosureComponent (polynomialFunctions K σ) W Z →
    AlgebraicSet.dim (polynomialFunctions K σ) Z = d

variable [IsAlgClosed K] [Finite σ]

/-- The part of pure dimension `d` of a set is the union of the irreducible components of dimension
`d` of its closure. -/
theorem mem_purePart_iff {V : Set (σ → K)} {d : ℕ} {x : σ → K} :
    x ∈ purePart K d V ↔ ∃ Z, IsClosureComponent (polynomialFunctions K σ) V Z ∧
      AlgebraicSet.dim (polynomialFunctions K σ) Z = d ∧ x ∈ Z := by
  simpa using PureComponents.mem_purePart_iff isBasicOpen d V x

/-- The irreducible components of the closure of a set are finitely many closed sets, and every
point of the set lies in one of them. -/
theorem finite_components (V : Set (σ → K)) :
    {Z | IsClosureComponent (polynomialFunctions K σ) V Z}.Finite ∧
      (∀ Z, IsClosureComponent (polynomialFunctions K σ) V Z → IsClosed Z) ∧
        ∀ x ∈ V, ∃ Z, IsClosureComponent (polynomialFunctions K σ) V Z ∧ x ∈ Z := by
  set A := polynomialFunctions K σ
  have := isBasicOpen (K := K) (σ := σ).finiteType
  have := Algebra.FiniteType.isNoetherianRing K A
  have hiff := isClosureComponent_iff (isBasicOpen (K := K) (σ := σ)).exists_eq_apply V
  refine ⟨((Ideal.finite_minimalPrimes_of_isNoetherianRing A _).image
    fun Q : Ideal A => AlgebraicSet.zeroLocus A (Q : Set A)).subset fun Z hZ => (hiff Z).1 hZ,
    fun Z hZ => ?_, fun x hx => ?_⟩
  · obtain ⟨Q, -, rfl⟩ := (hiff Z).1 hZ
    exact AlgebraicSet.isClosed_zeroLocus A _
  · have := AlgebraicSet.vanishingIdeal_isPrime A {x} isIrreducible_singleton
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le
      (AlgebraicSet.vanishingIdeal_anti A (Set.singleton_subset_iff.2 hx))
    exact ⟨_, (hiff _).2 ⟨Q, hQ, rfl⟩, fun f hf => hle hf x rfl⟩

/-- The part of pure dimension `d` of a set is an algebraic set of pure dimension `d`. -/
theorem isPure_purePart (d : ℕ) (V : Set (σ → K)) : IsPure d (purePart K d V) := by
  set S := {Z | IsClosureComponent (polynomialFunctions K σ) V Z ∧
    AlgebraicSet.dim (polynomialFunctions K σ) Z = d}
  have hfin : S.Finite := (finite_components V).1.subset fun Z hZ => hZ.1
  have hcl : ∀ Z ∈ S, IsClosed Z := fun Z hZ => (finite_components V).2.1 Z hZ.1
  have hU : purePart K d V = ⋃₀ S := Set.ext fun x => by
    simp [S, mem_purePart_iff, and_assoc]
  have hc : IsClosed (⋃₀ S) := Set.sUnion_eq_biUnion ▸ hfin.isClosed_biUnion hcl
  rw [hU]
  refine ⟨hc, fun Z hZ => ?_⟩
  obtain ⟨W, hW, hsub⟩ := exists_mem_subset hfin hcl hZ.1.1 (hZ.1.2.trans hc.closure_eq.subset)
  have h : Z = W := hsub.antisymm (hZ.2
    ⟨hW.1.1.1, (Set.subset_sUnion_of_mem hW).trans subset_closure⟩ hsub)
  exact h ▸ hW.2

/-- An algebraic set is of pure dimension `d` exactly when it is its own part of dimension `d`. -/
theorem isPure_iff {d : ℕ} {W : Set (σ → K)} : IsPure d W ↔ purePart K d W = W := by
  refine ⟨fun h => Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_, fun h => h ▸
    isPure_purePart d W⟩
  · obtain ⟨Z, hZ, -, hx⟩ := mem_purePart_iff.1 hx
    exact h.1.closure_eq.subset (hZ.1.2 hx)
  · obtain ⟨Z, hZ, hx⟩ := (finite_components W).2.2 x hx
    exact mem_purePart_iff.2 ⟨Z, hZ, h.2 Z hZ, hx⟩

/-- Disjoint algebraic sets of pure dimensions `0, 1, …, n - 1` are the parts of these pure
dimensions of their union. -/
theorem eq_purePart_iUnion {n : ℕ} {W : Fin n → Set (σ → K)}
    (hW : ∀ i : Fin n, IsPure i (W i)) (hdisj : Pairwise (Function.onFun Disjoint W)) (i : Fin n) :
    W i = purePart K i (⋃ j, W j) := by
  have hcl : IsClosed (⋃ j, W j) := isClosed_iUnion_of_finite fun j => (hW j).1
  have key : ∀ Z, IsClosureComponent (polynomialFunctions K σ) (⋃ j, W j) Z →
      ∃ j, Z ⊆ W j ∧ AlgebraicSet.dim (polynomialFunctions K σ) Z = (j : ℕ) := by
    intro Z hZ
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_mem_subset (Set.finite_range W)
      (Set.forall_mem_range.2 fun j => (hW j).1) hZ.1.1 (hZ.1.2.trans hcl.closure_eq.subset)
    exact ⟨j, hj, (hW j).2 Z ⟨⟨hZ.1.1, hj.trans subset_closure⟩, fun S hS hle =>
      hZ.2 ⟨hS.1, hS.2.trans (closure_mono (Set.subset_iUnion W j))⟩ hle⟩⟩
  ext x
  rw [mem_purePart_iff]
  constructor
  · intro hx
    obtain ⟨Z, hZ, hxZ⟩ := (finite_components _).2.2 x (Set.mem_iUnion.2 ⟨i, hx⟩)
    obtain ⟨j, hj, hd⟩ := key Z hZ
    have hij : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (hj hxZ) hx
    exact ⟨Z, hZ, hij ▸ hd, hxZ⟩
  · rintro ⟨Z, hZ, hd, hx⟩
    obtain ⟨j, hj, hd'⟩ := key Z hZ
    have hij : j = i := Fin.ext (by exact_mod_cast hd'.symm.trans hd)
    exact hij ▸ hj hx

omit [IsAlgClosed K] [Finite σ] in
/-- A set is Zariski closed exactly when it is the zero locus of its vanishing ideal. -/
theorem isClosed_iff_zeroLocus_vanishingIdeal {V : Set (σ → K)} :
    IsClosed V ↔ zeroLocus K (vanishingIdeal K V) = V := by
  refine ⟨fun hV => (zeroLocus_vanishingIdeal_le V).antisymm' fun x hx => ?_, fun hV => ?_⟩
  · obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff _ V).1 hV
    rintro ⟨_, p, rfl⟩ hf
    exact (aeval_apply p x).trans (hx p fun y hy => (aeval_apply p y).symm.trans (hy _ hf))
  · refine (AlgebraicSet.isClosed_iff _ V).2 ⟨{f | ∃ p ∈ vanishingIdeal K V, f = ⟨_, p, rfl⟩}, ?_⟩
    refine hV.symm.trans (Set.ext fun x => ⟨?_, fun h p hp => ?_⟩)
    · rintro h _ ⟨p, hp, rfl⟩
      exact (aeval_apply p x).trans (h p hp)
    · exact (aeval_apply p x).symm.trans (h _ ⟨p, hp, rfl⟩)

/-- **The parts of a plane algebraic set.**  An affine subvariety `V` of the plane is in exactly
one way the disjoint union of algebraic sets of pure dimensions `0`, `1` and `2`, and these are
the sets `purePart K i V`. -/
theorem isPure_and_disjoint_and_iUnion_eq_iff {V : Set (Fin 2 → K)} (hV : IsClosed V)
    (W : Fin 3 → Set (Fin 2 → K)) :
    ((∀ i : Fin 3, IsPure i (W i)) ∧ Pairwise (Function.onFun Disjoint W) ∧ ⋃ i, W i = V) ↔
      ∀ i : Fin 3, W i = purePart K i V := by
  constructor
  · rintro ⟨hW, hdisj, rfl⟩
    exact eq_purePart_iUnion hW hdisj
  · intro h
    obtain rfl : W = fun i : Fin 3 => purePart K i V := funext h
    refine ⟨fun i => isPure_purePart i V,
      fun i j hij => disjoint_purePart_fin_two V fun h => hij (Fin.ext h), ?_⟩
    have hu := zeroLocus_vanishingIdeal_eq_union_purePart V
    rw [isClosed_iff_zeroLocus_vanishingIdeal.1 hV] at hu
    conv_rhs => rw [hu]
    ext x
    simp [Fin.exists_fin_succ, or_assoc]

end Checks.PureParts

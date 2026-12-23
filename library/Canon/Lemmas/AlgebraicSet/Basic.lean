/-
General lemmas on the Zariski topology defined by an algebra of functions: zero loci, vanishing
ideals, closures, and subsets of dimension one.
-/
import Canon.AlgebraicSet.Zariski
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Separation.Basic

/-!
# Basic lemmas on algebraic sets

* Spaces whose proper closed subsets are finite (namespace `KrullDimCofinite`): an infinite
  `T₁` space in which every closed subset other than the whole space is finite, for instance an
  algebraic curve with its Zariski topology, is irreducible, its irreducible closed subsets are
  the points and the whole space, and its Krull dimension is one.
* Zero loci, vanishing ideals and closures for the Zariski topology of
  `Canon.AlgebraicSet.Zariski`.
* One-dimensional subsets: let `Z` be an infinite subset of an algebraic set with algebra of
  regular functions `A`, such that every regular function either vanishes on `Z` or has finitely
  many zeros in `Z`. Then the proper closed subsets of `Z` are finite, `Z` is irreducible, and
  if moreover the points of `Z` are closed then `Z` has dimension one. This covers the affine
  line, the punctured line, and every curve given by a parametrisation.
-/

/-! ### Spaces whose proper closed subsets are finite -/

namespace KrullDimCofinite

open Set Order TopologicalSpace

variable {T : Type*} [TopologicalSpace T]

/-- An infinite space whose proper closed subsets are finite is preirreducible. -/
theorem isPreirreducible_univ [Infinite T]
    (h : ∀ Z : Set T, IsClosed Z → Z.Finite ∨ Z = univ) : IsPreirreducible (univ : Set T) := by
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro Z₁ Z₂ h₁ h₂ hsub
  rcases h Z₁ h₁ with f₁ | e₁
  · rcases h Z₂ h₂ with f₂ | e₂
    · exact absurd (Set.finite_univ_iff.1 ((f₁.union f₂).subset hsub)) (not_finite_iff_infinite.2 inferInstance)
    · exact Or.inr e₂.ge
  · exact Or.inl e₁.ge

/-- An infinite space whose proper closed subsets are finite is irreducible. -/
theorem isIrreducible_univ [Infinite T]
    (h : ∀ Z : Set T, IsClosed Z → Z.Finite ∨ Z = univ) : IsIrreducible (univ : Set T) :=
  ⟨univ_nonempty, isPreirreducible_univ h⟩

/-- In a `T₁` space a finite irreducible set is a point. -/
theorem exists_eq_singleton_of_finite [T1Space T] {Z : Set T} (hZ : IsIrreducible Z)
    (hfin : Z.Finite) : ∃ a, Z = {a} := by
  obtain ⟨a, ha⟩ := hZ.1
  refine ⟨a, Set.Subset.antisymm ?_ (singleton_subset_iff.2 ha)⟩
  have hcl : IsClosed (Z \ {a}) := (hfin.subset sdiff_subset).isClosed
  have hsub : Z ⊆ {a} ∪ Z \ {a} := fun x hx => by
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr ⟨hx, hxa⟩
  rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hZ.2) {a} (Z \ {a}) isClosed_singleton
    hcl hsub with h | h
  · exact h
  · exact absurd (h ha).2 (by simp)

/-- In a `T₁` space whose proper closed subsets are finite, an irreducible closed subset is a
point or the whole space. -/
theorem irreducibleCloseds_eq [T1Space T] (h : ∀ Z : Set T, IsClosed Z → Z.Finite ∨ Z = univ)
    (Z : IrreducibleCloseds T) : (∃ a, (Z : Set T) = {a}) ∨ (Z : Set T) = univ := by
  rcases h Z Z.isClosed with hfin | huniv
  · exact Or.inl (exists_eq_singleton_of_finite Z.isIrreducible hfin)
  · exact Or.inr huniv

/-- An infinite `T₁` space whose proper closed subsets are finite has Krull dimension one. -/
theorem topologicalKrullDim_eq_one [T1Space T] [Infinite T]
    (h : ∀ Z : Set T, IsClosed Z → Z.Finite ∨ Z = univ) : topologicalKrullDim T = 1 := by
  apply le_antisymm
  · rw [topologicalKrullDim, krullDim_le_one_iff]
    intro Z
    rcases irreducibleCloseds_eq h Z with ⟨a, ha⟩ | huniv
    · left
      intro W hW
      rcases irreducibleCloseds_eq h W with ⟨b, hb⟩ | hW'
      · have hWZ : (W : Set T) ⊆ Z := hW
        rw [ha, hb, singleton_subset_iff, mem_singleton_iff] at hWZ
        change (Z : Set T) ⊆ W
        rw [ha, hb, hWZ]
      · have hWZ : (W : Set T) ⊆ Z := hW
        rw [hW', ha] at hWZ
        exact absurd (Set.finite_univ_iff.1 ((finite_singleton a).subset hWZ)) (not_finite_iff_infinite.2 inferInstance)
    · right
      intro W _
      change (W : Set T) ⊆ Z
      rw [huniv]
      exact subset_univ _
  · rw [topologicalKrullDim, one_le_krullDim_iff]
    obtain ⟨a⟩ : Nonempty T := inferInstance
    refine ⟨⟨{a}, isIrreducible_singleton, isClosed_singleton⟩,
      ⟨univ, isIrreducible_univ h, isClosed_univ⟩, ?_⟩
    rw [← SetLike.coe_ssubset_coe]
    refine ⟨subset_univ _, fun hsub => ?_⟩
    exact absurd (Set.finite_univ_iff.1 ((finite_singleton a).subset hsub)) (not_finite_iff_infinite.2 inferInstance)

/-- A nonempty space with at most one point has Krull dimension zero. -/
theorem topologicalKrullDim_eq_zero_of_subsingleton [Nonempty T] [Subsingleton T] :
    topologicalKrullDim T = 0 := by
  apply le_antisymm (topologicalKrullDim_zero_of_discreteTopology T)
  obtain ⟨a⟩ : Nonempty T := inferInstance
  have : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨{a}, isIrreducible_singleton, isClosed_singleton⟩⟩
  exact krullDim_nonneg

/-- The Krull dimension of the empty space is `⊥`. -/
theorem topologicalKrullDim_eq_bot_of_isEmpty [IsEmpty T] : topologicalKrullDim T = ⊥ := by
  rw [topologicalKrullDim, krullDim_eq_bot_iff]
  exact ⟨fun Z => (Z.isIrreducible.1).elim fun x _ => isEmptyElim x⟩

end KrullDimCofinite

/-! ### Zero loci, vanishing ideals and closures -/

open Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*} (A : Subalgebra k (V → k))

/-- A point lies in a zero locus exactly when every function of the set vanishes at it. -/
theorem mem_zeroLocus {S : Set A} {x : V} :
    x ∈ zeroLocus A S ↔ ∀ f ∈ S, (f : V → k) x = 0 :=
  Iff.rfl

/-- A function lies in the vanishing ideal exactly when it vanishes on the set. -/
theorem mem_vanishingIdeal {Z : Set V} {f : A} :
    f ∈ vanishingIdeal A Z ↔ ∀ x ∈ Z, (f : V → k) x = 0 :=
  Iff.rfl

/-- Zero loci are Zariski closed. -/
theorem isClosed_zeroLocus (S : Set A) : IsClosed[zariskiTopology A] (zeroLocus A S) :=
  (isClosed_iff A _).2 ⟨S, rfl⟩

/-- Zero loci reverse inclusions. -/
theorem zeroLocus_anti {S T : Set A} (h : S ⊆ T) : zeroLocus A T ⊆ zeroLocus A S :=
  fun _ hx g hg => hx g (h hg)

/-- Vanishing ideals reverse inclusions. -/
theorem vanishingIdeal_anti {Z W : Set V} (h : Z ⊆ W) :
    vanishingIdeal A W ≤ vanishingIdeal A Z :=
  fun _ hf x hx => hf x (h hx)

/-- The Galois connection between subsets of `V` and sets of regular functions. -/
theorem subset_zeroLocus_iff {Z : Set V} {S : Set A} :
    Z ⊆ zeroLocus A S ↔ S ⊆ (vanishingIdeal A Z : Set A) :=
  ⟨fun h _ hf _ hx => h hx _ hf, fun h _ hx _ hf => h hf _ hx⟩

/-- A set lies in the zero locus of its vanishing ideal. -/
theorem subset_zeroLocus_vanishingIdeal (Z : Set V) :
    Z ⊆ zeroLocus A (vanishingIdeal A Z : Set A) :=
  (subset_zeroLocus_iff A).2 subset_rfl

/-- The vanishing ideal of the empty set is the whole ring. -/
theorem vanishingIdeal_empty : vanishingIdeal A (∅ : Set V) = ⊤ :=
  eq_top_iff.2 fun _ _ _ hx => (Set.notMem_empty _ hx).elim

/-- The vanishing ideal of the whole space is zero. -/
theorem vanishingIdeal_univ : vanishingIdeal A (Set.univ : Set V) = ⊥ :=
  eq_bot_iff.2 fun f hf => by
    rw [Ideal.mem_bot]
    exact Subtype.ext (funext fun x => hf x trivial)

/-- The vanishing ideal of a point consists of the functions that vanish there. -/
theorem mem_vanishingIdeal_singleton {x : V} {f : A} :
    f ∈ vanishingIdeal A {x} ↔ (f : V → k) x = 0 := by
  simp [mem_vanishingIdeal]

/-- The Zariski closure of a set is the zero locus of its vanishing ideal. -/
theorem closure_eq_zeroLocus_vanishingIdeal (Z : Set V) :
    @closure V (zariskiTopology A) Z = zeroLocus A (vanishingIdeal A Z : Set A) := by
  apply Set.Subset.antisymm
  · exact @closure_minimal _ (zariskiTopology A) _ _ (subset_zeroLocus_vanishingIdeal A Z)
      (isClosed_zeroLocus A _)
  · intro x hx
    obtain ⟨S, hS⟩ := (isClosed_iff A _).1 (@isClosed_closure _ (zariskiTopology A) Z)
    rw [hS]
    intro f hf
    apply hx
    intro z hz
    have hz' : z ∈ zeroLocus A S := hS ▸ @subset_closure _ (zariskiTopology A) _ _ hz
    exact hz' f hf

/-- A Zariski closed set is the zero locus of its vanishing ideal. -/
theorem zeroLocus_vanishingIdeal_of_isClosed {Z : Set V} (hZ : IsClosed[zariskiTopology A] Z) :
    zeroLocus A (vanishingIdeal A Z : Set A) = Z := by
  rw [← closure_eq_zeroLocus_vanishingIdeal]
  exact @IsClosed.closure_eq _ (zariskiTopology A) _ hZ

/-- When every function is regular, every subset is Zariski closed. -/
theorem isClosed_of_top (Z : Set V) :
    IsClosed[zariskiTopology (⊤ : Subalgebra k (V → k))] Z := by
  classical
  refine (isClosed_iff _ _).2 ⟨{⟨fun x => if x ∈ Z then 0 else 1, trivial⟩}, ?_⟩
  ext x
  simp [zeroLocus]

/-- The non-vanishing loci of the regular functions generate the Zariski topology. -/
theorem zariskiTopology_eq_generateFrom :
    zariskiTopology A = TopologicalSpace.generateFrom {U | ∃ f ∈ A, U = {x | f x ≠ 0}} := by
  apply le_antisymm
  · refine le_generateFrom ?_
    rintro _ ⟨f, hf, rfl⟩
    have h : IsClosed[zariskiTopology A] (zeroLocus A {⟨f, hf⟩}) := isClosed_zeroLocus A _
    have h2 : {x | f x ≠ 0} = (zeroLocus A {(⟨f, hf⟩ : A)})ᶜ := by
      ext x
      simp [zeroLocus]
    rw [h2]
    exact (@isOpen_compl_iff _ _ (zariskiTopology A)).2 h
  · intro U hU
    have hc : IsClosed[zariskiTopology A] Uᶜ := (@isClosed_compl_iff _ (zariskiTopology A) _).2 hU
    obtain ⟨S, hS⟩ := (isClosed_iff A _).1 hc
    have hU' : U = ⋃ f ∈ S, {x | (f : V → k) x ≠ 0} := by
      rw [← compl_compl U, hS]
      ext x
      simp [zeroLocus]
    rw [hU']
    refine @isOpen_biUnion _ _ (TopologicalSpace.generateFrom _) _ _ fun f _ => ?_
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, f.2, rfl⟩

end AlgebraicSet

/-! ### One-dimensional subsets of an algebraic set -/

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*} (A : Subalgebra k (V → k)) {Z : Set V}

/-- A point has dimension zero. -/
theorem dim_singleton (x : V) : dim A {x} = 0 := by
  let _ := zariskiTopology A
  exact KrullDimCofinite.topologicalKrullDim_eq_zero_of_subsingleton

/-- The empty set has dimension `⊥`. -/
theorem dim_empty : dim A (∅ : Set V) = ⊥ := by
  let _ := zariskiTopology A
  exact KrullDimCofinite.topologicalKrullDim_eq_bot_of_isEmpty

/-- If every regular function that does not vanish on `Z` has finitely many zeros in `Z`, then
a closed subset of the subspace `Z` is finite or all of `Z`. -/
theorem finite_or_eq_univ_of_isClosed_subtype
    (hfin : ∀ f : A, f ∉ vanishingIdeal A Z → (Z ∩ zeroLocus A {f}).Finite) (W : Set Z)
    (hW : @IsClosed Z (@instTopologicalSpaceSubtype V (fun x => x ∈ Z) (zariskiTopology A)) W) :
    W.Finite ∨ W = Set.univ := by
  let _ := zariskiTopology A
  obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hW
  obtain ⟨S, rfl⟩ := (isClosed_iff A C).1 hC
  by_cases h : ∀ f ∈ S, f ∈ vanishingIdeal A Z
  · right
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact fun f hf => h f hf x x.2
  · left
    push Not at h
    obtain ⟨f, hf, hfZ⟩ := h
    refine Set.Finite.of_finite_image ((hfin f hfZ).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hx f hf⟩

/-- An infinite set on which every regular function vanishes or has finitely many zeros is
irreducible. -/
theorem isIrreducible_of_infinite (hZ : Z.Infinite)
    (hfin : ∀ f : A, f ∉ vanishingIdeal A Z → (Z ∩ zeroLocus A {f}).Finite) :
    @IsIrreducible V (zariskiTopology A) Z := by
  let _ := zariskiTopology A
  refine ⟨hZ.nonempty, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro C₁ C₂ h₁ h₂ hsub
  obtain ⟨S₁, rfl⟩ := (isClosed_iff A C₁).1 h₁
  obtain ⟨S₂, rfl⟩ := (isClosed_iff A C₂).1 h₂
  by_contra hcon
  push Not at hcon
  obtain ⟨hc₁, hc₂⟩ := hcon
  have key : ∀ S : Set A, ¬ Z ⊆ zeroLocus A S → (Z ∩ zeroLocus A S).Finite := by
    intro S hS
    have : ∃ f ∈ S, f ∉ vanishingIdeal A Z := by
      by_contra hne
      push Not at hne
      exact hS fun x hx f hf => hne f hf x hx
    obtain ⟨f, hf, hfZ⟩ := this
    exact (hfin f hfZ).subset fun x hx =>
      ⟨hx.1, fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hx.2 f hf⟩
  refine hZ (((key S₁ hc₁).union (key S₂ hc₂)).subset fun x hx => ?_)
  rcases hsub hx with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, h⟩

/-- An infinite set with closed points on which every regular function vanishes or has
finitely many zeros has dimension one. -/
theorem dim_eq_one_of_infinite (hZ : Z.Infinite)
    (hfin : ∀ f : A, f ∉ vanishingIdeal A Z → (Z ∩ zeroLocus A {f}).Finite)
    (hpt : ∀ x ∈ Z, IsClosed[zariskiTopology A] ({x} : Set V)) : dim A Z = 1 := by
  let _ := zariskiTopology A
  have : Infinite Z := hZ.to_subtype
  have : T1Space Z := ⟨fun x => by
    have h : ({x} : Set Z) = Subtype.val ⁻¹' ({(x : V)} : Set V) := by
      ext y
      simp [Subtype.ext_iff]
    rw [h]
    exact (hpt x x.2).preimage continuous_subtype_val⟩
  exact KrullDimCofinite.topologicalKrullDim_eq_one
    (finite_or_eq_univ_of_isClosed_subtype A hfin)

/-- If every nonzero regular function has finitely many zeros and points are closed, the
Zariski closed sets are the finite sets and the whole space. -/
theorem isClosed_iff_finite_or_eq_univ (hfin : ∀ f : A, f ≠ 0 → (zeroLocus A {f}).Finite)
    (hpt : ∀ x : V, IsClosed[zariskiTopology A] ({x} : Set V)) (W : Set V) :
    IsClosed[zariskiTopology A] W ↔ W.Finite ∨ W = Set.univ := by
  let _ := zariskiTopology A
  constructor
  · intro hW
    obtain ⟨S, rfl⟩ := (isClosed_iff A W).1 hW
    by_cases h : ∀ f ∈ S, f = 0
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      intro f hf
      simp [h f hf]
    · left
      push Not at h
      obtain ⟨f, hf, hf0⟩ := h
      exact (hfin f hf0).subset fun x hx g hg => by
        rw [Set.mem_singleton_iff.1 hg]
        exact hx f hf
  · rintro (h | rfl)
    · have : T1Space V := ⟨hpt⟩
      exact h.isClosed
    · exact isClosed_univ

/-- The hypotheses on the whole space, restated for the subset `Set.univ`. -/
theorem inter_zeroLocus_finite_of_ne_zero (hfin : ∀ f : A, f ≠ 0 → (zeroLocus A {f}).Finite)
    (f : A) (hf : f ∉ vanishingIdeal A (Set.univ : Set V)) :
    (Set.univ ∩ zeroLocus A {f}).Finite := by
  rw [Set.univ_inter]
  refine hfin f fun h => hf ?_
  rw [h]
  exact zero_mem _

end AlgebraicSet

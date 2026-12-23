import Canon.Cluster.SemifieldClusterComplex
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.SemifieldSeed.MutationSystem
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Clusters and neighbours in the exchange graph

A mutation replaces exactly one element of the cluster, and the exchange graph is regular of
degree the number of labels.

## Main declarations

* `Cluster.SemifieldSeed.SeedClass.ncard_cluster_inter`: adjacent clusters share `n - 1` elements.
* `Cluster.SemifieldSeed.SeedClass.ncard_neighborSet`: each seed has `n` neighbours.
-/

namespace Cluster

open ClusterAlgebra

namespace SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The exchange variable is different from the variable that it replaces. -/
theorem exchangeVariable_ne (S : SemifieldSeed P F ι) (k : ι) : S.exchangeVariable k ≠ S.x k := by
  intro h
  have hx := S.algebraicIndependent
  let K := Algebra.adjoin (MonoidAlgebra ℤ P) (S.x '' {k}ᶜ)
  have hk : Transcendental K (S.x k) := hx.transcendental_adjoin (by simp)
  have hE : ∀ z ∈ Subfield.closure (K : Set F), IsAlgebraic K z := by
    intro z hz
    induction hz using Subfield.closure_induction with
    | mem z hz => exact isAlgebraic_algebraMap (⟨z, hz⟩ : K)
    | one => exact isAlgebraic_one
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | neg _ _ h1 => exact h1.neg
    | inv _ _ h1 => exact h1.inv
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hc : ∀ p : P, coeff p ∈ Subfield.closure (K : Set F) := fun p =>
    Subfield.subset_closure (K.algebraMap_mem _)
  have hxm : ∀ i, i ≠ k → S.x i ∈ Subfield.closure (K : Set F) := fun i hi =>
    Subfield.subset_closure (Algebra.subset_adjoin ⟨i, by simpa using hi, rfl⟩)
  refine hk (IsAlgebraic.of_pow two_pos (?_ : IsAlgebraic K (S.x k ^ 2)))
  refine hE _ ?_
  have hsq : S.x k ^ 2 = (coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat +
      ∏ i, S.x i ^ (-S.B i k).toNat) / coeff (S.y k + 1) := by
    nth_rw 1 [pow_two, ← h]
    rw [exchangeVariable]
    have h1 : (coeff (S.y k + 1) : F) ≠ 0 := ((Group.isUnit _).map coeff).ne_zero
    have h2 := hx.ne_zero k
    field_simp
  rw [hsq]
  exact div_mem (S.exchange_mem k _ hc hxm) (hc _)

/-- The replaced variable is not in the mutated cluster. -/
theorem x_notMem_range_mutate (S : SemifieldSeed P F ι) (k : ι) :
    S.x k ∉ Set.range (S.mutate k).x := by
  rintro ⟨i, hi⟩
  change Function.update S.x k (S.exchangeVariable k) i = S.x k at hi
  rcases eq_or_ne i k with rfl | h
  · exact S.exchangeVariable_ne i (by simpa using hi)
  · rw [Function.update_of_ne h] at hi
    exact h (S.algebraicIndependent.injective hi)

/-- The variables common to a cluster and its mutation at `k` are those with other labels. -/
theorem range_inter_range_mutate (S : SemifieldSeed P F ι) (k : ι) :
    Set.range S.x ∩ Set.range (S.mutate k).x = S.x '' {k}ᶜ := by
  ext z
  constructor
  · rintro ⟨⟨i, rfl⟩, hz⟩
    exact ⟨i, fun h => S.x_notMem_range_mutate k (by rwa [show i = k from h] at hz), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, i, Function.update_of_ne (show i ≠ k from hi) _ _⟩

/-- Relabelling is an equivalence relation. -/
theorem equivalence_isRelabellingOf (S₀ : SemifieldSeed P F ι) :
    Equivalence fun S T : {S : SemifieldSeed P F ι // S₀.Reachable S} =>
      IsRelabellingOf T.1 S.1 where
  refl _ := ⟨1, rfl, rfl, rfl⟩
  symm := fun {S T} ⟨σ, hx, hy, hB⟩ => ⟨σ⁻¹, by ext; simp [hx], by ext; simp [hy],
    by ext; simp [hB]⟩
  trans := fun {S T U} ⟨σ, hx, hy, hB⟩ ⟨τ, hx', hy', hB'⟩ => ⟨σ * τ, by ext; simp [hx, hx'],
    by ext; simp [hy, hy'], by ext; simp [hB, hB']⟩

variable {S₀ : SemifieldSeed P F ι}

/-- Two seeds of one class differ by a relabelling, which carries mutations to mutations. -/
theorem exists_mk_mutate_eq {S T : SemifieldSeed P F ι} (hS : S₀.Reachable S)
    (hT : S₀.Reachable T) (h : SeedClass.mk S₀ S hS = SeedClass.mk S₀ T hT) (k : ι) :
    ∃ l, SeedClass.mk S₀ (T.mutate k) (hT.tail ⟨k, rfl⟩) =
      SeedClass.mk S₀ (S.mutate l) (hS.tail ⟨l, rfl⟩) := by
  obtain ⟨σ, hx, hy, hB⟩ := (equivalence_isRelabellingOf S₀).eqvGen_iff.1 (Quot.eqvGen_exact h)
  obtain rfl : T = relabel σ S := SemifieldSeed.ext hx hy hB
  exact ⟨σ k, (Quot.sound ⟨σ, congrArg SemifieldSeed.x (mutate_relabel σ S k),
    congrArg SemifieldSeed.y (mutate_relabel σ S k), congrArg SemifieldSeed.B (mutate_relabel σ S k)⟩).symm⟩

/-- The neighbours of a seed are the classes of its mutations. -/
theorem neighborSet_mk {S : SemifieldSeed P F ι} (hS : S₀.Reachable S) :
    S₀.exchangeGraph.neighborSet (SeedClass.mk S₀ S hS) =
      Set.range fun k => SeedClass.mk S₀ (S.mutate k) (hS.tail ⟨k, rfl⟩) := by
  ext D
  constructor
  · rintro ⟨-, ⟨T, hT, k, hC, rfl⟩ | ⟨T, hT, k, rfl, hC⟩⟩
    · exact (exists_mk_mutate_eq hS hT hC k).imp fun _ h => h.symm
    · obtain ⟨l, hl⟩ := exists_mk_mutate_eq hS _ hC k
      refine ⟨l, hl.symm.trans ?_⟩
      simp only [mutate_mutate]
  · rintro ⟨k, rfl⟩
    refine ⟨fun h => ?_, Or.inl ⟨S, hS, k, rfl, rfl⟩⟩
    have := congrArg SeedClass.cluster h
    exact S.x_notMem_range_mutate k ((Set.ext_iff.1 this
      ⟨S.x k, Set.mem_biUnion hS ⟨k, rfl⟩⟩).1 ⟨k, rfl⟩)

namespace SeedClass

/-- The cluster of the class of `S`, as a set of elements of the field, is the range of `S.x`. -/
theorem image_cluster_mk {S : SemifieldSeed P F ι} (hS : S₀.Reachable S) :
    Subtype.val '' (SeedClass.mk S₀ S hS).cluster = Set.range S.x := by
  ext z
  exact ⟨fun ⟨_, hw, h⟩ => h ▸ hw, fun hz => ⟨⟨z, Set.mem_biUnion hS hz⟩, hz, rfl⟩⟩

/-- Adjacent clusters share all but one element. -/
theorem ncard_cluster_inter {C D : S₀.SeedClass} (h : S₀.exchangeGraph.Adj C D) :
    (C.cluster ∩ D.cluster).ncard = Fintype.card ι - 1 := by
  induction C using Quot.ind with
  | mk S =>
    obtain ⟨k, rfl⟩ := (Set.ext_iff.1 (neighborSet_mk S.2) D).1 h
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.image_inter Subtype.val_injective]
    erw [image_cluster_mk S.2, image_cluster_mk (S.2.tail ⟨k, rfl⟩)]
    rw [range_inter_range_mutate, Set.ncard_image_of_injective _ S.1.algebraicIndependent.injective,
      Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]

/-- The exchange graph is regular: a seed has as many neighbours as there are labels. -/
theorem ncard_neighborSet (C : S₀.SeedClass) :
    (S₀.exchangeGraph.neighborSet C).ncard = Fintype.card ι := by
  induction C using Quot.ind with
  | mk S =>
    rw [show Quot.mk _ S = SeedClass.mk S₀ S.1 S.2 from rfl, neighborSet_mk,
      Set.ncard_range_of_injective, Nat.card_eq_fintype_card]
    intro k l h
    by_contra hkl
    have hc : Set.range (S.1.mutate k).x = Set.range (S.1.mutate l).x :=
      ((image_cluster_mk (S.2.tail ⟨k, rfl⟩)).symm.trans
        (congrArg (fun C : S₀.SeedClass => Subtype.val '' C.cluster) h)).trans
          (image_cluster_mk (S.2.tail ⟨l, rfl⟩))
    exact S.1.x_notMem_range_mutate k (hc ▸ ⟨k, Function.update_of_ne hkl _ _⟩)

end SeedClass

end SemifieldSeed

end Cluster

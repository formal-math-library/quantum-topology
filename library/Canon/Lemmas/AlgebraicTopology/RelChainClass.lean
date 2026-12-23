/-
The class of a finite chain in relative homology.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.SingularHomology.DetectionBasic

/-!
# The class of a finite chain in relative homology

A finite integer combination `z` of singular simplices of a space `X` whose boundary is carried
by a subset `S` is a cycle of `X` modulo `S`, and so it has a class in the relative homology
`H_n(X, S; ℤ)`.  This file names that class and relates the relation
`AlgebraicTopology.HomologousRel` between finite chains to equality of classes.

## Main definitions

* `AlgebraicTopology.relChainClass S n z`: the class of the chain `z` in `H_n(X, S; ℤ)`.

## Main results

* `AlgebraicTopology.relChainClass_eq_of_homologousRel`: chains which are homologous relative to
  `S` have the same class.
* `AlgebraicTopology.relChainClass_add`, `AlgebraicTopology.relChainClass_zsmul`: the class is
  additive on cycles modulo `S`.
* `AlgebraicTopology.exists_relChainClass_eq`: every class of positive degree is the class of a
  finite chain.
* `AlgebraicTopology.restrict_relChainClass`: the restriction `H_n(X | A; ℤ) → H_n(X | B; ℤ)` sends
  the class of a chain to the class of the same chain.
-/

open CategoryTheory Limits Set

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The class in the relative homology `H_n(X, S; ℤ)` of a finite chain `z` whose boundary is
carried by `S`: the class of its image among the relative chains of `X` modulo `S`.  For a chain
whose boundary is not carried by `S` the value is `0`. -/
def relChainClass (S : Set X) (n : ℕ) (z : singularChain X n) :
    relativeHomology ℤ (univ : Set X) S (subset_univ S) n :=
  cycleClass ℤ (relativeChainComplex ℤ univ S (subset_univ S)) n (toRelativeChain S n z)

variable {S : Set X} {n : ℕ}

/-- A finite chain whose boundary is carried by `S` is a cycle modulo `S`. -/
theorem isCycle_toRelativeChain {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1)) :
    IsCycle ℤ (relativeChainComplex ℤ univ S (subset_univ S)) n (toRelativeChain S n z) := by
  cases n with
  | zero => exact isCycle_zero ℤ _
  | succ j =>
    rw [isCycle_succ_iff, ← toRelativeChain_singularChainBoundary]
    exact toRelativeChain_eq_zero_of_mem _ _ hz

/-- **Homologous chains have the same class.**  If the boundary of `z` is carried by `S` and
`z'` is homologous to `z` relative to `S`, then `z` and `z'` have the same class in
`H_n(X, S; ℤ)`. -/
theorem relChainClass_eq_of_homologousRel {z z' : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (h : HomologousRel S z z') : relChainClass S n z = relChainClass S n z' := by
  obtain ⟨w, u, hu, hw⟩ := h
  have hcyc := isCycle_toRelativeChain hz
  have h1 := congrArg (toRelativeChain S n) hw
  rw [toRelativeChain_singularChainBoundary, map_sub, map_sub,
    toRelativeChain_eq_zero_of_mem _ _ hu, sub_zero] at h1
  have h2 : toRelativeChain S n z' = toRelativeChain S n z +
      ((relativeChainComplex ℤ univ S (subset_univ S)).d (n + 1) n).hom
        (toRelativeChain S (n + 1) w) := by
    rw [h1]
    abel
  unfold relChainClass
  rw [h2, cycleClass_add ℤ n _ _ hcyc (isCycle_d ℤ n _), cycleClass_d, add_zero]

/-- The class of a sum of two chains whose boundaries are carried by `S` is the sum of their
classes. -/
theorem relChainClass_add {z z' : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hz' : singularChainBoundary X n z' ∈ singularChainsIn X S (n - 1)) :
    relChainClass S n (z + z') = relChainClass S n z + relChainClass S n z' := by
  unfold relChainClass
  rw [map_add, cycleClass_add ℤ n _ _ (isCycle_toRelativeChain hz) (isCycle_toRelativeChain hz')]
  rfl

/-- The class of an integer multiple of a chain whose boundary is carried by `S` is the multiple
of its class. -/
theorem relChainClass_zsmul {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1)) (m : ℤ) :
    relChainClass S n (m • z) = m • relChainClass S n z := by
  unfold relChainClass
  rw [map_zsmul, (cycleClass_zsmul _ n m _ (isCycle_toRelativeChain hz)).2]
  rfl

/-- The class of the zero chain is zero. -/
theorem relChainClass_zero : relChainClass S n (0 : singularChain X n) = 0 := by
  unfold relChainClass
  rw [map_zero, cycleClass_zero]
  rfl

/-- **Every class is the class of a finite chain.**  Every class of `H_(d+1)(X, S; ℤ)` is the
class of a finite chain whose boundary is carried by `S`. -/
theorem exists_relChainClass_eq (S : Set X) (d : ℕ)
    (κ : relativeHomology ℤ (univ : Set X) S (subset_univ S) (d + 1)) :
    ∃ z : singularChain X (d + 1),
      singularChainBoundary X (d + 1) z ∈ singularChainsIn X S d ∧
        relChainClass S (d + 1) z = κ := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ (d + 1) κ
  obtain ⟨z, rfl⟩ := toRelativeChain_surjective S (d + 1) x
  refine ⟨z, ?_, rfl⟩
  rw [isCycle_succ_iff, ← toRelativeChain_singularChainBoundary,
    toRelativeChain_eq_zero_iff] at hx
  exact hx

/-- **Restriction of the class of a chain.**  For `B ⊆ A` the restriction
`H_n(X | A; ℤ) → H_n(X | B; ℤ)` sends the class along `A` of a finite chain whose boundary misses
`A` to the class of the same chain along `B`. -/
theorem restrict_relChainClass {A B : Set X} (h : B ⊆ A) {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X Aᶜ (n - 1)) :
    (homologyAlong.restrict ℤ h n).hom (relChainClass Aᶜ n z) = relChainClass Bᶜ n z := by
  have hm : MapsTo (ContinuousMap.id X) Aᶜ Bᶜ := fun _ hx => compl_subset_compl.2 h hx
  have h1 := relativeHomology.map_cycleClass ℤ (subset_univ Aᶜ) n (ContinuousMap.id X)
    (subset_univ Bᶜ) (mapsTo_univ _ _) hm
    (((singularChainMap ℤ (toUniv X)).f n).hom ((singularChainLinearEquivFinsupp ℤ X n).symm z))
    (isCycle_toRelativeChain hz)
  rw [restrictPair_id, singularChainMap_id] at h1
  exact h1

end AlgebraicTopology

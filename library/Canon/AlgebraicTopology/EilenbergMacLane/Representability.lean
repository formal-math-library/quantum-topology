import Canon.AlgebraicTopology.Cohomotopy.Basic
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup


universe u v

open Topology ContinuousMap

structure EilenbergMacLaneCWModel (G : Type v) [Group G] (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] [CWSpace X] (x₀ : X) where
  iso : HomotopyGroup (Fin n) X x₀ ≃* G
  subsingleton (i : ℕ) : i ≠ n → Subsingleton (HomotopyGroup (Fin i) X x₀)
  openCell_subset (m : ℕ) : m < n → ∀ j : RelCWComplex.cell (Set.univ : Set X) m,
    RelCWComplex.openCell (C := (Set.univ : Set X)) m j ⊆ {x₀}

namespace AlgebraicTopology

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}

noncomputable def evaluationMap {K : Type u} [TopologicalSpace K]
    (ι : relativeSingularCohomology R M (TopCat.of K) {∅} n) {X : Type u} [TopologicalSpace X]
    (f : C(X, K)) : relativeSingularCohomology R M (TopCat.of X) {∅} n :=
  relativeSingularCohomologyMap R M (TopCat.ofHom f) (Set.mapsTo_empty _ _) n ι

def IsFundamentalClass {K : Type u} [TopologicalSpace K] (k₀ : K)
    (α : relativeSingularCohomology R M (TopCat.of K) {∅} n) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWSpace X] (x₀ : X),
    (∃ j, x₀ ∈ RelCWComplex.openCell (C := (Set.univ : Set X)) 0 j) →
      (∀ a : relativeSingularCohomology R M (TopCat.of X) {∅} n,
        ∃ f : BasedMap x₀ k₀, evaluationMap α f.1 = a) ∧
      ∀ f g : BasedMap x₀ k₀, evaluationMap α f.1 = evaluationMap α g.1 →
        BasedHomotopic f.1 g.1 x₀ k₀

def IsUniversalExample {K : Type u} [TopologicalSpace K]
    (α : relativeSingularCohomology R M (TopCat.of K) {∅} n) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWSpace X]
    (a : relativeSingularCohomology R M (TopCat.of X) {∅} n), ∃ f : C(X, K), evaluationMap α f = a

end AlgebraicTopology

def BasedCohomotopy (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) : Type u :=
  Quot fun f g : BasedMap x₀ (Cohomotopy.basepoint n) =>
    BasedHomotopic f.1 g.1 x₀ (Cohomotopy.basepoint n)

def BasedCohomotopy.mk {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}
    (f : BasedMap x₀ (Cohomotopy.basepoint n)) : BasedCohomotopy X x₀ n :=
  Quot.mk _ f

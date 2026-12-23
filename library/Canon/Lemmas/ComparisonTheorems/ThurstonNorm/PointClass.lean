/-
A point has a fundamental class of degree two.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.TopManifold.Double
import Canon.TopManifold.RelativeFundamentalClass

/-!
# A point with the formal properties of an oriented surface

The homology of degree two of a point is zero, so that `0` is a generator of it, and a fundamental
class of the point for an orientation in local homology of degree two.  A point is no surface; this
is used to show that being one has to be asked for.

## Main result

* `ComparisonTheorems.ThurstonNorm.exists_isRelativeFundamentalClass_singleton`: the class.
-/

open AlgebraicTopology Set TopManifold
open scoped Simplicial

namespace ComparisonTheorems.ThurstonNorm

/-- A space with at most one point has no homology of degree two modulo the empty set. -/
theorem eq_zero_of_subsingleton {T : Type} [TopologicalSpace T] [Subsingleton T] {A : Set T}
    (hA : A = ∅) (κ : relativeHomology ℤ (univ : Set T) A (subset_univ _) 2) : κ = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq A 1 κ
  have hsub (n : ℕ) : Subsingleton ((TopCat.toSSet.obj (TopCat.of T)) _⦋n⦌) := ⟨fun σ τ => by
    rw [← SingularSimplex.ofMap_toMap σ, ← SingularSimplex.ofMap_toMap τ]
    exact congrArg _ (ContinuousMap.ext fun t => Subsingleton.elim _ _)⟩
  suffices h : c = 0 by rw [h, relChainClass_zero]
  refine Finsupp.ext fun σ => ?_
  have h1 : c = Finsupp.single σ (c σ) := Finsupp.ext fun τ => by
    rw [Subsingleton.elim τ σ, Finsupp.single_eq_same]
  rw [h1, singularChainBoundary_single_succ, Fin.sum_univ_three] at hc
  subst hA
  obtain ⟨d, hd⟩ := hc
  have hd0 : d = 0 := Finsupp.ext fun τ => (SingularSimplex.toMap τ (stdSimplex.vertex 0)).2.elim
  rw [hd0, map_zero] at hd
  have h2 := DFunLike.congr_fun hd ((TopCat.toSSet.obj (TopCat.of T)).δ 0 σ)
  rw [Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of T)).δ 1 σ)
    ((TopCat.toSSet.obj (TopCat.of T)).δ 0 σ), Subsingleton.elim
    ((TopCat.toSSet.obj (TopCat.of T)).δ 2 σ) ((TopCat.toSSet.obj (TopCat.of T)).δ 0 σ)] at h2
  simpa using h2.symm

/-- A space with at most one point has no boundary points of dimension two. -/
theorem boundary_eq_empty_of_subsingleton (T : Type) [TopologicalSpace T] [Subsingleton T] :
    boundary 2 T = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨Φ, hΦ, -⟩ := id hx
  have := Nonempty.intro x
  obtain ⟨y, hy⟩ := (dense_compl_boundary_of_forall_exists_chart (n := 2) (M := T) fun z =>
    ⟨Φ, Subsingleton.elim x z ▸ hΦ⟩).nonempty
  exact hy (Subsingleton.elim x y ▸ hx)

/-- The class `0` is a fundamental class of a point, taken for a space of dimension two. -/
theorem exists_isRelativeFundamentalClass_singleton {M : Type} [TopologicalSpace M] (x : M) :
    ∃ ν : ROrientation ℤ 2 ↥(boundary 2 ↥({x} : Set M))ᶜ,
      IsRelativeFundamentalClass (n := 2) ν 0 := by
  have h (T : Type) [TopologicalSpace T] [Subsingleton T] (t : T)
      (κ : relativeHomology ℤ (univ : Set T) {t}ᶜ (subset_univ _) 2) : κ = 0 :=
    eq_zero_of_subsingleton (eq_empty_of_forall_notMem fun s (hs : s ∈ ({t}ᶜ : Set T)) =>
      hs (Subsingleton.elim s t)) κ
  have hspan (t : ↥(boundary 2 ↥({x} : Set M))ᶜ) (κ : homologyAlong ℤ {t} 2) :
      Submodule.span ℤ {κ} = ⊤ := eq_top_iff.2 fun κ' _ => by
    rw [h _ t κ', h _ t κ]
    exact Submodule.zero_mem _
  refine ⟨⟨fun t => ⟨0, hspan t 0⟩, fun t => ⟨univ, isOpen_univ, mem_univ t, 0,
    fun s _ => hspan s _, fun s _ => (h _ s _).trans (h _ s _).symm⟩⟩, fun t => ?_⟩
  exact (h _ (t : ↥({x} : Set M)) _).trans (h _ (t : ↥({x} : Set M)) _).symm

end ComparisonTheorems.ThurstonNorm

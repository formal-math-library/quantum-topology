import Canon.Analysis.Convex.EuclideanSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tests for simplices in Euclidean space

Affine independence and Mathlib's affine simplices, independence of the order of the vertices,
convexity, compactness, the dimension, points, segments, a triangle, the standard simplex, and
sets that are not simplices.
-/

namespace IsEuclideanSimplex

open Module

variable {m n : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}

/-- Linear independence of the differences from `v 0` is affine independence of the points. -/
theorem affineIndependent_iff_diff (v : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ (fun i : Fin n => v i.succ - v 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))]
  have h : ((fun i : {x : Fin (n + 1) // x ≠ 0} => v i -ᵥ v 0) ∘ finSuccAboveEquiv (0 : Fin (n + 1)))
      = fun i : Fin n => v i.succ - v 0 := by
    funext i
    simp [finSuccAboveEquiv_apply]
  rw [h]

/-- The condition on the differences from `v 0` is affine independence of the points, which
does not single out `v 0`. -/
theorem iff_affineIndependent :
    IsEuclideanSimplex n K ↔ ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin m),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v) := by
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, (affineIndependent_iff_diff v).mpr hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, (affineIndependent_iff_diff v).mp hv, rfl⟩

/-- The simplices are the closed interiors of Mathlib's affine simplices in `ℝ^m`. -/
theorem iff_exists_affineSimplex :
    IsEuclideanSimplex n K ↔
      ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin m)) n, K = s.closedInterior := by
  rw [iff_affineIndependent]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, (Affine.Simplex.convexHull_eq_closedInterior ⟨v, hv⟩)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.points, s.independent, (Affine.Simplex.convexHull_eq_closedInterior s).symm⟩

/-- The vertices may be listed in any order: the same points taken in another order, with
another first point, again satisfy the condition on the differences and span the same simplex. -/
theorem of_perm (v : Fin (n + 1) → EuclideanSpace ℝ (Fin m))
    (hv : LinearIndependent ℝ (fun i : Fin n => v i.succ - v 0)) (σ : Equiv.Perm (Fin (n + 1))) :
    LinearIndependent ℝ (fun i : Fin n => v (σ i.succ) - v (σ 0)) ∧
      IsEuclideanSimplex n (convexHull ℝ (Set.range (v ∘ σ))) ∧
      convexHull ℝ (Set.range (v ∘ σ)) = convexHull ℝ (Set.range v) := by
  have h := (affineIndependent_iff_diff (v ∘ σ)).mp
    (((affineIndependent_iff_diff v).mpr hv).comp_embedding σ.toEmbedding)
  exact ⟨h, ⟨v ∘ σ, h, rfl⟩, by rw [σ.surjective.range_comp]⟩

/-- A simplex is the intersection of all convex sets containing its vertices. -/
theorem eq_iInter_convex (v : Fin (n + 1) → EuclideanSpace ℝ (Fin m))
    (hv : LinearIndependent ℝ (fun i : Fin n => v i.succ - v 0)) :
    IsEuclideanSimplex n (⋂ (t : Set (EuclideanSpace ℝ (Fin m))) (_ : Set.range v ⊆ t)
      (_ : Convex ℝ t), t) :=
  ⟨v, hv, (convexHull_eq_iInter ℝ _).symm⟩

/-- A simplex is convex. -/
theorem convex (h : IsEuclideanSimplex n K) : Convex ℝ K := by
  obtain ⟨v, -, rfl⟩ := h
  exact convex_convexHull ℝ _

/-- A simplex is not empty. -/
theorem nonempty (h : IsEuclideanSimplex n K) : K.Nonempty := by
  obtain ⟨v, -, rfl⟩ := h
  exact (Set.range_nonempty v).convexHull

/-- A simplex is compact. -/
theorem isCompact (h : IsEuclideanSimplex n K) : IsCompact K := by
  obtain ⟨v, -, rfl⟩ := h
  exact (Set.finite_range v).isCompact_convexHull ℝ

/-- The number `n` is the dimension of the affine span of the simplex. -/
theorem finrank_vectorSpan (h : IsEuclideanSimplex n K) :
    finrank ℝ (vectorSpan ℝ K) = n := by
  obtain ⟨v, hv, rfl⟩ := iff_affineIndependent.mp h
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  exact hv.finrank_vectorSpan (by simp)

/-- A set is an `n`-simplex for at most one `n`. -/
theorem dim_unique {n' : ℕ} (h : IsEuclideanSimplex n K) (h' : IsEuclideanSimplex n' K) :
    n = n' := by
  rw [← h.finrank_vectorSpan, ← h'.finrank_vectorSpan]

/-- There is no `n`-simplex in `ℝ^m` for `n > m`. -/
theorem le_dim (h : IsEuclideanSimplex n K) : n ≤ m := by
  have h1 := h.finrank_vectorSpan
  have h2 : finrank ℝ (vectorSpan ℝ K) ≤ finrank ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.finrank_le _
  rw [h1] at h2
  simpa using h2

/-- The `0`-simplices are the points. -/
theorem zero_iff : IsEuclideanSimplex 0 K ↔ ∃ p, K = {p} := by
  constructor
  · rintro ⟨v, -, rfl⟩
    refine ⟨v 0, ?_⟩
    have : Set.range v = {v 0} := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; rw [Fin.fin_one_eq_zero i]; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    rw [this, convexHull_singleton]
  · rintro ⟨p, rfl⟩
    refine ⟨fun _ => p, linearIndependent_empty_type, ?_⟩
    rw [Set.range_const, convexHull_singleton]

/-- The `1`-simplices are the segments with distinct end points. -/
theorem one_iff : IsEuclideanSimplex 1 K ↔ ∃ p q, p ≠ q ∧ K = segment ℝ p q := by
  rw [iff_affineIndependent]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v 0, v 1, fun h => by simpa using hv.injective h, ?_⟩
    have : Set.range v = {v 0, v 1} := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    rw [this, convexHull_pair]
  · rintro ⟨p, q, hpq, rfl⟩
    refine ⟨![p, q], affineIndependent_of_ne ℝ hpq, ?_⟩
    rw [Matrix.range_cons_cons_empty, convexHull_pair]

/-- The empty set is not a simplex. -/
theorem not_empty : ¬ IsEuclideanSimplex n (∅ : Set (EuclideanSpace ℝ (Fin m))) := by
  rintro ⟨v, -, h⟩
  have : (convexHull ℝ (Set.range v)).Nonempty := (Set.range_nonempty v).convexHull
  rw [← h] at this
  exact Set.not_nonempty_empty this

/-- A segment is not a `2`-simplex: three points on a line do not span a triangle. -/
theorem not_two_segment (p q : EuclideanSpace ℝ (Fin m)) :
    ¬ IsEuclideanSimplex 2 (segment ℝ p q) := by
  intro h
  have h1 := h.finrank_vectorSpan
  rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
    vectorSpan_pair] at h1
  have h2 := finrank_span_finset_le_card (R := ℝ) ({p -ᵥ q} : Finset (EuclideanSpace ℝ (Fin m)))
  rw [Finset.coe_singleton, Finset.card_singleton] at h2
  change finrank ℝ (ℝ ∙ (p -ᵥ q)) ≤ 1 at h2
  omega

/-- The whole space `ℝ^(m+1)` is not a simplex, since it is not compact. -/
theorem not_univ : ¬ IsEuclideanSimplex n (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rintro ⟨v, -, h⟩
  have hc : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [h]; exact (Set.finite_range v).isCompact_convexHull ℝ
  exact noncompact_univ _ hc 

/-- The standard `n`-simplex, the hull of the standard basis of `ℝ^(n+1)`, is an `n`-simplex. -/
theorem standard : IsEuclideanSimplex n
    (convexHull ℝ (Set.range fun i : Fin (n + 1) => (EuclideanSpace.single i (1 : ℝ)))) := by
  refine iff_affineIndependent.mpr ⟨_, ?_, rfl⟩
  have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.linearIndependent
  have h2 : ⇑(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis =
      fun i : Fin (n + 1) => (EuclideanSpace.single i (1 : ℝ)) := by
    funext i; simp
  rw [h2] at h
  exact h.affineIndependent

/-- The triangle with vertices `(0, 0)`, `(1, 0)`, `(0, 1)` is a `2`-simplex of the plane. -/
theorem triangle : IsEuclideanSimplex 2 (convexHull ℝ
    ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], ?_, ?_⟩
  · have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
    have h2 : ⇑(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
        fun i : Fin 2 => (![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] :
          Fin 3 → EuclideanSpace ℝ (Fin 2)) i.succ -
          (![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] :
          Fin 3 → EuclideanSpace ℝ (Fin 2)) 0 := by
      funext i
      fin_cases i <;> simp
    rw [h2] at h
    exact h
  · congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]
    simp [eq_comm]

end IsEuclideanSimplex

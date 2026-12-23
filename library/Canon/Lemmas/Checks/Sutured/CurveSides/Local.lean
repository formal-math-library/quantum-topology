/-
Restrictions of classes along closed sets to points, in small neighbourhoods and along paths.
-/
import Canon.Lemmas.SingularHomology.Detection

/-!
# Classes along a set that die at a point

A class of a manifold with boundary along a set that dies at one point of a preconnected subset of
its interior dies at all of them.  At a boundary point every class dies.

## Main results

* `Checks.CurveSides.restrict_eq_zero_of_isPreconnected`
-/

open AlgebraicTopology CategoryTheory Set Topology

namespace Checks.CurveSides

variable (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ} [NeZero n]

/-- Every neighbourhood of a point contains one on which the restriction of classes to each of its
points is injective. -/
theorem exists_nhds_restrict_injective
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ) {O : Set Y} {y : Y} (hO : O ∈ 𝓝 y) (i : ℕ) :
    ∃ A ∈ 𝓝 y, A ⊆ O ∧ ∀ (w : homologyAlong R A i) (x : Y) (hx : x ∈ A),
      (homologyAlong.restrict R (singleton_subset_iff.2 hx) i).hom w = 0 → w = 0 := by
  obtain ⟨U₀, φ₀, hU₀, hy₀, hφ₀⟩ := hY y
  set U : Set Y := U₀ ∩ interior O
  have hU : IsOpen U := hU₀.inter isOpen_interior
  have hy : y ∈ U := ⟨hy₀, mem_interior_iff_mem_nhds.2 hO⟩
  let φ : U → EuclideanHalfSpace n := fun x => φ₀ ⟨x, x.2.1⟩
  have hφ : IsOpenEmbedding φ := hφ₀.comp
    (IsOpenEmbedding.inclusion (inter_subset_left : U ⊆ U₀) (hU.preimage continuous_subtype_val))
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_closedBall_chart hU φ hφ ⟨y, hy⟩
  rcases (φ ⟨y, hy⟩).2.eq_or_lt with h0 | h0
  · obtain ⟨hK, hKc, hKU, hnhds⟩ := h (ε / 2) (half_pos hε) (half_lt_self hε)
    refine ⟨_, hnhds, ?_, fun w x _ _ => ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact interior_subset x.2.2
    · have := ModuleCat.isZero_iff_subsingleton.1
        (relativeHomology.isZero_compl_of_convex_of_boundary R hU φ hφ hK hKc hKU
          ⟨φ ⟨y, hy⟩, Metric.mem_closedBall_self (half_pos hε).le, h0.symm⟩ i)
      exact Subsingleton.elim _ _
  · set r := min (ε / 2) ((φ ⟨y, hy⟩).1 0 / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos h0)
    obtain ⟨hK, hKc, hKU, hnhds⟩ := h r hr ((min_le_left _ _).trans_lt (half_lt_self hε))
    have hpos : ∀ q ∈ (Subtype.val ⁻¹' Metric.closedBall (φ ⟨y, hy⟩).1 r :
        Set (EuclideanHalfSpace n)), 0 < q.1 0 := by
      intro q hq
      have h1 : ‖q.1 - (φ ⟨y, hy⟩).1‖ ≤ r := by
        rw [← dist_eq_norm]
        exact hq
      have h2 : |q.1 0 - (φ ⟨y, hy⟩).1 0| ≤ ‖q.1 - (φ ⟨y, hy⟩).1‖ := by
        simpa using PiLp.norm_apply_le (q.1 - (φ ⟨y, hy⟩).1) 0
      have h3 := (abs_le.1 (h2.trans (h1.trans (min_le_right _ _)))).1
      linarith
    refine ⟨_, hnhds, ?_, fun w x hx hw => ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact interior_subset x.2.2
    · have := homologyAlong.isIso_restrict_singleton_of_convex_of_interior R hU φ hφ hK hKc hKU
        hpos hx i
      exact (ConcreteCategory.bijective_of_isIso
        (homologyAlong.restrict R (singleton_subset_iff.2 hx) i)).1 (hw.trans (map_zero _).symm)

/-- **A class that dies at one point of a preconnected set dies at all of them.** -/
theorem restrict_eq_zero_of_isPreconnected
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ) {K P : Set Y} (hP : IsPreconnected P)
    (hPK : P ⊆ interior K) {i : ℕ} (α : homologyAlong R K i) {x y : Y} (hx : x ∈ P) (hy : y ∈ P)
    (h : (homologyAlong.restrict R (singleton_subset_iff.2 (interior_subset (hPK hx))) i).hom α =
      0) :
    (homologyAlong.restrict R (singleton_subset_iff.2 (interior_subset (hPK hy))) i).hom α = 0 := by
  let D : Y → Prop := fun y => ∀ hy : y ∈ K,
    (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom α = 0
  have key : ∀ p ∈ P, ∀ᶠ q in 𝓝[P] p, (D p → D q) ∧ (D q → D p) := by
    intro p hp
    obtain ⟨A, hA, hAK, hinj⟩ := exists_nhds_restrict_injective R hY
      (mem_interior_iff_mem_nhds.1 (hPK hp)) i
    have hd : ∀ q ∈ A, D q ↔ (homologyAlong.restrict R hAK i).hom α = 0 := fun q hq => by
      constructor
      · intro h
        refine hinj _ q hq ?_
        rw [homologyAlong.restrict_restrict]
        exact h (hAK hq)
      · intro h _
        rw [← homologyAlong.restrict_restrict R hAK (singleton_subset_iff.2 hq), h, map_zero]
    filter_upwards [nhdsWithin_le_nhds hA] with q hq
    have e := (hd p (mem_of_mem_nhds hA)).trans (hd q hq).symm
    exact ⟨e.1, e.2⟩
  exact hP.induction₂' (fun a b => D a → D b) key (fun _ _ _ _ _ _ hab hbc ha => hbc (hab ha))
    hx hy (fun _ => h) (interior_subset (hPK hy))

end Checks.CurveSides

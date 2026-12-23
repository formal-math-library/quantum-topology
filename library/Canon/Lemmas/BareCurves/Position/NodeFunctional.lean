/-
A functional on the fields along a curve tells whether they take its node apart.
-/
import Canon.Lemmas.BareCurves.Position.Near
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The functional of a node

A curve with one node may move with different velocities.  Those that do not take the node apart are
the zeros of a functional, which depends on the values at the points of the node only and vanishes
on the tangent vectors of the curve.

## Main results

* `BareCurves.IsMovingNode.eq_of_mem_interior`: the inner points are simple.
* `BareCurves.IsMovingNode.exists_functional`: **the functional**.
-/

open Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The last one of `n + 1` independent vectors of a space of this dimension may be replaced by
those vectors at which a functional does not vanish, if it vanishes at the others. -/
private theorem linearIndependent_iff_apply_ne_zero {n : ℕ} {T : Submodule ℝ E}
    (hT : finrank ℝ T = n + 1) {x y : Fin (n + 1) → E} (hx : LinearIndependent ℝ x)
    (hxT : ∀ j, x j ∈ T) (hy : y (Fin.last n) ∈ T)
    (hxy : ∀ j : Fin n, y j.castSucc = x j.castSucc) {l : E →L[ℝ] ℝ}
    (hl : ∀ j : Fin n, l (x j.castSucc) = 0) (hl' : l (x (Fin.last n)) ≠ 0) :
    LinearIndependent ℝ y ↔ l (y (Fin.last n)) ≠ 0 := by
  have h1 : Submodule.span ℝ (range x) = T :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hxT))
      (by rw [finrank_span_eq_card hx, hT, Fintype.card_fin])
  rw [linearIndependent_finSucc', show Fin.init y = Fin.init x from funext hxy]
  refine ⟨fun h h0 => h.2 ?_, fun h => ⟨(linearIndependent_finSucc'.1 hx).1, fun h2 => h ?_⟩⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h1 ▸ hy)
    rw [← hc, Fin.sum_univ_castSucc] at h0 ⊢
    have h2 : c (Fin.last n) = 0 := by simpa [hl, hl'] using h0
    rw [h2, zero_smul, add_zero]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h3 : Submodule.span ℝ (range (Fin.init x)) ≤ LinearMap.ker (l : E →ₗ[ℝ] ℝ) :=
      Submodule.span_le.2 (range_subset_iff.2 hl)
    exact h3 h2

omit [FiniteDimensional ℝ E] in
/-- A curve with one node, which comes apart, passes its inner points once. -/
theorem IsMovingNode.eq_of_mem_interior {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {u : S → X}
    {η : S → E} (h : IsMovingNode i u η) {p q : S} (hp : p ∈ (𝓡∂ 2).interior S)
    (hq : u q = u p) : q = p := by
  by_contra hne
  have h1 : p ∈ nodes i u := .inl ⟨q, hne, hq⟩
  have h2 : q ∈ nodes i u := .inl ⟨p, Ne.symm hne, hq.symm⟩
  obtain ⟨a, ha, b, hb, -, -, hn, -⟩ | ⟨a, -, hn, -⟩ := h <;> rw [hn] at h1 h2
  · obtain rfl | rfl := h1 <;>
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hp ‹_›
  · exact hne (h2.trans h1.symm)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {J₀ : EndoField E X} {u : S → X} {η : S → E}

/-- **The functional of a node.** -/
theorem IsMovingNode.exists_functional (h : IsMovingNode i u η)
    (hu : IsMapFamily (fun _ : Fin 0 → ℝ => J₀) i univ fun _ => u)
    (hη : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ a, η p = threefoldDeriv i m a) :
    ∃ (p q : S) (a b : E →L[ℝ] ℝ), (∀ x, a (curveDeriv u p x) = 0) ∧
      (∀ x, b (curveDeriv u q x) = 0) ∧ ∀ ξ : S → E,
        (∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ a, ξ p = threefoldDeriv i m a) →
          (IsMovingNode i u ξ ↔ a (ξ p) + b (ξ q) ≠ 0) := by
  have hi := hu.isSmoothEmbedding
  have hx (r : S) (x : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := E) u r x =
      x 0 • curveDeriv (E := E) u r (EuclideanSpace.single 0 (1 : ℝ)) + x 1 • edgeDeriv E u r := by
    rw [edgeDeriv, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  obtain ⟨p, hp, q, hq, hpq, hpq', hn, hl⟩ | ⟨p, hp, hn, hl⟩ := h
  · -- a double point on the boundary
    have hT (m : M) : finrank ℝ (threefoldTangent E i m) = 2 + 1 :=
      (LinearMap.finrank_range_of_inj (f := (threefoldDeriv (E := E) i m).toLinearMap)
        (hi.isImmersion.injective_mfderiv (by simp) m)).trans finrank_euclideanSpace_fin
    obtain ⟨m, hm⟩ := hu.mapsTo 0 (mem_univ _) hp
    have hm' : i m = u q := hm.trans hpq'
    have hsub {ξ : S → E} (hξ : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧
        ∃ a, ξ p = threefoldDeriv i m a) : ξ p - ξ q ∈ threefoldTangent E i m := by
      obtain ⟨m₁, hm₁, α, hα⟩ := hξ p hp
      obtain ⟨m₂, hm₂, β, hβ⟩ := hξ q hq
      rw [hα, hβ, hi.isEmbedding.injective (hm₁.trans hm.symm),
        hi.isEmbedding.injective (hm₂.trans hm'.symm)]
      exact sub_mem ⟨α, rfl⟩ ⟨β, rfl⟩
    obtain ⟨hep, c, hc, hcp⟩ := NearMaps.exists_edge hu hp hm
    obtain ⟨heq, d, hd, hdq⟩ := NearMaps.exists_edge hu hq hm'
    have h1 : LinearIndependent ℝ ![edgeDeriv E u p, edgeDeriv E u q] :=
      LinearIndependent.pair_iff.2 fun r s hrs => by
        have h2 := Fintype.linearIndependent_iff.1 hl ![r, s, 0]
          (by simpa [Fin.sum_univ_succ] using hrs)
        exact ⟨h2 0, h2 1⟩
    have h2 : η p - η q ∉ (curveDeriv (E := E) u p).range ⊔ (curveDeriv (E := E) u q).range := by
      intro h2
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Submodule.mem_sup.1 h2
      replace hxy : curveDeriv (E := E) u p x + curveDeriv (E := E) u q y = η p - η q := hxy
      rw [hx p x, hx q y] at hxy
      obtain ⟨h3, h4⟩ := NearMaps.eq_zero_of_sub_mem_threefoldTangent hu hep heq h1 hc hd hcp hdq
        (y := x 0) (z := -y 0) (by
          convert! sub_mem (hsub hη) (add_mem (Submodule.smul_mem _ (x 1) hep)
            (Submodule.smul_mem _ (y 1) heq)) using 1
          rw [← hxy]
          module)
      rw [h3, neg_eq_zero.1 h4, zero_smul, zero_smul, zero_add, zero_add] at hxy
      have h5 := Fintype.linearIndependent_iff.1 hl ![x 1, y 1, -1] (by
        simp [Fin.sum_univ_succ, ← hxy])
      simpa using h5 2
    obtain ⟨l, hl0, hlW⟩ := Submodule.exists_le_ker_of_notMem h2
    let l' : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
    have hlp (x) : l' (curveDeriv u p x) = 0 := hlW (Submodule.mem_sup_left ⟨x, rfl⟩)
    have hlq (x) : l' (curveDeriv u q x) = 0 := hlW (Submodule.mem_sup_right ⟨x, rfl⟩)
    refine ⟨p, q, l', -l', hlp, fun x => neg_eq_zero.2 (hlq x), fun ξ hξ => ?_⟩
    have key := linearIndependent_iff_apply_ne_zero (hT m) hl (T := threefoldTangent E i m)
      (y := ![edgeDeriv E u p, edgeDeriv E u q, ξ p - ξ q]) (l := l') (fun j => by
        fin_cases j
        exacts [hep, heq, hsub hη]) (hsub hξ) (fun j => by fin_cases j <;> rfl) (fun j => by
          fin_cases j
          exacts [hlp _, hlq _]) hl0
    rw [neg_apply, ← sub_eq_add_neg, ← map_sub]
    refine Iff.trans ⟨?_, fun h => .inl ⟨p, hp, q, hq, hpq, hpq', hn, h⟩⟩ key
    rintro (⟨p', -, q', -, hpq'', -, hn', h⟩ | ⟨p', -, hn', -⟩)
    · rw [hn] at hn'
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Set.pair_eq_pair_iff.1 hn'
      · exact h
      · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
        have h3 := Fintype.linearIndependent_iff.1 h ![g 1, g 0, -g 2] (by
          rw [← hg]
          simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
          simp
          module)
        intro j
        fin_cases j
        exacts [h3 1, h3 0, neg_eq_zero.1 (h3 2)]
    · have h3 : p ∈ ({p'} : Set S) := hn' ▸ hn ▸ mem_insert p _
      have h4 : q ∈ ({p'} : Set S) := hn' ▸ hn ▸ mem_insert_of_mem p rfl
      exact (hpq (h3.trans h4.symm)).elim
  · -- an inner point on the threefold
    obtain ⟨m, hm⟩ : u p ∈ range i := by
      obtain ⟨q, hqp, hq⟩ | h := hn.symm.subset (mem_singleton p)
      · have h1 : q ∈ nodes i u := .inl ⟨p, hqp.symm, hq.symm⟩
        exact (hqp (hn.subset h1)).elim
      · exact h.2
    replace hl := hl m hm
    have h2 := (linearIndependent_finSucc'.1 hl).2
    obtain ⟨l, hl0, hlW⟩ := Submodule.exists_le_ker_of_notMem h2
    let l' : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
    have hlj (j : Fin 5) := hlW (Submodule.subset_span ⟨j, rfl⟩)
    refine ⟨p, p, l', 0, fun x => ?_, fun _ => rfl, fun ξ _ => ?_⟩
    · rw [hx p x, map_add, map_smul, map_smul,
        show l' (curveDeriv (E := E) u p (EuclideanSpace.single 0 (1 : ℝ))) = 0 from hlj 0,
        show l' (edgeDeriv E u p) = 0 from hlj 1, smul_zero, smul_zero, add_zero]
    have key := linearIndependent_iff_apply_ne_zero (T := ⊤)
      ((finrank_top ℝ E).trans hu.finrank_eq) hl
      (y := ![curveDeriv u p (EuclideanSpace.single 0 (1 : ℝ)), edgeDeriv E u p,
        threefoldDeriv i m (EuclideanSpace.single 0 (1 : ℝ)),
        threefoldDeriv i m (EuclideanSpace.single 1 (1 : ℝ)),
        threefoldDeriv i m (EuclideanSpace.single 2 (1 : ℝ)), ξ p]) (l := l') (fun _ => trivial)
          trivial (fun j => by fin_cases j <;> simp) hlj hl0
    rw [zero_apply, add_zero]
    refine Iff.trans ⟨?_, fun h => .inr ⟨p, hp, hn, fun m' hm' => ?_⟩⟩ key
    · rintro (⟨p', -, q', -, hpq'', -, hn', h⟩ | ⟨p', -, hn', h⟩)
      · have h3 : p' ∈ ({p} : Set S) := hn ▸ hn' ▸ mem_insert p' _
        have h4 : q' ∈ ({p} : Set S) := hn ▸ hn' ▸ mem_insert_of_mem p' rfl
        exact (hpq'' (h3.trans h4.symm)).elim
      · obtain rfl : p = p' := singleton_injective (hn.symm.trans hn')
        exact h m hm
    · rwa [hi.isEmbedding.injective (hm'.trans hm.symm)]

end BareCurves

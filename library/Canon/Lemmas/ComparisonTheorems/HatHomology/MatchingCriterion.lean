/-
Matchings for which all supported chain maps are bijective in homology have no cycles.
-/
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Logic.Relation

/-!
# Matchings without cycles

Let a matching by units, with given supports of the other entries, make every chain map bijective in
homology.  Then the supports form no cycle along the matching: a cycle would give a map with ones on
the diagonal that is not surjective.

## Main results

* `ComparisonTheorems.HatHomology.not_transGen_self_of_surjective`: a relation along which all
  unitriangular maps are surjective has no cycles.
* `ComparisonTheorems.HatHomology.not_transGen_self_of_criterion`: the matchings.
-/

open Finsupp Relation

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- A relation has no cycles when all endomorphisms with ones on the diagonal and the other entries
along the relation are surjective. -/
theorem not_transGen_self_of_surjective {V : Type*} {r : V → V → Prop}
    (h : ∀ M : (V →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ), (∀ p, M (single p 1) p = 1) →
      (∀ p q, p ≠ q → M (single p 1) q ≠ 0 → r p q) → Function.Surjective M) (p : V) :
    ¬ TransGen (fun p q => p ≠ q ∧ r p q) p p := by
  classical
  intro hp
  set r' : V → V → Prop := fun p q => p ≠ q ∧ r p q
  -- the vertices on cycles through `p`, each with a successor
  set C : Set V := {q | TransGen r' p q ∧ TransGen r' q p} with hC
  have hnext : ∀ q ∈ C, ∃ s ∈ C, r' q s := fun q hq => by
    obtain ⟨s, hqs, hsp⟩ := TransGen.head'_iff.1 hq.2
    exact ⟨s, ⟨hq.1.tail hqs, TransGen.trans_right hsp hp⟩, hqs⟩
  choose! s hsC hs using hnext
  set M : (V →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ) := Finsupp.lift (V →₀ ℤ) ℤ V fun q =>
    if q ∈ C then single q 1 - single (s q) 1 else single q 1
  set ε : (V →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lift ℤ ℤ V fun q => if q ∈ C then 1 else 0
  have hM : ∀ q, M (single q 1) = if q ∈ C then single q 1 - single (s q) 1 else single q 1 :=
    fun q => by simp [M]
  have hε : ∀ q, ε (single q 1) = if q ∈ C then 1 else 0 := fun q => by simp [ε]
  have hεM : ε ∘ₗ M = 0 := Finsupp.lhom_ext' fun q => LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, lsingle_apply, hM]
    split_ifs with hq
    · simp [hε, hq, hsC q hq]
    · simp [hε, hq]
  obtain ⟨v, hv⟩ := h M (fun q => by
      rw [hM]
      split_ifs with hq
      · simp [(hs q hq).1.symm]
      · simp)
    (fun q t hqt hne => by
      rw [hM] at hne
      split_ifs at hne with hq
      · obtain rfl : s q = t := by
          by_contra hst
          simp [hqt, hst] at hne
        exact (hs q hq).2
      · simp [hqt] at hne) (single p 1)
  have h1 : ε (single p 1) = 0 := hv ▸ LinearMap.congr_fun hεM v
  rw [hε, if_pos ⟨hp, hp⟩] at h1
  exact one_ne_zero h1

variable {X Y E : Type*}

/-- **No cycles along a matching.**  Let `P` and `Q` be the supports of the entries of a chain map
and of the differential of its target.  If all such maps with units on a matching are surjective in
homology, the supports form no cycle along it. -/
theorem not_transGen_self_of_criterion (e : X ⊕ (E ⊕ E) ≃ Y) {P : X → Y → Prop} {Q : Y → Y → Prop}
    (hP : ∀ x, P x (e (.inl x))) (hQ : ∀ m, Q (e (.inr (.inl m))) (e (.inr (.inr m))))
    (h : ∀ (dX : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)) (dY : (Y →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ))
      (F : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)), dX ∘ₗ dX = 0 → dY ∘ₗ dY = 0 → F ∘ₗ dX = dY ∘ₗ F →
      (∀ x, IsUnit (F (single x 1) (e (.inl x)))) →
      (∀ m, IsUnit (dY (single (e (.inr (.inl m))) 1) (e (.inr (.inr m))))) →
      (∀ x y, F (single x 1) y ≠ 0 → P x y) → (∀ y y', dY (single y 1) y' ≠ 0 → Q y y') →
      ∀ u, dY u = 0 → ∃ u', dX u' = 0 ∧ u - F u' ∈ LinearMap.range dY) (p : X ⊕ E) :
    ¬ TransGen (fun p q => p ≠ q ∧ Sum.elim P (fun m => Q (e (.inr (.inl m)))) p
      (e (Sum.map id Sum.inr q))) p p := by
  classical
  refine not_transGen_self_of_surjective (fun M h1 hM v => ?_) p
  -- the targets of the matching, and the map on them
  have hj : Function.Injective fun q : X ⊕ E => e (Sum.map id Sum.inr q) :=
    e.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
  have hs : Function.Injective fun m : E => e (.inr (.inl m)) :=
    e.injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  set ι : (X ⊕ E →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ) := lmapDomain ℤ ℤ fun q => e (Sum.map id Sum.inr q)
  set κ : (Y →₀ ℤ) →ₗ[ℤ] (E →₀ ℤ) := lcomapDomain (fun m => e (.inr (.inl m))) hs
  have hι : ∀ w q, ι w (e (Sum.map id Sum.inr q)) = w q := fun w q => mapDomain_apply hj w q
  have hιi : Function.Injective ι := mapDomain_injective hj
  have hκι : ∀ w, κ (ι w) = 0 := fun w => Finsupp.ext fun m =>
    mapDomain_of_notMem_range w _ <| by
      rintro ⟨x | i, hq⟩ <;> simpa using e.injective hq
  have hκ : ∀ m, κ (single (e (.inr (.inl m))) 1) = single m 1 := fun m =>
    Finsupp.ext fun i => by simp [κ, single_apply]
  have hentry : ∀ q y, ι (M (single q 1)) y ≠ 0 →
      Sum.elim P (fun m => Q (e (.inr (.inl m)))) q y := fun q y hy => by
    by_cases hr : y ∈ Set.range fun q : X ⊕ E => e (Sum.map id Sum.inr q)
    · obtain ⟨t, rfl⟩ := hr
      by_cases hqt : q = t
      · subst hqt
        rcases q with x | m
        exacts [hP x, hQ m]
      · exact hM q t hqt (hι _ t ▸ hy)
    · exact absurd (mapDomain_of_notMem_range _ _ hr) hy
  have hdiag : ∀ q, ι (M (single q 1)) (e (Sum.map id Sum.inr q)) = 1 := fun q =>
    (hι _ q).trans (h1 q)
  have hκ₀ : ∀ q, κ (single (e (Sum.map id Sum.inr q)) 1) = 0 := fun q => by
    simpa [ι] using hκι (single q 1)
  obtain ⟨u, -, w, hw⟩ := h 0 (ι ∘ₗ M ∘ₗ lmapDomain ℤ ℤ Sum.inr ∘ₗ κ)
    (ι ∘ₗ M ∘ₗ lmapDomain ℤ ℤ Sum.inl) (LinearMap.comp_zero _)
    (LinearMap.ext fun v => by simp [hκι]) (LinearMap.ext fun v => by simp [hκι])
    (fun x => by simpa using isUnit_iff_exists_inv.2 ⟨1, (mul_one _).trans (hdiag (.inl x))⟩)
    (fun m => by simpa [hκ] using
      isUnit_iff_exists_inv.2 ⟨1, (mul_one _).trans (hdiag (.inr m))⟩)
    (fun x y hxy => hentry (.inl x) y (by simpa using hxy)) (fun y y' hy => by
      obtain ⟨x | m | m, rfl⟩ := e.surjective y
      · exact absurd (by simpa using hκ₀ (.inl x)) fun h0 => hy (by simp [h0])
      · exact hentry (.inr m) y' (by simpa [hκ] using hy)
      · exact absurd (by simpa using hκ₀ (.inr m)) fun h0 => hy (by simp [h0])) (ι v)
    (by simp [hκι])
  refine ⟨lmapDomain ℤ ℤ Sum.inl u + lmapDomain ℤ ℤ Sum.inr (κ w), hιi ?_⟩
  simpa [map_add, add_comm, eq_sub_iff_add_eq] using hw

end ComparisonTheorems.HatHomology

end

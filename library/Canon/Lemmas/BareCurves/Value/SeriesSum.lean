/-
Lemmas only: the series of the curves in two disjoint open sets.
-/
import Canon.Lemmas.BareCurves.Value.AreaQuanta
import Canon.Lemmas.BareCurves.Value.SeriesValue
import Canon.Lemmas.BareCurves.Value.ValueSum

/-!
# Series of curves in two disjoint open sets

The value of a function of the curves in the union of two disjoint open sets is a sum of iterated
values, also if it is a Laurent series.

## Main results

* `BareCurves.IsNearlyHolomorphic.mem_reduced`: curves without closed components.
* `BareCurves.IsSeriesValueIn.eq_sum`: the value is a sum of iterated values.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- Nearly holomorphic curves have no closed components if closed curves have area zero. -/
theorem IsNearlyHolomorphic.mem_reduced {L : Set X} {u : BareMap L}
    (hu : IsNearlyHolomorphic σ J u) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (h : ∀ v : BareMap L, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun →
      (𝓡∂ 2).boundary v.carrier = ∅ → area v σ = 0) : u ∈ BareMap.reduced L := by
  intro p
  by_contra! hp
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let U : Opens u.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let v : BareMap L := part u U isClosed_connectedComponent fun q _ hq => u.mapsTo_boundary hq
  have hv : IsNearlyHolomorphic σ J v := isNearlyHolomorphic_part hu
  refine (hv.area_pos hJ hσ (⟨p, mem_connectedComponent⟩ : U)).ne' (h v hv.1 ?_)
  show (𝓡∂ 2).boundary U = ∅
  rw [ModelWithCorners.boundary_open]
  exact eq_empty_of_forall_notMem fun q hq => hp q q.2 hq

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X}

/-- **The curves in two disjoint open sets**: if their areas are multiples of `α`, then the value of
a function of the curves of area `k α` in the union is the sum over `p` of the values `y p` for the
curves `u` of area `p α` in the first set of the values `G p u` for the curves of area `(k - p) α`
in the second one. -/
theorem IsSeriesValueIn.eq_sum (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M) {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU₁' : IsCompact (closure U₁))
    (hU₂' : IsCompact (closure U₂)) (hU : Disjoint U₁ U₂) {α : ℝ} (hα : 0 < α)
    (harea : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ((∀ q, u.toFun q ∈ U₁) ∨ ∀ q, u.toFun q ∈ U₂) → ∃ k : ℤ, area u σ = k * α)
    (hclosed : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (𝓡∂ 2).boundary u.carrier = ∅ → area u σ = 0) {k : ℕ} {F : BareMap (range i) → ℚ⸨X⸩} {N : ℤ}
    (hN : ∀ u, ∀ m < N - eulerCharacteristic u.carrier, (F u).coeff m = 0) {x : ℚ⸨X⸩}
    (hx : IsSeriesValueIn closes σ J i (U₁ ∪ U₂) (k * α) F x)
    {B : ℕ → BareMap (range i) → BareMap (range i) → ℚ⸨X⸩}
    (hB : ∀ p ≤ k, ∀ u v : BareMap (range i), IsClean E (u.sum v) →
      IsEdgeHolomorphic J (u.sum v).toFun → u.sum v ∈ BareMap.reduced (range i) →
        (∀ q, u.toFun q ∈ U₁) → (∀ q, v.toFun q ∈ U₂) → area u σ = p * α →
          area v σ = (k - p : ℕ) * α → F (u.sum v) = B p u v) {G : ℕ → BareMap (range i) → ℚ⸨X⸩}
    (hG : ∀ p ≤ k, ∀ u, IsSeriesValueIn closes σ J i U₂ ((k - p : ℕ) * α) (B p u) (G p u))
    {y : ℕ → ℚ⸨X⸩} (hy : ∀ p ≤ k, IsSeriesValueIn closes σ J i U₁ (p * α) (G p) (y p)) :
    x = ∑ p ∈ Finset.range (k + 1), y p := by
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have hσ := h.isTamed 0
  -- the holomorphic curves for near structures
  have hK : IsCompact (closure (U₁ ∪ U₂)) := by
    rw [closure_union]
    exact hU₁'.union hU₂'
  obtain ⟨ε₀, hε₀, h3⟩ := exists_isNearlyHolomorphic_of_isWithin hJ hσ (range i) hK
  obtain ⟨ε₁, hε₁, h4⟩ :=
    h.exists_eulerCharacteristic_le hU₁' hα fun u hu hu' => harea u hu (.inl hu')
  obtain ⟨ε₂, hε₂, h5⟩ :=
    h.exists_eulerCharacteristic_le hU₂' hα fun u hu hu' => harea u hu (.inr hu')
  let ε := min ε₀ (min ε₁ ε₂)
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ hε₂)
  let P (u : BareMap (range i)) : Prop := IsNearlyHolomorphic σ J u ∧
    (((∀ q, u.toFun q ∈ U₁) ∨ ∀ q, u.toFun q ∈ U₂) →
      ∃ p : ℕ, area u σ = p * α ∧ eulerCharacteristic u.carrier ≤ 2 * p)
  refine eq_of_forall_mkQ_seriesTail fun m => ?_
  obtain ⟨n, hn, hnN⟩ := ((hx m).and (eventually_le_atBot (N - m))).exists
  obtain ⟨n', hn', hnn⟩ := ((eventually_all.2 fun p : Fin (k + 1) =>
    hy p (Nat.lt_succ_iff.1 p.2) m).and (eventually_le_atBot (n - 2 * k))).exists
  rw [map_sum, Finset.sum_range]
  refine IsValueIn.eq_sum h hX hM hU₁ hU₂ hK hU (κ := Fin (k + 1)) (a := k * α)
    (b := fun p => p * α) (fun p q hpq => ?_) (n := n) (n' := n') hε (P := P)
    (fun u J'' h6 h7 h8 => ?_) (fun u v hu hv hu' hv' h6 h7 => ?_)
    (f := fun u => (seriesTail m).mkQ (F u)) (fun u hu => ?_)
    (f₂ := fun p u v => (seriesTail m).mkQ (B p u v)) (f₁ := fun p u => (seriesTail m).mkQ (G p u))
    (fun p u v h6 h7 h8 hu hv hu' hv' => ?_) hn (fun p u => ?_) hn'
  · exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hα.ne' hpq))
  · have h9 := h3 u J'' (fun p => isWithin_mono hσ hε.le (min_le_left _ _) (h6 p)) h7
      fun p => subset_closure (h8 p)
    refine ⟨h9, fun hu => ?_⟩
    obtain ⟨l, hl⟩ := harea u h9.1 hu
    have h10 : 0 ≤ area u σ := by
      rcases isEmpty_or_nonempty u.carrier with h8 | ⟨⟨p⟩⟩
      exacts [(area_of_isEmpty u).ge, (h9.area_pos hJ hσ p).le]
    rw [hl] at h10
    obtain ⟨p, rfl⟩ :=
      Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left h10 hα))
    rw [Int.cast_natCast] at hl
    refine ⟨p, hl, hu.elim (fun h11 => ?_) fun h11 => ?_⟩
    · exact h4 u J'' (fun q => isWithin_mono hσ hε.le
        ((min_le_right _ _).trans (min_le_left _ _)) (h6 q)) h7 h11 p hl
    · exact h5 u J'' (fun q => isWithin_mono hσ hε.le
        ((min_le_right _ _).trans (min_le_right _ _)) (h6 q)) h7 h11 p hl
  · obtain ⟨p, hp, hp'⟩ := hu.2 (.inl hu')
    obtain ⟨q, hq, hq'⟩ := hv.2 (.inr hv')
    have h8 : p + q = k := by
      rw [hp, hq, ← add_mul] at h6
      exact_mod_cast mul_right_cancel₀ hα.ne' h6
    exact ⟨⟨p, by lia⟩, hp, by lia, by lia⟩
  · exact (Submodule.Quotient.mk_eq_zero _).2 fun j hj => hN _ j (by lia)
  · have hp := Nat.lt_succ_iff.1 p.2
    exact congrArg _ (hB p hp u v h7 h8 (h6.1.mem_reduced hJ hσ hclosed) hu hv hu' (by
      rw [hv', Nat.cast_sub hp, sub_mul]))
  · have hp := Nat.lt_succ_iff.1 p.2
    have h6 := hG p hp u m
    rwa [Nat.cast_sub hp, sub_mul] at h6

end BareCurves

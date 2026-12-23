/-
Lowering the coordinate of one vertex.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Unsmoothed

/-!
# Lowering the coordinate of one vertex

In a family of functions which consists of sums of the barycentric coordinates over equal numbers,
the coordinate of one vertex can be replaced by a monotone function of it: the largest functions
stay independent.  So the coordinate of an inner vertex can be lowered until it vanishes away from
the vertex.

## Main results

* `TriangulationB.IsOfClass.isIndependentAt_add_smul`: independence.
* `TriangulationB.IsOfClass.areLinked_lower`: lowering the coordinate in a family that follows the
  coordinates.
-/

open Set Filter Topology Function
open DefectTQFT (coordinates)
open Manifold (IsLipschitzAt IsIndependentAt FollowsAt AreLinked append_zero_eq_extend)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff NNReal

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : TriangulationB M} {ε : ℝ} {x : M} {N : ℕ} {e : Fin T.numVertices → Fin N}
  {w : Fin T.numVertices} {g : ℝ → ℝ} {C : ℝ≥0}

theorem IsOfClass.isLipschitzAt_add_smul (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x)
    (hg : LipschitzWith C g) :
    IsLipschitzAt I (fun y => FunOnFinite.linearMap ℝ ℝ e (coordinates T y) +
      (g (coordinates T y w) - coordinates T y w) • (Pi.single (e w) 1 : Fin N → ℝ)) x := by
  have h1 := hT.isLipschitzAt_coordinates hx
  have h2 : LipschitzWith _ fun z : Fin T.numVertices → ℝ => g (z w) - z w :=
    (hg.comp (LipschitzWith.eval w)).sub (LipschitzWith.eval w)
  have h3 := (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ e)).lipschitz
  have h4 := (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single (e w) 1 : Fin N → ℝ)).lipschitz
  exact (h3.isLipschitzAt_comp h1).add ((h4.comp h2).isLipschitzAt_comp h1)

/-- The sums of the coordinates over equal numbers stay independent when one coordinate is replaced
by a monotone function of it, as long as one sum is positive. -/
theorem IsOfClass.isIndependentAt_add_smul (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x)
    (hg : Monotone g) (hgC : LipschitzWith C g) (hg0 : g 0 = 0)
    (hpos : ∃ i, 0 < (FunOnFinite.linearMap ℝ ℝ e (coordinates T x) +
      (g (coordinates T x w) - coordinates T x w) • (Pi.single (e w) 1 : Fin N → ℝ)) i) :
    IsIndependentAt I (fun y => FunOnFinite.linearMap ℝ ℝ e (coordinates T y) +
      (g (coordinates T y w) - coordinates T y w) • (Pi.single (e w) 1 : Fin N → ℝ)) x := by
  classical
  refine hT.isIndependentAt_of_forall hx (hT.isLipschitzAt_add_smul hx hgC) fun c hc h0 hm => ?_
  have h1 (i) (hi : c i ≠ 0) : ∃ v, e v = i ∧ 0 < coordinates T x v := by
    by_cases h : ∃ v ≠ w, e v = i ∧ 0 < coordinates T x v
    · obtain ⟨v, -, h⟩ := h
      exact ⟨v, h⟩
    · push Not at h
      obtain ⟨j, hj⟩ := hpos
      have h2 := hj.trans_le (hm i hi j)
      have h3 (v) (hv : v ≠ w) (hvi : e v = i) : coordinates T x v = 0 :=
        (h v hv hvi).antisymm (coordinates_nonneg x v)
      have hwi : e w = i := by
        by_contra hwi
        refine h2.ne' ?_
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne' hwi, smul_zero, add_zero,
          FunOnFinite.linearMap_apply_apply]
        exact Finset.sum_eq_zero fun v hv => h3 v (fun h => hwi (h ▸ by simpa using hv))
          (by simpa using hv)
      refine ⟨w, hwi, (coordinates_nonneg x w).lt_of_ne' fun h4 => h2.ne' ?_⟩
      rw [h4, hg0, sub_zero, zero_smul, add_zero, FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun v hv => ?_
      by_cases hvw : v = w
      · rw [hvw, h4]
      · exact h3 v hvw (by simpa using hv)
  have : Nonempty (Fin T.numVertices) := ⟨w⟩
  choose! r hr hrpos using h1
  have hcr := FunOnFinite.linearMap_linearMap_of_forall hr
  have hsum : ∑ v, FunOnFinite.linearMap ℝ ℝ r c v = 0 := by
    simpa [h0] using FunOnFinite.sum_linearMap_mul r c 1
  have hw : FunOnFinite.linearMap ℝ ℝ r c w = 0 ∨ FunOnFinite.linearMap ℝ ℝ r c w = c (e w) := by
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases h : r (e w) = w
    · refine .inr (Finset.sum_eq_single (e w) (fun i hi hij => ?_) fun h' => absurd (by simpa) h')
      by_contra h1
      exact hij (by rw [← hr i h1, (Finset.mem_filter.1 hi).2])
    · refine .inl (Finset.sum_eq_zero fun i hi => ?_)
      by_contra h1
      have h2 := (Finset.mem_filter.1 hi).2
      exact h (by rw [← h2, hr i h1, h2])
  refine ⟨_, hsum, fun v hv => ?_, ∑ i, c i * c i - c (e w) * c (e w), sub_pos.2 ?_,
    .of_forall fun p t ht hpt => ?_⟩
  · rw [FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra h1
    have h2 := hrpos i h1
    rw [(Finset.mem_filter.1 hi).2, hv] at h2
    exact h2.false
  · obtain ⟨i, hi, hci⟩ : ∃ i ≠ e w, c i ≠ 0 := by
      by_contra! h
      refine hc (funext fun i => ?_)
      by_cases hi : i = e w
      · rw [hi, ← Finset.sum_eq_single_of_mem (e w) (Finset.mem_univ _) fun i _ hi => h i hi, h0]
        rfl
      · exact h i hi
    exact Finset.single_lt_sum (f := fun i => c i * c i) hi (Finset.mem_univ _) (Finset.mem_univ _)
      (mul_self_pos.2 hci) fun i _ _ => mul_self_nonneg _
  · have h2 : coordinates T p.2 w = coordinates T p.1 w + t * FunOnFinite.linearMap ℝ ℝ r c w := by
      rw [hpt]
      rfl
    have h3 : ∑ i, c i * ((FunOnFinite.linearMap ℝ ℝ e (coordinates T p.2) +
        (g (coordinates T p.2 w) - coordinates T p.2 w) • (Pi.single (e w) 1 : Fin N → ℝ)) i -
          (FunOnFinite.linearMap ℝ ℝ e (coordinates T p.1) +
            (g (coordinates T p.1 w) - coordinates T p.1 w) • (Pi.single (e w) 1 : Fin N → ℝ)) i) =
        (∑ i, c i * c i) * t + c (e w) * (g (coordinates T p.2 w) - g (coordinates T p.1 w) -
          t * FunOnFinite.linearMap ℝ ℝ r c w) := by
      have h4 (i) : FunOnFinite.linearMap ℝ ℝ e (coordinates T p.2) i =
          FunOnFinite.linearMap ℝ ℝ e (coordinates T p.1) i + t * c i := by
        rw [hpt, map_add, map_smul, hcr]
        rfl
      have h5 : ∑ i, c i * (Pi.single (e w) 1 : Fin N → ℝ) i = c (e w) := by
        simp [Pi.single_apply]
      rw [← h5, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
      rw [h2]
      ring
    rw [h3]
    rcases hw with hw | hw
    · rw [hw, mul_zero, add_zero] at h2
      rw [h2, hw]
      nlinarith [mul_self_nonneg (c (e w))]
    · rw [hw] at h2 ⊢
      have h5 : 0 ≤ c (e w) * (g (coordinates T p.2 w) - g (coordinates T p.1 w)) := by
        rcases le_total 0 (c (e w)) with h | h
        · exact mul_nonneg h (sub_nonneg.2 (hg (by rw [h2]; nlinarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (hg (by rw [h2]; nlinarith)))
      linarith

/-- The sums of the coordinates over equal numbers follow the coordinates when the coordinate of one
vertex is lowered by less than the error. -/
theorem IsOfClass.followsAt_add_smul (hT : T.IsOfClass I 1) (hx : I.IsInteriorPoint x) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδε : δ < ε) : FollowsAt I (coordinates T) e ε
      (fun y => FunOnFinite.linearMap ℝ ℝ e (coordinates T y) +
        (max 0 (coordinates T y w - δ) - coordinates T y w) • (Pi.single (e w) 1 : Fin N → ℝ))
      x := by
  classical
  have h1 (y : M) : FunOnFinite.linearMap ℝ ℝ e (coordinates T y) +
      (max 0 (coordinates T y w - δ) - coordinates T y w) • (Pi.single (e w) 1 : Fin N → ℝ) =
        FunOnFinite.linearMap ℝ ℝ e (coordinates T y +
          (max 0 (coordinates T y w - δ) - coordinates T y w) • Pi.single w 1) := by
    rw [map_add, map_smul, FunOnFinite.linearMap_piSingle]
  simp only [h1]
  refine Manifold.followsAt_linearMap ?_ ?_ fun c hc => ?_
  · simpa using hT.isLipschitzAt_add_smul (e := id) hx (w := w)
      ((LipschitzWith.id.sub (LipschitzWith.const δ)).const_max 0)
  · rw [← h1, add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one]
    refine (abs_le.2 ⟨?_, ?_⟩ : |_| ≤ δ).trans_lt hδε
    · linarith [le_max_right 0 (coordinates T x w - δ)]
    · linarith [max_le (coordinates_nonneg x w) (sub_le_self (coordinates T x w) hδ)]
  · by_cases hw : c w = 0
    · refine .of_forall fun p t _ hpt => ?_
      have h2 : coordinates T p.2 w = coordinates T p.1 w := by simp [hpt, hw]
      rw [h2, hpt, add_right_comm]
    · have h2 : ∀ᶠ y in 𝓝 x, δ < coordinates T y w :=
        ((continuous_apply w).comp continuous_coordinates).continuousAt.eventually_const_lt
          (hδε.trans_le (hc w hw))
      filter_upwards [Manifold.eventually_and_of_eventually h2] with p hp t _ hpt
      rw [max_eq_right (sub_pos.2 hp.1).le, max_eq_right (sub_pos.2 hp.2).le, sub_sub_cancel_left,
        sub_sub_cancel_left, hpt, add_right_comm]

/-- **Lowering one coordinate.**  A family that follows the coordinates is linked to one which, away
from the boundary, consists of the sums of the coordinates over equal numbers where the coordinate
of one inner vertex is lowered. -/
theorem IsOfClass.areLinked_lower (hT : T.IsOfClass I 1)
    (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1)
    (he : ∀ i, (Finset.univ.filter fun v => e v = i).card ≤ 2)
    (hw : ∀ y ∈ I.boundary M, coordinates T y w = 0) {F : M → Fin N → ℝ}
    (hF : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F x) {χ : M → ℝ}
    (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hχ' : ∀ y ∈ I.interior M, Manifold.IsSteadyAt (coordinates T) ε χ y ∧ IsLipschitzAt I χ y)
    (hχ1 : ∀ᶠ y in 𝓝ˢ (I.boundary M), χ y = 1) {K : Set M} (hK : IsClosed K)
    (hχK : ∀ y ∉ K, χ y = 0) {δ₀ δ : ℝ} (h₀ : 0 < δ₀) (h₀ε : δ₀ < ε)
    (hKw : ∀ y ∈ K, coordinates T y w < δ₀) (hδ : δ₀ ≤ δ) (hδ1 : δ < 1) :
    AreLinked I (I.interior M) F fun y => χ y • F y + (1 - χ y) • (FunOnFinite.linearMap ℝ ℝ e
      (coordinates T y) - coordinates T y w • Pi.single (e w) 1) +
        max 0 (coordinates T y w - δ) • Pi.single (e w) 1 := by
  classical
  have := T.compactSpace
  let G (δ : ℝ) (y : M) : Fin N → ℝ := FunOnFinite.linearMap ℝ ℝ e (coordinates T y) +
    (max 0 (coordinates T y w - δ) - coordinates T y w) • Pi.single (e w) 1
  have h1 : AreLinked I (I.interior M) F fun y => (1 - χ y) • G δ₀ y + χ y • F y :=
    hT.areLinked_of_followsAt hTε he hF (fun x hx => (hT.followsAt_add_smul hx h₀.le h₀ε).blend
      (hF x hx) hχ (hχ' x hx).2 (hχ' x hx).1) (hχ1.mono fun y hy => by simp [hy])
  have hG (y) : max 0 (coordinates T y w - δ) • (Pi.single (e w) 1 : Fin N → ℝ) =
      (1 - χ y) • max 0 (coordinates T y w - δ) • Pi.single (e w) 1 := by
    by_cases hy : y ∈ K
    · rw [max_eq_left (by linarith [hKw y hy]), zero_smul, smul_zero]
    · rw [hχK y hy, sub_zero, one_smul]
  refine h1.trans ?_
  have h2 : (fun y => χ y • F y + (1 - χ y) • (FunOnFinite.linearMap ℝ ℝ e (coordinates T y) -
      coordinates T y w • (Pi.single (e w) 1 : Fin N → ℝ)) +
        max 0 (coordinates T y w - δ) • Pi.single (e w) 1) =
      fun y => (1 - χ y) • G δ y + χ y • F y := by
    funext y
    rw [hG]
    simp only [G, sub_smul, smul_add, smul_sub]
    abel
  rw [h2]
  have hsum (g : ℝ → ℝ) (y) : ∑ i, (FunOnFinite.linearMap ℝ ℝ e (coordinates T y) +
      (g (coordinates T y w) - coordinates T y w) • (Pi.single (e w) 1 : Fin N → ℝ)) i =
        1 - coordinates T y w + g (coordinates T y w) := by
    have h3 : ∑ i, FunOnFinite.linearMap ℝ ℝ e (coordinates T y) i = 1 := by
      simpa [(coordinates_mem_stdSimplex y).2] using
        FunOnFinite.sum_linearMap_mul e (coordinates T y) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, h3,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true]
    ring
  have hoff {x} (hx : x ∉ K) (δ : ℝ) : (fun y => (1 - χ y) • G δ y + χ y • F y) =ᶠ[𝓝 x] G δ :=
    (hK.isOpen_compl.eventually_mem hx).mono fun y hy => by simp [hχK y hy]
  have hpos {δ : ℝ} (hδ : δ < 1) {x} (hx : x ∈ Kᶜ ∩ I.interior M) :
      0 < ∑ i, ((1 - χ x) • G δ x + χ x • F x) i := by
    have h3 := (hoff hx.1 δ).self_of_nhds
    dsimp only at h3
    rw [h3, hsum fun t => max 0 (t - δ)]
    linarith [le_max_right 0 (coordinates T x w - δ)]
  have hdef : Manifold.IsDeformation I (Kᶜ ∩ I.interior M) (fun y => (1 - χ y) • G δ₀ y + χ y • F y)
      fun y => (1 - χ y) • G δ y + χ y • F y := by
    refine ⟨{y | δ₀ ≤ coordinates T y w}, fun y hy => ⟨fun hyK => (hKw y hyK).not_ge hy, ?_⟩,
      (isClosed_le continuous_const ((continuous_apply w).comp continuous_coordinates)).isCompact,
      fun y hy => ?_, fun x hx => ?_⟩
    · refine (I.isInteriorPoint_or_isBoundaryPoint y).resolve_right fun h => ?_
      rw [mem_ofPred_eq, hw y h] at hy
      exact hy.not_gt h₀
    · rw [mem_ofPred_eq, not_le] at hy
      simp only [G, max_eq_left (sub_nonpos.2 hy.le), max_eq_left (sub_nonpos.2 (hy.le.trans hδ))]
    · have hxK : x ∉ K := fun h => (hKw x h).not_ge hx
      have hxI : x ∈ I.interior M := (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right
        fun h => (h₀.trans_le hx).ne' (hw x h)
      have hL (δ : ℝ) := (LipschitzWith.id.sub (LipschitzWith.const δ)).const_max 0
      refine ⟨(hT.isLipschitzAt_add_smul hxI (hL δ₀)).congr (hoff hxK δ₀).symm,
        (hT.isLipschitzAt_add_smul hxI (hL δ)).congr (hoff hxK δ).symm, fun s hs => ?_⟩
      refine (hT.isIndependentAt_add_smul hxI (w := w) (e := e)
        (g := fun t => (1 - s) * max 0 (t - δ₀) + s * max 0 (t - δ)) ?_
          (((lipschitzWith_smul (1 - s)).comp (hL δ₀)).add ((lipschitzWith_smul s).comp (hL δ)))
            ?_ ?_).congr ?_
      · exact fun a b h => add_le_add (mul_le_mul_of_nonneg_left (max_le_max le_rfl
          (sub_le_sub_right h _)) (sub_nonneg.2 hs.2)) (mul_le_mul_of_nonneg_left (max_le_max le_rfl
            (sub_le_sub_right h _)) hs.1)
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), mul_zero, mul_zero, add_zero]
      · by_contra! h
        have h3 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
        rw [hsum fun t => (1 - s) * max 0 (t - δ₀) + s * max 0 (t - δ)] at h3
        have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 (coordinates T x w - δ₀))
          (sub_nonneg.2 hs.2)
        have h5 := mul_le_mul_of_nonneg_left (le_max_right 0 (coordinates T x w - δ)) hs.1
        nlinarith [hs.1, hs.2]
      · filter_upwards [hoff hxK δ₀, hoff hxK δ] with y h3 h4
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h3, h4]
        module
  exact (hdef.areLinked (fun x => hpos (hδ.trans_lt hδ1)) fun x => hpos hδ1).mono inter_subset_right

end TriangulationB

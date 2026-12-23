import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Margins
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.ToStandard

/-!
# Shrinking the disc of an extremum to its second order term

In the first half of the interval nothing moves but the positions; in the second half the
coordinates of the disc are scaled by a rate falling from one to zero, and the last time becomes
the rescaled height, which ends at half the second derivative.  The points where it is below the
cube of the margin times the width stay over the disc of the margin and form a compact family.

## Main definitions

* `CobordismLow.Sites.shrinkRate`, `CobordismLow.Sites.contractHeight`.
* `CobordismLow.Sites.contractDomain`: the moving disc.
* `CobordismLow.Sites.moveCoords`: the positions moved two coordinates up.

## Main results

* `CobordismLow.Sites.AllowsMargin.contractHeight_definite`, `contractHeight_pos`.
* `CobordismLow.Sites.AllowsMargin.isCompact_contractHeight_le`: the closed discs are compact.
-/

open CategoryTheory Set Filter Function Metric MeasureTheory Canon Canon.Bordism
open CobordismLow.DimensionTwo (zoom)
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

/-- The rate falling from one to zero in the second half of the interval. -/
def shrinkRate : C(unitInterval, ℝ) := ⟨fun t ↦ 1 - max (2 * (t : ℝ) - 1) 0, by fun_prop⟩

/-- The rate is between zero and one. -/
theorem shrinkRate_mem (t : unitInterval) : shrinkRate t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (max_le (by linarith [t.2.2]) zero_le_one),
    sub_le_self _ (le_max_right _ _)⟩

/-- Either the rate is one or the first half is over. -/
theorem shrinkRate_eq_one_or (t : unitInterval) : shrinkRate t = 1 ∨ (firstHalf t : ℝ) = 1 := by
  rcases le_or_gt (2 * (t : ℝ)) 1 with h | h
  · exact Or.inl (by simp [shrinkRate, max_eq_right (show 2 * (t : ℝ) - 1 ≤ 0 by linarith)])
  · exact Or.inr (by simp [firstHalf, coe_projIcc, h.le])

/-- The rates at the ends. -/
theorem shrinkRate_ends :
    shrinkRate 0 = 1 ∧ shrinkRate 1 = 0 ∧ (firstHalf (0 : unitInterval) : ℝ) = 0 ∧
      (firstHalf (1 : unitInterval) : ℝ) = 1 := by
  norm_num [shrinkRate, firstHalf, coe_projIcc]

/-- The coordinates moved linearly to the same coordinates two places up. -/
def moveCoords (N : ℕ) (μ : ℝ) : (Fin N → ℝ) →L[ℝ] (Fin (N + 2) → ℝ) :=
  (1 - μ) • Patches.padCoords N (N + 2) +
    μ • ContinuousLinearMap.pi fun j : Fin (N + 2) ↦
      if h : 2 ≤ (j : ℕ) then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨(j : ℕ) - 2, by omega⟩
      else 0

/-- The moved coordinates of the coordinates of a point which uses few of them. -/
theorem inclLinear_moveCoords {N : ℕ} (μ : ℝ) {e : Ambient 2} (he : ∀ j, N ≤ j → e.1 j = 0)
    (t : Fin 2 → ℝ) :
    inclLinear 2 (N + 2) (moveCoords N μ (projLinear 2 N e).1, t) =
      ((fun j ↦ (1 - μ) * e.1 j + μ * if 2 ≤ j then e.1 (j - 2) else 0), t) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < N + 2
  · by_cases hN : j < N <;> by_cases h2 : 2 ≤ j <;>
      simp [inclLinear, hj, moveCoords, Patches.padCoords, projLinear, hN, h2,
        he j ∘ not_lt.1]
  · have h2 : 2 ≤ j := by omega
    simp [inclLinear, hj, h2, he j (by omega), he (j - 2) (by omega)]

/-- Moving the coordinates loses nothing. -/
theorem moveCoords_injective (N : ℕ) (μ : ℝ) : Injective (moveCoords N μ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  by_cases hμ : μ = 1
  · funext i
    have := congrFun hx ⟨i + 2, by omega⟩
    simpa [moveCoords, hμ] using this
  · have key : ∀ n, ∀ i : Fin N, (i : ℕ) < n → x i = 0 := fun n ↦ by
      induction n with
      | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        intro i hi
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | h
        · exact ih i h
        have := congrFun hx ⟨i, by omega⟩
        by_cases h2 : 2 ≤ (i : ℕ)
        · simpa [moveCoords, Patches.padCoords, h2, ih ⟨(i : ℕ) - 2, by omega⟩ (by simp; omega),
            sub_ne_zero.2 (Ne.symm hμ)] using this
        · simpa [moveCoords, Patches.padCoords, h2, sub_ne_zero.2 (Ne.symm hμ)] using this
    exact funext fun i ↦ key N i i.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*}

/-- Rescaled functions at a multiple of a point. -/
theorem zoom_smul (f : E × P → ℝ) (w : E) (p : P) (x t : ℝ) :
    zoom f (t • w, p, x) = t ^ 2 * zoom f (w, p, x * t) := by
  simp only [zoom, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [map_smul, smul_apply, smul_eq_mul, smul_smul]
  rw [show x * u * t = x * t * u by ring]
  ring

/-- Over any parameters a function with second derivative of a sign exceeds its value at a
critical point, by the sign. -/
theorem extremum_lt_at {Q : Type*} [TopologicalSpace Q] {G : (Fin 2 → ℝ) × Q → ℝ} {ε : ℝ}
    (hG : IsSmoothAlongFibres G univ)
    (hdef : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv G) q v v) {p : Q} {z w : Fin 2 → ℝ}
    (hz : fibreDeriv G (z, p) = 0) (hw : w ≠ z) : ε * G (z, p) < ε * G (w, p) :=
  extremum_lt (a := SimplexCategory.mk 0) (F := fun x ↦ G (x.1, p))
    (s := (stdSimplex.vertex 0 : Canon.TopologicalSimplex 0))
    ((hG.pullback (g := fun _ : Canon.TopologicalSimplex 0 ↦ p) continuous_const).mono
      (subset_univ _)) (fun x v hv ↦ hdef (x.1, p) v hv) hz hw

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a) (ε : ℝ)
  (ρ : Canon.TopologicalSimplex a.len → ℝ)

/-- The height in the scaled coordinates. -/
def contractHeight (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) : ℝ :=
  zoom (heightAt σ ρ) (q.1, q.2.1, shrinkRate q.2.2)

/-- The bound on the heights. -/
def heightBound (s : Canon.TopologicalSimplex a.len) : ℝ :=
  ρ s ^ 3 * outerWidth σ ε s

/-- The points below the bound. -/
def contractDomain : Set ((Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) :=
  {q | ε * contractHeight σ ρ q < heightBound σ ε ρ q.2.1}

variable {σ ε ρ} (hσ : IsExtremum σ ε) (hρ : ∀ s, AllowsMargin σ ε s (ρ s)) (hc : Continuous ρ)
include hσ hρ hc

/-- The extension at a margin has a nondegenerate critical point at the origin. -/
theorem AllowsMargin.heightAt_facts :
    IsSmoothAlongFibres (heightAt σ ρ) univ ∧
      (∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv (heightAt σ ρ)) q v v) ∧
      ∀ s, heightAt σ ρ (0, s) = 0 ∧ fibreDeriv (heightAt σ ρ) (0, s) = 0 :=
  ⟨hσ.isCriticalFamily_timeAt.isSmoothAlongFibres_scaleExtension hρ hc,
    fun q _ hv ↦ hσ.isCriticalFamily_timeAt.scaleExtension_definite hρ q hv,
    fun s ↦ ⟨(hσ.isCriticalFamily_timeAt.scaleExtension_zero hρ s).1,
      (hσ.isCriticalFamily_timeAt.scaleExtension_zero hρ s).2.1⟩⟩

/-- The height in the scaled coordinates is smooth along fibres. -/
theorem AllowsMargin.isSmoothAlongFibres_contractHeight :
    IsSmoothAlongFibres (contractHeight σ ρ) univ :=
  ((DimensionTwo.isSmoothAlongFibres_zoom (AllowsMargin.heightAt_facts hσ hρ hc).1).pullback
    (g := fun x : Canon.TopologicalSimplex a.len × unitInterval ↦ (x.1, shrinkRate x.2))
    (continuous_fst.prodMk (shrinkRate.continuous.comp continuous_snd))).mono (subset_univ _)

/-- It is definite. -/
theorem AllowsMargin.contractHeight_definite
    (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) :
    0 < ε * fibreDeriv (fibreDeriv (contractHeight σ ρ)) q v v := by
  obtain ⟨hsm, hdef, h0⟩ := AllowsMargin.heightAt_facts hσ hρ hc
  show 0 < ε * fibreDeriv (fibreDeriv (zoom (heightAt σ ρ))) (q.1, q.2.1, shrinkRate q.2.2) v v
  rw [fibreDeriv_fibreDeriv_zoom hsm (h0 _).2]
  exact hdef _ v hv

/-- It has its critical point, with value zero, at the origin. -/
theorem AllowsMargin.contractHeight_zero (p : Canon.TopologicalSimplex a.len × unitInterval) :
    contractHeight σ ρ (0, p) = 0 ∧ fibreDeriv (contractHeight σ ρ) (0, p) = 0 := by
  obtain ⟨hsm, -, h0⟩ := AllowsMargin.heightAt_facts hσ hρ hc
  refine ⟨by simp [contractHeight, zoom], ?_⟩
  show fibreDeriv (zoom (heightAt σ ρ)) (0, p.1, shrinkRate p.2) = 0
  rcases eq_or_ne (shrinkRate p.2) 0 with h | h
  · rw [h, DimensionTwo.fibreDeriv_zoom_zero hsm, map_zero]
  · rw [DimensionTwo.fibreDeriv_zoom_of_ne hsm (h0 _).2 _ h, smul_zero, (h0 _).2, smul_zero]

/-- Away from the origin it has the sign. -/
theorem AllowsMargin.contractHeight_pos
    {q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)}
    (hq : q.1 ≠ 0) : 0 < ε * contractHeight σ ρ q := by
  obtain ⟨w, p⟩ := q
  have h := extremum_lt_at (ε := ε) (AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ hc)
    (fun q v hv ↦ AllowsMargin.contractHeight_definite hσ hρ hc q hv)
    (AllowsMargin.contractHeight_zero hσ hρ hc p).2 hq
  rwa [(AllowsMargin.contractHeight_zero hσ hρ hc p).1, mul_zero] at h

/-- Heights up to the bound are over the open disc of the margin. -/
theorem AllowsMargin.mem_disc_of_contractHeight_le
    {q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)}
    (hq : ε * contractHeight σ ρ q ≤ heightBound σ ε ρ q.2.1) :
    ‖shrinkRate q.2.2 • q.1‖ < ρ q.2.1 ∧
      (shrinkRate q.2.2 • q.1, q.2.1) ∈ coordDomain σ ∧
      ε * heightAt σ ρ (shrinkRate q.2.2 • q.1, q.2.1) ≤ ε * contractHeight σ ρ q := by
  obtain ⟨hsm, -, h0⟩ := AllowsMargin.heightAt_facts hσ hρ hc
  have hnn : 0 ≤ ε * contractHeight σ ρ q := by
    rcases eq_or_ne q.1 0 with h | h
    · rw [show q = (0, q.2) from Prod.ext h rfl, (AllowsMargin.contractHeight_zero hσ hρ hc q.2).1,
        mul_zero]
    · exact (AllowsMargin.contractHeight_pos hσ hρ hc h).le
  have hr := shrinkRate_mem q.2.2
  have hsq : ε * heightAt σ ρ (shrinkRate q.2.2 • q.1, q.2.1) ≤ ε * contractHeight σ ρ q := by
    have e := DimensionTwo.sq_mul_zoom hsm (h0 q.2.1).2 q.1 (shrinkRate q.2.2)
    rw [(h0 q.2.1).1, sub_zero] at e
    rw [← e, mul_left_comm]
    exact mul_le_of_le_one_left hnn (pow_le_one₀ hr.1 hr.2)
  have hn := AllowsMargin.norm_lt hσ hρ (q := (shrinkRate q.2.2 • q.1, q.2.1)) hc (hsq.trans hq)
  refine ⟨hn, ?_, hsq⟩
  have hpos := (hρ q.2.1).1
  have := ((hρ q.2.1).2.2 _ ⟨hpos.le, le_rfl⟩).mem ((ρ q.2.1)⁻¹ • shrinkRate q.2.2 • q.1) (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
    exact ((inv_mul_le_one₀ hpos).2 hn.le).trans one_le_two)
  rwa [smul_inv_smul₀ hpos.ne'] at this

/-- The heights up to the bound form a compact family. -/
theorem AllowsMargin.isCompact_contractHeight_le :
    IsCompact {q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval) |
      ε * contractHeight σ ρ q ≤ heightBound σ ε ρ q.2.1} := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  obtain ⟨hsm, hdef, h0⟩ := AllowsMargin.heightAt_facts hσ hρ hc
  have hb : Continuous (heightBound σ ε ρ) := (hc.pow 3).mul hσ.continuous_outerWidth
  obtain ⟨B, hB⟩ := (isCompact_range hb).bddAbove
  set g : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × ℝ) → ℝ :=
    fun z ↦ ε * zoom (heightAt σ ρ) z
  have hgc : Continuous g :=
    continuous_const.mul
      (continuousOn_univ.1 (DimensionTwo.isSmoothAlongFibres_zoom hsm).continuousOn)
  have hgpos : ∀ w s x, w ≠ 0 → 0 < g (w, s, x) := fun w s x hw ↦ by
    have hZ := DimensionTwo.isSmoothAlongFibres_zoom hsm
    have hz : fibreDeriv (zoom (heightAt σ ρ)) (0, s, x) = 0 := by
      rcases eq_or_ne x 0 with h | h
      · rw [h, DimensionTwo.fibreDeriv_zoom_zero hsm, map_zero]
      · rw [DimensionTwo.fibreDeriv_zoom_of_ne hsm (h0 _).2 _ h, smul_zero, (h0 _).2, smul_zero]
    have := extremum_lt_at (ε := ε) (p := (s, x)) (z := 0) hZ (fun q v hv ↦ by
      obtain ⟨u, t, y⟩ := q
      rw [fibreDeriv_fibreDeriv_zoom hsm (h0 t).2]
      exact hdef _ v hv) hz hw
    simpa [g, zoom] using this
  obtain ⟨z, hz, hmin⟩ := ((isCompact_sphere (0 : Fin 2 → ℝ) 1).prod
    ((isCompact_univ (X := Canon.TopologicalSimplex a.len)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).exists_isMinOn
    ((NormedSpace.sphere_nonempty.2 zero_le_one).prod
      (univ_nonempty.prod (nonempty_Icc.2 zero_le_one))) hgc.continuousOn
  have hm : 0 < g z := hgpos z.1 z.2.1 z.2.2 fun e ↦ by
    have := hz.1
    simp [e] at this
  refine ((isCompact_closedBall (0 : Fin 2 → ℝ) (max 1 (B / g z))).prod
    isCompact_univ).of_isClosed_subset (isClosed_le (continuous_const.mul (continuousOn_univ.1
      (AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ hc).continuousOn))
      (hb.comp continuous_snd.fst)) fun q hq ↦ ⟨mem_closedBall_zero_iff.2 ?_, trivial⟩
  rcases le_or_gt ‖q.1‖ 1 with h₁ | h₁
  · exact le_max_of_le_left h₁
  refine le_max_of_le_right ((le_div_iff₀ hm).2 ?_)
  have hn : (0 : ℝ) < ‖q.1‖ := one_pos.trans h₁
  have hx : shrinkRate q.2.2 * ‖q.1‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (shrinkRate_mem _).1 hn.le, by
      have := (AllowsMargin.mem_disc_of_contractHeight_le hσ hρ hc hq).1
      rw [norm_smul, Real.norm_of_nonneg (shrinkRate_mem _).1] at this
      exact (this.trans (hρ q.2.1).2.1).le⟩
  have hlow : ‖q.1‖ ^ 2 * g z ≤ ε * contractHeight σ ρ q := by
    have hmem : g z ≤ g (‖q.1‖⁻¹ • q.1, q.2.1, shrinkRate q.2.2 * ‖q.1‖) :=
      hmin ⟨by simp [norm_smul, hn.ne'], trivial, hx⟩
    refine (mul_le_mul_of_nonneg_left hmem (sq_nonneg _)).trans_eq ?_
    have e : contractHeight σ ρ q = zoom (heightAt σ ρ)
        (‖q.1‖ • ‖q.1‖⁻¹ • q.1, q.2.1, shrinkRate q.2.2) := by
      rw [smul_inv_smul₀ hn.ne']
      rfl
    rw [e, zoom_smul]
    simp only [g]
    ring
  calc ‖q.1‖ * g z ≤ ‖q.1‖ ^ 2 * g z := mul_le_mul_of_nonneg_right (by nlinarith) hm.le
    _ ≤ B := hlow.trans (le_trans hq (hB ⟨q.2.1, rfl⟩))

end CobordismLow.Sites

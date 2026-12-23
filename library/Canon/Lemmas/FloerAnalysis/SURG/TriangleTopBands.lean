/-
The lenses of the upper families of the surgery triangle in shifted and thinned bands.
-/
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopThird

/-!
# Lenses at the tops

The meridian family and either other upper family are in a tunnel the core and the graph of a
sine with a phase.  In the band with the angle shifted by the phase and the height scaled by four
times the amplitude these are the core and the graph of `sin / 4`, so their lenses are the points
strictly between the two graphs, on either side of the core.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.topBand`: the shifted and thinned band.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.isBandFamily_topBand`: they are bands, positive.
* `FloerAnalysis.Surgery.TriangleFrame.band_mem_topBand_lens_iff`: the lenses.
* `FloerAnalysis.Surgery.TriangleFrame.spread_band`: functions given on the lenses.
-/

open Set Function Manifold HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

open Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The band with the angle shifted by `a` and the height scaled by `k`. -/
def topBand (a k : ℝ) (i : Fin t) (p : ℝ × ℝ) : S :=
  F.band i (p.1 + a, k * p.2)

variable {a k : ℝ}

/-- The shifted and thinned bands avoid the cross and the basepoint. -/
theorem isBandFamily_topBand (hk : 0 < k) (hk2 : k ≤ 1 / 2) :
    IsBandFamily (F.torus '' cross F.radius ∪ {F.base}) (F.topBand a k) := by
  have hb : ∀ p : ℝ × ℝ, |p.2| < 1 → |k * p.2| < 1 / 2 := fun p hp => by
    rw [abs_mul, abs_of_pos hk]
    nlinarith [abs_nonneg p.2]
  refine ⟨fun i => ?_, fun i j p q hp hq h => F.band_disjoint i j _ _
    ((hb p hp).trans (by norm_num)) ((hb q hq).trans (by norm_num)) h, fun i p hp => ?_⟩
  · have hG := isBand_scale (F.isBand i) hk (by linarith)
    set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + a, p.2)
    have hA : ContDiff ℝ ∞ A := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have hd : ∀ p, Bijective (fderiv ℝ A p) := fun p => by
      have h : HasFDerivAt A (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
        simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const a).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      rw [h.fderiv]
      exact bijective_id
    refine ⟨hG.contMDiff.comp hA.contMDiff, fun u s => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
    · show F.band i (u + 2 * π + a, k * s) = F.band i (u + a, k * s)
      rw [add_right_comm, (F.isBand i).periodic]
    · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
        (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
          BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hA.contMDiff y)
          (by rw [mfderiv_eq_fderiv]; exact hd p)) (hG.isLocalDiffeomorphAt (A p) hp)
    · obtain ⟨h1, m, hm⟩ := hG.injective (A p) (A q) hp hq h
      exact ⟨h1, m, by simpa [A] using hm⟩
  · rintro (⟨x, hx, he⟩ | he)
    · exact F.band_ne_torus i _ ((hb p hp).trans (by norm_num)) x hx he.symm
    · exact F.base_outside (Or.inl (mem_iUnion.2 ⟨i, _, hb p hp, he⟩))

/-- They are positive. -/
theorem isPositiveAt_topBand [RiemannSurface S] (hk : 0 < k) (i : Fin t) :
    IsPositiveAt (F.topBand a k i) 0 := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + a, k * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    (hasFDerivAt_fst.add_const a).prodMk (hasFDerivAt_snd.const_mul k)
  refine ((F.isBand i).isPositiveAt_comp (A := fun p : ℝ × ℝ => (p.1 + a, k * p.2))
    hd.differentiableAt (by simp) ?_).2 (F.isPositiveAt_band i)
  rw [hd.fderiv]
  simpa using hk


/-- A lens lies in its band. -/
theorem exists_of_mem_topBand_lens {k : ℝ} (hk : 0 < k) (hk2 : k ≤ 1 / 2) {j : Fin t} {s : Bool}
    {x : S} (hx : x ∈ bandLenses (F.topBand a k j) s) :
    ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.band j p = x := by
  have hb : ∀ {τ : ℝ}, |τ| < 1 / 2 → |k * τ| < 1 := fun {τ} hτ => by
    rw [abs_mul, abs_of_pos hk]
    nlinarith [abs_nonneg τ]
  cases s <;> obtain ⟨p, hp, rfl⟩ := hx <;> have h := abs_snd_lt_of_mem_lensModel hp
  · exact ⟨_, show |k * -p.2| < 1 from hb (by rwa [abs_neg]), rfl⟩
  · exact ⟨_, show |k * p.2| < 1 from hb h, rfl⟩

/-- **The lenses** are the points strictly between the core and the graph. -/
theorem band_mem_topBand_lens_iff (hk : 0 < k) (hk2 : k ≤ 1 / 2) {i j : Fin t} {u y : ℝ}
    (hy : |y| < 1) (s : Bool) :
    F.band i (u, y) ∈ bandLenses (F.topBand a k j) s ↔ j = i ∧
      if s then 0 < y ∧ y < k / 4 * Real.sin (u - a)
      else k / 4 * Real.sin (u - a) < y ∧ y < 0 := by
  have hb : ∀ {τ : ℝ}, |τ| < 1 / 2 → |k * τ| < 1 := fun {τ} hτ => by
    rw [abs_mul, abs_of_pos hk]
    nlinarith [abs_nonneg τ]
  -- the point in the band of the lens
  have hfrom : ∀ {v τ : ℝ}, |τ| < 1 / 2 → F.band j (v + a, k * τ) = F.band i (u, y) →
      j = i ∧ k * τ = y ∧ Real.sin v = Real.sin (u - a) := fun {v τ} hτ he => by
    obtain rfl := F.band_disjoint j i _ _ (hb hτ) hy he
    obtain ⟨h2, m, hm⟩ := (F.isBand j).injective _ _ (hb hτ) hy he
    exact ⟨rfl, h2, by
      rw [show v = u - a + m * (2 * π) by simp only at hm; linarith,
        Real.sin_add_int_mul_two_pi]⟩
  constructor
  · intro h
    cases s <;> obtain ⟨p, hp, he⟩ := h
    · have hτ := abs_snd_lt_of_mem_lensModel hp
      obtain ⟨rfl, h2, hsin⟩ := hfrom (v := p.1 + π) (τ := -p.2) (by rwa [abs_neg]) he
      refine ⟨rfl, ?_⟩
      obtain ⟨-, h0, h1⟩ := hp
      rw [Real.sin_add_pi] at hsin
      rw [lensHeight] at h1
      rw [if_neg Bool.false_ne_true, ← hsin, ← h2]
      constructor <;> nlinarith
    · obtain ⟨rfl, h2, hsin⟩ := hfrom (v := p.1) (τ := p.2) (abs_snd_lt_of_mem_lensModel hp) he
      refine ⟨rfl, ?_⟩
      obtain ⟨-, h0, h1⟩ := hp
      rw [lensHeight] at h1
      rw [if_pos rfl, ← hsin, ← h2]
      constructor <;> nlinarith
  · rintro ⟨rfl, h⟩
    set m := ⌊(u - a + π) / (2 * π)⌋
    set v := u - a - m * (2 * π) with hv
    have hsin : Real.sin v = Real.sin (u - a) := Real.sin_sub_int_mul_two_pi _ _
    have hfl := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((u - a + π) / (2 * π)))
    have hlt := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((u - a + π) / (2 * π)))
    have hne : v ≠ -π := fun e => by
      have h0 : Real.sin (u - a) = 0 := by rw [← hsin, e, Real.sin_neg, Real.sin_pi, neg_zero]
      rw [h0, mul_zero] at h
      cases s <;> simp at h <;> linarith
    have hvπ : |v| < π :=
      abs_lt.2 ⟨(show -π ≤ v by rw [hv]; linarith).lt_of_ne hne.symm, by rw [hv]; linarith⟩
    have hpt : F.band j (v + a, k * (y / k)) = F.band j (u, y) := by
      rw [mul_div_cancel₀ _ hk.ne', show u = v + a + m * (2 * π) by rw [hv]; ring,
        (F.isBand j).periodic_int]
    have hh : lensHeight v = k / 4 * Real.sin (u - a) / k := by
      rw [lensHeight, hsin]
      field_simp
    cases s
    · rw [if_neg Bool.false_ne_true] at h
      refine ⟨_, turn_mem_lensModel hvπ (y := y / k) (div_neg_of_neg_of_pos h.2 hk)
        (hh ▸ div_lt_div_of_pos_right h.1 hk), ?_⟩
      show F.band j (v + π + π + a, k * - -(y / k)) = _
      rw [neg_neg, show v + π + π + a = v + a + 2 * π by ring, (F.isBand j).periodic, hpt]
    · rw [if_pos rfl] at h
      exact ⟨_, mem_lensModel_of_lt hvπ (div_pos h.1 hk) (hh ▸ div_lt_div_of_pos_right h.2 hk),
        hpt⟩

variable {d : ℕ} {α β : Fin d → Set S} {W : Set S} {C : Type*}
  {T : RegionTable α β W (Fin t × Bool) C}
  (hreg : ∀ c, T.region c = bandLenses (F.topBand a k c.1) c.2) (hk : 0 < k) (hk2 : k ≤ 1 / 2)

include hreg hk hk2

/-- **A function given on the lenses** in a band. -/
theorem spread_band (v : Fin t × Bool → ℤ) (i : Fin t) {u y : ℝ} (hy : |y| < 1) :
    T.spread v (F.band i (u, y)) =
      if 0 < y ∧ y < k / 4 * Real.sin (u - a) then v (i, true)
      else if k / 4 * Real.sin (u - a) < y ∧ y < 0 then v (i, false) else 0 := by
  have key := fun j s => F.band_mem_topBand_lens_iff (a := a) hk hk2 (i := i) (j := j) (u := u) hy s
  split_ifs with h₁ h₂
  · exact T.spread_apply v (n := (i, true)) (by rw [hreg]; exact (key i true).2 ⟨rfl, h₁⟩)
  · exact T.spread_apply v (n := (i, false)) (by rw [hreg]; exact (key i false).2 ⟨rfl, h₂⟩)
  · rw [RegionTable.spread, dif_neg]
    rintro ⟨⟨j, s⟩, hn⟩
    rw [hreg] at hn
    obtain ⟨rfl, h⟩ := (key j s).1 hn
    cases s
    exacts [h₂ h, h₁ h]


/-- It is zero off the bands. -/
theorem spread_off_bands (v : Fin t × Bool → ℤ) {x : S}
    (hx : ∀ i (p : ℝ × ℝ), |p.2| < 1 → F.band i p ≠ x) : T.spread v x = 0 := by
  rw [RegionTable.spread, dif_neg]
  rintro ⟨⟨j, s⟩, hn⟩
  rw [hreg] at hn
  obtain ⟨p, hp, he⟩ := F.exists_of_mem_topBand_lens hk hk2 hn
  exact hx j p hp he

end FloerAnalysis.Surgery.TriangleFrame

end

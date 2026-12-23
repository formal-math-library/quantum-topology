/-
A compact manifold embedded in `X × ℝ` with boundary on a level set fills the region between the
sheets.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Regions bounded by a double sheet

Let `h` be non-negative on `X` and let `e` be an injective smooth map of a compact
manifold `W` to `X × ℝ` with bijective differentials that carries the boundary of `W` onto
`t² = h x`.  Then the image of `e` is the region `t² ≤ h x`.

## Main results

* `DefectTQFT.FRS.range_eq_region`: the image is the region.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace DefectTQFT.FRS

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {W : Type*} [TopologicalSpace W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) ∞ W]

/-- A closed set of reals that is a neighbourhood of each of its points in a preconnected set
contains that set once it meets it. -/
theorem forall_of_isPreconnected {s : Set ℝ} (hs : IsPreconnected s) {R : Set ℝ} (hc : IsClosed R)
    (ho : ∀ t ∈ s, t ∈ R → R ∈ 𝓝 t) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : t₀ ∈ R) :
    ∀ t ∈ s, t ∈ R := by
  intro t ht
  by_contra hn
  obtain ⟨u, hu, hu1, hu2⟩ := hs (interior R) Rᶜ isOpen_interior hc.isOpen_compl
    (fun x hx => (em (x ∈ R)).imp (fun h => mem_interior_iff_mem_nhds.2 (ho x hx h)) id)
    ⟨t₀, ht₀, mem_interior_iff_mem_nhds.2 (ho _ ht₀ h₀)⟩ ⟨t, ht, hn⟩
  exact hu2 (interior_subset hu1)

/-- A compact manifold embedded in `X × ℝ` with its boundary onto `t² = h x` fills the region
`t² ≤ h x`. -/
theorem range_eq_region {h : X → ℝ} (h0 : ∀ x, 0 ≤ h x)
    {e : W → X × ℝ} (he : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e)
    (hd : ∀ w, Function.Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e w))
    (hinj : Function.Injective e)
    (hbd : e '' (𝓡∂ (2 + 1)).boundary W = {p : X × ℝ | p.2 ^ 2 = h p.1}) :
    range e = {p : X × ℝ | p.2 ^ 2 ≤ h p.1} := by
  have hcl : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  have hopen : ∀ p ∈ range e, p.2 ^ 2 ≠ h p.1 → range e ∈ 𝓝 p := by
    rintro _ ⟨w, rfl⟩ hp
    have hw : (𝓡∂ (2 + 1)).IsInteriorPoint w := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => hp (hbd.subset ⟨w, hb, rfl⟩)
    have hl : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e w :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hw
        (Eventually.of_forall fun y => he y) (hd w)
    obtain ⟨Φ, hw', hΦ⟩ := hl
    refine mem_of_superset (Φ.open_target.mem_nhds (hΦ hw' ▸ Φ.map_source hw')) ?_
    intro q hq
    exact ⟨Φ.symm q, (hΦ (Φ.map_target hq)).trans (Φ.right_inv hq)⟩
  have hline : ∀ x : X, Continuous fun t : ℝ => (x, t) := fun x => continuous_const.prodMk continuous_id
  have hclosed : ∀ x : X, IsClosed {t : ℝ | (x, t) ∈ range e} := fun x => hcl.preimage (hline x)
  have hspread : ∀ (x : X) {s : Set ℝ}, IsPreconnected s → (∀ t ∈ s, t ^ 2 ≠ h x) →
      ∀ t₀ ∈ s, (x, t₀) ∈ range e → ∀ t ∈ s, (x, t) ∈ range e := fun x s hs hne t₀ ht₀ h₀ =>
    forall_of_isPreconnected hs (hclosed x)
      (fun t ht hte => (hline x).continuousAt (hopen _ hte (hne t ht))) ht₀ h₀
  obtain ⟨B, hB⟩ := ((isCompact_range he.continuous).image continuous_snd).isBounded.exists_norm_le
  have hin : ∀ (x : X) (t : ℝ), (x, t) ∈ range e → t ^ 2 ≤ h x := by
    intro x t ht
    by_contra hlt
    have hlt' : h x < t ^ 2 := not_le.1 hlt
    have hb : ∀ u, (x, u) ∈ range e → |u| ≤ B := fun u hu => hB u ⟨(x, u), hu, rfl⟩
    have hB0 : 0 ≤ B := (abs_nonneg t).trans (hb t ht)
    rcases lt_trichotomy t 0 with h1 | h1 | h1
    · have := hb _ (hspread x (s := Iic t) isPreconnected_Iic (fun u (hu : u ≤ t) => by nlinarith)
        t self_mem_Iic ht (t - B - 1) (show t - B - 1 ≤ t by linarith))
      rw [abs_le] at this
      linarith
    · subst h1
      nlinarith [h0 x]
    · have := hb _ (hspread x (s := Ici t) isPreconnected_Ici (fun u (hu : t ≤ u) => by nlinarith)
        t self_mem_Ici ht (t + B + 1) (show t ≤ t + B + 1 by linarith))
      rw [abs_le] at this
      linarith
  refine Subset.antisymm (fun p hp => hin p.1 p.2 hp) fun p hp => ?_
  obtain ⟨x, t⟩ := p
  rcases (show t ^ 2 ≤ h x from hp).eq_or_lt with heq | hlt
  · obtain ⟨w, -, hw⟩ := hbd.superset (show (x, t) ∈ {p : X × ℝ | p.2 ^ 2 = h p.1} from heq)
    exact ⟨w, hw⟩
  -- the middle `(x, 0)` is in the image, as a limit of middles of nearby interior points
  have hmid : (x, (0 : ℝ)) ∈ range e := by
    obtain ⟨w₀, -, hw₀⟩ := hbd.superset
      (show (x, Real.sqrt (h x)) ∈ {p : X × ℝ | p.2 ^ 2 = h p.1} from Real.sq_sqrt (h0 x))
    have hzero : ∀ w ∈ (𝓡∂ (2 + 1)).interior W, ((e w).1, (0 : ℝ)) ∈ range e := by
      intro w hw
      have hle := hin (e w).1 (e w).2 ⟨w, rfl⟩
      have hne : (e w).2 ^ 2 ≠ h (e w).1 := fun heq => by
        obtain ⟨w', hb, hw'⟩ := hbd.superset (show e w ∈ {p : X × ℝ | p.2 ^ 2 = h p.1} from heq)
        obtain rfl := hinj hw'
        exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hw) hb
      have hlt' : (e w).2 ^ 2 < h (e w).1 := lt_of_le_of_ne hle hne
      refine hspread (e w).1 (s := Ioo (-Real.sqrt (h (e w).1)) (Real.sqrt (h (e w).1)))
        isPreconnected_Ioo (fun u hu heq => ?_) (e w).2 (abs_lt.1 ?_) ⟨w, rfl⟩ 0 ?_
      · have h2 : |u| = Real.sqrt (h (e w).1) := by rw [← Real.sqrt_sq_eq_abs, heq]
        exact (abs_lt.2 hu).ne h2
      · rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt'
      · have := Real.sqrt_pos.2 (lt_of_le_of_lt (sq_nonneg _) hlt')
        exact ⟨by linarith, this⟩
    have hcont : Continuous fun w => ((e w).1, (0 : ℝ)) := he.continuous.fst.prodMk continuous_const
    have := (IsClosed.preimage hcont hcl).closure_subset_iff.2 hzero
      ((𝓡∂ (2 + 1)).dense_interior w₀)
    simpa [hw₀] using this
  have hlt' : |t| < Real.sqrt (h x) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  refine hspread x (s := Ioo (-Real.sqrt (h x)) (Real.sqrt (h x))) isPreconnected_Ioo
    (fun u hu heq => ?_) 0 ?_ hmid t (abs_lt.1 hlt')
  · have h2 : |u| = Real.sqrt (h x) := by rw [← Real.sqrt_sq_eq_abs, heq]
    exact (abs_lt.2 hu).ne h2
  · have := (abs_nonneg t).trans_lt hlt'
    exact ⟨by linarith, this⟩

end DefectTQFT.FRS

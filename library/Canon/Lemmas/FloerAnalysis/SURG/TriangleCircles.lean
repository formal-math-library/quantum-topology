/-
The circles of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles.Basic
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame.Basic

/-!
# The circles of the surgery triangle

In a frame the cores with the meridian, the thin graphs with the squeezed diagonal and the thin
graphs with the longitude are families of disjoint smoothly embedded circles.

## Main results

* `FloerAnalysis.Surgery.diagonalHeight_mem_cross`: the middle curve is in the thin cross.
* `FloerAnalysis.Surgery.TriangleFrame.isSmoothEmbedding_middleSystem` and its companions.
* `FloerAnalysis.Surgery.TriangleFrame.disjoint_middleSystem` and its companions.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- The squeezed diagonal lies in the cross of width `ε`. -/
theorem diagonalHeight_mem_cross {η ε c r : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hc : 2 * η < c) (hc' : c < 1 / 2 - η) (hr : ε ≤ r) (u : ℝ) :
    (u, diagonalHeight hη hη' hε hε' c u) ∈ cross r := by
  set s := (squeezeHomeo hη hη' hε hε').symm u
  have hu : squeeze η ε s = u := (squeezeHomeo hη hη' hε hε').apply_symm_apply u
  have hv : diagonalHeight hη hη' hε hε' c u = squeeze η ε (c - s) := rfl
  have small : ∀ (x : ℝ) (m : ℤ), |x - m| < 1 / 2 - η → |squeeze η ε x - m| < r := by
    intro x m hx
    rw [squeeze_of_abs_le hη hη' hx, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    nlinarith [abs_nonneg (x - m)]
  have key : (∃ m : ℤ, |s - m| < 1 / 2 - η) ∨ ∃ m : ℤ, |c - s - m| < 1 / 2 - η := by
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    have far : ∀ x : ℝ, (∀ m : ℤ, 1 / 2 - η ≤ |x - m|) →
        |x - ⌊x⌋ - 1 / 2| ≤ η := fun x hx => by
      have a := hx ⌊x⌋
      have b := hx (⌊x⌋ + 1)
      have p := Int.floor_le x
      have q := Int.lt_floor_add_one x
      push_cast at b
      rw [abs_of_nonneg (by linarith)] at a
      rw [abs_of_nonpos (by linarith)] at b
      rw [abs_le]
      constructor <;> linarith
    have a := abs_le.1 (far s h1)
    have b := abs_le.1 (far (c - s) h2)
    set k := ⌊s⌋ + ⌊c - s⌋ + 1 with hk
    have hk' : (k : ℝ) = ⌊s⌋ + ⌊c - s⌋ + 1 := by rw [hk]; push_cast; ring
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
  rw [mem_cross]
  rcases key with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m, hu ▸ small s m hm⟩
  · exact Or.inr ⟨m, hv ▸ small (c - s) m hm⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace TriangleFrame

variable {t : ℕ} (F : TriangleFrame S t)

/-- A periodic graph over the longitude in the cross is a circle. -/
theorem periodic_longitudeChart {h : ℝ → ℝ} (hh : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m) :
    Periodic (fun s => F.longitudeChart (s, h (s / (2 * Real.pi)))) (2 * Real.pi) := fun s => by
  obtain ⟨m, hm⟩ := hh (s / (2 * Real.pi))
  simp only [longitudeChart]
  rw [add_div, div_self Real.two_pi_pos.ne', hm]
  simpa using F.torus_periodic (s / (2 * Real.pi), h (s / (2 * Real.pi))) 1 m

/-- The coordinates along the longitude are local diffeomorphisms on the cross. -/
theorem isLocalDiffeomorphAt_longitudeChart {p : ℝ × ℝ}
    (hp : (p.1 / (2 * Real.pi), p.2) ∈ cross F.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ F.longitudeChart p := by
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ) with hL
  have hL' : ∀ q : ℝ × ℝ, L q = (q.1 / (2 * Real.pi), q.2) := fun q => by
    simp [hL, div_eq_mul_inv]
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L p :=
    L.toDiffeomorph.isLocalDiffeomorph p
  have h2 := IsLocalDiffeomorphAt.comp (hf := h1) (g := F.torus)
    (hg := F.torus_isLocalDiffeomorphAt (L p) (by rwa [hL']))
  rwa [show F.torus ∘ L = F.longitudeChart from funext fun q => by
    simp [longitudeChart, hL']] at h2

/-- A graph over the longitude in the cross is an embedded circle. -/
theorem isSmoothEmbedding_longitudeChart [RiemannSurface S] {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hint : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m) (hmem : ∀ u, (u, h u) ∈ cross F.radius) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (graphCircle F.longitudeChart fun s => h (s / (2 * Real.pi))) :=
  isSmoothEmbedding_graphCircle (hh.comp (contDiff_id.div_const _))
    (fun s => F.isLocalDiffeomorphAt_longitudeChart (hmem _)) (F.periodic_longitudeChart hint)
    fun s u e => by
      obtain ⟨m, hm⟩ := (F.torus_injective _ (hmem _) _ (hmem _) e).1
      refine ⟨m, ?_⟩
      dsimp only at hm
      rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at hm
      exact hm

/-- The axis of the meridian is in the cross. -/
theorem meridian_mem_cross (v : ℝ) : ((0 : ℝ), v) ∈ cross F.radius :=
  mem_cross.2 (Or.inl ⟨0, by simpa using F.radius_pos⟩)

/-- The axis of the longitude is in the cross. -/
theorem longitude_mem_cross (u : ℝ) : (u, (0 : ℝ)) ∈ cross F.radius :=
  mem_cross.2 (Or.inr ⟨0, by simpa using F.radius_pos⟩)

/-- The meridian is an embedded circle. -/
theorem isSmoothEmbedding_meridianChart [RiemannSurface S] :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle F.meridianChart 0) := by
  refine isSmoothEmbedding_graphCircle (G := F.meridianChart) (h := 0) contDiff_const
    (fun s => ?_) (fun s => ?_) fun s u e => ?_
  · set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))) with hL
    have hL' : ∀ q : ℝ × ℝ, L q = (q.2, q.1 / (2 * Real.pi)) := fun q => by
      simp [hL, div_eq_mul_inv]
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L (s, (0 : ℝ → ℝ) s) :=
      L.toDiffeomorph.isLocalDiffeomorph _
    have h2 := IsLocalDiffeomorphAt.comp (hf := h1) (g := F.torus)
      (hg := F.torus_isLocalDiffeomorphAt (L (s, (0 : ℝ → ℝ) s))
        (by rw [hL']; exact F.meridian_mem_cross _))
    rwa [show F.torus ∘ L = F.meridianChart from funext fun q => by
      simp [meridianChart, hL']] at h2
  · simp only [meridianChart, Pi.zero_apply, add_div, div_self Real.two_pi_pos.ne']
    simpa using F.torus_periodic ((0 : ℝ), s / (2 * Real.pi)) 0 1
  · obtain ⟨m, hm⟩ := (F.torus_injective _ (F.meridian_mem_cross _) _ (F.meridian_mem_cross _) e).2
    refine ⟨m, ?_⟩
    dsimp only at hm
    rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at hm
    exact hm

section Systems

variable {ε : ℝ}

/-- The graphs of the middle family are thin. -/
theorem abs_middleGraph_lt (hε : 0 < ε) (hε' : ε < 1) (s : ℝ) : |ε * Real.sin s| < 1 := by
  rw [abs_mul, abs_of_pos hε]
  nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]

/-- The graphs of the third family are thin. -/
theorem abs_longitudeGraph_lt (hε : 0 < ε) (hε' : ε < 1 / 2) (s : ℝ) :
    |2 * ε * Real.sin (s - Real.pi / 3)| < 1 := by
  rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
  nlinarith [Real.abs_sin_le_one (s - Real.pi / 3), abs_nonneg (Real.sin (s - Real.pi / 3))]

variable [RiemannSurface S]

/-- The cores and the meridian are embedded circles. -/
theorem isSmoothEmbedding_meridianSystem (k : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.meridianSystem k) := by
  induction k using Fin.lastCases with
  | last =>
    simp only [meridianSystem, Fin.snoc_last]
    exact F.isSmoothEmbedding_meridianChart
  | cast i =>
    simp only [meridianSystem, Fin.snoc_castSucc]
    exact (F.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp

/-- The middle circles are embedded. -/
theorem isSmoothEmbedding_middleSystem (hε : 0 < ε) (hε' : ε < 1) (hr : ε ≤ F.radius)
    (k : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.middleSystem hε hε'.le k) := by
  induction k using Fin.lastCases with
  | last =>
    simp only [middleSystem, Fin.snoc_last]
    exact F.isSmoothEmbedding_longitudeChart (contDiff_diagonalHeight _ _ hε hε'.le _)
      (fun u => ⟨-1, by
        have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'.le
          (3 / 10) u 1
        push_cast at this ⊢
        linarith⟩)
      (fun u => diagonalHeight_mem_cross _ _ hε hε'.le (by norm_num) (by norm_num) hr u)
  | cast i =>
    simp only [middleSystem, Fin.snoc_castSucc]
    exact (F.isBand i).isSmoothEmbedding_graph (contDiff_const.mul Real.contDiff_sin)
      (fun s => by simp) (abs_middleGraph_lt hε hε')

/-- The circles of the third family are embedded. -/
theorem isSmoothEmbedding_longitudeSystem (hε : 0 < ε) (hε' : ε < 1 / 2) (k : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.longitudeSystem ε k) := by
  induction k using Fin.lastCases with
  | last =>
    simp only [longitudeSystem, Fin.snoc_last]
    exact F.isSmoothEmbedding_longitudeChart (h := fun _ => 0) contDiff_const
      (fun _ => ⟨0, by simp⟩) F.longitude_mem_cross
  | cast i =>
    simp only [longitudeSystem, Fin.snoc_castSucc]
    exact (F.isBand i).isSmoothEmbedding_graph
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)))
      (fun s => by rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi by ring,
        Real.sin_add_two_pi]) (abs_longitudeGraph_lt hε hε')

omit [RiemannSurface S] in
/-- Circles in different tunnels, or in a tunnel and in the cross, are disjoint. -/
theorem disjoint_snoc {c : Fin t → Circle → S} {γ : Circle → S}
    (hc : ∀ i u, ∃ p : ℝ × ℝ, |p.2| < 1 ∧ c i u = F.band i p)
    (hγ : ∀ u, ∃ x ∈ cross F.radius, γ u = F.torus x) :
    Pairwise fun k k' => Disjoint (range (Fin.snoc (α := fun _ => Circle → S) c γ k))
      (range (Fin.snoc (α := fun _ => Circle → S) c γ k')) := by
  have hct : ∀ i, Disjoint (range (c i)) (range γ) := fun i => by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨p, hp, e⟩ := hc i u
    obtain ⟨x, hx, e'⟩ := hγ v
    exact F.band_ne_torus i p hp x hx ((e.symm.trans hv.symm).trans e')
  intro k k' hne
  induction k using Fin.lastCases with
  | last =>
    induction k' using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast j => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hct j).symm
  | cast i =>
    induction k' using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hct i
    | cast j =>
      simp only [Fin.snoc_castSucc]
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨p, hp, e⟩ := hc i u
      obtain ⟨q, hq, e'⟩ := hc j v
      exact hne (congrArg Fin.castSucc
        (F.band_disjoint i j p q hp hq ((e.symm.trans hv.symm).trans e')))

omit [RiemannSurface S] in
/-- The cores and the meridian are disjoint. -/
theorem disjoint_meridianSystem :
    Pairwise fun k k' => Disjoint (range (F.meridianSystem k)) (range (F.meridianSystem k')) :=
  F.disjoint_snoc (fun _ _ => ⟨(_, 0), by simp, rfl⟩)
    fun u => ⟨(0, Complex.arg (u : ℂ) / (2 * Real.pi)), F.meridian_mem_cross _, rfl⟩

omit [RiemannSurface S] in
/-- The middle circles are disjoint. -/
theorem disjoint_middleSystem (hε : 0 < ε) (hε' : ε < 1) (hr : ε ≤ F.radius) :
    Pairwise fun k k' => Disjoint (range (F.middleSystem hε hε'.le k))
      (range (F.middleSystem hε hε'.le k')) :=
  F.disjoint_snoc (fun _ _ => ⟨(_, _), abs_middleGraph_lt hε hε' _, rfl⟩)
    fun u => ⟨(Complex.arg (u : ℂ) / (2 * Real.pi), _),
      diagonalHeight_mem_cross _ _ hε hε'.le (by norm_num) (by norm_num) hr _, rfl⟩

omit [RiemannSurface S] in
/-- The circles of the third family are disjoint. -/
theorem disjoint_longitudeSystem (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Pairwise fun k k' => Disjoint (range (F.longitudeSystem ε k))
      (range (F.longitudeSystem ε k')) :=
  F.disjoint_snoc (fun _ _ => ⟨(_, _), abs_longitudeGraph_lt hε hε' _, rfl⟩)
    fun u => ⟨(Complex.arg (u : ℂ) / (2 * Real.pi), 0), F.longitude_mem_cross _, rfl⟩

end Systems

end TriangleFrame

end FloerAnalysis.Surgery

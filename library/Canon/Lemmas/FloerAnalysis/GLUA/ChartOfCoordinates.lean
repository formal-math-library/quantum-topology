/-
A chart family along a disc from a family of coordinates along it.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EdgeCoordinates
import Canon.Lemmas.FloerAnalysis.GLUA.FibreInverse
import Canon.Lemmas.FloerAnalysis.GLUA.Flattened
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Chart families from coordinates along a disc

Let `F (p, z)` be coordinates on the manifold, for `p` near the strip and `z` near `w p`, with
invertible derivative in `z`, independent of `t` at both ends and real on the tori along the
edges.  Their inverse is a chart family along `w`: it is defined on a tube of uniform radius
about the section `p ↦ F (p, w p)`, also at infinity.  Moved by a section `η` close to this one
that is real on the edges and vanishes at the ends, it is a `FloerAnalysis.TR.IsDiscChart`.

## Main results

* `FloerAnalysis.GLUA.IsCoordinatesAlong.exists_inverse`: the inverse family and its tube.
* `FloerAnalysis.GLUA.IsCoordinatesAlong.exists_discChart`: the chart families about nearby
  sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Coordinates `F` on the open set `O` along the map `w` of the strip from `x` to `y`: with
invertible derivative in the second variable, independent of `t` beyond `R`, and real on `Tβ`
along `s = 0` and on `Tα` along `s = 1`. -/
structure IsCoordinatesAlong (Tα Tβ : Set X) (x y : X) (F : (ℝ × ℝ) × X → Fin d → ℂ)
    (O : Set ((ℝ × ℝ) × X)) (w : ℝ × ℝ → X) (R : ℝ) : Prop where
  time_nonneg : 0 ≤ R
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F O
  static_pos : ∀ (q : (ℝ × ℝ) × X) (t : ℝ), q ∈ O → R < q.1.2 → R < t →
    ((q.1.1, t), q.2) ∈ O ∧ F q = F ((q.1.1, t), q.2)
  static_neg : ∀ (q : (ℝ × ℝ) × X) (t : ℝ), q ∈ O → q.1.2 < -R → t < -R →
    ((q.1.1, t), q.2) ∈ O ∧ F q = F ((q.1.1, t), q.2)
  continuousOn : ContinuousOn w strip
  tendsto_pos : ∀ U ∈ 𝓝 y, ∀ᶠ t : ℝ in atTop, ∀ s ∈ Icc (0 : ℝ) 1, w (s, t) ∈ U
  tendsto_neg : ∀ U ∈ 𝓝 x, ∀ᶠ t : ℝ in atBot, ∀ s ∈ Icc (0 : ℝ) 1, w (s, t) ∈ U
  bijective : ∀ p ∈ strip, (p, w p) ∈ O ∧ Function.Bijective (sliceDeriv F (p, w p))
  bijective_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R < t →
    ((s, t), y) ∈ O ∧ Function.Bijective (sliceDeriv F ((s, t), y))
  bijective_neg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t < -R →
    ((s, t), x) ∈ O ∧ Function.Bijective (sliceDeriv F ((s, t), x))
  flat_zero : GLUB.IsFlattened (d := d) Tβ
  flat_one : GLUB.IsFlattened (d := d) Tα
  mem_zero : ∀ t : ℝ, w (0, t) ∈ Tβ
  mem_one : ∀ t : ℝ, w (1, t) ∈ Tα
  ends_mem : x ∈ Tα ∧ x ∈ Tβ ∧ y ∈ Tα ∧ y ∈ Tβ
  edge_zero : ∀ (t : ℝ) (z : X), z = w (0, t) ∨ (R < t ∧ z = y) ∨ (t < -R ∧ z = x) →
    ∀ᶠ a : ℝ × X in 𝓝 (t, z), a.2 ∈ Tβ → F ((0, a.1), a.2) ∈ realVectors d
  edge_one : ∀ (t : ℝ) (z : X), z = w (1, t) ∨ (R < t ∧ z = y) ∨ (t < -R ∧ z = x) →
    ∀ᶠ a : ℝ × X in 𝓝 (t, z), a.2 ∈ Tα → F ((1, a.1), a.2) ∈ realVectors d

/-- A neighbourhood of a closed interval contains a larger open interval. -/
theorem exists_Ioo_subset {U : Set ℝ} (hU : IsOpen U) (h : Icc (0 : ℝ) 1 ⊆ U) :
    ∃ δ > 0, Ioo (-δ) (1 + δ) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hU h
  refine ⟨δ, hδ, fun s hs => hsub (mem_thickening_iff.2 ⟨max 0 (min 1 s),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩)⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> rcases le_total 1 s with h1 | h1 <;> rcases le_total 0 s with h2 | h2 <;>
    simp [h1, h2] <;> linarith [hs.1, hs.2]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Coordinates injective on a compact set are injective near it. -/
theorem exists_isOpen_injOn [T2Space X] {F : (ℝ × ℝ) × X → Fin d → ℂ} {O : Set ((ℝ × ℝ) × X)}
    (hO : IsOpen O) (hF : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F O)
    {K : Set ((ℝ × ℝ) × X)} (hK : IsCompact K) (hKO : K ⊆ O)
    (hbij : ∀ q ∈ K, Function.Bijective (sliceDeriv F q))
    (hinj : InjOn (fun q => (q.1, F q)) K) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ N ⊆ O ∧ InjOn (fun q => (q.1, F q)) N ∧
      ∀ q ∈ N, Function.Bijective (sliceDeriv F q) := by
  have hloc : ∀ q ∈ K, ∃ U ∈ 𝓝 q, InjOn (fun q => (q.1, F q)) U := fun q hq => by
    obtain ⟨U, hU, hqU, -, hUi, -⟩ := exists_local_fibreInverse hO hF (hKO hq) (hbij q hq)
    exact ⟨U, hU.mem_nhds hqU, hUi⟩
  obtain ⟨N₁, hN₁, hKN₁, hi⟩ := hinj.exists_isOpen_superset hK
    (fun q hq => continuous_fst.continuousAt.prodMk
      (hF.continuousOn.continuousAt (hO.mem_nhds (hKO hq)))) hloc
  have hKb : K ⊆ interior {q | q ∈ O ∧ Function.Bijective (sliceDeriv F q)} := fun q hq => by
    obtain ⟨U, hU, hqU, hUO, -, hUb, -⟩ := exists_local_fibreInverse hO hF (hKO hq) (hbij q hq)
    exact mem_interior.2 ⟨U, fun r hr => ⟨hUO hr, hUb r hr⟩, hU, hqU⟩
  exact ⟨_, hN₁.inter isOpen_interior, subset_inter hKN₁ hKb,
    fun q hq => (interior_subset hq.2).1, hi.mono inter_subset_left,
    fun q hq => (interior_subset hq.2).2⟩

/-- Where coordinates do not depend on `t`, a tube about a constant section of uniform width on
which they are injective with invertible derivative. -/
theorem exists_end_tube [T2Space X] {F : (ℝ × ℝ) × X → Fin d → ℂ} {O : Set ((ℝ × ℝ) × X)}
    (hO : IsOpen O) (hF : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F O)
    {H : Set ℝ} (hstat : ∀ (q : (ℝ × ℝ) × X) (t : ℝ), q ∈ O → q.1.2 ∈ H → t ∈ H →
      ((q.1.1, t), q.2) ∈ O ∧ F q = F ((q.1.1, t), q.2))
    {t₁ : ℝ} (ht₁ : t₁ ∈ H) {y : X}
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t₁), y) ∈ O ∧
      Function.Bijective (sliceDeriv F ((s, t₁), y))) :
    ∃ δ > 0, ∃ N : Set X, IsOpen N ∧ y ∈ N ∧ (Ioo (-δ) (1 + δ) ×ˢ H) ×ˢ N ⊆ O ∧
      InjOn (fun q => (q.1, F q)) ((Ioo (-δ) (1 + δ) ×ˢ H) ×ˢ N) ∧
      ∀ q ∈ (Ioo (-δ) (1 + δ) ×ˢ H) ×ˢ N, Function.Bijective (sliceDeriv F q) := by
  set K : Set ((ℝ × ℝ) × X) := (Icc 0 1 ×ˢ {t₁}) ×ˢ {y} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_singleton).prod isCompact_singleton
  have hmem : ∀ q ∈ K, ∃ s ∈ Icc (0 : ℝ) 1, q = ((s, t₁), y) := by
    rintro ⟨⟨s, t⟩, z⟩ ⟨⟨hs, ht⟩, hz⟩
    rw [mem_singleton_iff] at ht hz
    exact ⟨s, hs, by rw [show t = t₁ from ht, show z = y from hz]⟩
  obtain ⟨U, hU, hKU, hUO, hUi, hUb⟩ := exists_isOpen_injOn hO hF hKc
    (fun q hq => by obtain ⟨s, hs, rfl⟩ := hmem q hq; exact (hy s hs).1)
    (fun q hq => by obtain ⟨s, hs, rfl⟩ := hmem q hq; exact (hy s hs).2)
    (fun q hq q' hq' h => Prod.ext (congrArg Prod.fst h :) (hq.2.trans hq'.2.symm))
  obtain ⟨u, N, huo, hNo, hKu, hyN, huN⟩ :=
    generalized_tube_lemma (isCompact_Icc.prod isCompact_singleton) isCompact_singleton hU hKU
  obtain ⟨δ, hδ, hδu⟩ := exists_Ioo_subset (U := (fun s : ℝ => (s, t₁)) ⁻¹' u)
    (huo.preimage (Continuous.prodMk_left t₁)) fun s hs => hKu ⟨hs, rfl⟩
  have hin : ∀ q ∈ (Ioo (-δ) (1 + δ) ×ˢ H) ×ˢ N, ((q.1.1, t₁), q.2) ∈ U :=
    fun q hq => huN ⟨hδu hq.1.1, hq.2⟩
  have hmv : ∀ q ∈ (Ioo (-δ) (1 + δ) ×ˢ H) ×ˢ N,
      q ∈ O ∧ F ((q.1.1, t₁), q.2) = F q := fun q hq =>
    hstat _ q.1.2 (hUO (hin q hq)) ht₁ hq.1.2
  refine ⟨δ, hδ, N, hNo, hyN rfl, fun q hq => (hmv q hq).1, fun q hq q' hq' h => ?_,
    fun q hq => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2
    refine Prod.ext h1 (congrArg Prod.snd (hUi (hin q hq) (hin q' hq') (Prod.ext ?_ ?_)) :)
    · simp [h1]
    · exact (hmv q hq).2.trans (h2.trans (hmv q' hq').2.symm)
  · have h3 : sliceDeriv F ((q.1.1, t₁), q.2) = sliceDeriv F q := by
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [(Continuous.prodMk_right (q.1.1, t₁)).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hin q hq))] with z hz
      exact (hstat ((q.1.1, t₁), z) q.1.2 (hUO hz) ht₁ hq.1.2).2
    exact h3 ▸ hUb _ (hin q hq)

variable {Tα Tβ : Set X} {x y : X} {F : (ℝ × ℝ) × X → Fin d → ℂ} {O : Set ((ℝ × ℝ) × X)}
  {w : ℝ × ℝ → X} {R : ℝ}

/-- Coordinates along a disc invert to a chart family defined, and real exactly on the tori, on a
tube of uniform radius about the section `p ↦ F (p, w p)`. -/
theorem IsCoordinatesAlong.exists_inverse [T2Space X]
    (h : IsCoordinatesAlong Tα Tβ x y F O w R) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W : Set ((ℝ × ℝ) × X)) (R₁ ρ₁ δ₀ : ℝ),
      R ≤ R₁ ∧ 0 < ρ₁ ∧ 0 < δ₀ ∧ IsOpen V ∧ IsOpen W ∧ W ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V ∧
      (∀ r ∈ V, (GLUB.fibreDeriv Φ r).IsInvertible) ∧
      (∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2) ∧
      (∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2) ∧
      (∀ (r : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), r ∈ V → R₁ < r.1.2 → R₁ < t →
        ((r.1.1, t), r.2) ∈ V ∧ Φ r = Φ ((r.1.1, t), r.2)) ∧
      (∀ (r : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), r ∈ V → r.1.2 < -R₁ → t < -R₁ →
        ((r.1.1, t), r.2) ∈ V ∧ Φ r = Φ ((r.1.1, t), r.2)) ∧
      (∀ p ∈ strip, (p, w p) ∈ W) ∧
      (∀ s ∈ Ioo (-δ₀) (1 + δ₀), ∀ t, R₁ < t → ((s, t), y) ∈ W) ∧
      (∀ s ∈ Ioo (-δ₀) (1 + δ₀), ∀ t, t < -R₁ → ((s, t), x) ∈ W) ∧
      ∀ p ∈ strip, ∀ v ∈ ball (F (p, w p)) ρ₁, (p, v) ∈ V ∧
        (p.1 = 0 → (Φ (p, v) ∈ Tβ ↔ v ∈ realVectors d)) ∧
        (p.1 = 1 → (Φ (p, v) ∈ Tα ↔ v ∈ realVectors d)) := by
  classical
  have : Nonempty X := ⟨x⟩
  have hR := h.time_nonneg
  set G : (ℝ × ℝ) × X → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (q.1, F q) with hG
  obtain ⟨δy, hδy, Ny, hNy, hyNy, hTyO, hTyi, hTyb⟩ := exists_end_tube h.isOpen h.contMDiffOn
    (H := Ioi R) h.static_pos (t₁ := R + 1) (show R < R + 1 by linarith)
    fun s hs => h.bijective_pos s hs _ (by linarith)
  obtain ⟨δx, hδx, Nx, hNx, hxNx, hTxO, hTxi, hTxb⟩ := exists_end_tube h.isOpen h.contMDiffOn
    (H := Iio (-R)) h.static_neg (t₁ := -R - 1) (show -R - 1 < -R by linarith)
    fun s hs => h.bijective_neg s hs _ (by linarith)
  obtain ⟨My, hMy⟩ := eventually_atTop.1 (h.tendsto_pos Ny (hNy.mem_nhds hyNy))
  obtain ⟨Mx, hMx⟩ := eventually_atBot.1 (h.tendsto_neg Nx (hNx.mem_nhds hxNx))
  obtain ⟨m, hmR, hmy, hmx⟩ : ∃ m, R + 1 ≤ m ∧ My ≤ m ∧ -Mx ≤ m :=
    ⟨max (R + 1) (max My (-Mx)), le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  -- the middle
  set L : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-(m + 1)) (m + 1) with hL
  have hLs : L ⊆ strip := prod_mono subset_rfl (subset_univ _)
  obtain ⟨Nm, hNm, hKNm, hNmO, hNmi, hNmb⟩ := exists_isOpen_injOn h.isOpen h.contMDiffOn
    (K := (fun p => (p, w p)) '' L)
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuousOn_id.prodMk (h.continuousOn.mono hLs)))
    (by rintro _ ⟨p, hp, rfl⟩; exact (h.bijective p (hLs hp)).1)
    (by rintro _ ⟨p, hp, rfl⟩; exact (h.bijective p (hLs hp)).2)
    (by
      rintro _ ⟨p, -, rfl⟩ _ ⟨p', -, rfl⟩ hpp'
      obtain rfl : p = p' := congrArg Prod.fst hpp'
      rfl)
  set δ₀ := min δy δx with hδ₀
  have hsubI : ∀ δ, δ₀ ≤ δ → ∀ s ∈ Ioo (-δ₀) (1 + δ₀), s ∈ Ioo (-δ) (1 + δ) := fun δ hδ s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (-δ₀) (1 + δ₀) := fun s hs =>
    ⟨by linarith [hs.1, lt_min hδy hδx], by linarith [hs.2, lt_min hδy hδx]⟩
  set Wm : Set ((ℝ × ℝ) × X) := Nm ∩ (fun q => q.1.1) ⁻¹' Ioo (-δ₀) (1 + δ₀) ∩
    (fun q => q.1.2) ⁻¹' Ioo (-(m + 1)) (m + 1) ∩
    ((fun q => q.1.2) ⁻¹' Iio (m + 1 / 2) ∪ Prod.snd ⁻¹' Ny) ∩
    ((fun q => q.1.2) ⁻¹' Ioi (-(m + 1 / 2)) ∪ Prod.snd ⁻¹' Nx) with hWm
  set Wy : Set ((ℝ × ℝ) × X) := (Ioo (-δ₀) (1 + δ₀) ×ˢ Ioi (m + 1 / 2)) ×ˢ Ny with hWy
  set Wx : Set ((ℝ × ℝ) × X) := (Ioo (-δ₀) (1 + δ₀) ×ˢ Iio (-(m + 1 / 2))) ×ˢ Nx with hWx
  set W := Wm ∪ Wy ∪ Wx with hW
  have hs1 : Continuous fun q : (ℝ × ℝ) × X => q.1.1 := continuous_fst.comp continuous_fst
  have hs2 : Continuous fun q : (ℝ × ℝ) × X => q.1.2 := continuous_snd.comp continuous_fst
  have hWo : IsOpen W :=
    ((((((hNm.inter (isOpen_Ioo.preimage hs1)).inter (isOpen_Ioo.preimage hs2)).inter
      ((isOpen_Iio.preimage hs2).union (hNy.preimage continuous_snd))).inter
      ((isOpen_Ioi.preimage hs2).union (hNx.preimage continuous_snd))).union
      ((isOpen_Ioo.prod isOpen_Ioi).prod hNy)).union ((isOpen_Ioo.prod isOpen_Iio).prod hNx))
  have hTy : ∀ q : (ℝ × ℝ) × X, q.1.1 ∈ Ioo (-δ₀) (1 + δ₀) → R < q.1.2 → q.2 ∈ Ny →
      q ∈ (Ioo (-δy) (1 + δy) ×ˢ Ioi R) ×ˢ Ny := fun q h1 h2 h3 =>
    ⟨⟨hsubI δy (min_le_left _ _) _ h1, h2⟩, h3⟩
  have hTx : ∀ q : (ℝ × ℝ) × X, q.1.1 ∈ Ioo (-δ₀) (1 + δ₀) → q.1.2 < -R → q.2 ∈ Nx →
      q ∈ (Ioo (-δx) (1 + δx) ×ˢ Iio (-R)) ×ˢ Nx := fun q h1 h2 h3 =>
    ⟨⟨hsubI δx (min_le_right _ _) _ h1, h2⟩, h3⟩
  have hS : ∀ q ∈ W, q.1.1 ∈ Ioo (-δ₀) (1 + δ₀) := by
    rintro q ((hq | hq) | hq)
    exacts [hq.1.1.1.2, hq.1.1, hq.1.1]
  have hpos : ∀ q ∈ W, m + 1 / 2 ≤ q.1.2 → q.2 ∈ Ny := by
    rintro q ((hq | hq) | hq) ht
    · exact hq.1.2.resolve_left fun h' => absurd (show q.1.2 < m + 1 / 2 from h') (not_lt.2 ht)
    · exact hq.2
    · exact absurd (show q.1.2 < -(m + 1 / 2) from hq.1.2) (by linarith)
  have hneg : ∀ q ∈ W, q.1.2 ≤ -(m + 1 / 2) → q.2 ∈ Nx := by
    rintro q ((hq | hq) | hq) ht
    · exact hq.2.resolve_left fun h' => absurd (show -(m + 1 / 2) < q.1.2 from h') (not_lt.2 ht)
    · exact absurd (show m + 1 / 2 < q.1.2 from hq.1.2) (by linarith)
    · exact hq.2
  have hmid : ∀ q ∈ W, |q.1.2| < m + 1 / 2 → q ∈ Nm := by
    rintro q ((hq | hq) | hq) ht <;> rw [abs_lt] at ht
    · exact hq.1.1.1.1
    · exact absurd (show m + 1 / 2 < q.1.2 from hq.1.2) (by linarith [ht.2])
    · exact absurd (show q.1.2 < -(m + 1 / 2) from hq.1.2) (by linarith [ht.1])
  have hWO : W ⊆ O := by
    rintro q ((hq | hq) | hq)
    · exact hNmO hq.1.1.1.1
    · exact hTyO (hTy q hq.1.1 (by linarith [show m + 1 / 2 < q.1.2 from hq.1.2]) hq.2)
    · exact hTxO (hTx q hq.1.1 (by linarith [show q.1.2 < -(m + 1 / 2) from hq.1.2]) hq.2)
  have hWb : ∀ q ∈ W, Function.Bijective (sliceDeriv F q) := by
    rintro q ((hq | hq) | hq)
    · exact hNmb q hq.1.1.1.1
    · exact hTyb q (hTy q hq.1.1 (by linarith [show m + 1 / 2 < q.1.2 from hq.1.2]) hq.2)
    · exact hTxb q (hTx q hq.1.1 (by linarith [show q.1.2 < -(m + 1 / 2) from hq.1.2]) hq.2)
  have hWi : InjOn G W := by
    intro q hq q' hq' hqq'
    have hp : q.1 = q'.1 := (Prod.ext_iff.1 hqq').1
    rcases le_or_gt (m + 1 / 2) q.1.2 with ht | ht
    · exact hTyi (hTy q (hS q hq) (by linarith) (hpos q hq ht))
        (hTy q' (hS q' hq') (by rw [← hp]; linarith) (hpos q' hq' (hp ▸ ht))) hqq'
    rcases le_or_gt q.1.2 (-(m + 1 / 2)) with ht' | ht'
    · exact hTxi (hTx q (hS q hq) (by linarith) (hneg q hq ht'))
        (hTx q' (hS q' hq') (by rw [← hp]; linarith) (hneg q' hq' (hp ▸ ht'))) hqq'
    · exact hNmi (hmid q hq (abs_lt.2 ⟨ht', ht⟩)) (hmid q' hq' (hp ▸ abs_lt.2 ⟨ht', ht⟩)) hqq'
  obtain ⟨himg, Φ, hΦl, hΦs⟩ := exists_fibreInverse h.contMDiffOn hWo hWO hWi hWb
  set V := G '' W with hV
  have hVo : IsOpen V := himg W subset_rfl hWo
  have hright : ∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2 := by
    rintro r ⟨q, hq, rfl⟩
    show (q.1, Φ (q.1, F q)) ∈ W ∧ F (q.1, Φ (q.1, F q)) = F q
    rw [hΦl q hq]
    exact ⟨hq, rfl⟩
  have hleft : ∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2 := fun q hq =>
    ⟨mem_image_of_mem G hq, hΦl q hq⟩
  -- the ends do not depend on time
  have hVp : ∀ (r : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), r ∈ V → m + 1 < r.1.2 → m + 1 < t →
      ((r.1.1, t), r.2) ∈ V ∧ Φ r = Φ ((r.1.1, t), r.2) := by
    intro r t hr h1 h2
    obtain ⟨hrW, hrF⟩ := hright r hr
    set q' : (ℝ × ℝ) × X := ((r.1.1, t), Φ r)
    have hq' : q' ∈ W := Or.inl (Or.inr ⟨⟨hS (r.1, Φ r) hrW, show m + 1 / 2 < t by linarith⟩,
      hpos (r.1, Φ r) hrW (show m + 1 / 2 ≤ r.1.2 by linarith)⟩)
    have hFq : F q' = r.2 :=
      (h.static_pos _ t (hWO hrW) (show R < r.1.2 by linarith) (by linarith)).2.symm.trans hrF
    obtain ⟨h3, h4⟩ := hleft q' hq'
    rw [hFq] at h3 h4
    exact ⟨h3, h4.symm⟩
  have hVn : ∀ (r : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), r ∈ V → r.1.2 < -(m + 1) → t < -(m + 1) →
      ((r.1.1, t), r.2) ∈ V ∧ Φ r = Φ ((r.1.1, t), r.2) := by
    intro r t hr h1 h2
    obtain ⟨hrW, hrF⟩ := hright r hr
    set q' : (ℝ × ℝ) × X := ((r.1.1, t), Φ r)
    have hq' : q' ∈ W := Or.inr ⟨⟨hS (r.1, Φ r) hrW, show t < -(m + 1 / 2) by linarith⟩,
      hneg (r.1, Φ r) hrW (show r.1.2 ≤ -(m + 1 / 2) by linarith)⟩
    have hFq : F q' = r.2 :=
      (h.static_neg _ t (hWO hrW) (show r.1.2 < -R by linarith) (by linarith)).2.symm.trans hrF
    obtain ⟨h3, h4⟩ := hleft q' hq'
    rw [hFq] at h3 h4
    exact ⟨h3, h4.symm⟩
  have hwW : ∀ p ∈ strip, (p, w p) ∈ W := by
    rintro ⟨s, t⟩ ⟨hs, -⟩
    rcases lt_or_ge (m + 1 / 2) t with ht | ht
    · exact Or.inl (Or.inr ⟨⟨hIcc s hs, ht⟩, hMy t (by linarith) s hs⟩)
    rcases lt_or_ge t (-(m + 1 / 2)) with ht' | ht'
    · exact Or.inr ⟨⟨hIcc s hs, ht'⟩, hMx t (by linarith) s hs⟩
    refine Or.inl (Or.inl ⟨⟨⟨⟨hKNm ⟨(s, t), ⟨hs, by linarith, by linarith⟩, rfl⟩, hIcc s hs⟩,
      ⟨show -(m + 1) < t by linarith, show t < m + 1 by linarith⟩⟩, ?_⟩, ?_⟩)
    · exact (lt_or_ge t (m + 1 / 2)).imp id fun h' => hMy t (by linarith) s hs
    · exact (lt_or_ge (-(m + 1 / 2)) t).imp id fun h' => hMx t (by linarith) s hs
  have hyW : ∀ s ∈ Ioo (-δ₀) (1 + δ₀), ∀ t, m + 1 < t → ((s, t), y) ∈ W := fun s hs t ht =>
    Or.inl (Or.inr ⟨⟨hs, show m + 1 / 2 < t by linarith⟩, hyNy⟩)
  have hxW : ∀ s ∈ Ioo (-δ₀) (1 + δ₀), ∀ t, t < -(m + 1) → ((s, t), x) ∈ W := fun s hs t ht =>
    Or.inr ⟨⟨hs, show t < -(m + 1 / 2) by linarith⟩, hxNx⟩
  -- the points of the tube
  set Good : Set ((ℝ × ℝ) × (Fin d → ℂ)) := {r | r ∈ V ∧
    (r.1.1 = 0 → (Φ r ∈ Tβ ↔ r.2 ∈ realVectors d)) ∧
    (r.1.1 = 1 → (Φ r ∈ Tα ↔ r.2 ∈ realVectors d))} with hGood
  have hgood : ∀ (s t : ℝ) (z : X), ((s, t), z) ∈ W →
      (s = 0 → z ∈ Tβ ∧ (z = w (0, t) ∨ (R < t ∧ z = y) ∨ (t < -R ∧ z = x))) →
      (s = 1 → z ∈ Tα ∧ (z = w (1, t) ∨ (R < t ∧ z = y) ∨ (t < -R ∧ z = x))) →
      ((s, t), F ((s, t), z)) ∈ interior Good := by
    intro s t z hz h0 h1
    have hedge : ∀ (σ : ℝ) (T : Set X), GLUB.IsFlattened (d := d) T → (s = σ → z ∈ T ∧
        ∀ᶠ a : ℝ × X in 𝓝 (t, z), a.2 ∈ T → F ((σ, a.1), a.2) ∈ realVectors d) →
        ∀ᶠ r : (ℝ × ℝ) × (Fin d → ℂ) in 𝓝 ((s, t), F ((s, t), z)),
          r.1.1 = σ → (Φ r ∈ T ↔ r.2 ∈ realVectors d) := by
      intro σ T hflat hT
      by_cases hsσ : s = σ
      · obtain ⟨hzT, hev⟩ := hT hsσ
        subst hsσ
        obtain ⟨c, hc, hzc, hcT⟩ := hflat z hzT
        exact eventually_mem_iff_mem_realVectors hWo hVo (h.contMDiffOn.mono hWO) hΦs hleft hright
          hz hzT hzc (contMDiffOn_of_mem_maximalAtlas hc) (contMDiffOn_symm_of_mem_maximalAtlas hc)
          hcT hev
      · filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
          (isOpen_ne.mem_nhds hsσ)] with r hr hrσ
        exact absurd hrσ hr
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hVo.mem_nhds (hleft _ hz).1,
      hedge 0 Tβ h.flat_zero fun e => ⟨(h0 e).1, h.edge_zero t z (h0 e).2⟩,
      hedge 1 Tα h.flat_one fun e => ⟨(h1 e).1, h.edge_one t z (h1 e).2⟩] with r hr h0' h1'
    exact ⟨hr, h0', h1'⟩
  -- uniformity near an end
  have hendρ : ∀ (z₀ : X) (τ : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, ((s, τ), z₀) ∈ O ∧
      ((s, τ), F ((s, τ), z₀)) ∈ interior Good) →
      ∃ ρ > 0, ∃ U ∈ 𝓝 z₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ U,
        ∀ v ∈ ball (F ((s, τ), z)) ρ, ((s, τ), v) ∈ Good := by
    intro z₀ τ hz₀
    have hcs : ∀ z : X, Continuous fun s : ℝ => ((s, τ), z) := fun z =>
      (Continuous.prodMk_left τ).prodMk continuous_const
    have hcont : ContinuousOn (fun s : ℝ => ((s, τ), F ((s, τ), z₀))) (Icc (0 : ℝ) 1) :=
      (Continuous.prodMk_left τ).continuousOn.prodMk
        (h.contMDiffOn.continuousOn.comp (hcs z₀).continuousOn fun s hs => (hz₀ s hs).1)
    obtain ⟨δ, hδ, hsub⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont).exists_thickening_subset_open isOpen_interior
        (by rintro _ ⟨s, hs, rfl⟩; exact (hz₀ s hs).2)
    have hU : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ Icc (0 : ℝ) 1,
        dist (F ((s, τ), z)) (F ((s, τ), z₀)) < δ / 2 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have h1 : Tendsto (fun a : X × ℝ => ((a.2, τ), a.1)) (𝓝 (z₀, s)) (𝓝 ((s, τ), z₀)) :=
        ((continuous_snd.prodMk continuous_const).prodMk continuous_fst).tendsto _
      have hca := (h.contMDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds (hz₀ s hs).1)).tendsto
      have h2 : Tendsto (fun a : X × ℝ => F ((a.2, τ), a.1)) (𝓝 (z₀, s))
          (𝓝 (F ((s, τ), z₀))) := hca.comp h1
      have h3 : Tendsto (fun a : X × ℝ => F ((a.2, τ), z₀)) (𝓝 (z₀, s))
          (𝓝 (F ((s, τ), z₀))) :=
        hca.comp (((continuous_snd.prodMk continuous_const).prodMk
          continuous_const).tendsto (z₀, s))
      have h4 := h2.dist h3
      rw [dist_self] at h4
      exact h4.eventually (eventually_lt_nhds (half_pos hδ))
    refine ⟨δ / 2, half_pos hδ, _, hU, fun s hs z hz v hv => interior_subset (hsub
      (mem_thickening_iff.2 ⟨_, ⟨s, hs, rfl⟩, ?_⟩))⟩
    rw [Prod.dist_eq, dist_self]
    refine max_lt hδ ((dist_triangle _ (F ((s, τ), z)) _).trans_lt ?_)
    linarith [mem_ball.1 hv, hz s hs]
  obtain ⟨ρy, hρy, Uy, hUy, hgy⟩ := hendρ y (m + 2) fun s hs =>
    ⟨hWO (hyW s (hIcc s hs) _ (by linarith)), hgood s (m + 2) y (hyW s (hIcc s hs) _ (by linarith))
      (fun _ => ⟨h.ends_mem.2.2.2, Or.inr (Or.inl ⟨by linarith, rfl⟩)⟩)
      (fun _ => ⟨h.ends_mem.2.2.1, Or.inr (Or.inl ⟨by linarith, rfl⟩)⟩)⟩
  obtain ⟨ρx, hρx, Ux, hUx, hgx⟩ := hendρ x (-(m + 2)) fun s hs =>
    ⟨hWO (hxW s (hIcc s hs) _ (by linarith)), hgood s (-(m + 2)) x
      (hxW s (hIcc s hs) _ (by linarith))
      (fun _ => ⟨h.ends_mem.2.1, Or.inr (Or.inr ⟨by linarith, rfl⟩)⟩)
      (fun _ => ⟨h.ends_mem.1, Or.inr (Or.inr ⟨by linarith, rfl⟩)⟩)⟩
  obtain ⟨My', hMy'⟩ := eventually_atTop.1 (h.tendsto_pos Uy hUy)
  obtain ⟨Mx', hMx'⟩ := eventually_atBot.1 (h.tendsto_neg Ux hUx)
  obtain ⟨M, hMm, hM1, hM2⟩ : ∃ M, m + 2 ≤ M ∧ My' ≤ M ∧ -Mx' ≤ M :=
    ⟨max (m + 2) (max My' (-Mx')), le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  set L' : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-M) M with hL'
  have hL's : L' ⊆ strip := prod_mono subset_rfl (subset_univ _)
  obtain ⟨ρm, hρm, hsubm⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (f := fun p => (p, F (p, w p))) (s := L')
    (continuousOn_id.prodMk (h.contMDiffOn.continuousOn.comp
      (continuousOn_id.prodMk (h.continuousOn.mono hL's))
      fun p hp => (h.bijective p (hL's hp)).1))).exists_thickening_subset_open
    (isOpen_interior (s := Good)) (by
      rintro _ ⟨⟨s, t⟩, hp, rfl⟩
      exact hgood s t _ (hwW _ (hL's hp))
        (fun e => by subst e; exact ⟨h.mem_zero t, Or.inl rfl⟩)
        (fun e => by subst e; exact ⟨h.mem_one t, Or.inl rfl⟩))
  refine ⟨Φ, V, W, m + 1, min ρm (min ρy ρx), δ₀, by linarith,
    lt_min hρm (lt_min hρy hρx), lt_min hδy hδx, hVo, hWo, hWO, hΦs, fun r hr => ?_, hright,
    hleft, hVp, hVn, hwW, hyW, hxW, ?_⟩
  · refine isInvertible_fibreDeriv h.isOpen h.contMDiffOn
      ((hΦs.contMDiffAt (hVo.mem_nhds hr)).mdifferentiableAt (by simp)) (hWO (hright r hr).1) ?_
    filter_upwards [(Continuous.prodMk_right r.1).continuousAt.preimage_mem_nhds
      (hVo.mem_nhds hr)] with v hv
    exact (hright _ hv).2
  suffices hG' : ∀ p ∈ strip, ∀ v ∈ ball (F (p, w p)) (min ρm (min ρy ρx)), (p, v) ∈ Good from
    fun p hp v hv => hG' p hp v hv
  rintro ⟨s, t⟩ ⟨hs, -⟩ v hv
  rw [mem_ball, lt_min_iff, lt_min_iff] at hv
  have hst : ((s, t), w (s, t)) ∈ O := (h.bijective _ ⟨hs, mem_univ _⟩).1
  rcases lt_or_ge M t with ht | ht
  · obtain ⟨-, hF'⟩ := h.static_pos _ (m + 2) hst (show R < t by linarith) (by linarith)
    obtain ⟨h1, h2, h3⟩ := hgy s hs _ (hMy' t (by linarith) s hs) v (mem_ball.2 (hF' ▸ hv.2.1))
    obtain ⟨h4, h5⟩ := hVp _ t h1 (show m + 1 < m + 2 by linarith) (by linarith)
    exact ⟨h4, fun e => h5 ▸ h2 e, fun e => h5 ▸ h3 e⟩
  rcases lt_or_ge t (-M) with ht' | ht'
  · obtain ⟨-, hF'⟩ := h.static_neg _ (-(m + 2)) hst (show t < -R by linarith) (by linarith)
    obtain ⟨h1, h2, h3⟩ := hgx s hs _ (hMx' t (by linarith) s hs) v (mem_ball.2 (hF' ▸ hv.2.2))
    obtain ⟨h4, h5⟩ := hVn _ t h1 (show -(m + 2) < -(m + 1) by linarith) (by linarith)
    exact ⟨h4, fun e => h5 ▸ h2 e, fun e => h5 ▸ h3 e⟩
  · refine interior_subset (hsubm (mem_thickening_iff.2 ⟨_, ⟨(s, t), ⟨hs, ht', ht⟩, rfl⟩, ?_⟩))
    rw [Prod.dist_eq, dist_self]
    exact max_lt hρm hv.1

/-- The inverse of coordinates along a disc, moved by a section `η` close to `p ↦ F (p, w p)`,
is a chart family.  The radius does not depend on `η`, in particular not on where it becomes
zero. -/
theorem IsCoordinatesAlong.exists_discChart [T2Space X]
    (h : IsCoordinatesAlong Tα Tβ x y F O w R)
    (hy : ∀ s t : ℝ, R < t → ((s, t), y) ∈ O → F ((s, t), y) = 0)
    (hx : ∀ s t : ℝ, t < -R → ((s, t), x) ∈ O → F ((s, t), x) = 0) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (R₁ ρ₁ : ℝ), R ≤ R₁ ∧ 0 < ρ₁ ∧
      (∀ p ∈ strip, Φ (p, F (p, w p)) = w p) ∧
      ∀ (η : ℝ × ℝ → Fin d → ℂ) (R' : ℝ), R₁ ≤ R' → ContDiff ℝ ∞ η →
        (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) →
        (∀ p : ℝ × ℝ, R' ≤ |p.2| → η p = 0) →
        (∀ p ∈ strip, ‖η p - F (p, w p)‖ < ρ₁ / 2) →
        ∃ δ > 0, ∀ δ' ∈ Ioc 0 δ, ∀ ρ ∈ Ioc 0 (ρ₁ / 2), ∃ W ⊆ O,
          TR.IsDiscChart Tα Tβ x y (fun r => Φ (r.1, r.2 + η r.1)) (fun q => F q - η q.1)
            ((Ioo (-δ') (1 + δ') ×ˢ univ) ×ˢ ball 0 ρ) W ρ R' := by
  obtain ⟨Φ, V, W, R₁, ρ₁, δ₀, hR₁, hρ₁, hδ₀, hVo, hWo, hWO, hΦs, hinv, hright, hleft, hVp, hVn,
    hwW, hyW, hxW, htube⟩ := h.exists_inverse
  refine ⟨Φ, R₁, ρ₁, hR₁, hρ₁, fun p hp => (hleft _ (hwW p hp)).2,
    fun η R' hR' hη hreal hzero hclose => ?_⟩
  set T : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun r => (r.1, r.2 + η r.1) with hT
  have hTs : ContDiff ℝ ∞ T :=
    contDiff_fst.prodMk (contDiff_snd.add (hη.comp contDiff_fst))
  have hin : ∀ p ∈ strip, ∀ v : Fin d → ℂ, ‖v‖ ≤ ρ₁ / 2 →
      v + η p ∈ ball (F (p, w p)) ρ₁ := fun p hp v hv => by
    rw [mem_ball, dist_eq_norm, show v + η p - F (p, w p) = v + (η p - F (p, w p)) by abel]
    linarith [norm_add_le v (η p - F (p, w p)), hclose p hp]
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall (0 : Fin d → ℂ) (ρ₁ / 2))).exists_thickening_subset_open
    (hVo.preimage hTs.continuous) (s := (Icc (0 : ℝ) 1 ×ˢ Icc (-(R' + 1)) (R' + 1)) ×ˢ _)
    fun r hr => (htube r.1 ⟨hr.1.1, mem_univ _⟩ _
      (hin r.1 ⟨hr.1.1, mem_univ _⟩ _ (mem_closedBall_zero_iff.1 hr.2))).1
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun δ' hδ' ρ hρ => ?_⟩
  set V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) := (Ioo (-δ') (1 + δ') ×ˢ univ) ×ˢ ball 0 ρ with hV₀
  have hV₀o : IsOpen V₀ := (isOpen_Ioo.prod isOpen_univ).prod isOpen_ball
  have hR'0 : 0 ≤ R' := h.time_nonneg.trans (hR₁.trans hR')
  have hmid : ∀ r ∈ V₀, |r.1.2| ≤ R' + 1 → T r ∈ V := fun r hr ht => by
    refine hsub (mem_thickening_iff.2
      ⟨((max 0 (min 1 r.1.1), r.1.2), r.2), ⟨⟨⟨le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩, abs_le.1 ht⟩,
        mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hr.2).le.trans hρ.2)⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_self]
    refine max_lt (max_lt ?_ hδ) hδ
    have hs := hr.1.1
    have hb : δ' ≤ δ := hδ'.2.trans (min_le_left _ _)
    dsimp only
    rw [Real.dist_eq, abs_lt]
    constructor <;> rcases le_total 1 r.1.1 with h1 | h1 <;>
      rcases le_total 0 r.1.1 with h2 | h2 <;> simp [h1, h2] <;> linarith [hs.1, hs.2]
  have hη0 : ∀ p : ℝ × ℝ, R' < p.2 ∨ p.2 < -R' → η p = 0 := fun p hp =>
    hzero p (hp.elim (fun h' => h'.le.trans (le_abs_self _))
      fun h' => (by linarith : R' ≤ -p.2).trans (neg_le_abs _))
  have hTend : ∀ (r : (ℝ × ℝ) × (Fin d → ℂ)), R' < r.1.2 ∨ r.1.2 < -R' → T r = r := fun r hr =>
    Prod.ext rfl (by simp [hT, hη0 _ hr])
  have hTV : ∀ r ∈ V₀, T r ∈ V := fun r hr => by
    rcases le_or_gt |r.1.2| (R' + 1) with ht | ht
    · exact hmid r hr ht
    rcases lt_abs.1 ht with ht | ht
    · have h1 := hmid ((r.1.1, R' + 1 / 2), r.2) ⟨⟨hr.1.1, mem_univ _⟩, hr.2⟩
        (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [hTend _ (Or.inl (show R' < R' + 1 / 2 by linarith))] at h1
      rw [hTend _ (Or.inl (by linarith))]
      exact (hVp _ r.1.2 h1 (show R₁ < R' + 1 / 2 by linarith) (by linarith)).1
    · have h1 := hmid ((r.1.1, -(R' + 1 / 2)), r.2) ⟨⟨hr.1.1, mem_univ _⟩, hr.2⟩
        (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [hTend _ (Or.inr (show -(R' + 1 / 2) < -R' by linarith))] at h1
      rw [hTend _ (Or.inr (by linarith))]
      exact (hVn _ r.1.2 h1 (show -(R' + 1 / 2) < -R₁ by linarith) (by linarith)).1
  have hηX : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      fun q : (ℝ × ℝ) × X => η q.1 := hη.contMDiff.comp contMDiff_fst
  set W' : Set ((ℝ × ℝ) × X) := W ∩ (fun q => (q.1, F q - η q.1)) ⁻¹' V₀ with hW'
  have hW'o : IsOpen W' := (continuous_fst.continuousOn.prodMk
    ((h.contMDiffOn.continuousOn.mono hWO).sub hηX.continuous.continuousOn)).isOpen_inter_preimage
      hWo hV₀o
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => F q - η q.1) O := h.contMDiffOn.sub hηX.contMDiffOn
  have hl : ∀ r ∈ V₀, (r.1, Φ (T r)) ∈ W' ∧ F (r.1, Φ (T r)) - η r.1 = r.2 := fun r hr => by
    obtain ⟨h1, h2⟩ := hright _ (hTV r hr)
    have h3 : F (r.1, Φ (T r)) - η r.1 = r.2 := by
      rw [show F (r.1, Φ (T r)) = r.2 + η r.1 from h2, add_sub_cancel_right]
    refine ⟨⟨h1, ?_⟩, h3⟩
    show (r.1, F (r.1, Φ (T r)) - η r.1) ∈ V₀
    rw [h3]
    exact hr
  have hΦ's : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun r => Φ (r.1, r.2 + η r.1)) V₀ := hΦs.comp hTs.contMDiff.contMDiffOn hTV
  have hreq : ∀ u v : Fin d → ℂ, u ∈ realVectors d →
      (v + u ∈ realVectors d ↔ v ∈ realVectors d) := fun u v hu =>
    forall_congr' fun k => by simp [hu k]
  refine ⟨W', fun q hq => hWO hq.1,
    { radius_pos := hρ.1
      time_nonneg := hR'0
      isOpen_source := hV₀o
      isOpen_target := hW'o
      subset_source := prod_mono (fun p hp => ⟨⟨by linarith [hp.1.1, hδ'.1],
        by linarith [hp.1.2, hδ'.1]⟩, mem_univ _⟩) subset_rfl
      contMDiffOn := hΦ's
      isInvertible := fun r hr => ?_
      contMDiffOn_inverse := hΨ.mono fun q hq => hWO hq.1
      left_inv := hl
      right_inv := fun q hq => ⟨hq.2, ?_⟩
      static_pos := fun r t hr h1 h2 => ?_
      static_neg := fun r t hr h1 h2 => ?_
      zero_pos := fun p hp h1 => ?_
      zero_neg := fun p hp h1 => ?_
      edge_zero := fun t v hv => ?_
      edge_one := fun t v hv => ?_ }⟩
  · refine isInvertible_fibreDeriv h.isOpen hΨ
      ((hΦ's.contMDiffAt (hV₀o.mem_nhds hr)).mdifferentiableAt (by simp)) (hWO (hl r hr).1.1) ?_
    filter_upwards [(Continuous.prodMk_right r.1).continuousAt.preimage_mem_nhds
      (hV₀o.mem_nhds hr)] with v hv
    exact (hl _ hv).2
  · simpa using (hleft q hq.1).2
  · refine ⟨⟨⟨hr.1.1, mem_univ _⟩, hr.2⟩, ?_⟩
    have h3 := hTV r hr
    rw [hTend r (Or.inl h1)] at h3
    show Φ (T r) = Φ (T ((r.1.1, t), r.2))
    rw [hTend r (Or.inl h1), hTend _ (Or.inl h2)]
    exact (hVp r t h3 (by linarith) (by linarith)).2
  · refine ⟨⟨⟨hr.1.1, mem_univ _⟩, hr.2⟩, ?_⟩
    have h3 := hTV r hr
    rw [hTend r (Or.inr h1)] at h3
    show Φ (T r) = Φ (T ((r.1.1, t), r.2))
    rw [hTend r (Or.inr h1), hTend _ (Or.inr h2)]
    exact (hVn r t h3 (by linarith) (by linarith)).2
  · have hs : p.1 ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [hp.1.1.1, hδ'.2, min_le_right δ δ₀],
      by linarith [hp.1.1.2, hδ'.2, min_le_right δ δ₀]⟩
    have h3 := hyW p.1 hs p.2 (by linarith)
    have h4 := (hleft _ h3).2
    rw [hy p.1 p.2 (by linarith) (hWO h3)] at h4
    show Φ (T (p, 0)) = y
    rw [hTend _ (Or.inl h1)]
    exact h4
  · have hs : p.1 ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [hp.1.1.1, hδ'.2, min_le_right δ δ₀],
      by linarith [hp.1.1.2, hδ'.2, min_le_right δ δ₀]⟩
    have h3 := hxW p.1 hs p.2 (by linarith)
    have h4 := (hleft _ h3).2
    rw [hx p.1 p.2 (by linarith) (hWO h3)] at h4
    show Φ (T (p, 0)) = x
    rw [hTend _ (Or.inr h1)]
    exact h4
  · have hp : ((0 : ℝ), t) ∈ strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
    exact ((htube _ hp _ (hin _ hp v ((mem_ball_zero_iff.1 hv).le.trans hρ.2))).2.1 rfl).trans
      (hreq _ v (hreal t).1)
  · have hp : ((1 : ℝ), t) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
    exact ((htube _ hp _ (hin _ hp v ((mem_ball_zero_iff.1 hv).le.trans hρ.2))).2.2 rfl).trans
      (hreq _ v (hreal t).2)

end FloerAnalysis.GLUA

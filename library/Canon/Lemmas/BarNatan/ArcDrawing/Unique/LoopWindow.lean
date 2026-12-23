/-
The closed strands of a picture of a planar arc diagram.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.BarNatan.Underlying.Parts
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveSmoothing
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Manifold.CutCap

/-!
# Closed strands

A closed strand of a picture of a planar arc diagram is a Jordan curve in the disc, off the holes
and off the other strands. It lies on the boundary of exactly two regions, and near one of its
points the plane has a chart in which the strand is the real axis and the two regions are the half
planes.

## Main results

* `RefinedNotions.ArcPicture.isClosed_strands_sdiff`: a closed strand is open in the strands.
* `RefinedNotions.ArcPicture.isJordanCurve_of_forall_point_notMem`: a closed strand is a Jordan curve.
* `RefinedNotions.ArcPicture.exists_loopWindow`: the two regions and the chart.
-/

open Set Metric BarNatan CylinderCobordism Jordan FurtherNotions ComparisonTheorems.WehrliEmbedded
open scoped Topology

noncomputable section

namespace RefinedNotions

/-- **The two sides of a Jordan curve** `K` in an open set `O`: connected sets `A` and `B` in `O`
off `K`, which together with `K` form a neighbourhood of `K`. In a chart of the plane `K` is the
real axis, and `A` and `B` are the half planes. -/
theorem exists_sides {K O : Set ℂ} (hK : IsJordanCurve K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (v : ℂ ≃ₜ ℂ) (A B W : Set ℂ), IsPreconnected A ∧ IsPreconnected B ∧ A ⊆ O \ K ∧ B ⊆ O \ K ∧
      K ⊆ closure A ∧ K ⊆ closure B ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K ∪ A ∪ B ∧
      (∀ S ⊆ Kᶜ, IsPreconnected S → (S ∩ A).Nonempty → ¬ (S ∩ B).Nonempty) ∧
      ∀ w, ‖w‖ ≤ 2 → (v w ∈ K ↔ w.im = 0) ∧ (0 < w.im → v w ∈ A) ∧ (w.im < 0 → v w ∈ B) := by
  obtain ⟨Ψ, hΨ⟩ := hK.exists_homeomorph_image_eq_sphere
  have hmem : ∀ z, z ∈ K ↔ ‖Ψ z‖ = 1 := fun z => by
    rw [← mem_sphere_zero_iff_norm, ← hΨ, Ψ.injective.mem_set_image]
  obtain ⟨δ, hδ, hδ1, hδO⟩ := exists_annulus_subset (Ψ.isOpenMap O hO) one_pos le_rfl
    (by rw [closedBall_sdiff_ball, ← hΨ]; exact image_mono hKO)
  have hO' : ∀ z, |‖Ψ z‖ - 1| < δ → z ∈ O := fun z hz => by
    have h := abs_lt.1 hz
    obtain ⟨y, hy, hyz⟩ := hδO (a := Ψ z) ⟨mem_closedBall_zero_iff.2 (by linarith), fun h' => by
      linarith [mem_ball_zero_iff.1 h']⟩
    exact Ψ.injective hyz ▸ hy
  have hcon : ∀ a b : ℝ, 0 ≤ a → IsPreconnected (Ψ ⁻¹' {z | a < ‖z‖ ∧ ‖z‖ < b}) := fun a b ha => by
    rw [Homeomorph.isPreconnected_preimage]
    simpa using Manifold.isPreconnected_norm_sub_mem_Ioo (E := ℂ) (by simp) 0 (b := b) ha
  have hcl : ∀ a b : ℝ, a < b → a ≤ 1 → 1 ≤ b → K ⊆ closure (Ψ ⁻¹' {z | a < ‖z‖ ∧ ‖z‖ < b}) := by
    intro a b hab ha hb z hz
    have h1 := (hmem z).1 hz
    have h : Ψ.symm ((1 : ℝ) * Ψ z) ∈ closure (Ψ ⁻¹' {z | a < ‖z‖ ∧ ‖z‖ < b}) :=
      map_mem_closure (f := fun t : ℝ => Ψ.symm (t * Ψ z)) (s := Ioo (max a 0) b) (by fun_prop)
        (by rw [closure_Ioo (max_lt hab (by linarith)).ne]; exact ⟨max_le ha zero_le_one, hb⟩)
        fun t ht => by
          have ht' := max_lt_iff.1 ht.1
          simpa [h1, abs_of_pos ht'.2] using And.intro ht'.1 ht.2
    simpa using h
  obtain ⟨s, hs⟩ : ∃ s : ℂ ≃ₜ ℂ, ∀ w, s w = w + √(1 - w.re ^ 2) * Complex.I := ⟨{
    toFun w := w + √(1 - w.re ^ 2) * Complex.I
    invFun w := w - √(1 - w.re ^ 2) * Complex.I
    left_inv w := by simp
    right_inv w := by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }, fun _ => rfl⟩
  refine ⟨((Homeomorph.mulLeft₀ ((δ / 8 : ℝ) : ℂ) (by simp [hδ.ne'])).trans s).trans Ψ.symm,
    Ψ ⁻¹' {z | 1 < ‖z‖ ∧ ‖z‖ < 1 + δ}, Ψ ⁻¹' {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1},
    Ψ ⁻¹' {z | |‖z‖ - 1| < δ}, hcon _ _ zero_le_one, hcon _ _ (by linarith), ?_, ?_,
    hcl _ _ (by linarith) le_rfl (by linarith), hcl _ _ (by linarith) (by linarith) le_rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => ⟨hO' z (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩),
      fun h => hz.1.ne' ((hmem z).1 h)⟩
  · exact fun z hz => ⟨hO' z (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩),
      fun h => hz.2.ne ((hmem z).1 h)⟩
  · exact (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const).preimage
      Ψ.continuous
  · exact fun z hz => by simpa [(hmem z).1 hz] using hδ
  · intro z hz
    obtain ⟨h1, h2⟩ : -δ < ‖Ψ z‖ - 1 ∧ ‖Ψ z‖ - 1 < δ := abs_lt.1 hz
    rcases lt_trichotomy ‖Ψ z‖ 1 with h | h | h
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl (Or.inl ((hmem z).2 h))
    · exact Or.inl (Or.inr ⟨h, by linarith⟩)
  · rintro S hSK hS ⟨x, hxS, hx⟩ ⟨y, hyS, hy⟩
    obtain ⟨z, hzS, hz⟩ := (hS.image _ Ψ.continuous.norm.continuousOn).ordConnected.out
      (mem_image_of_mem _ hyS) (mem_image_of_mem _ hxS) ⟨hy.2.le, hx.1.le⟩
    exact hSK hzS ((hmem z).2 hz)
  · intro w hw
    have hx := (Complex.abs_re_le_norm w).trans hw
    have hy := (Complex.abs_im_le_norm w).trans hw
    have hx' : (δ / 8 * w.re) ^ 2 ≤ 1 / 16 := by
      have h := mul_le_mul hδ1.le hx (abs_nonneg _) zero_le_one
      have h0 : 0 ≤ δ * |w.re| := by positivity
      rw [← sq_abs, abs_mul, abs_of_pos (by linarith)]
      nlinarith
    have hc := Real.sq_sqrt (x := 1 - (δ / 8 * w.re) ^ 2) (by linarith)
    have hc0 := Real.sqrt_nonneg (1 - (δ / 8 * w.re) ^ 2)
    have hN : ‖s (((δ / 8 : ℝ) : ℂ) * w)‖ ^ 2 = 1 + δ / 8 * w.im *
        (δ / 8 * w.im + 2 * √(1 - (δ / 8 * w.re) ^ 2)) := by
      have hre : (s (((δ / 8 : ℝ) : ℂ) * w)).re = δ / 8 * w.re := by
        rw [hs]
        simp
      have him : (s (((δ / 8 : ℝ) : ℂ) * w)).im = δ / 8 * w.im + √(1 - (δ / 8 * w.re) ^ 2) := by
        rw [hs]
        simp
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      linear_combination hc
    have hv : ‖Ψ ((((Homeomorph.mulLeft₀ ((δ / 8 : ℝ) : ℂ) (by simp [hδ.ne'])).trans s).trans
        Ψ.symm) w)‖ = ‖s (((δ / 8 : ℝ) : ℂ) * w)‖ := by simp
    have hN0 := norm_nonneg (s (((δ / 8 : ℝ) : ℂ) * w))
    have hy' := abs_le.1 hy
    have hc1 : 3 / 4 ≤ √(1 - (δ / 8 * w.re) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hc2 : √(1 - (δ / 8 * w.re) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by linarith [sq_nonneg (δ / 8 * w.re)])
    rw [hmem, mem_preimage, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hv]
    clear hv
    generalize ‖s (((δ / 8 : ℝ) : ℂ) * w)‖ = N at *
    generalize √(1 - (δ / 8 * w.re) ^ 2) = c at *
    have h1 : 0 < δ / 8 * w.im + 2 * c := by nlinarith
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
    · rw [h] at hN
      have : δ / 8 * w.im * (δ / 8 * w.im + 2 * c) = 0 := by linarith
      simpa [h1.ne', hδ.ne'] using this
    · rw [h] at hN
      nlinarith
    · have := mul_pos (mul_pos (by linarith : 0 < δ / 8) h) h1
      nlinarith
    · have := mul_le_mul (mul_le_mul_of_nonneg_left hy'.2 (by linarith : 0 ≤ δ / 8))
        (by nlinarith : δ / 8 * w.im + 2 * c ≤ 9 / 4) h1.le (by linarith)
      nlinarith
    · have := mul_le_mul (mul_le_mul_of_nonneg_left (neg_le.1 hy'.1) (by linarith : 0 ≤ δ / 8))
        (by nlinarith : δ / 8 * w.im + 2 * c ≤ 9 / 4) h1.le (by linarith)
      nlinarith
    · have := mul_pos (mul_pos (by linarith : 0 < δ / 8) (neg_pos.2 h)) h1
      nlinarith

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p) {K : Set ℂ}

include P in
/-- A closed strand lies outside the holes. -/
theorem subset_of_forall_point_notMem (hK : K ∈ pieces P.strands) (h : ∀ x, P.point x ∉ K) :
    K ⊆ P.strands \ ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖) := by
  refine fun z hz => ⟨subset_of_mem_pieces hK hz, fun hz' => ?_⟩
  obtain ⟨i, hi⟩ := P.mem_iUnion_closedBall_iff.1 hz'
  obtain ⟨j, r, hr, hjr⟩ := (P.hole_mem_strands_iff i (w := P.coord i z) (by linarith)).1
    (by rw [hole_coord]; exact subset_of_mem_pieces hK hz)
  rw [hjr, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)] at hi
  obtain rfl := hi.antisymm hr
  refine h (Sum.inr ⟨i, j⟩) ?_
  have : P.point (Sum.inr ⟨i, j⟩) = P.hole i (P.coord i z) := by
    rw [hjr]
    rfl
  rwa [this, hole_coord]

/-- A closed strand is open in the strands. -/
theorem isClosed_strands_sdiff (hK : K ∈ pieces P.strands) (h : ∀ x, P.point x ∉ K) :
    IsClosed (P.strands \ K) := by
  have hsub := P.subset_of_forall_point_notMem hK h
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  by_cases hzS : z ∈ P.strands
  · have hzK : z ∈ K := by_contra fun h => hz ⟨hzS, h⟩
    obtain ⟨U, hU, hzU, hUc, -⟩ := (isCurveWithEnds P.isNeatCurve
      (sdiff_subset.trans P.strands_subset)).exists_isOpen ⟨z, hsub hzK⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    refine Filter.mem_of_superset ((hV.sdiff (isClosed_iUnion_of_finite fun i =>
      isClosed_closedBall)).mem_nhds ⟨hzU, (hsub hzK).2⟩) fun y hy hyK => hyK.2 ?_
    obtain ⟨x, -, rfl⟩ := hK
    rw [connectedComponentIn_eq hzK]
    refine (hUc.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨_, hzU, rfl⟩ ?_ ⟨⟨y, hyK.1, hy.2⟩, hy.1, rfl⟩
    rintro _ ⟨w, -, rfl⟩
    exact w.2.1
  · exact Filter.mem_of_superset (P.isClosed_strands.isOpen_compl.mem_nhds hzS) fun y hy hy' =>
      hy hy'.1

/-- **A closed strand is a Jordan curve** in the open disc. -/
theorem isJordanCurve_of_forall_point_notMem (hK : K ∈ pieces P.strands)
    (h : ∀ x, P.point x ∉ K) : IsJordanCurve K ∧ K ⊆ ball 0 1 := by
  have hsub := P.subset_of_forall_point_notMem hK h
  have hcl := P.isClosed_strands_sdiff hK h
  have hKs := subset_of_mem_pieces hK
  have hn : IsNeatCurve K := fun z hz => by
    obtain ⟨U, g, hU, hzU, hg, hv, hUg⟩ := P.isNeatCurve z (hsub hz)
    refine ⟨U \ (P.strands \ K), g, hU.sdiff hcl, ⟨hzU, fun h => h.2 hz⟩, hg,
      fun q hq => hv q hq.1, ?_⟩
    ext q
    constructor
    · rintro ⟨hq, hqU⟩
      exact ⟨hqU, (hUg.le ⟨hsub hq, hqU.1⟩).2⟩
    · rintro ⟨hqU, hq⟩
      exact ⟨by_contra fun h => hqU.2 ⟨(hUg.ge ⟨hqU.1, hq⟩).1.1, h⟩, hqU⟩
  obtain ⟨z, hz, hzK⟩ := id hK
  have hc : IsConnected K := hzK ▸ isConnected_connectedComponentIn_iff.2 hz
  refine (isArc_or_isJordanCurve_of_mem_pieces (P.isCompact_strands.of_isClosed_subset
    (isClosed_of_mem_pieces P.isClosed_strands hK) hKs) hn (hKs.trans P.strands_subset)
    ⟨z, hzK ▸ mem_connectedComponentIn hz, hc.isPreconnected.connectedComponentIn
      (hzK ▸ mem_connectedComponentIn hz)⟩).resolve_left ?_
  rintro ⟨a, b, -, hab⟩
  have ha : a ∈ K ∩ sphere 0 1 := hab.ge (mem_insert a _)
  obtain ⟨j, rfl⟩ := P.strands_inter_sphere.le ⟨hKs ha.1, ha.2⟩
  exact h (Sum.inl j) ha.1

/-- **The two regions along a closed strand** `K`. In a chart of the plane near a point of `K` the
strand is the real axis, and the two regions are the half planes. -/
theorem exists_loopWindow {n : ℕ} {C : Fin n → Set ℂ} (hC : C.Injective)
    (hCr : range C = connectedComponentIn P.field '' P.field)
    (hK : K ∈ connectedComponentIn P.strands '' P.strands) (h : ∀ x, P.point x ∉ K) {O : Set ℂ}
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (v : ℂ ≃ₜ ℂ) (a b : Fin n), a ≠ b ∧ (∀ r, K ⊆ closure (C r) ↔ r = a ∨ r = b) ∧
      ∀ w, ‖w‖ ≤ 2 → v w ∈ O ∧ (v w ∈ K ↔ w.im = 0) ∧ (0 < w.im → v w ∈ C a) ∧
        (w.im < 0 → v w ∈ C b) := by
  obtain ⟨hJ, hK1⟩ := P.isJordanCurve_of_forall_point_notMem hK h
  have hsub := P.subset_of_forall_point_notMem hK h
  have hcl := P.isClosed_strands_sdiff hK h
  obtain ⟨v, A, B, W, hA, hB, hAO, hBO, hKA, hKB, hW, hKW, hWAB, hAB, hv⟩ := exists_sides hJ
    (((hO.inter isOpen_ball).sdiff hcl).sdiff (isClosed_iUnion_of_finite fun i =>
      isClosed_closedBall (x := P.center i) (ε := 2 * ‖P.axis i‖)))
    fun z hz => ⟨⟨⟨hKO hz, hK1 hz⟩, fun h => h.2 hz⟩, (hsub hz).2⟩
  -- the two sides lie in the field, and the regions are off `K`
  have hfield : ∀ z ∈ A ∪ B, z ∈ P.field := fun z hz => by
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩ := hz.elim (@hAO z) (@hBO z)
    refine ⟨ball_subset_closedBall h1, fun h5 => h5.elim (fun h5 => h2 ⟨h5, h4⟩) fun h5 => h3 ?_⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h5
    exact mem_iUnion.2 ⟨i, (P.hole_mem_closedBall i).2 (mem_ball_zero_iff.1 hw).le⟩
  have hreg : ∀ r, IsPreconnected (C r) ∧ C r ⊆ P.field := fun r => by
    obtain ⟨x, -, hx⟩ := hCr.le (mem_range_self r)
    exact hx ▸ ⟨isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _⟩
  have hregK : ∀ r, C r ⊆ Kᶜ := fun r z hz hzK => ((hreg r).2 hz).2 (Or.inl (hsub hzK).1)
  have hex : ∀ S ⊆ P.field, IsPreconnected S → S.Nonempty → ∃ r, S ⊆ C r := by
    rintro S hS hSc ⟨x, hx⟩
    obtain ⟨r, hr⟩ := hCr.ge (mem_image_of_mem _ (hS hx))
    exact ⟨r, hr ▸ hSc.subset_connectedComponentIn hx hS⟩
  have hiA : v Complex.I ∈ A := (hv Complex.I (by simp)).2.1 (by simp)
  have hiB : v (-Complex.I) ∈ B := (hv (-Complex.I) (by simp)).2.2 (by simp)
  obtain ⟨a, ha⟩ := hex A (fun z hz => hfield z (Or.inl hz)) hA ⟨_, hiA⟩
  obtain ⟨b, hb⟩ := hex B (fun z hz => hfield z (Or.inr hz)) hB ⟨_, hiB⟩
  have huniq : ∀ r s x, x ∈ C r → x ∈ C s → r = s := fun r s x hr hs =>
    hC (Underlying.eq_of_mem_pieces (hCr.le (mem_range_self r)) (hCr.le (mem_range_self s)) hr hs)
  refine ⟨v, a, b, ?_, fun r => ⟨fun h => ?_, ?_⟩, fun w hw => ⟨?_, (hv w hw).1,
    fun h => ha ((hv w hw).2.1 h), fun h => hb ((hv w hw).2.2 h)⟩⟩
  · rintro rfl
    exact hAB _ (hregK a) (hreg a).1 ⟨_, ha hiA, hiA⟩ ⟨_, hb hiB, hiB⟩
  · obtain ⟨z, hz⟩ : K.Nonempty := ⟨v 0, (hv 0 (by simp)).1.2 (by simp)⟩
    obtain ⟨y, hyW, hyr⟩ := mem_closure_iff.1 (h hz) W hW (hKW hz)
    rcases hWAB hyW with (hy | hy) | hy
    · exact (hregK r hyr hy).elim
    · exact Or.inl (huniq _ _ y hyr (ha hy))
    · exact Or.inr (huniq _ _ y hyr (hb hy))
  · rintro (rfl | rfl)
    · exact hKA.trans (closure_mono ha)
    · exact hKB.trans (closure_mono hb)
  · rcases lt_trichotomy w.im 0 with h | h | h
    · exact (hBO ((hv w hw).2.2 h)).1.1.1.1
    · exact hKO ((hv w hw).1.2 h)
    · exact (hAO ((hv w hw).2.1 h)).1.1.1.1

end ArcPicture

end RefinedNotions

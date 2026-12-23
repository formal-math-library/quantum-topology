/-
The trivial arc goes to zero under the plus lift.
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcSpan
import Canon.Lemmas.Skein.MullerShift
import Canon.Lemmas.Skein.MullerShift.ArcZero
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Lemmas.Skein.Wall.Ambient

/-!
# A contractible arc goes to zero in the stated skein algebra

Let `T'` be a tangle of the marked surface `(S, P)` with isolated marked points and with a
trivial arc, whose disc has its bottom over the marked point `x₀`.  The ends of the arc and the
bottom fill a vertical segment over `x₀` which the other components do not meet, so a half-disc
at `x₀` and a change of heights give a box around the segment which they do not meet either.  An
interior diffeotopy which fixes the other components draws the middle line of the arc into the
box, and after thinning the whole band follows.  Both states of the plus lift of the arc are
`+`, so its class is zero.

## Main statements

* `Skein.exists_thinning_mapsTo`: thin a band into an open set which contains its middle line and
  its ends.
* `Skein.MullerSkein.mk_plusLift_eq_zero_of_isContractibleArcUnion`: the class is zero.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- A band whose middle line and whose two ends lie in an open set can be thinned into it, with
full width at the ends. -/
theorem exists_thinning_mapsTo {M : Type*} [TopologicalSpace M] {g : ℝ × ℝ → M}
    (hg : ContinuousOn g bandRect) {U : Set M} (hU : IsOpen U)
    (hmid : ∀ t ∈ Icc (0 : ℝ) 1, g (t, 0) ∈ U)
    (hends : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, g (t, s) ∈ U) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, ρ t ∈ Ioc (0 : ℝ) 1) ∧ ρ 0 = 1 ∧ ρ 1 = 1 ∧
      ∀ p ∈ bandRect, g (thinMap ρ p) ∈ U := by
  obtain ⟨O, hO, hOg⟩ := (continuousOn_iff'.1 hg) U hU
  have hmem : ∀ p ∈ bandRect, p ∈ O → g p ∈ U := fun p hp hpO =>
    (hOg.symm ▸ (⟨hpO, hp⟩ : p ∈ O ∩ bandRect) : p ∈ g ⁻¹' U ∩ bandRect).1
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ O := by
    rintro ⟨t, s⟩ (⟨ht, rfl⟩ | ⟨ht, hs⟩)
    · have h : (t, (0 : ℝ)) ∈ g ⁻¹' U ∩ bandRect := ⟨hmid t ht, ht, by norm_num, by norm_num⟩
      rw [hOg] at h
      exact h.1
    · have hp : (t, s) ∈ bandRect := by
        rcases ht with rfl | rfl
        · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
        · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
      have h : (t, s) ∈ g ⁻¹' U ∩ bandRect := ⟨hends t ht s hs, hp⟩
      rw [hOg] at h
      exact h.1
  obtain ⟨ε, hε, hεO⟩ := IsCompact.exists_thickening_subset_open
    ((isCompact_Icc.prod isCompact_singleton).union ((toFinite _).isCompact.prod isCompact_Icc))
    hO hsub
  set d := ε / 2 with hd
  have hd0 : 0 < d := by positivity
  set r := min d 1 with hr
  have hr0 : 0 < r := lt_min hd0 one_pos
  let ρ : ℝ → ℝ := fun t =>
    1 - (1 - r) * (Real.smoothTransition (t / d) * Real.smoothTransition ((1 - t) / d))
  have hχ : ∀ t, 0 ≤ Real.smoothTransition (t / d) * Real.smoothTransition ((1 - t) / d) ∧
      Real.smoothTransition (t / d) * Real.smoothTransition ((1 - t) / d) ≤ 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hρ : ∀ t, ρ t ∈ Ioc (0 : ℝ) 1 := fun t => by
    have h1 : r ≤ 1 := min_le_right _ _
    have := hχ t
    constructor <;> simp only [ρ] <;> nlinarith
  refine ⟨ρ, contDiff_const.sub (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const d)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const d)))),
    hρ, by simp [ρ, Real.smoothTransition.zero], by simp [ρ, Real.smoothTransition.zero],
    fun p hp => hmem _ (thinMap_mem_bandRect hρ hp) (hεO ?_)⟩
  obtain ⟨t, s⟩ := p
  obtain ⟨ht, hs⟩ := hp
  have hle : |ρ t * s| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hρ t).1]
    exact mul_le_one₀ (hρ t).2 (abs_nonneg _) (abs_le.2 hs)
  rw [Metric.mem_thickening_iff]
  by_cases h0 : t < d
  · refine ⟨(0, ρ t * s), Or.inr ⟨Or.inl rfl, abs_le.1 hle⟩, ?_⟩
    simp [thinMap, Prod.dist_eq, abs_of_nonneg ht.1, hε]
    linarith
  by_cases h1 : 1 - d < t
  · refine ⟨(1, ρ t * s), Or.inr ⟨Or.inr rfl, abs_le.1 hle⟩, ?_⟩
    simp [thinMap, Prod.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.2), hε]
    linarith
  refine ⟨(t, 0), Or.inl ⟨ht, rfl⟩, ?_⟩
  have hone : ρ t = r := by
    simp only [ρ, Real.smoothTransition.one_of_one_le ((one_le_div₀ hd0).2 (not_lt.1 h0)),
      Real.smoothTransition.one_of_one_le ((one_le_div₀ hd0).2 (show d ≤ 1 - t by linarith))]
    ring
  have hrs : |r * s| ≤ d := by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le (abs_le.2 hs)).trans (min_le_left _ _)
  simp only [thinMap, hone, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
  exact max_lt hε (lt_of_le_of_lt hrs (by linarith))

/-- A change of heights with values near a given interval whose values at `-1/4` and `5/4`
are outside the interval. -/
theorem exists_isHeightChange_range_subset {lo hi η : ℝ} (hlh : lo ≤ hi) (hη : 0 < η) :
    ∃ f : ℝ → ℝ, IsHeightChange f ∧ range f ⊆ Icc (lo - η) (hi + η) ∧
      f (-1 / 4) < lo ∧ hi < f (5 / 4) := by
  set m := (lo + hi) / 2 with hm
  set L := (hi - lo) / 2 + η / 2 with hL
  have hL0 : 0 < L := by linarith
  set ε := 3 * η / (2 * L) with hεdef
  have hε : 0 < ε := by positivity
  have hw : 0 < L / 3 := by positivity
  let A : ℝ → ℝ := fun h => m + L * (4 / 3) * (h - 1 / 2)
  refine ⟨fun h => scaledCompress m (L / 3) ε (A h), ⟨?_, fun h => ?_⟩, ?_, ?_, ?_⟩
  · exact (contDiff_scaledCompress _ _ _).comp
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  · have h1 : HasDerivAt A (L * (4 / 3) * 1) h :=
      (((hasDerivAt_id h).sub_const (1 / 2)).const_mul (L * (4 / 3))).const_add m
    show 0 < deriv (scaledCompress m (L / 3) ε ∘ A) h
    have h2 := ((contDiff_scaledCompress m (L / 3) ε).differentiable (by simp) (A h)).hasDerivAt
    rw [(h2.comp h h1).deriv]
    rw [mul_one]
    exact mul_pos (deriv_scaledCompress_pos hw hε _) (by positivity)
  · rintro _ ⟨h, rfl⟩
    have h1 := abs_lt.1 (abs_scaledCompress_sub_lt (m := m) hw hε (A h))
    have h2 : (3 + ε) * (L / 3) = L + η / 2 := by
      rw [hεdef]
      field_simp
    constructor <;> simp only <;> linarith [h1.1, h1.2]
  · have h : A (-1 / 4) = m - L := by simp only [A]; ring
    simp only [h]
    rw [scaledCompress_of_abs_le hw hε (by
      rw [show m - L - m = -L by ring, abs_neg, abs_of_pos hL0]; linarith)]
    linarith
  · have h : A (5 / 4) = m + L := by simp only [A]; ring
    simp only [h]
    rw [scaledCompress_of_abs_le hw hε (by
      rw [add_sub_cancel_left, abs_of_pos hL0]; linarith)]
    linarith

namespace MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [SecondCountableTopology S]

/-- **A contractible arc goes to zero.**  The plus lift of the union of a tangle with a trivial
arc has class zero, when the components of the set of marked points are points and marked points
of one boundary component of `V` are equal. -/
theorem mk_plusLift_eq_zero_of_isContractibleArcUnion (o : Manifold.Orientation (𝓡∂ 2) S)
    {V : TopologicalSpace.Opens S} {P : Set S}
    (hV : ∀ x : S, (𝓡∂ 2).IsInteriorPoint x → x ∈ V) (hPV : P ⊆ V)
    (hPb : P ⊆ (𝓡∂ 2).boundary S)
    (hP : ∀ x ∈ P, connectedComponentIn P x = {x})
    (hcomp : ∀ x y : V, (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        connectedComponentIn P (x : S) = connectedComponentIn P (y : S))
    (R : Type*) [CommRing R] (r : Rˣ) (T T' : StatedTangle (𝓡∂ 2) P Unit)
    (U' : StatedSurfaceTangle (𝓡∂ 2) V) (h : T.IsContractibleArcUnion T')
    (hU' : T'.IsPlusLift V U') :
    StatedSkein.mk (o.restrictOpens V) R r U' = 0 := by
  classical
  obtain ⟨n, m, c, a, σ, j, D, hc, hT', hT, hD, htop, hside, hDinj, hdisj⟩ := h
  set X := bandSystemSet c a \ a j '' bandRect with hXdef
  have hdisjX : Disjoint (D '' (Icc 0 1 ×ˢ Icc 0 1)) X := by rwa [hT] at hdisj
  have hXc : IsClosed X := by
    obtain ⟨n₀, m₀, c₀, a₀, σ₀, h₀, hB₀, -⟩ := T.2
    rw [← show T.1.1 = X from congrArg Prod.fst hT, hB₀]
    exact h₀.1.isCompact.isClosed
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (t, s) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set x₀ := (a j (0, 0)).1 with hx₀def
  have hx₀P : x₀ ∈ P := (hc.2.1 j 0 (Or.inl rfl) 0 h0I).1
  have hD0 : ContinuousOn (fun t => D (t, 0)) (Icc (0 : ℝ) 1) :=
    hD.comp (by fun_prop) fun t ht => ⟨ht, h00⟩
  have hbot : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, 0)).1 = x₀ := by
    intro t ht
    have hz : (D (0, 0)).1 = x₀ := by rw [(hside 0 h00).1]
    have hsub := (isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn hD0)
      ).subset_connectedComponentIn (x := x₀) ⟨0, h00, hz⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        exact (htop u hu).2)
    rw [hP x₀ hx₀P] at hsub
    exact hsub ⟨t, ht, rfl⟩
  have hvert : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = x₀ := by
    intro t ht s hs
    rw [(hc.2.1 j t ht s hs).2]
    rcases ht with rfl | rfl
    · rfl
    · rw [← (hside 0 h00).2, hbot 1 h11]
  have hne : (a j (0, 0)).2 ≠ (a j (1, 0)).2 := by
    intro e
    have h2 := (hc.1.2.2.2.1 j j _ (hmem 0 (Or.inl rfl) 0 h0I) _ (hmem 1 (Or.inr rfl) 0 h0I)
      (Prod.ext (by rw [hvert 1 (Or.inr rfl) 0 h0I]) e)).2
    exact zero_ne_one (congrArg Prod.fst h2)
  let H : ℝ → ℝ → ℝ := fun t s => (a j (t, s)).2
  have hHc : ∀ t ∈ ({0, 1} : Set ℝ), ContinuousOn (H t) (Icc (-1 : ℝ) 1) := fun t ht =>
    continuous_snd.comp_continuousOn ((hc.1.2.1 j).continuousOn.comp (by fun_prop)
      fun s hs => hmem t ht s hs)
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Icc (H t (-1)) (H t 1),
      (x₀, u) ∈ a j '' bandRect := by
    intro t ht u hu
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by norm_num) (hHc t ht) hu
    exact ⟨(t, s), hmem t ht s hs, Prod.ext (hvert t ht s hs) he⟩
  have hmid : ∀ u ∈ uIcc (H 0 0) (H 1 0), (x₀, u) ∈ D '' (Icc 0 1 ×ˢ Icc 0 1) := by
    intro u hu
    have hcont : ContinuousOn (fun t => (D (t, 0)).2) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuous_snd.comp_continuousOn hD0
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc hcont (show u ∈ uIcc (D (0, 0)).2 (D (1, 0)).2
      by rw [(hside 0 h00).1, (hside 0 h00).2]; exact hu)
    rw [uIcc_of_le zero_le_one] at ht
    exact ⟨(t, 0), ⟨ht, h00⟩, Prod.ext (hbot t ht) he⟩
  set lo := min (H 0 (-1)) (H 1 (-1))
  set hi := max (H 0 1) (H 1 1)
  have hm : ∀ t ∈ ({0, 1} : Set ℝ), H t (-1) < H t 0 ∧ H t 0 < H t 1 := fun t ht =>
    ⟨hc.2.2.1 j t ht ⟨le_rfl, by norm_num⟩ h0I (by norm_num),
      hc.2.2.1 j t ht h0I ⟨by norm_num, le_rfl⟩ one_pos⟩
  obtain ⟨hm00, hm01⟩ := hm 0 (Or.inl rfl)
  obtain ⟨hm10, hm11⟩ := hm 1 (Or.inr rfl)
  have hlh : lo ≤ hi :=
    (min_le_left _ _).trans ((hm00.trans hm01).le.trans (le_max_left _ _))
  have hseg : ∀ u ∈ Icc lo hi, (x₀, u) ∉ X := by
    intro u hu hX
    by_cases hin : u ∈ uIcc (H 0 0) (H 1 0)
    · exact disjoint_left.1 hdisjX (hmid u hin) hX
    have hEnd : ∃ t ∈ ({0, 1} : Set ℝ), u ∈ Icc (H t (-1)) (H t 1) := by
      rw [mem_uIcc, not_or, not_and_or, not_and_or] at hin
      simp only [not_le] at hin
      obtain ⟨hu1, hu2⟩ := hu
      rw [min_le_iff] at hu1
      rw [le_max_iff] at hu2
      by_cases h5 : u ∈ Icc (H 0 (-1)) (H 0 1)
      · exact ⟨0, Or.inl rfl, h5⟩
      · refine ⟨1, Or.inr rfl, ?_, ?_⟩ <;> rw [mem_Icc, not_and_or, not_le, not_le] at h5
        · rcases hu1 with h1 | h1 <;> rcases h5 with h5 | h5 <;>
            rcases hin.1 with h2 | h2 <;> rcases hin.2 with h3 | h3 <;> linarith
        · rcases hu2 with h1 | h1 <;> rcases h5 with h5 | h5 <;>
            rcases hin.1 with h2 | h2 <;> rcases hin.2 with h3 | h3 <;> linarith
    obtain ⟨t, ht, htu⟩ := hEnd
    exact hX.2 (hend t ht u htu)
  obtain ⟨W₀, W₁, hW₀, hW₁, hxW, hIW, hWX⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hXc.isOpen_compl (show ({x₀} : Set S) ×ˢ Icc lo hi ⊆ Xᶜ by
      rintro ⟨y, u⟩ ⟨rfl, hu⟩
      exact hseg u hu)
  obtain ⟨η₀, hη₀, hη₀W⟩ := Metric.isOpen_iff.1 hW₁ lo (hIW ⟨le_rfl, hlh⟩)
  obtain ⟨η₁, hη₁, hη₁W⟩ := Metric.isOpen_iff.1 hW₁ hi (hIW ⟨hlh, le_rfl⟩)
  set η := min η₀ η₁ / 2 with hηdef
  have hη : 0 < η := by positivity
  have hwide : Icc (lo - η) (hi + η) ⊆ W₁ := by
    intro u hu
    have e0 := min_le_left η₀ η₁
    have e1 := min_le_right η₀ η₁
    by_cases h1 : u < lo
    · exact hη₀W (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1])
    by_cases h2 : hi < u
    · exact hη₁W (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
    exact hIW ⟨not_lt.1 h1, not_lt.1 h2⟩
  let y₀ : V := ⟨x₀, hPV hx₀P⟩
  have hy₀ : y₀ ∈ (𝓡∂ 2).boundary V := by
    rw [ModelWithCorners.boundary_open]
    exact hPb hx₀P
  obtain ⟨ψ, hψ, hψ0, hψW, hψo⟩ := exists_isOrientedHalfDisc_subset (o.restrictOpens V) hy₀
    ((hW₀.preimage continuous_subtype_val).mem_nhds (hxW rfl) :
      (Subtype.val : V → S) ⁻¹' W₀ ∈ 𝓝 y₀)
  obtain ⟨f, hf, hfr, hflo, hfhi⟩ := exists_isHeightChange_range_subset hlh hη
  let Q : Set S := Subtype.val '' (ψ '' {x : EuclideanHalfSpace 2 | ∀ k, |x.val k| < 2})
  set U : Set (S × ℝ) := Q ×ˢ Ioo (f (-1 / 4)) (f (5 / 4)) with hUdef
  have hUo : IsOpen U := (V.2.isOpenMap_subtype_val _ hψo).prod isOpen_Ioo
  have hUseg : ∀ u ∈ Icc lo hi, (x₀, u) ∈ U := fun u hu => by
    refine ⟨⟨y₀, ⟨0, fun k => ?_, hψ0⟩, rfl⟩, hflo.trans_le hu.1, hu.2.trans_lt hfhi⟩
    rw [show (0 : EuclideanHalfSpace 2).val k = 0 from rfl, abs_zero]
    exact two_pos
  have hsub : uIcc (H 0 0) (H 1 0) ⊆ Icc lo hi := uIcc_subset_Icc
    ⟨(min_le_left _ _).trans hm00.le, hm01.le.trans (le_max_left _ _)⟩
    ⟨(min_le_right _ _).trans hm10.le, hm11.le.trans (le_max_right _ _)⟩
  have hbX : Disjoint (a j '' bandRect) X := disjoint_left.2 fun x hx hX => hX.2 hx
  obtain ⟨Φ, hΦ, hΦX, hΦU⟩ := exists_isInteriorDiffeotopy_core_mem o (hc.1.2.1 j) (hc.1.2.2.1 j)
    (fun p hp q hq e => (hc.1.2.2.2.1 j j p hp q hq e).2) (hc.1.2.2.2.2.1 j) hvert hne hD
    (fun t ht => ⟨(htop t ht).1, hbot t ht⟩) hside hDinj hXc hdisjX hbX hUo
    (fun u hu => hUseg u (hsub hu))
  have h1u : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := h11
  obtain ⟨ρ, hρ, hρ01, hρ0, hρ1, hρU⟩ := exists_thinning_mapsTo (g := fun p => Φ 1 (a j p))
    ((hΦ.contMDiff_apply 1).continuous.comp_continuousOn (hc.1.2.1 j).continuousOn) hUo hΦU
    (fun t ht s hs => by
      show Φ 1 (a j (t, s)) ∈ U
      rw [hΦ.apply_end hc.1 h1u j ht hs, show a j (t, s) = (x₀, H t s) from
        Prod.ext (hvert t ht s hs) rfl]
      refine hUseg _ ?_
      have hl : H t (-1) ≤ H t s := (hc.2.2.1 j t ht).monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1
      have hh : H t s ≤ H t 1 := (hc.2.2.1 j t ht).monotoneOn hs ⟨by norm_num, le_rfl⟩ hs.2
      rcases ht with rfl | rfl
      · exact ⟨(min_le_left _ _).trans hl, hh.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans hl, hh.trans (le_max_right _ _)⟩)
  let ρa : Fin m → ℝ → ℝ := fun k => if k = j then ρ else fun _ => 1
  let ρc : Fin n → ℝ → ℝ := fun _ _ => 1
  have hρa : ∀ k, ContDiff ℝ ∞ (ρa k) := fun k => by
    simp only [ρa]; split_ifs
    exacts [hρ, contDiff_const]
  have hρa01 : ∀ k t, ρa k t ∈ Ioc (0 : ℝ) 1 := fun k t => by
    simp only [ρa]; split_ifs
    exacts [hρ01 t, ⟨one_pos, le_rfl⟩]
  have hρa0 : ∀ k, ρa k 0 = 1 := fun k => by
    simp only [ρa]; split_ifs
    exacts [hρ0, rfl]
  have hρa1 : ∀ k, ρa k 1 = 1 := fun k => by
    simp only [ρa]; split_ifs
    exacts [hρ1, rfl]
  let c₂ : Fin n → ℝ × ℝ → S × ℝ := fun i => Φ 1 ∘ c i ∘ thinMap (ρc i)
  let a₂ : Fin m → ℝ × ℝ → S × ℝ := fun k => Φ 1 ∘ a k ∘ thinMap (ρa k)
  have hc₂ : IsTangleParam (𝓡∂ 2) P c₂ a₂ :=
    (hc.thin (ρc := ρc) (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ => ⟨one_pos, le_rfl⟩) hρa hρa01 hρa0 hρa1).comp_diffeotopy hΦ h1u
  let T₂ : StatedTangle (𝓡∂ 2) P Unit :=
    ⟨(bandSystemSet c₂ a₂, bandEnds a₂ σ), n, m, c₂, a₂, σ, hc₂, rfl, rfl⟩
  have hiso : T'.IsotopicB T₂ :=
    StatedTangle.isotopicB_thin_comp_diffeotopy hc σ (ρc := ρc) (fun _ => contDiff_const)
      (fun _ _ => rfl) (fun _ _ => ⟨one_pos, le_rfl⟩) hρa hρa01 hρa0 hρa1 hΦ hT' rfl
  obtain ⟨c₃, a₃, hl, hlc, hla⟩ := hc₂.exists_lift_opens hV hPV
  have h₃ := hl.of_preimage_val hPV hPb hcomp
  let U₂ : StatedSurfaceTangle (𝓡∂ 2) V :=
    ⟨(bandSystemSet c₃ a₃, bandEnds a₃ fun _ _ => (1 : ℤˣ)), n, m, c₃, a₃,
      fun _ _ => (1 : ℤˣ), h₃, rfl, rfl⟩
  have hU₂ : T₂.IsPlusLift V U₂ := by
    refine ⟨(image_bandSystemSet_of_eqOn hlc hla).symm, ?_, bandEnds_const_one_neg a₃⟩
    show bandEnds a₂ σ () = Prod.map Subtype.val id '' bandEnds a₃ (fun _ _ => 1) 1
    rw [bandEnds_const_one a₃ σ, image_bandEnds_of_eqOn hla]
  rw [StatedSkein.mk_eq_of_isotopic (o := o.restrictOpens V) (R := R) (r := r)
    (hU'.isotopic hV hPV hPb hcomp hiso hU₂)]
  have hother : ∀ q ∈ bandSystemSet c₃ a₃ \ a₃ j '' bandRect, ((q.1 : S), q.2) ∈ X := by
    rintro q ⟨hq | hq, hqj⟩
    · obtain ⟨i, s, t, ht, rfl⟩ := hq
      rw [hlc i s t ht]
      have hx : c i (s, t) ∈ X := ⟨Or.inl ⟨i, s, t, ht, rfl⟩, fun ⟨p, hp, he⟩ =>
        disjoint_left.1 hc.1.2.2.2.2.2 ⟨i, s, t, ht, rfl⟩ (mem_iUnion.2 ⟨j, p, hp, he⟩)⟩
      show Φ 1 (c i (s, 1 * t)) ∈ X
      rwa [one_mul, hΦX 1 _ hx]
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hq
      rw [hla k p hp]
      have hk : k ≠ j := fun e => hqj (e ▸ ⟨p, hp, rfl⟩)
      have hx : a k p ∈ X := ⟨Or.inr (mem_iUnion.2 ⟨k, p, hp, rfl⟩), fun ⟨p', hp', he⟩ =>
        hk (hc.1.2.2.2.1 j k p' hp' p hp he).1.symm⟩
      show Φ 1 (a k (p.1, ρa k p.1 * p.2)) ∈ X
      simp only [ρa, if_neg hk, one_mul]
      rwa [hΦX 1 _ hx]
  refine StatedSkein.mk_eq_zero_of_plus_arc_in_halfBox (o.restrictOpens V) R r U₂ h₃ rfl j
    (fun _ => rfl) hψ hf ?_ ?_ ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨x, u⟩, -, rfl⟩ hq
    exact hWX (show ((ψ x : S), f u) ∈ W₀ ×ˢ W₁ from ⟨hψW ⟨x, rfl⟩, hwide (hfr ⟨u, rfl⟩)⟩)
      (hother _ hq)
  · intro q hq hqb hqc hqI
    rw [hψ0] at hqc
    obtain ⟨k, t, ht, s, hs, he⟩ := hl.exists_end_of_mem_boundary hq.1
      (TangleStack.mem_boundary_prod_real_iff.2 hqb)
    have hqP : (q.1 : S) ∈ P := by
      rw [← he]
      exact (hl.2.1 k t ht s hs).1
    have hsame := hcomp q.1 y₀ hqP hx₀P hqc
    rw [hP _ hx₀P, hP _ hqP, singleton_eq_singleton_iff] at hsame
    refine hWX (show (x₀, q.2) ∈ W₀ ×ˢ W₁ from ⟨hxW rfl, hwide ⟨?_, ?_⟩⟩)
      (hsame ▸ hother q hq)
    · exact (hfr ⟨_, rfl⟩).1.trans hqI.1
    · exact hqI.2.trans (hfr ⟨_, rfl⟩).2
  · rintro _ ⟨p, hp, rfl⟩
    have hpU : a₂ j p ∈ U := by
      show Φ 1 (a j (p.1, ρa j p.1 * p.2)) ∈ U
      simp only [ρa, if_pos rfl]
      exact hρU p hp
    rw [← hla j p hp] at hpU
    obtain ⟨⟨_, ⟨x, hx, rfl⟩, he⟩, hu⟩ := hpU
    obtain ⟨h, hh, he'⟩ := intermediate_value_Ioo (by norm_num) hf.1.continuous.continuousOn hu
    refine ⟨(x, h), ⟨fun k => (hx k).le, ?_⟩, Prod.ext (Subtype.ext he) he'⟩
    rw [abs_le]
    constructor <;> linarith [hh.1, hh.2]

end MullerSkein

end Skein

end

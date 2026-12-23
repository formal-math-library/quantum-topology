/-
Schemes of discs of the standing cylinder.
-/
import Canon.Geometry.SkeinCount.Witnesses.FamilyScheme
import Canon.Lemmas.SkeinCount.Cylinder.Families

/-!
# The birth of two discs

## Main result

* `SkeinsOnBranes.Cylinder.isAdequate_birth`: two discs born at one moment, with opposite weights,
  are an adequate scheme.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

open PerturbationScheme

/-- Away from the birth the time is a local homeomorphism, and everywhere there are weighted
arcs. -/
theorem isWeightedArc_birth {g : ℝ → ℝ} (hg : Continuous g) (q : birth.scheme.over g)
    (h : g q.1.1 = 0 → ∃ (T : Set ℝ) (k : ℝ), IsOpen T ∧ q.1.1 ∈ T ∧ k ≠ 0 ∧
      ∀ t ∈ T, k * g t = t - q.1.1) :
    birth.scheme.IsWeightedArc (birth.weight sign) g q ∧
      (g q.1.1 ≠ 0 → IsLocalHomeomorphOn (fun q : birth.scheme.over g => q.1.1) {q}) := by
  have hpt := birth.isOpenEmbedding_point
  obtain ⟨⟨t₀, c⟩, hc⟩ := q
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, x ^ 2 = g t₀ ∧ birth.point x = c := hc
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : g t₀ = 0 := by simpa using hx.symm
    obtain ⟨T, k, hT, ht₀, hk, hg⟩ := h h0
    refine ⟨.of_fold (S := birth.scheme) (c := fun x : ℝ => birth.point x) (W := 1) hpt hT ht₀ rfl
      hk (fun t ht x => point_mem_birth.trans ?_) fun t ht x _ => ⟨fun hx => ?_, fun hx => ?_⟩,
      fun h => absurd h0 h⟩
    · have := hg t ht
      show _ ↔ t = t₀ + k * x ^ 2
      refine ⟨fun h => by rw [h, this]; ring, fun h => mul_left_cancel₀ hk ?_⟩
      rw [this, h]
      ring
    · exact (birth.weight_point sign _ x).trans (if_pos hx)
    · exact (birth.weight_point sign _ x).trans (if_neg hx.le.not_gt)
  · obtain ⟨e, he, hex⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * x := by
      rcases lt_or_gt_of_ne hx0 with h | h
      exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
    have hpos : 0 < g t₀ := hx ▸ (sq_pos_of_ne_zero hx0)
    have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have hT : IsOpen {t | 0 < g t} := isOpen_lt continuous_const hg
    have hO : IsOpen (birth.point '' {x : ℝ | 0 < e * x}) :=
      hpt.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
    have ha : ContinuousOn (fun t => birth.point (e * √(g t) : ℝ)) {t | 0 < g t} :=
      (hpt.continuous.comp (by fun_prop : Continuous fun t => e * √(g t))).continuousOn
    have hqa : birth.point x = birth.point (e * √(g t₀) : ℝ) := by
      have h2 : √(g t₀) = e * x := by
        rw [← hx, ← Real.sqrt_sq hex.le]
        congr 1
        linear_combination -(x ^ 2) * he2
      rw [h2, ← mul_assoc, he2, one_mul]
    refine ⟨.of_section (S := birth.scheme) (W := sign 0 x) hT ha hO
      (fun t ht => section_birth he ht) hpos hqa fun t ht _ => ?_,
      fun _ => isLocalHomeomorphOn_of_section (m := fun t => birth.scheme.moduli (g t)) hT ha hO
        (fun t ht => section_birth he ht) hpos hqa⟩
    refine (birth.weight_point sign _ _).trans ?_
    have := Real.sqrt_pos.2 (show 0 < g t from ht)
    rcases he with rfl | rfl
    · simp [sign, this, show 0 < x by linarith]
    · simp [sign, not_lt.2 this.le, not_lt.2 (show x ≤ 0 by linarith)]

/-- The path from one regular parameter to another is generic. -/
theorem isGenericPath_birth {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    birth.scheme.IsGenericPath (birth.weight sign) (affinePath a b) := by
  have hpt := birth.isOpenEmbedding_point
  let g := (affinePath a b).extend
  have hg : Continuous g := (affinePath a b).continuous_extend
  have hcrit : ∀ q ∈ birth.scheme.criticalPoints g, g q.1.1 = 0 := fun q hq => by
    by_contra h
    exact hq.2 ((isWeightedArc_birth hg q fun h' => absurd h' h).2 h)
  refine .of_isEmbedded (S := birth.scheme)
    (fun q => isEmbedded_discs (image_subset_range _ _ q.2)) ?_
    (fun q => (isWeightedArc_birth hg q fun h => ?_).1) ?_ ?_
  · refine isCompactByType_of_const
      (fun q hq => topologicalType_discs (image_subset_range _ _ hq)) ?_
    have hK : IsCompact {q : unitInterval × ℝ | q.2 ^ 2 = affinePath a b q.1} := by
      refine (isCompact_univ.prod (isCompact_Icc (a := -(1 + |a| + |b - a|))
        (b := 1 + |a| + |b - a|))).of_isClosed_subset (isClosed_eq (by fun_prop)
          ((affinePath a b).continuous.comp continuous_fst)) ?_
      rintro ⟨t, x⟩ hx
      refine ⟨trivial, abs_le.1 (abs_le_of_sq_le_sq ?_ (by positivity))⟩
      have h1 : x ^ 2 = a + t * (b - a) := hx
      have h2 : t * (b - a) ≤ |b - a| := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (abs_nonneg _) t.2.2)
      nlinarith [le_abs_self a, abs_nonneg a, abs_nonneg (b - a),
        mul_nonneg (abs_nonneg a) (abs_nonneg (b - a))]
    convert hK.image (f := fun q : unitInterval × ℝ => (q.1, birth.point q.2))
      (continuous_fst.prodMk (hpt.continuous.comp continuous_snd)) using 1
    refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨(x : ℝ), hx, h⟩
      exact ⟨(q.1, x), hx, Prod.ext rfl h⟩
    · rintro ⟨⟨t, x⟩, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  · obtain ⟨h1, hab, h2⟩ := eq_of_affinePath_eq_zero ha hb h
    refine ⟨Ioo 0 1, 1 / (b - a), isOpen_Ioo, h1, one_div_ne_zero hab, fun t ht => ?_⟩
    rw [h2, show g t = a + t * (b - a) from affinePath_extend ⟨ht.1.le, ht.2.le⟩]
    field_simp
    ring
  · have h0 : ∀ q ∈ birth.scheme.criticalPoints g, q.1.2 = birth.point (0 : ℝ) := by
      intro q hq
      obtain ⟨x, hx, h⟩ : ∃ x : ℝ, x ^ 2 = g q.1.1 ∧ birth.point x = q.1.2 := q.2
      rw [hcrit q hq] at hx
      rw [← h, pow_eq_zero_iff two_ne_zero |>.1 hx]
    exact fun q hq q' hq' h => Subtype.ext (Prod.ext h ((h0 q hq).trans (h0 q' hq').symm))
  · refine (finite_singleton (-a / (b - a))).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (eq_of_affinePath_eq_zero ha hb (hcrit q hq)).2.2

/-- **A birth is adequate**: two discs which are born at the parameter zero, with opposite
weights. -/
theorem isAdequate_birth : birth.scheme.IsAdequate ({0}ᶜ : Set ℝ) (birth.weight sign) := by
  refine ⟨fun (l : ℝ) c hc => coherence_discs l c hc,
    fun l _ => ?_, fun l _ => (finite_moduli_birth l).isDiscrete,
    fun l _ c hc => isEmbedded_discs (image_subset_range _ _ hc),
    fun a b γ hγ => ⟨isCoveringMap_birth γ.continuous hγ, isLocallyConstant_birth hγ⟩,
    fun a ha b hb => ⟨affinePath a b, isGenericPath_birth ha hb⟩⟩
  exact isCompactByType_of_const
    (fun c hc => topologicalType_discs (image_subset_range _ _ hc))
    (finite_moduli_birth l).isCompact

/-- **With equal weights a birth is not adequate**: the arc through it runs backwards in time on one
side. -/
theorem not_isAdequate_birth {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P) {W : ℤ}
    (hW : W ≠ 0) : ¬ birth.scheme.IsAdequate P fun _ _ => W := by
  intro h
  obtain ⟨γ, hγ⟩ := h.exists_path _ ha _ hb
  let g : ℝ → ℝ := γ.extend
  have hg : Continuous g := γ.continuous_extend
  have e0 : g 0 = -1 := γ.extend_zero
  have e1 : g 1 = 1 := γ.extend_one
  obtain ⟨t₀, ht₀, h0, hpos⟩ := exists_last_zero hg (by rw [e0]; norm_num) (by rw [e1]; norm_num)
  let q : birth.scheme.over g := ⟨(t₀, birth.point (0 : ℝ)), point_mem_birth.2 (by simp [h0])⟩
  obtain ⟨U, hU, hqU, hinj⟩ := (hγ.isWeightedArc q
    (isEmbedded_discs (image_subset_range _ _ q.2)).1.1).exists_injOn hW fun _ _ => rfl
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨t, ht, h1, h2⟩ := exists_pair_mem (p := fun x : ℝ => birth.point x)
    birth.isOpenEmbedding_point.continuous hg h0
    (by filter_upwards [Ioc_mem_nhdsGT ht₀.2] with t ht using hpos t ht) (hO.mem_nhds hqU)
  rw [zero_add] at h1 h2
  let q₁ : birth.scheme.over g :=
    ⟨(t, birth.point (√(g t) : ℝ)), point_mem_birth.2 (Real.sq_sqrt ht.le)⟩
  let q₂ : birth.scheme.over g :=
    ⟨(t, birth.point (-√(g t) : ℝ)), point_mem_birth.2 ((neg_sq _).trans (Real.sq_sqrt ht.le))⟩
  have h : q₁ = q₂ := hinj h1 h2 rfl
  have h' : √(g t) = -√(g t) := birth.point_injective (congrArg (fun q => q.1.2) h)
  linarith [Real.sqrt_pos.2 ht]

end SkeinsOnBranes.Cylinder

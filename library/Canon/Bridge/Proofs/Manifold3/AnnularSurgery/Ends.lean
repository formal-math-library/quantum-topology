/-
The ends of a band and the level sets of the factors of a cut.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Band
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutFunction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.HeightShift

/-!
# The ends of a band

A band of a level annulus can be made so narrow that near each of its two ends it stays in a given
neighbourhood of that end. The sublevels of the two factors of a cut function below a value
strictly between zero and one are a part of the collar below a height and a part of the slab.

## Main results

* `Canon.exists_annulusBand_ends`
* `Canon.CutFrame.exists_collarFactor_iff`, `Canon.CutFrame.slabFactor_lt_iff`
-/

noncomputable section

open Set Filter Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon

namespace compressionProfile

/-- Below a value of the unit interval the profile lies exactly under the height of the value. -/
theorem lt_iff_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} :
    compressionProfile t < s ↔ |t| < compressionHeight s := by
  rcases hs.2.eq_or_lt with rfl | h
  · rw [compressionHeight.apply_one]
    exact ⟨fun h => lt_of_not_ge fun h' => h.ne (eq_one h'), lt_one⟩
  · exact (lt_iff ⟨hs.1, h⟩ t).1

/-- The profile takes a value of the unit interval at its height and, if the value is one, beyond
three quarters. -/
theorem eq_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} :
    compressionProfile t = s ↔ |t| = compressionHeight s ∨ s = 1 ∧ 3 / 4 ≤ |t| := by
  rcases hs.2.eq_or_lt with rfl | h
  · rw [compressionHeight.apply_one]
    refine ⟨fun h => .inr ⟨rfl, le_of_not_gt fun h' => (lt_one h').ne h⟩, ?_⟩
    rintro (h | ⟨-, h⟩)
    · exact eq_one h.ge
    · exact eq_one h
  · rw [eq_comm, (lt_iff ⟨hs.1, h⟩ t).2]
    exact ⟨.inl, fun h' => h'.resolve_right fun h' => h.ne h'.1⟩

end compressionProfile

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **A band that keeps to its ends.** The band of a level annulus can be chosen with a cut-off
height below a given bound such that, where the annulus is below that height, the point of the
band and its foot are in the given neighbourhood of the same end. -/
theorem exists_annulusBand_ends [T2Space M] [SigmaCompactSpace M] {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M) {G H : M → ℝ}
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O)
    {φ : Circle × I → M} (hφ : Continuous φ) (hinj : Injective φ)
    (hrange : range φ = {x | x ∈ O ∧ G x = 0 ∧ 0 ≤ H x})
    (hdG : ∀ x ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (hpair : ∀ x ∈ range φ, H x = 0 → x ∈ pairDomain O G H)
    (hend : ∀ a, H (φ a) = 0 → a.2 = 0 ∨ a.2 = 1) {U₀ U₁ : Set M} (hU₀ : IsOpen U₀)
    (hU₁ : IsOpen U₁) (h₀ : ∀ u, φ (u, 0) ∈ U₀) (h₁ : ∀ u, φ (u, 1) ∈ U₁) {b : ℝ} (hb : 0 < b) :
    ∃ (ε δ : ℝ) (X : Set M) (d : Circle × I × Ioo (-1 : ℝ) 1 → M), 0 < ε ∧ 0 < δ ∧ δ < b ∧
      IsOpen X ∧ X ⊆ O ∧ (∀ y ∈ X, y ∈ pairDomain O G H ∨ δ < H y) ∧
      (∀ y ∈ X, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      IsEmbedding d ∧ range d = {y | y ∈ X ∧ |G y| < ε ∧ 0 ≤ H y} ∧
      (∀ p, G (d p) = ε * (p.2.2 : ℝ) ∧ min (H (d p)) δ = min (H (φ (p.1, p.2.1))) δ) ∧
      (∀ a : Circle × I, d (a.1, a.2, ⟨0, by norm_num⟩) = φ a) ∧
      ∀ p, H (φ (p.1, p.2.1)) ≤ δ →
        φ (p.1, p.2.1) ∈ U₀ ∧ d p ∈ U₀ ∧ p.2.1 ≠ 1 ∨
          φ (p.1, p.2.1) ∈ U₁ ∧ d p ∈ U₁ ∧ p.2.1 ≠ 0 := by
  obtain ⟨ε₀, δ₀, X, d₀, hε₀, hδ₀, hX, hXO, hXA, hXd, hd, hdr, hdv, hd0⟩ :=
    exists_annulusBand hO hOi hG hH hφ hinj hrange hdG hpair
  set V₀ : Set (Circle × I) := φ ⁻¹' U₀ ∩ {a | a.2 ≠ 1}
  set V₁ : Set (Circle × I) := φ ⁻¹' U₁ ∩ {a | a.2 ≠ 0}
  have hV₀ : IsOpen V₀ := (hU₀.preimage hφ).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hV₁ : IsOpen V₁ := (hU₁.preimage hφ).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hHc : Continuous fun a => H (φ a) :=
    hH.continuousOn.comp_continuous hφ fun a => (hrange.le ⟨a, rfl⟩).1
  obtain ⟨b', hb', hle⟩ := (hV₀.union hV₁).isClosed_compl.isCompact.exists_forall_le'
    (f := fun a => H (φ a)) hHc.continuousOn (a := 0) fun a ha => by
      refine (hrange.le ⟨a, rfl⟩).2.2.lt_of_ne fun h => ha ?_
      obtain ⟨u, s⟩ := a
      rcases hend _ h.symm with h' | h' <;> simp only at h' <;> subst h'
      · exact .inl ⟨h₀ u, zero_ne_one⟩
      · exact .inr ⟨h₁ u, one_ne_zero⟩
  set δ := min δ₀ (min b b') / 2 with hδe
  have hm0 : 0 < min δ₀ (min b b') := lt_min hδ₀ (lt_min hb hb')
  have hm1 := min_le_left δ₀ (min b b')
  have hm2 := (min_le_right δ₀ (min b b')).trans (min_le_left b b')
  have hm3 := (min_le_right δ₀ (min b b')).trans (min_le_right b b')
  have hδ : 0 < δ := half_pos hm0
  obtain ⟨K₀, K₁, hK₀, hK₁, hKV₀, hKV₁, hK⟩ :=
    (isClosed_le hHc (continuous_const (y := δ))).isCompact.binary_compact_cover hV₀ hV₁
      fun a ha => by
        by_contra h
        have h' : H (φ a) ≤ δ := ha
        linarith [hle a h]
  let k : (Circle × I) × Ioo (-1 : ℝ) 1 → M := fun q => d₀ (q.1.1, q.1.2, q.2)
  have hk : Continuous k := hd.continuous.comp (by fun_prop)
  let z : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have htube : ∀ (U : Set M), IsOpen U → ∀ K : Set (Circle × I), IsCompact K → K ⊆ φ ⁻¹' U →
      ∃ μ > 0, ∀ a ∈ K, ∀ t : Ioo (-1 : ℝ) 1, |(t : ℝ)| < μ → k (a, t) ∈ U := by
    intro U hU K hKc hKU
    obtain ⟨V, J, -, hJ, hKV, hzJ, hVJ⟩ := generalized_tube_lemma hKc (isCompact_singleton (x := z))
      (hU.preimage hk) (by
        rintro ⟨a, t⟩ ⟨ha, rfl : t = z⟩
        show d₀ (a.1, a.2, z) ∈ U
        rw [hd0]
        exact hKU ha)
    obtain ⟨μ, hμ, hμJ⟩ := Metric.isOpen_iff.1 hJ z (hzJ rfl)
    refine ⟨μ, hμ, fun a ha t ht => hVJ ⟨hKV ha, hμJ ?_⟩⟩
    rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
  obtain ⟨μ₀, hμ₀, hin₀⟩ := htube U₀ hU₀ K₀ hK₀ fun a ha => (hKV₀ ha).1
  obtain ⟨μ₁, hμ₁, hin₁⟩ := htube U₁ hU₁ K₁ hK₁ fun a ha => (hKV₁ ha).1
  set μ := min 1 (min μ₀ μ₁)
  have hμ : 0 < μ := lt_min one_pos (lt_min hμ₀ hμ₁)
  have hμlt : ∀ t : Ioo (-1 : ℝ) 1, |μ * (t : ℝ)| < μ := fun t => by
    rw [abs_mul, abs_of_pos hμ]
    exact mul_lt_of_lt_one_right hμ (abs_lt.2 t.2)
  let sc : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨μ * t, abs_lt.1 ((hμlt t).trans_le (min_le_left _ _))⟩
  have hsc : IsEmbedding sc := IsEmbedding.subtypeVal.of_comp_iff.1
    ((Homeomorph.mulLeft₀ μ hμ.ne').isEmbedding.comp IsEmbedding.subtypeVal)
  refine ⟨ε₀ * μ, δ, X, fun p => d₀ (p.1, p.2.1, sc p.2.2), mul_pos hε₀ hμ, hδ,
    by linarith, hX, hXO, fun y hy => (hXA y hy).imp_right fun h => by linarith, hXd,
    hd.comp (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap hsc)), ?_, fun p => ?_, fun a => ?_,
    fun p hp => ?_⟩
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨h1, -, h3⟩ := hdr.le ⟨(p.1, p.2.1, sc p.2.2), rfl⟩
      refine ⟨h1, ?_, h3⟩
      show |G (d₀ _)| < ε₀ * μ
      rw [(hdv _).1, abs_mul, abs_of_pos hε₀]
      exact mul_lt_mul_of_pos_left (hμlt _) hε₀
    · rintro ⟨hy, hGy, hHy⟩
      obtain ⟨⟨u, s, t⟩, rfl⟩ := hdr.ge ⟨hy, hGy.trans_le
        (mul_le_of_le_one_right hε₀.le (min_le_left _ _)), hHy⟩
      rw [(hdv _).1, abs_mul, abs_of_pos hε₀, mul_lt_mul_iff_of_pos_left hε₀] at hGy
      refine ⟨(u, s, ⟨t / μ, abs_lt.1 (by rwa [abs_div, abs_of_pos hμ, div_lt_one hμ])⟩),
        congrArg d₀ (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))⟩
      exact mul_div_cancel₀ _ hμ.ne'
  · obtain ⟨h1, h2⟩ := hdv (p.1, p.2.1, sc p.2.2)
    refine ⟨h1.trans (mul_assoc _ _ _).symm, ?_⟩
    have h : δ ≤ δ₀ := by linarith
    calc min (H (d₀ (p.1, p.2.1, sc p.2.2))) δ
        = min (min (H (d₀ (p.1, p.2.1, sc p.2.2))) δ₀) δ := by rw [min_assoc, min_eq_right h]
      _ = min (min (H (φ (p.1, p.2.1))) δ₀) δ := congrArg (min · δ) h2
      _ = min (H (φ (p.1, p.2.1))) δ := by rw [min_assoc, min_eq_right h]
  · show d₀ (a.1, a.2, sc z) = φ a
    rw [show sc z = z from Subtype.ext (mul_zero μ)]
    exact hd0 a
  · have hlt := hμlt p.2.2
    rcases hK.le (show (p.1, p.2.1) ∈ {a | H (φ a) ≤ δ} from hp) with h | h
    · exact .inl ⟨(hKV₀ h).1, hin₀ _ h _
        (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))), (hKV₀ h).2⟩
    · exact .inr ⟨(hKV₁ h).1, hin₁ _ h _
        (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))), (hKV₁ h).2⟩

namespace CutFrame

variable {S : Set M} (D : CutFrame S)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The collar factor is one above the depth. -/
theorem collarFactor_eq_one {x : M} (hx : x ∉ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}) :
    D.collarFactor x = 1 := by
  by_cases h : x ∈ range D.collar
  · obtain ⟨q, rfl⟩ := h
    rw [D.collarFactor_collar]
    exact collarProfile_eq_one D.depth_pos (le_of_not_ge fun hq => hx ⟨q, hq, rfl⟩)
  · exact if_neg h

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The slab factor is one beyond the levels of modulus three halves. -/
theorem slabFactor_eq_one {x : M} (hx : x ∉ D.slab '' {q | |(q.2 : ℝ)| ≤ 3 / 2}) :
    D.slabFactor x = 1 := by
  by_cases h : x ∈ range D.slab
  · obtain ⟨q, rfl⟩ := h
    rw [D.slabFactor_slab]
    exact slabProfile_eq_one (le_of_not_ge fun hq => hx ⟨q, hq, rfl⟩)
  · exact if_neg h

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Below a value between zero and one the collar factor is the collar below a height, and it
takes the value at that height. -/
theorem exists_collarFactor_iff {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ d ∈ Ioo 0 D.depth, (∀ x, D.collarFactor x < c ↔ x ∈ D.collar '' {q | (q.2 : ℝ) < d}) ∧
      ∀ x, D.collarFactor x = c ↔ x ∈ D.collar '' {q | (q.2 : ℝ) = d} := by
  have hT := D.depth_pos
  obtain ⟨d, hd, hdc⟩ : ∃ d ∈ Icc (D.depth / 2) D.depth, collarProfile D.depth d = c :=
    intermediate_value_Icc (by linarith) (contDiff_collarProfile _).continuous.continuousOn
      (by rw [collarProfile_eq_zero hT le_rfl, collarProfile_eq_one hT le_rfl]
          exact ⟨hc.1.le, hc.2.le⟩)
  have hdT : d < D.depth := hd.2.lt_of_ne fun h =>
    hc.2.ne (by rw [← hdc, h, collarProfile_eq_one hT le_rfl])
  have hI : ∀ s ∈ Icc (D.depth / 2) D.depth, 2 * s / D.depth - 1 ∈ Icc (0 : ℝ) 1 := fun s hs => by
    constructor
    · rw [sub_nonneg, one_le_div hT]
      linarith [hs.1]
    · rw [sub_le_iff_le_add, div_le_iff₀ hT]
      linarith [hs.2]
  have hlt : ∀ t, collarProfile D.depth t < c ↔ t < d := fun t => by
    refine ⟨fun h => lt_of_not_ge fun h' => h.not_ge (hdc ▸ Real.smoothTransition.monotone
      (sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hT.le) 1)), fun h => ?_⟩
    rcases le_or_gt t (D.depth / 2) with h' | h'
    · rw [collarProfile_eq_zero hT h']
      exact hc.1
    rw [← hdc]
    exact smoothTransition_strictMonoOn (hI t ⟨h'.le, h.le.trans hd.2⟩) (hI d hd)
      (sub_lt_sub_right (div_lt_div_of_pos_right (by linarith) hT) 1)
  have heq : ∀ t, collarProfile D.depth t = c ↔ t = d := fun t => by
    refine ⟨fun h => ?_, fun h => h ▸ hdc⟩
    rcases lt_trichotomy t d with h' | h' | h'
    · exact absurd h ((hlt t).2 h').ne
    · exact h'
    · exfalso
      have h1 : collarProfile D.depth t < 1 := h ▸ hc.2
      have ht : t < D.depth := lt_of_not_ge fun h2 => h1.ne (collarProfile_eq_one hT h2)
      exact (smoothTransition_strictMonoOn (hI d hd) (hI t ⟨hd.1.trans h'.le, ht.le⟩)
        (sub_lt_sub_right
        (div_lt_div_of_pos_right (by linarith) hT) 1)).ne (hdc.trans h.symm)
  refine ⟨d, ⟨by linarith [hd.1], hdT⟩, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ range D.collar
    · obtain ⟨q, rfl⟩ := hx
      rw [D.collarFactor_collar, hlt, D.isCollar.isOpenEmbedding.injective.mem_set_image]
      rfl
    · rw [show D.collarFactor x = 1 from if_neg hx]
      exact iff_of_false hc.2.not_gt fun h => hx (image_subset_range _ _ h)
  · by_cases hx : x ∈ range D.collar
    · obtain ⟨q, rfl⟩ := hx
      rw [D.collarFactor_collar, heq, D.isCollar.isOpenEmbedding.injective.mem_set_image]
      rfl
    · rw [show D.collarFactor x = 1 from if_neg hx]
      exact iff_of_false hc.2.ne' fun h => hx (image_subset_range _ _ h)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- In the slab the slab factor is below its value at a level exactly nearer the surface. -/
theorem slabFactor_lt_iff {r : ℝ} (hr : slabProfile r < 1) {x : M} (hx : x ∈ range D.slab) :
    D.slabFactor x < slabProfile r ↔ |D.level x| < |r| := by
  obtain ⟨q, rfl⟩ := hx
  rw [D.slabFactor_slab, D.level_slab]
  have h1 : r ^ 2 / 2 < 1 := lt_of_not_ge fun h => hr.ne (Real.smoothTransition.one_of_one_le h)
  constructor
  · intro h
    by_contra! h'
    exact h.not_ge (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sq_le_sq.2 h') (by norm_num)))
  · intro h
    have h2 : (q.2 : ℝ) ^ 2 < r ^ 2 := sq_lt_sq.2 h
    exact smoothTransition_strictMonoOn ⟨by positivity, by linarith⟩ ⟨by positivity, h1.le⟩
      (by linarith)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- In the slab the slab factor takes its value at a level only at the levels of that modulus. -/
theorem slabFactor_eq_iff {r : ℝ} (hr : slabProfile r < 1) {x : M} (hx : x ∈ range D.slab) :
    D.slabFactor x = slabProfile r ↔ |D.level x| = |r| := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ¬ |D.level x| < |r| := fun h' => ((D.slabFactor_lt_iff hr hx).2 h').ne h
    refine le_antisymm (le_of_not_gt fun h' => ?_) (not_lt.1 h1)
    obtain ⟨q, rfl⟩ := hx
    rw [D.level_slab] at h'
    rw [D.slabFactor_slab] at h
    have hq : (q.2 : ℝ) ^ 2 / 2 < 1 := lt_of_not_ge fun h2 =>
      hr.ne (h.symm.trans (Real.smoothTransition.one_of_one_le h2))
    have h2 : r ^ 2 < (q.2 : ℝ) ^ 2 := sq_lt_sq.2 h'
    exact (smoothTransition_strictMonoOn ⟨by positivity, by linarith⟩ ⟨by positivity, hq.le⟩
      (show r ^ 2 / 2 < (q.2 : ℝ) ^ 2 / 2 by linarith)).ne h.symm
  · obtain ⟨q, rfl⟩ := hx
    rw [D.slabFactor_slab]
    rw [D.level_slab] at h
    show Real.smoothTransition ((q.2 : ℝ) ^ 2 / 2) = Real.smoothTransition (r ^ 2 / 2)
    rw [← sq_abs (q.2 : ℝ), h, sq_abs]

end CutFrame

end Canon

end

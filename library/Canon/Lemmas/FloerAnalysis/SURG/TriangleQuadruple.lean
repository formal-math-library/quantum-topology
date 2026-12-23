/-
The quadruple of the surgery triangle.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.SURG.TriangleSameIndex
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# The quadruple of the surgery triangle

For small `ε` the lower circles, the cores with the meridian, the middle family and the third
family form a quadruple with one basepoint: every two families are transverse and no point lies
on three.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.IsSmall`: the position of the thin families that is used.
* `FloerAnalysis.Surgery.TriangleFrame.quadruple`: the quadruple.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_isSmall`: small `ε` exist.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery

/-- A curve family that a family of circles meets once in windows that hold all crossings crosses
it. -/
theorem crosses_of_meetsOnce {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (h : ∀ k θ, a k (Circle.exp θ) ∈ circleSet c →
      ∃ lo hi, ∃ s ∈ Icc lo hi, Circle.exp s = Circle.exp θ ∧ MeetsOnce (a k) c lo hi) :
    Crosses a c := by
  intro k j u v huv
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨lo, hi, s, hs, he, θ', -, -, huniq, j', v', hv', htr⟩ :=
    h k θ (mem_iUnion.2 ⟨j, v, huv.symm⟩)
  have hsθ : s = θ' := huniq s hs (by rw [he, huv]; exact mem_iUnion.2 ⟨j, v, rfl⟩)
  subst hsθ
  rw [he] at hv' htr
  have hj : j' = j := by
    by_contra hne
    exact disjoint_left.1 (hc.disjoint hne) ⟨v', rfl⟩ ⟨v, huv.symm.trans hv'.symm⟩
  subst hj
  rwa [hc.injective j' (hv'.trans huv)] at htr

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The width `ε` is small for the far data `Q`, `K`, the windows from `lo` to `hi` and charts
`ch`: these are far data of the coarse picture with the basepoint among the far points, the
families are thin, in each window they are met on the circles with the index of the coarse circle
of the crossing, and at the phases of their common points the thin graphs are off the lower
circles. -/
structure IsSmall (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
    (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1) : Prop where
  /-- The data are far data. -/
  isFarData : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q
  /-- The basepoint is far. -/
  base_mem : F.base ∈ Q
  /-- The width is less than one half. -/
  lt_half : ε < 1 / 2
  /-- The width is at most that of the cross. -/
  le_radius : ε ≤ F.radius
  /-- The families are thin. -/
  isThin : F.IsThin K circ lo hi hε hε'
  /-- In a window the families are met on the circles with the index of its coarse circle. -/
  same_index : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem, ∀ θ ∈ Icc (lo p) (hi p), ∀ j,
    p ∈ range (F.meridianSystem j) ∪ range (F.coreLongitude j) →
    (F.lower (circ p) (Circle.exp θ) ∈ circleSet (F.middleSystem hε hε') →
      F.lower (circ p) (Circle.exp θ) ∈ range (F.middleSystem hε hε' j)) ∧
    (F.lower (circ p) (Circle.exp θ) ∈ circleSet (F.longitudeSystem ε) →
      F.lower (circ p) (Circle.exp θ) ∈ range (F.longitudeSystem ε j))
  /-- The graphs are off the lower circles where they meet. -/
  phases : ∀ i s, Real.cos s = 0 → F.band i (s, ε * Real.sin s) ∉ circleSet F.lower

variable [RiemannSurface S] [CompactSpace S]

/-- **Small widths exist**, with given finitely many points among the far ones. -/
theorem exists_isSmall {E : Set S} (hE : E.Finite) (hbase : F.base ∈ E)
    (hEoff : E ⊆ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) :
    ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      E ⊆ Q ∧ HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q ∧
        ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
          F.IsSmall Q K circ lo hi ch q hε hε' := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨Q, K, circ, lo, hi, ch, q, hEQ, hfar⟩ := F.exists_coarseFarData hE hEoff
  obtain ⟨ε₁, hε₁, hε₁r, hε₁4, hthin⟩ := exists_isThin hfar
  obtain ⟨ε₂, hε₂, hsame⟩ := exists_same_index hfar
  have hac : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, F.band i (Real.pi / 2, ε) ∉ circleSet F.lower ∧
      F.band i (-(Real.pi / 2), -ε) ∉ circleSet F.lower := by
    refine eventually_all.2 fun i => ?_
    have hcont := (F.isBand i).contMDiff.continuous
    refine Filter.Eventually.and
      ((hcont.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        (hac.isOpen_compl.mem_nhds ?_))
      ((hcont.comp (continuous_const.prodMk continuous_neg)).continuousAt.preimage_mem_nhds
      (hac.isOpen_compl.mem_nhds ?_)) <;> simp only [comp_apply, neg_zero, id] <;>
      refine F.lower_avoids_phases i _ (Or.inr (Or.inl ?_)) <;>
      simp only [Real.cos_neg, Real.cos_pi_div_two]
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨Q, K, circ, lo, hi, ch, q, hEQ, hfar, min ε₁ (min ε₂ r),
    lt_min hε₁ (lt_min hε₂ hr), fun ε hε hε' hlt => ?_⟩
  obtain ⟨hlt₁, hlt₂, hltr⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).1 hlt
  refine ⟨hfar, hEQ hbase, by linarith, hlt₁.le.trans hε₁r, hthin ε hε hε' hlt₁,
    hsame ε hε hε' hlt₂, fun i s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hsmall (y := ε) (by simpa [abs_of_pos hε] using hltr) i
  obtain ⟨k, rfl⟩ := Real.cos_eq_zero_iff.1 hs
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · have e : (2 * ((2 * m : ℤ) : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + m * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two, mul_one,
      (F.isBand i).periodic_int]
    exact h1
  · have e : (2 * ((2 * m + 1 : ℤ) : ℝ) + 1) * Real.pi / 2 =
        -(Real.pi / 2) + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one,
      (F.isBand i).periodic_int]
    exact h2

variable {F} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

omit [CompactSpace S] in
/-- The lower circles cross the thin families transversally. -/
theorem IsSmall.crosses_lower (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    Crosses F.lower (F.middleSystem hε hε') ∧ Crosses F.lower (F.longitudeSystem ε) := by
  constructor
  · refine crosses_of_meetsOnce (Diag.isCurveFamily_of_isSmoothEmbedding
      (F.isSmoothEmbedding_middleSystem hε (by linarith [h.lt_half]) h.le_radius)
      (F.disjoint_middleSystem hε (by linarith [h.lt_half]) h.le_radius)) fun k θ hθ => ?_
    obtain ⟨p, hp, rfl, s, hs, he⟩ := h.isThin.outside k θ (Or.inl hθ)
    exact ⟨_, _, s, Ioo_subset_Icc_self hs, he, h.isThin.middle_once p hp⟩
  · refine crosses_of_meetsOnce (Diag.isCurveFamily_of_isSmoothEmbedding
      (F.isSmoothEmbedding_longitudeSystem hε h.lt_half)
      (F.disjoint_longitudeSystem hε h.lt_half)) fun k θ hθ => ?_
    obtain ⟨p, hp, rfl, s, hs, he⟩ := h.isThin.outside k θ (Or.inr hθ)
    refine ⟨_, _, s, Ioo_subset_Icc_self hs, he, h.isThin.longitude_once p ⟨hp.1, ?_⟩⟩
    by_contra hn
    exact h.isThin.longitude_never p hp hn s (Ioo_subset_Icc_self hs) (by rw [he]; exact hθ)

omit [RiemannSurface S] [CompactSpace S] in
/-- The basepoint is off all four families. -/
theorem IsSmall.base_notMem (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    F.base ∉ circleSet F.lower ∧ F.base ∉ circleSet F.meridianSystem ∧
      F.base ∉ circleSet (F.middleSystem hε hε') ∧ F.base ∉ circleSet (F.longitudeSystem ε) := by
  have hK := h.isFarData.subset h.base_mem
  have hoff := (h.isFarData.off h.base_mem).2
  exact ⟨fun e => hoff (Or.inl e),
    fun e => hoff (Or.inr (by rw [circleSet_coarseSystem]; exact Or.inl e)),
    fun e => disjoint_left.1 h.isThin.middle_disjoint hK e,
    fun e => disjoint_left.1 h.isThin.longitude_disjoint hK e⟩

omit [RiemannSurface S] [CompactSpace S] in
/-- The second and the third family meet the fourth only off the lower circles, and one another
only off the fourth. -/
theorem IsSmall.no_triple (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    circleSet F.lower ∩ (circleSet F.meridianSystem ∩ circleSet (F.middleSystem hε hε')) = ∅ ∧
    circleSet F.lower ∩ (circleSet F.meridianSystem ∩ circleSet (F.longitudeSystem ε)) = ∅ ∧
    circleSet F.lower ∩
      (circleSet (F.middleSystem hε hε') ∩ circleSet (F.longitudeSystem ε)) = ∅ ∧
    circleSet F.meridianSystem ∩
      (circleSet (F.middleSystem hε hε') ∩ circleSet (F.longitudeSystem ε)) = ∅ := by
  have hε4 := h.lt_half
  have hr := h.le_radius
  have hrad := F.radius_lt
  refine ⟨eq_empty_of_forall_notMem ?_, eq_empty_of_forall_notMem ?_, eq_empty_of_forall_notMem ?_,
    eq_empty_of_forall_notMem ?_⟩
  · rintro p ⟨hp, hp'⟩
    rcases F.mem_meridian_middle hε hε4 hr hp' with ⟨i, s, hs, rfl⟩ | rfl
    · exact F.lower_avoids_phases i s (Or.inl hs) hp
    · refine F.lower_avoids _ (by simp [F.radius_pos.le]) ?_ hp
      show |3 / 10 * ε| ≤ F.radius
      rw [abs_of_pos (by positivity)]
      linarith
  · rintro p ⟨hp, hp'⟩
    rcases F.mem_meridian_longitude hp' hε hε4 with ⟨i, s, hs, rfl⟩ | rfl
    · exact F.lower_avoids_phases i s (Or.inr (Or.inr hs)) hp
    · exact F.lower_avoids _ (by simp [F.radius_pos.le]) (by simp [F.radius_pos.le]) hp
  · rintro p ⟨hp, hp'⟩
    rcases F.mem_middle_longitude hε hε4 hr hp' with ⟨i, s, hs, rfl⟩ | rfl
    · exact h.phases i s hs hp
    · refine F.lower_avoids _ ?_ (by simp [F.radius_pos.le]) hp
      show |3 / 10 * ε| ≤ F.radius
      rw [abs_of_pos (by positivity)]
      linarith
  · rintro p ⟨hβ, hp'⟩
    rcases F.mem_middle_longitude hε hε4 hr hp' with ⟨i, s, hs, rfl⟩ | rfl
    · have hlt : |ε * Real.sin s| < 1 := abs_middleGraph_lt hε (by linarith) s
      rw [circleSet_meridianSystem] at hβ
      have h0 := (F.band_mem_iff i (h := fun _ => 0) (fun _ => rfl) (fun _ => by simp)
        (range_subset_iff.2 fun v => ⟨_, F.meridian_mem_cross v, rfl⟩)
        (x := (s, ε * Real.sin s)) hlt).1 hβ
      have hsin : Real.sin s = 0 := (mul_eq_zero.1 h0).resolve_left hε.ne'
      nlinarith [Real.sin_sq_add_cos_sq s]
    · rw [circleSet_meridianSystem] at hβ
      rcases hβ with hb | ⟨v, hv⟩
      · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hb
        exact F.band_ne_torus i _ (by simp) _ (F.longitude_mem_cross _) hs
      · obtain ⟨⟨m, hm⟩, -⟩ :=
          F.torus_injective _ (F.meridian_mem_cross v) _ (F.longitude_mem_cross _) hv
        simp only at hm
        have a : (m : ℝ) < 0 := by linarith
        have b : (-1 : ℝ) < m := by linarith
        have a' : m < 0 := by exact_mod_cast a
        have b' : -1 < m := by exact_mod_cast b
        omega

end TriangleFrame

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

/-- The four families of the quadruple. -/
def families (F : TriangleFrame S t) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Fin 4 → Fin (t + 1) → Circle → S :=
  ![F.lower, F.meridianSystem, F.middleSystem hε hε', F.longitudeSystem ε]

omit [Nonempty S] in
/-- Any two of the families cross. -/
theorem IsSmall.crosses [CompactSpace S] (h : F.IsSmall Q K circ lo hi ch q hε hε') (i j : Fin 4)
    (hij : i ≠ j) : Crosses (F.families hε hε' i) (F.families hε hε' j) := by
  obtain ⟨h12, h13, h23⟩ := F.crosses_upper hε h.lt_half h.le_radius
  obtain ⟨h02, h03⟩ := h.crosses_lower
  have symm : ∀ {d : ℕ} {a b : Fin d → Circle → S}, Crosses a b → Crosses b a :=
    fun hab i j s u e hne => hab j i u s e.symm (by
      rw [im_conj_mul_eq_signedArea] at hne ⊢
      simp only [signedArea] at hne ⊢
      linarith)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact F.crosses_lower_axes.1
    | exact h02
    | exact h03
    | exact h12
    | exact h13
    | exact h23
    | exact symm F.crosses_lower_axes.1
    | exact symm h02
    | exact symm h03
    | exact symm h12
    | exact symm h13
    | exact symm h23

/-- **The quadruple of the surgery triangle**, when the upper families do not disconnect. -/
def quadruple (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) : MultiDiagram 4 where
  two_le := by norm_num
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := hS
  curve := F.families hε hε'
  w := fun _ => F.base
  curve_isSmoothEmbedding := fun i => by
    fin_cases i
    exacts [F.lower_isSmoothEmbedding, F.isSmoothEmbedding_meridianSystem,
      F.isSmoothEmbedding_middleSystem hε (by linarith [h.lt_half]) h.le_radius,
      F.isSmoothEmbedding_longitudeSystem hε h.lt_half]
  curve_disjoint := fun i => by
    fin_cases i
    exacts [F.lower_disjoint, F.disjoint_meridianSystem,
      F.disjoint_middleSystem hε (by linarith [h.lt_half]) h.le_radius,
      F.disjoint_longitudeSystem hε h.lt_half]
  transverse := fun i j hij =>
    have : CompactSpace S := hS.compactSpace
    h.crosses i j hij
  no_triple_point := fun i j l hij hjl hil m m' m'' => by
    have : CompactSpace S := hS.compactSpace
    obtain ⟨e₁, e₂, e₃, e₄⟩ := h.no_triple
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have hi : p ∈ circleSet (F.families hε hε' i) := mem_iUnion.2 ⟨m, h1⟩
    have hj : p ∈ circleSet (F.families hε hε' j) := mem_iUnion.2 ⟨m', h2⟩
    have hl : p ∈ circleSet (F.families hε hε' l) := mem_iUnion.2 ⟨m'', h3⟩
    fin_cases i <;> fin_cases j <;> fin_cases l
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact notMem_empty p (e₁.subset ⟨by assumption, by assumption, by assumption⟩)
      | exact notMem_empty p (e₂.subset ⟨by assumption, by assumption, by assumption⟩)
      | exact notMem_empty p (e₃.subset ⟨by assumption, by assumption, by assumption⟩)
      | exact notMem_empty p (e₄.subset ⟨by assumption, by assumption, by assumption⟩)
  w_injective := fun a b _ => Subsingleton.elim a b
  w_notMem := fun m i => by
    have : CompactSpace S := hS.compactSpace
    obtain ⟨n₀, n₁, n₂, n₃⟩ := h.base_notMem
    fin_cases i
    exacts [n₀, n₁, n₂, n₃]
  component := fun i p hp => by
    have : CompactSpace S := hS.compactSpace
    obtain ⟨n₀, n₁, n₂, n₃⟩ := h.base_notMem
    have hpre : IsPreconnected (circleSet (F.families hε hε' i))ᶜ := by
      by_cases hi0 : i = 0
      · subst hi0; exact F.lower_isPreconnected
      · exact hconn i hi0
    refine ⟨0, hpre.subset_connectedComponentIn hp Subset.rfl ?_, fun m _ => Subsingleton.elim m 0⟩
    fin_cases i
    exacts [n₀, n₁, n₂, n₃]

end TriangleFrame

end FloerAnalysis.Surgery

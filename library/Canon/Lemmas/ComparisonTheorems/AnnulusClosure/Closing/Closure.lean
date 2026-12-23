/-
Every oriented tangle has a closure in the annulus, and isotopic tangles have isotopic closures.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Inner

/-!
# Closures exist and are unique up to isotopy

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_isClosure`: every oriented `n`-tangle has a closure.
* `ComparisonTheorems.AnnulusClosure.IsClosure.mk_eq`: closures of isotopic tangles are isotopic.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly Filter Topology
open Homfly.Annulus (region)
open scoped ContDiff

variable {M : ℝ} {m c n : ℕ}

/-- On a compact set where a function has values strictly between `0` and `1`, the values keep a
distance from both. -/
theorem eventually_notMem_ends {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Continuous f) (h : ∀ x ∈ K, f x ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, f x ∉ Icc 0 ε ∪ Icc (1 - ε) 1 := by
  obtain ⟨r, hr, h'⟩ := hK.exists_forall_le' (f := fun x => min (f x) (1 - f x)) (a := 0)
    (hf.min (continuous_const.sub hf)).continuousOn
    fun x hx => lt_min (h x hx).1 (sub_pos.2 (h x hx).2)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε x hx hx'
  have := le_min_iff.1 (h' x hx)
  rcases hx' with hx' | hx' <;> linarith [hx'.1, hx'.2, hε.2]

/-- **A framed tangle with straight ends is straight near the faces.** -/
theorem exists_forall_mem_straightStrands (hM : 0 < M) {S : FramedTangleB m c}
    (hS : IsOverSquare n S) (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ ε > 0, ∀ q ∈ (curvesOf M S).points, q.1 1 ∈ Icc 0 ε ∪ Icc (1 - ε) 1 →
      q ∈ straightStrands n := by
  obtain ⟨ε₀, hε₀, hE⟩ := exists_isEndedFamily_const hS hv hb
  choose K₀ hK₀ using fun i => hE.exists_longArc hε₀ i
  obtain ⟨K, hK, hK0⟩ := ((eventually_all.2 fun i => eventually_ge_atTop (K₀ i)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  choose g f φ η h using fun i => hK₀ i K (hK i)
  have hz : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
  -- away from their ends the components keep a distance from the faces
  have hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ t ∈ Icc (η i) (1 - η i),
      (g i 0 t).2.2 ∉ Icc 0 ε ∪ Icc (1 - ε) 1 := by
    refine eventually_all.2 fun i => eventually_notMem_ends isCompact_Icc
      (hz.comp ((h i).differentiable 0).continuous) fun t ht => ?_
    have h1 : t ∈ Ioo (0 : ℝ) 1 := ⟨(h i).pos.trans_le ht.1, by linarith [(h i).pos, ht.2]⟩
    show (g i 0 t).2.2 ∈ _
    rw [(h i).curve_eq 0 t (Ioo_subset_Icc_self h1)]
    have h2 := (S.arc_mem_openBox i _ ((h i).param.mem_Ioo h1)).2.2.2.2
    rwa [hS.height] at h2
  have hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (S.circle j t).2.2 ∉ Icc 0 ε ∪ Icc (1 - ε) 1 := by
    refine eventually_all.2 fun j => eventually_notMem_ends isCompact_Icc
      (hz.comp (S.circle_contDiff j).continuous) fun t _ => ?_
    have h2 := (S.circle_mem_openBox j t).2.2.2.2
    rwa [hS.height] at h2
  obtain ⟨ε, ⟨hA, hC⟩, hε⟩ := ((hA.and hC).and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun q hq hq1 => ?_⟩
  rw [points_curvesOf hM] at hq
  obtain ⟨p, v, f', e, b, hv, ⟨i, t, ht, hp⟩ | ⟨j, t, hp⟩, he, rfl⟩ := hq <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  · obtain ⟨s, hs, rfl⟩ := (h i).param.surjOn ht
    obtain ⟨k, hk, rfl⟩ := S.toTangleB.exists_pos_smul_eq_of_mem_orientedCarrier
      (S.toTangleB.mem_orientedCarrier_arc i ht ((h i).param.deriv_pos s hs)) hv
    have e1 : g i 0 s = S.arc i (φ i s) := (h i).curve_eq 0 s hs
    have e2 : f i 0 s = S.arcFrame i (φ i s) := (h i).field_eq 0 s hs
    have e3 : deriv (g i 0) s = derivWithin (φ i) (Icc 0 1) s • deriv (S.arc i) (φ i s) :=
      (h i).deriv_eq 0 hs
    have hK1 : ((0 : ℝ), (0 : ℝ), -K) = K • (0, 0, -1) := by simp
    have hq2 : (g i 0 s).2.2 ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
      rw [e1]
      simpa using hq1
    rw [← e1, ← e2, ← e3]
    rcases lt_or_ge s (η i) with h1 | h1
    · obtain ⟨j, hj⟩ : S.arc i 0 ∈ range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (1 : ℝ)) :=
        hS.zero ▸ mem_range_self (f := fun i => S.arc i 0) i
      rw [(h i).deriv_below 0 h1, (h i).curve_below 0 s h1, (h i).field_below 0 s h1, ← hj, hK1]
      exact (mem_straight_iff hM).2 ⟨j, 1 - K * s, k * K, e, b * (k * K), by positivity, he, by
        simp only [map_smul, mul_smul]⟩
    · rcases lt_or_ge (1 - η i) s with h2 | h2
      · obtain ⟨j, hj⟩ : S.arc i 1 ∈ range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (0 : ℝ)) :=
          hS.one ▸ mem_range_self (f := fun i => S.arc i 1) i
        rw [(h i).deriv_above 0 h2, (h i).curve_above 0 s h2, (h i).field_above 0 s h2, ← hj, hK1]
        exact (mem_straight_iff hM).2 ⟨j, K * (1 - s), k * K, e, b * (k * K), by positivity, he,
          by simp only [map_smul, mul_smul]⟩
      · exact absurd hq2 (hA i s ⟨h1, h2⟩)
  · have ht : S.circle j t = S.circle j (Int.fract t) := by
      rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ)]
      exact ((S.circle_periodic j).sub_int_mul_eq ⌊t⌋).symm
    refine absurd ?_ (hC j _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
    rw [← ht]
    simpa using hq1

/-- **Every oriented tangle has a closure.** -/
theorem exists_isClosure (T : NTangle n) : ∃ L : ClosedLink region, IsClosure T L := by
  obtain ⟨M, ⟨m, c, X, -, hX, h1, -, -⟩, hM⟩ := ((eventually_boxIsotopic_of_mk_eq
    (rfl : Quot.mk (FramedCurves.Isotopic _) T = Quot.mk _ T)).and (eventually_gt_atTop 0)).exists
  obtain ⟨S, h, hv, hb⟩ := X.exists_fixedEndIsotopic_normal
  have hS := hX.of_fixedEndIsotopic h
  obtain ⟨L, hL⟩ := exists_closure hM hS hv hb
  exact ⟨L, ⟨curvesOf M S, isSurfaceTangle_curvesOf hM.ne' hS⟩,
    (mk_curvesOf_eq hM h hX hS).symm.trans (AnnulusLoop.mk_eq_of_points_eq h1),
    exists_forall_mem_straightStrands hM hS hv hb, hL⟩

/-! ### Uniqueness -/

/-- A field that is a positive multiple of another one plus a multiple of the velocity gives the
same framed points. -/
theorem framedPointsOn_eq_of_smul_add {γ f f' : ℝ → EuclideanSpace ℝ (Fin 3)} {A : Set ℝ}
    (h : ∀ t ∈ A, ∃ l r : ℝ, 0 < l ∧ f' t = l • f t + r • deriv γ t) :
    framedPointsOn γ f' A = framedPointsOn γ f A := by
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    obtain ⟨l, r, hl, h1⟩ := h t ht
    refine ⟨t, ht, a, e * l, e * r + b, ha, mul_pos he hl, ?_⟩
    simp only [h1, smul_add, smul_smul, add_smul, add_assoc]
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    obtain ⟨l, r, hl, h1⟩ := h t ht
    refine ⟨t, ht, a, e / l, b - e / l * r, ha, div_pos he hl, ?_⟩
    simp only [h1, smul_add, smul_smul, div_mul_cancel₀ _ hl.ne', add_assoc, ← add_smul,
      add_sub_cancel]

/-- **A framed tangle that is straight near the faces can be given the blackboard framing there**
without a change of its framed points. -/
theorem exists_hasBlackboardEnds (hM : 0 < M) {X : FramedTangleB m c} (hX : IsOverSquare n X)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ q ∈ (curvesOf M X).points, q.1 1 ∈ Icc 0 ε ∪ Icc (1 - ε) 1 →
      q ∈ straightStrands n) :
    ∃ Y : FramedTangleB m c, IsOverSquare n Y ∧ Y.toTangleB.HasVerticalEnds ∧ Y.HasBlackboardEnds ∧
      (curvesOf M Y).points = (curvesOf M X).points := by
  -- near the faces the arcs run straight down
  have key : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (X.arc i t).2.2 ∈ Icc 0 ε ∪ Icc (1 - ε) 1 →
      ∃ k l r : ℝ, 0 < k ∧ 0 < l ∧ deriv (X.arc i) t = k • (0, 0, -1) ∧
        X.arcFrame i t = l • (0, -1, 0) + r • (0, 0, -1) := by
    intro i t ht hz
    have hq : (fromBox M (X.arc i t), fromBox M (deriv (X.arc i) t), fromBox M (X.arcFrame i t)) ∈
        (curvesOf M X).points := by
      rw [points_curvesOf hM]
      exact ⟨_, _, _, 1, 0, by simpa using X.toTangleB.mem_orientedCarrier_arc i ht one_pos,
        X.mem_framing_arc i ht, one_pos, by simp⟩
    obtain ⟨j, z, a, e, b, ha, he, hq'⟩ := (mem_straight_iff hM).1 (h _ hq (by simpa using hz))
    obtain ⟨-, h2⟩ := Prod.mk.inj hq'
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    rw [← map_smul] at h2
    rw [← map_smul, ← map_smul, ← map_add] at h3
    exact ⟨a, e, b, ha, he, fromBox_injective hM.ne' h2, fromBox_injective hM.ne' h3⟩
  obtain ⟨δ, ⟨hz, hδ1⟩, hδ⟩ := (((hX.eventually_height hε).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have hδ1 := hδ1.2
  have hends : ∀ i, ∀ t ∈ Icc 0 δ ∪ Icc (1 - δ) 1, t ∈ Icc (0 : ℝ) 1 ∧
      (X.arc i t).2.2 ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
    rintro i t (ht | ht)
    · have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      exact ⟨h1, Or.inr ⟨((hz i).1 t ht).le, (hX.arc_mem i h1).2.2⟩⟩
    · have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      exact ⟨h1, Or.inl ⟨(hX.arc_mem i h1).2.1, ((hz i).2 t ht).le⟩⟩
  -- the framing is pulled to the blackboard framing there
  let η := δ / 2
  have hη : 0 < η := half_pos hδ
  let β : ℝ → ℝ := fun t => TangleB.Curve.endBump η t + TangleB.Curve.endBump η (1 - t)
  have hβ : ContDiff ℝ ∞ β := (TangleB.Curve.contDiff_endBump η).add
    ((TangleB.Curve.contDiff_endBump η).comp (contDiff_const.sub contDiff_id))
  have hη2 : 2 * η = δ := mul_div_cancel₀ δ two_ne_zero
  have hβ0 : ∀ t ∈ Icc (0 : ℝ) 1, β t = 0 ∨ β t ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc 0 δ ∪ Icc (1 - δ) 1 := by
    intro t ht
    have hI : ∀ t, TangleB.Curve.endBump η t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨TangleB.Curve.endBump_nonneg η t, TangleB.Curve.endBump_le_one η t⟩
    rcases le_or_gt δ t with h1 | h1
    · have e1 : β t = TangleB.Curve.endBump η (1 - t) := by
        simp only [β, TangleB.Curve.endBump_of_ge hη (hη2.trans_le h1), zero_add]
      rcases le_or_gt t (1 - δ) with h2 | h2
      · exact Or.inl (e1.trans (TangleB.Curve.endBump_of_ge hη (by linarith)))
      · exact Or.inr ⟨e1 ▸ hI _, Or.inr ⟨h2.le, ht.2⟩⟩
    · have e1 : β t = TangleB.Curve.endBump η t := by
        simp only [β, TangleB.Curve.endBump_of_ge hη (show 2 * η ≤ 1 - t by linarith), add_zero]
      exact Or.inr ⟨e1 ▸ hI _, Or.inl ⟨ht.1, h1.le⟩⟩
  have hβ1 : ∀ t ∈ Icc 0 η ∪ Icc (1 - η) 1, β t = 1 := by
    rintro t (ht | ht)
    · simp only [β, TangleB.Curve.endBump_of_le hη ht.2,
        TangleB.Curve.endBump_of_ge hη (show 2 * η ≤ 1 - t by linarith [ht.2]), add_zero]
    · simp only [β, TangleB.Curve.endBump_of_ge hη (show 2 * η ≤ t by linarith [ht.1]),
        TangleB.Curve.endBump_of_le hη (show 1 - t ≤ η by linarith [ht.1]), zero_add]
  let F : Fin m → ℝ → ℝ × ℝ × ℝ := fun i t => (1 - β t) • X.arcFrame i t + β t • (0, -1, 0)
  have hF : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ l r : ℝ, 0 < l ∧
      F i t = l • X.arcFrame i t + r • deriv (X.arc i) t := by
    intro i t ht
    rcases hβ0 t ht with h0 | ⟨h0, h1⟩
    · exact ⟨1, 0, one_pos, by simp [F, h0]⟩
    · obtain ⟨k, l, r, hk, hl, h2, h3⟩ := key i t ht (hends i t h1).2
      refine ⟨1 - β t + β t * l⁻¹, -(β t * l⁻¹ * r * k⁻¹), ?_, ?_⟩
      · rcases h0.1.eq_or_lt with h4 | h4
        · rw [← h4]
          norm_num
        · linarith [h0.2, mul_pos h4 (inv_pos.2 hl)]
      · show (1 - β t) • X.arcFrame i t + β t • (0, -1, 0) = _
        rw [h3, h2]
        ext <;> simp <;> field_simp <;> ring
  let Y : FramedTangleB m c :=
    { toTangleB := X.toTangleB
      arcFrame := F
      circleFrame := X.circleFrame
      arcFrame_not_tangent := fun i t ht a e => by
        obtain ⟨l, r, hl, h1⟩ := hF i t ht
        refine X.arcFrame_not_tangent i t ht (l⁻¹ * (a - r)) ?_
        rw [mul_smul, sub_smul, ← e, h1, add_sub_cancel_right, inv_smul_smul₀ hl.ne']
      arcFrame_zero := fun i => by
        show (1 - β 0) • X.arcFrame i 0 + β 0 • (0, -1, 0) = _
        rw [hβ1 0 (Or.inl ⟨le_rfl, hη.le⟩), sub_self, zero_smul, zero_add, one_smul]
      arcFrame_one := fun i => by
        show (1 - β 1) • X.arcFrame i 1 + β 1 • (0, -1, 0) = _
        rw [hβ1 1 (Or.inr ⟨by linarith, le_rfl⟩), sub_self, zero_smul, zero_add, one_smul]
      arcFrame_contDiff := fun i => ((contDiff_const.sub hβ).smul (X.arcFrame_contDiff i)).add
        (hβ.smul contDiff_const)
      circleFrame_not_tangent := X.circleFrame_not_tangent
      circleFrame_periodic := X.circleFrame_periodic
      circleFrame_contDiff := X.circleFrame_contDiff }
  refine ⟨Y, ⟨hX.width, hX.height, hX.zero, hX.one⟩, fun i => ⟨δ, hδ, fun t ht => ?_⟩,
    fun i => ⟨η, hη, fun t ht => ?_⟩, congrArg (· ∪ _) (iUnion_congr fun i =>
      framedPointsOn_eq_of_smul_add fun t ht => ?_)⟩
  · obtain ⟨k, l, r, -, -, h2, -⟩ := key i t (hends i t ht).1 (hends i t ht).2
    show (deriv (X.arc i) t).1 = 0 ∧ (deriv (X.arc i) t).2.1 = 0
    rw [h2]
    simp
  · show (1 - β t) • X.arcFrame i t + β t • (0, -1, 0) = _
    rw [hβ1 t ht, sub_self, zero_smul, zero_add, one_smul]
  · obtain ⟨l, r, hl, h1⟩ := hF i t ht
    refine ⟨l, M⁻¹ * r, hl, ?_⟩
    show M⁻¹ • fromBox M (F i t) = l • M⁻¹ • fromBox M (X.arcFrame i t) +
      (M⁻¹ * r) • deriv (fun t => fromBox M (X.arc i t)) t
    rw [deriv_clm_comp _ ((X.arc_contDiff i).differentiable (by simp) t), h1, map_add, map_smul,
      map_smul, smul_add, smul_comm M⁻¹ l, mul_smul]

/-- **Closures of isotopic tangles are isotopic.** -/
theorem IsClosure.mk_eq {T T' : NTangle n}
    (h : Quot.mk (FramedCurves.Isotopic _) T = Quot.mk _ T') {L L' : ClosedLink region}
    (hL : IsClosure T L) (hL' : IsClosure T' L') :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) L = Quot.mk _ L' := by
  obtain ⟨T₁, h₁, ⟨ε, hε, hs⟩, hp⟩ := hL
  obtain ⟨T₂, h₂, ⟨ε', hε', hs'⟩, hp'⟩ := hL'
  obtain ⟨M, ⟨m, c, X, X', hX, e₁, e₂, h₃⟩, hM⟩ := ((eventually_boxIsotopic_of_mk_eq
    ((h₁.trans h).trans h₂.symm)).and (eventually_gt_atTop 0)).exists
  have hX' := hX.of_fixedEndIsotopic h₃
  obtain ⟨Y, hY, hv, hb, e₃⟩ := exists_hasBlackboardEnds hM hX hε (by rwa [e₁])
  obtain ⟨Y', hY', hv', hb', e₄⟩ := exists_hasBlackboardEnds hM hX' hε' (by rwa [e₂])
  exact mk_closure_eq hM hY ((fixedEndIsotopic_of_points_eq hM hY hX e₃).trans
    (h₃.trans (fixedEndIsotopic_of_points_eq hM hX' hY' e₄.symm))) hv hb hv' hb'
    (by rw [hp, e₃, e₁]) (by rw [hp', e₄, e₂])

end ComparisonTheorems.AnnulusClosure

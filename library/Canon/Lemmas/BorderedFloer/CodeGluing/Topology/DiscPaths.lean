/-
Continuous families of embedded discs inside a set, and pushing them off a point.
-/
import Canon.Lemmas.FloerAnalysis.LSP.DiscFamilies
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Families of discs in a set

Two maps of the unit disc into a set are joined there when a continuous family of embedded discs
of the set runs from one to the other.  The small subdiscs of such a family that miss a given
point are all joined to each other off that point: the places where the family passes through the
point are, at each time, at most one point of the disc, and this leaves each time's disc connected.

## Main definitions

* `BorderedFloer.CodeGluing.DiscsJoinedIn`: discs joined inside a set.

## Main results

* `BorderedFloer.CodeGluing.DiscsJoinedIn.map`: discs are carried along embeddings.
* `BorderedFloer.CodeGluing.discsJoinedIn_diff_singleton`: a family is pushed off a point.
-/

noncomputable section

open Set Metric Filter Topology

namespace BorderedFloer.CodeGluing

open FloerAnalysis.LSP (JoinedDiscs)

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {T : Set M}

/-- The maps `f` and `g` of the open unit disc are the ends of a continuous family of embedded
discs inside `T`. -/
def DiscsJoinedIn (T : Set M) (f g : ℂ → M) : Prop :=
  ∃ F G : ℂ → T, EqOn (fun z => (F z : M)) f (ball 0 1) ∧
    EqOn (fun z => (G z : M)) g (ball 0 1) ∧ JoinedDiscs F G

/-- A subdisc of the unit disc. -/
theorem add_mul_mem_ball {a z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (ha : ‖a‖ + ρ ≤ 1)
    (hz : z ∈ ball (0 : ℂ) 1) : a + ρ * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  calc ‖a + ρ * z‖ ≤ ‖a‖ + ‖(ρ : ℂ) * z‖ := norm_add_le _ _
    _ = ‖a‖ + ρ * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    _ < 1 := by linarith [mul_lt_of_lt_one_right hρ hz]

namespace DiscsJoinedIn

variable {f g f' g' k : ℂ → M}

/-- A family of discs in `T` joins its ends there. -/
theorem of_family {h : ℝ → ℂ → M}
    (hc : ContinuousOn (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (h t) (ball 0 1) ∧ MapsTo (h t) (ball 0 1) T) :
    DiscsJoinedIn T (h 0) (h 1) := by
  classical
  have h0 : h 0 0 ∈ T := (hi 0 (left_mem_Icc.2 zero_le_one)).2 (mem_ball_self one_pos)
  let L : ℝ → ℂ → T := fun t z => if hz : h t z ∈ T then ⟨h t z, hz⟩ else ⟨h 0 0, h0⟩
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, (L t z : M) = h t z := fun t ht z hz => by
    simp only [L, dif_pos ((hi t ht).2 hz)]
  refine ⟨L 0, L 1, hL 0 (left_mem_Icc.2 zero_le_one), hL 1 (right_mem_Icc.2 zero_le_one),
    L, ?_, fun t ht z hz z' hz' e => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun p hp => hL p.1 hp.1 p.2 hp.2
  · refine (hi t ht).1 hz hz' ?_
    rw [← hL t ht z hz, ← hL t ht z' hz', e]

/-- Joined discs are the ends of a family. -/
theorem exists_family (H : DiscsJoinedIn T f g) :
    ∃ h : ℝ → ℂ → M, ContinuousOn (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InjOn (h t) (ball 0 1) ∧ MapsTo (h t) (ball 0 1) T) ∧
      ∀ z ∈ ball (0 : ℂ) 1, h 0 z = f z ∧ h 1 z = g z := by
  obtain ⟨F, G, hF, hG, h, hc, hi, he⟩ := H
  exact ⟨fun t z => (h t z : M), continuous_subtype_val.comp_continuousOn hc,
    fun t ht => ⟨Subtype.val_injective.comp_injOn (hi t ht), fun z _ => (h t z).2⟩,
    fun z hz => ⟨(congrArg Subtype.val (he z hz).1).trans (hF hz),
      (congrArg Subtype.val (he z hz).2).trans (hG hz)⟩⟩

/-- Only the values on the open disc count. -/
theorem congr (H : DiscsJoinedIn T f g) (hf : EqOn f f' (ball 0 1)) (hg : EqOn g g' (ball 0 1)) :
    DiscsJoinedIn T f' g' := by
  obtain ⟨F, G, hF, hG, H⟩ := H
  exact ⟨F, G, hF.trans hf, hG.trans hg, H⟩

/-- The order of the ends does not matter. -/
theorem symm (H : DiscsJoinedIn T f g) : DiscsJoinedIn T g f := by
  obtain ⟨F, G, hF, hG, H⟩ := H
  exact ⟨G, F, hG, hF, H.symm⟩

/-- Families can be run one after the other. -/
theorem trans (H : DiscsJoinedIn T f g) (H' : DiscsJoinedIn T g k) : DiscsJoinedIn T f k := by
  obtain ⟨F, G, hF, hG, H⟩ := H
  obtain ⟨F', G', hF', hG', h, hc, hi, he⟩ := H'
  exact ⟨F, G', hF, hG', H.trans ⟨h, hc, hi, fun z hz =>
    ⟨(he z hz).1.trans (Subtype.ext ((hF' hz).trans (hG hz).symm)), (he z hz).2⟩⟩⟩

/-- An embedding carries joined discs to joined discs. -/
theorem map {T' : Set X} {σ : M → X} (H : DiscsJoinedIn T f g) (hσ : ContinuousOn σ T)
    (hσi : InjOn σ T) (hm : MapsTo σ T T') : DiscsJoinedIn T' (σ ∘ f) (σ ∘ g) := by
  obtain ⟨h, hc, hi, he⟩ := H.exists_family
  have := of_family (T := T') (h := fun t z => σ (h t z))
    (hσ.comp hc fun p hp => (hi p.1 hp.1).2 hp.2)
    fun t ht => ⟨hσi.comp (hi t ht).1 (hi t ht).2, hm.comp (hi t ht).2⟩
  exact this.congr (fun z hz => congrArg σ (he z hz).1) fun z hz => congrArg σ (he z hz).2

/-- A larger set joins as much. -/
theorem mono {T' : Set M} (H : DiscsJoinedIn T f g) (hsub : T ⊆ T') : DiscsJoinedIn T' f g :=
  H.map continuousOn_id (injOn_id T) hsub

/-- Joined discs stay joined when both are turned. -/
theorem comp_turn (H : DiscsJoinedIn T f g) (q : Circle) :
    DiscsJoinedIn T (fun z => f (q * z)) (fun z => g (q * z)) := by
  obtain ⟨h, hc, hi, he⟩ := H.exists_family
  have hm : MapsTo (fun z : ℂ => (q : ℂ) * z) (ball 0 1) (ball 0 1) := fun z hz => by
    simpa [mem_ball_zero_iff, norm_mul, Circle.norm_coe] using hz
  have := of_family (T := T) (h := fun t z => h t (q * z))
    (hc.comp (f := fun p : ℝ × ℂ => (p.1, (q : ℂ) * p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, hm hp.2⟩)
    fun t ht => ⟨(hi t ht).1.comp (mul_right_injective₀ q.coe_ne_zero).injOn hm,
      (hi t ht).2.comp hm⟩
  exact this.congr (fun z hz => (he _ (hm hz)).1) fun z hz => (he _ (hm hz)).2

end DiscsJoinedIn

/-- A disc is joined to itself turned. -/
theorem discsJoinedIn_turn {d : ℂ → M} (hc : ContinuousOn d (ball 0 1))
    (hi : InjOn d (ball 0 1)) (hm : MapsTo d (ball 0 1) T) (q : Circle) :
    DiscsJoinedIn T d fun z => d (q * z) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective q
  have hb : ∀ t : ℝ, MapsTo (fun z : ℂ => (Circle.exp (t * θ) : ℂ) * z) (ball 0 1) (ball 0 1) :=
    fun t z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [norm_mul, Circle.norm_coe, one_mul]
  have := DiscsJoinedIn.of_family (T := T) (h := fun t z => d ((Circle.exp (t * θ) : ℂ) * z))
    (hc.comp (f := fun p : ℝ × ℂ => (Circle.exp (p.1 * θ) : ℂ) * p.2) (by fun_prop)
      fun p hp => hb p.1 hp.2)
    fun t _ => ⟨hi.comp (mul_right_injective₀ (Circle.coe_ne_zero _)).injOn (hb t),
      hm.comp (hb t)⟩
  simpa using this

/-- A disc is joined to its concentric parts. -/
theorem discsJoinedIn_scale {d : ℂ → M} (hc : ContinuousOn d (ball 0 1))
    (hi : InjOn d (ball 0 1)) (hm : MapsTo d (ball 0 1) T) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    DiscsJoinedIn T d fun z => d ((ρ : ℂ) * z) := by
  classical
  let D : ℂ → T := fun z => if hz : d z ∈ T then ⟨d z, hz⟩ else ⟨d 0, hm (mem_ball_self one_pos)⟩
  have hD : ∀ z ∈ ball (0 : ℂ) 1, (D z : M) = d z := fun z hz => by
    simp only [D, dif_pos (hm hz)]
  refine ⟨D, _, hD, fun z hz => hD _ ?_, FloerAnalysis.LSP.joinedDiscs_scale ?_ ?_ hρ hρ1⟩
  · simpa using add_mul_mem_ball hρ (a := 0) (by simpa using hρ1) hz
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr hD
  · exact fun z hz z' hz' e => hi hz hz' (by rw [← hD z hz, ← hD z' hz', e])

/-- The unit disc without a point is connected. -/
theorem isPreconnected_ball_diff_singleton (a : ℂ) :
    IsPreconnected (ball (0 : ℂ) 1 \ {a}) := by
  by_cases ha : a ∈ ball (0 : ℂ) 1
  · let e := (Homeomorph.unitBall (E := ℂ))
    have hset : ball (0 : ℂ) 1 \ {a} = (fun u => (e u : ℂ)) '' {e.symm ⟨a, ha⟩}ᶜ := by
      ext z
      constructor
      · rintro ⟨hz, hne⟩
        refine ⟨e.symm ⟨z, hz⟩, fun h => hne ?_, by simp⟩
        exact congrArg Subtype.val (e.symm.injective h)
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(e u).2, fun h => hu (e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext h))⟩
    rw [hset]
    exact (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) _).isPreconnected.image _
      (continuous_subtype_val.comp e.continuous).continuousOn
  · rw [sdiff_singleton_eq_self ha]
    exact (convex_ball _ _).isPreconnected

section Avoid

variable [T1Space M] {h : ℝ → ℂ → M} {x₀ : M}

/-- **A family of discs is pushed off a point**: any two of its subdiscs missing the point are
joined off it. -/
theorem discsJoinedIn_diff_singleton
    (hc : ContinuousOn (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (h t) (ball 0 1) ∧ MapsTo (h t) (ball 0 1) T)
    {a b : ℂ} {ρ τ : ℝ} (hρ : 0 < ρ) (ha : ‖a‖ + ρ ≤ 1)
    (ha' : ∀ z ∈ ball (0 : ℂ) 1, h 0 (a + ρ * z) ≠ x₀) (hτ : 0 < τ) (hb : ‖b‖ + τ ≤ 1)
    (hb' : ∀ z ∈ ball (0 : ℂ) 1, h 1 (b + τ * z) ≠ x₀) :
    DiscsJoinedIn (T \ {x₀}) (fun z => h 0 (a + ρ * z)) (fun z => h 1 (b + τ * z)) := by
  -- the subdiscs that miss the point
  set Valid : ℝ → ℂ → ℝ → Prop := fun t w r => t ∈ Icc (0 : ℝ) 1 ∧ 0 < r ∧ ‖w‖ + r ≤ 1 ∧
    ∀ z ∈ ball (0 : ℂ) 1, h t (w + r * z) ≠ x₀
  set disc : ℝ → ℂ → ℝ → ℂ → M := fun t w r z => h t (w + r * z)
  set O : ℝ → Set ℂ := fun t => {w ∈ ball (0 : ℂ) 1 | h t w ≠ x₀}
  -- shrinking one of them
  have hscale : ∀ {t w r r'}, Valid t w r → 0 < r' → r' ≤ r →
      Valid t w r' ∧ DiscsJoinedIn (T \ {x₀}) (disc t w r) (disc t w r') := by
    intro t w r r' ⟨ht, hr, hw, hne⟩ hr' hle
    have hmem : ∀ z ∈ ball (0 : ℂ) 1, ((r' / r : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => by
      simpa using add_mul_mem_ball (a := 0) (div_pos hr' hr)
        (by simpa using (div_le_one hr).2 hle) hz
    have heq : ∀ z, w + (r' : ℂ) * z = w + r * (((r' / r : ℝ) : ℂ) * z) := fun z => by
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      push_cast
      field_simp
    refine ⟨⟨ht, hr', by linarith, fun z hz => heq z ▸ hne _ (hmem z hz)⟩, ?_⟩
    refine (discsJoinedIn_scale (d := disc t w r) ?_ ?_ ?_ (div_pos hr' hr)
      ((div_le_one hr).2 hle)).congr (fun z _ => rfl) fun z _ => congrArg (h t) (heq z).symm
    · exact hc.comp (f := fun z : ℂ => (t, w + r * z)) (by fun_prop)
        fun z hz => ⟨ht, add_mul_mem_ball hr hw hz⟩
    · exact fun z hz z' hz' e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
        (add_left_cancel ((hi t ht).1 (add_mul_mem_ball hr hw hz) (add_mul_mem_ball hr hw hz') e))
    · exact fun z hz => ⟨(hi t ht).2 (add_mul_mem_ball hr hw hz), hne z hz⟩
  -- they are joined to the first one near a point they miss
  set Q : ℝ → ℂ → Prop := fun t w => ∀ r, Valid t w r →
    DiscsJoinedIn (T \ {x₀}) (disc 0 a ρ) (disc t w r)
  have hQ : ∀ {t w r}, Valid t w r →
      DiscsJoinedIn (T \ {x₀}) (disc 0 a ρ) (disc t w r) → Q t w := by
    intro t w r hv H r' hv'
    exact H.trans ((hscale hv (lt_min hv.2.1 hv'.2.1) (min_le_left _ _)).2.trans
      (hscale hv' (lt_min hv.2.1 hv'.2.1) (min_le_right _ _)).2.symm)
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ O t, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ w',
      |t' - t| < δ → ‖w' - w‖ < δ → w' ∈ O t' ∧ (Q t w ↔ Q t' w') := by
    intro t ht w hw
    obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hc _ (isOpen_compl_singleton (x := x₀))
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hU (t, w) (hUe.subset ⟨hw.2, ht, hw.1⟩).1
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
    set δ := min δ₁ (1 - ‖w‖) / 2
    have hmin : 0 < min δ₁ (1 - ‖w‖) := lt_min hδ₁ (by linarith)
    have hδ : 0 < δ := half_pos hmin
    have hδle : δ + δ ≤ min δ₁ (1 - ‖w‖) := (add_halves _).le
    have hbox : ∀ t' ∈ Icc (0 : ℝ) 1, ∀ v, |t' - t| < δ → ‖v - w‖ < δ + δ →
        v ∈ ball (0 : ℂ) 1 ∧ h t' v ≠ x₀ := by
      intro t' ht' v h1 h2
      have hv : v ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        calc ‖v‖ ≤ ‖w‖ + ‖v - w‖ := norm_le_norm_add_norm_sub' v w
          _ < 1 := by linarith [min_le_right δ₁ (1 - ‖w‖)]
      have key : (t', v) ∈ U → h t' v ≠ x₀ := fun hu =>
        (hUe.symm.subset (show (t', v) ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1 from
          ⟨hu, ht', hv⟩)).1
      refine ⟨hv, key (hball ?_)⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      exact ⟨by linarith [min_le_left δ₁ (1 - ‖w‖)], by linarith [min_le_left δ₁ (1 - ‖w‖)]⟩
    refine ⟨δ, hδ, fun t' ht' w' h1 h2 => ?_⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * t + s * t' ∈ Icc (0 : ℝ) 1 ∧
        |(1 - s) * t + s * t' - t| < δ ∧ ∀ z ∈ ball (0 : ℂ) 1,
          ‖(1 - s : ℝ) * w + (s : ℝ) * w' + δ * z - w‖ < δ + δ := by
      intro s hs
      refine ⟨(convex_Icc (0 : ℝ) 1) ht ht' (by linarith [hs.2]) hs.1 (by ring), ?_, ?_⟩
      · rw [show (1 - s) * t + s * t' - t = s * (t' - t) by ring, abs_mul, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs.2) h1
      · intro z hz
        rw [show ((1 - s : ℝ) : ℂ) * w + (s : ℝ) * w' + δ * z - w = s * (w' - w) + δ * z by
          push_cast; ring]
        refine lt_of_le_of_lt (norm_add_le _ _) (add_lt_add_of_le_of_lt ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hs.2) h2.le
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
          exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hz)
    have hv0 : Valid t w δ := ⟨ht, hδ, by linarith [min_le_right δ₁ (1 - ‖w‖)],
      fun z hz => (hbox t ht _ (by simpa using hδ)
        (by simpa using (hseg 0 (by norm_num)).2.2 z hz)).2⟩
    have hv1 : Valid t' w' δ := by
      refine ⟨ht', hδ, ?_, fun z hz => (hbox t' ht' _ h1 ?_).2⟩
      · linarith [norm_le_norm_add_norm_sub' w' w, min_le_right δ₁ (1 - ‖w‖)]
      · simpa using (hseg 1 (by norm_num)).2.2 z hz
    have hjoin : DiscsJoinedIn (T \ {x₀}) (disc t w δ) (disc t' w' δ) := by
      refine (DiscsJoinedIn.of_family (T := T \ {x₀})
        (h := fun s z => h ((1 - s) * t + s * t') ((1 - s : ℝ) * w + (s : ℝ) * w' + δ * z))
        ?_ fun s hs => ⟨?_, ?_⟩).congr (fun z _ => by simp [disc]) fun z _ => by simp [disc]
      · exact hc.comp (f := fun p : ℝ × ℂ =>
          ((1 - p.1) * t + p.1 * t', ((1 - p.1 : ℝ) : ℂ) * w + (p.1 : ℂ) * w' + δ * p.2))
          (by fun_prop) fun p hp => ⟨(hseg p.1 hp.1).1,
            (hbox _ (hseg p.1 hp.1).1 _ (hseg p.1 hp.1).2.1 ((hseg p.1 hp.1).2.2 p.2 hp.2)).1⟩
      · exact fun z hz z' hz' e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hδ.ne')
          (add_left_cancel ((hi _ (hseg s hs).1).1
            (hbox _ (hseg s hs).1 _ (hseg s hs).2.1 ((hseg s hs).2.2 z hz)).1
            (hbox _ (hseg s hs).1 _ (hseg s hs).2.1 ((hseg s hs).2.2 z' hz')).1 e))
      · intro z hz
        obtain ⟨hv, hne⟩ := hbox _ (hseg s hs).1 _ (hseg s hs).2.1 ((hseg s hs).2.2 z hz)
        exact ⟨(hi _ (hseg s hs).1).2 hv, hne⟩
    exact ⟨hbox t' ht' w' h1 (by linarith),
      fun q => hQ hv1 ((q δ hv0).trans hjoin), fun q => hQ hv0 ((q δ hv1).trans hjoin.symm)⟩
  -- at one time the disc without the point is connected
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ O t, ∀ w' ∈ O t, (Q t w ↔ Q t w') := by
    intro t ht w hw w' hw'
    have hpre : IsPreconnected (O t) := by
      by_cases he : ∃ a ∈ ball (0 : ℂ) 1, h t a = x₀
      · obtain ⟨c, hc', hcx⟩ := he
        have : O t = ball (0 : ℂ) 1 \ {c} := Set.ext fun v => and_congr_right fun hv =>
          not_congr ⟨fun e => (hi t ht).1 hv hc' (e.trans hcx.symm), fun e => e ▸ hcx⟩
        exact this ▸ isPreconnected_ball_diff_singleton c
      · push Not at he
        rw [show O t = ball (0 : ℂ) 1 from sep_eq_self_iff_mem_true.2 he]
        exact (convex_ball _ _).isPreconnected
    refine hpre.induction₂ (fun v v' => Q t v ↔ Q t v') (fun v hv => ?_)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hw hw'
    obtain ⟨δ, hδ, hn⟩ := hnear t ht v hv
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds v hδ)] with v' hv'
    exact (hn t ht v' (by simpa using hδ) (by simpa [dist_eq_norm] using hv')).2
  -- and nearby times agree
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (O t).Nonempty := by
    intro t ht
    have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
    by_cases hx : h t 0 = x₀
    · exact ⟨1 / 2, h2, fun e => by
        simpa using (hi t ht).1 (mem_ball_self one_pos) h2 (hx.trans e.symm)⟩
    · exact ⟨0, mem_ball_self one_pos, hx⟩
  have htime : (∀ w ∈ O 0, Q 0 w) ↔ ∀ w ∈ O 1, Q 1 w := by
    refine isPreconnected_Icc.induction₂ (fun t t' => (∀ w ∈ O t, Q t w) ↔ ∀ w ∈ O t', Q t' w)
      (fun t ht => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    obtain ⟨w, hw⟩ := hne t ht
    obtain ⟨δ, hδ, hn⟩ := hnear t ht w hw
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds t hδ), self_mem_nhdsWithin] with t' hd ht'
    obtain ⟨hw', hQw⟩ := hn t' ht' w (by simpa [dist_eq_norm] using hd) (by simpa using hδ)
    exact ⟨fun H v hv => (hslice t' ht' w hw' v hv).1 (hQw.1 (H w hw)),
      fun H v hv => (hslice t ht w hw v hv).1 (hQw.2 (H w hw'))⟩
  have hva : Valid 0 a ρ := ⟨left_mem_Icc.2 zero_le_one, hρ, ha, ha'⟩
  have hsc := discsJoinedIn_scale (T := T \ {x₀}) (d := disc 0 a ρ)
    (hc.comp (f := fun z : ℂ => ((0 : ℝ), a + ρ * z)) (by fun_prop)
      fun z hz => ⟨left_mem_Icc.2 zero_le_one, add_mul_mem_ball hρ ha hz⟩)
    (fun z hz z' hz' e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel
      ((hi 0 hva.1).1 (add_mul_mem_ball hρ ha hz) (add_mul_mem_ball hρ ha hz') e)))
    (fun z hz => ⟨(hi 0 hva.1).2 (add_mul_mem_ball hρ ha hz), ha' z hz⟩) one_pos le_rfl
  simp only [Complex.ofReal_one, one_mul] at hsc
  have hmema : a ∈ O 0 := ⟨mem_ball_zero_iff.2 (by linarith),
    by simpa using ha' 0 (mem_ball_self one_pos)⟩
  have hmemb : b ∈ O 1 := ⟨mem_ball_zero_iff.2 (by linarith),
    by simpa using hb' 0 (mem_ball_self one_pos)⟩
  exact htime.1 (fun w hw => (hslice 0 hva.1 a hmema w hw).1 (hQ hva hsc)) b hmemb τ
    ⟨right_mem_Icc.2 zero_le_one, hτ, hb, hb'⟩

end Avoid

end BorderedFloer.CodeGluing

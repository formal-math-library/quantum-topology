/-
The class of rectangles whose heights tend to zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckClass

/-!
# Rectangles that break beside the first middle vertex

When the height of a rectangle tends to zero its two middle vertices come together at `-1`.
Rectangles that converge on compact sets to a triangle and, magnified at `-1`, to one with these
two vertices, and that break at the four vertices and in the neck between the triangles, have
from some index on the class of a second pair of triangle classes, each obtained from that of its
limit by splicing in discs (Ozsváth and Szabó, §8.4.3).  As at large height, models of the two
parts cut off at the end of the neck are spliced.

## Main results

* `FloerAnalysis.exists_rectangle_class_of_flipped_neck`: the class of the sequence.
-/

open Complex Filter Set Topology HeegaardFloer FloerAnalysis.CloseMaps
open FloerAnalysis.CornerBreaking
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- A retraction onto the part outside the end at `-1`, beyond the depth `d`. -/
theorem exists_endRetraction_side {d : ℝ} (hd : 0 < d) :
    ∃ q : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1),
      (∀ z : Metric.closedBall (0 : ℂ) 1,
        -Real.tanh (π * d) ≤ discHeight ((circleI : ℂ) * z) → q z = z) ∧
      (∀ s t, t ≤ d → q (endPoint circleNegI (-1) (s, t)) = endPoint circleNegI (-1) (s, t)) ∧
      ∀ s t, d ≤ t → ∃ s',
        q (endPoint circleNegI (-1) (s, t)) = endPoint circleNegI (-1) (s', d) := by
  obtain ⟨q, hk, hle, hge⟩ := exists_endRetraction (σ := -1) (Or.inr rfl) hd
  let rot : Circle → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) := fun c =>
    ⟨fun z => ⟨(c : ℂ) * z, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  have hII : (circleNegI : ℂ) * circleI = 1 := by simp [circleI, circleNegI]
  have e : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
      rot circleI (endPoint circleNegI (-1) (s, t)) = endPoint 1 (-1) (s, t) ∧
        rot circleNegI (endPoint 1 (-1) (s, t)) = endPoint circleNegI (-1) (s, t) := fun s t => by
    constructor <;> refine Subtype.ext ?_
    · simp [rot, endPoint, circleI, circleNegI, ← mul_assoc]
    · simp [rot, endPoint]
  refine ⟨(rot circleNegI).comp (q.comp (rot circleI)), fun z hz => ?_, fun s t ht => ?_,
    fun s t ht => ?_⟩
  · simp only [ContinuousMap.comp_apply]
    rw [hk _ (by rw [neg_one_mul, neg_le]; exact hz)]
    exact Subtype.ext (by simp [rot, ← mul_assoc, hII])
  · simp only [ContinuousMap.comp_apply]
    rw [(e s t).1, hle s t ht, (e s t).2]
  · obtain ⟨s', h⟩ := hge s t ht
    refine ⟨s', ?_⟩
    simp only [ContinuousMap.comp_apply]
    rw [(e s t).1, h, (e s' d).2]

/-- On a compact set away from `-1` the retractions are eventually the identity. -/
theorem eventually_endRetraction_side_eq {e : ℕ → ℝ} (he : Tendsto e atTop atTop)
    {q : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hq : ∀ n (z : Metric.closedBall (0 : ℂ) 1),
      -Real.tanh (π * e n) ≤ discHeight ((circleI : ℂ) * z) → q n z = z)
    {K : Set (Metric.closedBall (0 : ℂ) 1)} (hK : IsCompact K) (hKv : ∀ z ∈ K, (z : ℂ) ≠ -1) :
    ∀ᶠ n in atTop, ∀ z ∈ K, q n z = z := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
    ((continuous_discHeight.comp (continuous_const.mul continuous_subtype_val)).continuousOn
      (f := fun z : Metric.closedBall (0 : ℂ) 1 => discHeight ((circleI : ℂ) * (z : ℂ))))
  have hlt : -1 < discHeight ((circleI : ℂ) * (z₀ : ℂ)) := by
    have h := mul_discHeight_lt_one (σ := -1) (Or.inr rfl)
      (z := ⟨(circleI : ℂ) * z₀, mem_closedBall_zero_iff.2 (by
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact mem_closedBall_zero_iff.1 z₀.2)⟩) (fun e' => hKv z₀ hz₀ ?_)
    · simp only at h
      linarith
    · have e'' : Complex.I * (z₀ : ℂ) = -Complex.I := by simpa [circleI] using e'
      exact mul_left_cancel₀ I_ne_zero (e''.trans (mul_neg_one I).symm)
  set m := max 0 (-discHeight ((circleI : ℂ) * (z₀ : ℂ)))
  have hm : m ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt one_pos (by linarith)⟩
  filter_upwards [he.eventually_ge_atTop (Real.artanh m / π)] with n hn z hz
  refine hq n z ((neg_le.2 ((le_max_right 0 _).trans ?_)).trans (hmin hz))
  have h := tanh_pi_mul_le hn
  rwa [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_artanh hm] at h

variable {X : Type*} [MetricSpace X] {f g : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
  {Ta Tb Tc Td : Set X} {U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)}
  {x y z v x' y' z' v' w₁ w₂ : X}

/-- **The class of a rectangle that breaks beside `-1`.**  From some index on the rectangles have
the class of a second pair: a triangle class got from that of `U₁` by splicing in the discs at
the two middle vertices and of the neck, and one got from that of `U₂` by splicing in the discs at
the other two.  Without discs the magnified rectangles `g n` are uniformly near `U₁` up to the
time `d n` of the neck, and the rectangles are near `U₂` beyond it. -/
theorem exists_rectangle_class_of_flipped_neck [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    {h R : ℕ → ℝ} (hpos : ∀ n, 0 < h n) (hR : ∀ n, 0 < R n)
    (hdual : ∀ n, 1 / Real.cosh (π * R n) = Real.tanh (π * h n))
    (hf : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n)) Ta Tb Tc Td x y z v) (f n))
    (hshift : ∀ n s t, f n (endPoint circleNegI (-1) (s, R n - t)) = g n (endPoint 1 1 (s, t)))
    (hU₁ : IsWhitneyTriangle Tb Tc Td y' z' w₁ U₁) (hU₂ : IsWhitneyTriangle Ta Tb Td x' w₂ v' U₂)
    (hloc₁ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {q | (q : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(g n)) U₁ atTop K)
    (hloc₂ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {q | (q : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U₂ atTop K)
    {Line₁ Line₂ Line₃ Line₄ Line₅ : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} (ha : 0 < a)
    (hc₁ : Chain Line₁ (fun n => endSlice 1 (-1) (g n)) (fun _ => a)
      (ContinuousMap.const _ y') (ContinuousMap.const _ y))
    (hc₂ : Chain Line₂ (fun n => endSlice circleNegI (-1) (g n)) (fun _ => a)
      (ContinuousMap.const _ z') (ContinuousMap.const _ z))
    (hc₃ : Chain Line₃ (fun n => endSlice 1 (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ x') (ContinuousMap.const _ x))
    (hc₄ : Chain Line₄ (fun n => endSlice 1 1 (f n)) (fun _ => a)
      (ContinuousMap.const _ v') (ContinuousMap.const _ v))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) (hd' : Tendsto (fun n => R n - d n) atTop atTop)
    (hnear : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (R n - L),
      dist (endSlice 1 1 (g n) t) (ContinuousMap.const _ w₂) ≤ δ)
    (hc₅ : Chain Line₅ (fun n t => endSlice 1 1 (g n) (min t (d n))) (fun _ => a)
      (ContinuousMap.const _ w₁) (ContinuousMap.const _ w₂))
    (hL₁ : ∀ w, Line₁ w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line₂ w → ∃ D p p', IsWhitneyDisk Tc Td p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line₃ w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₄ : ∀ w, Line₄ w → ∃ D p p', IsWhitneyDisk Ta Td p p' D ∧ endSlice 1 1 D = w)
    (hL₅ : ∀ w, Line₅ w → ∃ D p p', IsWhitneyDisk Tb Td p p' D ∧ endSlice 1 1 D = w)
    (R₁ : ℕ → ∀ p q m : X, TriangleClass Tb Tc Td p q m → Prop)
    (hR₁ : R₁ 0 y' z' w₁ (Quot.mk _ ⟨U₁, hU₁⟩))
    (h₁ : ∀ b p p' q m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc p p' D) c, Line₁ (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ p') →
        R₁ b p' q m c → R₁ (b + 1) p q m (spliceFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tc Td q q' D) c, Line₂ (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ q') →
        R₁ b p q' m c → R₁ (b + 1) p q m (spliceSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₅ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Td m' m D) c, Line₅ (endSlice 1 1 D) → (∃ ζ, D ζ ≠ m') →
        R₁ b p q m' c → R₁ (b + 1) p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩)))
    (R₂ : ℕ → ∀ p q m : X, TriangleClass Ta Tb Td p q m → Prop)
    (hR₂ : R₂ 0 x' w₂ v' (Quot.mk _ ⟨U₂, hU₂⟩))
    (h₃ : ∀ b p p' q m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line₃ (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ p') →
        R₂ b p' q m c → R₂ (b + 1) p q m (spliceFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₄ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Td m' m D) c, Line₄ (endSlice 1 1 D) → (∃ ζ, D ζ ≠ m') →
        R₂ b p q m' c → R₂ (b + 1) p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩))) :
    ∃ (b₁ : ℕ) (c₁ : TriangleClass Tb Tc Td y z w₂) (b₂ : ℕ)
      (c₂ : TriangleClass Ta Tb Td x w₂ v), R₁ b₁ y z w₂ c₁ ∧ R₂ b₂ x w₂ v c₂ ∧
      (∀ᶠ n in atTop, rectangleClassAt (tanh_heights (hpos n)) (f n) (hf n) =
        spliceSecondPair c₁ c₂) ∧
      (b₁ = 0 → ∀ δ > 0, ∀ᶠ n in atTop, ∀ s t, t ≤ d n →
        dist (g n (endPoint 1 1 (s, t))) (U₁ (endPoint 1 1 (s, t))) ≤ δ) ∧
      (b₂ = 0 → ∀ δ > 0, ∀ᶠ n in atTop, ∀ s u, u ≤ R n - d n →
        dist (f n (endPoint circleNegI (-1) (s, u))) (U₂ (endPoint circleNegI (-1) (s, u)))
          ≤ δ) := by
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  set d₁ : ℕ → ℝ := fun n => max (d n) 1 with hd₁
  set e₂ : ℕ → ℝ := fun n => max (R n - d n) 1 with he₂
  choose q₁ hq₁k hq₁le hq₁ge using fun n =>
    exists_endRetraction hp (d := d₁ n) (one_pos.trans_le (le_max_right _ _))
  choose q₂ hq₂k hq₂le hq₂ge using fun n =>
    exists_endRetraction_side (d := e₂ n) (one_pos.trans_le (le_max_right _ _))
  have hd₁t : Tendsto d₁ atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hd
  have he₂t : Tendsto e₂ atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hd'
  set g₁ : ℕ → C(Metric.closedBall (0 : ℂ) 1, X) := fun n => (g n).comp (q₁ n)
  set f₂ : ℕ → C(Metric.closedBall (0 : ℂ) 1, X) := fun n => (f n).comp (q₂ n)
  -- the band
  have hband : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (R n - L), ∀ s,
      dist (g n (endPoint 1 1 (s, t))) w₂ ≤ δ := fun δ hδ => by
    obtain ⟨L, hL⟩ := hnear δ hδ
    exact ⟨L, hL.mono fun n hn t ht s => (ContinuousMap.dist_apply_le_dist
      (f := endSlice 1 1 (g n) t) (g := ContinuousMap.const _ w₂) s).trans (hn t ht)⟩
  have heq : ∀ {F G : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} (r : Circle) (σ : ℝ),
      (∀ᶠ n in atTop, ∀ s t, a ≤ t → F n (endPoint r σ (s, t)) = G n (endPoint r σ (s, t))) →
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ t, a ≤ t →
        dist (endSlice r σ (F n) t) (endSlice r σ (G n) t) ≤ δ := fun r σ he δ hδ =>
    he.mono fun n hn t ht => (ContinuousMap.dist_le hδ.le).2 fun s => by
      rw [show endSlice r σ _ t s = _ from hn s t ht]
      exact (dist_self _).trans_le hδ.le
  -- the models of the magnified part
  obtain ⟨b₁, c₁, hc₁R, ⟨M₁, hM₁, hM₁f⟩, hnil₁, -⟩ := exists_models_of_chains (f := g₁) hU₁
    (fun K hK hKd => (hloc₁ K hK hKd).congr ((eventually_endRetraction_eq hp hd₁t hq₁k hK
      fun q hq e => disjoint_left.1 hKd hq (by simp [e])).mono fun n hn q hq => by
        change g n q = g n (q₁ n q)
        rw [hn q hq]))
    ha (hc₁.of_close (heq (F := g₁) (G := g) 1 (-1) (Eventually.of_forall fun n s t ht =>
      congrArg (g n) (hq₁k n _ (by
        have e := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) (-1) s t).2
        rw [Circle.coe_one, one_mul] at e
        rw [one_mul, e]
        exact tanh_pi_mul_le (by linarith [le_max_right (d n) 1])))))
      (Eventually.of_forall fun _ => le_rfl))
    (hc₂.of_close (heq (F := g₁) (G := g) circleNegI (-1)
      ((eventually_endRetraction_eq_side hp ha hd₁t hq₁k).mono
      fun n hn s t ht => congrArg (g n) (hn s t ht))) (Eventually.of_forall fun _ => le_rfl))
    (hc₅.of_close (γ' := fun n => endSlice 1 1 (g₁ n)) (fun δ hδ => by
      obtain ⟨L, hL⟩ := hband (δ / 2) (half_pos hδ)
      filter_upwards [hL, hd.eventually_ge_atTop 1, hd'.eventually_ge_atTop L] with n hn h1 hb t _
      refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
      change dist (g n (q₁ n (endPoint 1 1 (s, t)))) (g n (endPoint 1 1 (s, min t (d n)))) ≤ δ
      have hdn : d₁ n = d n := max_eq_left h1
      rcases le_total t (d n) with ht | ht
      · rw [min_eq_left ht, hq₁le n s t (ht.trans_eq hdn.symm), dist_self]
        exact hδ.le
      · obtain ⟨s', e⟩ := hq₁ge n s t (hdn.trans_le ht)
        rw [min_eq_right ht, e, hdn]
        have hmem : d n ∈ Icc (d n) (R n - L) := ⟨le_rfl, by linarith⟩
        exact (dist_triangle_right _ _ w₂).trans ((add_le_add (hn _ hmem s') (hn _ hmem s)).trans
          (add_halves δ).le)) (Eventually.of_forall fun _ => le_rfl))
    hL₁ hL₂ hL₅ R₁ hR₁ h₁ h₂ h₅
  -- the models of the other part
  have hlow : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ u, L ≤ u → ∀ s,
      dist (f₂ n (endPoint circleNegI (-1) (s, u))) w₂ ≤ δ := fun δ hδ => by
    obtain ⟨L, hL⟩ := hband δ hδ
    refine ⟨L, ?_⟩
    filter_upwards [hL, hd'.eventually_ge_atTop (max 1 L)] with n hn hb u hu s
    have hen : e₂ n = R n - d n := max_eq_left ((le_max_left _ _).trans hb)
    have hback : ∀ s' u', f n (endPoint circleNegI (-1) (s', u')) =
        g n (endPoint 1 1 (s', R n - u')) := fun s' u' => by rw [← hshift, sub_sub_cancel]
    change dist (f n (q₂ n _)) w₂ ≤ δ
    rcases le_total u (e₂ n) with hu' | hu'
    · rw [hq₂le n s u hu', hback]
      exact hn _ ⟨by linarith, by linarith⟩ s
    · obtain ⟨s', e⟩ := hq₂ge n s u hu'
      rw [e, hback, hen]
      exact hn _ ⟨by linarith, by linarith [le_max_right 1 L]⟩ s'
  have hkeep₂ : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᶠ n in atTop, ∀ s t, a ≤ t →
      q₂ n (endPoint 1 σ (s, t)) = endPoint 1 σ (s, t) := fun σ hσ => by
    set b := Real.tanh (π * a)
    have hb : 0 < b := by simpa using strictMono_tanh (mul_pos Real.pi_pos ha)
    have hK : IsCompact
        {z : Metric.closedBall (0 : ℂ) 1 | b ≤ σ * discHeight (z : ℂ)} :=
      (isClosed_le continuous_const
        (continuous_const.mul (continuous_discHeight.comp continuous_subtype_val))).isCompact
    refine (eventually_endRetraction_side_eq he₂t hq₂k hK fun z hz e => ?_).mono
      fun n hn s t ht => hn _ ?_
    · simp only [mem_ofPred_eq, e] at hz
      simp [discHeight] at hz
      linarith
    · have e := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) σ s t).2
      rw [Circle.coe_one, one_mul] at e
      rw [mem_ofPred_eq, e]
      rcases hσ with rfl | rfl <;> simpa [Real.tanh_neg] using tanh_pi_mul_le ht
  obtain ⟨b₂, c₂, hc₂R, ⟨M₂, hM₂, hM₂f⟩, hnil₂, -⟩ := exists_models_of_chains (f := f₂)
    (Line₁ := Line₃) (Line₂ := fun _ => False) (Line₃ := Line₄) hU₂
    (fun K hK hKd => (hloc₂ K hK hKd).congr ((eventually_endRetraction_side_eq he₂t hq₂k hK
      fun q hq e => disjoint_left.1 hKd hq (by simp [e])).mono fun n hn q hq => by
        change f n q = f n (q₂ n q)
        rw [hn q hq]))
    ha (hc₃.of_close (heq (F := f₂) (G := f) 1 (-1) ((hkeep₂ (-1) (Or.inr rfl)).mono
      fun n hn s t ht => congrArg (f n) (hn s t ht))) (Eventually.of_forall fun _ => le_rfl))
    (Chain.nil fun δ hδ => by
      obtain ⟨L, hL⟩ := hlow δ hδ
      exact ⟨L, hL.mono fun n hn t ht => (ContinuousMap.dist_le hδ.le).2
        fun s => hn t (by linarith) s⟩)
    (hc₄.of_close (heq (F := f₂) (G := f) 1 1 ((hkeep₂ 1 hp).mono
      fun n hn s t ht => congrArg (f n) (hn s t ht))) (Eventually.of_forall fun _ => le_rfl))
    hL₃ (fun _ h => h.elim) hL₄ R₂ hR₂ h₃ (fun _ _ _ _ _ _ _ _ h => h.elim) h₄
  refine ⟨b₁, c₁, b₂, c₂, hc₁R, hc₂R, ?_, fun hb δ hδ => ?_, fun hb δ hδ => ?_⟩
  rotate_left
  · filter_upwards [Metric.tendstoUniformly_iff.1 (hnil₁ hb) δ hδ] with n hn s t ht
    have h1 := (hn (endPoint 1 1 (s, t))).le
    change dist _ (g n (q₁ n _)) ≤ δ at h1
    rw [hq₁le n s t (ht.trans (le_max_left _ _)), dist_comm] at h1
    exact h1
  · filter_upwards [Metric.tendstoUniformly_iff.1 (hnil₂ hb) δ hδ] with n hn s u hu
    have h1 := (hn (endPoint circleNegI (-1) (s, u))).le
    change dist _ (f n (q₂ n _)) ≤ δ at h1
    rw [hq₂le n s u (hu.trans (le_max_left _ _)), dist_comm] at h1
    exact h1
  -- the spliced models are close to the rectangles
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_uniformity_dist.1
    (show N ∈ uniformity X by
      rw [← nhdsSet_diagonal_eq_uniformity]
      exact hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by
        obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = q₂ := hq
        exact hdiag q₁)
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨L, hL⟩ := hband (ε / 8) hδ
  obtain ⟨L', hL'⟩ := hlow (ε / 8) hδ
  filter_upwards [hL, hL', hM₁f (ε / 8) hδ, hM₂f (ε / 8) hδ, hd.eventually_ge_atTop 1,
    hd'.eventually_ge_atTop (4 + 2 * |L| + 2 * |L'|)] with n hbn hln hn₁ hn₂ hdn hgap
  obtain ⟨hMt₁, hMc₁⟩ := hM₁ n
  obtain ⟨hMt₂, hMc₂⟩ := hM₂ n
  set D := (R n - d n) / 2 with hD
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ : D + 1 ≤ R n - d n ∧ L ≤ D - 1 ∧ L' ≤ D - 1 ∧
      D + 1 ≤ R n ∧ 1 ≤ D := by
    have := le_abs_self L
    have := le_abs_self L'
    have := abs_nonneg L
    have := abs_nonneg L'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨α, φ, ψ, hk, -, hφ, hsp⟩ := exists_isIncomingNeck_isSplicedEnd (X := X)
    (ρ := circleI) (r := circleNegI) (by simp [circleI, circleNegI]) hD5 (R n)
  set k := Real.tanh (π * (R n / 2)) with hk_def
  have hkk : shiftParam (R n) = -k := by
    rw [shiftParam, hk_def, show π * R n / 2 = π * (R n / 2) by ring]
  have hco : translationCoheight k = Real.tanh (π * h n) := by
    rw [← hdual n, translationCoheight, hk_def, Real.tanh_eq_sinh_div_cosh,
      show π * R n = 2 * (π * (R n / 2)) by ring, Real.cosh_two_mul]
    have hc := Real.cosh_pos (π * (R n / 2))
    have hsq := Real.cosh_sq_sub_sinh_sq (π * (R n / 2))
    generalize π * (R n / 2) = X at hc hsq ⊢
    field_simp
    linear_combination hsq
  have hneck : IsSecondPairNeck k α φ ψ := by
    refine ⟨⟨?_, Real.tanh_lt_one _⟩, hk, fun t => hkk ▸ (hφ t).1,
      fun t ht => hkk ▸ (hφ t).2 ?_⟩
    · simpa using strictMono_tanh (show (0 : ℝ) < π * (R n / 2) from
        mul_pos Real.pi_pos (half_pos (hR n)))
    · refine ht.2.trans ?_
      rw [hk_def, translationHeight_tanh, show 2 * (π * (R n / 2)) = π * R n by ring, mul_neg,
        Real.tanh_neg]
      exact neg_le_neg (tanh_pi_mul_le hD4)
  have hn' := hneck.fits.eq_node (boundaryIn_triangleBoundary.2 hMt₁)
    (boundaryIn_triangleBoundary.2 hMt₂)
  have hMb := hneck.boundaryIn hMt₁ hMt₂ hn'
  have hs := hsp (M₁ n) (M₂ n) hn'
  rw [← hMc₁, ← hMc₂, spliceSecondPair_eq hneck hMt₁ hMt₂, IsSecondPairNeck.classOf]
  set M := (hk.pinch circleI circleNegI).splice (M₁ n) (M₂ n) hn'
  have hMb' : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n)) Ta Tb Tc Td x y z v) M := by
    rw [← hco]; exact hMb
  refine Eq.trans (rectangleClassAt_eq_of_close hN (tanh_heights (hpos n)) (hf n) hMb'
    fun p => hεN ?_) (rectangleClassAt_congr (tanh_heights (hpos n))
      (translationHeights_admissible hneck.mem).2 hMb' hMb rfl hco.symm rfl)
  by_cases hp1 : (p : ℂ) = -1
  · have hn1 : ‖(p : ℂ)‖ = 1 := by rw [hp1, norm_neg, norm_one]
    rw [(hf n p hn1).2.1 (by simp [hp1]) (by simp [hp1]),
      (hMb' p hn1).2.1 (by simp [hp1]) (by simp [hp1]), dist_self]
    exact hε
  by_cases hp1' : (p : ℂ) = 1
  · have he1 : (p : ℂ) ≠ (circleNegI : ℂ) * (((-1 : ℝ) : ℂ) * I) := by
      simp [hp1', circleNegI]
      norm_num
    rw [hs.outside _ he1 ?_]
    · have h2 := hn₂ p
      change dist (f n (q₂ n p)) _ ≤ _ at h2
      rw [hq₂k n p ?_] at h2
      · linarith
      rw [hp1']
      simp [discHeight, circleI]
      norm_num
      linarith [Real.neg_one_lt_tanh (π * e₂ n)]
    rintro ⟨⟨s', t'⟩, ⟨-, -⟩, heq'⟩
    have hh' := congrArg (fun q : Metric.closedBall (0 : ℂ) 1 =>
      discHeight ((circleI : ℂ) * (q : ℂ))) heq'
    have e : ((circleI : Circle) : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
    simp only [(discHeight_endPoint e _ _ _).2, hp1'] at hh'
    simp [discHeight, circleI] at hh'
    linarith [Real.tanh_lt_one (π * t'), Real.neg_one_lt_tanh (π * t'), hh']
  obtain ⟨s, t, rfl⟩ := exists_endPoint_eq circleNegI (σ := -1) (Or.inr rfl) (z := p)
    (by simpa [circleNegI] using hp1) (by simpa [circleNegI] using hp1')
  have hd₁n : d₁ n = d n := max_eq_left hdn
  have he₂n : e₂ n = R n - d n := max_eq_left (by linarith [abs_nonneg L, abs_nonneg L'])
  -- in the neck both models of the magnified part are near the common point
  have hM₁w : ∀ s u, d n ≤ u → dist (M₁ n (endPoint 1 1 (s, u))) w₂ ≤ ε / 4 := fun s u hu => by
    obtain ⟨s', e⟩ := hq₁ge n s u (hd₁n.trans_le hu)
    have h2 : dist (g₁ n (endPoint 1 1 (s, u))) w₂ ≤ ε / 8 := by
      change dist (g n (q₁ n _)) w₂ ≤ _
      rw [e, hd₁n]
      exact hbn _ ⟨le_rfl, by linarith⟩ s'
    linarith [dist_triangle_left (M₁ n (endPoint 1 1 (s, u))) w₂ (g₁ n (endPoint 1 1 (s, u))),
      hn₁ (endPoint 1 1 (s, u))]
  rcases le_or_gt t (D - 1) with ht₁ | ht₁
  · rw [hs.outside _ (by simpa [circleNegI] using hp1) ?_]
    · have h2 := hn₂ (endPoint circleNegI (-1) (s, t))
      change dist (f n (q₂ n _)) _ ≤ _ at h2
      rw [hq₂le n s t (by linarith)] at h2
      linarith
    rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, heq'⟩
    have hh' := congrArg (fun q : Metric.closedBall (0 : ℂ) 1 =>
      discHeight ((circleI : ℂ) * (q : ℂ))) heq'
    have e : ((circleI : Circle) : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
    simp only [(discHeight_endPoint e _ _ _).2] at hh'
    have := mul_left_cancel₀ Real.pi_ne_zero (strictMono_tanh.injective hh')
    linarith [show D - 1 < t' from ht']
  rcases le_or_gt t (D + 1) with ht₂ | ht₂
  · have hmid : dist (M (endPoint circleNegI (-1) (s, t))) w₂ ≤ ε / 4 := by
      refine (ContinuousMap.dist_apply_le_dist (f := endSlice circleNegI (-1) M t)
        (g := ContinuousMap.const _ w₂) s).trans (hs.middle (ContinuousMap.const _ w₂) (ε / 4)
        (fun u hu => (ContinuousMap.dist_le (by positivity)).2 fun s' => ?_)
        (fun u hu => ?_) t ⟨ht₁.le, ht₂⟩)
      · change dist (M₂ n (endPoint circleNegI (-1) (s', u))) w₂ ≤ ε / 4
        linarith [dist_triangle_left (M₂ n (endPoint circleNegI (-1) (s', u))) w₂
          (f₂ n (endPoint circleNegI (-1) (s', u))), hn₂ (endPoint circleNegI (-1) (s', u)),
          hln u (by linarith) s']
      rw [← neg_neg u, endSlice_neg 1 (-1) (M₁ n) (-u), neg_neg (1 : ℝ)]
      exact (ContinuousMap.dist_le (by positivity)).2 fun s' => hM₁w s' (-u) (by linarith)
    have hb := hbn (R n - t) ⟨by linarith, by linarith⟩ s
    rw [← hshift n s (R n - t), sub_sub_cancel] at hb
    linarith [dist_triangle_right (f n (endPoint circleNegI (-1) (s, t)))
      (M (endPoint circleNegI (-1) (s, t))) w₂]
  · rw [show M (endPoint circleNegI (-1) (s, t)) = endSlice 1 (-1) (M₁ n) (t - R n) s from
      congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c s) (hs.far t ht₂.le)]
    rw [← neg_neg (t - R n), endSlice_neg 1 (-1) (M₁ n) (-(t - R n)), neg_sub, neg_neg (1 : ℝ),
      show t = R n - (R n - t) by ring, hshift]
    set u := R n - t with hu
    change dist (g n (endPoint 1 1 (s, u))) (M₁ n (endPoint 1 1 (s, R n - (R n - u)))) < ε
    rw [sub_sub_cancel]
    rcases le_total u (d n) with hud | hud
    · have h1 := hn₁ (endPoint 1 1 (s, u))
      change dist (g n (q₁ n _)) _ ≤ _ at h1
      rw [hq₁le n s u (hud.trans_eq hd₁n.symm)] at h1
      linarith
    · linarith [dist_triangle_right (g n (endPoint 1 1 (s, u))) (M₁ n (endPoint 1 1 (s, u))) w₂,
        hbn u ⟨hud, by linarith⟩ s, hM₁w s u hud]

end FloerAnalysis

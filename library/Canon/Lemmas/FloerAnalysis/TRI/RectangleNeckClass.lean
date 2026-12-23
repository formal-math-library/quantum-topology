/-
The class of rectangles whose heights tend to infinity.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EndRetraction
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChainClass
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairClose

/-!
# Rectangles that break in the middle

Rectangles whose heights tend to infinity, which converge on compact sets to a triangle and, read
from the upper puncture, to a second one, and which break at the four vertices and in the neck
between the triangles, have from some index on the class of a pair of triangle classes, each
obtained from that of its limit by splicing in discs (Ozsváth and Szabó, §8.4.3).  The maps cut off
at the end of the neck have models that are triangles; spliced, these are close to the rectangles.
A part into which no disc is spliced is uniformly near its limit up to the end of the neck.

## Main results

* `FloerAnalysis.CornerBreaking.Chain.of_close`: a chain passes to paths that come uniformly close.
* `FloerAnalysis.exists_rectangle_class_of_neck`: the class of the sequence.
-/

open Complex Filter Set Topology HeegaardFloer FloerAnalysis.CloseMaps
open FloerAnalysis.CornerBreaking
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- A chain passes to paths that come uniformly close to the given ones after a time. -/
theorem CornerBreaking.Chain.of_close {P : Type*} [MetricSpace P] {Line : (ℝ → P) → Prop}
    {γ γ' : ℕ → ℝ → P} {a₀ : ℝ}
    (hclose : ∀ δ > 0, ∀ᶠ n in atTop, ∀ t, a₀ ≤ t → dist (γ' n t) (γ n t) ≤ δ)
    {a : ℕ → ℝ} {g g' : P} (h : Chain Line γ a g g') :
    (∀ᶠ n in atTop, a₀ ≤ a n) → Chain Line γ' a g g' := by
  induction h with
  | @nil a g h =>
    intro ha
    refine .nil fun δ hδ => ?_
    obtain ⟨L, hL⟩ := h (δ / 2) (half_pos hδ)
    refine ⟨max L 0, ?_⟩
    filter_upwards [hL, hclose (δ / 2) (half_pos hδ), ha] with n hn hn' han t ht
    linarith [dist_triangle (γ' n t) (γ n t) g, hn t
        ((add_le_add le_rfl (le_max_left L 0)).trans ht),
      hn' t ((le_add_of_le_of_nonneg han (le_max_right L 0)).trans ht)]
  | @cons a τ g g₁ g' w hτ hw hne hbot htop hlim hgap _ ih =>
    intro ha
    have haτ : ∀ᶠ n in atTop, a₀ ≤ τ n := by
      filter_upwards [ha, hτ.eventually_ge_atTop 0] with n h1 h2
      exact h1.trans (sub_nonneg.1 h2)
    refine .cons hτ hw hne hbot htop (fun L δ hδ => ?_) (fun δ hδ => ?_) (ih haτ)
    · filter_upwards [hlim L (δ / 2) (half_pos hδ), hclose (δ / 2) (half_pos hδ), ha,
        hτ.eventually_ge_atTop L] with n hn hn' han hb t ht
      linarith [dist_triangle (γ' n (τ n + t)) (γ n (τ n + t)) (w t), hn t ht,
        hn' (τ n + t) (by linarith [ht.1])]
    · obtain ⟨L, hL⟩ := hgap (δ / 2) (half_pos hδ)
      refine ⟨max L 0, ?_⟩
      filter_upwards [hL, hclose (δ / 2) (half_pos hδ), ha] with n hn hn' han t ht ht'
      linarith [dist_triangle (γ' n t) (γ n t) g,
        hn t ((add_le_add le_rfl (le_max_left L 0)).trans ht)
            (ht'.trans (sub_le_sub le_rfl (le_max_left L 0))),
        hn' t ((le_add_of_le_of_nonneg han (le_max_right L 0)).trans ht)]

/-- Away from the vertex the height of an end is less than one. -/
theorem mul_discHeight_lt_one {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : Metric.closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) ≠ σ * I) : σ * discHeight (z : ℂ) < 1 := by
  by_cases hz' : (z : ℂ) = -(σ * I)
  · rw [hz']
    rcases hσ with rfl | rfl <;> simp [discHeight_I, discHeight_neg_I]
  obtain ⟨s, t, e⟩ := exists_endPoint_eq 1 hσ (z := z) (by simpa using hz) (by simpa using hz')
  have h := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) σ s t).2
  rw [Circle.coe_one, one_mul, e] at h
  rw [h]
  rcases hσ with rfl | rfl <;> simp [Real.tanh_lt_one, Real.tanh_neg]

/-- On a compact set away from the vertex the retractions are eventually the identity. -/
theorem eventually_endRetraction_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop)
    {q : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hq : ∀ n (z : Metric.closedBall (0 : ℂ) 1),
      σ * discHeight (z : ℂ) ≤ Real.tanh (π * d n) → q n z = z)
    {K : Set (Metric.closedBall (0 : ℂ) 1)} (hK : IsCompact K) (hKv : ∀ z ∈ K, (z : ℂ) ≠ σ * I) :
    ∀ᶠ n in atTop, ∀ z ∈ K, q n z = z := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne
    ((continuous_const.mul (continuous_discHeight.comp continuous_subtype_val)).continuousOn
      (f := fun z : Metric.closedBall (0 : ℂ) 1 => σ * discHeight (z : ℂ)))
  set m := max 0 (σ * discHeight (z₀ : ℂ))
  have hm : m ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt one_pos (mul_discHeight_lt_one hσ (hKv z₀ hz₀))⟩
  filter_upwards [hd.eventually_ge_atTop (Real.artanh m / π)] with n hn z hz
  refine hq n z ((hmax hz).trans ((le_max_right 0 _).trans ?_))
  have h := tanh_pi_mul_le hn
  rwa [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_artanh hm] at h

/-- The times after `a` of the side end avoid the two ends of the strip. -/
theorem eventually_endRetraction_eq_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a : ℝ} (ha : 0 < a)
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    {q : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hq : ∀ n (z : Metric.closedBall (0 : ℂ) 1),
      σ * discHeight (z : ℂ) ≤ Real.tanh (π * d n) → q n z = z) :
    ∀ᶠ n in atTop, ∀ s t, a ≤ t →
      q n (endPoint circleNegI (-1) (s, t)) = endPoint circleNegI (-1) (s, t) := by
  set b := Real.tanh (π * a)
  have hb : 0 < b := by simpa using strictMono_tanh (mul_pos Real.pi_pos ha)
  have hK : IsCompact
      {z : Metric.closedBall (0 : ℂ) 1 | discHeight ((circleI : ℂ) * (z : ℂ)) ≤ -b} :=
    (isClosed_le (continuous_discHeight.comp (continuous_const.mul continuous_subtype_val))
      continuous_const).isCompact
  refine (eventually_endRetraction_eq hσ hd hq hK fun z hz e => ?_).mono
    fun n hn s t ht => hn _ ?_
  · simp only [mem_ofPred_eq, e, circleI] at hz
    rcases hσ with rfl | rfl <;> simp [discHeight] at hz <;> exact hb.not_ge hz
  · have h := (discHeight_endPoint (ρ := circleI) (r := circleNegI)
      (by simp [circleI, circleNegI]) (-1) s t).2
    rw [mem_ofPred_eq, h, neg_one_mul, mul_neg, Real.tanh_neg, neg_le_neg_iff]
    exact tanh_pi_mul_le ht

variable {X : Type*} [MetricSpace X] {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
  {Ta Tb Tc Td : Set X} {U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)}
  {x y z v x' y' z' v' w₁ w₂ : X}

/-- **The class of a rectangle that breaks in the middle.**  From some index on the rectangles
have the class of a pair: a triangle class got from that of `U₁` by splicing in the discs at the
two lower vertices and of the neck, and one got from that of `U₂` by splicing in the discs at the
two upper vertices.  Without discs the rectangles are uniformly near `U₁` up to the end `d n` of
the neck, and near `U₂` beyond it. -/
theorem exists_rectangle_class_of_neck [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (hf : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n)) Ta Tb Tc Td x y z v) (f n))
    (hU₁ : IsWhitneyTriangle Ta Tb Tc x' y' w₁ U₁) (hU₂ : IsWhitneyTriangle Ta Tc Td w₂ z' v' U₂)
    (hloc₁ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {q | (q : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U₁ atTop K)
    (hloc₂ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {q | (q : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑((f n).comp (diskShift (h n)))) U₂ atTop K)
    {Line₁ Line₂ Line₃ Line₄ Line₅ : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} (ha : 0 < a)
    (hc₁ : Chain Line₁ (fun n => endSlice 1 (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ x') (ContinuousMap.const _ x))
    (hc₂ : Chain Line₂ (fun n => endSlice circleNegI (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ y') (ContinuousMap.const _ y))
    (hc₃ : Chain Line₃ (fun n => endSlice circleNegI (-1) ((f n).comp (diskShift (h n))))
      (fun _ => a) (ContinuousMap.const _ z') (ContinuousMap.const _ z))
    (hc₄ : Chain Line₄ (fun n => endSlice 1 1 ((f n).comp (diskShift (h n))))
      (fun _ => a) (ContinuousMap.const _ v') (ContinuousMap.const _ v))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) (hd' : Tendsto (fun n => h n - d n) atTop atTop)
    (hnear : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (h n - L),
      dist (endSlice 1 1 (f n) t) (ContinuousMap.const _ w₂) ≤ δ)
    (hc₅ : Chain Line₅ (fun n t => endSlice 1 1 (f n) (min t (d n))) (fun _ => a)
      (ContinuousMap.const _ w₁) (ContinuousMap.const _ w₂))
    (hL₁ : ∀ w, Line₁ w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line₂ w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line₃ w → ∃ D p p', IsWhitneyDisk Tc Td p p' D ∧ endSlice 1 (-1) D = w)
    (hL₄ : ∀ w, Line₄ w → ∃ D p p', IsWhitneyDisk Ta Td p p' D ∧ endSlice 1 1 D = w)
    (hL₅ : ∀ w, Line₅ w → ∃ D p p', IsWhitneyDisk Ta Tc p p' D ∧ endSlice 1 1 D = w)
    (R₁ : ℕ → ∀ p q m : X, TriangleClass Ta Tb Tc p q m → Prop)
    (hR₁ : R₁ 0 x' y' w₁ (Quot.mk _ ⟨U₁, hU₁⟩))
    (h₁ : ∀ b p p' q m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line₁ (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ p') →
        R₁ b p' q m c → R₁ (b + 1) p q m (spliceFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line₂ (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ q') →
        R₁ b p q' m c → R₁ (b + 1) p q m (spliceSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₅ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tc m' m D) c, Line₅ (endSlice 1 1 D) → (∃ ζ, D ζ ≠ m') →
        R₁ b p q m' c → R₁ (b + 1) p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩)))
    (R₂ : ℕ → ∀ p q m : X, TriangleClass Ta Tc Td p q m → Prop)
    (hR₂ : R₂ 0 w₂ z' v' (Quot.mk _ ⟨U₂, hU₂⟩))
    (h₃ : ∀ b p q q' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tc Td q q' D) c, Line₃ (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ q') →
        R₂ b p q' m c → R₂ (b + 1) p q m (spliceSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₄ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Td m' m D) c, Line₄ (endSlice 1 1 D) → (∃ ζ, D ζ ≠ m') →
        R₂ b p q m' c → R₂ (b + 1) p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩))) :
    ∃ (b₁ : ℕ) (c₁ : TriangleClass Ta Tb Tc x y w₂) (b₂ : ℕ)
      (c₂ : TriangleClass Ta Tc Td w₂ z v), R₁ b₁ x y w₂ c₁ ∧ R₂ b₂ w₂ z v c₂ ∧
      (∀ᶠ n in atTop, rectangleClassAt (tanh_heights (hpos n)) (f n) (hf n) =
        spliceFirstPair c₁ c₂) ∧
      (b₁ = 0 → ∀ δ > 0, ∀ᶠ n in atTop, ∀ s t, t ≤ d n →
        dist (f n (endPoint 1 1 (s, t))) (U₁ (endPoint 1 1 (s, t))) ≤ δ) ∧
      (b₂ = 0 → ∀ δ > 0, ∀ᶠ n in atTop, ∀ s u, u ≤ h n - d n →
        dist (f n (endPoint 1 1 (s, h n - u))) (U₂ (endPoint 1 (-1) (s, u))) ≤ δ) := by
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  set d₁ : ℕ → ℝ := fun n => max (d n) 1 with hd₁
  set e₂ : ℕ → ℝ := fun n => max (h n - d n) 1 with he₂
  choose q₁ hq₁k hq₁le hq₁ge using fun n =>
    exists_endRetraction hp (d := d₁ n) (one_pos.trans_le (le_max_right _ _))
  choose q₂ hq₂k hq₂le hq₂ge using fun n =>
    exists_endRetraction hm (d := e₂ n) (one_pos.trans_le (le_max_right _ _))
  have hd₁t : Tendsto d₁ atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hd
  have he₂t : Tendsto e₂ atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hd'
  set g : ℕ → C(Metric.closedBall (0 : ℂ) 1, X) := fun n => (f n).comp (diskShift (h n))
  set f₁ : ℕ → C(Metric.closedBall (0 : ℂ) 1, X) := fun n => (f n).comp (q₁ n)
  set f₂ : ℕ → C(Metric.closedBall (0 : ℂ) 1, X) := fun n => (g n).comp (q₂ n)
  -- the band
  have hband : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (h n - L), ∀ s,
      dist (f n (endPoint 1 1 (s, t))) w₂ ≤ δ := fun δ hδ => by
    obtain ⟨L, hL⟩ := hnear δ hδ
    exact ⟨L, hL.mono fun n hn t ht s => (ContinuousMap.dist_apply_le_dist
      (f := endSlice 1 1 (f n) t) (g := ContinuousMap.const _ w₂) s).trans (hn t ht)⟩
  have hshift : ∀ n s u, g n (endPoint 1 (-1) (s, u)) = f n (endPoint 1 1 (s, h n - u)) :=
    fun n s u => by
      have e := congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c s)
        (endSlice_comp_diskShift (-1) (h n) u (f n))
      rwa [show (-1 : ℝ) * u + h n = h n - u by ring] at e
  have heq : ∀ {F G : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} (r : Circle) (σ : ℝ),
      (∀ᶠ n in atTop, ∀ s t, a ≤ t → F n (endPoint r σ (s, t)) = G n (endPoint r σ (s, t))) →
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ t, a ≤ t →
        dist (endSlice r σ (F n) t) (endSlice r σ (G n) t) ≤ δ := fun r σ he δ hδ =>
    he.mono fun n hn t ht => (ContinuousMap.dist_le hδ.le).2 fun s => by
      rw [show endSlice r σ _ t s = _ from hn s t ht]
      exact (dist_self _).trans_le hδ.le
  have hneg : ∀ s t, (1 : ℝ) * discHeight (endPoint 1 (-1) (s, t) : ℂ) = -Real.tanh (π * t) ∧
      (-1 : ℝ) * discHeight (endPoint 1 1 (s, t) : ℂ) = -Real.tanh (π * t) := fun s t => by
    have e₁ := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) (-1) s t).2
    have e₂ := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) 1 s t).2
    rw [Circle.coe_one, one_mul] at e₁ e₂
    rw [e₁, e₂]
    simp [Real.tanh_neg]
  have htanh : ∀ t, 0 ≤ t → ∀ u, (1 : ℝ) ≤ u → -Real.tanh (π * t) ≤ Real.tanh (π * u) :=
    fun t ht u hu => by
      have h1 : 0 ≤ Real.tanh (π * t) := by simpa using tanh_pi_mul_le ht
      have h2 : 0 ≤ Real.tanh (π * u) := by simpa using tanh_pi_mul_le (zero_le_one.trans hu)
      exact neg_le_iff_add_nonneg.2 (add_nonneg h2 h1)
  -- the models of the lower part
  obtain ⟨b₁, c₁, hc₁R, ⟨M₁, hM₁, hM₁f⟩, hnil₁, -⟩ := exists_models_of_chains (f := f₁) hU₁
    (fun K hK hKd => (hloc₁ K hK hKd).congr ((eventually_endRetraction_eq hp hd₁t hq₁k hK
      fun q hq e => disjoint_left.1 hKd hq (by simp [e])).mono fun n hn q hq => by
        change f n q = f n (q₁ n q)
        rw [hn q hq]))
    ha (hc₁.of_close (heq (F := f₁) (G := f) 1 (-1) (Eventually.of_forall fun n s t ht =>
      congrArg (f n)
      (hq₁k n _ (by rw [(hneg s t).1]; exact htanh t (ha.le.trans ht) _ (le_max_right _ _)))))
      (Eventually.of_forall fun _ => le_rfl))
    (hc₂.of_close (heq (F := f₁) (G := f) circleNegI (-1)
      ((eventually_endRetraction_eq_side hp ha hd₁t hq₁k).mono
      fun n hn s t ht => congrArg (f n) (hn s t ht))) (Eventually.of_forall fun _ => le_rfl))
    (hc₅.of_close (γ' := fun n => endSlice 1 1 (f₁ n)) (fun δ hδ => by
      obtain ⟨L, hL⟩ := hband (δ / 2) (half_pos hδ)
      filter_upwards [hL, hd.eventually_ge_atTop 1, hd'.eventually_ge_atTop L] with n hn h1 hb t _
      refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
      change dist (f n (q₁ n (endPoint 1 1 (s, t)))) (f n (endPoint 1 1 (s, min t (d n)))) ≤ δ
      have hdn : d₁ n = d n := max_eq_left h1
      rcases le_total t (d n) with ht | ht
      · rw [min_eq_left ht, hq₁le n s t (ht.trans_eq hdn.symm), dist_self]
        exact hδ.le
      · obtain ⟨s', e⟩ := hq₁ge n s t (hdn.trans_le ht)
        rw [min_eq_right ht, e, hdn]
        have hmem : d n ∈ Icc (d n) (h n - L) := ⟨le_rfl, le_sub_comm.1 hb⟩
        exact (dist_triangle_right _ _ w₂).trans ((add_le_add (hn _ hmem s') (hn _ hmem s)).trans
          (add_halves δ).le)) (Eventually.of_forall fun _ => le_rfl))
    hL₁ hL₂ hL₅ R₁ hR₁ h₁ h₂ h₅
  -- the models of the upper part
  have hlow : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ u, L ≤ u → ∀ s,
      dist (f₂ n (endPoint 1 (-1) (s, u))) w₂ ≤ δ := fun δ hδ => by
    obtain ⟨L, hL⟩ := hband δ hδ
    refine ⟨L, ?_⟩
    filter_upwards [hL, hd'.eventually_ge_atTop (max 1 L)] with n hn hb u hu s
    have hen : e₂ n = h n - d n := max_eq_left ((le_max_left _ _).trans hb)
    change dist (g n (q₂ n _)) w₂ ≤ δ
    rcases le_total u (e₂ n) with hu' | hu'
    · rw [hq₂le n s u hu', hshift]
      exact hn _ ⟨le_sub_comm.1 (hu'.trans_eq hen), sub_le_sub le_rfl hu⟩ s
    · obtain ⟨s', e⟩ := hq₂ge n s u hu'
      rw [e, hshift, hen]
      exact hn _ ⟨le_sub_comm.1 le_rfl, sub_le_sub le_rfl ((le_max_right 1 L).trans hb)⟩ s'
  obtain ⟨b₂, c₂, hc₂R, ⟨M₂, hM₂, hM₂f⟩, hnil₂, -⟩ := exists_models_of_chains (f := f₂)
    (Line₁ := fun _ => False) (Line₂ := Line₃) (Line₃ := Line₄) hU₂
    (fun K hK hKd => (hloc₂ K hK hKd).congr ((eventually_endRetraction_eq hm he₂t hq₂k hK
      fun q hq e => disjoint_left.1 hKd hq (by simp [e])).mono fun n hn q hq => by
        change g n q = g n (q₂ n q)
        rw [hn q hq]))
    ha (Chain.nil fun δ hδ => by
      obtain ⟨L, hL⟩ := hlow δ hδ
      exact ⟨L, hL.mono fun n hn t ht => (ContinuousMap.dist_le hδ.le).2
        fun s => hn t ((le_add_of_nonneg_left ha.le).trans ht) s⟩)
    (hc₃.of_close (heq (F := f₂) (G := g) circleNegI (-1)
      ((eventually_endRetraction_eq_side hm ha he₂t hq₂k).mono
      fun n hn s t ht => congrArg (g n) (hn s t ht))) (Eventually.of_forall fun _ => le_rfl))
    (hc₄.of_close (heq (F := f₂) (G := g) 1 1 (Eventually.of_forall fun n s t ht => congrArg (g n)
      (hq₂k n _ (by rw [(hneg s t).2]; exact htanh t (ha.le.trans ht) _ (le_max_right _ _)))))
      (Eventually.of_forall fun _ => le_rfl))
    (fun _ h => h.elim) hL₃ hL₄ R₂ hR₂ (fun _ _ _ _ _ _ _ _ h => h.elim) h₃ h₄
  refine ⟨b₁, c₁, b₂, c₂, hc₁R, hc₂R, ?_, fun hb δ hδ => ?_, fun hb δ hδ => ?_⟩
  rotate_left
  · filter_upwards [Metric.tendstoUniformly_iff.1 (hnil₁ hb) δ hδ] with n hn s t ht
    have h1 := (hn (endPoint 1 1 (s, t))).le
    change dist _ (f n (q₁ n _)) ≤ δ at h1
    rw [hq₁le n s t (ht.trans (le_max_left _ _)), dist_comm] at h1
    exact h1
  · filter_upwards [Metric.tendstoUniformly_iff.1 (hnil₂ hb) δ hδ] with n hn s u hu
    have h1 := (hn (endPoint 1 (-1) (s, u))).le
    change dist _ (g n (q₂ n _)) ≤ δ at h1
    rw [hq₂le n s u (hu.trans (le_max_left _ _)), hshift, dist_comm] at h1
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
  set D := (d n + h n) / 2 with hD
  have hDd : d n + 1 ≤ D ∧ D + 1 ≤ h n - L ∧ L' ≤ h n - (D + 1) ∧ D + 1 ≤ h n ∧ 1 ≤ D := by
    have := le_abs_self L
    have := le_abs_self L'
    have := abs_nonneg L
    have := abs_nonneg L'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ := hDd
  obtain ⟨α, φ, ψ, hk, -, hψ, hsp⟩ := exists_isOutgoingNeck_isSplicedEnd (X := X) hD5 (h n)
  set k := Real.tanh (π * (h n / 2)) with hk_def
  have hkk : shiftParam (-h n) = k := by
    rw [shiftParam, hk_def, show π * -h n / 2 = -(π * (h n / 2)) by ring, Real.tanh_neg, neg_neg]
  have hheight : translationHeight k = Real.tanh (π * h n) := by
    rw [hk_def, translationHeight_tanh, show 2 * (π * (h n / 2)) = π * h n by ring]
  rw [hkk] at hψ
  have hneck : IsFirstPairNeck k α φ ψ := by
    refine ⟨⟨?_, Real.tanh_lt_one _⟩, hk, fun t => (hψ t).1, fun t ht => (hψ t).2 ?_⟩
    · simpa using strictMono_tanh (show (0 : ℝ) < π * (h n / 2) from
        mul_pos Real.pi_pos (half_pos (hpos n)))
    · exact (tanh_pi_mul_le hD4).trans (hheight ▸ ht.1)
  have hn' := hneck.fits.eq_node (boundaryIn_triangleBoundary.2 hMt₁)
    (boundaryIn_triangleBoundary.2 hMt₂)
  have hMb := hneck.boundaryIn hMt₁ hMt₂ hn'
  have hs := hsp (M₂ n) (M₁ n) hn'
  rw [← hMc₁, ← hMc₂, spliceFirstPair_eq hneck hMt₁ hMt₂, IsFirstPairNeck.classOf]
  set M := hk.pinch.splice (M₁ n) (M₂ n) hn'
  have hMb' : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n)) Ta Tb Tc Td x y z v) M := by
    rw [← hheight]; exact hMb
  refine Eq.trans (rectangleClassAt_eq_of_close hN (tanh_heights (hpos n)) (hf n) hMb'
    fun p => hεN ?_) (rectangleClassAt_congr (tanh_heights (hpos n))
      (translationHeights_admissible hneck.mem).1 hMb' hMb rfl hheight.symm rfl)
  by_cases hpI : (p : ℂ) = I
  · have hn1 : ‖(p : ℂ)‖ = 1 := by rw [hpI, norm_I]
    rw [(hf n p hn1).2.2.2.1 hpI, (hMb' p hn1).2.2.2.1 hpI, dist_self]
    exact hε
  by_cases hpI' : (p : ℂ) = -I
  · have hn1 : ‖(p : ℂ)‖ = 1 := by rw [hpI', norm_neg, norm_I]
    rw [(hf n p hn1).1 hpI', (hMb' p hn1).1 hpI', dist_self]
    exact hε
  obtain ⟨s, t, rfl⟩ := exists_endPoint_eq 1 hp (z := p) (by simpa using hpI) (by simpa using hpI')
  have hd₁n : d₁ n = d n := max_eq_left hdn
  have he₂n : e₂ n = h n - d n :=
    max_eq_left (by linarith [abs_nonneg L, abs_nonneg L'])
  -- beyond the neck both models of the lower part are near the common point
  have hM₁w : ∀ s u, d n ≤ u → dist (M₁ n (endPoint 1 1 (s, u))) w₂ ≤ ε / 4 := fun s u hu => by
    obtain ⟨s', e⟩ := hq₁ge n s u (hd₁n.trans_le hu)
    have h2 : dist (f₁ n (endPoint 1 1 (s, u))) w₂ ≤ ε / 8 := by
      change dist (f n (q₁ n _)) w₂ ≤ _
      rw [e, hd₁n]
      exact hbn _ ⟨le_rfl, by linarith⟩ s'
    linarith [dist_triangle_left (M₁ n (endPoint 1 1 (s, u))) w₂ (f₁ n (endPoint 1 1 (s, u))),
      hn₁ (endPoint 1 1 (s, u))]
  rcases le_or_gt t (D - 1) with ht₁ | ht₁
  · rw [hs.outside _ (by simpa using hpI) ?_]
    · rcases le_total t (d n) with htd | htd
      · have h1 := hn₁ (endPoint 1 1 (s, t))
        change dist (f n (q₁ n _)) _ ≤ _ at h1
        rw [hq₁le n s t (htd.trans_eq hd₁n.symm)] at h1
        exact h1.trans_lt (div_lt_self hε (by norm_num))
      · linarith [dist_triangle_right (f n (endPoint 1 1 (s, t))) (M₁ n (endPoint 1 1 (s, t))) w₂,
          hbn t ⟨htd, by linarith⟩ s, hM₁w s t htd]
    rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, heq'⟩
    have hh' := congrArg (fun q : Metric.closedBall (0 : ℂ) 1 =>
      discHeight ((1 : Circle) * (q : ℂ))) heq'
    have e : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
    simp only [(discHeight_endPoint e _ _ _).2, one_mul] at hh'
    have := mul_left_cancel₀ Real.pi_ne_zero (strictMono_tanh.injective hh')
    exact (show D - 1 < t' from ht').not_ge (this.le.trans ht₁)
  rcases le_or_gt t (D + 1) with ht₂ | ht₂
  · have hmid : dist (M (endPoint 1 1 (s, t))) w₂ ≤ ε / 4 := by
      refine (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 M t)
        (g := ContinuousMap.const _ w₂) s).trans (hs.middle (ContinuousMap.const _ w₂) (ε / 4)
        (fun u hu => (ContinuousMap.dist_le (by positivity)).2 fun s' => hM₁w s' u
            ((le_sub_iff_add_le.2 hD1).trans hu))
        (fun u hu => ?_) t ⟨ht₁.le, ht₂⟩)
      rw [← neg_neg u, endSlice_neg 1 1 (M₂ n) (-u)]
      refine (ContinuousMap.dist_le (by positivity)).2 fun s' => ?_
      change dist (M₂ n (endPoint 1 (-1) (s', -u))) w₂ ≤ ε / 4
      linarith [dist_triangle_left (M₂ n (endPoint 1 (-1) (s', -u))) w₂
        (f₂ n (endPoint 1 (-1) (s', -u))), hn₂ (endPoint 1 (-1) (s', -u)),
        hln (-u) (by linarith) s']
    linarith [dist_triangle_right (f n (endPoint 1 1 (s, t))) (M (endPoint 1 1 (s, t))) w₂,
      hbn t ⟨(le_sub_iff_add_le.2 hD1).trans ht₁.le, ht₂.trans hD2⟩ s]
  · rw [show M (endPoint 1 1 (s, t)) = endSlice 1 1 (M₂ n) (t - h n) s from
      congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c s) (hs.far t ht₂.le)]
    rw [← neg_neg (t - h n), endSlice_neg 1 1 (M₂ n) (-(t - h n)), neg_sub]
    have h2 := hn₂ (endPoint 1 (-1) (s, h n - t))
    change dist (g n (q₂ n _)) _ ≤ _ at h2
    rw [hq₂le n s (h n - t) (by linarith), hshift, sub_sub_cancel] at h2
    change dist _ (M₂ n (endPoint 1 (-1) (s, h n - t))) < ε
    exact h2.trans_lt (div_lt_self hε (by norm_num))

end FloerAnalysis

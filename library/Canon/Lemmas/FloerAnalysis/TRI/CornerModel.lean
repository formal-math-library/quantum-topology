/-
Models of sequences of maps of the disc that break into a chain at one end.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCompactness

/-!
# Models of broken ends

A sequence of maps of the disc that breaks at one end into a chain of strips is, at every point,
close to a model: the sequence that stands for it away from the end, with the strips of the chain
spliced in, one after the other, at the centres of the breaking.  So whatever is known of the
models, for instance their homotopy class, holds of the sequence as soon as it is stable under
small changes (Ozsváth and Szabó, proof of Theorem 8.12).  The splice is given by its three
properties: nothing changes away from the end, the far part of the end is the translated strip,
and in between the values stay near the common limit.  A count of the splices tells whether
the chain has no strip or exactly one.

## Main results

* `FloerAnalysis.IsSplicedEnd`: the properties of a splice at an end.
* `FloerAnalysis.CornerBreaking.IsSingleBreak`: chains of one strip.
* `FloerAnalysis.CornerBreaking.Chain.exists_model`: the models.
-/

open Complex Filter Set Topology

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X]

/-- The map `M'` is `M` with the path of slices `w`, translated by `τ`, spliced into the end given
by `r` and `σ` at the depth `d`. -/
structure IsSplicedEnd (r : Circle) (σ : ℝ) (M : C(Metric.closedBall (0 : ℂ) 1, X))
    (w : ℝ → C(Icc (0 : ℝ) 1, X)) (M' : C(Metric.closedBall (0 : ℂ) 1, X)) (d τ : ℝ) : Prop where
  outside : ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) ≠ (r : ℂ) * (σ * Complex.I) →
    z ∉ endPoint r σ '' (univ ×ˢ Ioi (d - 1)) → M' z = M z
  middle : ∀ (g : C(Icc (0 : ℝ) 1, X)) (η : ℝ), (∀ u, d - 1 ≤ u → dist (endSlice r σ M u) g ≤ η) →
    (∀ u, u ≤ d + 1 - τ → dist (w u) g ≤ η) →
      ∀ u ∈ Icc (d - 1) (d + 1), dist (endSlice r σ M' u) g ≤ η
  far : ∀ u, d + 1 ≤ u → endSlice r σ M' u = w (u - τ)

/-- Two maps whose slices are near one arc deep in an end are near each other there, also at the
vertex of the end. -/
theorem dist_le_of_deep {r : Circle} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p q : C(Metric.closedBall (0 : ℂ) 1, X)} {g : C(Icc (0 : ℝ) 1, X)} {T η η' : ℝ}
    (hp : ∀ t, T ≤ t → dist (endSlice r σ p t) g ≤ η)
    (hq : ∀ t, T ≤ t → dist (endSlice r σ q t) g ≤ η') {z : Metric.closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = (r : ℂ) * (σ * Complex.I) ∨ z ∈ endPoint r σ '' (univ ×ˢ Ioi T)) :
    dist (p z) (q z) ≤ η + η' := by
  have key : ∀ t, T ≤ t → dist (endSlice r σ p t) (endSlice r σ q t) ≤ η + η' := fun t ht =>
    (dist_triangle_right _ _ g).trans (add_le_add (hp t ht) (hq t ht))
  rcases hz with hz | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
  · have h := le_of_tendsto ((tendsto_endSlice r hσ p).dist (tendsto_endSlice r hσ q))
      ((eventually_ge_atTop T).mono key)
    rw [show z = endVertex r σ hσ from Subtype.ext hz]
    exact (ContinuousMap.dist_apply_le_dist (f := ContinuousMap.const _ (p (endVertex r σ hσ)))
      (g := ContinuousMap.const _ (q (endVertex r σ hσ))) (0 : Icc (0 : ℝ) 1)).trans h
  · exact (ContinuousMap.dist_apply_le_dist (f := endSlice r σ p t)
      (g := endSlice r σ q t) s).trans (key t (le_of_lt ht))

namespace CornerBreaking

/-- After the times `a n` the paths stay near `g` up to the times `τ n`, where their translates
converge to `w`, and from there on they stay near `g'`: they break once. -/
structure IsSingleBreak {P : Type*} [MetricSpace P] (γ : ℕ → ℝ → P) (a τ : ℕ → ℝ) (w : ℝ → P)
    (g g' : P) : Prop where
  times : Tendsto (fun n => τ n - a n) atTop atTop
  atBot : Tendsto w atBot (𝓝 g)
  atTop : Tendsto w Filter.atTop (𝓝 g')
  translates : TranslatesTo γ τ w
  gap : ∀ δ > 0, ∃ L, ∀ᶠ n in Filter.atTop, ∀ t, a n + L ≤ t → t ≤ τ n - L → dist (γ n t) g ≤ δ
  tail : ∀ δ > 0, ∃ L, ∀ᶠ n in Filter.atTop, ∀ t, τ n + L ≤ t → dist (γ n t) g' ≤ δ

/-- **Models of a chain.**  If a sequence breaks at an end into a chain from `g` to `g'` and is
close to the maps `M n` away from the end, whose slices tend uniformly to `g` deep in it, and the
strips of the chain can be spliced into maps that satisfy `C`, then it is close on each of the sets
`S i` to maps that satisfy `C` for one parameter and that are the maps `M n` away from the end.
The count `len` rises with each splice; if it stays the chain has no strip, and if it rises by
one it has one. -/
theorem Chain.exists_model {r : Circle} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
    {K : Type*} {d₀ : ℝ} {C : C(Icc (0 : ℝ) 1, X) → K → C(Metric.closedBall (0 : ℂ) 1, X) → Prop}
    {len : K → ℕ} (hstep : ∀ g g₁ w k M₀, Line w → (∃ t, w t ≠ g) → Tendsto w atBot (𝓝 g) →
      Tendsto w atTop (𝓝 g₁) → C g k M₀ → ∃ k', len k' = len k + 1 ∧
        ∀ M, C g k M → ∀ d τ, 1 ≤ d → d₀ ≤ d → ∃ M', C g₁ k' M' ∧ IsSplicedEnd r σ M w M' d τ)
    {ι : Type*} {S : ι → Set (Metric.closedBall (0 : ℂ) 1)} {a : ℕ → ℝ} {g g' : C(Icc (0 : ℝ) 1, X)}
    (h : Chain Line (fun n => endSlice r σ (f n)) a g g') :
    (∀ᶠ n in atTop, 0 ≤ a n) → ∀ (k : K) (M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)),
      (∀ n, C g k (M n)) →
      (∀ (i : ι) (L δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ z ∈ S i, (z : ℂ) ≠ (r : ℂ) * (σ * Complex.I) →
        z ∉ endPoint r σ '' (univ ×ˢ Ioi (a n + L)) → dist (f n z) (M n z) ≤ δ) →
      (∀ δ : ℝ, 0 < δ → ∃ L, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t →
        dist (endSlice r σ (M n) t) g ≤ δ) →
      ∃ (k' : K) (M' : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)), (∀ n, C g' k' (M' n)) ∧
        (∀ (i : ι) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ z ∈ S i, dist (f n z) (M' n z) ≤ δ) ∧
        (∀ L : ℝ, ∀ᶠ n in atTop, ∀ z : Metric.closedBall (0 : ℂ) 1,
          (z : ℂ) ≠ (r : ℂ) * (σ * Complex.I) → z ∉ endPoint r σ '' (univ ×ˢ Ioi (a n + L)) →
            M' n z = M n z) ∧
        len k ≤ len k' ∧
        (len k' = len k → g' = g ∧
          ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t → dist (endSlice r σ (f n) t) g ≤ δ) ∧
        (len k' = len k + 1 → ∃ τ w, Line w ∧ (∃ t, w t ≠ g) ∧
          IsSingleBreak (fun n => endSlice r σ (f n)) a τ w g g') := by
  induction h with
  | @nil a g h =>
    intro _ k M hM hnear htail
    refine ⟨k, M, hM, fun i δ hδ => ?_, fun L => Eventually.of_forall fun n z _ _ => rfl,
      le_rfl, fun _ => ⟨rfl, h⟩, fun e => absurd e (by simp)⟩
    obtain ⟨L₀, hL₀⟩ := htail (δ / 2) (half_pos hδ)
    obtain ⟨L₁, hL₁⟩ := h (δ / 2) (half_pos hδ)
    filter_upwards [hnear i (max L₀ L₁) δ hδ, hL₀, hL₁] with n hn h₀ h₁ z hz
    by_cases hd : (z : ℂ) = (r : ℂ) * (σ * Complex.I) ∨
        z ∈ endPoint r σ '' (univ ×ˢ Ioi (a n + max L₀ L₁))
    · refine (dist_le_of_deep hσ (fun t ht => h₁ t ?_) (fun t ht => h₀ t ?_) hd).trans
        (add_halves δ).le
      · linarith [le_max_right L₀ L₁]
      · linarith [le_max_left L₀ L₁]
    · push Not at hd
      exact hn z hz hd.1 hd.2
  | @cons a τ g g₁ g' w hτ hw hne hbot htop hlim hgap _ ih =>
    intro ha k M hM hnear htail
    obtain ⟨k', hlen, hk'⟩ := hstep g g₁ w k (M 0) hw hne hbot htop (hM 0)
    set d : ℕ → ℝ := fun n => max (max 1 d₀) ((a n + τ n) / 2) with hd
    choose M' hM' hM'w using fun n => hk' (M n) (hM n) (d n) (τ n)
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    have hsep : ∀ A : ℝ, ∀ᶠ n in atTop, a n + A ≤ d n - 1 ∧ d n + 1 ≤ τ n - A := fun A => by
      filter_upwards [ha, hτ.eventually_ge_atTop (2 * |A| + 2 + 2 * |d₀|)] with n h0 hn
      have hdn : d n = (a n + τ n) / 2 := max_eq_right (max_le
        (by linarith [abs_nonneg A, abs_nonneg d₀]) (by linarith [abs_nonneg A, le_abs_self d₀]))
      constructor <;> rw [hdn] <;> linarith [le_abs_self A, abs_nonneg d₀]
    refine (ih (by
      filter_upwards [ha, hτ.eventually_ge_atTop 0] with n h0 hn
      linarith) k' M' hM' (fun i L δ hδ => ?_) (fun δ hδ => ?_)).imp
      fun k'' ⟨M'', hC, hclose, hkeep, hle, hnil, _⟩ => ⟨M'', hC, hclose, fun L => ?_,
        by omega, fun e => absurd e (by omega), fun e => ?_⟩
    · have h2 : 0 < δ / 2 := half_pos hδ
      obtain ⟨L₀, hL₀⟩ := htail (δ / 2) h2
      obtain ⟨L₁, hL₁⟩ := hgap (δ / 2) h2
      obtain ⟨L₂, hL₂⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hbot (δ / 2) h2)
      set A : ℝ := |L| + |L₀| + |L₁| + |L₂| with hA
      have e := abs_nonneg L
      have e₀ := abs_nonneg L₀
      have e₁ := abs_nonneg L₁
      have e₂ := abs_nonneg L₂
      filter_upwards [hnear i A δ hδ, hL₀, hL₁, hlim A δ hδ, hsep A]
        with n hn h₀ h₁ hl hs z hz hzv hzL
      have hf : ∀ u, a n + A ≤ u → u ≤ τ n - A → dist (endSlice r σ (f n) u) g ≤ δ / 2 :=
        fun u h3 h4 => h₁ u (by linarith [le_abs_self L₁]) (by linarith [le_abs_self L₁])
      have hw' : ∀ u, u ≤ -A → dist (w u) g ≤ δ / 2 := fun u hu =>
        (hL₂ u (by linarith [neg_abs_le L₂])).le
      have happly : ∀ (s : Icc (0 : ℝ) 1) (u : ℝ) (p q : C(Metric.closedBall (0 : ℂ) 1, X))
          (b : ℝ), dist (endSlice r σ p u) (endSlice r σ q u) ≤ b →
          dist (p (endPoint r σ (s, u))) (q (endPoint r σ (s, u))) ≤ b := fun s u p q b hb =>
        (ContinuousMap.dist_apply_le_dist (f := endSlice r σ p u) (g := endSlice r σ q u)
          s).trans hb
      by_cases hdeep : z ∈ endPoint r σ '' (univ ×ˢ Ioi (d n - 1))
      · obtain ⟨⟨s, u⟩, ⟨-, hu : d n - 1 < u⟩, rfl⟩ := hdeep
        have huL : u ≤ τ n + L := not_lt.1 fun hlt => hzL ⟨(s, u), ⟨mem_univ _, hlt⟩, rfl⟩
        refine happly s u _ _ _ ?_
        by_cases hmid : u ≤ d n + 1
        · refine (dist_triangle_right _ _ g).trans ((add_le_add (hf u ?_ ?_) ?_).trans
            (add_halves δ).le)
          · linarith [hs.1]
          · linarith [hs.2]
          · exact (hM'w n).middle g (δ / 2) (fun t ht => h₀ t (by linarith [hs.1, le_abs_self L₀]))
              (fun t ht => hw' t (by linarith [hs.2])) u ⟨hu.le, hmid⟩
        · rw [(hM'w n).far u (not_le.1 hmid).le]
          by_cases hfar : -A ≤ u - τ n
          · have h := hl (u - τ n) ⟨hfar, by linarith [le_abs_self L]⟩
            rwa [add_sub_cancel] at h
          · refine (dist_triangle_right _ _ g).trans ((add_le_add (hf u ?_ ?_)
              (hw' _ (not_le.1 hfar).le)).trans (add_halves δ).le)
            · linarith [hs.1, not_le.1 hmid]
            · linarith [not_le.1 hfar]
      · rw [(hM'w n).outside z hzv hdeep]
        by_cases hA' : z ∈ endPoint r σ '' (univ ×ˢ Ioi (a n + A))
        · obtain ⟨⟨s, u⟩, ⟨-, hu : a n + A < u⟩, rfl⟩ := hA'
          have hu' : u ≤ d n - 1 := not_lt.1 fun hlt => hdeep ⟨(s, u), ⟨mem_univ _, hlt⟩, rfl⟩
          exact happly s u _ _ _ ((dist_triangle_right _ _ g).trans ((add_le_add
            (hf u hu.le (by linarith [hs.2])) (h₀ u (by linarith [le_abs_self L₀]))).trans
              (add_halves δ).le))
        · exact hn z hz hzv hA'
    · obtain ⟨L, hL⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htop δ hδ)
      refine ⟨max L 0, ?_⟩
      filter_upwards [hsep 0] with n hn t ht
      rw [(hM'w n).far t (by linarith [hn.2, le_max_right L 0])]
      exact (hL _ (by linarith [le_max_left L 0])).le
    · filter_upwards [hkeep 0, hsep L, hτ.eventually_ge_atTop L] with n hn hs ht z hz hzL
      rw [hn z hz fun hmem => hzL (image_mono (prod_mono subset_rfl (Ioi_subset_Ioi
        (by linarith))) hmem)]
      exact (hM'w n).outside z hz fun hmem => hzL (image_mono (prod_mono subset_rfl
        (Ioi_subset_Ioi (by linarith [hs.1]))) hmem)
    · obtain ⟨rfl, hrest⟩ := hnil (by omega)
      exact ⟨τ, w, hw, hne, hτ, hbot, htop, hlim, hgap, hrest⟩

end CornerBreaking

end FloerAnalysis

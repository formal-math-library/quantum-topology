/-
No trajectory on one side of the surface of a balanced diagram joins two zeros.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Climb
import Canon.Lemmas.Sutured.Slides.LowerKilled

/-!
# The arcs that leave the zeros

The descending disc of an upper zero of a balanced diagram meets the surface in a whole circle.  The
circle is compact, so all trajectories of the disc come from the surface, and none comes from
another zero.  Hence the two arcs that leave a zero reach the boundary.  The same holds on the lower
side.

## Main definitions

* `Checks.Handles.IsSide u g b`: a climbing field with its saddles above the level zero, not joined
  by trajectories.

## Main results

* `Checks.Handles.exists_time_of_tendsto`: every trajectory of the disc meets the level.
* `Checks.Handles.isSide_upper`, `Checks.Handles.isSide_lower`: the two sides of a diagram.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

section Flow

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {c : Fin d → Circle → S}
  {a : Fin d → M} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

/-- **Every trajectory from a zero of a side flow meets the level zero.** -/
theorem exists_time_of_tendsto (H : Slides.IsSideFlow ι c a v g Θ) {i : Fin d} {k : Fin 3}
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hΦ : IsSaddleChart v (a i) k Φ)
    (h0 : v (a i) = 0) {q : M} (hq : v q ≠ 0)
    (hlim : Tendsto (fun t => Θ t q) atBot (𝓝 (a i))) : ∃ t, g (Θ t q) = 0 := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  -- a ball of the chart below the level
  obtain ⟨r, hr, hball⟩ : ∃ r > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ < 2 * r →
      x ∈ Φ.target ∧ g (Φ.symm x) < 0 := by
    have hc : ContinuousAt (g ∘ Φ.symm) 0 :=
      hgc.continuousAt.comp (Φ.continuousAt_symm hΦ.zero_mem_target)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (Φ.open_target.mem_nhds hΦ.zero_mem_target)
      (hc.preimage_mem_nhds (Iio_mem_nhds (show (g ∘ Φ.symm) 0 < 0 by
        rw [comp_apply, hΦ.symm_zero]; exact H.height_neg i))))
    exact ⟨ε / 2, half_pos hε, fun x hx => hsub (by rw [mem_ball_zero_iff]; linarith)⟩
  -- orbits of the plane inside the ball
  have hplane : ∀ x : EuclideanSpace ℝ (Fin 3), x k = 0 → ∀ t : ℝ, ‖x‖ < 2 * r →
      Real.exp t * ‖x‖ < 2 * r → Θ t (Φ.symm x) = Φ.symm (Real.exp t • x) := by
    intro x hx t h0 h1
    rw [← saddleFlow_eq_smul hx]
    refine hΦ.flow_symm h fun s hs => (hball _ ?_).1
    rw [saddleFlow_eq_smul hx, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) (norm_nonneg x)) h1
    · rw [uIcc_of_ge ht] at hs
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x)
        (Real.exp_le_one_iff.2 hs.2)) h0
  -- the small circle
  set P : Circle → EuclideanSpace ℝ (Fin 3) := fun z => planeInclusion k (r • (z : ℂ))
  have hPk : ∀ z, P z k = 0 := fun z => planeInclusion_apply_self k _
  have hPn : ∀ z, ‖P z‖ = r := fun z => by
    rw [show ‖P z‖ = ‖r • (z : ℂ)‖ from norm_planeInclusion k _, norm_smul, Circle.norm_coe,
      mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hP2 : ∀ z, ‖P z‖ < 2 * r := fun z => by rw [hPn]; linarith
  have hPc : Continuous P := (planeInclusion k).continuous.comp
    (continuous_subtype_val.const_smul r)
  set C : Circle → M := fun z => Φ.symm (P z)
  have hCc : Continuous C := Φ.continuousOn_symm.comp_continuous hPc fun z => (hball _ (hP2 z)).1
  have hCs : ∀ z, C z ∈ Φ.source ∧ Φ (C z) = P z := fun z =>
    ⟨Φ.map_target (hball _ (hP2 z)).1, Φ.right_inv (hball _ (hP2 z)).1⟩
  have hCv : ∀ z, v (C z) ≠ 0 := fun z => hΦ.field_ne_zero (hCs z).1 (by
    rw [(hCs z).2, ← norm_ne_zero_iff, hPn]; exact hr.ne')
  -- every orbit from the zero crosses it
  have hcross : ∀ y, v y ≠ 0 → Tendsto (fun t => Θ t y) atBot (𝓝 (a i)) →
      ∃ T z, Θ T y = C z := fun y hy hyt => by
    have hev : ∀ᶠ t in atBot, Θ t y ∈ Φ.source ∧ ‖Φ (Θ t y)‖ < r := by
      have h1 : Tendsto (fun t => Φ (Θ t y)) atBot (𝓝 0) :=
        hΦ.apply_eq_zero ▸ (Φ.continuousAt hΦ.mem).tendsto.comp hyt
      exact (hyt.eventually (Φ.open_source.mem_nhds hΦ.mem)).and
        (h1.norm.eventually (eventually_lt_nhds (by simpa using hr)))
    obtain ⟨T, hT⟩ := eventually_atBot.1 hev
    set x := Φ (Θ T y)
    have hxk : x k = 0 := hΦ.apply_eq_zero_of_backward h (fun t ht => (hT t ht).1)
      fun t ht => (hT t ht).2.le
    have hxr : ‖x‖ < r := (hT T le_rfl).2
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun hx => h.field_flow_ne_zero hy T (by
      have h1 := Φ.left_inv (hT T le_rfl).1
      rw [show Φ (Θ T y) = 0 from hx, hΦ.symm_zero] at h1
      rw [← h1, h0])
    set δ := Real.log (r / ‖x‖)
    have he : Real.exp δ = r / ‖x‖ := Real.exp_log (div_pos hr hx0)
    set w : ℂ := (Real.exp δ / r) • planeProjection k x
    have hw : ‖w‖ = 1 := by
      have : ‖planeProjection k x‖ = ‖x‖ := by
        conv_rhs => rw [← planeInclusion_planeProjection hxk, norm_planeInclusion]
      rw [norm_smul, this, he, Real.norm_eq_abs, abs_of_pos (div_pos (div_pos hr hx0) hr)]
      field_simp
    refine ⟨δ + T, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
    have hPz : P ⟨w, mem_sphere_zero_iff_norm.2 hw⟩ = Real.exp δ • x := by
      show planeInclusion k (r • w) = _
      rw [smul_smul, mul_div_cancel₀ _ hr.ne', map_smul, planeInclusion_planeProjection hxk]
    show _ = Φ.symm (P _)
    rw [hPz, h.map_add, ← hplane x hxk δ (by linarith)
      (by rw [he, div_mul_cancel₀ _ hx0.ne']; linarith), Φ.left_inv (hT T le_rfl).1]
  have hback : ∀ z, Tendsto (fun t => Θ t (C z)) atBot (𝓝 (a i)) := fun z => by
    have h2 : Tendsto (fun t : ℝ => Φ.symm (Real.exp t • P z)) atBot (𝓝 (a i)) := by
      rw [← hΦ.symm_zero]
      refine (Φ.continuousAt_symm hΦ.zero_mem_target).tendsto.comp ?_
      simpa using Real.tendsto_exp_atBot.smul_const (P z)
    refine h2.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (hplane _ (hPk z) t (hP2 z) (lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht)) (hP2 z))).symm
  have hCi : ∀ z, C z ∈ (𝓡∂ 3).interior M := fun z => hΦ.subset_interior (hCs z).1
  -- the points of the small circle whose orbits meet the level
  set A : Set Circle := {z | ∃ t, g (Θ t (C z)) = 0}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun z hz =>
    (hCc.continuousAt.eventually (h.eventually_levelTime_mem (hCv z) hz one_pos)).mono
      fun y hy => hy.1
  have hfin : {q | v q = 0 ∧ g q = g (a i)}.Finite := (finite_range a).subset fun q hq =>
    H.mem_range q hq.1 (hq.2 ▸ (abs_lt.1 (h.abs_lt_one _ (H.mem_interior i))).1)
      (hq.2 ▸ (H.height_neg i).le)
  have hU : {q | q ∈ Φ.source ∧ ‖Φ q‖ < r} ∈ 𝓝 (a i) := by
    refine inter_mem (Φ.open_source.mem_nhds hΦ.mem) ?_
    exact (Φ.continuousAt hΦ.mem).norm.eventually (eventually_lt_nhds (by
      show ‖Φ (a i)‖ < r
      rw [hΦ.apply_eq_zero, norm_zero]; exact hr))
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h.eventually_forall_flow_mem (c := ⟨fun z => ι (c i z),
    H.isEmbedding.continuous.comp (H.isEmbedding_circle i).continuous⟩)
    (fun z => ((H.image_range i).subset ⟨c i z, mem_range_self z, rfl⟩).2.2) hfin hU)
  have hA' : IsClosed A := by
    have hK : IsCompact ({x : ℝ × Circle | g (Θ x.1 (C x.2)) = 0} ∩ Icc 0 (-T) ×ˢ univ) :=
      (isCompact_Icc.prod isCompact_univ).inter_left (isClosed_eq (hgc.comp
        (h.continuous_flow.comp (continuous_fst.prodMk (hCc.comp continuous_snd))))
        continuous_const)
    convert (hK.image continuous_snd).isClosed using 1
    refine Set.ext fun z => ⟨fun ⟨t, ht⟩ => ⟨(t, z), ⟨ht, ⟨?_, ?_⟩, mem_univ _⟩, rfl⟩, ?_⟩
    · refine (h.strictMono_height (hCv z)).le_iff_le.1 ?_
      simp only [h.map_zero]
      exact (hball _ (hP2 z)).2.le.trans_eq ht.symm
    · obtain ⟨_, ⟨z', rfl⟩, hz'⟩ := (H.image_range i).symm.subset
        ⟨(h.mem_interior_iff t _).2 (hCi z), ht, by
          simpa [comp_def, h.map_add] using
            (hback z).comp (tendsto_atBot_add_const_right atBot t tendsto_id)⟩
      by_contra hlt
      have h1 := hT (-t) (by simp only at hlt ⊢; linarith) z'
      simp only [ContinuousMap.coe_mk] at h1
      rw [hz', h.flow_neg_flow] at h1
      have h2 := h1.2
      rw [(hCs z).2, hPn] at h2
      exact lt_irrefl _ h2
    · rintro ⟨⟨t, z'⟩, ⟨ht, -⟩, rfl⟩
      exact ⟨t, ht⟩
  have hne : A.Nonempty := by
    obtain ⟨h1, h2, h3⟩ := (H.image_range i).subset ⟨c i 1, mem_range_self 1, rfl⟩
    have h4 : v (ι (c i 1)) ≠ 0 := fun h0 => by
      obtain ⟨j, hj⟩ := H.mem_range _ h0 (by rw [h2]; norm_num) h2.le
      exact (H.height_neg j).ne (hj ▸ h2)
    obtain ⟨t, z, hz⟩ := hcross _ h4 h3
    exact ⟨z, -t, by rw [← hz, h.flow_neg_flow]; exact h2⟩
  obtain ⟨t, z, hz⟩ := hcross q hq hlim
  obtain ⟨s, hs⟩ : z ∈ A := (IsClopen.eq_univ ⟨hA', hA⟩ hne).symm ▸ mem_univ z
  exact ⟨s + t, by rw [h.map_add, hz]; exact hs⟩

end Flow

/-- A climbing field whose zeros above the level zero are the saddles `b j`, each with an arc that
leaves it on both sides, and no trajectory joins two of them. -/
structure IsSide {d : ℕ} (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (b : Fin d → M) :
    Prop extends IsClimb u g where
  injective : Injective b
  pos : ∀ j, 0 < g (b j)
  zero_iff : ∀ q, 0 ≤ g q → (u q = 0 ↔ q ∈ range b)
  saddle : ∀ j, ∃ k Φ, IsSaddleChart (fun q => -u q) (b j) k Φ
  not_joined : ∀ j k q, u q ≠ 0 → RunsInto (fun q => -u q) q (b j) → ¬ RunsInto u q (b k)

variable {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}

/-- The heights along a curve that runs into a point. -/
theorem IsClimb.mem_Icc_of_tendsto (h : IsClimb u g) {c : ℝ → M} {p : M}
    (hc : IsMIntegralCurveOn c u (Ici 0)) (hp : Tendsto c atTop (𝓝 p)) {r : ℝ} (hr : 0 ≤ r) :
    g (c r) ∈ Icc (g (c 0)) (g p) := by
  have hle : ∀ {r r' : ℝ}, 0 ≤ r → r ≤ r' → g (c r) ≤ g (c r') := fun h0 hrr' =>
    h.le (sub_nonneg.2 hrr') (CurveReaches.of_curve hc ordConnected_Ici (mem_Ici.2 h0)
      (mem_Ici.2 (h0.trans hrr')))
  exact ⟨hle le_rfl hr, ge_of_tendsto ((h.continuous.tendsto p).comp hp)
    ((eventually_ge_atTop r).mono fun r' hr' => hle hr hr')⟩

/-- A climbing field with a flow on its side of the level zero has the arcs as described. -/
theorem isSide_of_flow {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M}
    {c : Fin d → Circle → S} {b : Fin d → M} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {Θ : ℝ → M → M} {s : ℝ} (h : IsClimb u g)
    (H : Slides.IsSideFlow ι c b v (fun q => -g q) Θ) (hv : ∀ q, |g q| ≤ s → v q = -u q)
    (hz : ∀ q, u q = 0 → |g q| < s) (hb : ∀ j, u (b j) = 0) (hinj : Injective b)
    (hsad : ∀ j, ∃ k Φ, IsSaddleChart v (b j) k Φ ∧ Φ.source ⊆ {q | |g q| < s}) :
    IsSide u g b where
  toIsClimb := h
  injective := hinj
  pos j := neg_lt_zero.1 (H.height_neg j)
  zero_iff q hq := by
    refine ⟨fun h0 => H.mem_range q ?_ ?_ (neg_nonpos.2 hq), ?_⟩
    · rw [hv q (hz q h0).le, h0, neg_zero]
    · exact neg_lt_neg (abs_lt.1 (h.abs_lt q (h.mem_interior q h0))).2
    · rintro ⟨j, rfl⟩
      exact hb j
  saddle j := by
    obtain ⟨k, Φ, hΦ, hsrc⟩ := hsad j
    exact ⟨k, Φ, hΦ.mem, hΦ.apply_eq_zero, hΦ.subset_interior, hΦ.smooth, hΦ.smooth_symm,
      fun q hq => by rw [← hv q (le_of_lt (hsrc hq))]; exact hΦ.reading q hq⟩
  not_joined j k q hq := by
    rintro ⟨c', hc', rfl, hlim'⟩ ⟨c, hc, hc0, hlim⟩
    have h1 := fun {r : ℝ} (hr : 0 ≤ r) => h.mem_Icc_of_tendsto hc hlim hr
    have h2 := fun {r : ℝ} (hr : 0 ≤ r) => h.neg.mem_Icc_of_tendsto hc' hlim' hr
    have hbj : -g (b j) < 0 := H.height_neg j
    have hbk := abs_lt.1 (hz _ (hb k))
    have hs : ∀ {r}, 0 ≤ r → |g (c r)| ≤ s ∧ |g (c' r)| ≤ s := fun {r} hr => by
      have h3 := h1 hr
      have h4 := h2 hr
      have h5 := h1 le_rfl
      have h6 := h2 le_rfl
      rw [hc0] at h3 h5
      simp only [mem_Icc] at h3 h4 h5 h6
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    -- the two curves are the halves of an orbit of the flow
    have hfw : ∀ r, 0 ≤ r → Θ r (c' 0) = c' r := fun r hr => by
      have h3 : IsMIntegralCurveOn c' v (Icc 0 r) := fun t ht => by
        rw [hv _ (hs ht.1).2]
        exact (hc' t ht.1).mono Icc_subset_Ici_self
      simpa using (H.flow.eq_flow_of_Icc h3 (right_mem_Icc.2 hr)).symm
    have hbw : ∀ r, 0 ≤ r → Θ (-r) (c' 0) = c r := fun r hr => by
      have h3 : IsMIntegralCurveOn (c ∘ fun t => t * (-1)) (fun q => -u q)
          {t | t * (-1) ∈ Ici (0 : ℝ)} := by
        simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)
      have h4 : IsMIntegralCurveOn (c ∘ fun t => t * (-1)) v (Icc (-r) 0) := fun t ht => by
        have h5 : t * (-1) ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith [ht.2])
        rw [comp_apply, hv _ (hs h5).1]
        exact (h3 t h5).mono fun t' ht' => show (0 : ℝ) ≤ t' * (-1) by linarith [ht'.2]
      have h5 := H.flow.eq_flow_of_Icc h4 (right_mem_Icc.2 (neg_nonpos.2 hr))
      simp only [comp_apply, mul_neg, mul_one, neg_zero, neg_neg, zero_sub, hc0] at h5
      rw [h5, H.flow.flow_neg_flow]
    obtain ⟨k', Φ, hΦ, -⟩ := hsad k
    have hvq : v (c' 0) ≠ 0 := by
      rw [hv _ (hs le_rfl).2]
      exact neg_ne_zero.2 hq
    obtain ⟨t, ht⟩ := exists_time_of_tendsto H hΦ (by rw [hv _ (hz _ (hb k)).le, hb, neg_zero]) hvq
      (by simpa [comp_def] using (hlim.congr' ((eventually_ge_atTop 0).mono fun r hr =>
        (hbw r hr).symm)).comp tendsto_neg_atBot_atTop)
    have h3 := (H.flow.monotone_height (c' 0)).ge_of_tendsto ((h.continuous.neg.tendsto _).comp
      (hlim'.congr' ((eventually_ge_atTop 0).mono fun r hr => (hfw r hr).symm))) t
    simp only [ht] at h3
    exact absurd h3 (not_le.2 hbj)

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- The side of a balanced diagram above its surface. -/
theorem isSide_upper (D : BalancedDiagram γ) : IsSide D.field D.height D.upperZero := by
  obtain ⟨v, Θ, s, -, -, hv, hz, -, H⟩ := D.exists_isSideFlow
  have hgl := D.isGradientLike
  have hb : ∀ j, D.field (D.upperZero j) = 0 := fun j => (hgl.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩)
  refine isSide_of_flow (isClimb_field D) H (fun q hq => congrArg Neg.neg (hv q hq)) hz hb
    hgl.2.2.1.2.1 fun j => ⟨2, ?_⟩
  exact (hgl.2.2.2.2.2.1 j).1.exists_isSaddleChart_neg
    (isOpen_lt hgl.2.1.continuous.abs continuous_const) (hz _ (hb j))
    fun q hq => congrArg Neg.neg (hv q (le_of_lt hq))

/-- The side of a balanced diagram below its surface, upside down. -/
theorem isSide_lower (D : BalancedDiagram γ) :
    IsSide (fun q => -D.field q) (fun q => -D.height q) D.lowerZero := by
  obtain ⟨v, Θ, s, -, -, hv, hz, H, -⟩ := D.exists_isSideFlow
  have hgl := D.isGradientLike
  have hb : ∀ i, D.field (D.lowerZero i) = 0 := fun i => (hgl.2.2.2.1 _).2 (Or.inl ⟨i, rfl⟩)
  refine isSide_of_flow (isClimb_field D).neg (v := v) (Θ := Θ) (s := s) (by simpa using H)
    (by simpa using hv) (by simpa using hz) (by simpa using hb) hgl.2.2.1.1 fun i => ⟨0, ?_⟩
  simp only [abs_neg]
  exact (hgl.2.2.2.2.1 i).1.exists_isSaddleChart
    (isOpen_lt hgl.2.1.continuous.abs continuous_const) (hz _ (hb i)) fun q hq => hv q (le_of_lt hq)

end Checks.Handles

end

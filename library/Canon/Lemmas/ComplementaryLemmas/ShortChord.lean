import Canon.Topology.Knot.Kontsevich.Tangle

/-!
# Short chords of a framed tangle and its shifted copy

* `ComplementaryLemmas.ShortChord.eventually_dist_lt`: the lengths of all short chords tend to zero with
  the shift.
* `ComplementaryLemmas.ShortChord.exists_forall_isShortChord`: let `x` be a point of a framed tangle at
  which the height is not critical.  If the shift is small, then exactly one point of the shifted
  copy near `x` lies at the same height, and a short chord joins it to `x`.
-/

noncomputable section

namespace ComplementaryLemmas.ShortChord

open Set Real Filter Topology
open scoped ContDiff

/-! ### Short chords are short -/

/-- On a bounded interval of parameters, the points of a curve and of its shifted copy at the same
height, with no critical point of the height between them, come near to one another for small
shifts. -/
theorem eventually_dist_lt_of_Icc {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (hf : Continuous f) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ Icc a b ×ˢ Icc a b,
      (∀ r ∈ uIoo p.1 p.2, deriv (fun r => γ r 2) r ≠ 0) → γ p.1 2 = (γ p.2 + ε • f p.2) 2 →
        dist (γ p.1) (γ p.2 + ε • f p.2) < δ := by
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
  have hγ2 : Continuous fun r => γ r 2 := by fun_prop
  by_cases hp : p.1 = p.2
  · have h1 : Continuous fun z : ℝ × ℝ × ℝ => dist (γ z.2.1) (γ z.2.2 + z.1 • f z.2.2) := by
      fun_prop
    have h := h1.tendsto (0, p)
    rw [zero_smul, add_zero, hp, dist_self] at h
    filter_upwards [h.eventually_lt_const hδ] with z hz _ _ using hz
  · by_cases hh : γ p.1 2 = γ p.2 2
    · obtain ⟨r, hr, hd⟩ := exists_isLocalExtr_uIoo hp hγ2.continuousOn hh
      have h1 : Continuous fun z : ℝ × ℝ × ℝ => z.2.1 ⊓ z.2.2 := by fun_prop
      have h2 : Continuous fun z : ℝ × ℝ × ℝ => z.2.1 ⊔ z.2.2 := by fun_prop
      filter_upwards [h1.tendsto (0, p) |>.eventually_lt_const hr.1,
        h2.tendsto (0, p) |>.eventually_const_lt hr.2] with z hz hz' h
      exact absurd hd.deriv_eq_zero (h r ⟨hz, hz'⟩)
    · have h1 : Continuous fun z : ℝ × ℝ × ℝ => γ z.2.1 2 - (γ z.2.2 + z.1 • f z.2.2) 2 := by
        fun_prop
      have h := h1.tendsto (0, p)
      rw [zero_smul, add_zero] at h
      filter_upwards [h.eventually_ne (sub_ne_zero.2 hh)] with z hz _ h'
      exact absurd h' (sub_ne_zero.1 hz)

/-- The statement of `eventually_dist_lt_of_Icc` for all parameters of a closed curve. -/
theorem eventually_dist_lt_of_periodic {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ} (hT : 0 < T)
    (hγ : Continuous γ) (hf : Continuous f) (hγT : Function.Periodic γ T)
    (hfT : Function.Periodic f T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s s' : ℝ, (∀ r ∈ uIoo s s', deriv (fun r => γ r 2) r ≠ 0) →
      γ s 2 = (γ s' + ε • f s') 2 → dist (γ s) (γ s' + ε • f s') < δ := by
  have hγ2 : Continuous fun r => γ r 2 := by fun_prop
  have hγ2T : Function.Periodic (fun r => γ r 2) T := fun r => by simp only [hγT r]
  have hdT : Function.Periodic (deriv fun r => γ r 2) T := fun r => by
    rw [← deriv_comp_add_const, funext hγ2T]
  filter_upwards [eventually_dist_lt_of_Icc hγ hf (-T) (2 * T) hδ] with ε h s s' hr hh
  have hss : |s' - s| ≤ T := by
    by_contra! hlt
    obtain ⟨r, hr1, hr2⟩ := exists_deriv_eq_zero (lt_add_of_pos_right (s ⊓ s') hT) hγ2.continuousOn
      (hγ2T _).symm
    refine hr r ⟨hr1.1, hr1.2.trans ?_⟩ hr2
    rw [← max_sub_min_eq_abs] at hlt
    linarith
  let n : ℤ := toIcoDiv hT 0 s'
  have hs' : s' - n • T ∈ Ico 0 T := by
    have := toIcoMod_mem_Ico hT 0 s'
    rwa [zero_add] at this
  have h' := h (s - n • T, s' - n • T) ?_ ?_ ?_
  · simpa only [hγT.sub_zsmul_eq, hfT.sub_zsmul_eq] using h'
  · rw [abs_le] at hss
    exact ⟨⟨by linarith [hs'.1], by linarith [hs'.2]⟩, by linarith [hs'.1], by linarith [hs'.2]⟩
  · intro r hr'
    rw [← hdT.zsmul n r]
    refine hr _ ?_
    simp only [uIoo, min_sub_sub_right, max_sub_sub_right] at hr'
    exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  · simpa only [hγT.sub_zsmul_eq, hfT.sub_zsmul_eq] using hh

variable {X : TangleSkeleton} (L : FramedTangle X)

/-- The lengths of the short chords tend to zero with the shift. -/
theorem eventually_dist_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x y, L.IsShortChord ε x y → dist x y < δ := by
  have h1 (i : Fin X.circles) := eventually_dist_lt_of_periodic two_pi_pos
    (L.circ_contDiff i).continuous (L.circFrame_contDiff i).continuous
    (fun r => by simp only [Circle.exp_add_two_pi]) (fun r => by simp only [Circle.exp_add_two_pi])
    hδ
  have h2 (j : Fin X.arcs) := eventually_dist_lt_of_Icc (L.arc_contDiff j).continuous
    (L.arcFrame_contDiff j).continuous 0 1 hδ
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with ε h1 h2 x y
  rintro ⟨hxy, i | j, s, hs, s', hs', hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h1 i s s' hr hxy
  · rw [dist_comm]
    exact h1 i s s' hr hxy.symm
  · exact h2 j (s, s') ⟨hs, hs'⟩ hr hxy
  · rw [dist_comm]
    exact h2 j (s, s') ⟨hs, hs'⟩ hr hxy.symm

/-! ### Points that are not critical have a short chord -/

/-- Near parameters at which the height of a curve is not critical, the height of the shifted curve
takes each value at most once if the shift is small. -/
theorem eventually_injOn_height {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hd : ∀ r ∈ Icc a b, deriv (fun r => γ r 2) r ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), InjOn (fun r => (γ r + ε • f r) 2) (Icc a b) := by
  have hγ2 : ContDiff ℝ ∞ fun r => γ r 2 := contDiff_euclidean.1 hγ 2
  have hf2 : ContDiff ℝ ∞ fun r => f r 2 := contDiff_euclidean.1 hf 2
  have hγ' := hγ2.continuous_deriv (by simp)
  have hf' := hf2.continuous_deriv (by simp)
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ r ∈ Icc a b,
      deriv (fun r => γ r 2) r + ε * deriv (fun r => f r 2) r ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have h1 : Continuous fun z : ℝ × ℝ =>
        deriv (fun r => γ r 2) z.2 + z.1 * deriv (fun r => f r 2) z.2 := by fun_prop
    have h2 := h1.tendsto (0, r)
    rw [zero_mul, add_zero] at h2
    exact h2.eventually_ne (hd r hr)
  filter_upwards [h] with ε h s hs s' hs' hh
  by_contra hne
  have hg (r : ℝ) : HasDerivAt (fun r => (γ r + ε • f r) 2)
      (deriv (fun r => γ r 2) r + ε * deriv (fun r => f r 2) r) r :=
    (hγ2.differentiable (by simp) r).hasDerivAt.add
      ((hf2.differentiable (by simp) r).hasDerivAt.const_mul ε)
  obtain ⟨r, hr, h0⟩ := exists_isLocalExtr_uIoo hne
    (fun r _ => (hg r).continuousAt.continuousWithinAt) hh
  exact h r (uIcc_subset_Icc hs hs' (uIoo_subset_uIcc_self hr)) (h0.hasDerivAt_eq_zero (hg r))

/-- Near a parameter at which the height of a curve is not critical, the shifted curve reaches the
height of the curve at this parameter if the shift is small. -/
theorem eventually_exists_height_eq {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (hf : Continuous f) {s ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ r ∈ Icc (s - ρ) (s + ρ), deriv (fun r => γ r 2) r ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ s' ∈ Icc (s - ρ) (s + ρ), (γ s' + ε • f s') 2 = γ s 2 := by
  have hγ2 : Continuous fun r => γ r 2 := by fun_prop
  have hi : InjOn (fun r => γ r 2) (Icc (s - ρ) (s + ρ)) := by
    intro r hr r' hr' h
    by_contra hne
    obtain ⟨x, hx, h0⟩ := exists_isLocalExtr_uIoo hne hγ2.continuousOn h
    exact hd x (uIcc_subset_Icc hr hr' (uIoo_subset_uIcc_self hx)) h0.deriv_eq_zero
  have hg (r : ℝ) : Tendsto (fun ε : ℝ => (γ r + ε • f r) 2) (𝓝 0) (𝓝 (γ r 2)) := by
    have h : Continuous fun ε : ℝ => (γ r + ε • f r) 2 := by fun_prop
    simpa using h.tendsto 0
  have hs : s ∈ Icc (s - ρ) (s + ρ) := ⟨by linarith, by linarith⟩
  have hle : s - ρ ≤ s + ρ := by linarith
  have hl := left_mem_Icc.2 hle
  have hr := right_mem_Icc.2 hle
  have hc (ε : ℝ) : ContinuousOn (fun r => (γ r + ε • f r) 2) (Icc (s - ρ) (s + ρ)) := by
    fun_prop
  rcases hγ2.continuousOn.strictMonoOn_of_injOn_Icc' hle hi with hm | hm
  · filter_upwards [(hg (s - ρ)).eventually_lt_const (hm hl hs (by linarith)),
      (hg (s + ρ)).eventually_const_lt (hm hs hr (by linarith))] with ε h1 h2
    exact intermediate_value_Icc hle (hc ε) ⟨h1.le, h2.le⟩
  · filter_upwards [(hg (s - ρ)).eventually_const_lt (hm hl hs (by linarith)),
      (hg (s + ρ)).eventually_lt_const (hm hs hr (by linarith))] with ε h1 h2
    exact intermediate_value_Icc' hle (hc ε) ⟨h2.le, h1.le⟩

/-- Suppose that the points of the sets `A ε` near the point `γ s` are the shifts `γ s' + ε • f s'`
with `s'` in `S` near `s`.  If the height of `γ` is not critical at `s`, then for small `ε` exactly
one point of `A ε` near `γ s` has its height, and no critical point lies between `s` and the
parameter of this point. -/
theorem exists_forall_existsUnique {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hf : ContDiff ℝ ∞ f) {s : ℝ} (hd : deriv (fun r => γ r 2) s ≠ 0) {S : Set ℝ} (hs : s ∈ S)
    (hS : S ∈ 𝓝 s ∨ f s 2 = 0) {A : ℝ → Set (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ ε, ∀ s' ∈ S, γ s' + ε • f s' ∈ A ε)
    (hA' : ∀ η > 0, ∃ r > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ A ε, dist (γ s) y < r →
      ∃ s' ∈ Icc (s - η) (s + η), y = γ s' + ε • f s') :
    ∃ r > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ s' ∈ S, (∀ r ∈ uIoo s s', deriv (fun r => γ r 2) r ≠ 0) ∧
      ∀ y, y ∈ A ε ∧ y 2 = γ s 2 ∧ dist (γ s) y < r ↔ y = γ s' + ε • f s' := by
  have hγ' := (contDiff_euclidean.1 hγ 2).continuous_deriv (by simp)
  obtain ⟨η, hη, hη'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hγ'.tendsto s).eventually_ne hd)
  simp only [Real.closedBall_eq_Icc] at hη'
  have hsη : s ∈ Icc (s - η) (s + η) := ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hAr⟩ := hA' η hη
  refine ⟨r, hr, ?_⟩
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ s' ∈ S, s' ∈ Icc (s - η) (s + η) ∧
      (γ s' + ε • f s') 2 = γ s 2 ∧ dist (γ s) (γ s' + ε • f s') < r := by
    have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝 s, dist (γ s) (γ z.2 + z.1 • f z.2) < r := by
      have h3 : Continuous fun z : ℝ × ℝ => dist (γ s) (γ z.2 + z.1 • f z.2) := by
        have := hγ.continuous
        have := hf.continuous
        fun_prop
      have h4 := h3.tendsto (0, s)
      rw [zero_smul, add_zero, dist_self, nhds_prod_eq] at h4
      exact h4.eventually_lt_const hr
    obtain ⟨p, hp, t, ht, hpt⟩ := eventually_prod_iff.1 h2
    rcases hS with hS | hS
    · obtain ⟨ρ, hρ, hρ'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
        (ht.and ((eventually_mem_set.2 hS).and
          (eventually_mem_set.2 (Icc_mem_nhds (sub_lt_self s hη) (lt_add_of_pos_right s hη)))))
      simp only [Real.closedBall_eq_Icc] at hρ'
      filter_upwards [hp, eventually_exists_height_eq hγ.continuous hf.continuous hρ
        fun r hr => hη' (hρ' hr).2.2] with ε hε ⟨s', hs', h⟩
      exact ⟨s', (hρ' hs').2.1, (hρ' hs').2.2, h, hpt hε (hρ' hs').1⟩
    · filter_upwards [hp] with ε hε
      exact ⟨s, hs, hsη, by simp [hS], hpt hε ht.self_of_nhds⟩
  filter_upwards [h1, hAr, eventually_injOn_height hγ hf fun r hr => hη' hr] with ε h1 h2 h3
  obtain ⟨s', hs', hs'η, hh, hlt⟩ := h1
  refine ⟨s', hs', fun r hr => hη' (uIcc_subset_Icc hsη hs'η (uIoo_subset_uIcc_self hr)),
    fun y => ⟨fun ⟨hy, hy2, hyr⟩ => ?_, ?_⟩⟩
  · obtain ⟨s'', hs'', rfl⟩ := h2 y hy hyr
    rw [h3 hs'' hs'η (hy2.trans hh.symm)]
  · rintro rfl
    exact ⟨hA ε s' hs', hh, hlt⟩

/-- A map on the circle is continuous if it depends continuously on the angle. -/
theorem continuous_of_comp_exp {E : Type*} [TopologicalSpace E] {g : Circle → E}
    (h : Continuous fun t => g (Circle.exp t)) : Continuous g :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).continuous_iff.2 h

/-- The framing vector at a point of a framed tangle. -/
def frame (p : X.Point) : EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun q : Fin X.circles × Circle => L.circFrame q.1 q.2)
    (fun q : Fin X.arcs × unitInterval => L.arcFrame q.1 q.2) p

/-- The copy of a framed tangle shifted by `ε` along the framing. -/
def shiftedCopy (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun p => L.toFun p + ε • frame L p

theorem continuous_toFun : Continuous L.toFun :=
  continuous_sumElim.2 ⟨continuous_prod_of_discrete_left.2 fun i =>
    continuous_of_comp_exp (L.circ_contDiff i).continuous, continuous_prod_of_discrete_left.2
      fun j => (L.arc_contDiff j).continuous.comp continuous_subtype_val⟩

theorem continuous_frame : Continuous (frame L) :=
  continuous_sumElim.2 ⟨continuous_prod_of_discrete_left.2 fun i =>
    continuous_of_comp_exp (L.circFrame_contDiff i).continuous, continuous_prod_of_discrete_left.2
      fun j => (L.arcFrame_contDiff j).continuous.comp continuous_subtype_val⟩

/-- The points of the shifted copy near a point of the tangle are shifts of points near it. -/
theorem exists_forall_mem_shiftedCopy (p : X.Point) {U : Set X.Point} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ shiftedCopy L ε, dist (L.toFun p) y < r →
      ∃ q ∈ U, y = L.toFun q + ε • frame L q := by
  have he := ((continuous_toFun L).isClosedEmbedding L.injective).isInducing.nhds_eq_comap p
  obtain ⟨r, hr, hrU⟩ := (Metric.nhds_basis_ball.comap L.toFun).mem_iff.1 (he ▸ hU)
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ univ, ‖ε • frame L q‖ < r / 2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have h1 : Continuous fun z : ℝ × X.Point => ‖z.1 • frame L z.2‖ := by
      have := continuous_frame L
      fun_prop
    have h2 := h1.tendsto (0, q)
    rw [zero_smul, norm_zero] at h2
    exact h2.eventually_lt_const (half_pos hr)
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [h] with ε hε
  rintro _ ⟨q, rfl⟩ hq
  refine ⟨q, hrU ?_, rfl⟩
  have h1 := dist_triangle_right (L.toFun q) (L.toFun p) (L.toFun q + ε • frame L q)
  rw [dist_self_add_right] at h1
  exact Metric.mem_ball.2
    (h1.trans_lt ((add_lt_add (hε q (mem_univ q)) hq).trans_eq (add_halves r)))

/-- Let `x` be a point of a framed tangle at which the height is not critical.  If the shift is
small, then exactly one point of the shifted copy near `x` lies at the height of `x`, and a short
chord joins it to `x`. -/
theorem exists_forall_isShortChord (c : X.Component) {s : ℝ} (hs : s ∈ X.paramDomain c)
    (hd : deriv (fun r => L.curve c r 2) s ≠ 0) :
    ∃ r > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y, L.IsShortChord ε (L.curve c s) y ∧
      ∀ y', y' ∈ shiftedCopy L ε ∧ y' 2 = L.curve c s 2 ∧ dist (L.curve c s) y' < r ↔ y' = y := by
  rcases c with i | j
  · have hA (η : ℝ) (hη : 0 < η) : ∃ r > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ shiftedCopy L ε,
        dist (L.circ i (Circle.exp s)) y < r → ∃ s' ∈ Icc (s - η) (s + η),
          y = L.circ i (Circle.exp s') + ε • L.circFrame i (Circle.exp s') := by
      have hU : Sum.inl '' ({i} ×ˢ (Circle.exp '' Ioo (s - η) (s + η))) ∈
          𝓝 (.inl (i, Circle.exp s) : X.Point) :=
        (isOpenMap_inl _ ((isOpen_discrete _).prod
          (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo))).mem_nhds
            (mem_image_of_mem _ ⟨rfl, mem_image_of_mem _ ⟨by linarith, by linarith⟩⟩)
      obtain ⟨r, hr, h⟩ := exists_forall_mem_shiftedCopy L _ hU
      refine ⟨r, hr, h.mono fun ε h y hy hyr => ?_⟩
      obtain ⟨_, ⟨⟨i', _⟩, ⟨rfl, s', hs', rfl⟩, rfl⟩, rfl⟩ := h y hy hyr
      exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩
    obtain ⟨r, hr, h⟩ := exists_forall_existsUnique (L.circ_contDiff i) (L.circFrame_contDiff i) hd
      (mem_univ s) (.inl univ_mem) (A := shiftedCopy L)
      (fun ε s' _ => ⟨.inl (i, Circle.exp s'), rfl⟩) hA
    refine ⟨r, hr, h.mono fun ε ⟨s', hs', hr', h⟩ => ⟨_, ?_, h⟩⟩
    exact ⟨((h _).2 rfl).2.1.symm, .inl i, s, mem_univ s, s', hs', hr', .inl ⟨rfl, rfl⟩⟩
  · have hA (η : ℝ) (hη : 0 < η) : ∃ r > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ shiftedCopy L ε,
        dist (L.arc j s) y < r → ∃ s' ∈ Icc (s - η) (s + η),
          y = L.arc j s' + ε • L.arcFrame j s' := by
      have hU : Sum.inr '' ({j} ×ˢ ((↑) ⁻¹' Ioo (s - η) (s + η))) ∈
          𝓝 (.inr (j, ⟨s, hs⟩) : X.Point) :=
        (isOpenMap_inr _ ((isOpen_discrete _).prod
          (isOpen_Ioo.preimage continuous_subtype_val))).mem_nhds
            (mem_image_of_mem _ ⟨rfl, by simpa using hη, by simpa using hη⟩)
      obtain ⟨r, hr, h⟩ := exists_forall_mem_shiftedCopy L _ hU
      refine ⟨r, hr, h.mono fun ε h y hy hyr => ?_⟩
      obtain ⟨_, ⟨⟨j', s'⟩, ⟨rfl, hs'⟩, rfl⟩, rfl⟩ := h y hy hyr
      exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩
    have hS : Icc (0 : ℝ) 1 ∈ 𝓝 s ∨ L.arcFrame j s 2 = 0 := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
      · exact .inr (by simpa using congrArg (fun v => v 2) (L.arcFrame_end j false))
      · exact .inr (by simpa using congrArg (fun v => v 2) (L.arcFrame_end j true))
      · exact .inl (Icc_mem_nhds hs.1 hs.2)
    obtain ⟨r, hr, h⟩ := exists_forall_existsUnique (L.arc_contDiff j) (L.arcFrame_contDiff j) hd
      hs hS (A := shiftedCopy L) (fun ε s' hs' => ⟨.inr (j, ⟨s', hs'⟩), rfl⟩) hA
    refine ⟨r, hr, h.mono fun ε ⟨s', hs', hr', h⟩ => ⟨_, ?_, h⟩⟩
    exact ⟨((h _).2 rfl).2.1.symm, .inr j, s, hs, s', hs', hr', .inl ⟨rfl, rfl⟩⟩

end ComplementaryLemmas.ShortChord

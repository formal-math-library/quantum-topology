import Canon.Lemmas.Analysis.LineTransport

/-!
# Transport by a connection with compact support in the fibres

Let `ξ` be a smooth connection on the product of a finite-dimensional space `E` with an open set `Ω`
of a base `S` with parameters, with compact support in the fibres over compact parts of `Ω`.  If the
fibres of `Ω` over the parameters are star-shaped about a point `b`, then the transport from `b`
along straight lines is a smooth family of diffeomorphisms of `E` over `Ω`.

## Main definitions

* `LineTransport.IsFibred Ω b ξ`: the hypotheses.
* `LineTransport.push Ω b ξ`, `LineTransport.pull Ω b ξ`: the transport from `b`, and to `b`.

## Main results

* `LineTransport.IsFibred.contDiffOn_push`, `LineTransport.IsFibred.contDiffOn_pull`: they are
  smooth.
* `LineTransport.IsFibred.pull_push`, `LineTransport.IsFibred.push_pull`: they are inverse to each
  other.
* `LineTransport.IsFibred.pull_eq_pull`: the transport to `b` is constant along horizontal curves.
* `LineTransport.IsFibred.apply_push_le_iff`: it preserves the sides of a hyperplane to which the
  connection is tangent.
-/

open Set Filter Topology
open scoped ContDiff Manifold NNReal

noncomputable section

namespace LineTransport

variable {E S V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The horizontal lift of the vectors of the base for the connection `ξ`. -/
def lift (ξ : E × S × V → S →L[ℝ] E) (z : E × S × V) : S →L[ℝ] E × S × V :=
  (ContinuousLinearMap.inl ℝ E (S × V)).comp (ξ z) +
    (ContinuousLinearMap.inr ℝ E (S × V)).comp (ContinuousLinearMap.inl ℝ S V)

/-- The transport from the point `b` of the base to another point. -/
def push (Ω : Set (S × V)) (b : S) (ξ : E × S × V → S →L[ℝ] E) (z : E × S × V) : E :=
  (endPoint (univ ×ˢ Ω) (lift ξ) (z.1, b, z.2.2) (z.2.1 - b)).1

/-- The transport from a point of the base to the point `b`. -/
def pull (Ω : Set (S × V)) (b : S) (ξ : E × S × V → S →L[ℝ] E) (z : E × S × V) : E :=
  (endPoint (univ ×ˢ Ω) (lift ξ) z (b - z.2.1)).1

/-- The connection `ξ` is smooth over the open set `Ω`, whose fibres are star-shaped about `b`, and
has compact support in the fibres over compact parts of `Ω`. -/
structure IsFibred (Ω : Set (S × V)) (b : S) (ξ : E × S × V → S →L[ℝ] E) : Prop where
  isOpen : IsOpen Ω
  star : ∀ w v, (b + w, v) ∈ Ω → ∀ t ∈ Icc (0 : ℝ) 1, (b + t • w, v) ∈ Ω
  contDiffOn : ContDiffOn ℝ ∞ ξ (univ ×ˢ Ω)
  compact : ∀ C ⊆ Ω, IsCompact C → ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ p ∈ C, ξ (x, p) = 0

/-- The curve `g` is horizontal over the point `b + t • w` of a straight line. -/
def IsHorizontalAt (Ω : Set (S × V)) (b : S) (ξ : E × S × V → S →L[ℝ] E) (w : S) (v : V) (g : ℝ → E)
    (t : ℝ) : Prop :=
  (b + t • w, v) ∈ Ω ∧ HasDerivAt g (ξ (g t, b + t • w, v) w) t

section

variable {Ω : Set (S × V)} {b : S} {ξ : E × S × V → S →L[ℝ] E} {w : S} {v : V} {g : ℝ → E} {s t : ℝ}

/-- A curve that is horizontal between two times is a transport curve. -/
theorem isCurve_of_isHorizontalAt (h : ∀ r ∈ uIcc s t, IsHorizontalAt Ω b ξ w v g r) :
    IsCurve (univ ×ˢ Ω) (lift ξ) ((t - s) • w) fun τ =>
      (g (s + τ * (t - s)), b + (s + τ * (t - s)) • w, v) := by
  intro τ hτ
  have hr : s + τ * (t - s) ∈ uIcc s t := by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨τ, hτ, rfl⟩
  obtain ⟨hΩ, hd⟩ := h _ hr
  refine ⟨⟨mem_univ _, hΩ⟩, ?_⟩
  have hl : HasDerivAt (fun τ : ℝ => s + τ * (t - s)) (t - s) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (t - s)).const_add s
  have h1 := hd.scomp τ hl
  have h2 : HasDerivAt (fun τ : ℝ => b + (s + τ * (t - s)) • w) ((t - s) • w) τ :=
    (hl.smul_const w).const_add b
  refine (h1.prodMk (h2.prodMk (hasDerivAt_const τ v))).congr_deriv ?_
  simp [lift]

namespace IsFibred

variable (hξ : IsFibred Ω b ξ)

include hξ

/-- The horizontal lift is smooth. -/
theorem contDiffOn_lift : ContDiffOn ℝ ∞ (lift ξ) (univ ×ˢ Ω) :=
  (contDiffOn_const.clm_comp hξ.contDiffOn).add contDiffOn_const

/-- Over a compact part of a line in `Ω` the connection is a field that depends on time and has
compact support. -/
theorem exists_timeField {T : Set ℝ} (hT : IsCompact T) (h : ∀ t ∈ T, (b + t • w, v) ∈ Ω) :
    ∃ F : ℝ × E → E, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ᶠ t in 𝓝ˢ T, (b + t • w, v) ∈ Ω ∧ ∀ x, F (t, x) = ξ (x, b + t • w, v) w := by
  let l : ℝ → S × V := fun t => (b + t • w, v)
  have hl : ContDiff ℝ ∞ l := by fun_prop
  have hO : IsOpen (l ⁻¹' Ω) := hξ.isOpen.preimage hl.continuous
  obtain ⟨T₁, hT₁, hTT₁, hT₁Ω⟩ := exists_compact_between hT hO h
  obtain ⟨T₂, hT₂, hT₁T₂, hT₂Ω⟩ := exists_compact_between hT₁ hO hT₁Ω
  obtain ⟨χ, hχs, -, hχsupp, hχone⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, ℝ) (n := ⊤)
    (s := interior T₂) (t := T₁) isOpen_interior hT₁.isClosed hT₁T₂
  have hχ : ContDiff ℝ ∞ χ := hχs.contDiff
  have hχT : tsupport χ ⊆ T₂ := closure_minimal (hχsupp.le.trans interior_subset) hT₂.isClosed
  have hχ0 : ∀ t ∉ T₂, χ t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hχT h)
  obtain ⟨K, hK, hK0⟩ := hξ.compact (l '' T₂) (image_subset_iff.2 hT₂Ω) (hT₂.image hl.continuous)
  refine ⟨fun p => χ p.1 • ξ (p.2, l p.1) w, contDiff_iff_contDiffAt.2 fun p => ?_,
    HasCompactSupport.of_support_subset_isCompact (hT₂.prod hK) fun p hp => ?_, ?_⟩
  · by_cases hp : p.1 ∈ tsupport χ
    · have h1 : ContDiffAt ℝ ∞ ξ (p.2, l p.1) := hξ.contDiffOn.contDiffAt
        ((isOpen_univ.prod hξ.isOpen).mem_nhds ⟨mem_univ _, hT₂Ω (hχT hp)⟩)
      have h2 : ContDiff ℝ ∞ fun p : ℝ × E => (p.2, l p.1) :=
        contDiff_snd.prodMk (hl.comp contDiff_fst)
      exact (hχ.comp contDiff_fst).contDiffAt.smul ((h1.comp p h2.contDiffAt).clm_apply
        contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds hp]
        with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
  · by_contra hmem
    apply hp
    simp only
    by_cases h' : p.1 ∈ T₂
    · rw [hK0 _ (fun h => hmem ⟨h', h⟩) _ ⟨_, h', rfl⟩, zero_apply, smul_zero]
    · rw [hχ0 _ h', zero_smul]
  · filter_upwards [isOpen_interior.mem_nhdsSet.2 hTT₁] with t ht
    have ht := interior_subset ht
    refine ⟨hT₁Ω ht, fun x => ?_⟩
    simp only [(hχone t).1 ht, one_smul, l]

/-- The line from `b` to a point over `Ω` lies over `Ω`. -/
theorem mem_of_mem_uIcc (h : (b + t • w, v) ∈ Ω) : ∀ r ∈ uIcc 0 t, (b + r • w, v) ∈ Ω := by
  rw [← segment_eq_uIcc, segment_eq_image']
  rintro _ ⟨τ, hτ, rfl⟩
  simpa [smul_smul] using hξ.star _ _ h τ hτ

variable [FiniteDimensional ℝ E]

/-- There is a horizontal curve over every compact part of a line in `Ω`. -/
theorem exists_isHorizontalAt {T : Set ℝ} (hT : IsCompact T) (h : ∀ t ∈ T, (b + t • w, v) ∈ Ω)
    (x : E) (t₀ : ℝ) : ∃ g : ℝ → E, g t₀ = x ∧ ∀ᶠ t in 𝓝ˢ T, IsHorizontalAt Ω b ξ w v g t := by
  obtain ⟨F, hF, hFc, hFξ⟩ := hξ.exists_timeField hT h
  obtain ⟨k, hk⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  obtain ⟨C, hC⟩ := hFc.exists_bound_of_continuous hF.continuous
  have := FiniteDimensional.complete ℝ E
  obtain ⟨g, hg0, hg⟩ := LipschitzFlow.exists_isSol (v := fun t x => F (t, x)) (K := k)
    (C := C.toNNReal)
    (fun t => by simpa [Function.comp_def] using hk.comp (LipschitzWith.prodMk_left t))
    (fun x => hF.continuous.comp' (by fun_prop))
    (fun t x => (hC _).trans (Real.le_coe_toNNReal C)) t₀ x
  exact ⟨g, hg0, hFξ.mono fun t ht => ⟨ht.1, (hg t).congr_deriv (ht.2 _)⟩⟩

/-- There is a horizontal curve over the line from `b` to a point over `Ω`. -/
theorem exists_isHorizontalAt_uIcc (h : (b + t • w, v) ∈ Ω) (x : E) (t₀ : ℝ) :
    ∃ g : ℝ → E, g t₀ = x ∧ ∀ᶠ r in 𝓝ˢ (uIcc 0 t), IsHorizontalAt Ω b ξ w v g r :=
  hξ.exists_isHorizontalAt isCompact_uIcc (hξ.mem_of_mem_uIcc h) x t₀

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ V]

/-- The transport along a horizontal curve. -/
theorem endPoint_eq_of_isHorizontalAt (h : ∀ r ∈ uIcc s t, IsHorizontalAt Ω b ξ w v g r) :
    endPoint (univ ×ˢ Ω) (lift ξ) (g s, b + s • w, v) ((t - s) • w) = (g t, b + t • w, v) := by
  refine (endPoint_eq (isOpen_univ.prod hξ.isOpen) hξ.contDiffOn_lift (isCurve_of_isHorizontalAt h)
    ?_).trans ?_ <;> simp

/-- Horizontal curves that meet over a line agree. -/
theorem eq_of_isHorizontalAt {g' : ℝ → E} (h : ∀ r ∈ uIcc s t, IsHorizontalAt Ω b ξ w v g r)
    (h' : ∀ r ∈ uIcc s t, IsHorizontalAt Ω b ξ w v g' r) (hs : g s = g' s) : g t = g' t := by
  have e := hξ.endPoint_eq_of_isHorizontalAt h
  rw [hs, hξ.endPoint_eq_of_isHorizontalAt h'] at e
  exact (congrArg Prod.fst e).symm

/-- The transport from `b` goes to the end of a horizontal curve. -/
theorem push_eq (h : ∀ r ∈ uIcc 0 t, IsHorizontalAt Ω b ξ w v g r) :
    push Ω b ξ (g 0, b + t • w, v) = g t := by
  have e := hξ.endPoint_eq_of_isHorizontalAt h
  rw [zero_smul, add_zero, sub_zero] at e
  simp only [push, add_sub_cancel_left, e]

/-- The transport to `b` goes to the start of a horizontal curve. -/
theorem pull_eq (h : ∀ r ∈ uIcc 0 t, IsHorizontalAt Ω b ξ w v g r) :
    pull Ω b ξ (g t, b + t • w, v) = g 0 := by
  have e := hξ.endPoint_eq_of_isHorizontalAt (uIcc_comm 0 t ▸ h)
  rw [zero_sub, neg_smul] at e
  simp only [pull, sub_add_cancel_left, e]

/-- The transport to `b` undoes the transport from `b`. -/
theorem pull_push (x : E) {p : S × V} (hp : p ∈ Ω) : pull Ω b ξ (push Ω b ξ (x, p), p) = x := by
  have e : (b + (1 : ℝ) • (p.1 - b), p.2) = p := by simp
  obtain ⟨g, rfl, hg⟩ := hξ.exists_isHorizontalAt_uIcc (e.symm ▸ hp) x 0
  have h1 := hξ.push_eq hg.self_of_nhdsSet
  have h2 := hξ.pull_eq hg.self_of_nhdsSet
  rw [e] at h1 h2
  rw [h1, h2]

/-- The transport from `b` undoes the transport to `b`. -/
theorem push_pull (x : E) {p : S × V} (hp : p ∈ Ω) : push Ω b ξ (pull Ω b ξ (x, p), p) = x := by
  have e : (b + (1 : ℝ) • (p.1 - b), p.2) = p := by simp
  obtain ⟨g, rfl, hg⟩ := hξ.exists_isHorizontalAt_uIcc (e.symm ▸ hp) x 1
  have h1 := hξ.push_eq hg.self_of_nhdsSet
  have h2 := hξ.pull_eq hg.self_of_nhdsSet
  rw [e] at h1 h2
  rw [h2, h1]

/-- Over `b` the transport is the identity. -/
theorem push_self (x : E) (h : (b, v) ∈ Ω) : push Ω b ξ (x, b, v) = x := by
  obtain ⟨g, rfl, hg⟩ := hξ.exists_isHorizontalAt_uIcc (t := 0) (w := 0) (by simpa using h) x 0
  simpa using hξ.push_eq hg.self_of_nhdsSet

/-- The transport from `b` is smooth. -/
theorem contDiffOn_push : ContDiffOn ℝ ∞ (push Ω b ξ) (univ ×ˢ Ω) := by
  rintro ⟨x, u, v⟩ ⟨-, hp⟩
  have e : (b + (1 : ℝ) • (u - b), v) = (u, v) := by simp
  obtain ⟨g, rfl, hg⟩ := hξ.exists_isHorizontalAt_uIcc (e.symm ▸ hp) x 0
  have h := contDiffAt_endPoint (isOpen_univ.prod hξ.isOpen) hξ.contDiffOn_lift
    (isCurve_of_isHorizontalAt hg.self_of_nhdsSet)
  simp only [zero_mul, add_zero, sub_zero, zero_smul, one_smul] at h
  have h' : ContDiff ℝ ∞ fun z : E × S × V => ((z.1, b, z.2.2), z.2.1 - b) := by fun_prop
  exact (contDiffAt_fst.comp _ (h.comp (g 0, u, v) h'.contDiffAt)).contDiffWithinAt

/-- The transport to `b` is smooth. -/
theorem contDiffOn_pull : ContDiffOn ℝ ∞ (pull Ω b ξ) (univ ×ˢ Ω) := by
  rintro ⟨x, u, v⟩ ⟨-, hp⟩
  have e : (b + (1 : ℝ) • (u - b), v) = (u, v) := by simp
  obtain ⟨g, rfl, hg⟩ := hξ.exists_isHorizontalAt_uIcc (e.symm ▸ hp) x 1
  have h := contDiffAt_endPoint (isOpen_univ.prod hξ.isOpen) hξ.contDiffOn_lift
    (isCurve_of_isHorizontalAt (uIcc_comm (0 : ℝ) 1 ▸ hg.self_of_nhdsSet))
  simp only [zero_mul, add_zero, zero_sub, neg_smul, one_smul, neg_sub, add_sub_cancel] at h
  have h' : ContDiff ℝ ∞ fun z : E × S × V => (z, b - z.2.1) := by fun_prop
  exact (contDiffAt_fst.comp _ (h.comp (g 1, u, v) h'.contDiffAt)).contDiffWithinAt

/-- The transport from `b` is horizontal. -/
theorem isHorizontalAt_push (x : E) (h : (b + t • w, v) ∈ Ω) :
    IsHorizontalAt Ω b ξ w v (fun t => push Ω b ξ (x, b + t • w, v)) t := by
  obtain ⟨g, rfl, hg⟩ := hξ.exists_isHorizontalAt_uIcc h x 0
  have he : ∀ᶠ r in 𝓝 t, push Ω b ξ (g 0, b + r • w, v) = g r := by
    have h1 := mem_nhdsSet_iff_forall.1 hg t right_mem_uIcc
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [Metric.ball_mem_nhds t hε] with r hr
    refine hξ.push_eq fun q hq => ?_
    rcases uIcc_subset_uIcc_union_uIcc (b := t) hq with hq | hq
    · exact hg.self_of_nhdsSet q hq
    · exact h2 ((convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hr hq)
  refine ⟨h, ((hg.self_of_nhdsSet t right_mem_uIcc).2.congr_of_eventuallyEq he).congr_deriv ?_⟩
  simp only [he.self_of_nhds]

/-- **The transport to `b` is constant along horizontal curves.** -/
theorem pull_eq_pull (h : ∀ r ∈ uIcc s t, IsHorizontalAt Ω b ξ w v g r) :
    pull Ω b ξ (g s, b + s • w, v) = pull Ω b ξ (g t, b + t • w, v) := by
  have hs := hξ.mem_of_mem_uIcc (h s left_mem_uIcc).1
  have ht := hξ.mem_of_mem_uIcc (h t right_mem_uIcc).1
  obtain ⟨k, hk, hk'⟩ := hξ.exists_isHorizontalAt (isCompact_uIcc.union isCompact_uIcc)
    (union_subset hs ht) (g s) s
  have hk' := hk'.self_of_nhdsSet
  have e := hξ.eq_of_isHorizontalAt h (fun r hr => hk' r ?_) hk.symm
  · rw [e, ← hk, hξ.pull_eq fun r hr => hk' r (.inl hr), hξ.pull_eq fun r hr => hk' r (.inr hr)]
  · rw [uIcc_comm 0 s]
    exact uIcc_subset_uIcc_union_uIcc hr

/-- Points where the connection vanishes over a parameter do not move. -/
theorem push_eq_self {x : E} (hx : ∀ u, (u, v) ∈ Ω → ξ (x, u, v) = 0) {u : S} (hu : (u, v) ∈ Ω) :
    push Ω b ξ (x, u, v) = x := by
  have e : (b + (1 : ℝ) • (u - b), v) = (u, v) := by simp
  have h := hξ.push_eq (g := fun _ => x) (w := u - b) (v := v) (t := 1) fun r hr => by
    have hr := hξ.mem_of_mem_uIcc (e.symm ▸ hu) r hr
    refine ⟨hr, (hasDerivAt_const r x).congr_deriv ?_⟩
    rw [hx _ hr, zero_apply]
  rwa [e] at h

/-- A horizontal curve stays in a hyperplane to which the connection is tangent. -/
theorem apply_eq_of_isHorizontalAt {f : E →L[ℝ] ℝ} {c : ℝ}
    (hf : ∀ x, f x = c → ∀ u, (u, v) ∈ Ω → ∀ w, f (ξ (x, u, v) w) = 0)
    (h : ∀ r ∈ uIcc s t, IsHorizontalAt Ω b ξ w v g r) (hs : f (g s) = c) : f (g t) = c := by
  by_cases h0 : f = 0
  · rw [h0] at hs ⊢
    exact hs
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 h0
  let p : E →L[ℝ] E := .id ℝ E - f.smulRight ((f a)⁻¹ • a)
  have hp : ∀ y, p y = y - f y • (f a)⁻¹ • a := fun y => rfl
  have hfp : ∀ y, f (p y) = 0 := fun y => by
    rw [hp, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ ha, mul_one,
      sub_self]
  have hξ' : IsFibred Ω b fun z => p.comp (ξ z) :=
    ⟨hξ.isOpen, hξ.star, contDiffOn_const.clm_comp hξ.contDiffOn, fun C hC hCc => by
      obtain ⟨K, hK, hK0⟩ := hξ.compact C hC hCc
      exact ⟨K, hK, fun x hx q hq => by rw [hK0 x hx q hq, ContinuousLinearMap.comp_zero]⟩⟩
  obtain ⟨k, hk, hk'⟩ := hξ'.exists_isHorizontalAt isCompact_uIcc (fun r hr => (h r hr).1) (g s) s
  have hk' := hk'.self_of_nhdsSet
  have hc : ∀ r ∈ uIcc s t, f (k r) = c := fun r hr => by
    have h1 := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => f (k r))
      (C := 0) (fun q hq => (f.hasFDerivAt.comp_hasDerivAt q (hk' q hq).2).hasDerivWithinAt)
      (fun q _ => (congrArg norm (hfp _)).trans_le norm_zero.le) left_mem_uIcc hr
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hk, hs] at h1
    exact h1
  have e := hξ.eq_of_isHorizontalAt h (fun r hr => ⟨(hk' r hr).1, (hk' r hr).2.congr_deriv ?_⟩)
    hk.symm
  · rw [e, hc t right_mem_uIcc]
  · change p (ξ (k r, b + r • w, v) w) = _
    rw [hp, hf _ (hc r hr) _ (hk' r hr).1, zero_smul, sub_zero]

/-- A horizontal curve stays on its side of a hyperplane to which the connection is tangent. -/
theorem apply_le_of_isHorizontalAt {f : E →L[ℝ] ℝ} {c : ℝ}
    (hf : ∀ x, f x = c → ∀ u, (u, v) ∈ Ω → ∀ w, f (ξ (x, u, v) w) = 0)
    (h : ∀ r ∈ uIcc s t, IsHorizontalAt Ω b ξ w v g r) (hs : f (g s) ≤ c) : f (g t) ≤ c := by
  by_contra! ht
  have hc : ContinuousOn (fun r => f (g r)) (uIcc s t) := fun r hr =>
    (f.continuous.continuousAt.comp (h r hr).2.continuousAt).continuousWithinAt
  obtain ⟨r, hr, hrc⟩ := intermediate_value_uIcc hc (mem_uIcc.2 (.inl ⟨hs, ht.le⟩))
  exact ht.ne' (hξ.apply_eq_of_isHorizontalAt hf
    (fun q hq => h q (uIcc_subset_uIcc_right hr hq)) hrc)

/-- The transport preserves the sides of a hyperplane to which the connection is tangent. -/
theorem apply_push_le_iff {f : E →L[ℝ] ℝ} {c : ℝ}
    (hf : ∀ x, f x = c → ∀ u, (u, v) ∈ Ω → ∀ w, f (ξ (x, u, v) w) = 0) (x : E) {u : S}
    (hu : (u, v) ∈ Ω) : f (push Ω b ξ (x, u, v)) ≤ c ↔ f x ≤ c := by
  have e : (b + (1 : ℝ) • (u - b), v) = (u, v) := by simp
  obtain ⟨g, rfl, hg⟩ := hξ.exists_isHorizontalAt_uIcc (e.symm ▸ hu) x 0
  have h := hξ.push_eq hg.self_of_nhdsSet
  rw [e] at h
  rw [h]
  exact ⟨hξ.apply_le_of_isHorizontalAt hf (uIcc_comm (0 : ℝ) 1 ▸ hg.self_of_nhdsSet),
    hξ.apply_le_of_isHorizontalAt hf hg.self_of_nhdsSet⟩

end IsFibred

end

end LineTransport

end

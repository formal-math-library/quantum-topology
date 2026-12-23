import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Bordant
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreRetraction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Nearby invariant members are bordant

In a sliced family of members invariant in `Y` the members near a given one are graphs over it:
a retraction onto the fibres, smooth along the fibres, shifts them onto it.  The shift, faded out
along a direction `η` of `Y`, gives bordisms to the given member, continuous in the parameter,
with the values carried along a path of parameters.

## Main results

* `CobordismProgram.Emptying.IsSliced.exists_nhds_isBordant`
-/

open Set Filter Metric Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace ContDiff

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point which a close map sends to a fixed point of it, shifted to a fixed point of the other,
is that fixed point. -/
theorem eq_of_shift {B : Set E} (hB : Convex ℝ B) {p q : E → E} {p' q' : E → E →L[ℝ] E}
    {a w σ : E} (ha : a ∈ B) (hw : w ∈ B) (hp : ∀ u ∈ B, HasFDerivAt p (p' u) (u + σ))
    (hq : ∀ u ∈ B, HasFDerivAt q (q' u) u) (hpq : ∀ u ∈ B, ‖p' u - q' u‖ ≤ 1 / 2)
    (hqa : q a = a) (hqw : q w = a) (hpa : p (a + σ) = a + σ) (hpw : p (w + σ) = w + σ) :
    w = a := by
  let φ : E → E := fun u ↦ p (u + σ) - q u
  have hd : ∀ u ∈ B, HasFDerivWithinAt φ (p' u - q' u) B u := fun u hu ↦ by
    have h₁ : HasFDerivAt (fun u ↦ p (u + σ)) (p' u) u :=
      (hp u hu).comp u ((hasFDerivAt_id u).add_const σ)
    exact (h₁.sub (hq u hu)).hasFDerivWithinAt
  have h := hB.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hpq ha hw
  simp only [φ, hpw, hqw, hpa, hqa] at h
  rw [show w + σ - a - (a + σ - a) = w - a by abel] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (w - a)]))

/-- A vector annihilated by a map and moved to a fixed vector of a close one vanishes. -/
theorem eq_zero_of_fixed {A A' : E →L[ℝ] E} {v u : E} {M ε : ℝ} (hε : (M + 2) * ε < 1)
    (hA : ‖A‖ ≤ M) (hAA' : ‖A - A'‖ ≤ ε) (hu : ‖u - v‖ ≤ ε * ‖v‖) (hfix : A u = u)
    (hv : A' v = 0) : v = 0 := by
  have h₁ : u = A (u - v) + (A - A') v := by
    rw [map_sub, sub_apply, hv, sub_zero, hfix, sub_add_cancel]
  have h₂ : ‖u‖ ≤ M * (ε * ‖v‖) + ε * ‖v‖ := by
    refine (congrArg norm h₁).le.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · exact (A.le_opNorm _).trans
        (mul_le_mul hA hu (norm_nonneg _) ((norm_nonneg A).trans hA))
    · exact ((A - A').le_opNorm v).trans (mul_le_mul_of_nonneg_right hAA' (norm_nonneg v))
  have h₃ : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
    simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' v u
  have h₄ : ‖v‖ ≤ (M + 2) * ε * ‖v‖ := by linarith
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])

variable [FiniteDimensional ℝ E] {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {η : E} {P : Type}
  [MetricSpace P] {v : P → Member D}

/-- The part of a member over zero is compact. -/
theorem IsSliced.isCompact_fibre (hv : IsSliced D d Y v) (s : P) :
    IsCompact (carrier (v s) ∩ {e | Y.starProjection e = 0}) := by
  obtain ⟨K, hK, hev⟩ := hv.exists_nhds_isCompact s 0
  refine hK.of_isClosed_subset ?_ fun e he ↦ hev.self_of_nhds e he.1 (by simp [he.2.out])
  exact (hv.isClosed_familyGraph.preimage (Continuous.prodMk_left s)).inter
    (isClosed_eq Y.starProjection.continuous continuous_const)

/-- A map which near a point of a member is the projection along `Y` on it is that projection on
the tangent space. -/
theorem fibreDeriv_apply_of_projection {A : Set E} {V : Set P} {p : E × P → E} (hA : IsOpen A)
    (hp : IsSmoothAlongFibres p (A ×ˢ V))
    (hpid : ∀ q ∈ A ×ˢ V, q.1 ∈ carrier (v q.2) → p q = q.1 - Y.starProjection q.1)
    {x : E} {s : P} (hx : x ∈ A) (hs : s ∈ V) (hxs : x ∈ carrier (v s)) {u : E}
    (hu : u ∈ tangentSpan (carrier (v s)) x) :
    fibreDeriv p (x, s) u = u - Y.starProjection u := by
  have hd₁ := (hp.hasFDerivAt (q := (x, s)) ⟨hx, hs⟩).hasFDerivWithinAt (s := carrier (v s))
  have hd₂ : HasFDerivWithinAt (fun e ↦ p (e, s)) (1 - Y.starProjection) (carrier (v s)) x :=
    HasFDerivWithinAt.congr_of_eventuallyEq (1 - Y.starProjection).hasFDerivAt.hasFDerivWithinAt
      (eventually_of_mem (inter_mem_nhdsWithin _ (hA.mem_nhds hx))
        fun e he ↦ hpid (e, s) ⟨he.2, hs⟩ he.1) (hpid (x, s) ⟨hx, hs⟩ hxs)
  exact LinearMap.eqOn_span (f := (fibreDeriv p (x, s)).toLinearMap)
    (g := (1 - Y.starProjection).toLinearMap) (hd₁.unique_on hd₂) hu

/-- Near a parameter the fibres over zero of a family of invariant members have retractions,
smooth along fibres. -/
theorem exists_fibreRetraction (hv : IsSliced D d Y v) (hinv : ∀ s, IsInvariant Y (v s))
    (hηY : η ∈ Y) (hη : ‖η‖ = 1) (s₀ : P) :
    ∃ (A : Set E) (V : Set P) (p : E × P → E), IsOpen A ∧ IsOpen V ∧ s₀ ∈ V ∧
      IsSmoothAlongFibres p (A ×ˢ V) ∧
      (∀ q ∈ A ×ˢ V, p q ∈ carrier (v q.2) ∧ Y.starProjection (p q) = 0) ∧
      (∀ q ∈ A ×ˢ V, q.1 ∈ carrier (v q.2) → p q = q.1 - Y.starProjection q.1) ∧
      ∀ e ∈ carrier (v s₀), Y.starProjection e = 0 → e ∈ A := by
  set K₀ : Set E := carrier (v s₀) ∩ {e | Y.starProjection e = 0}
  have hK₀ : IsCompact K₀ := hv.isCompact_fibre s₀
  have hητ : ∀ p ∈ K₀ ×ˢ ({s₀} : Set P),
      ∃ w ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ familyGraph v} p.1),
        innerSL ℝ η w ≠ 0 := by
    rintro ⟨e, s⟩ ⟨he, rfl : s = s₀⟩
    exact ⟨η, (hinv s).le_tangentSpan he.1 hηY, by simp [hη]⟩
  obtain ⟨O, r, ⟨hO, hr, hrS, hrid⟩, hKO⟩ :=
    hv.isFamily.isSubmanifold.exists_retraction (hK₀.prod isCompact_singleton)
      (by rintro ⟨e, s⟩ ⟨he, rfl : s = s₀⟩; exact he.1) (innerSL ℝ η) hητ
  obtain ⟨A, V, hA, hV, hKA, hsV, hAV⟩ := generalized_tube_lemma hK₀ isCompact_singleton hO hKO
  refine ⟨A, V, fun q ↦ (1 - Y.starProjection) (r q), hA, hV, hsV rfl,
    (hr.mono hAV).comp_left _, fun q hq ↦ ?_, fun q hq hqv ↦ ?_,
    fun e he he₀ ↦ hKA ⟨he, he₀⟩⟩
  · simp only [sub_apply, one_apply_eq_self]
    refine ⟨?_, by rw [map_sub, Submodule.starProjection_eq_self_iff.2
      (Y.starProjection_apply_mem _), sub_self]⟩
    rw [sub_eq_add_neg]
    exact ((hinv q.2).mem_carrier_add (Y.neg_mem (Y.starProjection_apply_mem _))).2
      (hrS q (hAV hq)).1
  · simp only [sub_apply, one_apply_eq_self, hrid q (hAV hq) hqv]

/-- The members of a family of invariant members near a given one are bordant to it, continuously
in a parameter, along paths of parameters inside a neighbourhood. -/
theorem IsSliced.exists_nhds_isBordant (hv : IsSliced D d Y v) (hinv : ∀ s, IsInvariant Y (v s))
    (hηY : η ∈ Y) (hη : ‖η‖ = 1) (s₀ : P) :
    ∃ U ∈ 𝓝 s₀, ∀ {P' : Type} [TopologicalSpace P'] (h : C(P' × unitInterval, P)), (∀ q, h q ∈ U) →
      (∀ x, h (x, 1) = s₀) → IsBordant D d Y η (fun x ↦ v (h (x, 0))) fun _ ↦ v s₀ := by
  obtain ⟨A, V, p, hA, hV, hsV, hp, hpmem, hpid, hKA⟩ :=
    exists_fibreRetraction hv hinv hηY hη s₀
  set Q : E →L[ℝ] E := 1 - Y.starProjection with hQdef
  have hQ : ∀ e, Q e = e - Y.starProjection e := fun e ↦ rfl
  have hPQ : ∀ e, Y.starProjection (Q e) = 0 := fun e ↦ by
    rw [hQ, map_sub, Submodule.starProjection_eq_self_iff.2 (Y.starProjection_apply_mem _),
      sub_self]
  have hQself : ∀ e, Y.starProjection e = 0 → Q e = e := fun e he ↦ by rw [hQ, he, sub_zero]
  have hQadd : ∀ e, ∀ y ∈ Y, Q (e + y) = Q e := fun e y hy ↦ by
    rw [hQ, hQ, map_add, Submodule.starProjection_eq_self_iff.2 hy, add_sub_add_right_eq_sub]
  have hQmem : ∀ s e, Q e ∈ carrier (v s) ↔ e ∈ carrier (v s) := fun s e ↦ by
    rw [hQ, sub_eq_add_neg]
    exact (hinv s).mem_carrier_add (Y.neg_mem (Y.starProjection_apply_mem e))
  set K₀ : Set E := carrier (v s₀) ∩ {e | Y.starProjection e = 0}
  have hK₀ : IsCompact K₀ := hv.isCompact_fibre s₀
  obtain ⟨N₀, hN₀, hKN, hNA⟩ := exists_compact_between hK₀ hA fun e he ↦ hKA e he.1 he.2
  obtain ⟨K₁, hK₁, hKK₁, hK₁N⟩ := exists_compact_between hK₀ isOpen_interior hKN
  obtain ⟨δ₂, hδ₂, hδK⟩ := hK₀.exists_cthickening_subset_open isOpen_interior hKK₁
  set δ := δ₂ / 2 with hδdef
  have hδ : 0 < δ := half_pos hδ₂
  have hnear : ∀ x ∈ K₀, ∀ w, ‖w - x‖ ≤ δ₂ → w ∈ interior K₁ := fun x hx w hw ↦
    hδK (mem_cthickening_of_dist_le w x δ₂ K₀ hx (by rwa [dist_eq_norm]))
  have hK₁A : K₁ ⊆ A := hK₁N.trans (interior_subset.trans hNA)
  -- the cutoff
  obtain ⟨f₁, hf₁, hf₁c, hf₁r⟩ := (isOpen_interior (s := N₀)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨f₂, hf₂, hf₂c, hf₂r⟩ := hK₁.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hsum : ∀ e, f₁ e + f₂ e ≠ 0 := fun e ↦ by
    have h₁ := (hf₁r ⟨e, rfl⟩).1
    have h₂ := (hf₂r ⟨e, rfl⟩).1
    by_cases he : e ∈ K₁
    · have : f₁ e ≠ 0 := by rw [← Function.mem_support, hf₁]; exact hK₁N he
      positivity
    · have : f₂ e ≠ 0 := by rw [← Function.mem_support, hf₂]; exact he
      positivity
  let χ : E → ℝ := fun e ↦ f₁ e / (f₁ e + f₂ e)
  have hχ : ContDiff ℝ ∞ χ := hf₁c.div (hf₁c.add hf₂c) hsum
  have hχ₁ : ∀ e ∈ K₁, χ e = 1 := fun e he ↦ by
    have h₂ : f₂ e = 0 := by rw [← Function.notMem_support, hf₂]; exact fun h ↦ h he
    have := hsum e
    simp only [χ, h₂, add_zero] at this ⊢
    exact div_self this
  have hχ₀ : ∀ e ∉ N₀, χ e = 0 := fun e he ↦ by
    have : f₁ e = 0 := by rw [← Function.notMem_support, hf₁]; exact fun h ↦ he (interior_subset h)
    simp [χ, this]
  -- the shift
  let σ : E × P → E := fun q ↦ χ q.1 • (p (q.1, s₀) - p q)
  have hAV : IsOpen (A ×ˢ V) := hA.prod hV
  have hσ : IsSmoothAlongFibres σ (univ ×ˢ V) := by
    refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
    by_cases hqA : q.1 ∈ A
    · refine ⟨A ×ˢ V, hAV, ⟨hqA, hq.2⟩, ?_⟩
      have h₁ : IsSmoothAlongFibres (fun q : E × P ↦ p (q.1, s₀)) (A ×ˢ V) :=
        (hp.pullback (g := fun _ : P ↦ s₀) continuous_const).mono fun q hq ↦ ⟨hq.1, hsV⟩
      have h₂ := (IsSmoothAlongFibres.of_contDiff (U := A ×ˢ V) (P := P) hχ).prodMk
        (h₁.add (hp.comp_left (-ContinuousLinearMap.id ℝ E)))
      refine (h₂.comp_contDiff (g := fun z : ℝ × E ↦ z.1 • z.2)
        (contDiff_fst.smul contDiff_snd) hAV).congr hAV fun x _ ↦ ?_
      simp [σ, sub_eq_add_neg]
    · have hN₀c : IsOpen (N₀ᶜ ×ˢ (univ : Set P)) := hN₀.isClosed.isOpen_compl.prod isOpen_univ
      refine ⟨N₀ᶜ ×ˢ univ, hN₀c, ⟨fun h ↦ hqA (hNA h), trivial⟩, ?_⟩
      exact (IsSmoothAlongFibres.of_contDiff (U := N₀ᶜ ×ˢ (univ : Set P))
        (contDiff_const (c := (0 : E)))).congr hN₀c fun x hx ↦ by simp [σ, hχ₀ x.1 hx.1]
  have hUV : IsOpen ((univ : Set E) ×ˢ V) := isOpen_univ.prod hV
  -- constants
  obtain ⟨M₀, hM₀⟩ := hN₀.exists_bound_of_continuousOn
    (f := fun w ↦ fibreDeriv p (w, s₀))
    ((hp.fibreDeriv hAV).continuousOn.comp (Continuous.prodMk_left s₀).continuousOn
      fun w hw ↦ ⟨hNA hw, hsV⟩)
  set M := max M₀ 0
  set ε := 1 / (2 * (M + 2)) with hεdef
  have hM : 0 ≤ M := le_max_right _ _
  have hε : 0 < ε := by positivity
  have hεM : (M + 2) * ε < 1 := by rw [hεdef]; field_simp; norm_num
  have hε2 : ε ≤ 1 / 2 := by rw [hεdef]; gcongr; linarith
  have hev₁ : ∀ᶠ z : E × P in 𝓝 (0, s₀), ∀ x ∈ K₀, ‖p (x + z.1, z.2) - x‖ < δ := by
    refine hK₀.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hc : ContinuousAt (fun y : (E × P) × E ↦ ‖p (y.2 + y.1.1, y.1.2) - y.2‖)
        ((0, s₀), x) := by
      refine ((ContinuousAt.comp' (hp.continuousOn.continuousAt (hAV.mem_nhds ?_))
        (by fun_prop)).sub continuous_snd.continuousAt).norm
      simpa using And.intro (hKA x hx.1 hx.2) hsV
    refine hc.eventually (eventually_lt_nhds ?_)
    have h : p (x, s₀) = x := by
      rw [hpid _ ⟨hKA x hx.1 hx.2, hsV⟩ hx.1]
      exact hQself x hx.2
    simpa [h] using hδ
  have hev₂ : ∀ᶠ z : E × P in 𝓝 (0, s₀), ∀ w ∈ N₀,
      ‖fibreDeriv p (w + z.1, s₀) - fibreDeriv p (w, z.2)‖ < ε := by
    refine hN₀.eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hDp := (hp.fibreDeriv hAV).continuousOn
    have hc : ContinuousAt (fun y : (E × P) × E ↦
        ‖fibreDeriv p (y.2 + y.1.1, s₀) - fibreDeriv p (y.2, y.1.2)‖) ((0, s₀), w) := by
      refine ((ContinuousAt.comp' (hDp.continuousAt (hAV.mem_nhds ?_)) (by fun_prop)).sub
        (ContinuousAt.comp' (hDp.continuousAt (hAV.mem_nhds ?_)) (by fun_prop))).norm
      · simpa using And.intro (hNA hw) hsV
      · exact ⟨hNA hw, hsV⟩
    refine hc.eventually (eventually_lt_nhds ?_)
    simpa using hε
  have hev₃ : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ carrier (v s), Y.starProjection e = 0 → e ∈ interior K₁ := by
    obtain ⟨K, hK, hev⟩ := hv.exists_nhds_isCompact s₀ 0
    have h : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ (K ∩ {e | Y.starProjection e = 0}) \ interior K₁,
        e ∉ carrier (v s) := by
      refine ((hK.inter_right (isClosed_eq Y.starProjection.continuous continuous_const)).diff
        isOpen_interior).eventually_forall_of_forall_eventually fun e he ↦ ?_
      exact (hv.isClosed_familyGraph.preimage continuous_swap).isOpen_compl.mem_nhds
        fun h ↦ he.2 (hKK₁ ⟨h, he.1.2⟩)
    filter_upwards [h, hev] with s hs hsK e he he₀
    by_contra hi
    exact hs e ⟨⟨hsK e he (by simp [he₀]), he₀⟩, hi⟩ he
  obtain ⟨ε₁, hε₁, U₁, hU₁, hε₁δ, hrect⟩ : ∃ ε₁ > 0, ∃ U₁ ∈ 𝓝 s₀, ε₁ ≤ δ ∧
      ∀ a, ‖a‖ < ε₁ → ∀ s ∈ U₁, (∀ x ∈ K₀, ‖p (x + a, s) - x‖ < δ) ∧
        ∀ w ∈ N₀, ‖fibreDeriv p (w + a, s₀) - fibreDeriv p (w, s)‖ < ε := by
    have h := hev₁.and hev₂
    rw [nhds_prod_eq] at h
    obtain ⟨pE, hpE, pP, hpP, hpp⟩ := eventually_prod_iff.1 h
    obtain ⟨ρ, hρ, hρE⟩ := Metric.eventually_nhds_iff.1 hpE
    exact ⟨min ρ δ, lt_min hρ hδ, {s | pP s}, hpP, min_le_right _ _, fun a ha s hs ↦
      hpp (hρE (by simpa [dist_zero_right] using ha.trans_le (min_le_left _ _))) hs⟩
  have hev₄ : ∀ᶠ s in 𝓝 s₀, ∀ w ∈ N₀, ‖σ (w, s)‖ < ε₁ ∧ ‖fibreDeriv σ (w, s)‖ < ε := by
    have hσ₀ : ∀ w, σ (w, s₀) = 0 := fun w ↦ by simp [σ]
    have hDσ₀ : ∀ w, fibreDeriv σ (w, s₀) = 0 := fun w ↦ by
      simp [fibreDeriv, show (fun e ↦ σ (e, s₀)) = fun _ ↦ (0 : E) from funext hσ₀]
    refine hN₀.eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hmem : ((univ : Set E) ×ˢ V) ∈ 𝓝 (w, s₀) := hUV.mem_nhds ⟨trivial, hsV⟩
    have hc₁ : ContinuousAt (fun y : P × E ↦ ‖σ (y.2, y.1)‖) (s₀, w) :=
      (ContinuousAt.comp (g := σ) (f := fun y : P × E ↦ (y.2, y.1))
        (hσ.continuousOn.continuousAt hmem) continuous_swap.continuousAt).norm
    have hc₂ : ContinuousAt (fun y : P × E ↦ ‖fibreDeriv σ (y.2, y.1)‖) (s₀, w) :=
      (ContinuousAt.comp (g := fibreDeriv σ) (f := fun y : P × E ↦ (y.2, y.1))
        ((hσ.fibreDeriv hUV).continuousOn.continuousAt hmem) continuous_swap.continuousAt).norm
    exact (hc₁.eventually (eventually_lt_nhds (by simpa [hσ₀] using hε₁))).and
      (hc₂.eventually (eventually_lt_nhds (by simpa [hDσ₀] using hε)))
  obtain ⟨U, hUsub, hU, hsU⟩ :=
    _root_.eventually_nhds_iff.1 ((hev₄.and hev₃).and ((hV.eventually_mem hsV).and hU₁))
  refine ⟨U, hU.mem_nhds hsU, fun {P'} _ h hhU hh₁ ↦ ?_⟩
  have hσall : ∀ s ∈ U, ∀ w, ‖σ (w, s)‖ < ε₁ ∧ ‖fibreDeriv σ (w, s)‖ < ε := fun s hs w ↦ by
    by_cases hw : w ∈ N₀
    · exact (hUsub s hs).1.1 w hw
    · have hz : (fun e ↦ σ (e, s)) =ᶠ[𝓝 w] fun _ ↦ 0 :=
        eventually_of_mem (hN₀.isClosed.isOpen_compl.mem_nhds hw) fun e he ↦ by
          simp [σ, hχ₀ e he]
      refine ⟨by rw [hz.eq_of_nhds, norm_zero]; exact hε₁, ?_⟩
      rw [fibreDeriv, hz.fderiv_eq]
      simpa using hε
  have hUV' : ∀ s ∈ U, s ∈ V := fun s hs ↦ (hUsub s hs).2.1
  have hUfib : ∀ s ∈ U, ∀ e ∈ carrier (v s), Y.starProjection e = 0 → e ∈ interior K₁ :=
    fun s hs ↦ (hUsub s hs).1.2
  have hUrect := fun s hs a ha ↦ hrect a ha s (hUsub s hs).2.2
  -- the bordism
  let θ : E → ℝ := fun e ↦ Real.smoothTransition ⟪η, e⟫_ℝ
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.inner ℝ contDiff_id)
  let c₀ : C(P', P) := ⟨fun x ↦ h (x, 0), h.continuous.comp (Continuous.prodMk_left 0)⟩
  have hc₀ : ∀ x, c₀ x ∈ U := fun x ↦ hhU _
  let g : E × P' → E := fun q ↦ q.1 + (1 - θ q.1) • σ (Q q.1, c₀ q.2)
  have hg : IsSmoothAlongFibres g univ := by
    have h₁ : IsSmoothAlongFibres (fun q : E × P' ↦ σ (Q q.1, c₀ q.2)) univ :=
      ((hσ.pullback c₀.continuous).comp_right (hUV.preimage (by fun_prop)) Q).mono
        fun q _ ↦ ⟨trivial, hUV' _ (hhU _)⟩
    have h₂ := (IsSmoothAlongFibres.of_contDiff (P := P') (U := univ)
      (contDiff_id.prodMk (contDiff_const.sub hθ) :
        ContDiff ℝ ∞ fun e : E ↦ (e, 1 - θ e))).prodMk h₁
    exact h₂.comp_contDiff (g := fun z : (E × ℝ) × E ↦ z.1.1 + z.1.2 • z.2)
      (contDiff_fst.fst.add (contDiff_fst.snd.smul contDiff_snd)) isOpen_univ
  have hσP : ∀ w, ∀ s ∈ U, Y.starProjection (σ (w, s)) = 0 := fun w s hs ↦ by
    by_cases hw : w ∈ N₀
    · simp [σ, (hpmem (w, s₀) ⟨hNA hw, hsV⟩).2, (hpmem (w, s) ⟨hNA hw, hUV' s hs⟩).2]
    · simp [σ, hχ₀ w hw]
  have hgQ : ∀ q, Q (g q) = Q q.1 + (1 - θ q.1) • σ (Q q.1, c₀ q.2) := fun q ↦ by
    simp only [g, map_add, map_smul, hQself _ (hσP _ _ (hc₀ _))]
  -- points of the bordism
  let S : Set (E × P') := {q | g q ∈ carrier (v s₀)}
  have hpt : ∀ q ∈ S, Q (g q) ∈ K₀ ∧ Q q.1 ∈ interior K₁ ∧
      ‖Q (g q) - Q q.1‖ < ε₁ := fun q hq ↦ by
    have hx : Q (g q) ∈ K₀ := ⟨(hQmem _ _).2 hq, hPQ _⟩
    have hb : ‖Q (g q) - Q q.1‖ < ε₁ := by
      rw [hgQ, add_sub_cancel_left, norm_smul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (hσall _ (hhU _) _).1
      rw [Real.norm_eq_abs, abs_le]
      have := Real.smoothTransition.nonneg ⟪η, q.1⟫_ℝ
      have := Real.smoothTransition.le_one ⟪η, q.1⟫_ℝ
      constructor <;> simp only [θ] <;> linarith
    refine ⟨hx, hnear _ hx _ ?_, hb⟩
    rw [norm_sub_rev]
    linarith [hε₁δ, hδdef]
  have hσeq : ∀ s, ∀ w ∈ K₁, σ (w, s) = p (w, s₀) - p (w, s) := fun s w hw ↦ by
    simp [σ, hχ₁ w hw]
  have hK₁A' : ∀ w ∈ interior K₁, w ∈ A := fun w hw ↦ hK₁A (interior_subset hw)
  let par : E × P' → P := fun q ↦ h (q.2, projIcc 0 1 zero_le_one (θ q.1))
  have hpar : Continuous par := h.continuous.comp
    (continuous_snd.prodMk (continuous_projIcc.comp (hθ.continuous.comp continuous_fst)))
  have hparA : ∀ q ∈ S, (Q q.1, par q) ∈ A ×ˢ V := fun q hq ↦
    ⟨hK₁A' _ (hpt q hq).2.1, hUV' _ (hhU _)⟩
  let G : E × P' → E := fun q ↦ p (Q q.1, par q)
  let K : E × P' → E →L[ℝ] E := fun q ↦
    Y.starProjection + (fibreDeriv p (Q q.1, par q)).comp Q
  have hGc : ContinuousOn G S := hp.continuousOn.comp
    ((Q.continuous.comp continuous_fst).prodMk hpar).continuousOn fun q hq ↦ hparA q hq
  have hKc : ContinuousOn K S := continuousOn_const.add (((hp.fibreDeriv hAV).continuousOn.comp
    ((Q.continuous.comp continuous_fst).prodMk hpar).continuousOn fun q hq ↦ hparA q hq).clm_comp
      continuousOn_const)
  -- the derivative of the shift
  have hgd : ∀ q : E × P', fibreDeriv g q = ContinuousLinearMap.id ℝ E +
      ((1 - θ q.1) • (fibreDeriv σ (Q q.1, c₀ q.2)).comp Q +
        (-fderiv ℝ θ q.1).smulRight (σ (Q q.1, c₀ q.2))) := fun q ↦ by
    have h₁ : HasFDerivAt (fun e ↦ σ (Q e, c₀ q.2))
        ((fibreDeriv σ (Q q.1, c₀ q.2)).comp Q) q.1 :=
      HasFDerivAt.comp (g := fun e ↦ σ (e, c₀ q.2)) q.1
        (hσ.hasFDerivAt (q := (Q q.1, c₀ q.2)) ⟨trivial, hUV' _ (hc₀ _)⟩) Q.hasFDerivAt
    have h₂ : HasFDerivAt (fun e ↦ 1 - θ e) (-fderiv ℝ θ q.1) q.1 :=
      ((hθ.differentiable (by simp)) q.1).hasFDerivAt.const_sub 1
    exact ((hasFDerivAt_id q.1).add (h₂.smul h₁)).fderiv
  have hθfd : ∀ (e w : E), ⟪η, w⟫_ℝ = 0 → fderiv ℝ θ e w = 0 := fun e w hw ↦ by
    have h₁ : HasFDerivAt (fun e ↦ ⟪η, e⟫_ℝ) (innerSL ℝ η) e := (innerSL ℝ η).hasFDerivAt
    have h₂ := ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) ⟪η, e⟫_ℝ).hasDerivAt.comp_hasFDerivAt e h₁
    rw [show fderiv ℝ θ e = _ from h₂.fderiv]
    simp [hw]
  have hPσ' : ∀ (q : E × P') w, Y.starProjection (fibreDeriv σ (Q q.1, c₀ q.2) w) = 0 := fun q w ↦
    by
    have hd := (Y.starProjection.hasFDerivAt.comp (Q q.1)
      (hσ.hasFDerivAt (q := (Q q.1, c₀ q.2)) ⟨trivial, hUV' _ (hhU _)⟩))
    have hz : (fun e ↦ Y.starProjection (σ (e, c₀ q.2))) = fun _ ↦ 0 :=
      funext fun e ↦ hσP e _ (hhU _)
    have h₀ : HasFDerivAt (fun e ↦ Y.starProjection (σ (e, c₀ q.2))) (0 : E →L[ℝ] E) (Q q.1) := by
      rw [hz]; exact hasFDerivAt_const _ _
    exact DFunLike.congr_fun (hd.unique h₀) w
  have hgQ' : ∀ (q : E × P') w, Y.starProjection w = 0 →
      fibreDeriv g q w = w + (1 - θ q.1) • fibreDeriv σ (Q q.1, c₀ q.2) w := fun q w hw ↦ by
    have hw₀ : ⟪η, w⟫_ℝ = 0 := by
      rw [← Submodule.starProjection_eq_self_iff.2 hηY,
          Submodule.inner_starProjection_left_eq_right,
        hw, inner_zero_right]
    simp [hgd, hQself w hw, hθfd _ _ hw₀]
  have hgP : ∀ (q : E × P') w,
      Y.starProjection (fibreDeriv g q w) = Y.starProjection w := fun q w ↦ by
    simp [hgd, hPσ', hσP _ _ (hc₀ _)]
  have hnorm : ∀ (q : E × P') w, ‖(1 - θ q.1) • fibreDeriv σ (Q q.1, c₀ q.2) w‖ ≤ ε * ‖w‖ :=
    fun q w ↦ by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hσall _ (hhU _) _).2.le (norm_nonneg _)))
    rw [Real.norm_eq_abs, abs_le]
    have := Real.smoothTransition.nonneg ⟪η, q.1⟫_ℝ
    have := Real.smoothTransition.le_one ⟪η, q.1⟫_ℝ
    constructor <;> simp only [θ] <;> linarith
  have hsurj : ∀ q : E × P', Function.Surjective (fibreDeriv g q) := fun q ↦ by
    refine (LinearMap.injective_iff_surjective (f := (fibreDeriv g q).toLinearMap)).1
      ((injective_iff_map_eq_zero _).2 fun w hw ↦ ?_)
    change fibreDeriv g q w = 0 at hw
    have hPw : Y.starProjection w = 0 := by rw [← hgP q w, hw, map_zero]
    rw [hgQ' q w hPw, add_eq_zero_iff_eq_neg] at hw
    have := hnorm q w
    rw [← norm_neg, ← hw] at this
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg w])
  -- the family
  obtain ⟨hS', hT⟩ := hv.isFamily.isSubmanifold.preimage_transverse (Ψ := g) (d' := d)
    (g := fun _ : P' ↦ s₀) continuous_const isOpen_univ hg rfl
    fun q _ _ ↦ eq_top_iff.2 (le_sup_of_le_left fun x _ ↦ hsurj q x)
  simp only [univ_inter] at hS' hT
  have hgc : Continuous g := continuousOn_univ.1 hg.continuousOn
  have hcl : IsClosed S := hv.isClosed_familyGraph.preimage (hgc.prodMk continuous_const)
  have hmem : ∀ q ∈ S, G q ∈ carrier (v (par q)) := fun q hq ↦ (hpmem _ (hparA q hq)).1
  have hfam : IsFamily D d univ fun x ↦ transfer {e | (e, x) ∈ S} (fun e ↦ G (e, x))
      (fun e ↦ K (e, x)) fun e ↦ v (par (e, x)) := by
    refine hv.isFamily.transfer (C := fun x ↦ {e | (e, x) ∈ S}) hS' hcl hGc hpar.continuousOn
      hKc hmem fun q hq ↦ ?_
    set T₁ := tangentSpan (carrier (v (par q))) (G q) with hT₁
    have hYT : Y ≤ T₁ := (hinv _).le_tangentSpan (hmem q hq)
    have hDp : ∀ w, fibreDeriv p (Q q.1, par q) w ∈ T₁ := fun w ↦ by
      have hd := (hp.hasFDerivAt (hparA q hq)).hasFDerivWithinAt (s := A)
      have h₁ := hd.mapsTo_tangent_cone (show w ∈ tangentConeAt ℝ A (Q q.1) by
        rw [← univ_inter A, tangentConeAt_inter_nhds (hA.mem_nhds (hparA q hq).1),
          tangentConeAt_univ]
        trivial)
      refine Submodule.subset_span (tangentConeAt_mono ?_ h₁)
      rintro _ ⟨x, hx, rfl⟩
      exact (hpmem (x, par q) ⟨hx, (hparA q hq).2⟩).1
    have hKeq : ∀ w, (T₁.starProjection ∘L K q) w =
        Y.starProjection w + fibreDeriv p (Q q.1, par q) (Q w) := fun w ↦
      Submodule.starProjection_eq_self_iff.2
        (T₁.add_mem (hYT (Y.starProjection_apply_mem w)) (hDp _))
    intro a ha b hb hab
    rw [← sub_eq_zero]
    set w := a - b with hw
    have hwT : fibreDeriv g q w ∈ tangentSpan (carrier (v s₀)) (g q) :=
      (hT q hq).le (Submodule.sub_mem _ ha hb)
    have h₀ : Y.starProjection w + fibreDeriv p (Q q.1, par q) (Q w) = 0 := by
      rw [← hKeq, hw, map_sub, hab, sub_self]
    have hPp : Y.starProjection (fibreDeriv p (Q q.1, par q) (Q w)) = 0 := by
      have hd := Y.starProjection.hasFDerivAt.comp (Q q.1) (hp.hasFDerivAt (hparA q hq))
      have hz : (fun e ↦ Y.starProjection (p (e, par q))) =ᶠ[𝓝 (Q q.1)] fun _ ↦ 0 :=
        eventually_of_mem (hA.mem_nhds (hparA q hq).1) fun e he ↦
          (hpmem (e, par q) ⟨he, (hparA q hq).2⟩).2
      exact DFunLike.congr_fun
        (hd.unique ((hasFDerivAt_const (0 : E) (Q q.1)).congr_of_eventuallyEq hz)) (Q w)
    have hPw : Y.starProjection w = 0 := by
      have h := congrArg Y.starProjection h₀
      rwa [map_add, hPp, add_zero, map_zero,
        Submodule.starProjection_eq_self_iff.2 (Y.starProjection_apply_mem w)] at h
    rw [hPw, zero_add, hQself w hPw] at h₀
    obtain ⟨hxK, hwK, hxw⟩ := hpt q hq
    set u := fibreDeriv g q w
    have huP : Y.starProjection u = 0 := by rw [hgP, hPw]
    have huT : u ∈ tangentSpan (carrier (v s₀)) (Q (g q)) := by
      rwa [hQ, sub_eq_add_neg, tangentSpan_add
        fun x ↦ (hinv s₀).mem_carrier_add (Y.neg_mem (Y.starProjection_apply_mem _))]
    have hxA : Q (g q) ∈ A := hKA _ hxK.1 hxK.2
    have hfix : fibreDeriv p (Q (g q), s₀) u = u := by
      rw [fibreDeriv_apply_of_projection hA hp hpid hxA hsV hxK.1 huT, huP, sub_zero]
    refine eq_zero_of_fixed hεM ((hM₀ _ ?_).trans (le_max_left _ _)) ?_ ?_ hfix h₀
    · exact interior_subset (hKN hxK)
    · have hlt := (hUrect (par q) (hhU _) (Q (g q) - Q q.1) hxw).2 (Q q.1)
        (interior_subset (hK₁N (interior_subset hwK)))
      rw [add_sub_cancel] at hlt
      exact hlt.le
    · rw [show u - w = (1 - θ q.1) • fibreDeriv σ (Q q.1, c₀ q.2) w by
        rw [show u = _ from hgQ' q w hPw, add_sub_cancel_left]]
      exact hnorm q w
  have hcar : ∀ x, carrier (transfer {e | (e, x) ∈ S} (fun e ↦ G (e, x)) (fun e ↦ K (e, x))
      fun e ↦ v (par (e, x))) = {e | (e, x) ∈ S} := fun x ↦
    carrier_transfer (g := fun e ↦ G (e, x)) (μ := fun e ↦ v (par (e, x)))
      fun e he ↦ hmem (e, x) he
  refine ⟨fun x ↦ ⟨hinv _, hinv _⟩, _, -1, 2, ⟨hfam, fun x₀ R ↦ ?_⟩, fun x y hy e ↦ ?_,
    fun x e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := hN₀.isBounded.exists_norm_le
    refine ⟨R + C, Eventually.of_forall fun x e he hR ↦ ?_⟩
    rw [hcar] at he
    have h₁ := hC _ (interior_subset (hK₁N (interior_subset (hpt (e, x) he).2.1)))
    have h₂ := norm_add_le (Y.starProjection e) (Q e)
    rw [hQ, add_sub_cancel] at h₂
    linarith [show ‖e - Y.starProjection e‖ ≤ C by rw [← hQ]; exact h₁]
  · obtain ⟨hyY, hy₀⟩ := hy
    have hy₁ : ⟪η, y⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy₀
    have hθy : ∀ e, θ (e + y) = θ e := fun e ↦ by simp [θ, inner_add_right, hy₁]
    have hgy : ∀ e, g (e + y, x) = g (e, x) + y := fun e ↦ by
      simp only [g, hθy, hQadd e y hyY]; abel
    have hSy : ∀ e, (e + y, x) ∈ S ↔ (e, x) ∈ S := fun e ↦ by
      show g (e + y, x) ∈ carrier (v s₀) ↔ _
      rw [hgy]
      exact (hinv s₀).mem_carrier_add hyY
    have hpy : par (e + y, x) = par (e, x) := by simp only [par, hθy]
    have hGy : G (e + y, x) = G (e, x) := by simp only [G, hpy, hQadd e y hyY]
    have hKy : K (e + y, x) = K (e, x) := by simp only [K, hpy, hQadd e y hyY]
    by_cases hes : (e, x) ∈ S
    · rw [transfer_of_mem (show e ∈ {e | (e, x) ∈ S} from hes),
        transfer_of_mem (show e + y ∈ {e | (e, x) ∈ S} from (hSy e).2 hes),
        tangentSpan_add hSy, hGy, hKy, hpy]
    · simp only [transfer, mem_ofPred_eq, hes, if_false, (hSy e).not.2 hes]
  · -- far below: the member at the start of the path
    have hθ₀ : θ e = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hs : h (x, 0) ∈ U := hhU _
    have key : ∀ w, ⟪η, w⟫_ℝ < 0 → ((w, x) ∈ S ↔ w ∈ carrier (v (h (x, 0)))) := fun w hw ↦ by
      have hθw : θ w = 0 := Real.smoothTransition.zero_of_nonpos hw.le
      have hgw : Q (g (w, x)) = Q w + σ (Q w, h (x, 0)) := by
        rw [hgQ, hθw, sub_zero, one_smul]; rfl
      refine ⟨fun hwS ↦ (hQmem _ w).1 ?_, fun hwc ↦ (hQmem _ _).1 ?_⟩
      · obtain ⟨hxK, hwK, hxw⟩ := hpt (w, x) hwS
        dsimp only at hxK hwK hxw
        set σ' := Q (g (w, x)) - Q w
        set a := p (Q w, h (x, 0))
        have hσ' : σ' = p (Q w, s₀) - a := by
          simp only [σ', hgw, add_sub_cancel_left, hσeq _ _ (interior_subset hwK), a]
        have hball : ∀ u ∈ ball (Q (g (w, x))) δ, u ∈ interior K₁ ∧ u + σ' ∈ interior K₁ :=
          fun u hu ↦ by
            rw [mem_ball, dist_eq_norm] at hu
            refine ⟨hnear _ hxK _ (by linarith), hnear _ hxK _ ?_⟩
            rw [add_sub_right_comm]
            linarith [norm_add_le (u - Q (g (w, x))) σ']
        have hwB : Q w ∈ ball (Q (g (w, x))) δ := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hxw.trans_le hε₁δ
        have haB : a ∈ ball (Q (g (w, x))) δ := by
          rw [mem_ball, dist_eq_norm]
          have := (hUrect _ hs (-σ') (by rwa [norm_neg])).1 _ hxK
          rwa [show Q (g (w, x)) + -σ' = Q w by simp [σ']] at this
        have hamem := hpmem (Q w, h (x, 0)) ⟨hK₁A' _ hwK, hUV' _ hs⟩
        have hpfix : ∀ s ∈ V, ∀ z ∈ A, z ∈ carrier (v s) → Y.starProjection z = 0 →
            p (z, s) = z := fun s hsV z hzA hz hz₀ ↦ by
          rw [hpid (z, s) ⟨hzA, hsV⟩ hz, hz₀, sub_zero]
        have hwa : Q w = a := by
          refine eq_of_shift (convex_ball _ _) (p := fun u ↦ p (u, s₀))
            (q := fun u ↦ p (u, h (x, 0))) (σ := σ') haB hwB
            (fun u hu ↦ hp.hasFDerivAt (q := (u + σ', s₀)) ⟨hK₁A' _ (hball u hu).2, hsV⟩)
            (fun u hu ↦ hp.hasFDerivAt (q := (u, h (x, 0))) ⟨hK₁A' _ (hball u hu).1, hUV' _ hs⟩)
            (fun u hu ↦ ((hUrect _ hs σ' hxw).2 u (interior_subset
              (hK₁N (interior_subset (hball u hu).1)))).le.trans hε2)
            (hpfix _ (hUV' _ hs) _ (hK₁A' _ (hball a haB).1) hamem.1 hamem.2) rfl ?_ ?_
          · have h₁ := hpmem (Q w, s₀) ⟨hK₁A' _ hwK, hsV⟩
            have e₁ : a + σ' = p (Q w, s₀) := by rw [hσ', add_sub_cancel]
            rw [e₁]
            exact hpfix _ hsV _ (hKA _ h₁.1 h₁.2) h₁.1 h₁.2
          · have e₁ : Q w + σ' = Q (g (w, x)) := add_sub_cancel _ _
            rw [e₁]
            exact hpfix _ hsV _ (hKA _ hxK.1 hxK.2) hxK.1 hxK.2
        rw [hwa]
        exact hamem.1
      · have hwK := hUfib _ hs _ ((hQmem _ w).2 hwc) (hPQ w)
        rw [hgw, hσeq _ _ (interior_subset hwK),
          hpid (Q w, h (x, 0)) ⟨hK₁A' _ hwK, hUV' _ hs⟩ ((hQmem _ w).2 hwc), hPQ, sub_zero,
          add_sub_cancel]
        exact (hpmem (Q w, s₀) ⟨hK₁A' _ hwK, hsV⟩).1
    have hgerm : {w | (w, x) ∈ S} =ᶠ[𝓝 e] carrier (v (h (x, 0))) :=
      eventuallyEq_set.2 (((continuous_const.inner continuous_id).continuousAt.eventually
        (eventually_lt_nhds (show ⟪η, e⟫_ℝ < 0 by linarith))).mono fun w hw ↦ key w hw)
    have hpar₀ : par (e, x) = h (x, 0) := by simp [par, hθ₀]
    have hG₀ : e ∈ carrier (v (h (x, 0))) → G (e, x) = Q e := fun hec ↦ by
      have hwK := hUfib _ hs _ ((hQmem _ e).2 hec) (hPQ e)
      show p (Q e, par (e, x)) = Q e
      rw [hpar₀, hpid (Q e, h (x, 0)) ⟨hK₁A' _ hwK, hUV' _ hs⟩ ((hQmem _ e).2 hec), hPQ,
        sub_zero]
    by_cases hec : e ∈ carrier (v (h (x, 0)))
    · have hwK := hUfib _ hs _ ((hQmem _ e).2 hec) (hPQ e)
      refine transfer_eq (m := v (h (x, 0))) (fun he ↦ hv.isFamily.isAdmissible ⟨(e, _), he⟩)
        ?_ hgerm (fun _ ↦ ?_) fun _ u hu ↦ ?_
      · rw [hpar₀, hG₀ hec, hQ, sub_eq_add_neg,
          hinv _ _ (Y.neg_mem (Y.starProjection_apply_mem e))]
      · rw [hpar₀, hG₀ hec, hQ, sub_eq_add_neg, tangentSpan_add
          fun z ↦ (hinv _).mem_carrier_add (Y.neg_mem (Y.starProjection_apply_mem e))]
      · have hxA : Q e ∈ A := hK₁A' _ hwK
        have huY : Y.starProjection u ∈ tangentSpan (carrier (v (h (x, 0)))) e :=
          (hinv _).le_tangentSpan hec (Y.starProjection_apply_mem u)
        show Y.starProjection u + fibreDeriv p (Q e, par (e, x)) (Q u) = u
        rw [hpar₀, fibreDeriv_apply_of_projection hA hp hpid hxA (hUV' _ hs)
            ((hQmem _ e).2 hec), hPQ,
          sub_zero, hQ, add_sub_cancel]
        rw [hQ e, sub_eq_add_neg, tangentSpan_add
          fun z ↦ (hinv _).mem_carrier_add (Y.neg_mem (Y.starProjection_apply_mem e))]
        exact Submodule.sub_mem _ hu huY
    · have hne : e ∉ {w | (w, x) ∈ S} := fun h' ↦ hec (hgerm.eq_of_nhds.mp h')
      simp only [transfer, if_neg hne, eq_none_of_notMem hec]
  · -- far above: the given member
    have key : ∀ w, 1 < ⟪η, w⟫_ℝ → g (w, x) = w := fun w hw ↦ by
      simp [g, θ, Real.smoothTransition.one_of_one_le hw.le]
    have hgerm : {w | (w, x) ∈ S} =ᶠ[𝓝 e] carrier (v s₀) :=
      eventuallyEq_set.2 (((continuous_const.inner continuous_id).continuousAt.eventually
        (eventually_gt_nhds (show 1 < ⟪η, e⟫_ℝ by linarith))).mono fun w hw ↦ by
          change g (w, x) ∈ carrier (v s₀) ↔ w ∈ carrier (v s₀)
          rw [key w hw])
    have hpar₁ : par (e, x) = s₀ := by
      have hθ₁ : θ e = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp [par, hθ₁, hh₁]
    by_cases hec : e ∈ carrier (v s₀)
    · have hxA : Q e ∈ A := hKA _ ((hQmem _ e).2 hec) (hPQ e)
      have hG₁ : G (e, x) = Q e := by
        show p (Q e, par (e, x)) = Q e
        rw [hpar₁, hpid (Q e, s₀) ⟨hxA, hsV⟩ ((hQmem _ e).2 hec), hPQ, sub_zero]
      refine transfer_eq (m := v s₀) (fun he ↦ hv.isFamily.isAdmissible ⟨(e, _), he⟩)
        ?_ hgerm (fun _ ↦ ?_) fun _ u hu ↦ ?_
      · rw [hpar₁, hG₁, hQ, sub_eq_add_neg,
          hinv _ _ (Y.neg_mem (Y.starProjection_apply_mem e))]
      · rw [hpar₁, hG₁, hQ, sub_eq_add_neg, tangentSpan_add
          fun z ↦ (hinv _).mem_carrier_add (Y.neg_mem (Y.starProjection_apply_mem e))]
      · have huY : Y.starProjection u ∈ tangentSpan (carrier (v s₀)) e :=
          (hinv _).le_tangentSpan hec (Y.starProjection_apply_mem u)
        show Y.starProjection u + fibreDeriv p (Q e, par (e, x)) (Q u) = u
        rw [hpar₁, fibreDeriv_apply_of_projection hA hp hpid hxA hsV ((hQmem _ e).2 hec), hPQ,
          sub_zero, hQ, add_sub_cancel]
        rw [hQ e, sub_eq_add_neg, tangentSpan_add
          fun z ↦ (hinv _).mem_carrier_add (Y.neg_mem (Y.starProjection_apply_mem e))]
        exact Submodule.sub_mem _ hu huY
    · have hne : e ∉ {w | (w, x) ∈ S} := fun h' ↦ hec (hgerm.eq_of_nhds.mp h')
      simp only [transfer, if_neg hne, eq_none_of_notMem hec]

end CobordismProgram.Emptying

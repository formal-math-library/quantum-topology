/-
The linking integral of an arc of `ℝ × ℝ × ℝ` with its push-off along a vector field: it is
defined for framed arcs between two horizontal planes, does not depend on the small amount of the
push-off, is constant along families, and counts the turns of the field around a vertical segment.
-/
import Canon.Lemmas.Analysis.GaussLinking.ArcClosure
import Canon.Lemmas.Analysis.NormalBand

/-!
# The linking integral of an arc with its push-off

For an arc `c` with a vector field `v` along it, `GaussLinking.pushLinking c v ε` is the linking
integral (`GaussLinking.arcLinking`) of the push-off `t ↦ c t + ε • v t`, closed up by its
translate by `(0, -3, 0)`, with the arc `c`, closed up by the half-lines issued from its end
points in the direction `(0, 1, 0)`.  The arcs in view are those of a framed tangle: they lie in
the slab `|y| < 1`, end in the plane `y = 0`, and the field is `(0, -1, 0)` at both end points
(`GaussLinking.IsFramedArc`).

* `GaussLinking.arcLinking_eq_of_directions`, `GaussLinking.arcLinking_eq_of_quarter_turn`: the
  half-lines that close up an arc may be turned without changing a linking integral.
* `GaussLinking.exists_pos_forall_arc_band`: tubular bands of uniform width for the arcs of a
  family.
* `GaussLinking.exists_pos_forall_pushClear`: in a family of framed arcs the push-offs by a
  small amount, closed up, are clear of the arcs and of their half-lines, uniformly.
* `GaussLinking.exists_pos_forall_pushLinking_eq`: the linking integral of a framed arc with its
  small push-offs does not depend on the amount and is constant along the family.
* `GaussLinking.IsFramedArc.comp`, `GaussLinking.IsFramedArc.rescale`: framed arcs under changes
  of parameter and under rescalings `(x, y, z) ↦ (F x, y, G z)`.
* `GaussLinking.pushLinking_vertical_down`, `GaussLinking.pushLinking_vertical_up`: for a
  vertical segment and the field `(-sin θ, -cos θ, 0)` the value is `±2` times the increase of
  the angle `θ`.
* `GaussLinking.arcLinking_eq_zero_of_snd_neg`, `GaussLinking.pushLinking_eq_zero_of_planar`: a
  closed curve in front of an arc does not link it; a plane arc does not link its push-off
  towards the viewer.
* `GaussLinking.exists_int_pushLinking`: the linking integral of an arc with a clear push-off is
  an integer multiple of `4π`.
-/

open MeasureTheory Set

namespace GaussLinking

/-! ### Turning the closing half-lines -/

/-- A vector `r` that is not on the closed half-line spanned by `-n`, for a unit vector `n`,
satisfies the condition under which the monopole potential of `n` is defined at `r`. -/
theorem sqrt_add_dot3_pos_of_forall_ne_smul {n r : ℝ × ℝ × ℝ} (hn : dot3 n n = 1)
    (h : ∀ l : ℝ, 0 ≤ l → r ≠ -(l • n)) : 0 < Real.sqrt (dot3 r r) + dot3 n r := by
  have hr : r ≠ 0 := by
    intro h0
    exact h 0 le_rfl (by simp [h0])
  rcases le_or_gt 0 (dot3 n r) with h0 | h0
  · exact sqrt_add_dot3_pos_of_nonneg hr h0
  · refine sqrt_add_dot3_pos hn hr fun t ht => ?_
    have e : t * dot3 n r = -1 := by
      have : dot3 n (t • r) = dot3 n (-n) := by rw [ht]
      simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg,
        Prod.snd_neg] at this hn ⊢
      linarith
    have ht0 : 0 < t := by
      by_contra hle
      have : 0 ≤ t * dot3 n r := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) h0.le
      linarith
    refine h t⁻¹ (inv_pos.2 ht0).le ?_
    rw [← smul_neg, ← ht, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

/-- The linking integral of a closed curve and an arc does not change when the two half-lines
that close up the arc are turned continuously, as long as the closed curve stays off them. -/
theorem arcLinking_eq_of_directions {α β : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hβ : ContDiff ℝ 1 β) (hα : ContDiff ℝ 1 α) (hp : Function.Periodic β T)
    (hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ α v) {n₀ n₁ : ℝ → ℝ × ℝ × ℝ}
    (hc₀ : Continuous n₀) (hc₁ : Continuous n₁) (hn₀ : ∀ θ, dot3 (n₀ θ) (n₀ θ) = 1)
    (hn₁ : ∀ θ, dot3 (n₁ θ) (n₁ θ) = 1)
    (hg₀ : ∀ θ u,
      0 < Real.sqrt (dot3 (β u - α 0) (β u - α 0)) + dot3 (n₀ θ) (β u - α 0))
    (hg₁ : ∀ θ u,
      0 < Real.sqrt (dot3 (β u - α 1) (β u - α 1)) + dot3 (n₁ θ) (β u - α 1))
    (θ θ' : ℝ) :
    arcLinking (n₀ θ) (n₁ θ) T β α = arcLinking (n₀ θ') (n₁ θ') T β α := by
  have hd : Continuous (deriv β) := hβ.continuous_deriv le_rfl
  have hmono : ∀ (n : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ), Continuous n →
      (∀ θ u, 0 < Real.sqrt (dot3 (β u - p) (β u - p)) + dot3 (n θ) (β u - p)) →
      Continuous fun θ => ∫ u in (0:ℝ)..T, monopole (n θ) (β u - p) (deriv β u) := by
    intro n p hn hg
    have hK : Continuous fun q : ℝ × ℝ => monopole (n q.1) (β q.2 - p) (deriv β q.2) := by
      unfold monopole
      have hr : Continuous fun q : ℝ × ℝ => β q.2 - p :=
        (hβ.continuous.comp continuous_snd).sub continuous_const
      have hρ : Continuous fun q : ℝ × ℝ => Real.sqrt (dot3 (β q.2 - p) (β q.2 - p)) :=
        Real.continuous_sqrt.comp (continuous_dot3 hr hr)
      have hnq : Continuous fun q : ℝ × ℝ => n q.1 := hn.comp continuous_fst
      refine (continuous_det3 hnq hr (hd.comp continuous_snd)).div
        (hρ.mul (hρ.add (continuous_dot3 hnq hr))) fun q => ?_
      exact mul_ne_zero (Real.sqrt_pos.mpr (dot3_self_pos_of_pos (hg q.1 q.2))).ne'
        (hg q.1 q.2).ne'
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 T
  have hf : Continuous fun θ => arcLinking (n₀ θ) (n₁ θ) T β α := by
    unfold arcLinking
    exact (continuous_const.sub (hmono n₁ (α 1) hc₁ hg₁)).add (hmono n₀ (α 0) hc₀ hg₀)
  exact eq_of_continuous_of_forall_exists_int hf (by positivity : (0:ℝ) < 4 * Real.pi)
    (fun θ => exists_int_arcLinking hβ hα hT hp hne (hn₀ θ) (hn₁ θ) (hg₀ θ) (hg₁ θ)) θ θ'

/-- **Turning the closing half-lines from horizontal to vertical.** Let `δ` be `1` or `-1`.  If
a closed curve `β` of period `1` is clear of an arc `α` and, seen from the initial point of the
arc, never lies in the quarter-plane `{(0, A, δ B) | A, B ≥ 0}`, and seen from the final point
never lies in the quarter-plane `{(0, A, -δ B) | A, B ≥ 0}`, then the linking integral of `β`
with the arc closed up by the half-lines of direction `(0, 1, 0)` equals the one with the arc
closed up by the vertical half-lines of directions `(0, 0, δ)` and `(0, 0, -δ)`. -/
theorem arcLinking_eq_of_quarter_turn {α β : ℝ → ℝ × ℝ × ℝ} (hβ : ContDiff ℝ 1 β)
    (hα : ContDiff ℝ 1 α) (hp : Function.Periodic β 1)
    (hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ α v) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (h₀ : ∀ u, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → β u - α 0 ≠ (0, A, δ * B))
    (h₁ : ∀ u, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → β u - α 1 ≠ (0, A, -(δ * B))) :
    arcLinking (0, -1, 0) (0, -1, 0) 1 β α = arcLinking (0, 0, -δ) (0, 0, δ) 1 β α := by
  set φ : ℝ → ℝ := fun τ => Real.pi / 2 * Real.smoothTransition τ with hφ
  have hφ0 : ∀ τ, 0 ≤ φ τ := fun τ =>
    mul_nonneg (by positivity) (Real.smoothTransition.nonneg τ)
  have hφ1 : ∀ τ, φ τ ≤ Real.pi / 2 := fun τ => by
    have := Real.smoothTransition.le_one τ
    have hpi := Real.pi_pos
    simp only [hφ]
    nlinarith
  have hcos : ∀ τ, 0 ≤ Real.cos (φ τ) := fun τ =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ0 τ, Real.pi_pos], hφ1 τ⟩
  have hsin : ∀ τ, 0 ≤ Real.sin (φ τ) := fun τ =>
    Real.sin_nonneg_of_nonneg_of_le_pi (hφ0 τ) (by linarith [hφ1 τ, Real.pi_pos])
  have hunit : ∀ (τ s : ℝ), s = δ ∨ s = -δ →
      dot3 ((0, -Real.cos (φ τ), s * Real.sin (φ τ)) : ℝ × ℝ × ℝ)
        (0, -Real.cos (φ τ), s * Real.sin (φ τ)) = 1 := by
    intro τ s hs
    have hs2 : s ^ 2 = 1 := by
      rcases hδ with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
    have := Real.sin_sq_add_cos_sq (φ τ)
    simp only [dot3]
    nlinarith
  have key := arcLinking_eq_of_directions one_pos hβ hα hp hne
    (n₀ := fun τ => (0, -Real.cos (φ τ), -δ * Real.sin (φ τ)))
    (n₁ := fun τ => (0, -Real.cos (φ τ), δ * Real.sin (φ τ)))
    (by fun_prop) (by fun_prop) (fun τ => hunit τ _ (Or.inr rfl))
    (fun τ => hunit τ _ (Or.inl rfl))
    (fun τ u => sqrt_add_dot3_pos_of_forall_ne_smul (hunit τ _ (Or.inr rfl)) fun l hl heq =>
      h₀ u (l * Real.cos (φ τ)) (l * Real.sin (φ τ)) (mul_nonneg hl (hcos τ))
        (mul_nonneg hl (hsin τ)) (heq.trans (by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              mul_zero, neg_zero] <;> ring)))
    (fun τ u => sqrt_add_dot3_pos_of_forall_ne_smul (hunit τ _ (Or.inl rfl)) fun l hl heq =>
      h₁ u (l * Real.cos (φ τ)) (l * Real.sin (φ τ)) (mul_nonneg hl (hcos τ))
        (mul_nonneg hl (hsin τ)) (heq.trans (by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              mul_zero, neg_zero] <;> ring))) 0 1
  simpa [hφ] using key

/-! ### Tubular bands of arcs -/

/-- A compactness principle for non-vanishing.  If a continuous map does not vanish at the points
of a compact set where a continuous level function is `≤ 0`, then it does not vanish at the
points of the compact set where the level is `≤ ε`, for some `ε > 0`. -/
theorem exists_pos_forall_ne_zero {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [T1Space E] [Zero E] {K : Set X} (hK : IsCompact K) {f : X → E} {h : X → ℝ}
    (hf : Continuous f) (hh : Continuous h) (h0 : ∀ x ∈ K, h x ≤ 0 → f x ≠ 0) :
    ∃ ε > 0, ∀ x ∈ K, h x ≤ ε → f x ≠ 0 := by
  have hC : IsCompact (K ∩ f ⁻¹' {0}) := hK.inter_right (isClosed_singleton.preimage hf)
  rcases (K ∩ f ⁻¹' {0}).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun x hx _ hfx => ?_⟩
    have : x ∈ K ∩ f ⁻¹' {0} := ⟨hx, hfx⟩
    rw [hempty] at this
    exact this
  · obtain ⟨z, hz, hzmin⟩ := hC.exists_isMinOn hne hh.continuousOn
    have hzpos : 0 < h z := by
      by_contra hle
      exact h0 z hz.1 (not_lt.1 hle) hz.2
    refine ⟨h z / 2, by positivity, fun x hx hxε hfx => ?_⟩
    have h3 : h z ≤ h x := hzmin ⟨hx, hfx⟩
    linarith

/-- **Tubular bands of arcs.** Let `c u` be a family of curves in space and `v u` a family of
vector fields along them, continuously differentiable in the parameter of the family and the
parameter of the curve.  If for every `u ∈ [0, 1]` the curve `c u` is injective on `[0, 1]` and
its velocity and the field are linearly independent at the parameters in `[0, 1]`, then there is
one `ε > 0` such that for all these `u` the map `(t, a) ↦ c u t + a • v u t` is injective on
`[0, 1] × [-ε, ε]`. -/
theorem exists_pos_forall_arc_band {c v : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hc : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 p.2)
    (hv : ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 p.2)
    (hinj : ∀ u ∈ Icc (0:ℝ) 1, InjOn (c u) (Icc 0 1))
    (hind : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      LinearIndependent ℝ ![deriv (c u) t, v u t]) :
    ∃ ε > 0, ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ a b : ℝ,
      |a| ≤ ε → |b| ≤ ε → c u s + a • v u s = c u t + b • v u t → s = t ∧ a = b := by
  set Φ : Unit → ℝ × ℝ × ℝ → ℝ × (ℝ × ℝ × ℝ) := fun _ => NormalBand.familyBandMap c v
    with hΦ
  have hΦc : ∀ i, Continuous (Φ i) := fun _ =>
    NormalBand.continuous_familyBandMap hc.continuous hv.continuous
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set h : ℝ × ℝ × ℝ → ℝ := fun x => |x.2.2| with hh
  have hhc : Continuous h := (continuous_snd.comp continuous_snd).abs
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Φ i x = Φ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set (ℝ × ℝ × ℝ)), IsOpen U ∧ InjOn (Φ i) U ∧ x ∈ U ∧
        (fun (_ : ℤ) (x : ℝ × ℝ × ℝ) => x) k y ∈ U := by
    rintro i j ⟨u, s, a⟩ ⟨hu, hs, -⟩ ⟨u', t, b⟩ ⟨-, ht, -⟩ ha hb heq
    have ha0 : a = 0 := abs_nonpos_iff.1 ha
    have hb0 : b = 0 := abs_nonpos_iff.1 hb
    subst ha0 hb0
    simp only [hΦ, NormalBand.familyBandMap, zero_smul, add_zero, Prod.mk.injEq] at heq
    obtain ⟨huu, hcc⟩ := heq
    subst huu
    have hst : s = t := hinj u hu hs ht hcc
    subst hst
    obtain ⟨D, hD, hDinj⟩ := NormalBand.exists_hasStrictFDerivAt_familyBandMap hc hv
      (hind u hu s hs)
    obtain ⟨U₀, hU₀, hU₀inj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hD hDinj
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    exact ⟨rfl, 0, U, hUo, hU₀inj.mono hUU₀, hU, hU⟩
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΦc
    (τ := fun (_ : ℤ) (x : ℝ × ℝ × ℝ) => x) (fun _ => continuous_id) hK hhc h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun u hu s hs t ht a b ha hb heq => ?_⟩
  have ha1 : |a| ≤ 1 := ha.trans (min_le_right _ _)
  have hb1 : |b| ≤ 1 := hb.trans (min_le_right _ _)
  have hxK : ((u, s, a) : ℝ × ℝ × ℝ) ∈ K := ⟨hu, hs, abs_le.1 ha1⟩
  have hyK : ((u, t, b) : ℝ × ℝ × ℝ) ∈ K := ⟨hu, ht, abs_le.1 hb1⟩
  have hxy : Φ () (u, s, a) = Φ () (u, t, b) := by
    simp only [hΦ, NormalBand.familyBandMap, heq]
  obtain ⟨-, k, U, hUo, hUinj, hxU, hyU⟩ :=
    hmain () () _ hxK _ hyK (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _)) hxy
  have hpair := hUinj hxU hyU hxy
  simp only [Prod.mk.injEq, true_and] at hpair
  exact hpair

/-! ### Framed arcs -/

/-- A framed arc between two horizontal planes, in the form needed to push it off itself: a
curve `c` that is injective on `[0, 1]` with a vector field `v` that is nowhere a multiple of its
velocity there and equals `(0, -1, 0)` at both end points; the end points lie in the plane
`y = 0`, the arc stays in the slab `|y| < 1`, and it meets the line parallel to the `y`-axis
through an end point only at that end point. -/
structure IsFramedArc (c v : ℝ → ℝ × ℝ × ℝ) : Prop where
  injOn : InjOn c (Icc 0 1)
  indep : ∀ t ∈ Icc (0:ℝ) 1, LinearIndependent ℝ ![deriv c t, v t]
  frame_zero : v 0 = (0, -1, 0)
  frame_one : v 1 = (0, -1, 0)
  snd_zero : (c 0).2.1 = 0
  snd_one : (c 1).2.1 = 0
  abs_snd_lt : ∀ t ∈ Icc (0:ℝ) 1, |(c t).2.1| < 1
  eq_of_line : ∀ t ∈ Icc (0:ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
    (c t).2.2 = (c e).2.2 → t = e

/-- The field of a framed arc at an end point. -/
theorem IsFramedArc.frame_end {c v : ℝ → ℝ × ℝ × ℝ} (h : IsFramedArc c v) {e : ℝ}
    (he : e = 0 ∨ e = 1) : v e = (0, -1, 0) := by
  rcases he with rfl | rfl
  · exact h.frame_zero
  · exact h.frame_one

/-- The end points of a framed arc lie in the plane `y = 0`. -/
theorem IsFramedArc.snd_end {c v : ℝ → ℝ × ℝ × ℝ} (h : IsFramedArc c v) {e : ℝ}
    (he : e = 0 ∨ e = 1) : (c e).2.1 = 0 := by
  rcases he with rfl | rfl
  · exact h.snd_zero
  · exact h.snd_one

/-- A framed arc stays a framed arc under a change of parameter with positive derivative that
fixes `0` and `1`, the field following the change. -/
theorem IsFramedArc.comp {c v : ℝ → ℝ × ℝ × ℝ} (h : IsFramedArc c v) (hc : Differentiable ℝ c)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : ∀ t, 0 < deriv φ t) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : IsFramedArc (fun t => c (φ t)) fun t => v (φ t) := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  have hmem : ∀ t ∈ Icc (0:ℝ) 1, φ t ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨h0 ▸ hmono.monotone ht.1, h1 ▸ hmono.monotone ht.2⟩
  have hφe : ∀ e : ℝ, e = 0 ∨ e = 1 → φ e = e := by
    rintro e (rfl | rfl)
    · exact h0
    · exact h1
  refine ⟨fun s hs t ht hst => hmono.injective (h.injOn (hmem s hs) (hmem t ht) hst),
    fun t ht => ?_, by simp only [h0, h.frame_zero], by simp only [h1, h.frame_one],
    by simp only [h0, h.snd_zero], by simp only [h1, h.snd_one],
    fun t ht => h.abs_snd_lt _ (hmem t ht), fun t ht e he e1 e3 => ?_⟩
  · have hd : deriv (fun t => c (φ t)) t = deriv φ t • deriv c (φ t) :=
      ((hc (φ t)).hasDerivAt.scomp t (hφ t).hasDerivAt).deriv
    have hind := h.indep (φ t) (hmem t ht)
    have hx : deriv c (φ t) ≠ 0 := hind.ne_zero 0
    rw [hd, LinearIndependent.pair_iff' (smul_ne_zero (hφ' t).ne' hx)]
    intro b hb
    rw [smul_smul] at hb
    exact (LinearIndependent.pair_iff' hx).1 hind _ hb
  · rw [hφe e he] at e1 e3
    exact hmono.injective ((h.eq_of_line (φ t) (hmem t ht) e he e1 e3).trans (hφe e he).symm)

/-- A framed arc stays a framed arc under a rescaling `(x, y, z) ↦ (F x, y, G z)` of space by
functions with positive derivative, the field being carried along by the differential of the
rescaling. -/
theorem IsFramedArc.rescale {c v : ℝ → ℝ × ℝ × ℝ} (h : IsFramedArc c v)
    (hc : Differentiable ℝ c) {F G : ℝ → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hF' : ∀ x, 0 < deriv F x) (hG' : ∀ x, 0 < deriv G x) :
    IsFramedArc (fun t => (F (c t).1, (c t).2.1, G (c t).2.2))
      fun t => (deriv F (c t).1 * (v t).1, (v t).2.1, deriv G (c t).2.2 * (v t).2.2) := by
  have hFm : StrictMono F := strictMono_of_deriv_pos hF'
  have hGm : StrictMono G := strictMono_of_deriv_pos hG'
  refine ⟨fun s hs t ht hst => ?_, fun t ht => ?_, by simp [h.frame_zero],
    by simp [h.frame_one], h.snd_zero, h.snd_one, h.abs_snd_lt, fun t ht e he e1 e3 =>
      h.eq_of_line t ht e he (hFm.injective e1) (hGm.injective e3)⟩
  · simp only [Prod.mk.injEq] at hst
    exact h.injOn hs ht
      (Prod.ext (hFm.injective hst.1) (Prod.ext hst.2.1 (hGm.injective hst.2.2)))
  · have hct := (hc t).hasDerivAt
    have hd : deriv (fun t => (F (c t).1, (c t).2.1, G (c t).2.2)) t =
        (deriv F (c t).1 * (deriv c t).1, (deriv c t).2.1,
          deriv G (c t).2.2 * (deriv c t).2.2) :=
      (((hF (c t).1).hasDerivAt.comp t (hasDerivAt_c1 hct)).prodMk
        ((hasDerivAt_c2 hct).prodMk
          ((hG (c t).2.2).hasDerivAt.comp t (hasDerivAt_c3 hct)))).deriv
    have hind := LinearIndependent.pair_iff.1 (h.indep t ht)
    rw [hd, LinearIndependent.pair_iff]
    intro a b hab
    refine hind a b (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have e := congrArg Prod.fst hab
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e ⊢
      have : deriv F (c t).1 * (a * (deriv c t).1 + b * (v t).1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (hF' _).ne'
    · have e := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hab
      simpa using e
    · have e := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hab
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at e ⊢
      have : deriv G (c t).2.2 * (a * (deriv c t).2.2 + b * (v t).2.2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (hG' _).ne'

/-! ### Push-offs of framed arcs are clear of the arc -/

/-- The closed-up push-off of an arc `c` by `ε` along the field `v` is clear of the arc: it does
not meet the part of the arc between the parameters `0` and `1`, nor the two half-lines issued
from the end points of the arc in the direction `(0, 1, 0)`. -/
def PushClear (c v : ℝ → ℝ × ℝ × ℝ) (ε : ℝ) : Prop :=
  ∀ s : ℝ, (∀ t ∈ Icc (0:ℝ) 1, closeUp (-3) (fun t => c t + ε • v t) s ≠ c t) ∧
    ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l →
      closeUp (-3) (fun t => c t + ε • v t) s ≠ c e + (0, l, 0)

/-- In a family of framed arcs, the push-offs by a small amount stay away from the part at
distance at least `δ` of the half-line issued from an end point. -/
theorem exists_pos_forall_pushOff_ne_ray {c v : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hc : Continuous fun p : ℝ × ℝ => c p.1 p.2) (hv : Continuous fun p : ℝ × ℝ => v p.1 p.2)
    (h : ∀ u ∈ Icc (0:ℝ) 1, IsFramedArc (c u) (v u)) {e : ℝ} (he : e = 0 ∨ e = 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε > 0, ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1, ∀ a : ℝ, |a| ≤ ε → ∀ l ∈ Icc δ 3,
      c u p + a • v u p ≠ c u e + (0, l, 0) := by
  set f : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    c x.1 x.2.1 + x.2.2.1 • v x.1 x.2.1 - (c x.1 e + (0, x.2.2.2, 0)) with hf
  have hfc : Continuous f := by
    have hπ : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hπe : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, e) :=
      continuous_fst.prodMk continuous_const
    have ha : Continuous fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hl : Continuous fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact ((hc.comp hπ).add (ha.smul (hv.comp hπ))).sub
      ((hc.comp hπe).add (continuous_const.prodMk (hl.prodMk continuous_const)))
  set K : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc δ 3 with hKdef
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hlev : Continuous fun x : ℝ × ℝ × ℝ × ℝ => |x.2.2.1| :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).abs
  obtain ⟨ε, hε, hmain⟩ := exists_pos_forall_ne_zero hK hfc hlev (by
    rintro ⟨u, p, a, l⟩ ⟨hu, hp, -, hl⟩ ha hfx
    have ha0 : a = 0 := abs_nonpos_iff.1 ha
    subst ha0
    simp only [hf, zero_smul, add_zero, sub_eq_zero] at hfx
    have e1 : (c u p).1 = (c u e).1 := by simpa using congrArg Prod.fst hfx
    have e2 : (c u p).2.1 = (c u e).2.1 + l := by
      simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hfx
    have e3 : (c u p).2.2 = (c u e).2.2 := by
      simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hfx
    have hpe : p = e := (h u hu).eq_of_line p hp e he e1 e3
    rw [hpe] at e2
    have hl1 : δ ≤ l := hl.1
    linarith)
  refine ⟨min ε 1, lt_min hε one_pos, fun u hu p hp a ha l hl heq => ?_⟩
  have ha1 : |a| ≤ 1 := ha.trans (min_le_right _ _)
  refine hmain (u, p, a, l) ⟨hu, hp, abs_le.1 ha1, hl⟩ (ha.trans (min_le_left _ _)) ?_
  simp only [hf, heq, sub_self]

/-- **Push-offs of framed arcs are clear.** In a family of framed arcs that is continuously
differentiable in the parameter of the family and the parameter of the arc, there is one
`ε₀ > 0` such that for all parameters `u ∈ [0, 1]` of the family the closed-up push-off of the
arc by any amount `0 < ε ≤ ε₀` is clear of the arc. -/
theorem exists_pos_forall_pushClear {c v : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hc : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 p.2)
    (hv : ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 p.2)
    (h : ∀ u ∈ Icc (0:ℝ) 1, IsFramedArc (c u) (v u)) :
    ∃ ε₀ > 0, ∀ u ∈ Icc (0:ℝ) 1, ∀ ε ∈ Ioc (0:ℝ) ε₀, PushClear (c u) (v u) ε := by
  obtain ⟨ε₁, hε₁, hband⟩ := exists_pos_forall_arc_band hc hv (fun u hu => (h u hu).injOn)
    (fun u hu => (h u hu).indep)
  obtain ⟨ε₂, hε₂, hray₀⟩ := exists_pos_forall_pushOff_ne_ray hc.continuous hv.continuous h
    (Or.inl rfl) hε₁
  obtain ⟨ε₃, hε₃, hray₁⟩ := exists_pos_forall_pushOff_ne_ray hc.continuous hv.continuous h
    (Or.inr rfl) hε₁
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    |>.exists_bound_of_continuousOn hv.continuous.continuousOn
  have hM' : 0 < |M| + 1 := by positivity
  refine ⟨min (min ε₁ (min ε₂ ε₃)) (1 / (|M| + 1)), by positivity, fun u hu ε hε s => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₂ :=
    hε.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε3 : ε ≤ ε₃ :=
    hε.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεM : ε * (|M| + 1) ≤ 1 := by
    have := hε.2.trans (min_le_right _ _)
    rwa [le_div_iff₀ hM'] at this
  have hεabs : |ε| = ε := abs_of_pos hε.1
  have hA := h u hu
  set p := closeParam s with hp
  set o := closeOffset s with ho
  have hpm : p ∈ Icc (0:ℝ) 1 := closeParam_mem_Icc s
  have hom : o ∈ Icc (0:ℝ) 1 := closeOffset_mem_Icc s
  have hq : closeUp (-3) (fun t => c u t + ε • v u t) s =
      c u p + ε • v u p + (0, -3 * o, 0) := rfl
  -- the push-off moves the second coordinate by less than `1`
  have hvy : |ε * (v u p).2.1| < 1 := by
    have h1 : |(v u p).2.1| ≤ ‖v u p‖ := (norm_fst_le (v u p).2).trans (norm_snd_le (v u p))
    have h2 : ‖v u p‖ ≤ M := hM (u, p) ⟨hu, hpm⟩
    have h3 : M ≤ |M| := le_abs_self M
    rw [abs_mul, hεabs]
    nlinarith [abs_nonneg (v u p).2.1, hε.1]
  obtain ⟨hvy1, hvy2⟩ := abs_lt.1 hvy
  have hcy := abs_lt.1 (hA.abs_snd_lt p hpm)
  -- the three coordinates of an equation between points
  have coords : ∀ {P Q : ℝ × ℝ × ℝ}, P = Q → P.1 = Q.1 ∧ P.2.1 = Q.2.1 ∧ P.2.2 = Q.2.2 :=
    fun hPQ => ⟨congrArg Prod.fst hPQ, congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hPQ,
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hPQ⟩
  -- the two straight pieces through the end points
  have hstraight : ∀ e' : ℝ, e' = 0 ∨ e' = 1 → p = e' →
      (∀ t ∈ Icc (0:ℝ) 1, c u p + ε • v u p + (0, -3 * o, 0) ≠ c u t) ∧
      ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l →
        c u p + ε • v u p + (0, -3 * o, 0) ≠ c u e + (0, l, 0) := by
    intro e' he' hpe
    have he'm : e' ∈ Icc (0:ℝ) 1 := hpe ▸ hpm
    rw [hpe, hA.frame_end he']
    refine ⟨fun t ht heq => ?_, fun e he l hl heq => ?_⟩
    · obtain ⟨e1, e2, e3⟩ := coords heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, add_zero, mul_neg, mul_one] at e1 e2 e3
      have hte : t = e' := hA.eq_of_line t ht e' he' e1.symm e3.symm
      rw [hte] at e2
      linarith [hom.1, hε.1]
    · obtain ⟨e1, e2, e3⟩ := coords heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, add_zero, mul_neg, mul_one] at e1 e2 e3
      have hee : e' = e := hA.eq_of_line e' he'm e he e1 e3
      rw [hee] at e2
      linarith [hom.1, hε.1]
  rw [hq]
  rcases closeOffset_or_closeParam s with h0 | h1 | hp0 | hp1
  · -- on the push-off itself
    rw [← ho] at h0
    simp only [h0, mul_zero, Prod.mk_zero_zero, add_zero]
    refine ⟨fun t ht heq => ?_, fun e he l hl heq => ?_⟩
    · have := hband u hu p hpm t ht ε 0 (hεabs.le.trans hε1) (by simpa using hε₁.le)
        (by simpa using heq)
      exact hε.1.ne' this.2
    · rcases le_or_gt l ε₁ with hl1 | hl1
      · have e1 : c u e + (0, l, 0) = c u e + (-l) • v u e := by
          rw [hA.frame_end he]
          simp
        have hem : e ∈ Icc (0:ℝ) 1 := by rcases he with rfl | rfl <;> simp
        have := hband u hu p hpm e hem ε (-l) (hεabs.le.trans hε1)
          (by rw [abs_neg, abs_of_nonneg hl]; exact hl1) (heq.trans e1)
        linarith [this.2, hε.1]
      · rcases le_or_gt l 3 with hl3 | hl3
        · rcases he with rfl | rfl
          · exact hray₀ u hu p hpm ε (hεabs.le.trans hε2) l ⟨hl1.le, hl3⟩ heq
          · exact hray₁ u hu p hpm ε (hεabs.le.trans hε3) l ⟨hl1.le, hl3⟩ heq
        · obtain ⟨-, e2, -⟩ := coords heq
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            hA.snd_end he, zero_add] at e2
          linarith
  · -- on the translate of the push-off
    rw [← ho] at h1
    rw [h1, mul_one]
    refine ⟨fun t ht heq => ?_, fun e he l hl heq => ?_⟩
    · obtain ⟨-, e2, -⟩ := coords heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e2
      have := abs_lt.1 (hA.abs_snd_lt t ht)
      linarith
    · obtain ⟨-, e2, -⟩ := coords heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hA.snd_end he, zero_add] at e2
      linarith
  · exact hstraight 0 (Or.inl rfl) hp0
  · exact hstraight 1 (Or.inr rfl) hp1

/-! ### The linking integral of an arc with its push-off -/

/-- A point that is not on the half-line issued from `p` in the direction `(0, 1, 0)` satisfies
the condition under which the monopole potential of the vector `(0, -1, 0)` centred at `p` is
defined. -/
theorem sqrt_add_dot3_pos_of_forall_ne {p q : ℝ × ℝ × ℝ}
    (h : ∀ l : ℝ, 0 ≤ l → q ≠ p + (0, l, 0)) :
    0 < Real.sqrt (dot3 (q - p) (q - p)) + dot3 (0, -1, 0) (q - p) := by
  refine sqrt_add_dot3_pos_of_forall_ne_smul (by simp [dot3]) fun l hl heq => h l hl ?_
  rw [sub_eq_iff_eq_add'.1 heq]
  simp

/-- The linking integral of an arc `c` with its push-off by `ε` along a vector field `v`: the
push-off `t ↦ c t + ε • v t` is closed up by its translate by `(0, -3, 0)`, and the arc by the
two half-lines issued from its end points in the direction `(0, 1, 0)`.  For a framed arc and a
small `ε > 0` this is `4π` times the number of turns of the field around the arc. -/
noncomputable def pushLinking (c v : ℝ → ℝ × ℝ × ℝ) (ε : ℝ) : ℝ :=
  arcLinking (0, -1, 0) (0, -1, 0) 1 (closeUp (-3) (fun t => c t + ε • v t)) c

/-- The linking integral of an arc with its push-off only depends on the arc and the field
between the parameters `0` and `1`. -/
theorem pushLinking_congr {c c' v v' : ℝ → ℝ × ℝ × ℝ} (hc : Differentiable ℝ c)
    (hc' : Differentiable ℝ c') (hcc : EqOn c' c (Icc (0:ℝ) 1)) (hvv : EqOn v' v (Icc (0:ℝ) 1))
    (ε : ℝ) : pushLinking c' v' ε = pushLinking c v ε := by
  have e : closeUp (-3) (fun t => c' t + ε • v' t) = closeUp (-3) fun t => c t + ε • v t := by
    funext s
    simp only [closeUp]
    rw [hcc (closeParam_mem_Icc s), hvv (closeParam_mem_Icc s)]
  unfold pushLinking
  rw [e]
  exact arcLinking_congr hc hc' hcc _ _ _ _

/-- The linking integral of an arc with its push-off does not change along a path in a family of
arcs with vector fields and in the amount of the push-off, as long as the closed-up push-off
stays clear of the arc. -/
theorem pushLinking_eq_of_path {c v : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hc : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 p.2)
    (hv : ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 p.2) {p e : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (he : ContDiff ℝ 1 e) (hclear : ∀ τ, PushClear (c (p τ)) (v (p τ)) (e τ)) (τ τ' : ℝ) :
    pushLinking (c (p τ)) (v (p τ)) (e τ) = pushLinking (c (p τ')) (v (p τ')) (e τ') := by
  have hπ : ContDiff ℝ 1 fun q : ℝ × ℝ => (p q.1, q.2) :=
    (hp.comp contDiff_fst).prodMk contDiff_snd
  have h₂ : ContDiff ℝ 1 fun q : ℝ × ℝ => c (p q.1) q.2 := hc.comp hπ
  have hG : ContDiff ℝ 1 fun q : ℝ × ℝ => c (p q.1) q.2 + e q.1 • v (p q.1) q.2 :=
    h₂.add ((he.comp contDiff_fst).smul (hv.comp hπ))
  have h₁ := contDiff_closeUp_family (n := 1) (-3)
    (g := fun τ t => c (p τ) t + e τ • v (p τ) t) hG
  have hn : dot3 ((0, -1, 0) : ℝ × ℝ × ℝ) (0, -1, 0) = 1 := by simp [dot3]
  exact arcLinking_eq_of_family one_pos
    (g₁ := fun τ s => closeUp (-3) (fun t => c (p τ) t + e τ • v (p τ) t) s)
    (g₂ := fun τ t => c (p τ) t) h₁ h₂ (fun τ s => closeUp_periodic _ _ s)
    (fun τ s t ht => (hclear τ s).1 t ht) hn hn
    (fun τ s => sqrt_add_dot3_pos_of_forall_ne fun l hl => by
      simpa using (hclear τ s).2 0 (Or.inl rfl) l hl)
    (fun τ s => sqrt_add_dot3_pos_of_forall_ne fun l hl => by
      simpa using (hclear τ s).2 1 (Or.inr rfl) l hl) τ τ'

/-- **The linking integral of a framed arc with its small push-offs is constant along a
family.** In a family of framed arcs that is continuously differentiable in the parameter of the
family and the parameter of the arc, there is one `ε₀ > 0` such that the linking integral of the
arc with its push-off by `ε` takes one and the same value for all parameters `u ∈ [0, 1]` of the
family and all amounts `0 < ε ≤ ε₀`. -/
theorem exists_pos_forall_pushLinking_eq {c v : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hc : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 p.2)
    (hv : ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 p.2)
    (h : ∀ u ∈ Icc (0:ℝ) 1, IsFramedArc (c u) (v u)) :
    ∃ ε₀ > 0, ∀ u ∈ Icc (0:ℝ) 1, ∀ u' ∈ Icc (0:ℝ) 1, ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ ε' ∈ Ioc (0:ℝ) ε₀,
      pushLinking (c u) (v u) ε = pushLinking (c u') (v u') ε' := by
  obtain ⟨ε₀, hε₀, hcl⟩ := exists_pos_forall_pushClear hc hv h
  refine ⟨ε₀, hε₀, fun u hu u' hu' ε hε ε' hε' => ?_⟩
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have key := pushLinking_eq_of_path hc hv
    (p := fun τ => u + Real.smoothTransition τ * (u' - u))
    (e := fun τ => ε + Real.smoothTransition τ * (ε' - ε))
    (contDiff_const.add (hσ.mul contDiff_const)) (contDiff_const.add (hσ.mul contDiff_const))
    (fun τ => by
      have h0 := Real.smoothTransition.nonneg τ
      have h1 := Real.smoothTransition.le_one τ
      refine hcl _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩
      · nlinarith [hu.1, hu'.1]
      · nlinarith [hu.2, hu'.2]
      · have e1 : 0 ≤ (1 - Real.smoothTransition τ) * ε := mul_nonneg (by linarith) hε.1.le
        rcases h0.eq_or_lt with h | h
        · rw [← h]
          simpa using hε.1
        · have e2 : 0 < Real.smoothTransition τ * ε' := mul_pos h hε'.1
          nlinarith
      · nlinarith [hε.2, hε'.2]) 0 1
  simpa using key

/-! ### A vertical segment with a turning field -/

/-- **The angular form along a curve given in polar form.** If between the times `a ≤ b` a plane
curve `(x, y)` is `(-ρ sin Θ, -ρ cos Θ)` for a differentiable angle `Θ` and a radius `ρ ≠ 0`,
then the integral of the angular form `(x y' - y x') / (x² + y²)` is `-(Θ b - Θ a)`. -/
theorem integral_angular_of_polar {x y x' y' Θ Θ' : ℝ → ℝ} {a b ρ : ℝ} (hab : a ≤ b)
    (hρ : ρ ≠ 0) (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hx' : Continuous x') (hy' : Continuous y') (hΘ : ∀ t, HasDerivAt Θ (Θ' t) t)
    (hxΘ : ∀ t ∈ Icc a b, x t = -ρ * Real.sin (Θ t))
    (hyΘ : ∀ t ∈ Icc a b, y t = -ρ * Real.cos (Θ t)) :
    ∫ t in a..b, (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) = -(Θ b - Θ a) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hΘc : Continuous Θ := continuous_iff_continuousAt.2 fun t => (hΘ t).continuousAt
  have hden : ∀ t ∈ Icc a b, x t ^ 2 + y t ^ 2 = ρ ^ 2 := by
    intro t ht
    rw [hxΘ t ht, hyΘ t ht]
    have := Real.sin_sq_add_cos_sq (Θ t)
    linear_combination ρ ^ 2 * this
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t => -Θ t)
      ((x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2)) t := by
    intro t ht
    have hmem : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hxe : x =ᶠ[nhds t] fun s => -ρ * Real.sin (Θ s) :=
      Filter.mem_of_superset hmem fun s hs => hxΘ s hs
    have hye : y =ᶠ[nhds t] fun s => -ρ * Real.cos (Θ s) :=
      Filter.mem_of_superset hmem fun s hs => hyΘ s hs
    have h1 : HasDerivAt (fun s => -ρ * Real.sin (Θ s)) (-ρ * (Real.cos (Θ t) * Θ' t)) t :=
      ((hΘ t).sin).const_mul (-ρ)
    have h2 : HasDerivAt (fun s => -ρ * Real.cos (Θ s)) (-ρ * (-Real.sin (Θ t) * Θ' t)) t :=
      ((hΘ t).cos).const_mul (-ρ)
    have ex : x' t = -ρ * (Real.cos (Θ t) * Θ' t) :=
      (hx t).unique (h1.congr_of_eventuallyEq hxe)
    have ey : y' t = -ρ * (-Real.sin (Θ t) * Θ' t) :=
      (hy t).unique (h2.congr_of_eventuallyEq hye)
    have hmemt : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have e : (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) = -Θ' t := by
      rw [hden t hmemt, div_eq_iff hρ2, ex, ey, hxΘ t hmemt, hyΘ t hmemt]
      have := Real.sin_sq_add_cos_sq (Θ t)
      linear_combination (-ρ ^ 2 * Θ' t) * this
    rw [e]
    exact (hΘ t).neg
  have hcont : ContinuousOn (fun t => (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2))
      (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [hden t ht]
    exact hρ2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (f := fun t => -Θ t)
    hΘc.neg.continuousOn hderiv hcont.intervalIntegrable]
  ring

/-- The curve at distance `ε` from the vertical line over `(x₀, 0)` that is seen from that line
in the direction `(-sin (θ t), -cos (θ t))` at the height `z t`: the push-off by `ε` of a curve
on that line along the horizontal unit field of angle `θ`. -/
noncomputable def screwCurve (x₀ ε : ℝ) (θ z : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (x₀ - ε * Real.sin (θ t), -(ε * Real.cos (θ t)), z t)

/-- The curve around a vertical line is continuously differentiable when its angle and its height
are. -/
theorem contDiff_screwCurve (x₀ ε : ℝ) {θ z : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hz : ContDiff ℝ 1 z) : ContDiff ℝ 1 (screwCurve x₀ ε θ z) := by
  unfold screwCurve
  exact (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp hθ))).prodMk
    ((contDiff_const.mul (Real.contDiff_cos.comp hθ)).neg.prodMk hz)

/-- At the time `1/8` the parameter along the arc of a closed-up curve has reached `1`. -/
theorem closeParam_eighth : closeParam (1 / 8) = 1 := by
  have h := congrArg Prod.fst (closeUp_eighth 0 fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ))
  rwa [closeUp_fst] at h

/-- At the time `-1/8` the parameter along the arc of a closed-up curve is still `0`. -/
theorem closeParam_neg_eighth : closeParam (-(1 / 8)) = 0 := by
  have h := congrArg Prod.fst (closeUp_neg_eighth 0 fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ))
  rwa [closeUp_fst] at h

section Turning

variable {θ z : ℝ → ℝ} {x₀ ε : ℝ}

/-- The second coordinate of the closed-up curve around a vertical line is negative on its
translate and on the straight pieces through its end points, when the angle is a multiple of `2π`
at both end points. -/
theorem closeUp_screwCurve_snd_fst_neg (hε : 0 < ε) (hε3 : ε < 3)
    (h0 : Real.cos (θ 0) = 1) (h1 : Real.cos (θ 1) = 1) {t : ℝ}
    (ht : closeOffset t = 1 ∨ closeParam t = 0 ∨ closeParam t = 1) :
    (closeUp (-3) (screwCurve x₀ ε θ z) t).2.1 < 0 := by
  rw [closeUp_snd_fst]
  have ho := closeOffset_mem_Icc t
  simp only [screwCurve]
  rcases ht with h | h | h
  · rw [h]
    have := Real.neg_one_le_cos (θ (closeParam t))
    nlinarith
  · rw [h, h0]
    linarith [ho.1]
  · rw [h, h1]
    linarith [ho.1]

/-- The closed-up curve around a vertical line stays off that line. -/
theorem closeUp_screwCurve_off (hε : 0 < ε) (hε3 : ε < 3) (h0 : Real.cos (θ 0) = 1)
    (h1 : Real.cos (θ 1) = 1) (u : ℝ) :
    (closeUp (-3) (screwCurve x₀ ε θ z) u).1 - x₀ ≠ 0 ∨
      (closeUp (-3) (screwCurve x₀ ε θ z) u).2.1 ≠ 0 := by
  rcases closeOffset_or_closeParam u with h | h | h | h
  · rw [closeUp_fst, closeUp_snd_fst, h]
    simp only [screwCurve, mul_zero, add_zero, sub_sub_cancel_left, ne_eq, neg_eq_zero,
      mul_eq_zero, hε.ne', false_or]
    by_contra hcon
    push Not at hcon
    have := Real.sin_sq_add_cos_sq (θ (closeParam u))
    rw [hcon.1, hcon.2] at this
    norm_num at this
  · exact Or.inr (closeUp_screwCurve_snd_fst_neg hε hε3 h0 h1 (Or.inl h)).ne
  · exact Or.inr (closeUp_screwCurve_snd_fst_neg hε hε3 h0 h1 (Or.inr (Or.inl h))).ne
  · exact Or.inr (closeUp_screwCurve_snd_fst_neg hε hε3 h0 h1 (Or.inr (Or.inr h))).ne

/-- **The winding of the closed-up curve around a vertical line.** The integral of the angular
form around the vertical line over `(x₀, 0)` along the closed-up curve of angle `θ` at distance
`ε` is minus the increase of the angle, when the angle is a multiple of `2π` at both end
points. -/
theorem integral_angular_closeUp_screwCurve (hθ : ContDiff ℝ 1 θ) (hz : ContDiff ℝ 1 z)
    (hε : 0 < ε) (hε3 : ε < 3) (h0 : Real.sin (θ 0) = 0) (h0' : Real.cos (θ 0) = 1)
    (h1 : Real.sin (θ 1) = 0) (h1' : Real.cos (θ 1) = 1) :
    ∫ u in (0:ℝ)..1, (((closeUp (-3) (screwCurve x₀ ε θ z) u).1 - x₀) *
        (deriv (closeUp (-3) (screwCurve x₀ ε θ z)) u).2.1 -
      (closeUp (-3) (screwCurve x₀ ε θ z) u).2.1 *
        (deriv (closeUp (-3) (screwCurve x₀ ε θ z)) u).1) /
        (((closeUp (-3) (screwCurve x₀ ε θ z) u).1 - x₀) ^ 2 +
          (closeUp (-3) (screwCurve x₀ ε θ z) u).2.1 ^ 2) = -(θ 1 - θ 0) := by
  set β := closeUp (-3) (screwCurve x₀ ε θ z) with hβdef
  have hβ : ContDiff ℝ 1 β := contDiff_closeUp (-3) (contDiff_screwCurve x₀ ε hθ hz)
  have hx : ∀ t, HasDerivAt (fun t => (β t).1 - x₀) (deriv β t).1 t :=
    fun t => (hasDerivAt_c1 (hβ.differentiable one_ne_zero t).hasDerivAt).sub_const x₀
  have hy : ∀ t, HasDerivAt (fun t => (β t).2.1) (deriv β t).2.1 t :=
    fun t => hasDerivAt_c2 (hβ.differentiable one_ne_zero t).hasDerivAt
  have hd : Continuous (deriv β) := hβ.continuous_deriv le_rfl
  have hd1 : Continuous fun t => (deriv β t).1 := continuous_fst.comp hd
  have hd2 : Continuous fun t => (deriv β t).2.1 :=
    (continuous_fst.comp continuous_snd).comp hd
  have hoff : ∀ t, 0 < ((β t).1 - x₀) ^ 2 + (β t).2.1 ^ 2 := by
    intro t
    rcases closeUp_screwCurve_off (θ := θ) (z := z) (x₀ := x₀) hε hε3 h0' h1' t with h | h <;>
      positivity
  set f : ℝ → ℝ := fun u => (((β u).1 - x₀) * (deriv β u).2.1 - (β u).2.1 * (deriv β u).1) /
      (((β u).1 - x₀) ^ 2 + (β u).2.1 ^ 2) with hf
  have hfc : Continuous f := by
    have hc := hβ.continuous
    have hc1 : Continuous fun t => (β t).1 := continuous_fst.comp hc
    have hc2 : Continuous fun t => (β t).2.1 := (continuous_fst.comp continuous_snd).comp hc
    exact ((hc1.sub continuous_const).mul hd2 |>.sub (hc2.mul hd1)).div
      (((hc1.sub continuous_const).pow 2).add (hc2.pow 2)) fun t => (hoff t).ne'
  have hfp : Function.Periodic f 1 := by
    intro t
    simp only [hf, hβdef, closeUp_periodic (-3) _ t, periodic_deriv (closeUp_periodic (-3) _) t]
  have e1 : ∫ u in (0:ℝ)..1, f u = ∫ u in (-(1 / 8) : ℝ)..(7 / 8), f u := by
    have := hfp.intervalIntegral_add_eq 0 (-(1 / 8))
    rw [zero_add] at this
    rw [this]
    norm_num
  have e2 : ∫ u in (-(1 / 8) : ℝ)..(7 / 8), f u =
      (∫ u in (-(1 / 8) : ℝ)..(1 / 8), f u) + ∫ u in (1 / 8 : ℝ)..(7 / 8), f u :=
    (intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)).symm
  -- the part along the curve itself
  have hθd : ∀ s, HasDerivAt θ (deriv θ s) s := fun s =>
    (hθ.differentiable one_ne_zero s).hasDerivAt
  have hcp : ∀ t, HasDerivAt closeParam (deriv closeParam t) t := fun t =>
    (contDiff_closeParam.differentiable (by simp) t).hasDerivAt
  have p1 := integral_angular_of_polar (a := -(1 / 8)) (b := 1 / 8) (ρ := ε)
    (Θ := fun t => θ (closeParam t))
    (Θ' := fun t => deriv θ (closeParam t) * deriv closeParam t)
    (by norm_num) hε.ne' hx hy hd1 hd2 (fun t => (hθd (closeParam t)).comp t (hcp t))
    (fun t _ => by
      rw [hβdef, closeUp_fst]
      simp only [screwCurve]
      ring)
    (fun t ht => by
      rw [hβdef, closeUp_snd_fst, closeOffset_eq_zero_of_abs_le (abs_le.2 ht)]
      simp only [screwCurve]
      ring)
  -- the part along the translate and the straight pieces
  have p2 := integral_angular_lower (a := 1 / 8) (b := 7 / 8) hx hy hd1 hd2 (fun t ht => by
    rw [uIcc_of_le (by norm_num)] at ht
    exact Or.inl (closeUp_screwCurve_snd_fst_neg hε hε3 h0' h1'
      (closeOffset_or_closeParam_of_mem ht)))
  have hper : β (7 / 8) = screwCurve x₀ ε θ z 0 := by
    have := closeUp_periodic (-3) (screwCurve x₀ ε θ z) (-(1 / 8))
    rw [show (-(1 / 8) : ℝ) + 1 = 7 / 8 by norm_num] at this
    rw [hβdef, this, closeUp_neg_eighth]
  have hβ8 : β (1 / 8) = screwCurve x₀ ε θ z 1 := closeUp_eighth _ _
  rw [e1, e2]
  simp only [hf] at p1 p2 ⊢
  rw [p1, p2, hper, hβ8, closeParam_eighth, closeParam_neg_eighth]
  simp only [screwCurve, h0, h0', h1, h1', mul_zero, sub_zero, sub_self, mul_one]
  ring

/-- **The linking integral of a vertical segment run downwards with its push-off along a turning
field.** For the segment from the height `h` to the height `0` over `(x₀, 0)` and the horizontal
unit field `(-sin θ, -cos θ, 0)`, which is `(0, -1, 0)` at both end points, the linking integral
with the push-off by `0 < ε < 3` is twice the increase of the angle `θ`: `4π` for each full
right-handed turn. -/
theorem pushLinking_vertical_down (hθ : ContDiff ℝ 1 θ) (x₀ : ℝ) {h ε : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hε3 : ε < 3) (h0 : Real.sin (θ 0) = 0) (h0' : Real.cos (θ 0) = 1)
    (h1 : Real.sin (θ 1) = 0) (h1' : Real.cos (θ 1) = 1) :
    pushLinking (fun t => (x₀, 0, h * (1 - t)))
      (fun t => (-Real.sin (θ t), -Real.cos (θ t), 0)) ε = 2 * (θ 1 - θ 0) := by
  have hP : (fun t => ((x₀, 0, h * (1 - t)) : ℝ × ℝ × ℝ) +
      ε • ((-Real.sin (θ t), -Real.cos (θ t), 0) : ℝ × ℝ × ℝ)) =
      screwCurve x₀ ε θ fun t => h * (1 - t) := by
    funext t
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [screwCurve, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
  have hz : ContDiff ℝ 1 fun t : ℝ => h * (1 - t) := by fun_prop
  have hα : ContDiff ℝ 1 fun t : ℝ => ((x₀, 0, h * (1 - t)) : ℝ × ℝ × ℝ) := by fun_prop
  unfold pushLinking
  rw [hP]
  set β := closeUp (-3) (screwCurve x₀ ε θ fun t => h * (1 - t)) with hβdef
  have hβ : ContDiff ℝ 1 β := contDiff_closeUp (-3) (contDiff_screwCurve x₀ ε hθ hz)
  have hoff : ∀ u, (β u).1 - x₀ ≠ 0 ∨ (β u).2.1 ≠ 0 := closeUp_screwCurve_off hε hε3 h0' h1'
  have hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ (x₀, 0, h * (1 - v)) := by
    intro u v _ heq
    rcases hoff u with h' | h'
    · exact h' (by rw [heq]; simp)
    · exact h' (by rw [heq])
  have hend : ∀ u, closeParam u = 0 ∨ closeParam u = 1 → (β u).2.1 < 0 := fun u hu =>
    closeUp_screwCurve_snd_fst_neg hε hε3 h0' h1' (Or.inr hu)
  rw [arcLinking_eq_of_quarter_turn hβ hα (closeUp_periodic _ _) hne (δ := 1) (Or.inl rfl)
    (fun u A B hA hB heq => by
      have e2 : (β u).2.1 - 0 = A := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq
      have e3 : (β u).2.2 - h * (1 - 0) = 1 * B := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq
      rw [hβdef, closeUp_snd_snd] at e3
      simp only [screwCurve] at e3
      have hp0 : closeParam u = 0 := by
        have := (closeParam_mem_Icc u).1
        nlinarith
      linarith [hend u (Or.inl hp0)])
    (fun u A B hA hB heq => by
      have e2 : (β u).2.1 - 0 = A := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq
      have e3 : (β u).2.2 - h * (1 - 1) = -(1 * B) :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq
      rw [hβdef, closeUp_snd_snd] at e3
      simp only [screwCurve] at e3
      have hp1 : closeParam u = 1 := by
        have := (closeParam_mem_Icc u).2
        nlinarith
      linarith [hend u (Or.inr hp1)]),
    arcLinking_vertical h 1 hβ hoff,
    integral_angular_closeUp_screwCurve hθ hz hε hε3 h0 h0' h1 h1']
  ring

/-- **The linking integral of a vertical segment run upwards with its push-off along a turning
field.** For the segment from the height `0` to the height `h` over `(x₀, 0)` and the horizontal
unit field `(-sin θ, -cos θ, 0)`, which is `(0, -1, 0)` at both end points, the linking integral
with the push-off by `0 < ε < 3` is minus twice the increase of the angle `θ`. -/
theorem pushLinking_vertical_up (hθ : ContDiff ℝ 1 θ) (x₀ : ℝ) {h ε : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (hε3 : ε < 3) (h0 : Real.sin (θ 0) = 0) (h0' : Real.cos (θ 0) = 1)
    (h1 : Real.sin (θ 1) = 0) (h1' : Real.cos (θ 1) = 1) :
    pushLinking (fun t => (x₀, 0, h * t))
      (fun t => (-Real.sin (θ t), -Real.cos (θ t), 0)) ε = -2 * (θ 1 - θ 0) := by
  have hP : (fun t => ((x₀, 0, h * t) : ℝ × ℝ × ℝ) +
      ε • ((-Real.sin (θ t), -Real.cos (θ t), 0) : ℝ × ℝ × ℝ)) =
      screwCurve x₀ ε θ fun t => h * t := by
    funext t
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [screwCurve, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
  have hz : ContDiff ℝ 1 fun t : ℝ => h * t := by fun_prop
  have hα : ContDiff ℝ 1 fun t : ℝ => ((x₀, 0, h * t) : ℝ × ℝ × ℝ) := by fun_prop
  unfold pushLinking
  rw [hP]
  set β := closeUp (-3) (screwCurve x₀ ε θ fun t => h * t) with hβdef
  have hβ : ContDiff ℝ 1 β := contDiff_closeUp (-3) (contDiff_screwCurve x₀ ε hθ hz)
  have hoff : ∀ u, (β u).1 - x₀ ≠ 0 ∨ (β u).2.1 ≠ 0 := closeUp_screwCurve_off hε hε3 h0' h1'
  have hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, β u ≠ (x₀, 0, h * v) := by
    intro u v _ heq
    rcases hoff u with h' | h'
    · exact h' (by rw [heq]; simp)
    · exact h' (by rw [heq])
  have hend : ∀ u, closeParam u = 0 ∨ closeParam u = 1 → (β u).2.1 < 0 := fun u hu =>
    closeUp_screwCurve_snd_fst_neg hε hε3 h0' h1' (Or.inr hu)
  rw [arcLinking_eq_of_quarter_turn hβ hα (closeUp_periodic _ _) hne (δ := -1) (Or.inr rfl)
    (fun u A B hA hB heq => by
      have e2 : (β u).2.1 - 0 = A := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq
      have e3 : (β u).2.2 - h * 0 = -1 * B := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq
      rw [hβdef, closeUp_snd_snd] at e3
      simp only [screwCurve] at e3
      have hp0 : closeParam u = 0 := by
        have := (closeParam_mem_Icc u).1
        nlinarith
      linarith [hend u (Or.inl hp0)])
    (fun u A B hA hB heq => by
      have e2 : (β u).2.1 - 0 = A := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq
      have e3 : (β u).2.2 - h * 1 = -(-1 * B) := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq
      rw [hβdef, closeUp_snd_snd] at e3
      simp only [screwCurve] at e3
      have hp1 : closeParam u = 1 := by
        have := (closeParam_mem_Icc u).2
        nlinarith
      linarith [hend u (Or.inr hp1)]),
    neg_neg, arcLinking_vertical_up h 1 hβ hoff,
    integral_angular_closeUp_screwCurve hθ hz hε hε3 h0 h0' h1 h1']
  ring

end Turning

/-! ### Vanishing and integrality -/

/-- The linking integral of a constant closed curve with an arc vanishes. -/
theorem arcLinking_const (n₀ n₁ : ℝ × ℝ × ℝ) (T : ℝ) (p : ℝ × ℝ × ℝ) (α : ℝ → ℝ × ℝ × ℝ) :
    arcLinking n₀ n₁ T (fun _ => p) α = 0 := by
  simp [arcLinking, gaussIntegrand, monopole, det3]

/-- **A closed curve in front of an arc does not link it.** If a closed curve lies in the open
half-space `y < 0` and an arc in the closed half-space `y ≥ 0`, the arc being closed up by the
two half-lines issued from its end points in the direction `(0, 1, 0)`, then their linking
integral vanishes: the closed curve can be shrunk to a point inside its half-space. -/
theorem arcLinking_eq_zero_of_snd_neg {α β : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hβ : ContDiff ℝ 1 β) (hα : ContDiff ℝ 1 α) (hp : Function.Periodic β T)
    (hβy : ∀ s, (β s).2.1 < 0) (hαy : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ (α v).2.1) :
    arcLinking (0, -1, 0) (0, -1, 0) T β α = 0 := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  set g₁ : ℝ → ℝ → ℝ × ℝ × ℝ :=
    fun u s => β 0 + (1 - Real.smoothTransition u) • (β s - β 0) with hg₁
  have h₁ : ContDiff ℝ 1 fun q : ℝ × ℝ => g₁ q.1 q.2 :=
    contDiff_const.add ((contDiff_const.sub (hσ.comp contDiff_fst)).smul
      ((hβ.comp contDiff_snd).sub contDiff_const))
  have h₂ : ContDiff ℝ 1 fun q : ℝ × ℝ => α q.2 := hα.comp contDiff_snd
  have hy : ∀ u s, (g₁ u s).2.1 < 0 := by
    intro u s
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    simp only [hg₁, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      Prod.snd_sub, Prod.fst_sub]
    have hm : max (β 0).2.1 (β s).2.1 < 0 := max_lt (hβy 0) (hβy s)
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (β 0).2.1 (β s).2.1) h0,
      mul_le_mul_of_nonneg_left (le_max_right (β 0).2.1 (β s).2.1) (sub_nonneg.2 h1)]
  have hn : dot3 ((0, -1, 0) : ℝ × ℝ × ℝ) (0, -1, 0) = 1 := by simp [dot3]
  have hpos : ∀ u s, ∀ e ∈ Icc (0:ℝ) 1,
      0 < Real.sqrt (dot3 (g₁ u s - α e) (g₁ u s - α e)) + dot3 (0, -1, 0) (g₁ u s - α e) := by
    intro u s e he
    apply sqrt_add_dot3_pos_of_dot3_pos
    simp only [dot3, zero_mul, zero_add, add_zero, Prod.snd_sub, Prod.fst_sub, neg_mul, one_mul]
    linarith [hy u s, hαy e he]
  have key := arcLinking_eq_of_family hT (g₁ := g₁) (g₂ := fun _ => α) h₁ h₂
    (fun u s => by simp only [hg₁, hp s])
    (fun u s v hv heq => by
      have h2 : (g₁ u s).2.1 = (α v).2.1 := by rw [heq]
      linarith [hy u s, hαy v hv])
    hn hn (fun u s => hpos u s 0 (by simp)) (fun u s => hpos u s 1 (by simp)) 0 1
  have e0 : g₁ 0 = β := by
    funext s
    simp [hg₁, Real.smoothTransition.zero]
  have e1 : g₁ 1 = fun _ => β 0 := by
    funext s
    simp [hg₁, Real.smoothTransition.one]
  rw [e0, e1, arcLinking_const] at key
  exact key

/-- **A plane arc does not link its push-off towards the viewer.** For an arc in the plane
`y = 0` and the constant field `(0, -1, 0)`, the linking integral of the arc with its push-off
vanishes. -/
theorem pushLinking_eq_zero_of_planar {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 1 c)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, (c t).2.1 = 0) {ε : ℝ} (hε : 0 < ε) :
    pushLinking c (fun _ => (0, -1, 0)) ε = 0 := by
  unfold pushLinking
  refine arcLinking_eq_zero_of_snd_neg one_pos (contDiff_closeUp (-3) (hc.add contDiff_const))
    hc (closeUp_periodic _ _) (fun s => ?_) (fun v hv => (hy v hv).ge)
  rw [closeUp_snd_fst]
  have h0 := (closeOffset_mem_Icc s).1
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
    hy _ (closeParam_mem_Icc s)]
  nlinarith

/-- **Integrality of the linking integral of an arc with its push-off.** When the closed-up
push-off is clear of the arc, the linking integral is an integer multiple of `4π`. -/
theorem exists_int_pushLinking {c v : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 1 c)
    (hv : ContDiff ℝ 1 v) {ε : ℝ} (h : PushClear c v ε) :
    ∃ k : ℤ, pushLinking c v ε = 4 * Real.pi * k := by
  have hn : dot3 ((0, -1, 0) : ℝ × ℝ × ℝ) (0, -1, 0) = 1 := by simp [dot3]
  have hβ : ContDiff ℝ 1 (closeUp (-3) fun t => c t + ε • v t) :=
    contDiff_closeUp (-3) (hc.add (hv.const_smul ε))
  exact exists_int_arcLinking (β := closeUp (-3) fun t => c t + ε • v t) (α := c) hβ hc
    one_pos (closeUp_periodic _ _) (fun s t ht => (h s).1 t ht) hn hn
    (fun s => sqrt_add_dot3_pos_of_forall_ne fun l hl => by
      simpa using (h s).2 0 (Or.inl rfl) l hl)
    (fun s => sqrt_add_dot3_pos_of_forall_ne fun l hl => by
      simpa using (h s).2 1 (Or.inr rfl) l hl)

end GaussLinking

/-
One move when a vertex of a sliding polygon crosses a distant edge.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.EventFamily
import Canon.Lemmas.LowDimensionalTopology.Moves.CornerLine
import Canon.Lemmas.LowDimensionalTopology.Moves.EventDerivatives
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# A vertex crossing an edge

When a projected vertex of a slide passes through the interior of a projected edge that is not
next to it, the rounded polygons form a family of curves which is in general position except,
possibly, at one time: that at which the rounded corner touches the edge.  This is a nondegenerate
tangency, so the diagrams before and after differ by one move at most.

## Main results

* `LowDimensionalTopology.Tower.exists_joinedWithin_of_pokeEvent`.
-/

open Set Diagram Filter Topology
open Reidemeister hiding IsEmbedded
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- A slide is an affine family of configurations. -/
private theorem slideAt_eq_add {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (v : ι → E) (a : ι) (p : E) (τ : ℝ) :
    slideAt v a p τ = v + τ • (Pi.single a (p - v a) : ι → E) := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp [slideAt_self]
    module
  · simp [slideAt_of_ne v hb, hb]

/-- Periodic curves and their velocities agree at one point of a circle. -/
private theorem eq_of_sameParam {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {p : κ → ℝ → E} (hp : ∀ i, Function.Periodic (p i) T) {i j : κ} {x y : ℝ}
    (h : Reidemeister.SameParam T i j x y) : p i x = p j y ∧ deriv (p i) x = deriv (p j) y := by
  obtain ⟨rfl, n, hn⟩ := h
  rw [show y = x - n * T by linarith, (hp i).sub_int_mul_eq,
    (Reidemeister.periodic_deriv (hp i)).sub_int_mul_eq]
  exact ⟨rfl, rfl⟩

/-- A continuous function keeps its sign near a time at which it is not zero. -/
private theorem eventually_mul_pos {f : ℝ → ℝ} {τ₀ : ℝ} (hf : Continuous f) (h : f τ₀ ≠ 0) :
    ∀ᶠ τ in 𝓝 τ₀, 0 < f τ * f τ₀ :=
  (hf.mul continuous_const).continuousAt.eventually_const_lt (mul_self_pos.2 h)

/-- The side of a rounded corner against an edge, its slope and its curvature, in the sides of
the three vertices. -/
private theorem corner_data [NeZero m] {w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {u h : Fin k × ZMod m} {ε S U V : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hS : lineSide shadowL (cyclicNext (Fin k) m) w h (cyclicNext (Fin k) m u) = S)
    (hU : lineSide shadowL (cyclicNext (Fin k) m) w h u = U)
    (hV : lineSide shadowL (cyclicNext (Fin k) m) w h
      (cyclicNext (Fin k) m (cyclicNext (Fin k) m u)) = V)
    {X Y : ℝ} (hX : |X - (((cyclicNext (Fin k) m u).2.val : ℤ) : ℝ)| < 3 / 4)
    (hY : Y - ((h.2.val : ℤ) : ℝ) ∈ Ioo ε (1 - ε)) :
    let x := X - (((cyclicNext (Fin k) m u).2.val : ℤ) : ℝ)
    let P := roundedCurve ε fun b => shadowL (w b)
    let hd := pdir shadowL (cyclicNext (Fin k) m) w h
    planeDet hd (P u.1 X - P h.1 Y) =
        S + x * (S - U) + cornerRamp ε x * (V - S - (S - U)) ∧
      P h.1 Y = shadowL (w h) + (Y - ((h.2.val : ℤ) : ℝ)) • hd ∧
      deriv (P h.1) Y = hd ∧ deriv (deriv (P h.1)) Y = 0 ∧
      planeDet (deriv (P u.1) X) hd = -(S - U + cornerSlope ε x * (V - S - (S - U))) ∧
      planeDet (deriv (deriv (P u.1)) X) hd =
        -(deriv (cornerSlope ε) x * (V - S - (S - U))) := by
  intro x P hd
  have eW : ((u.1, (((cyclicNext (Fin k) m u).2.val : ℤ) : ZMod m)) : Fin k × ZMod m) =
      cyclicNext (Fin k) m u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
  have eWs := congrArg Prod.snd eW
  simp only at eWs
  have eU : ((u.1, (((cyclicNext (Fin k) m u).2.val - 1 : ℤ) : ZMod m)) : Fin k × ZMod m) = u := by
    rw [Int.cast_sub, Int.cast_one, eWs]
    simp [cyclicNext]
  have eV : ((u.1, (((cyclicNext (Fin k) m u).2.val + 1 : ℤ) : ZMod m)) : Fin k × ZMod m) =
      cyclicNext (Fin k) m (cyclicNext (Fin k) m u) := by
    rw [Int.cast_add, Int.cast_one, eWs]; rfl
  have eh : ((h.1, ((h.2.val : ℤ) : ZMod m)) : Fin k × ZMod m) = h := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h₁ := planeDet_roundedCurve_sub shadowL w (i := u.1) (j := h.1) hε hε4 hX
    (Ioo_subset_Icc_self hY)
  have h₀ := roundedCurve_edge shadowL w (j := h.1) hε (Ioo_subset_Icc_self hY)
  have h₂ := deriv_roundedCurve_edge shadowL w (j := h.1) hε hε4 hY
  rw [eh, eW, eU, eV, hS, hU, hV] at h₁
  rw [eh] at h₀ h₂
  exact ⟨h₁, h₀, h₂.1, h₂.2, planeDet_deriv_roundedCurve shadowL w (i := u.1) hε hε4 hX h
    (by rw [eW, eU, hS, hU]) (by rw [eW, eV, hS, hV])⟩

/-- **A tangency in an affine family of curves** of period `m`, run through by a time change and
in `2π`. -/
private theorem isTangencyTime_of_affine [NeZero m] {P : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {Q R : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} (hP : ∀ τ i x, P τ i x = Q i x + τ • R i x)
    (hQ : ∀ i, ContDiff ℝ ∞ (Q i)) (hR : ∀ i, ContDiff ℝ ∞ (R i)) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {e : ℝ} (hσ' : deriv σ e ≠ 0) {i₀ j₀ : Fin k} {X Y : ℝ}
    (hne : ¬ Reidemeister.SameParam (m : ℝ) i₀ j₀ X Y) (hmeet : P (σ e) i₀ X = P (σ e) j₀ Y)
    (hdet : planeDet (deriv (P (σ e) i₀) X) (deriv (P (σ e) j₀) Y) = 0)
    (hY₂ : deriv (deriv (P (σ e) j₀)) Y = 0)
    (hX₂ : planeDet (deriv (deriv (P (σ e) i₀)) X) (deriv (P (σ e) j₀) Y) ≠ 0)
    (hspeed : planeDet (deriv (P (σ e) j₀) Y) (R i₀ X - R j₀ Y) ≠ 0)
    (himm : ∀ i x, deriv (P (σ e) i) x ≠ 0)
    (honly : ∀ i j x y, P (σ e) i x = P (σ e) j y → ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      planeDet (deriv (P (σ e) i) x) (deriv (P (σ e) j) y) = 0 →
      Reidemeister.SameParam (m : ℝ) i i₀ x X ∧ Reidemeister.SameParam (m : ℝ) j j₀ y Y ∨
        Reidemeister.SameParam (m : ℝ) j i₀ y X ∧ Reidemeister.SameParam (m : ℝ) i j₀ x Y)
    (htri : ∀ i j l x y z, P (σ e) i x = P (σ e) j y → P (σ e) j y = P (σ e) l z →
      Reidemeister.SameParam (m : ℝ) i j x y ∨ Reidemeister.SameParam (m : ℝ) j l y z ∨
        Reidemeister.SameParam (m : ℝ) i l x z) :
    IsTangencyTime (fun u i x => P (σ u) i (x * (m / (2 * Real.pi)))) e i₀ j₀
      (X / (m / (2 * Real.pi))) (Y / (m / (2 * Real.pi))) := by
  set r := (m : ℝ) / (2 * Real.pi)
  have hr : r ≠ 0 := rate_pos.ne'
  have hX : X / r * r = X := div_mul_cancel₀ _ hr
  have hY : Y / r * r = Y := div_mul_cancel₀ _ hr
  have hsm : ∀ τ i, ContDiff ℝ ∞ (P τ i) := fun τ i => by
    rw [show P τ i = fun x => Q i x + τ • R i x from funext (hP τ i)]
    exact (hQ i).add ((hR i).const_smul τ)
  have hder : ∀ τ i x, deriv (fun x => P τ i (x * r)) x = r • deriv (P τ i) (x * r) :=
    fun τ i x => deriv_comp_rate r x ((hsm τ i).differentiable (by simp) _)
  have hder2 : ∀ τ i x, deriv (deriv fun x => P τ i (x * r)) x =
      r ^ 2 • deriv (deriv (P τ i)) (x * r) := fun τ i x => by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_comp_rate (hsm τ i) 2 r x
  have hjoint : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P (σ q.1) i (q.2 * r) := fun i => by
    simp only [hP]
    exact ((hQ i).comp (contDiff_snd.mul contDiff_const)).add
      ((hσ.comp contDiff_fst).smul ((hR i).comp (contDiff_snd.mul contDiff_const)))
  have hmove : ∀ i x, deriv (fun u => P (σ u) i x) e = deriv σ e • R i x := fun i x => by
    simp only [hP]
    exact ((((hσ.differentiable (by simp)) e).hasDerivAt.smul_const _).const_add _).deriv
  constructor
  · exact fun hsp => hne (by
      simpa [r, hX, hY] using (sameParam_rate_iff (m := m) _ _ _ _).2 hsp)
  · simpa only [hX, hY] using hmeet
  · rw [hder, hder, hX, hY, planeDet_smul_left, planeDet_smul_right, hdet, mul_zero, mul_zero]
  · refine Moves.injective_fderiv_tangency (a := fun u x => P (σ u) _ (x * r))
      (b := fun u x => P (σ u) _ (x * r)) (hjoint _) (hjoint _) ?_ ?_ ?_ ?_ ?_
    · rw [hder, hder, hX, hY, planeDet_smul_left, planeDet_smul_right, hdet, mul_zero, mul_zero]
    · rw [hder, hY]
      exact smul_ne_zero hr (himm _ _)
    · rw [hder2, hY, hY₂, smul_zero]
    · rw [hder2, hder, hX, hY, planeDet_smul_left, planeDet_smul_right]
      exact mul_ne_zero (pow_ne_zero 2 hr) (mul_ne_zero hr hX₂)
    · rw [hder, hY, hX, hmove, hmove, ← smul_sub, planeDet_smul_left, planeDet_smul_right]
      exact mul_ne_zero hr (mul_ne_zero hσ' hspeed)
  · exact fun i x => by rw [hder]; exact smul_ne_zero hr (himm _ _)
  · intro i j x y hxy hne' hd0
    rw [hder, hder, planeDet_smul_left, planeDet_smul_right] at hd0
    have back : ∀ {i i' : Fin k} {x z : ℝ}, Reidemeister.SameParam (m : ℝ) i i' (x * r) z →
        Diagram.SameParam i' i (z / r) x := fun hs => (sameParam_rate_iff (m := m) _ _ _ _).1
      (by rw [div_mul_cancel₀ _ hr]; exact hs.symm)
    exact (honly i j (x * r) (y * r) hxy (fun hsp => hne' ((sameParam_rate_iff i j x y).1 hsp))
      (by simpa [hr] using hd0)).imp (fun h' => ⟨back h'.1, back h'.2⟩)
        fun h' => ⟨back h'.2, back h'.1⟩
  · intro i j l x y z e₁ e₂
    exact (htri i j l _ _ _ e₁ e₂).imp (sameParam_rate_iff _ _ _ _).1
      (Or.imp (sameParam_rate_iff _ _ _ _).1 (sameParam_rate_iff _ _ _ _).1)

/-- If `z ↦ z det(p + z q, D)` is linear, its slope is `det(p, D)`. -/
private theorem planeDet_eq_of_forall_mul {p q D : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (h : ∀ z : ℝ, z * planeDet (p + z • q) D = z * c) : planeDet p D = c := by
  have h₁ := h 1
  have h₂ := h (-1)
  rw [planeDet_add_left, planeDet_smul_left] at h₁ h₂
  linarith

/-- The speed of a critical point of the side is not zero. -/
private theorem speed_ne_zero {ε S₁ a₁ b₁ x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (-ε) ε)
    (hfast : ε * (|a₁| + |b₁ - a₁|) < |S₁|) :
    S₁ + x * a₁ + cornerRamp ε x * (b₁ - a₁) ≠ 0 := by
  intro e0
  have hr₁ : |cornerRamp ε x| ≤ ε := by
    obtain ⟨l, u⟩ := cornerRamp_mem hε (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
    rwa [abs_of_nonneg l]
  refine hfast.not_ge ?_
  rw [show S₁ = -(x * a₁ + cornerRamp ε x * (b₁ - a₁)) by linarith, abs_neg, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right hr₁ (abs_nonneg _)

/-- **A vertex passing a distant edge costs one move at most.** -/
theorem exists_joinedWithin_of_pokeEvent [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {a : Fin k × ZMod m}
    {p : EuclideanSpace ℝ (Fin 3)} {τ₀ : ℝ} {u h : Fin k × ZMod m}
    (hev : IsVertexEvent shadowL (cyclicNext (Fin k) m) (slideAt v a p τ₀) u h)
    (hin : cyclicNext (Fin k) m h ≠ u) (hout : h ≠ cyclicNext (Fin k) m (cyclicNext (Fin k) m u))
    (hfree : ∃ᶠ τ in 𝓝 τ₀, ¬ VertexOnEdge (cyclicNext (Fin k) m)
      (fun x => shadowL (slideAt v a p τ x)) (cyclicNext (Fin k) m u) h) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ → ∀ D D' : PlaneDiagram k,
      IsRoundingOf D (slideAt v a p s) → IsRoundingOf D' (slideAt v a p t) →
        JoinedWithin 1 D D' := by
  classical
  set next := cyclicNext (Fin k) m
  have hnext : Function.Injective next := cyclicNext_injective _ m
  obtain ⟨s₀, hs₀, hm⟩ := hev.exists_param hnext
  set w : ℝ → Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) := fun τ => slideAt v a p τ
  set d : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) := Pi.single a (p - v a)
  have hw : ∀ τ, w τ = v + τ • d := fun τ => slideAt_eq_add v a p τ
  have hv₀ : ∀ b, ContinuousAt (fun τ => w τ b) τ₀ := fun b =>
    (continuous_slideAt v a p b).continuousAt
  -- the sides of the three vertices against the line of the edge
  obtain ⟨S₀, S₁, hS⟩ := exists_lineSide_slideAt_eq (π := shadowL) (next := next) v a p h (next u)
  obtain ⟨U₀, U₁, hU⟩ := exists_lineSide_slideAt_eq (π := shadowL) (next := next) v a p h u
  obtain ⟨V₀, V₁, hV⟩ :=
    exists_lineSide_slideAt_eq (π := shadowL) (next := next) v a p h (next (next u))
  have hzero : S₀ + S₁ * τ₀ = 0 := by rw [← hS]; exact (lineSide_of_end _ hm).1
  have hS₁ : S₁ ≠ 0 := by
    intro e
    refine hfree ?_
    filter_upwards [eventually_mem_segment_of_lineSide_eq_zero hv₀ hs₀ hm (hev.pdir_ne_zero h)]
      with τ hτ
    refine not_not.2 ⟨hev.inc.1, hev.inc.2.1, hτ ?_⟩
    rw [hS, e]
    rw [e] at hzero
    linarith
  set a₀ := S₀ - U₀
  set a₁ := S₁ - U₁
  set b₀ := V₀ - S₀
  set b₁ := V₁ - S₁
  have hU₀ := hev.lineSide_ne_zero_in hnext hin
  have hV₀ := hev.lineSide_ne_zero_out hnext hout
  rw [hU] at hU₀
  rw [hV] at hV₀
  have ha₀ : a₀ + τ₀ * a₁ ≠ 0 := fun e => hU₀ (by simp only [a₀, a₁] at e; linarith)
  have hb₀ : b₀ + τ₀ * b₁ ≠ 0 := fun e => hV₀ (by simp only [b₀, b₁] at e; linarith)
  -- how near the polygons the curves have to be
  set ρ := min (1 / 8) (min (s₀ / 2) ((1 - s₀) / 2))
  have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
  have hρ8 : ρ ≤ 1 / 8 := min_le_left _ _
  have hρs : ρ ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρs' : ρ ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η₁, hη₁, hdouble⟩ :=
    exists_double_near_vertexEvent shadowL (w τ₀) hev hin hout hs₀ hm hρ
  obtain ⟨η₂, hη₂, htriple⟩ := exists_triple_cases shadowL (w τ₀) (fun _ => False)
    (fun b _ => noFold_of_vertexEvent hev hin hout b) hρ
  obtain ⟨η₃, hη₃, hderiv⟩ := exists_deriv_cases shadowL (w τ₀) (fun _ => False)
    (fun b _ => noFold_of_vertexEvent hev hin hout b)
  obtain ⟨η₄, hη₄, hlink⟩ := exists_link_of_isNearPolygon hev.emb
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := exists_isNearPolygon_roundedCurve
    (fun b => shadowL (w τ₀ b)) (lt_min hη₁ (lt_min hη₂ hη₃))
  obtain ⟨δ₂, hδ₂, hnear₂⟩ := exists_isNearPolygon_roundedCurve (w τ₀) hη₄
  -- how near the event time the times have to be
  have ev : ∀ᶠ τ in 𝓝 τ₀, (∀ b, ‖shadowL (w τ b) - shadowL (w τ₀ b)‖ < δ₁) ∧
      (∀ b, ‖w τ b - w τ₀ b‖ < δ₂) ∧ 0 < (a₀ + τ * a₁) * (a₀ + τ₀ * a₁) ∧
      0 < (b₀ + τ * b₁) * (b₀ + τ₀ * b₁) := by
    refine Eventually.and (eventually_all.2 fun b => ?_) (Eventually.and
      (eventually_all.2 fun b => ?_) (Eventually.and
      (eventually_mul_pos (f := fun τ => a₀ + τ * a₁) (by fun_prop) ha₀)
      (eventually_mul_pos (f := fun τ => b₀ + τ * b₁) (by fun_prop) hb₀)))
    · simpa only [dist_eq_norm, Function.comp_apply] using
        Metric.tendsto_nhds.1 (shadowL.continuous.continuousAt.comp (hv₀ b)).tendsto δ₁ hδ₁
    · simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hv₀ b).tendsto δ₂ hδ₂
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨δ, hδ, fun s t hs hsτ hτt ht D D' hD hD' => ?_⟩
  obtain ⟨εs, hεs, hrs⟩ := hD
  obtain ⟨εt, hεt, hrt⟩ := hD'
  -- the rounding
  have hA : 0 < |a₁| + |b₁ - a₁| + 1 := by positivity
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (lt_min hεs hεt) (lt_min (lt_min hδ₁ hδ₂)
    (lt_min hρ (div_pos (abs_pos.2 hS₁) hA))))
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hεs', hεt'⟩, ⟨hε₁, hε₂⟩, hερ, hεS⟩ := hlt
  have hε4 : ε ≤ 1 / 4 := by linarith
  have hfast : ε * (|a₁| + |b₁ - a₁|) < |S₁| := by
    rw [lt_div_iff₀ hA] at hεS
    nlinarith
  obtain ⟨L, E, hL, hE, hDE⟩ := hrs ε ⟨hε, hεs'⟩
  obtain ⟨L', E', hL', hE', hDE'⟩ := hrt ε ⟨hε, hεt'⟩
  -- the family and its shadow
  set c : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => roundedCurve ε (w τ)
  set P : ℝ → Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun τ => roundedCurve ε fun b => shadowL (w τ b)
  have hcP : ∀ τ i x, shadowL (c τ i x) = P τ i x := fun τ i x => roundedCurve_map shadowL ε _ i x
  set Q := roundedCurve ε fun b => shadowL (v b)
  set R := roundedCurve ε fun b => shadowL (d b)
  have hP : ∀ τ i x, P τ i x = Q i x + τ • R i x := fun τ i x => by
    rw [← roundedCurve_smul, ← roundedCurve_add]
    refine congrArg (fun f => roundedCurve ε f i x) (funext fun b => ?_)
    simp [hw]
  have hcsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2 := fun i => by
    simp only [c, hw, roundedCurve_add, roundedCurve_smul]
    exact ((contDiff_roundedCurve hε hε4 v i).comp contDiff_snd).add
      (contDiff_fst.smul ((contDiff_roundedCurve hε hε4 d i).comp contDiff_snd))
  have hPsm : ∀ τ i, ContDiff ℝ ∞ (P τ i) := fun τ i => contDiff_roundedCurve hε hε4 _ i
  have hPd : ∀ τ i x, DifferentiableAt ℝ (P τ i) x := fun τ i x =>
    ((hPsm τ i).differentiable (by simp)) x
  have hPper : ∀ τ i, Function.Periodic (P τ i) (m : ℝ) := fun τ => periodic_roundedCurve ε _
  have good : ∀ τ ∈ Icc s t, IsNearPolygon η₁ (fun b => shadowL (w τ₀ b)) (P τ) ∧
      IsNearPolygon η₂ (fun b => shadowL (w τ₀ b)) (P τ) ∧
      IsNearPolygon η₃ (fun b => shadowL (w τ₀ b)) (P τ) ∧ IsNearPolygon η₄ (w τ₀) (c τ) ∧
      0 < (a₀ + τ * a₁) * (a₀ + τ₀ * a₁) ∧ 0 < (b₀ + τ * b₁) * (b₀ + τ₀ * b₁) := by
    intro τ hτ
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hclose (y := τ)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])
    have hn := hnear₁ ε ⟨hε, hε₁⟩ _ h₁
    exact ⟨hn.mono (min_le_left _ _), hn.mono ((min_le_right _ _).trans (min_le_left _ _)),
      hn.mono ((min_le_right _ _).trans (min_le_right _ _)), hnear₂ ε ⟨hε, hε₂⟩ _ h₂, h₃, h₄⟩
  -- the vertex and the edge as parameters
  set KW : ℤ := ((next u).2.val : ℤ)
  set Kh : ℤ := (h.2.val : ℤ)
  set W : ℝ → ℝ → Prop := fun X Y => |X - KW| < ρ ∧ |Y - (Kh + s₀)| < ρ
  have win : ∀ {X Y : ℝ}, W X Y → |X - KW| < 3 / 4 ∧ Y - Kh ∈ Ioo ε (1 - ε) := fun {X Y} hXY => by
    obtain ⟨hX, hY⟩ := hXY
    rw [abs_lt] at hY
    exact ⟨by linarith, by linarith, by linarith⟩
  -- the side of the corner against the edge, its slope and its curvature
  set g : ℝ → ℝ → ℝ := fun τ x => S₀ + τ * S₁ + x * (a₀ + τ * a₁) +
    cornerRamp ε x * (b₀ + τ * b₁ - (a₀ + τ * a₁))
  have hside : ∀ τ {X Y}, W X Y →
      planeDet (pdir shadowL next (w τ) h) (P τ u.1 X - P τ h.1 Y) = g τ (X - KW) ∧
      P τ h.1 Y = shadowL (w τ h) + (Y - Kh) • pdir shadowL next (w τ) h ∧
      deriv (P τ h.1) Y = pdir shadowL next (w τ) h ∧ deriv (deriv (P τ h.1)) Y = 0 ∧
      planeDet (deriv (P τ u.1) X) (pdir shadowL next (w τ) h) =
        -(a₀ + τ * a₁ + cornerSlope ε (X - KW) * (b₀ + τ * b₁ - (a₀ + τ * a₁))) ∧
      planeDet (deriv (deriv (P τ u.1)) X) (pdir shadowL next (w τ) h) =
        -(deriv (cornerSlope ε) (X - KW) * (b₀ + τ * b₁ - (a₀ + τ * a₁))) := by
    intro τ X Y hXY
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      corner_data hε hε4 (hS τ) (hU τ) (hV τ) (win hXY).1 (win hXY).2
    refine ⟨h₁.trans ?_, h₂, h₃, h₄, h₅.trans ?_, h₆.trans ?_⟩ <;>
      simp only [g, a₀, a₁, b₀, b₁, KW] <;> ring
  -- a contact of the corner with the edge
  set Touch : ℝ → ℝ → ℝ → Prop := fun τ X Y => W X Y ∧ P τ u.1 X = P τ h.1 Y ∧
    planeDet (deriv (P τ u.1) X) (deriv (P τ h.1) Y) = 0
  have touch : ∀ {τ X Y}, Touch τ X Y → g τ (X - KW) = 0 ∧
      a₀ + τ * a₁ + cornerSlope ε (X - KW) * (b₀ + τ * b₁ - (a₀ + τ * a₁)) = 0 := by
    rintro τ X Y ⟨hXY, e, he⟩
    obtain ⟨h₁, -, h₂, -, h₃, -⟩ := hside τ hXY
    rw [e, sub_self, planeDet_zero_right] at h₁
    rw [h₂, h₃, neg_eq_zero] at he
    exact ⟨h₁.symm, he⟩
  have hdne : ∀ τ ∈ Icc s t, pdir shadowL next (w τ) h ≠ 0 := fun τ hτ e => by
    refine left_ne_zero_of_mul (good τ hτ).2.2.2.2.1.ne' ?_
    have h₁ := hS τ
    have h₂ := hU τ
    simp only [lineSide, show pdir shadowL next (slideAt v a p τ) h = 0 from e,
      planeDet_zero_left] at h₁ h₂
    simp only [a₀, a₁]
    linarith
  -- there is at most one contact
  have uniq : ∀ {τ τ' X X' Y Y'}, τ ∈ Icc s t → τ' ∈ Icc s t → Touch τ X Y → Touch τ' X' Y' →
      τ = τ' ∧ X = X' ∧ Y = Y' := by
    intro τ τ' X X' Y Y' hτ hτ' h₁ h₂
    obtain ⟨-, -, -, -, p₁, q₁⟩ := good τ hτ
    obtain ⟨-, -, -, -, p₂, q₂⟩ := good τ' hτ'
    have hsign : 0 < (a₀ + τ * a₁) * (a₀ + τ' * a₁) := by
      have := mul_pos p₁ p₂
      rw [show (a₀ + τ * a₁) * (a₀ + τ₀ * a₁) * ((a₀ + τ' * a₁) * (a₀ + τ₀ * a₁)) =
        (a₀ + τ * a₁) * (a₀ + τ' * a₁) * ((a₀ + τ₀ * a₁) * (a₀ + τ₀ * a₁)) by ring] at this
      exact pos_of_mul_pos_left this (mul_self_nonneg _)
    obtain ⟨hτeq, hX⟩ := eq_of_cornerSide_touch hε hfast (left_ne_zero_of_mul p₁.ne')
      (left_ne_zero_of_mul p₂.ne') (left_ne_zero_of_mul q₁.ne') (left_ne_zero_of_mul q₂.ne')
      hsign (touch h₁).1 (touch h₂).1 (touch h₁).2 (touch h₂).2
    subst hτeq
    have hX' : X = X' := by linarith
    subst hX'
    refine ⟨rfl, rfl, ?_⟩
    have e₁ := (hside τ h₁.1).2.1
    have e₂ := (hside τ h₂.1).2.1
    have e := e₁.symm.trans ((h₁.2.1.symm.trans h₂.2.1).trans e₂)
    have := smul_left_injective ℝ (hdne τ hτ) (add_left_cancel e)
    linarith
  -- every nontransversal double point is a contact
  have loc : ∀ τ ∈ Icc s t, ∀ i j x y, P τ i x = P τ j y →
      ¬ Reidemeister.SameParam (m : ℝ) i j x y →
      planeDet (deriv (P τ i) x) (deriv (P τ j) y) = 0 → ∃ X Y, Touch τ X Y ∧
        (Reidemeister.SameParam (m : ℝ) i u.1 x X ∧ Reidemeister.SameParam (m : ℝ) j h.1 y Y ∨
          Reidemeister.SameParam (m : ℝ) j u.1 y X ∧ Reidemeister.SameParam (m : ℝ) i h.1 x Y) := by
    intro τ hτ i j x y e hne he
    obtain ⟨X, Y, hX, hY, hor⟩ :=
      (hdouble _ (good τ hτ).1 i j x y e hne).resolve_left (not_not.2 he)
    refine ⟨X, Y, ⟨⟨hX, hY⟩, ?_⟩, hor⟩
    rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      obtain ⟨e₁, d₁⟩ := eq_of_sameParam (hPper τ) h₁ <;>
      obtain ⟨e₂, d₂⟩ := eq_of_sameParam (hPper τ) h₂
    · exact ⟨by rw [← e₁, ← e₂, e], by rw [← d₁, ← d₂, he]⟩
    · exact ⟨by rw [← e₁, ← e₂, e], by rw [← d₁, ← d₂, Reidemeister.planeDet_swap, he, neg_zero]⟩
  have apart : ∀ {X Y}, W X Y → ¬ Reidemeister.SameParam (m : ℝ) u.1 h.1 X Y := by
    rintro X Y ⟨hX, hY⟩ ⟨-, l, hl⟩
    rw [abs_lt] at hX hY
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = KW - Kh - l * m :=
      ⟨KW - Kh - l * m, by push_cast; ring⟩
    have h₁ : ((0 : ℤ) : ℝ) < n := by push_cast; linarith
    have h₂ : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h₁ h₂
    omega
  have noTriple : ∀ τ ∈ Icc s t, ∀ i j l x y z, P τ i x = P τ j y → P τ j y = P τ l z →
      Reidemeister.SameParam (m : ℝ) i j x y ∨ Reidemeister.SameParam (m : ℝ) j l y z ∨
        Reidemeister.SameParam (m : ℝ) i l x z := by
    intro τ hτ i j l x y z e₁ e₂
    by_contra hn
    simp only [not_or] at hn
    rcases htriple _ (good τ hτ).2.1 i j l x y z e₁ e₂ hn.1 hn.2.1 hn.2.2 with
      ⟨x', y', z', -, -, -, f₁, f₂, g₁, g₂, g₃⟩ | ⟨-, -, ⟨-, f, -⟩ | ⟨-, f, -⟩ | ⟨-, f, -⟩⟩
    · exact no_triple_of_vertexEvent hev hin hout hm f₁ f₂ g₁ g₂ g₃
    all_goals exact f
  have immersed : ∀ τ ∈ Icc s t, ∀ i x, deriv (P τ i) x ≠ 0 := fun τ hτ i x =>
    (hderiv _ (good τ hτ).2.2.1 i x).resolve_right id
  -- the time of contact
  set T : Set ℝ := {τ | τ ∈ Icc s t ∧ ∃ X Y, Touch τ X Y}
  have hsub : T.Subsingleton := fun τ hτ τ' hτ' => by
    obtain ⟨hτi, X, Y, h₁⟩ := hτ
    obtain ⟨hτi', X', Y', h₂⟩ := hτ'
    exact (uniq hτi hτi' h₁ h₂).1
  set r := (m : ℝ) / (2 * Real.pi)
  have hr : r ≠ 0 := rate_pos.ne'
  have nouch : ∀ τ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (E : PlaneDiagram k), (∀ i x, L i x = c τ i (x * r)) → E.IsProjectionOf L → τ ∉ T := by
    rintro τ L E hL hE ⟨-, X, Y, hXY, e, he⟩
    have hfun : ∀ i, E.toFun i = fun x => P τ i (x * r) := fun i => funext fun x => by
      rw [show E.toFun i x = E i x from rfl, hE.1, hL, ← shadowL_eq_vertProj, hcP]
    have h₁ := E.transversal' u.1 h.1 (X / r) (Y / r)
      (by simp only [hfun, div_mul_cancel₀ _ hr]; exact e)
      (fun hsp => apart hXY (by
        simpa [r, div_mul_cancel₀ _ hr] using (sameParam_rate_iff (m := m) _ _ _ _).2 hsp))
    refine planeDet_ne_zero_of_linearIndependent h₁ ?_
    rw [hfun, hfun, deriv_comp_rate _ _ (hPd _ _ _), deriv_comp_rate _ _ (hPd _ _ _),
      div_mul_cancel₀ _ hr, div_mul_cancel₀ _ hr, planeDet_smul_left, planeDet_smul_right, he,
      mul_zero, mul_zero]
  have key := joinedWithin_of_curves c (hsτ.trans hτt) hcsm
    (fun τ hτ => hlink _ (good τ hτ).2.2.2.1 fun i => contDiff_roundedCurve hε hε4 _ i)
    hsub.finite (nouch s L E hL hE) (nouch t L' E' hL' hE')
    (fun τ hτ hτT => by
      simp only [hcP]
      exact isGeneric_comp_rate ⟨Nat.cast_pos.2 (NeZero.pos m), fun i => (hPsm τ i).of_le (by simp),
        hPper τ, immersed τ hτ, fun i j x y hxy he => by
          obtain ⟨X, Y, hXY, -⟩ := loc τ hτ i j x y hxy.1 hxy.2 he
          exact hτT ⟨hτ, X, Y, hXY⟩,
        noTriple τ hτ⟩)
    ?_ hL hL' hE hE'
  · exact ((joinedWithin_of_planeIsotopic hDE 0).trans
      (key.trans (joinedWithin_of_planeIsotopic hDE'.symm 0))).mono
      (by simpa using Finset.card_le_one.2 fun x hx y hy =>
        hsub (hsub.finite.mem_toFinset.1 hx) (hsub.finite.mem_toFinset.1 hy))
  intro σ hσ e hσ' _ hσT
  obtain ⟨hσI, X, Y, hXY, hmeet, hdet⟩ := hσT
  obtain ⟨hg₀, hg₁⟩ := touch (τ := σ e) ⟨hXY, hmeet, hdet⟩
  obtain ⟨-, -, -, -, pa, pb⟩ := good (σ e) hσI
  obtain ⟨hcrit, -, hcurv⟩ := cornerSide_critical hε (left_ne_zero_of_mul pa.ne')
    (left_ne_zero_of_mul pb.ne') hg₁
  obtain ⟨-, -, hYd, hYdd, -, hXdd⟩ := hside (σ e) hXY
  -- the speed with which the corner passes through the edge
  have hspeed : planeDet (pdir shadowL next (w (σ e)) h) (R u.1 X - R h.1 Y) =
      S₁ + (X - KW) * a₁ + cornerRamp ε (X - KW) * (b₁ - a₁) := by
    refine planeDet_eq_of_forall_mul (q := pdir shadowL next d h) fun z => ?_
    have h₁ := (hside (σ e + z) hXY).1
    have hpd : pdir shadowL next (w (σ e + z)) h =
        pdir shadowL next (w (σ e)) h + z • pdir shadowL next d h := by
      simp only [pdir, hw, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
      module
    have hdiff : P (σ e + z) u.1 X - P (σ e + z) h.1 Y = z • (R u.1 X - R h.1 Y) := by
      rw [hP, hP] at hmeet
      rw [hP, hP]
      linear_combination (norm := module) hmeet
    rw [hpd, hdiff, planeDet_smul_right] at h₁
    rw [h₁]
    simp only [g] at hg₀ ⊢
    linear_combination hg₀
  refine ⟨_, Or.inr (Or.inl ⟨u.1, h.1, X / r, Y / r, ?_, rfl⟩)⟩
  simp only [hcP]
  refine isTangencyTime_of_affine hP (fun i => contDiff_roundedCurve hε hε4 _ i)
    (fun i => contDiff_roundedCurve hε hε4 _ i) hσ hσ' (apart hXY) hmeet hdet hYdd ?_ ?_
    (immersed _ hσI) (fun i j x y hxy hne hd0 => ?_) (noTriple _ hσI)
  · rw [hYd, hXdd]
    exact neg_ne_zero.2 hcurv
  · rw [hYd, hspeed]
    exact speed_ne_zero hε hcrit hfast
  · obtain ⟨X', Y', hXY', hor⟩ := loc _ hσI i j x y hxy hne hd0
    obtain ⟨-, rfl, rfl⟩ := uniq hσI hσI hXY' ⟨hXY, hmeet, hdet⟩
    exact hor

end LowDimensionalTopology.Tower

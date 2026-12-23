import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Virtual.GaussDiagram
import Canon.Lemmas.GaussDiagram.ReadOff
import Canon.Lemmas.Diagram.OfLink
import Canon.Other.Proofs.Knot.Diagram.Projection

/-!
# The code of a Gauss diagram is a projection of the link

A Gauss diagram of a plane diagram, written as an oriented code (`Canon.GaussDiagram.toLinkDiagram`),
is the vertical projection of the link above the plane diagram, read with period one.

* `Knot.Link.isProjectionOf_toPeriodOne_of_gaussReadOff`: the code of Gauss data read off a link
  with immersed projection is its projection.
* `GaussDiagramB.isProjectionOf_toSuccessor`: the case of the Gauss diagram of a plane diagram.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Reidemeister

namespace Knot

namespace Link

variable {n : ℕ}

/-- A parameter point of period `2π` as a parameter in `[0, 1)`. -/
def unitParam (x : Fin n × ℝ) : Fin n × ℝ := (x.1, Int.fract (x.2 / (2 * π)))

/-- A parameter of period one as a parameter of period `2π`. -/
def turnParam (p : Fin n × ℝ) : Fin n × ℝ := (p.1, 2 * π * p.2)

/-- Normalising a parameter does not move its point. -/
theorem samePoint_turnParam_unitParam (x : Fin n × ℝ) :
    SamePoint (fun _ => 2 * π) x (turnParam (unitParam x)) := by
  refine ⟨rfl, -⌊x.2 / (2 * π)⌋, ?_⟩
  simp only [turnParam, unitParam, Int.fract]
  push_cast
  field_simp
  ring

/-- Parameters of one point have the same normalisation. -/
theorem unitParam_eq_of_samePoint {x y : Fin n × ℝ} (h : SamePoint (fun _ => 2 * π) x y) :
    unitParam x = unitParam y := by
  obtain ⟨h1, k, hk⟩ := h
  refine Prod.ext h1 ?_
  show Int.fract _ = Int.fract _
  rw [hk, show (x.2 + k * (2 * π)) / (2 * π) = x.2 / (2 * π) + k by field_simp, Int.fract_add_intCast]

/-- A parameter in `[0, 1)` is its own normalisation. -/
theorem unitParam_turnParam {p : Fin n × ℝ} (h : p.2 ∈ Set.Ico (0 : ℝ) 1) :
    unitParam (turnParam p) = p := by
  refine Prod.ext rfl ?_
  show Int.fract (2 * π * p.2 / (2 * π)) = p.2
  rw [mul_div_cancel_left₀ _ (by positivity), Int.fract_eq_self.2 h]

/-- Two parameters of period one are one point when they differ by an integer. -/
theorem samePoint_turnParam_iff {p q : Fin n × ℝ} :
    SamePoint (fun _ => 2 * π) (turnParam q) (turnParam p) ↔
      (q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k) := by
  have hp : (2 * π) ≠ 0 := by positivity
  refine and_congr_right fun _ => exists_congr fun k => ?_
  show 2 * π * p.2 = 2 * π * q.2 + k * (2 * π) ↔ _
  exact ⟨fun h => mul_left_cancel₀ hp (by linear_combination h),
    fun h => by rw [h]; ring⟩

/-- Points of a link with one parameter point have equal coordinates and velocities. -/
theorem apply_eq_of_samePoint (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {x y : Fin n × ℝ}
    (h : SamePoint (fun _ => 2 * π) x y) :
    L x.1 x.2 = L y.1 y.2 ∧ deriv (L x.1) x.2 = deriv (L y.1) y.2 := by
  obtain ⟨h1, k, hk⟩ := h
  have hper := (L.periodic y.1).int_mul k
  rw [h1, hk]
  refine ⟨(hper x.2).symm, ?_⟩
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f x.2) (funext fun t => (hper t).symm)

/-- The velocity of the shadow of a link read with period one. -/
theorem deriv_shadow_toPeriodOne (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n × ℝ) :
    deriv (L.toPeriodOne.shadow p.1) p.2 =
      (2 * π * deriv (L p.1) (turnParam p).2 0, 2 * π * deriv (L p.1) (turnParam p).2 1) := by
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (2 * π)
  have hc := (((L.contDiff p.1).differentiable (by simp) (2 * π * p.2)).hasDerivAt).scomp p.2 hl
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt p.2 hc
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt p.2 hc
  exact (h0.prodMk h1).deriv

/-- The cross product of the shadows of period one is a positive multiple of the turn. -/
theorem planeCross_shadow_toPeriodOne (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p q : Fin n × ℝ) :
    Canon.Link.planeCross (deriv (L.toPeriodOne.shadow p.1) p.2)
        (deriv (L.toPeriodOne.shadow q.1) q.2) =
      (2 * π) ^ 2 * turn (fun i => L i) (turnParam p) (turnParam q) := by
  rw [deriv_shadow_toPeriodOne, deriv_shadow_toPeriodOne]
  simp only [Canon.Link.planeCross, turn, turnParam]
  ring

/-- Points lie above each other exactly when their shadows of period one agree. -/
theorem sameShadowAt_iff_shadow_eq (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p q : Fin n × ℝ) :
    SameShadowAt (fun i => L i) (turnParam p) (turnParam q) ↔
      L.toPeriodOne.shadow p.1 p.2 = L.toPeriodOne.shadow q.1 q.2 :=
  ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- The turn depends only on the two points. -/
theorem turn_eq_of_samePoint (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {x x' y y' : Fin n × ℝ}
    (hx : SamePoint (fun _ => 2 * π) x x') (hy : SamePoint (fun _ => 2 * π) y y') :
    turn (fun i => L i) x y = turn (fun i => L i) x' y' := by
  simp only [turn, (L.apply_eq_of_samePoint hx).2, (L.apply_eq_of_samePoint hy).2]

/-- **Gauss data read off a link with immersed projection form a projection of it**, when they are
written as an oriented code and the link is read with period one. -/
theorem isProjectionOf_toPeriodOne_of_gaussReadOff (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, Diagram.vertProj (deriv (L i) t) ≠ 0) (G : Canon.GaussDiagram)
    {pt : Fin G.numArrows → Bool → Fin n × ℝ}
    (h : GaussReadOff (fun _ => 2 * π) (fun i => L i) pt G.isPositive G.next G.numEmptyCircles) :
    G.toLinkDiagram.IsProjectionOf L.toPeriodOne := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  let S : Fin G.numArrows × Bool → Fin n × ℝ := fun v => unitParam (pt v.1 v.2)
  have hmem : ∀ v, (S v).2 ∈ Set.Ico (0 : ℝ) 1 := fun v =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hSP : ∀ v, SamePoint (fun _ => 2 * π) (pt v.1 v.2) (turnParam (S v)) := fun v =>
    samePoint_turnParam_unitParam _
  have hinj : Function.Injective S := fun v w hvw => by
    have e := (hSP v).trans (hvw ▸ (hSP w).symm)
    exact Prod.ext (h.inj _ _ _ _ e).1 (h.inj _ _ _ _ e).2
  -- two parameters with the same shadow are the strands of a crossing
  have hdouble : ∀ {p q : Fin n × ℝ}, p.2 ∈ Set.Ico (0 : ℝ) 1 →
      L.toPeriodOne.shadow p.1 p.2 = L.toPeriodOne.shadow q.1 q.2 →
      ¬ SamePoint (fun _ => 2 * π) (turnParam p) (turnParam q) →
      ∃ c b, S (c, b) = p ∧ SamePoint (fun _ => 2 * π) (pt c !b) (turnParam q) := by
    intro p q hp hpq hne
    obtain ⟨c, b, h1, h2⟩ := h.complete _ _ ((L.sameShadowAt_iff_shadow_eq p q).2 hpq) hne
    exact ⟨c, b, (unitParam_eq_of_samePoint h1).trans (unitParam_turnParam hp), h2⟩
  have hne : ∀ {p q : Fin n × ℝ}, p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 → p ≠ q →
      ¬ SamePoint (fun _ => 2 * π) (turnParam p) (turnParam q) := fun hp hq hpq hs =>
    hpq ((unitParam_turnParam hp).symm.trans
      ((unitParam_eq_of_samePoint hs).trans (unitParam_turnParam hq)))
  have hS_of : ∀ {c : Fin G.numArrows} {b : Bool} {q : Fin n × ℝ}, q.2 ∈ Set.Ico (0 : ℝ) 1 →
      SamePoint (fun _ => 2 * π) (pt c b) (turnParam q) → S (c, b) = q := fun hq hs =>
    (unitParam_eq_of_samePoint hs).trans (unitParam_turnParam hq)
  have hshadow : ∀ c, L.toPeriodOne.shadow (S (c, true)).1 (S (c, true)).2 =
      L.toPeriodOne.shadow (S (c, false)).1 (S (c, false)).2 := fun c => by
    refine (L.sameShadowAt_iff_shadow_eq _ _).1 ?_
    have h1 := (L.apply_eq_of_samePoint (hSP (c, true))).1
    have h2 := (L.apply_eq_of_samePoint (hSP (c, false))).1
    obtain ⟨ha, hb⟩ := h.shadow c
    dsimp only at h1 h2 ha hb
    exact ⟨by dsimp only; rw [← h1, ← h2]; exact ha, by dsimp only; rw [← h1, ← h2]; exact hb⟩
  have hturn : ∀ c, turn (fun i => L i) (turnParam (S (c, true))) (turnParam (S (c, false))) =
      turn (fun i => L i) (pt c true) (pt c false) := fun c =>
    (L.turn_eq_of_samePoint (hSP (c, true)) (hSP (c, false))).symm
  have hgen : L.toPeriodOne.IsGeneric := by
    refine ⟨fun i t hzero => ?_, ?_, ?_⟩
    · rw [show i = ((i, t) : Fin n × ℝ).1 from rfl, show t = ((i, t) : Fin n × ℝ).2 from rfl,
        deriv_shadow_toPeriodOne] at hzero
      refine himm i (2 * π * t) ?_
      have h0 := (Prod.ext_iff.1 hzero).1
      have h1 := (Prod.ext_iff.1 hzero).2
      simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, turnParam] at h0 h1
      have h2π : ¬ ((2 : ℝ) = 0 ∨ π = 0) := by simp [pi_ne_zero]
      ext a
      fin_cases a
      · simpa [Diagram.vertProj] using h0.resolve_left h2π
      · simpa [Diagram.vertProj] using h1.resolve_left h2π
    · intro p q r hp hq hr hpq hpr
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      obtain ⟨c, b, hc, hc'⟩ := hdouble hp hpq (hne hp hq h1)
      obtain ⟨d, e, hd, hd'⟩ := hdouble hp hpr (hne hp hr h2)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hinj (hc.trans hd.symm))
      exact h3 ((hS_of hq hc').symm.trans (hS_of hr hd'))
    · intro p q hp hq hpq hsh
      obtain ⟨c, b, hc, hc'⟩ := hdouble hp hsh (hne hp hq hpq)
      refine (L.planeCross_shadow_toPeriodOne p q).trans_ne (mul_ne_zero (by positivity) ?_)
      rw [← hc, ← hS_of hq hc']
      cases b
      · intro h0
        refine h.turn_ne c ?_
        rw [← hturn]
        simp only [turn, Bool.not_false] at h0 ⊢
        linarith
      · show turn _ (turnParam (S (c, true))) (turnParam (S (c, false))) ≠ 0
        rw [hturn]
        exact h.turn_ne c
  refine ⟨hgen, S, hinj, fun p => ⟨?_, ?_⟩, fun c => ⟨hshadow c, ?_, ?_⟩, fun c b => ?_, ?_⟩
  · rintro ⟨⟨c, b⟩, rfl⟩
    refine ⟨hmem _, S (c, !b), hmem _, fun hs => ?_, ?_⟩
    · have e : S (c, b) = S (c, !b) := by
        by_contra hne'
        exact hne (hmem _) (hmem _) (Ne.symm hne') (samePoint_turnParam_iff.2 hs)
      simpa using congrArg Prod.snd (hinj e)
    · cases b
      · exact hshadow c
      · exact (hshadow c).symm
  · rintro ⟨hp, q, hq, hqp, hsh⟩
    obtain ⟨c, b, -, hc⟩ := hdouble hq hsh fun hs => hqp (samePoint_turnParam_iff.1 hs)
    exact ⟨(c, !b), hS_of hp hc⟩
  · have h1 := (L.apply_eq_of_samePoint (hSP (c, true))).1
    have h2 := (L.apply_eq_of_samePoint (hSP (c, false))).1
    show L _ (turnParam (S (c, false))).2 2 < L _ (turnParam (S (c, true))).2 2
    rw [show (S (c, false)).1 = (turnParam (S (c, false))).1 from rfl,
      show (S (c, true)).1 = (turnParam (S (c, true))).1 from rfl, ← h1, ← h2]
    exact h.height c
  · show G.isPositive c = true ↔ _
    refine (h.sgn_iff c).trans ?_
    refine Iff.trans ?_ (iff_of_eq (congrArg ((0 : ℝ) < ·)
      (L.planeCross_shadow_toPeriodOne (S (c, true)) (S (c, false))).symm))
    exact (iff_of_eq (congrArg ((0 : ℝ) < ·) (hturn c).symm)).trans
      (mul_pos_iff_of_pos_left (by positivity)).symm
  · obtain ⟨h1, k, h2, h3, h4⟩ := (h.next (c, b)).congr hSP
    refine ⟨(G.next (c, b)).1, (G.next (c, b)).2, G.edgeFun_outEnd (c, b), ?_,
      (S (G.next (c, b))).2 + k - (S (c, b)).2, ?_, ?_, ⟨k, by ring⟩, ?_⟩
    · exact h1
    · simp only [turnParam] at h2
      nlinarith
    · simp only [turnParam] at h3
      nlinarith
    · rintro u ⟨hu1, hu2⟩ hdp
      have hfr : unitParam (turnParam ((S (c, b)).1, u)) = ((S (c, b)).1, Int.fract u) := by
        refine Prod.ext rfl ?_
        show Int.fract (2 * π * u / (2 * π)) = Int.fract u
        rw [mul_div_cancel_left₀ _ hπ.ne']
      obtain ⟨q, hq, hqp, hsh⟩ := hdp
      obtain ⟨c', b', -, hc'⟩ := hdouble hq hsh fun hs => hqp (samePoint_turnParam_iff.1 hs)
      have hv : S (c', !b') = ((S (c, b)).1, Int.fract u) :=
        (unitParam_eq_of_samePoint hc').trans hfr
      refine h4 (c', !b') ⌊u⌋ (congrArg Prod.fst hv :) ?_
      have e : (turnParam (S (c', !b'))).2 + (⌊u⌋ : ℝ) * (2 * π) = 2 * π * u := by
        rw [hv]
        simp only [turnParam, Int.fract]
        ring
      dsimp only
      rw [e]
      simp only [turnParam]
      constructor <;> nlinarith
  · show G.numEmptyCircles = _
    rw [h.loops_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi x => hi x.1 x.2, fun hi c b => hi (c, b)⟩)

end Link

end Knot

namespace GaussDiagramB

variable {n : ℕ}

/-- **The code of a Gauss diagram of a plane diagram is a projection** of every link of which the
plane diagram is the vertical projection. -/
theorem isProjectionOf_toSuccessor {D : Diagram.PlaneDiagram n} {G : GaussDiagramB n}
    (hG : D.HasGaussDiagram G)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) :
    G.toSuccessor.toLinkDiagram.IsProjectionOf L.toPeriodOne := by
  obtain ⟨pt, h⟩ := exists_gaussReadOff hG hD
  refine L.isProjectionOf_toPeriodOne_of_gaussReadOff (fun i t => ?_) G.toSuccessor (pt := pt) ?_
  · rw [← Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t),
      ← funext (hD.1 i)]
    exact D.deriv_ne_zero i t
  · exact h

end GaussDiagramB

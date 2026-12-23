/-
The turns of maps to the circle along round circles and profiles in pants.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideBase
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.Topology.CircleDegree

/-!
# Turns in pants

Each half of round pants above or below the real axis shrinks vertically onto an arc of the outer
circle, so a map to the circle has an angle on each half, and two such angles differ by a constant
along every segment of the axis in the pants.  So the turns along the outer circle are those along
the two inner ones, and two points common to two profiles over diameters are joined along both
with equal turns, as soon as the left ends lie on one segment of the axis in the pants.

## Main results

* `FarFloer.Signs.exists_pantsAngles`: the angles.
* `FarFloer.Signs.degree_outer_eq_add`: the outer circle against the inner ones.
* `FarFloer.Signs.exists_profilePaths`: the paths along two profiles.
-/

open Set FloerAnalysis FloerAnalysis.HS
open scoped Real unitInterval

noncomputable section

namespace FarFloer.Signs

/-- The sign of a half of the plane: `1` for the upper one, `-1` for the lower one. -/
def halfSign (e : Bool) : ℝ := if e then 1 else -1

/-- The signs are their own inverses. -/
theorem halfSign_mul_self (e : Bool) (x : ℝ) : halfSign e * (halfSign e * x) = x := by
  cases e <;> simp [halfSign]

/-- The squares of the signs are one. -/
theorem sq_halfSign_mul (e : Bool) (x : ℝ) : (halfSign e * x) ^ 2 = x ^ 2 := by
  cases e <;> simp [halfSign]

/-- The part of the pants in a half of the plane. -/
def pantsHalf (p : PantsShape) (e : Bool) : Set ℂ :=
  {z | z ∈ p.pants ∧ 0 ≤ halfSign e * z.im}

/-- A real point of the pants is in both halves. -/
theorem ofReal_mem_pantsHalf {p : PantsShape} {x : ℝ} (h : (x : ℂ) ∈ p.pants) (e : Bool) :
    (x : ℂ) ∈ pantsHalf p e :=
  ⟨h, by simp⟩

variable (p : PantsShape)

/-- A point of the pants has its abscissa over the outer diameter. -/
theorem re_mem_of_mem_pants {z : ℂ} (hz : z ∈ p.pants) :
    z.re ∈ Icc p.outLeft p.outRight ∧
      z.im ^ 2 ≤ (z.re - p.outLeft) * (p.outRight - z.re) := by
  have h := hz.1
  rw [roundForm_eq] at h
  have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  have := p.keptRight_lt
  refine ⟨⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩, by linarith⟩

/-- Vertically, the pants fill up to the outer circle. -/
theorem mem_pants_of_height {x y : ℝ} (hx : x ∈ Icc p.outLeft p.outRight)
    (hy : y ^ 2 ≤ (x - p.outLeft) * (p.outRight - x))
    (h : (∃ z ∈ p.pants, z.re = x ∧ z.im ^ 2 ≤ y ^ 2) ∨
      y ^ 2 = (x - p.outLeft) * (p.outRight - x)) :
    (⟨x, y⟩ : ℂ) ∈ p.pants := by
  have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  have := p.keptRight_lt
  refine ⟨by rw [roundForm_eq]; linarith, ?_, ?_⟩ <;> rw [roundForm_eq] <;> simp only
  · rcases h with ⟨z, hz, rfl, hzy⟩ | e
    · have h2 := hz.2.1
      rw [roundForm_eq] at h2
      linarith
    · rcases le_or_gt x p.oldLeft with a | a
      · nlinarith
      rcases le_or_gt p.oldRight x with b | b
      · nlinarith
      nlinarith [hx.1, hx.2]
  · rcases h with ⟨z, hz, rfl, hzy⟩ | e
    · have h2 := hz.2.2
      rw [roundForm_eq] at h2
      linarith
    · rcases le_or_gt x p.keptLeft with a | a
      · nlinarith
      rcases le_or_gt p.keptRight x with b | b
      · nlinarith
      nlinarith [hx.1, hx.2]

/-- A map to the circle has an angle on each half of the pants. -/
theorem exists_halfAngle {w : ℂ → Circle} (hw : ContinuousOn w p.pants) (e : Bool) :
    ∃ L : ℂ → ℝ, ContinuousOn L (pantsHalf p e) ∧
      ∀ z ∈ pantsHalf p e, Circle.exp (L z) = w z := by
  classical
  set s := halfSign e
  set top : ℝ → ℝ := fun x => √((x - p.outLeft) * (p.outRight - x))
  have hlr : p.outLeft ≤ p.outRight := by
    linarith [p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt, p.keptRight_lt]
  have htop : ∀ x ∈ Icc p.outLeft p.outRight,
      top x ^ 2 = (x - p.outLeft) * (p.outRight - x) := fun x hx =>
    Real.sq_sqrt (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
  have hmem : ∀ x ∈ Icc p.outLeft p.outRight, (⟨x, s * top x⟩ : ℂ) ∈ p.pants := fun x hx =>
    mem_pants_of_height p hx (by rw [sq_halfSign_mul, htop x hx])
      (Or.inr (by rw [sq_halfSign_mul, htop x hx]))
  set c : ℝ → ℝ := fun x => (projIcc p.outLeft p.outRight hlr x : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hmk : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hg : Continuous fun x => w ⟨c x, s * top (c x)⟩ :=
    hw.comp_continuous (hmk.comp (hc.prodMk (continuous_const.mul
      ((by fun_prop : Continuous top).comp hc)))) fun x =>
      hmem _ (projIcc p.outLeft p.outRight hlr x).2
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (w ⟨c 0, s * top (c 0)⟩)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hg⟩ (0 : ℝ) t₀ ht₀
  -- the vertical contraction of the half
  have hpush : ∀ q : I × pantsHalf p e,
      (⟨(q.2 : ℂ).re, (1 - (q.1 : ℝ)) * (s * top (q.2 : ℂ).re) + (q.1 : ℝ) * (q.2 : ℂ).im⟩ : ℂ)
        ∈ p.pants := by
    rintro ⟨⟨τ, hτ0, hτ1⟩, ⟨z, hz, hzs⟩⟩
    obtain ⟨hx, hy⟩ := re_mem_of_mem_pants p hz
    have ht0 : 0 ≤ top z.re := Real.sqrt_nonneg _
    have ht := htop _ hx
    have hzt : s * z.im ≤ top z.re :=
      le_of_pow_le_pow_left₀ two_ne_zero ht0 (by rw [sq_halfSign_mul, ht]; exact hy)
    have he : (1 - τ) * (s * top z.re) + τ * z.im =
        s * ((1 - τ) * top z.re + τ * (s * z.im)) := by
      rw [mul_add, mul_left_comm s τ, halfSign_mul_self]
      ring
    have h1 : s * z.im ≤ (1 - τ) * top z.re + τ * (s * z.im) := by nlinarith
    have h2 : (1 - τ) * top z.re + τ * (s * z.im) ≤ top z.re := by nlinarith
    refine mem_pants_of_height p hx ?_ (Or.inl ⟨z, hz, rfl, ?_⟩) <;>
      simp only [he, s, sq_halfSign_mul]
    · rw [← ht]
      exact pow_le_pow_left₀ (hzs.trans h1) h2 2
    · rw [← sq_halfSign_mul e z.im]
      exact pow_le_pow_left₀ hzs h1 2
  let H : C(I × pantsHalf p e, Circle) := ⟨_, hw.comp_continuous (hmk.comp
    ((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.mul ((by fun_prop : Continuous top).comp (Complex.continuous_re.comp
          (continuous_subtype_val.comp continuous_snd))))).add
        ((continuous_subtype_val.comp continuous_fst).mul (Complex.continuous_im.comp
          (continuous_subtype_val.comp continuous_snd)))))) hpush⟩
  let f : C(pantsHalf p e, ℝ) :=
    ⟨fun z => G (z : ℂ).re, G.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)⟩
  have h0 : ∀ z, H (0, z) = Circle.exp (f z) := fun z => by
    refine Eq.trans ?_ (congrFun hG (z : ℂ).re).symm
    show w _ = w _
    have hx : c (z : ℂ).re = (z : ℂ).re :=
      congrArg Subtype.val (projIcc_of_mem hlr (re_mem_of_mem_pants p z.2.1).1)
    simp [hx, s]
  set Λ := Circle.isCoveringMap_exp.liftHomotopy H f h0
  refine ⟨fun z => if h : z ∈ pantsHalf p e then Λ (1, ⟨z, h⟩) else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Λ.continuous.comp ((continuous_const (y := (1 : I))).prodMk
      continuous_id)).congr fun z => ?_
    show _ = dite _ _ _
    rw [dif_pos z.2]
    rfl
  · simp only [dif_pos hz]
    refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f h0) (1, ⟨z, hz⟩)).trans ?_
    show w _ = w z
    simp

/-- **Angles on the halves**, whose differences are constant along the segments of the axis in
the pants. -/
theorem exists_pantsAngles {w : ℂ → Circle} (hw : ContinuousOn w p.pants) :
    ∃ L : Bool → ℂ → ℝ, (∀ e, ContinuousOn (L e) (pantsHalf p e) ∧
        ∀ z ∈ pantsHalf p e, Circle.exp (L e z) = w z) ∧
      ∀ e e' (x y : ℝ), (∀ t ∈ uIcc x y, (t : ℂ) ∈ p.pants) →
        L e x - L e' x = L e y - L e' y := by
  choose L hL using exists_halfAngle p hw
  refine ⟨L, hL, fun e e' x y hxy => ?_⟩
  have : PreconnectedSpace (uIcc x y) := Subtype.preconnectedSpace isPreconnected_uIcc
  have : Nonempty (uIcc x y) := ⟨⟨x, left_mem_uIcc⟩⟩
  have hc : ∀ e, Continuous fun t : uIcc x y => L e (t : ℝ) := fun e =>
    (hL e).1.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val)
      fun t => ofReal_mem_pantsHalf (hxy t t.2) e
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (hc e) (hc e') fun t => by
    rw [(hL e).2 _ (ofReal_mem_pantsHalf (hxy t t.2) e),
      (hL e').2 _ (ofReal_mem_pantsHalf (hxy t t.2) e')]
  have hx : L e x = L e' x + m * (2 * π) := hm ⟨x, left_mem_uIcc⟩
  have hy : L e y = L e' y + m * (2 * π) := hm ⟨y, right_mem_uIcc⟩
  linarith

variable {p} {S : Type*} [TopologicalSpace S] {ψ : ℂ → S}

/-- The degree along a round circle from the angles at its ends. -/
theorem two_pi_mul_degree_roundCurve {a b : ℝ} (hab : a < b)
    (hsub : range (roundCurve a b) ⊆ p.pants) {u : C(S, Circle)} {g : C(Circle, S)}
    (hg : ⇑g = ψ ∘ roundCurve a b) {L : Bool → ℂ → ℝ}
    (hL : ∀ e, ContinuousOn (L e) (pantsHalf p e) ∧
      ∀ z ∈ pantsHalf p e, Circle.exp (L e z) = u (ψ z)) :
    Circle.degree (u.comp g) * (2 * π) = L true a - L false a - (L true b - L false b) := by
  obtain ⟨H, hH⟩ := Circle.exists_lift (u.comp g)
  have hdeg := Circle.lift_add_two_pi H.continuous hH 0
  rw [zero_add] at hdeg
  have hcur : Continuous fun t => roundCurve a b (Circle.exp t) := by
    unfold roundCurve
    fun_prop
  -- along a half turn the lift follows the angle
  have key : ∀ (e : Bool) (t t' : ℝ), (∀ r ∈ uIcc t t', 0 ≤ halfSign e * Real.sin r) →
      H t' - H t = L e (roundCurve a b (Circle.exp t')) - L e (roundCurve a b (Circle.exp t)) := by
    intro e t t' hs
    have : PreconnectedSpace (uIcc t t') := Subtype.preconnectedSpace isPreconnected_uIcc
    have : Nonempty (uIcc t t') := ⟨⟨t, left_mem_uIcc⟩⟩
    have hin : ∀ r : uIcc t t', roundCurve a b (Circle.exp r) ∈ pantsHalf p e := fun r =>
      ⟨hsub (mem_range_self _), by
        have him : (roundCurve a b (Circle.exp r)).im = (b - a) / 2 * Real.sin r := by
          simp [roundCurve, Complex.exp_ofReal_mul_I_im]
        rw [him, mul_left_comm]
        exact mul_nonneg (by linarith) (hs r r.2)⟩
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
      (H.continuous.comp continuous_subtype_val : Continuous fun r : uIcc t t' => H (r : ℝ))
      ((hL e).1.comp_continuous (hcur.comp continuous_subtype_val) hin) fun r => by
      simp only [Function.comp_apply]
      rw [(hL e).2 _ (hin r)]
      exact (hH r).trans (congrArg u (congrFun hg _))
    have h1 : H t = L e (roundCurve a b (Circle.exp t)) + m * (2 * π) := hm ⟨t, left_mem_uIcc⟩
    have h2 : H t' = L e (roundCurve a b (Circle.exp t')) + m * (2 * π) :=
      hm ⟨t', right_mem_uIcc⟩
    linarith
  have hπ := Real.pi_pos
  have hr : ∀ t : ℝ, t = 0 ∨ t = 2 * π → roundCurve a b (Circle.exp t) = (b : ℂ) := by
    rintro t (rfl | rfl) <;> simp [roundCurve] <;> ring
  have hl : roundCurve a b (Circle.exp π) = (a : ℂ) := by
    simp [roundCurve]
    ring
  have e1 := key true 0 π fun r hr => by
    rw [uIcc_of_le hπ.le] at hr
    simpa [halfSign] using Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
  have e2 := key false π (2 * π) fun r hr => by
    rw [uIcc_of_le (by linarith)] at hr
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := r - π) (by linarith [hr.1])
      (by linarith [hr.2])
    rw [Real.sin_sub_pi] at this
    simpa [halfSign] using this
  rw [hl, hr 0 (Or.inl rfl)] at e1
  rw [hl, hr _ (Or.inr rfl)] at e2
  linarith

/-- **The outer circle turns as the two inner ones.** -/
theorem degree_outer_eq_add (p : PantsShape) (hψ : ContinuousOn ψ p.pants)
    {gOut gOld gKept : C(Circle, S)} (hout : ⇑gOut = ψ ∘ roundCurve p.outLeft p.outRight)
    (hold : ⇑gOld = ψ ∘ roundCurve p.oldLeft p.oldRight)
    (hkept : ⇑gKept = ψ ∘ roundCurve p.keptLeft p.keptRight) (u : C(S, Circle)) :
    Circle.degree (u.comp gOut) =
      Circle.degree (u.comp gOld) + Circle.degree (u.comp gKept) := by
  have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  have := p.keptRight_lt
  obtain ⟨L, hL, hseg⟩ := exists_pantsAngles p (u.continuous.comp_continuousOn hψ)
  have haxis : ∀ {x y : ℝ}, (x, y) = (p.outLeft, p.oldLeft) ∨ (x, y) = (p.oldRight, p.keptLeft) ∨
      (x, y) = (p.keptRight, p.outRight) → ∀ t ∈ uIcc x y, (t : ℂ) ∈ p.pants := by
    intro x y h t ht
    simp only [PantsShape.pants, roundPants, mem_ofPred_eq, roundForm_eq, Complex.ofReal_re,
      Complex.ofReal_im]
    rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
      rw [uIcc_of_le (by linarith)] at ht <;> obtain ⟨h1, h2⟩ := ht <;>
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hsub : ∀ {a b : ℝ}, a < b → (a : ℂ) ∈ p.pants → (b : ℂ) ∈ p.pants →
      range (roundCurve a b) ⊆ p.pants := fun {a b} hab ha hb => by
    have hthick : p.thickened 0 = p.pants := by
      simp [PantsShape.thickened, PantsShape.pants, roundPants]
    rw [← hthick] at ha hb ⊢
    exact p.range_roundCurve_subset hab ha hb
  have i₁ := haxis (Or.inl rfl)
  have i₂ := haxis (Or.inr (Or.inl rfl))
  have i₃ := haxis (Or.inr (Or.inr rfl))
  have e₁ := two_pi_mul_degree_roundCurve (u := u) (show p.outLeft < p.outRight by linarith)
    (hsub (by linarith) (i₁ _ left_mem_uIcc) (i₃ _ right_mem_uIcc)) hout hL
  have e₂ := two_pi_mul_degree_roundCurve (u := u) p.old_lt
    (hsub p.old_lt (i₁ _ right_mem_uIcc) (i₂ _ left_mem_uIcc)) hold hL
  have e₃ := two_pi_mul_degree_roundCurve (u := u) p.kept_lt
    (hsub p.kept_lt (i₂ _ right_mem_uIcc) (i₃ _ left_mem_uIcc)) hkept hL
  have s₁ := hseg true false _ _ i₁
  have s₂ := hseg true false _ _ i₂
  have s₃ := hseg true false _ _ i₃
  have h : (Circle.degree (u.comp gOut) : ℝ) * (2 * π) =
      ((Circle.degree (u.comp gOld) + Circle.degree (u.comp gKept) : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linarith
  exact_mod_cast mul_right_cancel₀ (by positivity) h

/-- The profile `im² = (re - a) (b - re) k (re)` over a diameter. -/
def profileSet (a b : ℝ) (k : ℝ → ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ z.im ^ 2 = (z.re - a) * (b - z.re) * k z.re}

/-- A path along a profile to its left end, with the turns of any angle on its half. -/
theorem exists_profilePath (hψ : ContinuousOn ψ p.pants) {a b : ℝ} {k : ℝ → ℝ}
    (hk : Continuous k) (hk0 : ∀ x ∈ Icc a b, 0 ≤ k x) (hR : profileSet a b k ⊆ p.pants) {z : ℂ}
    (hz : z ∈ profileSet a b k) {e : Bool} (he : 0 ≤ halfSign e * z.im) :
    ∃ P : Path (ψ z) (ψ a), (∀ r, P r ∈ ψ '' profileSet a b k) ∧
      ∀ (u : C(S, Circle)) (L : ℂ → ℝ), ContinuousOn L (pantsHalf p e) →
        (∀ w ∈ pantsHalf p e, Circle.exp (L w) = u (ψ w)) →
          Circle.displacement u P = (L a - L z) / (2 * π) := by
  set x : I → ℝ := fun r => (1 - (r : ℝ)) * z.re + r * a
  have hx : Continuous x := by fun_prop
  have hxI : ∀ r, x r ∈ Icc a b := fun r => by
    obtain ⟨h0, h1⟩ := r.2
    exact ⟨by nlinarith [hz.1.1], by nlinarith [hz.1.1, hz.1.2]⟩
  have hnn : ∀ r, 0 ≤ (x r - a) * (b - x r) * k (x r) := fun r =>
    mul_nonneg (mul_nonneg (by linarith [(hxI r).1]) (by linarith [(hxI r).2])) (hk0 _ (hxI r))
  set γ : I → ℂ := fun r => ⟨x r, halfSign e * √((x r - a) * (b - x r) * k (x r))⟩
  have hγ : Continuous γ := Complex.equivRealProdCLM.symm.continuous.comp
    (hx.prodMk (continuous_const.mul (Real.continuous_sqrt.comp (((hx.sub continuous_const).mul
      (continuous_const.sub hx)).mul (hk.comp hx)))))
  have hγR : ∀ r, γ r ∈ profileSet a b k := fun r =>
    ⟨hxI r, by simp only [γ, sq_halfSign_mul, Real.sq_sqrt (hnn r)]⟩
  have hγh : ∀ r, γ r ∈ pantsHalf p e := fun r =>
    ⟨hR (hγR r), by simp only [γ, halfSign_mul_self]; exact Real.sqrt_nonneg _⟩
  have h0 : γ 0 = z := by
    refine Complex.ext (by simp [γ, x]) ?_
    simp only [γ, x, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, ← hz.2]
    rw [← sq_halfSign_mul e, Real.sqrt_sq he, halfSign_mul_self]
  have h1 : γ 1 = a := Complex.ext (by simp [γ, x]) (by simp [γ, x])
  refine ⟨⟨⟨fun r => ψ (γ r), hψ.comp_continuous hγ fun r => hR (hγR r)⟩, congrArg ψ h0,
    congrArg ψ h1⟩, fun r => mem_image_of_mem ψ (hγR r), fun u L hL hexp => ?_⟩
  rw [Circle.displacement_eq u _ ⟨fun r => L (γ r), hL.comp_continuous hγ hγh⟩
    fun r => hexp _ (hγh r)]
  simp [h0, h1]

/-- **Paths along two profiles with equal turns** between two common points, when the left ends
lie on one segment of the axis in the pants. -/
theorem exists_profilePaths (hψ : ContinuousOn ψ p.pants) {a b a' b' : ℝ}
    {k k' : ℝ → ℝ} (hk : Continuous k) (hk' : Continuous k')
    (hk0 : ∀ x ∈ Icc a b, 0 ≤ k x) (hk0' : ∀ x ∈ Icc a' b', 0 ≤ k' x)
    (hR : profileSet a b k ⊆ p.pants) (hR' : profileSet a' b' k' ⊆ p.pants)
    (hseg : ∀ t ∈ uIcc a a', (t : ℂ) ∈ p.pants) {z z' : ℂ}
    (hz : z ∈ profileSet a b k ∩ profileSet a' b' k')
    (hz' : z' ∈ profileSet a b k ∩ profileSet a' b' k') :
    ∃ P Q : Path (ψ z) (ψ z'), (∀ r, P r ∈ ψ '' profileSet a b k) ∧
      (∀ r, Q r ∈ ψ '' profileSet a' b' k') ∧
      ∀ u : C(S, Circle), Circle.displacement u P = Circle.displacement u Q := by
  have hside : ∀ w : ℂ, ∃ e : Bool, 0 ≤ halfSign e * w.im := fun w =>
    (le_total 0 w.im).elim (fun h => ⟨true, by simpa [halfSign] using h⟩)
      fun h => ⟨false, by simpa [halfSign] using h⟩
  obtain ⟨e, he⟩ := hside z
  obtain ⟨e', he'⟩ := hside z'
  obtain ⟨A, hA, dA⟩ := exists_profilePath hψ hk hk0 hR hz.1 he
  obtain ⟨A', hA', dA'⟩ := exists_profilePath hψ hk hk0 hR hz'.1 he'
  obtain ⟨B, hB, dB⟩ := exists_profilePath hψ hk' hk0' hR' hz.2 he
  obtain ⟨B', hB', dB'⟩ := exists_profilePath hψ hk' hk0' hR' hz'.2 he'
  refine ⟨A.trans A'.symm, B.trans B'.symm, fun r => ?_, fun r => ?_, fun u => ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    exacts [hA _, hA' _]
  · rw [Path.trans_apply]
    split_ifs
    exacts [hB _, hB' _]
  obtain ⟨L, hL, hconst⟩ := exists_pantsAngles p (u.continuous.comp_continuousOn hψ)
  simp only [Circle.displacement_trans, Circle.displacement_symm,
    dA u _ (hL e).1 (hL e).2, dA' u _ (hL e').1 (hL e').2, dB u _ (hL e).1 (hL e).2,
    dB' u _ (hL e').1 (hL e').2]
  have h := hconst e e' _ _ hseg
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_div, ← sub_div]
  congr 1
  linarith

end FarFloer.Signs

end

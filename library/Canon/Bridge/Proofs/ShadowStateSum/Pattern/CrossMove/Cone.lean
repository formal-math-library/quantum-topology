/-
Narrowing a motion near a finger so that it keeps the cone at its end.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Shift
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Ends
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.StarAssembly

/-!
# A motion that keeps a cone

A motion of space along the planes across the fingers that moves only what is within a unit of
the middle of the finger `1` and near the plane is squeezed, just below the cone, into the disc
of the bottom of the cone, and shrunk with the cone above it.  The motion so obtained keeps all
cones, and agrees with the first one on what runs within the strands' columns.

## Main definitions

* `Canon.CraneYetter.InColumns`: below the half height of the finger or within the columns;
* `Canon.CraneYetter.coneScaled`: a motion shrunk with the cone.

## Main results

* `Canon.CraneYetter.exists_coneFixedMove`: the motion.
-/

open Set Real Filter Topology Function

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Low, far from the finger `1` or within the columns of its strands. -/
def InColumns (w : E) : Prop :=
  w 1 ≤ 45 / 2 ∨ 6 / 5 ≤ |w 0 - 16| ∨ |w 0 - 16| ≤ 24 / 1000 ∧ |w 2| ≤ 28 / 1000

/-- The share of the radius of the cone left at a height. -/
def coneShare (y : ℝ) : ℝ := unitClamp (1 - 32 * (y - 383 / 16))

/-- A point seen from the middle of the finger `1` at the scale of the cone. -/
def scaleDown (w : E) : E :=
  !₂[16 + (w 0 - 16) / coneShare (w 1), w 1, w 2 / coneShare (w 1)]

/-- A motion shrunk with the cone. -/
def coneScaled (g : E → E) (w : E) : E :=
  w + coneShare (w 1) • (g (scaleDown w) - scaleDown w)

theorem coneShare_of_le {y : ℝ} (h : y ≤ 383 / 16) : coneShare y = 1 :=
  unitClamp_of_one_le (by linarith)

theorem coneShare_mem (y : ℝ) : coneShare y ∈ Icc (0 : ℝ) 1 := unitClamp_mem _

theorem coneScaled_of_le (g : E → E) {w : E} (h : w 1 ≤ 383 / 16) : coneScaled g w = g w := by
  have e : scaleDown w = w := by
    ext i; fin_cases i <;> simp [scaleDown, coneShare_of_le h]
  simp [coneScaled, coneShare_of_le h, e]

theorem coneScaled_comp {g h : E → E} (hh : ∀ w, h w 1 = w 1) (w : E) :
    coneScaled g (coneScaled h w) = coneScaled (g ∘ h) w := by
  rcases eq_or_ne (coneShare (w 1)) 0 with h0 | h0
  · simp [coneScaled, h0]
  have hy : coneScaled h w 1 = w 1 := by simp [coneScaled, hh, scaleDown]
  have e : scaleDown (coneScaled h w) = h (scaleDown w) := by
    have h1 : h (scaleDown w) 1 = w 1 := by rw [hh]; simp [scaleDown]
    ext i
    fin_cases i <;> simp [scaleDown, coneScaled, hh] <;> field_simp <;> ring
  simp only [coneScaled, comp_apply] at e hy ⊢
  rw [e, hy]
  module

theorem coneScaled_id (w : E) : coneScaled id w = w := by simp [coneScaled]

theorem continuous_coneScaled {g : E → E} (hg : Continuous g)
    (hb : ∀ w i, |g w i - w i| ≤ 18) : Continuous (coneScaled g) := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  have hs : Continuous fun w : E => coneShare (w 1) := by
    unfold coneShare; exact continuous_unitClamp.comp (by fun_prop)
  suffices h : ∀ i : Fin 3, Continuous fun w => coneScaled g w i from
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi h)).congr fun w => rfl
  intro i
  refine continuous_iff_continuousAt.2 fun a => ?_
  simp only [coneScaled, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  refine (happ i).continuousAt.add ?_
  rcases eq_or_ne (coneShare (a 1)) 0 with h0 | h0
  · refine (continuousAt_mul_of_bounded (f := fun w => 18 * coneShare (w 1))
      (b := fun w => (g (scaleDown w) i - scaleDown w i) / 18) (hs.continuousAt.const_mul _)
      (by simp [h0]) fun w => ?_).congr (Eventually.of_forall fun w => ?_)
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 18), div_le_one (by norm_num)]
      exact hb _ i
    · ring
  · have hsd : ContinuousAt scaleDown a := by
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun j => ?_)
      fin_cases j <;> simp
      exacts [continuousAt_const.add ((((happ 0).sub continuous_const).continuousAt).div
        hs.continuousAt h0), (happ 1).continuousAt, (happ 2).continuousAt.div hs.continuousAt h0]
    exact hs.continuousAt.mul
      (((happ i).comp hg).continuousAt.comp hsd |>.sub ((happ i).continuousAt.comp hsd))

/-- Squeezed, a coordinate short of the outer end is short of its image. -/
theorem abs_add_squeezeBy_lt {a b c t v : ℝ} (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c)
    (hcw : c < b - a) (ht : t ∈ Icc (0 : ℝ) 1) (hv : |v| < b) :
    |v + t * squeezeBy a b c v| < b - t * c := by
  have hL : c / (b - a) < 1 := (div_lt_one (by linarith)).2 hcw
  obtain ⟨v1, v2⟩ := abs_lt.1 hv
  have top := squeezeBy_of_le ha hab c (le_refl b)
  have h1 := abs_le.1 (abs_squeezeBy_sub_le ha hab hc b v)
  have h2 := abs_le.1 (abs_squeezeBy_sub_le ha hab hc (-b) v)
  rw [top, abs_of_pos (show 0 < b - v by linarith)] at h1
  rw [squeezeBy_neg, top, neg_neg, abs_of_neg (show -b - v < 0 by linarith)] at h2
  rw [abs_lt]
  set q := squeezeBy a b c v
  set r := c / (b - a)
  have hr : 0 ≤ r := div_nonneg hc (by linarith)
  have e1 := mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg hr (show 0 ≤ b - v by linarith))
  have e2 := mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg hr (show 0 ≤ b + v by linarith))
  constructor
  · nlinarith [h2.2, mul_le_mul_of_nonneg_left h2.2 ht.1, mul_lt_mul_of_pos_right hL
      (show 0 < b + v by linarith)]
  · nlinarith [h1.1, mul_le_mul_of_nonneg_left h1.1 ht.1, mul_lt_mul_of_pos_right hL
      (show 0 < b - v by linarith)]

theorem modelConeBoundary_eq_sdiff (k : Fin 5) :
    modelConeBoundary k = closure (modelCone k) \ modelCone k := by
  rw [closure_modelCone, union_sdiff_cancel_left]
  rintro _ ⟨⟨x, hx, rfl⟩, x', hx', e⟩
  obtain rfl := fingerPoint_injective k e
  obtain ⟨-, -, h | h⟩ := hx'
  exacts [hx.1.ne h, hx.2.ne h]

/-- A point off the cone above its bottom is outside its radius at that height. -/
theorem coneShare_sq_le {w : E} (hy : 383 / 16 < w 1) (hw : w ∉ modelCone 1)
    (hs : coneShare (w 1) ≠ 0) :
    (3 / 80 * coneShare (w 1)) ^ 2 ≤ (w 0 - 16) ^ 2 + w 2 ^ 2 := by
  have hc := coneShare_mem (w 1)
  rw [mem_modelCone_iff] at hw
  simp only [Fin.val_one, Nat.cast_one, mul_one, not_and, not_lt] at hw
  by_contra! h
  have hlt : (w 0 - 16) ^ 2 + w 2 ^ 2 < (3 / 80) ^ 2 := by
    refine h.trans_le (pow_le_pow_left₀ (by linarith [hc.1]) ?_ 2)
    linarith [hc.2]
  have hr : √((w 0 - 16) ^ 2 + w 2 ^ 2) < 3 / 80 * coneShare (w 1) :=
    (sqrt_lt' (by linarith [hc.1.lt_of_ne' hs])).2 h
  have := hw hlt hy
  rw [coneTop, max_eq_right (by linarith [hc.2])] at this
  have e : coneShare (w 1) = 1 - 32 * (w 1 - 383 / 16) := by
    simp only [coneShare, unitClamp] at hs ⊢
    rcases le_total (1 - 32 * (w 1 - 383 / 16)) 0 with c | c
    · exact absurd (max_eq_left ((min_le_right _ _).trans c)) hs
    · rw [min_eq_right (by linarith), max_eq_right c]
  linarith

theorem exists_squeeze :
    ∃ Q : ℝ → E ≃ₜ E, (Continuous fun q : ℝ × E => Q q.1 q.2) ∧
      (Continuous fun q : ℝ × E => (Q q.1).symm q.2) ∧ (∀ s ≤ 0, ∀ w, Q s w = w) ∧
      (∀ s w, Q s w 1 = w 1) ∧ (∀ s w, InColumns w → |w 0 - 16| < 6 / 5 → Q s w = w) ∧
      (∀ s, ∀ v : E, |v 0 - 16| < 6 / 5 → |Q s v 0 - 16| < 6 / 5) ∧
      (∀ s, ∀ v : E, |v 2| < 9 → |Q s v 2| < 9) ∧
      ∀ v : E, 47 / 2 ≤ v 1 → (|v 0 - 16| < 6 / 5 → |Q 1 v 0 - 16| < 242 / 10000) ∧
        (|v 2| < 9 → |Q 1 v 2| < 282 / 10000) := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  have mk : ∀ (a b c : ℝ) (i : Fin 3) (d : ℝ) (e : E), 0 ≤ a → a < b → 0 ≤ c → c < b - a →
      e 1 = 0 → e i = 1 → ∃ H : ℝ → E ≃ₜ E, (Continuous fun q : ℝ × E => H q.1 q.2) ∧
      (Continuous fun q : ℝ × E => (H q.1).symm q.2) ∧ ∀ (s : ℝ) (w : E), H s w =
        w + (unitClamp s * (unitClamp (w 1 - 45 / 2) * squeezeBy a b c (w i - d))) • e := by
    intro a b c i d e ha hab hc hcw he1 hei
    refine exists_homeomorph_family (f := fun w : E => unitClamp (w 1 - 45 / 2) *
      squeezeBy a b c (w i - d)) ?_ (L := c / (b - a)) (C := c)
      ((div_lt_one (by linarith)).2 hcw) (fun w s t => ?_) fun w => ?_
    · unfold squeezeBy; fun_prop
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1, hei, mul_zero, add_zero,
        mul_one]
      rw [← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_unitClamp_le _)).trans
        ((abs_squeezeBy_sub_le ha hab hc _ _).trans_eq ?_)
      ring_nf
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_unitClamp_le _)).trans
        (abs_squeezeBy_le hc _)
  obtain ⟨A, hAc, hAc', hA⟩ := mk (24 / 1000) (6 / 5) (11758 / 10000) 0 16 !₂[1, 0, 0]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp)
  obtain ⟨B, hBc, hBc', hB⟩ := mk (28 / 1000) (9) (89718 / 10000) 2 0 !₂[0, 0, 1] (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp)
  set τ : ℝ → E → ℝ := fun s v => unitClamp s * unitClamp (v 1 - 45 / 2) with hτ
  have hτm : ∀ s v, τ s v ∈ Icc (0 : ℝ) 1 := fun s v =>
    ⟨mul_nonneg (unitClamp_mem _).1 (unitClamp_mem _).1,
      mul_le_one₀ (unitClamp_mem _).2 (unitClamp_mem _).1 (unitClamp_mem _).2⟩
  have q0 : ∀ s v, B s (A s v) 0 - 16 =
      v 0 - 16 + τ s v * squeezeBy (24 / 1000) (6 / 5) (11758 / 10000) (v 0 - 16) :=
    fun s v => by simp [hA, hB, τ]; ring
  have q1 : ∀ s v, B s (A s v) 1 = v 1 := fun s v => by simp [hA, hB]
  have q2 : ∀ s v, B s (A s v) 2 =
      v 2 + τ s v * squeezeBy (28 / 1000) (9) (89718 / 10000) (v 2) :=
    fun s v => by simp [hA, hB, τ]; ring
  have b0 := fun (s : ℝ) (v : E) => abs_add_squeezeBy_lt (a := 24 / 1000) (b := 6 / 5)
    (c := 11758 / 10000) (v := v 0 - 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hτm s v)
  have b2 := fun (s : ℝ) (v : E) => abs_add_squeezeBy_lt (a := 28 / 1000) (b := 9)
    (c := 89718 / 10000) (v := v 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hτm s v)
  refine ⟨fun s => (A s).trans (B s), hBc.comp (continuous_fst.prodMk hAc),
    hAc'.comp (continuous_fst.prodMk hBc'), fun s hs w => ?_, q1, fun s w hw hu => ?_,
    fun s v hv => ?_, fun s v hv => ?_, fun v hy => ⟨fun hv => ?_, fun hv => ?_⟩⟩ <;>
    simp only [Homeomorph.trans_apply]
  · rw [hA, hB]; simp [unitClamp_of_nonpos hs]
  · have hz : ∀ i, B s (A s w) i = w i := fun i => by
      have h02 : B s (A s w) 0 = w 0 ∧ B s (A s w) 2 = w 2 := by
        rcases hw with h | h | ⟨h, h'⟩
        · have e : τ s w = 0 := by
            simp only [τ, unitClamp_of_nonpos (show w 1 - 45 / 2 ≤ 0 by linarith), mul_zero]
          exact ⟨sub_left_inj.1 ((q0 s w).trans (by rw [e]; ring)),
            (q2 s w).trans (by rw [e]; ring)⟩
        · linarith
        · exact ⟨sub_left_inj.1 ((q0 s w).trans
              (by rw [squeezeBy_of_abs_le (by norm_num) _ h]; ring)),
            (q2 s w).trans (by rw [squeezeBy_of_abs_le (by norm_num) _ h']; ring)⟩
      fin_cases i
      exacts [h02.1, q1 s w, h02.2]
    ext i; exact hz i
  · rw [q0]; nlinarith [b0 s v hv, (hτm s v).1]
  · rw [q2]; nlinarith [b2 s v hv, (hτm s v).1]
  · have e : τ 1 v = 1 := by
      simp [τ, unitClamp_of_one_le, show 1 ≤ v 1 - 45 / 2 by linarith]
    have := b0 1 v hv
    rw [e] at this
    rw [q0, e]
    linarith
  · have e : τ 1 v = 1 := by
      simp [τ, unitClamp_of_one_le, show 1 ≤ v 1 - 45 / 2 by linarith]
    have := b2 1 v hv
    rw [e] at this
    rw [q2, e]
    linarith

/-- **The motion that keeps the cones.** -/
theorem exists_coneFixedMove {F : ℝ → E ≃ₜ E} (hc : Continuous fun q : ℝ × E => F q.1 q.2)
    (h0 : ∀ w, F 0 w = w) (hy : ∀ t w, F t w 1 = w 1)
    (hfix : ∀ t, ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → F t w = w) :
    ∃ G : E ≃ₜ E, (∀ w, G w 1 = w 1) ∧
      (∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| ∨ 24 ≤ w 1 → G w = w) ∧
      (∀ w : E, 383 / 16 < w 1 → w ∉ modelCone 1 → G w = w) ∧
      (∀ k, G '' modelCone k = modelCone k ∧ G '' modelConeBoundary k = modelConeBoundary k) ∧
      (∀ w : E, w 1 ≤ 383 / 16 → InColumns w → InColumns (F 1 w) → G w = F 1 w) ∧
      ∃ Φ : ℝ → E ≃ₜ E, (Continuous fun q : ℝ × E => Φ q.1 q.2) ∧ (∀ w, Φ 0 w = w) ∧
        (∀ t w, Φ t w 1 = w 1) ∧
        (∀ t, ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → Φ t w = w) ∧
        (∀ w : E, w 1 ≤ 383 / 16 → Φ 1 w = G w) ∧
        ∀ t w, InColumns w → InColumns (F 1 w) → |w 0 - 16| < 6 / 5 →
          Φ t w = F (unitClamp (2 * t)) w := by
  obtain ⟨Q', hQc, hQc', hQneg, hQy', hQfix', hQu', hQz', hQnarrow⟩ := exists_squeeze
  set Q := Q' 1 with hQ
  set G₀ := F 1 with hG₀
  have hQy := hQy' 1
  have hQfix := hQfix' 1
  have hQu := hQu' 1
  have hQz := hQz' 1
  set G₁ := (Q.symm.trans G₀).trans Q with hG₁
  have hy₁ : ∀ w, G₁ w 1 = w 1 := fun w => by
    simp only [hG₁, hQ, hG₀, Homeomorph.trans_apply, hQy', hy]
    conv_rhs => rw [← Q.apply_symm_apply w, hQy]
  have fix₁ : ∀ w : E, (6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| ∨ 47 / 2 ≤ w 1 ∧
      (242 / 10000 ≤ |w 0 - 16| ∨ 282 / 10000 ≤ |w 2|)) → G₁ w = w := fun w hw => by
    obtain ⟨v, rfl⟩ := Q.surjective w
    simp only [hG₁, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [hG₀, hfix]
    by_contra! h
    obtain ⟨hu, hz⟩ := h
    rw [hQ, hQy'] at hw
    rcases hw with h | h | ⟨h, h' | h'⟩
    · linarith [hQu v hu]
    · linarith [hQz v hz]
    · linarith [(hQnarrow v h).1 hu]
    · linarith [(hQnarrow v h).2 hz]
  have bound : ∀ (g : E ≃ₜ E), (∀ w, g w 1 = w 1) →
      (∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → g w = w) → ∀ w i, |g w i - w i| ≤ 18 := by
    intro g gy gfix w i
    by_cases h : 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2|
    · rw [gfix w h]; simp
    have h' : ¬(6 / 5 ≤ |g w 0 - 16| ∨ 9 ≤ |g w 2|) := fun h' =>
      h (g.injective (gfix (g w) h') ▸ h')
    push Not at h h'
    obtain ⟨a, b⟩ := abs_lt.1 h.1
    obtain ⟨a', b'⟩ := abs_lt.1 h'.1
    obtain ⟨c, d⟩ := abs_lt.1 h.2
    obtain ⟨c', d'⟩ := abs_lt.1 h'.2
    fin_cases i
    · simp; rw [abs_le]; constructor <;> linarith
    · simp [gy w]
    · simp; rw [abs_le]; constructor <;> linarith
  have fix₂ : ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → G₁ w = w := fun w h =>
    fix₁ w (h.imp_right .inl)
  have hy₁' : ∀ w, G₁.symm w 1 = w 1 := fun w => by
    conv_rhs => rw [← G₁.apply_symm_apply w, hy₁]
  have fix₂' : ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → G₁.symm w = w := fun w h => by
    rw [Homeomorph.symm_apply_eq, fix₂ w h]
  let G : E ≃ₜ E :=
    { toFun := coneScaled G₁
      invFun := coneScaled G₁.symm
      left_inv := fun w => by
        rw [coneScaled_comp hy₁, G₁.symm_comp_self, coneScaled_id]
      right_inv := fun w => by
        rw [coneScaled_comp hy₁', G₁.self_comp_symm, coneScaled_id]
      continuous_toFun := continuous_coneScaled G₁.continuous (bound G₁ hy₁ fix₂)
      continuous_invFun := continuous_coneScaled G₁.symm.continuous (bound G₁.symm hy₁' fix₂') }
  have hG : ∀ w, G w = coneScaled G₁ w := fun _ => rfl
  have hGy : ∀ w, G w 1 = w 1 := fun w => by simp [hG, coneScaled, hy₁, scaleDown]
  have still : ∀ w : E, coneShare (w 1) = 0 ∨ G₁ (scaleDown w) = scaleDown w → G w = w :=
    fun w h => by
      rcases h with h | h <;> simp [hG, coneScaled, h]
  have far : ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → G w = w := fun w h => by
    refine still w (or_iff_not_imp_left.2 fun h0 => fix₂ _ ?_)
    have hs := coneShare_mem (w 1)
    have pos := hs.1.lt_of_ne' h0
    refine h.imp ?_ ?_ <;> intro h <;>
      simp only [scaleDown, Matrix.cons_val_zero, Matrix.cons_val, add_sub_cancel_left, abs_div,
        abs_of_pos pos] <;>
      exact h.trans (le_div_self (abs_nonneg _) pos hs.2)
  have outside : ∀ w : E, 383 / 16 < w 1 → w ∉ modelCone 1 → G w = w := fun w hw hn => by
    refine still w (or_iff_not_imp_left.2 fun h0 => fix₁ _ (.inr (.inr ⟨?_, ?_⟩)))
    · simp only [scaleDown, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    by_contra! h
    simp only [scaleDown, Matrix.cons_val_zero, Matrix.cons_val, add_sub_cancel_left, abs_div,
      abs_of_pos ((coneShare_mem (w 1)).1.lt_of_ne' h0)] at h
    have pos := (coneShare_mem (w 1)).1.lt_of_ne' h0
    rw [div_lt_iff₀ pos, div_lt_iff₀ pos] at h
    have := coneShare_sq_le hw hn h0
    nlinarith [sq_abs (w 0 - 16), sq_abs (w 2), abs_nonneg (w 0 - 16), abs_nonneg (w 2),
      mul_self_lt_mul_self (abs_nonneg _) h.1, mul_self_lt_mul_self (abs_nonneg _) h.2]
  have shrink : ∀ s w, (∀ g : E ≃ₜ E, (∀ v, 6 / 5 ≤ |v 0 - 16| ∨ 9 ≤ |v 2| → g v = v) →
      (6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2|) → Q' s (g ((Q' s).symm w)) = w) := fun s w g hg hw => by
    rw [hg, Homeomorph.apply_symm_apply]
    by_contra! h
    obtain ⟨hu, hz⟩ := h
    have e := (Q' s).apply_symm_apply w
    rcases hw with hw | hw
    · have := hQu' s _ hu; rw [e] at this; linarith
    · have := hQz' s _ hz; rw [e] at this; linarith
  refine ⟨G, hGy, fun w hw => ?_, outside, fun k => ?_, fun w hw hc hc' => ?_,
    fun t => ((Q' (2 * t - 1)).symm.trans (F (unitClamp (2 * t)))).trans (Q' (2 * t - 1)),
    ?_, fun w => ?_, fun t w => ?_, fun t w hw => shrink _ w _ (hfix _) hw, fun w hw => ?_,
    fun t w hc hc' hu => ?_⟩
  · rcases hw with h | h | h
    · exact far w (.inl h)
    · exact far w (.inr h)
    · exact still w (.inl (unitClamp_of_nonpos (by linarith)))
  · have hcone : G '' modelCone k = modelCone k := by
      have hk : ∀ w, w ∈ modelCone k ↔ G w ∈ modelCone k := by
        rcases eq_or_ne k 1 with rfl | hk
        · intro w
          rcases le_or_gt (w 1) (383 / 16) with h | h
          · simp only [mem_modelCone_iff, hGy, not_lt.2 h, false_and, and_false]
          by_cases hm : w ∈ modelCone 1
          · refine iff_of_true hm (by_contra fun hn => ?_)
            have := G.injective (outside (G w) (by rwa [hGy]) hn)
            exact hn (by rwa [this])
          · rw [outside w h hm]
        · intro w
          have hfar : ∀ v : E, v ∈ modelCone k → G v = v := fun v hv => by
            refine far v (.inl ?_)
            have h1 := ((mem_modelCone_iff k v).1 hv).1
            have h2 : |v 0 - 16 * ((k : ℕ) : ℝ)| ≤ 3 / 80 :=
              abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
            obtain ⟨a, b⟩ := abs_le.1 h2
            rw [le_abs]
            fin_cases k <;> simp at hk a b <;> first | (left; linarith) | (right; linarith)
          refine ⟨fun h => by rwa [hfar w h], fun h => ?_⟩
          have := G.injective (hfar _ h)
          rwa [this] at h
      refine Subset.antisymm (image_subset_iff.2 fun w hw => (hk w).1 hw) fun w hw => ?_
      exact ⟨G.symm w, (hk _).2 (by rwa [G.apply_symm_apply]), G.apply_symm_apply w⟩
    refine ⟨hcone, ?_⟩
    rw [modelConeBoundary_eq_sdiff, image_sdiff G.injective, G.image_closure, hcone]
  · rw [hG, coneScaled_of_le _ hw]
    rcases le_or_gt (6 / 5) |w 0 - 16| with h | h
    · rw [fix₂ w (.inl h), hG₀, hfix 1 w (.inl h)]
    have h' : |G₀ w 0 - 16| < 6 / 5 := by
      by_contra! h'
      rw [G₀.injective (hfix 1 _ (.inl h'))] at h'
      linarith
    simp only [hG₁, Homeomorph.trans_apply]
    rw [show Q.symm w = w by rw [Homeomorph.symm_apply_eq, hQfix w hc h], hQfix _ hc' h']
  · have l : Continuous fun q : ℝ × E => 2 * q.1 - 1 := by fun_prop
    exact hQc.comp (l.prodMk (hc.comp ((continuous_unitClamp.comp (by fun_prop)).prodMk
      (hQc'.comp (l.prodMk continuous_snd)))))
  · simp only [Homeomorph.trans_apply, mul_zero, unitClamp_of_nonpos (le_refl (0 : ℝ)), h0,
      Homeomorph.apply_symm_apply]
  · simp only [Homeomorph.trans_apply, hQy', hy]
    conv_rhs => rw [← (Q' (2 * t - 1)).apply_symm_apply w, hQy']
  · rw [hG, coneScaled_of_le _ hw]
    norm_num [hG₁, hQ, hG₀, unitClamp_of_one_le]
  · have hfixed := fun s => hQfix' s w hc hu
    simp only [Homeomorph.trans_apply]
    rw [show (Q' (2 * t - 1)).symm w = w by rw [Homeomorph.symm_apply_eq, hfixed]]
    rcases le_or_gt (2 * t - 1) 0 with h | h
    · have e : ∀ v, Q' (2 * t - 1) v = v := fun v => hQneg _ h v
      rw [e]
    · rw [unitClamp_of_one_le (show 1 ≤ 2 * t by linarith)]
      refine hQfix' _ _ hc' ?_
      by_contra! h'
      rw [(F 1).injective (hfix 1 _ (.inl h'))] at h'
      linarith

end Canon.CraneYetter

end

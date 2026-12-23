/-
Flat curves crossing a box as graphs, with a tilted circle over the axis of the box, are in clasp
position.
-/
import Canon.Lemmas.Diagram.ClaspStrands

/-!
# The clasp position of a tilted circle and flat strands

Let a link of `ℝ³` consist of curves in the plane `z = 0` and of the tilted circle
`θ ↦ (xc + r cos θ, y₀ + κ r sin θ, r sin θ)`, whose vertical projection is an ellipse with the
axis `[xc - r, xc + r] × {y₀}`.  If the flat curves are in strand position in a box around this
axis (`Diagram.ClaspPosition.IsStrandPosition`) and the ellipse is thin enough, the link is in
clasp position (`Diagram.ClaspPosition.exists_isClaspLink`): each strand passes once under the
upper half of the tilted circle and once over its lower half.
-/

open scoped Manifold ContDiff Topology

open Set Real

noncomputable section

namespace Diagram

namespace ClaspPosition

variable {n k : ℕ}

/-- **Strands under a tilted circle are in clasp position.** -/
theorem exists_isClaspLink
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    {xc r y₀ η κ M m : ℝ} {st : Fin k → Fin n} {f : Fin k → ℝ → ℝ} {ε : Fin k → ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hM : 0 ≤ M) (hm : 0 < m) (hκr : κ * r < η)
    (hK : (κ * M * r) ^ 2 < m * (2 * r - m))
    (hflat : ∀ i θ, L (Fin.castSucc i) θ 2 = 0)
    (hclasp : ∀ θ, L (Fin.last n) θ = !₂[xc + r * cos θ, y₀ + κ * (r * sin θ), r * sin θ])
    (h : IsStrandPosition (fun i θ => L (Fin.castSucc i) θ 0) (fun i θ => L (Fin.castSucc i) θ 1)
      (xc - r) (xc + r) y₀ η k st f M ε)
    (hmargin : ∀ j, ∀ y ∈ Icc (y₀ - η) (y₀ + η), xc - r + m ≤ f j y ∧ f j y ≤ xc + r - m) :
    ∃ (st₂ : Fin (2 * k) → Fin (n + 1)) (a b : Fin (2 * k) → ℝ),
      IsClaspLink L k (Fin.last n) st₂ a b ∧
        ∀ i, (∃ c, st₂ c = Fin.castSucc i) ↔ ∃ j, st j = i := by
  have hκr0 : 0 ≤ κ * r := mul_nonneg hκ.le hr.le
  have hη : 0 < η := lt_of_le_of_lt hκr0 hκr
  have hc0 : 0 ≤ κ * M := mul_nonneg hκ.le hM
  have hy : ∀ θ, y₀ + κ * (r * sin θ) ∈ Icc (y₀ - η) (y₀ + η) := fun θ =>
    ordinate_mem hr hκ.le hκr.le θ
  have hy₀ : y₀ ∈ Icc (y₀ - η) (y₀ + η) := ⟨by linarith, by linarith⟩
  -- the coordinates of the tilted circle
  have hc0' : ∀ θ, L (Fin.last n) θ 0 = xc + r * cos θ := fun θ => by rw [hclasp]; rfl
  have hc1' : ∀ θ, L (Fin.last n) θ 1 = y₀ + κ * (r * sin θ) := fun θ => by rw [hclasp]; rfl
  have hc2' : ∀ θ, L (Fin.last n) θ 2 = r * sin θ := fun θ => by rw [hclasp]; rfl
  have hd0 : ∀ θ, deriv (L (Fin.last n)) θ 0 = -(r * sin θ) := by
    intro θ
    refine (hasDerivAt_coord L _ θ 0).unique ?_
    rw [funext hc0']
    simpa using ((hasDerivAt_cos θ).const_mul r).const_add xc
  have hd1 : ∀ θ, deriv (L (Fin.last n)) θ 1 = κ * (r * cos θ) := by
    intro θ
    refine (hasDerivAt_coord L _ θ 1).unique ?_
    rw [funext hc1']
    exact (((hasDerivAt_sin θ).const_mul r).const_mul κ).const_add y₀
  -- the points of the ellipse on the graphs
  set On : Fin k → ℝ → Prop := fun j θ => xc + r * cos θ = f j (y₀ + κ * (r * sin θ)) with hOn
  have hu : ∀ j θ, On j θ → |r * cos θ| ≤ r - m := by
    intro j θ hθ
    have h1 := hmargin j _ (hy θ)
    rw [← hθ] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hcirc : ∀ θ : ℝ, (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := fun θ => by
    nlinarith [sin_sq_add_cos_sq θ]
  have key : ∀ j j' θ θ', On j θ → On j' θ' → 0 < sin θ * sin θ' →
      (j = j' → cos θ = cos θ' ∧ sin θ = sin θ') ∧ (j < j' → cos θ < cos θ') := by
    intro j j' θ θ' hθ hθ' hsin
    have hv : 0 < r * sin θ * (r * sin θ') := by nlinarith [mul_pos hr hr]
    have e : y₀ + κ * (r * sin θ) - (y₀ + κ * (r * sin θ')) = κ * (r * sin θ - r * sin θ') := by
      ring
    constructor
    · rintro rfl
      have hL : |r * cos θ - r * cos θ'| ≤ κ * M * |r * sin θ - r * sin θ'| := by
        have h1 := h.lipschitz j _ (hy θ) _ (hy θ')
        rw [← hθ, ← hθ', e, abs_mul, abs_of_pos hκ] at h1
        have e' : xc + r * cos θ - (xc + r * cos θ') = r * cos θ - r * cos θ' := by ring
        rw [e'] at h1
        linarith
      obtain ⟨h1, h2⟩ := eq_of_abs_sub_le hr hc0 hK (hcirc θ) (hcirc θ') (hu j θ hθ)
        (hu j θ' hθ') hv hL
      exact ⟨mul_left_cancel₀ hr.ne' h1, mul_left_cancel₀ hr.ne' h2⟩
    · intro hjj
      by_contra hcon
      push Not at hcon
      refine not_abs_sub_lt hr hc0 hK (hcirc θ) (hcirc θ') (hu j θ hθ) (hu j' θ' hθ') hv ?_
      have h1 := h.lipschitz j _ (hy θ) _ (hy θ')
      have h2 : f j (y₀ + κ * (r * sin θ')) < f j' (y₀ + κ * (r * sin θ')) :=
        h.strictMono _ (hy θ') hjj
      rw [← hθ, e, abs_mul, abs_of_pos hκ] at h1
      rw [← hθ'] at h2
      have h3 := le_abs_self (xc + r * cos θ - f j (y₀ + κ * (r * sin θ')))
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
  -- the parameters of the crossings
  have hup : ∀ j, ∃ θ ∈ Ioo 0 π, On j θ := fun j =>
    exists_upper hr hκ.le hκr.le (h.lipschitz j) (h.lt j y₀ hy₀).1 (h.lt j y₀ hy₀).2
  have hlow : ∀ j, ∃ θ ∈ Ioo π (2 * π), On j θ := fun j =>
    exists_lower hr hκ.le hκr.le (h.lipschitz j) (h.lt j y₀ hy₀).1 (h.lt j y₀ hy₀).2
  choose ap hap hapOn using hup
  choose am ham hamOn using hlow
  have hsp : ∀ j, 0 < sin (ap j) := fun j => sin_pos_of_pos_of_lt_pi (hap j).1 (hap j).2
  have hsm : ∀ j, sin (am j) < 0 := fun j => by
    have h1 := sin_neg_of_neg_of_neg_pi_lt (x := am j - 2 * π) (by linarith [(ham j).2])
      (by linarith [(ham j).1])
    rwa [sin_sub_two_pi] at h1
  have hbpe : ∀ j, ∃ θ, L (Fin.castSucc (st j)) θ 0 = f j (y₀ + κ * (r * sin (ap j))) ∧
      L (Fin.castSucc (st j)) θ 1 = y₀ + κ * (r * sin (ap j)) := fun j => h.exists_eq j _ (hy _)
  have hbme : ∀ j, ∃ θ, L (Fin.castSucc (st j)) θ 0 = f j (y₀ + κ * (r * sin (am j))) ∧
      L (Fin.castSucc (st j)) θ 1 = y₀ + κ * (r * sin (am j)) := fun j => h.exists_eq j _ (hy _)
  choose bp hbp0 hbp1 using hbpe
  choose bm hbm0 hbm1 using hbme
  -- the crossings in their order along the tilted circle
  set jOf : Fin (2 * k) → Fin k := fun p =>
    ⟨if p.val < k then k - 1 - p.val else p.val - k, by have := p.2; split_ifs <;> omega⟩ with hjOf
  set a : Fin (2 * k) → ℝ := fun p => if p.val < k then ap (jOf p) else am (jOf p) with ha
  set b : Fin (2 * k) → ℝ := fun p => if p.val < k then bp (jOf p) else bm (jOf p) with hb
  set st₂ : Fin (2 * k) → Fin (n + 1) := fun p => Fin.castSucc (st (jOf p)) with hst₂
  have hjOf_lt : ∀ p : Fin (2 * k), p.val < k → (jOf p).val = k - 1 - p.val := fun p hp => by
    simp [hjOf, hp]
  have hjOf_ge : ∀ p : Fin (2 * k), ¬ p.val < k → (jOf p).val = p.val - k := fun p hp => by
    simp [hjOf, hp]
  have hOnA : ∀ p, On (jOf p) (a p) := by
    intro p
    by_cases hp : p.val < k
    · simp only [ha, if_pos hp]
      exact hapOn _
    · simp only [ha, if_neg hp]
      exact hamOn _
  have hsinA : ∀ p : Fin (2 * k), (p.val < k → 0 < sin (a p)) ∧ (¬ p.val < k → sin (a p) < 0) := by
    intro p
    constructor
    · intro hp
      simp only [ha, if_pos hp]
      exact hsp _
    · intro hp
      simp only [ha, if_neg hp]
      exact hsm _
  have hA : ∀ p : Fin (2 * k), (p.val < k → a p ∈ Ioo 0 π) ∧
      (¬ p.val < k → a p ∈ Ioo π (2 * π)) := by
    intro p
    constructor
    · intro hp
      simp only [ha, if_pos hp]
      exact hap _
    · intro hp
      simp only [ha, if_neg hp]
      exact ham _
  have hb0 : ∀ p, L (st₂ p) (b p) 0 = xc + r * cos (a p) := by
    intro p
    have := hOnA p
    by_cases hp : p.val < k
    · simp only [ha, hb, if_pos hp] at this ⊢
      rw [hbp0, this]
    · simp only [ha, hb, if_neg hp] at this ⊢
      rw [hbm0, this]
  have hb1 : ∀ p, L (st₂ p) (b p) 1 = y₀ + κ * (r * sin (a p)) := by
    intro p
    by_cases hp : p.val < k
    · simp only [ha, hb, if_pos hp]
      rw [hbp1]
    · simp only [ha, hb, if_neg hp]
      rw [hbm1]
  have hsin_ne : ∀ p, sin (a p) ≠ 0 := fun p => by
    by_cases hp : p.val < k
    · exact ((hsinA p).1 hp).ne'
    · exact ((hsinA p).2 hp).ne
  -- every common point of the ellipse and a flat curve is one of the crossings
  have cross : ∀ s i t, vertProj (L (Fin.last n) s) = vertProj (L (Fin.castSucc i) t) →
      ∃ c, SameParam (Fin.last n) (Fin.last n) s (a c) ∧
        SameParam (Fin.castSucc i) (st₂ c) t (b c) := by
    intro s i t he
    rw [vertProj_eq_vertProj_iff] at he
    have h0 : L (Fin.castSucc i) t 0 = xc + r * cos s := by rw [← he.1, hc0']
    have h1 : L (Fin.castSucc i) t 1 = y₀ + κ * (r * sin s) := by rw [← he.2, hc1']
    obtain ⟨j, rfl, hj⟩ := h.eq_of_mem i t
      (by
        show L (Fin.castSucc i) t 0 ∈ Icc (xc - r) (xc + r)
        rw [h0]
        constructor <;> nlinarith [neg_one_le_cos s, cos_le_one s])
      (by
        show L (Fin.castSucc i) t 1 ∈ Icc (y₀ - η) (y₀ + η)
        rw [h1]
        exact hy s)
    have hOns : On j s := by
      show xc + r * cos s = f j (y₀ + κ * (r * sin s))
      rw [← h0, ← h1]
      exact hj
    have hsin0 : sin s ≠ 0 := by
      intro hs0
      have hlt := h.lt j y₀ hy₀
      have e : xc + r * cos s = f j y₀ := by
        have := hOns
        simp only [hOn, hs0, mul_zero, add_zero] at this
        exact this
      have hcs : (cos s - 1) * (cos s + 1) = 0 := by nlinarith [sin_sq_add_cos_sq s]
      rcases mul_eq_zero.1 hcs with hc | hc
      · have : cos s = 1 := by linarith
        rw [this] at e
        linarith [hlt.2]
      · have : cos s = -1 := by linarith
        rw [this] at e
        linarith [hlt.1]
    have fin : ∀ c : Fin (2 * k), jOf c = j → 0 < sin s * sin (a c) →
        SameParam (Fin.last n) (Fin.last n) s (a c) ∧
          SameParam (Fin.castSucc (st j)) (st₂ c) t (b c) := by
      intro c hjc hss
      obtain ⟨e1, e2⟩ := (key j (jOf c) s (a c) hOns (hOnA c) hss).1 hjc.symm
      refine ⟨⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e1 e2⟩, ?_⟩
      have hpt : L (Fin.castSucc (st j)) t = L (st₂ c) (b c) := by
        refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
        · rw [vertProj_eq_vertProj_iff]
          exact ⟨by rw [h0, hb0, e1], by rw [h1, hb1, e2]⟩
        · rw [hflat]
          exact (hflat _ _).symm
      exact L.injective hpt
    rcases lt_or_gt_of_ne hsin0 with hneg | hpos
    · have hc : ¬ (⟨k + j.val, by have := j.2; omega⟩ : Fin (2 * k)).val < k := by
        simp
      refine ⟨⟨k + j.val, by have := j.2; omega⟩, fin _ ?_ (mul_pos_of_neg_of_neg hneg
        ((hsinA _).2 hc))⟩
      ext
      rw [hjOf_ge _ hc]
      simp
    · have hc : (⟨k - 1 - j.val, by have := j.2; omega⟩ : Fin (2 * k)).val < k := by
        have := j.2
        simp only
        omega
      refine ⟨⟨k - 1 - j.val, by have := j.2; omega⟩, fin _ ?_ (mul_pos hpos ((hsinA _).1 hc))⟩
      ext
      rw [hjOf_lt _ hc]
      have := j.2
      simp only
      omega
  -- the strand of the crossing `c`
  have hrev : ∀ c : Fin (2 * k), jOf (Fin.rev c) = jOf c := by
    intro c
    have := c.2
    ext
    by_cases hc : c.val < k
    · have hc' : ¬ (Fin.rev c).val < k := by rw [Fin.val_rev]; omega
      rw [hjOf_lt _ hc, hjOf_ge _ hc', Fin.val_rev]
      omega
    · have hc' : (Fin.rev c).val < k := by rw [Fin.val_rev]; omega
      rw [hjOf_ge _ hc, hjOf_lt _ hc', Fin.val_rev]
      omega
  have hrev_lt : ∀ c : Fin (2 * k), (Fin.rev c).val < k ↔ ¬ c.val < k := by
    intro c
    have := c.2
    rw [Fin.val_rev]
    omega
  -- the tangent of a strand at a crossing
  have htan : ∀ c : Fin (2 * k),
      0 < ε (jOf c) * deriv (L (st₂ c)) (b c) 1 ∧
        |κ * (r * cos (a c)) * deriv (L (st₂ c)) (b c) 0| <
          |r * sin (a c)| * |deriv (L (st₂ c)) (b c) 1| := by
    intro c
    have hx : L (st₂ c) (b c) 0 ∈ Icc (xc - r + m) (xc + r - m) := by
      rw [hb0, hOnA c]
      exact hmargin _ _ (hy _)
    have hyy : L (st₂ c) (b c) 1 ∈ Ioo (y₀ - η) (y₀ + η) := by
      rw [hb1]
      have h1 := neg_one_le_sin (a c)
      have h2 := sin_le_one (a c)
      constructor <;> nlinarith
    have hT1 : 0 < ε (jOf c) * deriv (L (st₂ c)) (b c) 1 := by
      have h1 := h.deriv_pos (jOf c) (b c) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨hyy.1.le, hyy.2.le⟩
      rwa [(hasDerivAt_coord L (st₂ c) (b c) 1).deriv] at h1
    refine ⟨hT1, ?_⟩
    have hT0 : |deriv (L (st₂ c)) (b c) 0| ≤ M * |deriv (L (st₂ c)) (b c) 1| := by
      refine abs_deriv_le_of_eventually (hasDerivAt_coord L (st₂ c) (b c) 0)
        (hasDerivAt_coord L (st₂ c) (b c) 1) ?_
      have hcx := (hasDerivAt_coord L (st₂ c) (b c) 0).continuousAt
      have hcy := (hasDerivAt_coord L (st₂ c) (b c) 1).continuousAt
      filter_upwards [hcx.eventually (Ioo_mem_nhds (show xc - r < L (st₂ c) (b c) 0 by
          linarith [hx.1]) (show L (st₂ c) (b c) 0 < xc + r by linarith [hx.2])),
        hcy.eventually (Ioo_mem_nhds hyy.1 hyy.2)] with θ hθx hθy
      obtain ⟨j', hj', hfj⟩ := h.eq_of_mem (st (jOf c)) θ ⟨hθx.1.le, hθx.2.le⟩ ⟨hθy.1.le, hθy.2.le⟩
      obtain ⟨j'', hj'', hfj'⟩ := h.eq_of_mem (st (jOf c)) (b c) ⟨by linarith [hx.1], by
        linarith [hx.2]⟩ ⟨hyy.1.le, hyy.2.le⟩
      have e1 : j' = jOf c := (h.injective hj').symm
      have e2 : j'' = jOf c := (h.injective hj'').symm
      subst e1
      rw [e2] at hfj'
      show |L (st₂ c) θ 0 - L (st₂ c) (b c) 0| ≤ M * |L (st₂ c) θ 1 - L (st₂ c) (b c) 1|
      have hfj1 : L (st₂ c) θ 0 = f (jOf c) (L (st₂ c) θ 1) := hfj
      have hfj2 : L (st₂ c) (b c) 0 = f (jOf c) (L (st₂ c) (b c) 1) := hfj'
      rw [hfj1, hfj2]
      exact h.lipschitz _ _ ⟨hθy.1.le, hθy.2.le⟩ _ ⟨hyy.1.le, hyy.2.le⟩
    have hv : κ * M * r < |r * sin (a c)| := by
      refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
      rw [sq_abs]
      have h1 := hu _ _ (hOnA c)
      have h2 := hcirc (a c)
      nlinarith [abs_le.1 h1]
    have hT1' : 0 < |deriv (L (st₂ c)) (b c) 1| := by
      refine abs_pos.2 fun h0 => ?_
      rw [h0, mul_zero] at hT1
      exact lt_irrefl _ hT1
    have hcos : |cos (a c)| ≤ 1 := abs_cos_le_one _
    calc |κ * (r * cos (a c)) * deriv (L (st₂ c)) (b c) 0|
        = κ * r * |cos (a c)| * |deriv (L (st₂ c)) (b c) 0| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hr]
          ring
      _ ≤ κ * r * 1 * (M * |deriv (L (st₂ c)) (b c) 1|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcos hκr0) hT0 (abs_nonneg _) (by positivity)
      _ = κ * M * r * |deriv (L (st₂ c)) (b c) 1| := by ring
      _ < |r * sin (a c)| * |deriv (L (st₂ c)) (b c) 1| := mul_lt_mul_of_pos_right hv hT1'
  have hdet : ∀ c : Fin (2 * k),
      planeDet (vertProj (deriv (L (Fin.last n)) (a c))) (vertProj (deriv (L (st₂ c)) (b c))) =
        -(r * sin (a c)) * deriv (L (st₂ c)) (b c) 1 -
          κ * (r * cos (a c)) * deriv (L (st₂ c)) (b c) 0 := by
    intro c
    rw [planeDet_vertProj, hd0, hd1]
  have hpos : ∀ c : Fin (2 * k),
      0 < planeDet (vertProj (deriv (L (Fin.last n)) (a c)))
          (vertProj (deriv (L (st₂ c)) (b c))) ↔ sin (a c) * ε (jOf c) < 0 := by
    intro c
    obtain ⟨hT1, hB⟩ := htan c
    rw [hdet, (det_sign hB).1]
    rcases h.sign (jOf c) with he | he
    · rw [he, one_mul] at hT1
      rw [he, mul_one]
      constructor
      · intro h1
        by_contra h2
        push Not at h2
        nlinarith [mul_nonneg (mul_nonneg hr.le h2) hT1.le]
      · intro h1
        nlinarith [mul_pos (mul_pos hr (neg_pos.2 h1)) hT1]
    · rw [he] at hT1
      rw [he]
      constructor
      · intro h1
        by_contra h2
        push Not at h2
        have h3 : sin (a c) ≤ 0 := by linarith
        nlinarith [mul_nonneg (mul_nonneg hr.le (neg_nonneg.2 h3)) (by linarith : (0:ℝ) ≤
          -deriv (L (st₂ c)) (b c) 1)]
      · intro h1
        have h3 : 0 < sin (a c) := by linarith
        nlinarith [mul_pos (mul_pos hr h3) (by linarith : (0:ℝ) < -deriv (L (st₂ c)) (b c) 1)]
  refine ⟨st₂, a, b, ⟨?_, fun c => (Fin.castSucc_lt_last _).ne, fun c => ?_, fun c c' hcc => ?_,
    ?_, fun c c' => ?_, fun c => ?_, ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩, fun i => ?_⟩
  · -- the projection is immersed
    intro i t
    induction i using Fin.lastCases with
    | last =>
      rw [Ne, vertProj_eq_zero_iff, hd0, hd1]
      rintro ⟨h0, h1⟩
      have h0' : sin t = 0 := by
        rcases mul_eq_zero.1 (neg_eq_zero.1 h0) with h | h
        · exact absurd h hr.ne'
        · exact h
      have h1' : cos t = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd h hκ.ne'
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hr.ne'
          · exact h
      have := sin_sq_add_cos_sq t
      rw [h0', h1'] at this
      norm_num at this
    | cast i =>
      intro hv
      rw [vertProj_eq_zero_iff] at hv
      apply L.deriv_ne_zero (Fin.castSucc i) t
      have h2 : deriv (L (Fin.castSucc i)) t 2 = 0 := by
        refine (hasDerivAt_coord L _ t 2).unique ?_
        rw [funext (hflat i)]
        exact hasDerivAt_const t (0 : ℝ)
      ext j
      fin_cases j
      · exact hv.1
      · exact hv.2
      · exact h2
  · -- the two crossings of a strand
    show Fin.castSucc (st (jOf (Fin.rev c))) = Fin.castSucc (st (jOf c))
    rw [hrev]
  · have hj : jOf c = jOf c' := h.injective (Fin.castSucc_injective _ hcc)
    have hv := congrArg Fin.val hj
    have := c.2
    have := c'.2
    by_cases hc : c.val < k <;> by_cases hc' : c'.val < k
    · rw [hjOf_lt _ hc, hjOf_lt _ hc'] at hv
      left
      ext
      omega
    · rw [hjOf_lt _ hc, hjOf_ge _ hc'] at hv
      right
      ext
      rw [Fin.val_rev]
      omega
    · rw [hjOf_ge _ hc, hjOf_lt _ hc'] at hv
      right
      ext
      rw [Fin.val_rev]
      omega
    · rw [hjOf_ge _ hc, hjOf_ge _ hc'] at hv
      left
      ext
      omega
  · -- the order of the crossings along the tilted circle
    intro p p' hpp
    rw [Fin.lt_def] at hpp
    have := p'.2
    by_cases hp : p.val < k <;> by_cases hp' : p'.val < k
    · have hjj : jOf p' < jOf p := by
        rw [Fin.lt_def, hjOf_lt _ hp, hjOf_lt _ hp']
        omega
      have hcos := (key _ _ _ _ (hOnA p') (hOnA p) (mul_pos ((hsinA p').1 hp')
        ((hsinA p).1 hp))).2 hjj
      have h1 := (hA p).1 hp
      have h2 := (hA p').1 hp'
      by_contra hcon
      push Not at hcon
      exact absurd (strictAntiOn_cos.antitoneOn ⟨h2.1.le, h2.2.le⟩ ⟨h1.1.le, h1.2.le⟩ hcon)
        (not_le.2 hcos)
    · exact ((hA p).1 hp).2.trans ((hA p').2 hp').1
    · omega
    · have hjj : jOf p < jOf p' := by
        rw [Fin.lt_def, hjOf_ge _ hp, hjOf_ge _ hp']
        omega
      have hcos := (key _ _ _ _ (hOnA p) (hOnA p') (mul_pos_of_neg_of_neg ((hsinA p).2 hp)
        ((hsinA p').2 hp'))).2 hjj
      have h1 := (hA p).2 hp
      have h2 := (hA p').2 hp'
      by_contra hcon
      push Not at hcon
      have h3 := strictAntiOn_cos.antitoneOn (a := 2 * π - a p) (b := 2 * π - a p')
        ⟨by linarith [h1.2], by linarith [h1.1]⟩ ⟨by linarith [h2.2], by linarith [h2.1]⟩
        (by linarith)
      rw [cos_two_pi_sub, cos_two_pi_sub] at h3
      exact absurd h3 (not_le.2 hcos)
  · -- one period
    have h1 : a c < 2 * π := by
      by_cases hc : c.val < k
      · linarith [((hA c).1 hc).2, pi_pos]
      · exact ((hA c).2 hc).2
    have h2 : 0 < a c' := by
      by_cases hc : c'.val < k
      · exact ((hA c').1 hc).1
      · linarith [((hA c').2 hc).1, pi_pos]
    linarith
  · rw [vertProj_eq_vertProj_iff, hc0', hc1', hb0, hb1]
    exact ⟨rfl, rfl⟩
  · -- no other double points
    intro i j s t he hne
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        exfalso
        rw [vertProj_eq_vertProj_iff, hc0', hc1', hc0', hc1'] at he
        have e1 : cos s = cos t := mul_left_cancel₀ hr.ne' (by linarith [he.1])
        have e2 : sin s = sin t :=
          mul_left_cancel₀ hr.ne' (mul_left_cancel₀ hκ.ne' (by linarith [he.2]))
        exact hne ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e1 e2⟩
      | cast j =>
        obtain ⟨c, h1, h2⟩ := cross s j t he
        exact ⟨c, Or.inl ⟨h1, h2⟩⟩
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        obtain ⟨c, h1, h2⟩ := cross t i s he.symm
        exact ⟨c, Or.inr ⟨h1, h2⟩⟩
      | cast j =>
        exfalso
        exact hne (L.injective (eq_of_vertProj_eq_of_apply_two_eq he
          ((hflat i s).trans (hflat j t).symm)))
  · -- the heights
    rw [hc2', (show L (st₂ c) (b c) 2 = 0 from hflat _ _)]
    by_cases hc : c.val < k
    · have := (hsinA c).1 hc
      constructor
      · intro h1
        nlinarith
      · intro h1
        omega
    · have := (hsinA c).2 hc
      constructor
      · intro _
        omega
      · intro _
        nlinarith
  · rw [hdet]
    exact (det_sign (htan c).2).2
  · rw [hpos, hpos, hrev]
    by_cases hc : c.val < k
    · have h1 := (hsinA c).1 hc
      have h2 := (hsinA (Fin.rev c)).2 (fun h' => (hrev_lt c).1 h' hc)
      rcases h.sign (jOf c) with he | he <;> rw [he] <;> constructor <;> intro h3 <;> nlinarith
    · have h1 := (hsinA c).2 hc
      have h2 := (hsinA (Fin.rev c)).1 ((hrev_lt c).2 hc)
      rcases h.sign (jOf c) with he | he <;> rw [he] <;> constructor <;> intro h3 <;> nlinarith
  · -- the strands
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨jOf c, Fin.castSucc_injective _ hc⟩
    · rintro ⟨j, rfl⟩
      have hj := j.2
      have hc : (⟨k - 1 - j.val, by omega⟩ : Fin (2 * k)).val < k := by
        simp only
        omega
      refine ⟨⟨k - 1 - j.val, by omega⟩, ?_⟩
      show Fin.castSucc (st (jOf _)) = Fin.castSucc (st j)
      congr 2
      ext
      rw [hjOf_lt _ hc]
      simp only
      omega

end ClaspPosition

end Diagram

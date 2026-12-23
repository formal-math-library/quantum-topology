import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Word

/-!
# The plat of a symmetric union is a ribbon knot

Between the two half planes the turned arc passes through the ends at the places `0` and `1` and
crosses itself once in each of the two minima, with any wanted sign.  Joined with the traced word
this gives the plat of six strands of a symmetric union as the word of a ribbon knot.

## Main results

* `Canon.TwoBridgeRibbon.exists_isRibbonKnot_isSixPlatOf`
-/

noncomputable section

open Real Set
open scoped Manifold

namespace Canon.TwoBridgeRibbon

open BraidWord SurgeryDiagram BridgePlat SlicedTangle
open BraidGroup (left right)

variable {w : BraidWord 6} {j : Fin 6 → Fin 6} {b₁ b₃ σ : Bool} {K : Knot}
variable (ho : IsPathOrder w j)

/-- The places at the bottom of the two strands of a minimum. -/
theorem foot_turn {i : Fin 5} (hi : ¬ Even (i : ℕ))
    (hσ : ∀ t, t - turnTime (depthLength w) i ∈ Icc (0 : ℝ) 1 →
      place w j t = ((2 * turnPair w j i + 1 : ℝ) + if σ then turnStep w i t
        else 1 - turnStep w i t, 0)) :
    (foot₀ w (j i.castSucc) : ℕ) = 2 * turnPair w j i + (if σ then 0 else 1) ∧
      (foot₀ w (j i.succ) : ℕ) = 2 * turnPair w j i + (if σ then 1 else 0) := by
  have hD := depthLength_nonneg w
  have hu : depthLength w ∈ Icc 0 (depthLength w) := ⟨hD, le_rfl⟩
  obtain ⟨m₁, c₁⟩ := runTime_spec w i.castSucc hu
  obtain ⟨m₂, c₂⟩ := runTime_spec w i.succ hu
  have e₁ : runTime (depthLength w) (i.castSucc : Fin 6) (depthLength w) =
      turnTime (depthLength w) i := by simp [runTime, turnTime, hi]; ring
  have e₂ : runTime (depthLength w) (i.succ : Fin 6) (depthLength w) =
      turnTime (depthLength w) i + 1 := by simp [runTime, turnTime, hi, parity_simps]; ring
  have p₁ := hσ (turnTime (depthLength w) i) (by simp)
  have p₂ := hσ (turnTime (depthLength w) i + 1) (by simp)
  rw [← e₁, place_run w j _ m₁, strandAt_of_le_braidTime c₁.ge, e₁] at p₁
  rw [← e₂, place_run w j _ m₂, strandAt_of_le_braidTime c₂.ge, e₂] at p₂
  simp [turnStep, smoothTransition.zero, smoothTransition.one] at p₁ p₂
  cases σ <;> simp at p₁ p₂ ⊢ <;> constructor <;>
    first
      | (exact_mod_cast (show ((foot₀ w (j i.castSucc) : ℕ) : ℝ) = 2 * turnPair w j i + 1 by
          linarith))
      | (exact_mod_cast (show ((foot₀ w (j i.castSucc) : ℕ) : ℝ) = 2 * turnPair w j i by linarith))
      | (exact_mod_cast (show ((foot₀ w (j i.succ) : ℕ) : ℝ) = 2 * turnPair w j i + 1 by linarith))
      | (exact_mod_cast (show ((foot₀ w (j i.succ) : ℕ) : ℝ) = 2 * turnPair w j i by linarith))

include ho

/-- The two minima are on the pairs of places `2, 3` and `4, 5`. -/
theorem turnPair_minima :
    turnPair w j 1 = 1 ∧ turnPair w j 3 = 2 ∨ turnPair w j 1 = 2 ∧ turnPair w j 3 = 1 := by
  have hne := turn_eq_of_turnPair_eq ho (i := (1 : Fin 5)) (i' := 3) (by simp [parity_simps])
  have hinj : ∀ a b : Fin 6, a ≠ b → (foot₀ w (j a) : ℕ) ≠ foot₀ w (j b) := fun a b hab e =>
    hab (ho.bijective.1 ((Layer.bottom (Layer.ofWord w)).injective (Fin.ext e)))
  have e₁ : turnPair w j 1 = (foot₀ w (j 1) : ℕ) / 2 := by simp [turnPair]
  have e₃ : turnPair w j 3 = (foot₀ w (j 3) : ℕ) / 2 := by simp [turnPair, parity_simps]
  rw [e₁, e₃] at hne ⊢
  have : (foot₀ w (j 1) : ℕ) / 2 ≠ (foot₀ w (j 3) : ℕ) / 2 := fun h => by simpa using hne h
  have := hinj 1 0 (by decide); have := hinj 1 5 (by decide)
  have := hinj 3 0 (by decide); have := hinj 3 5 (by decide)
  have := ho.first; have := ho.last
  have := (foot₀ w (j 1)).isLt; have := (foot₀ w (j 3)).isLt
  omega

/-- The runs through the lower places. -/
theorem levelRun_length {q : Fin 6} {i : Fin 6} (h : (foot₀ w (j i) : ℕ) = q) :
    levelRun ho w.length q = i :=
  levelRun_eq ho (by rw [placeBefore_length]; exact Fin.ext h)

/-- The pairs of places at the top are joined by the maxima. -/
theorem exists_top (hK : IsTurnedKnot w j b₁ b₃ K) {a b : Fin 6} (ha : Even (a : ℕ))
    (hab : (b : ℕ) = a + 1) :
    levelUp ho 0 b = !levelUp ho 0 a ∧ ∀ σ, K.1.DirLeads (σ == levelUp ho 0 a)
      (levelPoint ho σ 0 a) (levelPoint ho σ 0 b) := by
  obtain ⟨i, hi⟩ : ∃ i, levelRun ho 0 a = i := ⟨_, rfl⟩
  have hji : j i = a := by
    have := placeBefore_levelRun ho 0 a
    rwa [hi, placeBefore_zero] at this
  have partner : ∀ i' : Fin 6, i' ≠ i → (j i' : ℕ) / 2 = (a : ℕ) / 2 → levelRun ho 0 b = i' := by
    intro i' hne hh
    refine levelRun_eq ho ?_
    rw [placeBefore_zero]
    have : (j i' : ℕ) ≠ a := fun h => hne (ho.bijective.1 ((Fin.ext h).trans hji.symm))
    obtain ⟨m, hm⟩ := ha
    exact Fin.ext (by simp; omega)
  have up : ∀ l : Fin 5, Even (l : ℕ) → runUp l.succ = !runUp l.castSucc := fun l hl => by
    fin_cases l <;> simp [parity_simps] at hl <;> rfl
  have flip : ∀ s u : Bool, (!(s == u)) = (s == !u) := by decide
  have first_end : ∀ l : Fin 5, Even (l : ℕ) → i = l.castSucc →
      (j l.succ : ℕ) / 2 = (a : ℕ) / 2 →
      levelUp ho 0 b = !levelUp ho 0 a ∧ ∀ σ, K.1.DirLeads (σ == levelUp ho 0 a)
        (levelPoint ho σ 0 a) (levelPoint ho σ 0 b) := by
    intro l hl e hh
    have hb := partner l.succ (e ▸ (Fin.castSucc_lt_succ (i := l)).ne') hh
    simp only [levelUp, levelPoint, hi, hb, e, Nat.cast_zero]
    exact ⟨up l hl, fun σ => hK.dirLeads_top ho σ hl⟩
  have last_end : ∀ l : Fin 5, Even (l : ℕ) → i = l.succ →
      (j l.castSucc : ℕ) / 2 = (a : ℕ) / 2 →
      levelUp ho 0 b = !levelUp ho 0 a ∧ ∀ σ, K.1.DirLeads (σ == levelUp ho 0 a)
        (levelPoint ho σ 0 a) (levelPoint ho σ 0 b) := by
    intro l hl e hh
    have hb := partner l.castSucc (e ▸ (Fin.castSucc_lt_succ (i := l)).ne) hh
    simp only [levelUp, levelPoint, hi, hb, e, Nat.cast_zero]
    refine ⟨by rw [up l hl, Bool.not_not], fun σ => ?_⟩
    have := (hK.dirLeads_top ho σ hl).symm
    rwa [flip, ← up l hl] at this
  have e0 := ho.max₀; have e2 := ho.max₂; have e4 := ho.max₄
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hji ⊢ <;>
    [exact first_end 0 (by decide) rfl (by rw [← hji]; exact e0.symm);
     exact last_end 0 (by decide) rfl (by rw [← hji]; exact e0);
     exact first_end 2 (by decide) rfl (by rw [← hji]; exact e2.symm);
     exact last_end 2 (by decide) rfl (by rw [← hji]; exact e2);
     exact first_end 4 (by decide) rfl (by rw [← hji]; exact e4.symm);
     exact last_end 4 (by decide) rfl (by rw [← hji]; exact e4)]

/-- The points of the top level are different. -/
theorem levelPoint_zero_injective (σ : Bool) : Function.Injective (levelPoint ho σ 0) := by
  intro a b h
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  simp [levelPoint, sheetPoint, drawnX_above] at hx
  refine (levelRun ho 0).injective (ho.bijective.1 (Fin.ext ?_))
  exact hx

/-- The points of the middle of a minimum, for the hand that makes the crossing `o`, and their
crossing. -/
theorem exists_window_pair (hK : IsTurnedKnot w j b₁ b₃ K) {i : Fin 5} (hi : ¬ Even (i : ℕ))
    (hσ : ∀ t, t - turnTime (depthLength w) i ∈ Icc (0 : ℝ) 1 →
      place w j t = ((2 * turnPair w j i + 1 : ℝ) + if σ then turnStep w i t
        else 1 - turnStep w i t, 0))
    {o : Bool} (hb : (if (i : ℕ) = 1 then b₁ else b₃) = (if σ then o else !o))
    {l r : Fin 6} (hl : (l : ℕ) = 2 * turnPair w j i) (hr : (r : ℕ) = 2 * turnPair w j i + 1) :
    ∃ xa xb : EuclideanSpace ℝ (Fin 3), levelUp ho w.length r = levelUp ho w.length l ∧
      (K.1.DirLeads (levelUp ho w.length l) (levelPoint ho false w.length l) xa ∧
        K.1.DirLeads (levelUp ho w.length l) xa (levelPoint ho true w.length r)) ∧
      (K.1.DirLeads (levelUp ho w.length r) (levelPoint ho false w.length r) xb ∧
        K.1.DirLeads (levelUp ho w.length r) xb (levelPoint ho true w.length l)) ∧
      groundPoint xa = ((2 * turnPair w j i + 3 / 2 : ℝ), 0) ∧ groundPoint xb = groundPoint xa ∧
      (if o then xb 2 < xa 2 else xa 2 < xb 2) ∧
      K.1.TurnsLeft (levelUp ho w.length l) (levelUp ho w.length r) xa xb ∧
      ∀ e, K.curve (halfParam w e (turnTime (depthLength w) i + 1 / 2)) = xa ∨
        K.curve (halfParam w e (turnTime (depthLength w) i + 1 / 2)) = xb := by
  obtain ⟨f₁, f₂⟩ := foot_turn hi hσ
  have hD := depthLength_nonneg w
  set t₀ := turnTime (depthLength w) i + 1 / 2
  obtain ⟨d, hd⟩ : ∃ d, decide ((i : ℕ) = 1) = d := ⟨_, rfl⟩
  have ht₀ : t₀ ∈ Icc 0 (totalTime (depthLength w)) := by
    fin_cases i <;> simp [parity_simps] at hi <;>
      simp [t₀, turnTime, totalTime] <;> constructor <;> linarith
  have hup : runUp i.castSucc = !d ∧ runUp i.succ = !d ∧ runSide i.castSucc = d ∧
      runSide i.succ = !d := by
    rw [← hd]
    fin_cases i <;> simp [parity_simps] at hi <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u₁, u₂, s₁, s₂⟩ := hup
  set e := !(d == σ) with he
  have spec := fun e => middle_spec (w := w) (j := j) b₁ b₃ e hi hσ
  have hcurve : ∀ e, K.curve (halfParam w e t₀) = _ := fun e => (hK e t₀ ht₀).trans (spec e).1
  have lead := fun e => hK.dirLeads_middle ho e hi
  simp only [hd] at spec hcurve
  refine ⟨K.curve (halfParam w e t₀), K.curve (halfParam w (!e) t₀), ?_⟩
  have runs : levelRun ho w.length l = (if σ then i.castSucc else i.succ) ∧
      levelRun ho w.length r = (if σ then i.succ else i.castSucc) := by
    cases σ <;> simp at f₁ f₂ ⊢ <;>
      exact ⟨levelRun_length ho (by omega), levelRun_length ho (by omega)⟩
  have ups : levelUp ho w.length l = !d ∧ levelUp ho w.length r = !d := by
    simp only [levelUp, runs.1, runs.2]
    cases σ <;> simp [u₁, u₂]
  refine ⟨ups.2.trans ups.1.symm, ?_, ?_, ?_, ?_, ?_, ?_, fun e' => ?_⟩
  · rw [ups.1, show levelPoint ho false w.length l = sheetPoint w false
        (j (if σ then i.castSucc else i.succ)) (depthLength w) by
          simp [levelPoint, runs.1, depthLength],
      show levelPoint ho true w.length r = sheetPoint w true
        (j (if σ then i.succ else i.castSucc)) (depthLength w) by
          simp [levelPoint, runs.2, depthLength]]
    obtain ⟨a₁, a₂⟩ := lead e
    rw [s₁] at a₁
    rw [s₂] at a₂
    rcases d <;> cases σ <;>
      simp only [he, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false, if_true,
        if_false, Bool.false_eq_true] at a₁ a₂ ⊢ <;>
      first
        | exact ⟨a₁, a₂⟩
        | exact ⟨a₂.symm, a₁.symm⟩
  · rw [ups.2, show levelPoint ho false w.length r = sheetPoint w false
        (j (if σ then i.succ else i.castSucc)) (depthLength w) by
          simp [levelPoint, runs.2, depthLength],
      show levelPoint ho true w.length l = sheetPoint w true
        (j (if σ then i.castSucc else i.succ)) (depthLength w) by
          simp [levelPoint, runs.1, depthLength]]
    obtain ⟨a₁, a₂⟩ := lead (!e)
    rw [s₁] at a₁
    rw [s₂] at a₂
    rcases d <;> cases σ <;>
      simp only [he, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false, if_true,
        if_false, Bool.false_eq_true] at a₁ a₂ ⊢ <;>
      first
        | exact ⟨a₁, a₂⟩
        | exact ⟨a₂.symm, a₁.symm⟩
  · rw [hcurve]
    simp [groundPoint]
  · rw [hcurve, hcurve]
    simp [groundPoint]
  · rw [hcurve, hcurve, hb]
    rcases d <;> cases σ <;> cases o <;> simp [he, handed]
  · refine turnsLeft_of_slopes (c := 2 * totalTime (depthLength w)) (xa := 2) (xb := -2)
      (y := 6 * π) (by linarith [totalTime_pos w]) (by positivity) (by norm_num) ?_ ?_ <;>
      rw [hK.deriv_shadowAt_halfParam ht₀ (spec _).2] <;> (try rw [ups.1]) <;> (try rw [ups.2]) <;>
      rcases d <;> cases σ <;> simp [he, handed, Prod.smul_mk]
  · cases e' <;> cases e <;> simp

/-- The knot passes from one half plane to the other through the two ends. -/
theorem moves_ends (hK : IsTurnedKnot w j b₁ b₃ K) {q : Fin 6} (hq : (q : ℕ) < 2) :
    K.1.DirLeads (levelUp ho w.length q) (levelPoint ho false w.length q)
      (levelPoint ho true w.length q) := by
  obtain ⟨h₀, h₅⟩ := hK.dirLeads_ends ho
  rcases (show (q : ℕ) = 0 ∨ (q : ℕ) = 1 by omega) with h | h
  · have := levelRun_length ho (q := q) (i := 0) (ho.first.trans h.symm)
    simpa [levelUp, levelPoint, this, depthLength] using h₀
  · have := levelRun_length ho (q := q) (i := 5) (ho.last.trans h.symm)
    simpa [levelUp, levelPoint, this, depthLength] using h₅

/-- **A symmetric union of six strands is ribbon.**  For every order of the strands that makes one
path and every two signs there is a ribbon knot whose word is the plat of six strands of the word,
the two crossings, and the inverse of the word. -/
theorem exists_isRibbonKnot_isSixPlatOf (o₂ o₄ : Bool) :
    ∃ K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      _root_.Knot.IsRibbonKnot K.toSphere ∧ IsSixPlatOf K.toPeriodOneKnot
        (BraidGroup.ofWord (w ++ [(2, o₂), (4, o₄)] ++ FreeGroup.invRev w : BraidWord 6)) := by
  obtain ⟨σ₁, hσ₁⟩ := exists_place_turn ho 1
  obtain ⟨σ₃, hσ₃⟩ := exists_place_turn ho 3
  set o₁ := if turnPair w j 1 = 1 then o₂ else o₄ with ho₁
  set o₃ := if turnPair w j 3 = 1 then o₂ else o₄ with ho₃
  obtain ⟨L, hR, hK⟩ := exists_isTurnedKnot ho (if σ₁ then o₁ else !o₁) (if σ₃ then o₃ else !o₃)
  refine ⟨L, hR, ?_⟩
  set K := L.toPeriodOneKnot
  -- the two windows
  obtain ⟨i₂, i₄, s₂, s₄, p₂, p₄, hi₂, hi₄, hs₂, hs₄, hb₂, hb₄, hall⟩ : ∃ (i₂ i₄ : Fin 5)
      (s₂ s₄ : Bool), turnPair w j i₂ = 1 ∧ turnPair w j i₄ = 2 ∧ ¬ Even (i₂ : ℕ) ∧
      ¬ Even (i₄ : ℕ) ∧
      (∀ t, t - turnTime (depthLength w) i₂ ∈ Icc (0 : ℝ) 1 → place w j t =
        ((2 * turnPair w j i₂ + 1 : ℝ) + if s₂ then turnStep w i₂ t else 1 - turnStep w i₂ t, 0)) ∧
      (∀ t, t - turnTime (depthLength w) i₄ ∈ Icc (0 : ℝ) 1 → place w j t =
        ((2 * turnPair w j i₄ + 1 : ℝ) + if s₄ then turnStep w i₄ t else 1 - turnStep w i₄ t, 0)) ∧
      (if (i₂ : ℕ) = 1 then (if σ₁ then o₁ else !o₁) else (if σ₃ then o₃ else !o₃)) =
        (if s₂ then o₂ else !o₂) ∧
      (if (i₄ : ℕ) = 1 then (if σ₁ then o₁ else !o₁) else (if σ₃ then o₃ else !o₃)) =
        (if s₄ then o₄ else !o₄) ∧
      ∀ i : Fin 5, ¬ Even (i : ℕ) → i = i₂ ∨ i = i₄ := by
    have odd : ∀ i : Fin 5, ¬ Even (i : ℕ) → i = 1 ∨ i = 3 := by decide
    rcases turnPair_minima ho with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩
    · exact ⟨1, 3, σ₁, σ₃, h₁, h₃, by decide, by decide, hσ₁, hσ₃, by simp [ho₁, h₁],
        by simp [ho₃, h₃], odd⟩
    · exact ⟨3, 1, σ₃, σ₁, h₃, h₁, by decide, by decide, hσ₃, hσ₁, by simp [ho₃, h₃],
        by simp [ho₁, h₁], fun i hi => (odd i hi).symm⟩
  obtain ⟨a₂, c₂, u₂, la₂, lc₂, g₂, g₂', z₂, t₂, v₂⟩ :=
    exists_window_pair ho hK hi₂ hs₂ hb₂ (l := 2) (r := 3) (by simp [p₂]) (by simp [p₂])
  obtain ⟨a₄, c₄, u₄, la₄, lc₄, g₄, g₄', z₄, t₄, v₄⟩ :=
    exists_window_pair ho hK hi₄ hs₄ hb₄ (l := 4) (r := 5) (by simp [p₄]) (by simp [p₄])
  rw [p₂] at g₂
  rw [p₄] at g₄
  norm_num at g₂ g₄
  set X₄ : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    [if o₄ then (a₄, c₄) else (c₄, a₄)] with hX₄
  set X₂ : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    [if o₂ then (a₂, c₂) else (c₂, a₂)] with hX₂
  have hsimp := fun σ => isSimplePoint_levelPoint ho hK σ (le_refl w.length)
  set M : Fin 6 → EuclideanSpace ℝ (Fin 3) := fun q =>
    levelPoint ho (decide (4 ≤ (q : ℕ))) w.length q
  have tw₄ : Traced K.1 (crossingAt (endsLine (levelUp ho w.length)) ((4 : Fin (6 - 1)) : ℕ) o₄)
      (List.ofFn (levelPoint ho false w.length)) (List.ofFn M) X₄ :=
    traced_crossingAt_six 4 o₄ (hsimp false) (fun q => hsimp _ q)
      (fun q h₁ h₂ => .inl (by
        fin_cases q <;> simp [left, right] at h₁ h₂ <;> simp [M]))
      (by simpa [M, left, right] using la₄) (by simpa [M, left, right] using lc₄)
      g₄'.symm z₄ t₄
  have tw₂ : Traced K.1 (crossingAt (endsLine (levelUp ho w.length)) ((2 : Fin (6 - 1)) : ℕ) o₂)
      (List.ofFn M) (List.ofFn (levelPoint ho true w.length)) X₂ :=
    traced_crossingAt_six 2 o₂ (fun q => hsimp _ q) (hsimp true)
      (fun q h₁ h₂ => by
        by_cases h : 4 ≤ (q : ℕ)
        · exact .inl (by simp [M, h])
        · refine .inr ?_
          have : (q : ℕ) < 2 := by fin_cases q <;> simp [left, right] at h h₁ h₂ ⊢
          simpa [M, h] using moves_ends ho hK this)
      (by simpa [M, left, right] using la₂) (by simpa [M, left, right] using lc₂)
      g₂'.symm z₂ t₂
  have keep₄ : swapAt (endsLine (levelUp ho w.length)) ((4 : Fin (6 - 1)) : ℕ) =
      endsLine (levelUp ho w.length) := by
    rw [swapAt_endsLine]
    congr 1
    funext q
    fin_cases q <;> first | rfl | exact u₄ | exact u₄.symm
  have keep₂ : swapAt (endsLine (levelUp ho w.length)) ((2 : Fin (6 - 1)) : ℕ) =
      endsLine (levelUp ho w.length) := by
    rw [swapAt_endsLine]
    congr 1
    funext q
    fin_cases q <;> first | rfl | exact u₂ | exact u₂.symm
  obtain ⟨eup, tup⟩ := traced_upper ho hK 0 (Nat.zero_le _)
  obtain ⟨elow, tlow⟩ := traced_lower ho hK w.length le_rfl
  simp only [List.drop_zero] at eup tup
  rw [List.take_of_length_le (by simp)] at elow tlow
  rw [List.take_of_length_le (by simp)] at tlow
  set W : BraidWord 6 := w ++ [(2, o₂), (4, o₄)] ++ FreeGroup.invRev w
  obtain ⟨f₁, d₁⟩ := exists_top ho hK (a := 0) (b := 1) (by decide) rfl
  obtain ⟨f₂, d₂⟩ := exists_top ho hK (a := 2) (b := 3) (by decide) rfl
  obtain ⟨f₃, d₃⟩ := exists_top ho hK (a := 4) (b := 5) (by decide) rfl
  set a : TangleEnd Unit := ((), levelUp ho 0 0)
  set b : TangleEnd Unit := ((), levelUp ho 0 2)
  set c : TangleEnd Unit := ((), levelUp ho 0 4)
  have hline : endsLine (levelUp ho 0) = sixEnds a b c := by
    simp [endsLine, sixEnds, List.ofFn_succ, a, b, c, TangleEnd.flip, f₁, f₂, f₃]
  have hWe : braidEnds (endsLine (levelUp ho 0)) W = endsLine (levelUp ho 0) := by
    simp only [W, braidEnds_append, elow, braidEnds]
    rw [keep₄, keep₂, eup]
  refine ⟨W, a, b, c, a, b, c, rfl, by rw [← hline]; exact hWe, ?_⟩
  have tW : Traced K.1 (braidSlices (endsLine (levelUp ho 0)) W)
      (List.ofFn (levelPoint ho false 0)) (List.ofFn (levelPoint ho true 0))
      ((List.finRange w.length).map (letterPair ho false) ++ ((X₄ ++ X₂) ++
        (List.finRange w.length).reverse.map (letterPair ho true))) := by
    simp only [W, braidSlices_append, elow, braidEnds, braidSlices,
      List.nil_append, keep₄, keep₂]
    exact tlow.append ((tw₄.append tw₂).append tup)
  rw [hline] at tW
  have s₀ := fun σ => isSimplePoint_levelPoint ho hK σ (Nat.zero_le w.length)
  have flipped : ∀ {u : Bool} {p q : EuclideanSpace ℝ (Fin 3)},
      K.1.DirLeads (false == u) p q → K.1.DirLeads u q p :=
    fun {u p q} h => by simpa using h.symm
  have tr := (traced_sixCups (a := a) (b := b) (c := c) (s₀ false)
      (levelPoint_zero_injective ho false) (flipped (d₁ false)) (flipped (d₂ false))
      (flipped (d₃ false))).append
    (tW.append (traced_sixCaps (a := a) (b := b) (c := c) (s₀ true)
      (levelPoint_zero_injective ho true) (by simpa using d₁ true) (by simpa using d₂ true)
      (by simpa using d₃ true)))
  rw [List.nil_append, List.append_nil] at tr
  have hp : IsPath (Coupon := NoCoupon Unit) [] (sixWord W a b c a b c) [] :=
    (isPath_sixCups a b c).append (((hline ▸ hWe) ▸ isPath_braidSlices (sixEnds a b c) W).append
      (isPath_sixCaps a b c))
  set d : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, hp⟩
  -- all double points and their places
  have hsame : ∀ σ : Bool, ∀ (k : Fin w.length) (q : Fin 6),
      q = left (w.get k).1 ∨ q = right (w.get k).1 →
      sheetPoint w σ (j (levelRun ho k q)) ((k : ℝ) + 1 / 2) = (letterPair ho σ k).1 ∨
        sheetPoint w σ (j (levelRun ho k q)) ((k : ℝ) + 1 / 2) = (letterPair ho σ k).2 := by
    intro σ k q hq
    simp only [letterPair, frontPos]
    rcases hq with rfl | rfl <;> cases (w.get k).2 <;> simp
  have hmid : IsCrossed K (halfParam w true (turnTime (depthLength w) i₂ + 1 / 2)) := by
    have hN := totalTime_pos w
    have hD := depthLength_nonneg w
    obtain ⟨m₀, m₁⟩ : 0 < turnTime (depthLength w) i₂ + 1 / 2 ∧
        turnTime (depthLength w) i₂ + 1 / 2 < totalTime (depthLength w) := by
      fin_cases i₂ <;> simp [turnTime, totalTime] <;> constructor <;> linarith
    refine ⟨halfParam w false (turnTime (depthLength w) i₂ + 1 / 2), fun ⟨k, hk⟩ => ?_, ?_⟩
    · have hk' : (turnTime (depthLength w) i₂ + 1 / 2) / totalTime (depthLength w) = k := by
        simp [halfParam, handed] at hk
        field_simp at hk ⊢
        linarith
      have h₀ : (0 : ℝ) < k := hk' ▸ div_pos m₀ hN
      have h₁ : (k : ℝ) < 1 := hk' ▸ (div_lt_one hN).2 m₁
      have : (0 : ℤ) < k := by exact_mod_cast h₀
      have : k < 1 := by exact_mod_cast h₁
      omega
    · rw [hK.shadowAt_halfParam ⟨m₀.le, m₁.le⟩, hK.shadowAt_halfParam ⟨m₀.le, m₁.le⟩]
      have hc : cos (turning w (if σ₁ then o₁ else !o₁) (if σ₃ then o₃ else !o₃)
          (turnTime (depthLength w) i₂ + 1 / 2)) * height (depthLength w)
            (turnTime (depthLength w) i₂ + 1 / 2) = 0 := by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1)
          (middle_spec (j := j) (if σ₁ then o₁ else !o₁) (if σ₃ then o₃ else !o₃) true hi₂ hs₂).1
        simpa [halfPoint, handed] using this
      simp only [halfShadow, hc, mul_zero]
  have hproj : d.linkDiagram.IsProjectionOf K.1 := by
    refine Traced.isProjectionOf d tr (hK.deriv_shadow_ne_zero ho) ?_ (fun i u hd => ?_) fun i =>
      ⟨_, (isDoublePoint_iff i _).2 hmid⟩
    · have gl := fun σ k => (groundPoint_letterPair ho σ k).1
      have gw : ((X₄ ++ X₂).map fun x => groundPoint x.1) =
          [((11 / 2 : ℝ), 0), ((7 / 2 : ℝ), 0)] := by
        cases o₂ <;> cases o₄ <;> simp [hX₄, hX₂, g₂, g₄, g₂', g₄']
      have sign : ∀ k : Fin w.length, 0 < 2 + depthLength w - ((k : ℝ) + 1 / 2) := fun k => by
        linarith [(letter_mem k).2]
      have nd : ∀ σ, ((List.finRange w.length).map fun k =>
          groundPoint (letterPair ho σ k).1).Nodup := fun σ => by
        refine (List.nodup_map_iff_inj_on (List.nodup_finRange _)).2 fun k _ k' _ h => ?_
        rw [gl, gl] at h
        have := congrArg Prod.snd h
        cases σ <;> simp [handed] at this <;> exact Fin.ext (by exact_mod_cast this)
      simp only [List.map_append, List.map_map, List.map_reverse] at gw ⊢
      rw [gw]
      simp only [List.nodup_append', List.nodup_reverse, List.disjoint_left, List.mem_append,
        List.mem_reverse, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
        forall_exists_index, forall_apply_eq_imp_iff]
      refine ⟨nd false, ⟨by norm_num, nd true, ?_⟩, ?_⟩
      · intro p hp
        rintro ⟨k, rfl⟩
        rw [gl] at hp
        simp [handed] at hp
        rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩ <;> linarith [sign k]
      · intro k hk
        rw [gl] at hk
        rcases hk with hk | ⟨k', hk⟩
        · simp [handed] at hk
          rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩ <;> linarith [sign k]
        · rw [gl] at hk
          have := congrArg Prod.snd hk
          simp [handed] at this
          linarith [sign k, sign k']
    · rw [isDoublePoint_iff] at hd
      obtain ⟨e, t, ht, z, rfl⟩ := exists_halfParam w u
      rw [isCrossed_add_int] at hd
      have hu : K.1.curve i (halfParam w e t + z) = K.curve (halfParam w e t) := by
        rw [eq_component i, K.1.curve_add_int]; rfl
      rw [hu]
      rcases hK.isSpecial_of_isCrossed ho ht hd with ⟨l, hl, rfl⟩ | ⟨k, l, rfl, hlr⟩
      · rcases hall l hl with rfl | rfl
        · refine ⟨_, List.mem_append_right _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_singleton_self _))), ?_⟩
          rcases v₂ e with h | h <;> rw [h] <;> cases o₂ <;> simp
        · refine ⟨_, List.mem_append_right _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_singleton_self _))), ?_⟩
          rcases v₄ e with h | h <;> rw [h] <;> cases o₄ <;> simp
      · set σ := e == runSide l with hσdef
        have hcurve : K.curve (halfParam w e (runTime (depthLength w) l ((k : ℝ) + 1 / 2))) =
            sheetPoint w σ (j (levelRun ho k (placeBefore w k (j l)))) ((k : ℝ) + 1 / 2) := by
          rw [levelRun_eq ho rfl, ← hK.curve_runParam σ l (letter_mem k), runParam, hσdef]
          congr 2
          cases e <;> cases runSide l <;> rfl
        rw [hcurve]
        refine ⟨letterPair ho σ k, ?_, hsame σ k _ hlr⟩
        cases σ
        · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange k))
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_map_of_mem (List.mem_reverse.2 (List.mem_finRange k))))
  obtain ⟨v, hv, hvd⟩ := exists_hasValue_linkDiagram d
  exact Knot.hasWord_of_hasValue hproj.represents hv hvd

end Canon.TwoBridgeRibbon

end

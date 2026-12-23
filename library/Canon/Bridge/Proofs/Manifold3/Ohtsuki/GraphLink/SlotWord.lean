import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotTrack

/-!
# The track of a slot is the track of a conjugated word

In stages the track of a slot becomes a row of three tracks: the three moving strands are carried
to the first three positions below the others, run their motion there, and are carried back.

## Main definitions

* `Canon.StrandSystem.carryTrack`: strands carried to new positions in two depths.
* `Canon.StrandSystem.firstTrack`: the first three strands move, the others rest.

## Main results

* `Canon.StrandSystem.exists_word_deforms_tripleTrack`: the word of the track of a slot.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)

namespace Canon

namespace StrandSystem

open BraidWord (track)
open BraidGroup (toPerm ofWord)
open SlicedTangle (shiftWord ofWord_shiftWord)

variable {N : ℕ}

/-! ### Carrying strands to new positions -/

/-- Each strand goes from its position to `e` of it; those of `aside` step aside meanwhile. -/
def carryPoint (e : Equiv.Perm (Fin N)) (aside : Fin N → Bool) (g h : ℝ → ℝ) (p : Fin N) (τ : ℝ) :
    ℝ × ℝ :=
  ((1 - g τ) * ((p : ℝ) + 1) + g τ * ((e p : ℝ) + 1), if aside p then 3 * h τ else 0)

/-- The progress `g` and the depth `h` of a carrying that keeps the order in each depth. -/
structure IsCarry (e : Equiv.Perm (Fin N)) (aside : Fin N → Bool) (g h : ℝ → ℝ) : Prop where
  contDiff_fst : ContDiff ℝ ∞ g
  contDiff_snd : ContDiff ℝ ∞ h
  mem : ∀ τ, g τ ∈ Icc (0 : ℝ) 1
  start : ∀ τ, τ ≤ 0 → g τ = 0 ∧ h τ = 0
  stop : ∀ τ, 2 / 5 ≤ τ → g τ = 1 ∧ h τ = 0
  pos : ∀ τ, g τ ≠ 0 → g τ ≠ 1 → 0 < h τ
  mono : ∀ p q, p < q → aside p = aside q → e p < e q

namespace IsCarry

variable {e : Equiv.Perm (Fin N)} {aside : Fin N → Bool} {g h : ℝ → ℝ} (H : IsCarry e aside g h)
include H

/-- Strands are equally far along only in different depths. -/
theorem apart {τ : ℝ} {p q : Fin N} (hne : p ≠ q)
    (hx : (carryPoint e aside g h p τ).1 = (carryPoint e aside g h q τ).1) :
    aside p ≠ aside q ∧ 0 < h τ := by
  simp only [carryPoint] at hx
  have hg0 : g τ ≠ 0 := fun e' => hne (Fin.ext (Nat.cast_injective (R := ℝ) (by
    rw [e'] at hx; linarith)))
  have hg1 : g τ ≠ 1 := fun e' => hne (e.injective (Fin.ext (Nat.cast_injective (R := ℝ) (by
    rw [e'] at hx; linarith))))
  refine ⟨fun hl => ?_, H.pos τ hg0 hg1⟩
  obtain ⟨hg₀, hg₁⟩ := H.mem τ
  rcases hne.lt_or_gt with hlt | hlt
  · have h₁ : ((p : ℕ) : ℝ) < (q : ℕ) := by exact_mod_cast hlt
    have h₂ : ((e p : ℕ) : ℝ) < (e q : ℕ) := by exact_mod_cast H.mono p q hlt hl
    nlinarith [mul_lt_mul_of_pos_left h₂ (lt_of_le_of_ne hg₀ (Ne.symm hg0)),
      mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 hg₁)]
  · have h₁ : ((q : ℕ) : ℝ) < (p : ℕ) := by exact_mod_cast hlt
    have h₂ : ((e q : ℕ) : ℝ) < (e p : ℕ) := by exact_mod_cast H.mono q p hlt hl.symm
    nlinarith [mul_lt_mul_of_pos_left h₂ (lt_of_le_of_ne hg₀ (Ne.symm hg0)),
      mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 hg₁)]

/-- The carried strands keep apart. -/
theorem injective (τ : ℝ) : Injective fun p => carryPoint e aside g h p τ := by
  intro p q he
  by_contra hne
  obtain ⟨hl, hh⟩ := H.apart hne (congrArg Prod.fst he)
  have := congrArg Prod.snd he
  simp only [carryPoint] at this
  revert this hl
  cases aside p <;> cases aside q <;> simp <;> intro h' <;> linarith

end IsCarry

/-- The track that carries the strands. -/
def carryTrack {e : Equiv.Perm (Fin N)} {aside : Fin N → Bool} {g h : ℝ → ℝ}
    (H : IsCarry e aside g h) : Track N where
  perm := e
  len := 2 / 5
  point := carryPoint e aside g h
  len_nonneg := by norm_num
  contDiff p := by
    have := H.contDiff_fst
    have := H.contDiff_snd
    unfold carryPoint
    cases aside p <;> simp <;> fun_prop
  injective := H.injective
  before p τ hτ := by simp [carryPoint, base, H.start τ hτ]
  after p τ hτ := by simp [carryPoint, base, H.stop τ hτ]

/-- Rankings that put the strands of `aside` first order a carrying in depth. -/
theorem isDepthOrdered_carryTrack {e : Equiv.Perm (Fin N)} {aside : Fin N → Bool} {g h : ℝ → ℝ}
    (H : IsCarry e aside g h) {r : Fin N → ℤ}
    (hr : ∀ p q, aside p = true → aside q = false → r p < r q) :
    (carryTrack H).IsDepthOrdered fun p => -r p := by
  intro τ p q hne hx
  obtain ⟨hl, hh⟩ := H.apart hne hx
  simp only [carryTrack, carryPoint]
  cases hp : aside p <;> cases hq : aside q <;> simp [hp, hq] at hl ⊢
  · have : (r q : ℝ) < r p := by exact_mod_cast hr q p hq hp
    nlinarith
  · have : (r p : ℝ) < r q := by exact_mod_cast hr p q hp hq
    nlinarith

/-! ### Motions of the first three strands -/

/-- The first three strands move by `K`, the others rest. -/
def firstPoint (K : Fin 3 → ℝ → ℝ × ℝ) (p : Fin N) (τ : ℝ) : ℝ × ℝ :=
  if h : (p : ℕ) < 3 then K ⟨p, h⟩ τ else base p

/-- A motion of three points in the unit of time left of the fourth position. -/
structure IsNarrowMotion (K : Fin 3 → ℝ → ℝ × ℝ) : Prop where
  contDiff : ∀ q, ContDiff ℝ ∞ (K q)
  rest : ∀ q τ, τ ≤ 0 ∨ 1 ≤ τ → K q τ = base q
  injective : ∀ τ, Injective fun q => K q τ
  lt_four : ∀ q τ, (K q τ).1 < 4

namespace IsNarrowMotion

variable {K : Fin 3 → ℝ → ℝ × ℝ} (H : IsNarrowMotion K)
include H

/-- At each time the strands are at different points. -/
theorem firstPoint_injective (τ : ℝ) : Injective fun p : Fin N => firstPoint K p τ := by
  intro p q e
  simp only [firstPoint] at e
  split_ifs at e with hp hq hq
  · exact Fin.ext (congrArg Fin.val (H.injective τ e) :)
  · have h := H.lt_four ⟨p, hp⟩ τ
    rw [e] at h
    have : (3 : ℝ) ≤ (q : ℕ) := by exact_mod_cast not_lt.1 hq
    simp only [base] at h
    linarith
  · have h := H.lt_four ⟨q, hq⟩ τ
    rw [← e] at h
    have : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast not_lt.1 hp
    simp only [base] at h
    linarith
  · exact base_injective e

/-- Outside the unit interval of time all strands rest at their places. -/
theorem firstPoint_rest (p : Fin N) {τ : ℝ} (h : τ ≤ 0 ∨ 1 ≤ τ) :
    firstPoint K p τ = base p := by
  unfold firstPoint
  split_ifs with hp
  · exact (H.rest _ τ h).trans rfl
  · rfl

end IsNarrowMotion

/-- The track of a motion of the first three strands. -/
def firstTrack (N : ℕ) {K : Fin 3 → ℝ → ℝ × ℝ} (H : IsNarrowMotion K) : Track N where
  perm := 1
  len := 1
  point := firstPoint K
  len_nonneg := zero_le_one
  contDiff p := by
    by_cases hp : (p : ℕ) < 3
    · simpa only [show firstPoint K p = K ⟨p, hp⟩ from funext fun τ => dif_pos hp]
        using H.contDiff _
    · simpa only [show firstPoint K p = fun _ => base p from funext fun τ => dif_neg hp]
        using contDiff_const
  injective := H.firstPoint_injective
  before p _ h := H.firstPoint_rest p (.inl h)
  after p _ h := by simpa using H.firstPoint_rest p (.inr h)

/-- A family of motions of the first three strands is a deformation. -/
theorem deforms_firstTrack {K K' : Fin 3 → ℝ → ℝ × ℝ} (h : IsNarrowMotion K)
    (h' : IsNarrowMotion K') (H : ℝ → Fin 3 → ℝ → ℝ × ℝ)
    (hH : ∀ q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 q x.2)
    (hn : ∀ u ∈ Icc (0 : ℝ) 1, IsNarrowMotion (H u)) (h₀ : ∀ q τ, H 0 q τ = K q τ)
    (h₁ : ∀ q τ, H 1 q τ = K' q τ) : (firstTrack N h).Deforms (firstTrack N h') := by
  refine Track.deforms_of_family rfl 1 (fun u => firstPoint (H u)) (fun p => ?_)
    (fun u hu p τ hτ => (hn u hu).firstPoint_rest p (.inl hτ))
    (fun u hu p τ hτ => (hn u hu).firstPoint_rest p (.inr hτ))
    (fun u hu => (hn u hu).firstPoint_injective) (fun p τ => ?_) (fun p τ => ?_)
  · by_cases hp : (p : ℕ) < 3
    · simpa only [firstPoint, dif_pos hp] using hH _
    · simpa only [firstPoint, dif_neg hp] using contDiff_const
  all_goals simp only [firstTrack, firstPoint]; split_ifs <;> simp [h₀, h₁]

/-- A track run at `c` times the speed. -/
def Track.speedUp (T : Track N) (c : ℝ) (hc : 0 < c) : Track N where
  perm := T.perm
  len := T.len / c
  point p t := T.point p (c * t)
  len_nonneg := div_nonneg T.len_nonneg hc.le
  contDiff p := (T.contDiff p).comp (contDiff_const.mul contDiff_id)
  injective _ := T.injective _
  before p _ h := T.before p _ (mul_nonpos_of_nonneg_of_nonpos hc.le h)
  after p _ h := T.after p _ ((div_le_iff₀' hc).1 h)

/-- A word on the first three strands deforms to the motion of a family from its track, squashed
between the first three positions. -/
theorem deforms_shiftWord (hN : 3 ≤ N) (W : BraidWord 3) (hW : toPerm (ofWord W) = 1)
    {F : Fin 3 → ℝ → ℝ × ℝ} (H : ℝ → Fin 3 → ℝ → ℝ × ℝ)
    (hH : ∀ q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 q x.2)
    (hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q t, t ≤ 0 ∨ 1 ≤ t → H u q t = base q)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun q => H u q t)
    (h₀ : ∀ q t, H 0 q t = (track W).point q (t * W.length)) (h₁ : ∀ q t, H 1 q t = F q t) :
    ∃ hF : IsNarrowMotion fun q τ => squashPoint 1 (F q τ),
      (track (shiftWord 0 (show 0 + 3 ≤ N by omega) W)).Deforms (firstTrack N hF) := by
  have hcd : ∀ u q, ContDiff ℝ ∞ fun τ => H u q τ :=
    fun u q => (hH q).comp (contDiff_const.prodMk contDiff_id)
  have hsq : ∀ u ∈ Icc (0 : ℝ) 1, IsNarrowMotion fun q τ => squashPoint 1 (H u q τ) :=
    fun u hu =>
    { contDiff := fun q => contDiff_squashPoint contDiff_const (hcd u q)
      rest := fun q τ hτ => by rw [hrest u hu q τ hτ, squashPoint_base]
      injective := fun τ => (squashPoint_injective (by simp)).comp (hinj u hu τ)
      lt_four := fun q τ => (squashPoint_one_mem _).2 }
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hF : IsNarrowMotion fun q τ => squashPoint 1 (F q τ) := by
    simpa only [h₁] using hsq 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hF, ?_⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, IsNarrowMotion fun q τ => squashPoint u (H 0 q τ) :=
    fun u hu =>
    { contDiff := fun q => contDiff_squashPoint contDiff_const (hcd 0 q)
      rest := fun q τ hτ => by rw [hrest 0 h01 q τ hτ, squashPoint_base]
      injective := fun τ => (squashPoint_injective hu).comp (hinj 0 h01 τ)
      lt_four := fun q τ => by
        rw [h₀]; exact (squashPoint_mem hu (BraidWord.track_point_mem W q _)).2 }
  have hK : IsNarrowMotion fun q τ => (track W).point q (τ * W.length) := by
    simpa only [squashPoint_zero, h₀] using hmem 0 h01
  have hperm : (track (shiftWord 0 (show 0 + 3 ≤ N by omega) W)).perm = 1 := by
    simp [track, ofWord_shiftWord, BraidWord.toPerm_shift_eq_one _ _ hW]
  have hpt : ∀ (p : Fin N) τ, (track (shiftWord 0 (show 0 + 3 ≤ N by omega) W)).point p τ =
      firstPoint (fun q t => (track W).point q t) p τ := fun p τ => by
    rw [BraidWord.track_shiftWord_point, firstPoint]
    by_cases hp : (p : ℕ) < 3
    · rw [dif_pos ⟨Nat.zero_le _, by omega⟩, dif_pos hp]
      simp [toBlock]
    · rw [dif_neg (by omega), dif_neg hp]
  refine Track.Deforms.trans (S := firstTrack N hK) ?_ (Track.Deforms.trans
    (S := firstTrack N (hsq 0 h01)) ?_ ?_)
  · rcases Nat.eq_zero_or_pos W.length with h | h
    · refine Track.deforms_of_point_eq hperm fun p τ => ?_
      obtain rfl : W = [] := List.length_eq_zero_iff.1 h
      simp [firstTrack, firstPoint, shiftWord, track, BraidWord.strandX, BraidWord.strandY, base]
    · refine Track.deforms_of_rescale hperm (c := (W.length : ℝ)) (by exact_mod_cast h)
        fun p τ => ?_
      rw [hpt]
      simp only [firstTrack, firstPoint, mul_comm]
  · exact deforms_firstTrack hK (hsq 0 h01) (fun u q τ => squashPoint u (H 0 q τ))
      (fun q => contDiff_squashPoint contDiff_fst ((hcd 0 q).comp contDiff_snd)) hmem
      (fun q τ => by simp [squashPoint_zero, h₀]) fun _ _ => rfl
  · exact deforms_firstTrack (hsq 0 h01) hF (fun u q τ => squashPoint 1 (H u q τ))
      (fun q => contDiff_squashPoint contDiff_const (hH q)) hsq (fun _ _ => rfl)
      fun q τ => by rw [h₁]

/-! ### The word of a slot -/

variable {t : Fin 3 → Fin N} {F : Fin 3 → ℝ → ℝ × ℝ} {π : Equiv.Perm (Fin N)}

/-- Carried forth: the strands go to the first form's positions. -/
theorem IsPlacing.isCarry_forth (hπ : IsPlacing t π) (ht : StrictMono t) :
    IsCarry π.symm (fun p => decide (3 ≤ (π.symm p : ℕ))) (rampUp 1)
      (fun τ => rampUp 0 τ - rampUp 2 τ) where
  contDiff_fst := by unfold rampUp; fun_prop
  contDiff_snd := by unfold rampUp; fun_prop
  mem τ := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  start τ h := by
    rw [rampUp_eq_zero (by push_cast; linarith), rampUp_eq_zero (by push_cast; linarith),
      rampUp_eq_zero (by push_cast; linarith)]
    simp
  stop τ h := by
    rw [rampUp_eq_one (by push_cast; linarith), rampUp_eq_one (by push_cast; linarith),
      rampUp_eq_one (by push_cast; linarith)]
    simp
  pos τ h₀ h₁ := by
    have a₀ := mt (rampUp_eq_zero (k := 1) (τ := τ)) h₀
    have a₁ := mt (rampUp_eq_one (k := 1) (τ := τ)) h₁
    push_cast at a₀ a₁
    rw [rampUp_eq_one (by push_cast; linarith), rampUp_eq_zero (by push_cast; linarith)]
    norm_num
  mono p q hpq hl := by
    by_contra hn
    have hlt : π.symm q < π.symm p :=
      lt_of_le_of_ne (not_lt.1 hn) (π.symm.injective.ne hpq.ne')
    by_cases hq : 3 ≤ (π.symm q : ℕ)
    · have := hπ.2 _ _ hq hlt
      simp only [Equiv.apply_symm_apply] at this
      exact lt_asymm hpq this
    · have hp : ¬ 3 ≤ (π.symm p : ℕ) := by simpa [hq] using hl
      have := ht (show (⟨(π.symm q : ℕ), not_le.1 hq⟩ : Fin 3) < ⟨π.symm p, not_le.1 hp⟩ from hlt)
      rw [← hπ.1, ← hπ.1, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact lt_asymm hpq this

/-- Carried back. -/
theorem IsPlacing.isCarry_back (hπ : IsPlacing t π) (ht : StrictMono t) :
    IsCarry π (fun p => decide (3 ≤ (p : ℕ))) (fun τ => 1 - rampDown 1 (τ + 3 / 5))
      (fun τ => rampDown 0 (τ + 3 / 5) - rampDown 2 (τ + 3 / 5)) where
  contDiff_fst := by unfold rampDown; fun_prop
  contDiff_snd := by unfold rampDown; fun_prop
  mem τ := ⟨sub_nonneg.2 (smoothTransition.le_one _),
    sub_le_self _ (smoothTransition.nonneg _)⟩
  start τ h := by
    rw [rampDown_eq_one (by push_cast; linarith), rampDown_eq_one (by push_cast; linarith),
      rampDown_eq_one (by push_cast; linarith)]
    simp
  stop τ h := by
    rw [rampDown_eq_zero (by push_cast; linarith), rampDown_eq_zero (by push_cast; linarith),
      rampDown_eq_zero (by push_cast; linarith)]
    simp
  pos τ h₀ h₁ := by
    have a₀ := mt (rampDown_eq_one (k := 1) (τ := τ + 3 / 5)) (fun e => h₀ (by rw [e, sub_self]))
    have a₁ := mt (rampDown_eq_zero (k := 1) (τ := τ + 3 / 5)) (fun e => h₁ (by rw [e, sub_zero]))
    push_cast at a₀ a₁
    rw [rampDown_eq_one (by push_cast; linarith), rampDown_eq_zero (by push_cast; linarith)]
    norm_num
  mono p q hpq hl := by
    by_cases hp : 3 ≤ (p : ℕ)
    · exact hπ.2 p q hp hpq
    · have hq : ¬ 3 ≤ (q : ℕ) := by simpa [hp] using hl.symm
      rw [hπ.1 p (not_le.1 hp), hπ.1 q (not_le.1 hq)]
      exact ht hpq

/-- The motion run five times as fast in the middle fifth of the time is one of the triples. -/
theorem IsTripleMotion.retime (hF : IsTripleMotion F) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTripleMotion fun q τ => F q ((1 + 4 * u) * (τ - 1 / 2) + 1 / 2) where
  contDiff q := (hF.contDiff q).comp (by fun_prop)
  rest q τ h := hF.rest q _ (by
    rcases h with h | h
    · left; nlinarith [hu.1]
    · right; nlinarith [hu.1])
  injective τ := hF.injective _
  snd_lt q τ := hF.snd_lt q _

/-- **The track of a slot deforms to that of a word of a conjugate.** For increasing positions
there is a word `u` that takes the first three positions there, such that every motion to which the
track of a pure word `W` deforms gives the conjugate by `u` of `W` among the first three
strands. -/
theorem exists_word_deforms_tripleTrack (ht : StrictMono t) (hN : 3 ≤ N) :
    ∃ u : BraidWord N, (∀ q : Fin 3, toPerm (ofWord u) (q.castLE hN) = t q) ∧
      ∀ (W : BraidWord 3), toPerm (ofWord W) = 1 →
      ∀ {F : Fin 3 → ℝ → ℝ × ℝ} (hF : IsTripleMotion F) (H : ℝ → Fin 3 → ℝ → ℝ × ℝ),
        (∀ q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 q x.2) →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ q t, t ≤ 0 ∨ 1 ≤ t → H u q t = base q) →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun q => H u q t) →
        (∀ q t, H 0 q t = (track W).point q (t * W.length)) → (∀ q t, H 1 q t = F q t) →
        ∃ V : BraidWord N,
          ofWord V = ofWord u * BraidGroup.shift 0 (show 0 + 3 ≤ N by omega) (ofWord W) *
            (ofWord u)⁻¹ ∧ (track V).Deforms (tripleTrack ht hF) := by
  obtain ⟨π, hπ⟩ := exists_isPlacing ht
  let r : Fin N → ℤ := fun p =>
    if 3 ≤ (π.symm p : ℕ) then ((p : ℕ) : ℤ) else (N : ℤ) + (p : ℕ)
  have hr : Injective r := fun p q e => Fin.ext (by
    simp only [r] at e
    split_ifs at e <;> omega)
  obtain ⟨b, hb⟩ := exists_toPerm_apply le_rfl π π.injective
  obtain ⟨b, rfl⟩ := BraidGroup.ofWord_surjective b
  obtain ⟨u, hu, hup⟩ := BraidWord.exists_frontOrdered b hr
  have hup' : toPerm (ofWord u) = π := Equiv.ext fun j => by
    rw [hup]; exact (congrArg _ (Fin.ext rfl)).trans (hb j)
  refine ⟨u, fun q => by rw [hup']; exact hπ.1 _ q.isLt, fun W hW F hF H hH hrest hinj h₀ h₁ => ?_⟩
  set v := BraidWord.invWord u
  obtain ⟨hS, hB⟩ := deforms_shiftWord hN W hW H hH hrest hinj h₀ h₁
  set X := shiftWord 0 (show 0 + 3 ≤ N by omega) W with hX
  refine ⟨u ++ X ++ v, by
    simp [hX, ofWord_shiftWord, v, BraidWord.ofWord_invWord_eq_inv, mul_assoc], ?_⟩
  set T₁ := carryTrack (hπ.isCarry_forth ht)
  set T₃ := carryTrack (hπ.isCarry_back ht)
  set B := (firstTrack N hS).speedUp 5 (by norm_num)
  have d₁ : (track u).Deforms T₁ := by
    refine Track.deforms_of_isDepthOrdered (r := fun p => -r p) (neg_injective.comp hr)
      (BraidWord.isDepthOrdered_track hu) (isDepthOrdered_carryTrack _ fun p q hp hq => ?_)
      (by simp [track, hup', T₁, carryTrack, Equiv.Perm.inv_def])
    simp at hp hq
    simp only [r, if_pos hp, if_neg (not_le.2 hq)]
    omega
  have d₃ : (track v).Deforms T₃ := by
    refine Track.deforms_of_isDepthOrdered (r := fun p => -(r ∘ toPerm (ofWord u)) p)
      (neg_injective.comp (hr.comp (Equiv.injective _)))
      (BraidWord.isDepthOrdered_track hu.invWord)
      (isDepthOrdered_carryTrack _ fun p q hp hq => ?_)
      (by simp [track, v, BraidWord.ofWord_invWord_eq_inv, hup', T₃, carryTrack])
    simp at hp hq
    simp only [r, comp_apply, hup', Equiv.symm_apply_apply, if_pos hp, if_neg (not_le.2 hq)]
    omega
  have d₂ : (track X).Deforms B := hB.trans
    (Track.deforms_of_rescale rfl (by norm_num) fun _ _ => rfl)
  have hd₁ : T₁.len ≤ 2 / 5 := le_rfl
  have hd₂ : (T₁.appendAt B (2 / 5) hd₁).len ≤ 3 / 5 := by
    simp [Track.appendAt, B, Track.speedUp, firstTrack]; norm_num
  have dV : (track (u ++ X ++ v)).Deforms
      ((T₁.appendAt B (2 / 5) hd₁).appendAt T₃ (3 / 5) hd₂) := by
    refine (Track.deforms_of_point_eq ?_
        fun p τ => (BraidWord.track_append_point _ v p τ).symm).trans
      (Track.Deforms.appendAt ((Track.deforms_of_point_eq ?_
        fun p τ => (BraidWord.track_append_point u X p τ).symm).trans (d₁.appendAt d₂ le_rfl hd₁))
        d₃ le_rfl hd₂)
    · simp [BraidWord.track_append_perm, Track.appendAt, mul_assoc]
    · simp [BraidWord.track_append_perm, Track.appendAt]
  refine dV.trans (Track.Deforms.symm ?_)
  have hF₁ := hF.retime (right_mem_Icc.2 zero_le_one)
  have hperm : ((T₁.appendAt B (2 / 5) hd₁).appendAt T₃ (3 / 5) hd₂).perm = 1 := by
    simp [Track.appendAt, T₁, T₃, B, Track.speedUp, carryTrack, firstTrack, Equiv.Perm.mul_def,
      Equiv.Perm.one_def]
  refine Track.Deforms.trans (S := tripleTrack ht hF₁) ?_ ?_
  · refine Track.deforms_of_family rfl 1
      (fun s => tripleMotion t fun q τ => F q ((1 + 4 * s) * (τ - 1 / 2) + 1 / 2)) (fun p => ?_)
      (fun s hs p τ h => tripleMotion_rest ht (hF.retime hs) p (.inl h))
      (fun s hs p τ h => tripleMotion_rest ht (hF.retime hs) p (.inr h))
      (fun s hs => tripleMotion_injective ht (hF.retime hs))
      (fun p τ => by simp [tripleTrack]) (fun _ _ => rfl)
    by_cases h : ∃ q, t q = p
    · obtain ⟨q, rfl⟩ := h
      simp only [tripleMotion_apply ht.injective]
      have c : ContDiff ℝ ∞ fun x : ℝ × ℝ => F q ((1 + 4 * x.1) * (x.2 - 1 / 2) + 1 / 2) :=
        (hF.contDiff q).comp (by fun_prop)
      exact ((contDiff_spread t).comp c.fst).prodMk c.snd
    · simp only [tripleMotion_of_ne (fun q e => h ⟨q, e⟩)]
      exact contDiff_const.prodMk
        (contDiff_const.mul ((contDiff_plateau 0).comp contDiff_snd))
  set F₁ : Fin 3 → ℝ → ℝ × ℝ := fun q τ => F q ((1 + 4 * 1) * (τ - 1 / 2) + 1 / 2) with hF₁d
  have hmid : ∀ q τ, τ ≤ 2 / 5 + 1 / 50 ∨ 3 / 5 - 1 / 50 ≤ τ → F₁ q τ = base q := fun q τ h =>
    hF.rest q _ (h.imp (fun h => by linarith) (fun h => by linarith))
  have hA : ∀ s : ℝ, smoothTransition s ∈ Icc (0 : ℝ) 1 := Track.smoothTransition_mem
  have hc : ∀ s : ℝ, smoothTransition (2 * s - 1) ≠ 0 → smoothTransition (2 * s) = 1 ∧
      ∀ q τ, τ ≤ 1 / 5 ∨ 4 / 5 ≤ τ → F₁ q τ = base q := fun s hs =>
    ⟨smoothTransition.one_of_one_le (by
      by_contra h
      exact hs (smoothTransition.zero_of_nonpos (by linarith))),
      fun q τ h => hmid q τ (h.imp (fun h => by linarith) (fun h => by linarith))⟩
  refine Track.deforms_of_family hperm.symm 1 (fun s p τ => slotFamily t π F₁
      (smoothTransition (2 * s)) (smoothTransition (2 * s - 1)) (π.symm p) τ) (fun p => ?_)
    (fun s _ p τ h => by rw [hπ.slotFamily_rest hF₁ _ _ _ (.inl h), Equiv.apply_symm_apply])
    (fun s _ p τ h => by
      rw [hπ.slotFamily_rest hF₁ _ _ _ (.inr h), Equiv.apply_symm_apply]
      simp [tripleTrack])
    (fun s _ τ => (hπ.slotFamily_injective ht hF₁ (hA _) (hc s) τ).comp π.symm.injective)
    (fun p τ => ?_) (fun p τ => ?_)
  · have hP : ∀ k, ContDiff ℝ ∞ fun x : ℝ × ℝ => plateau k x.2 := fun k =>
      (contDiff_plateau k).comp contDiff_snd
    have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => smoothTransition (2 * x.1) :=
      smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
    have hc' : ContDiff ℝ ∞ fun x : ℝ × ℝ => smoothTransition (2 * x.1 - 1) :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    unfold slotFamily
    by_cases hp : (π.symm p : ℕ) < 3
    · simp only [dif_pos hp]
      have c := (hF₁.contDiff ⟨π.symm p, hp⟩).comp (contDiff_snd (E := ℝ) (F := ℝ))
      have hx := (contDiff_squashPoint ha c).fst
      exact ((((contDiff_const.sub (ha.mul (hP 1))).mul ((contDiff_spread t).comp hx))).add
        ((ha.mul (hP 1)).mul hx)).prodMk c.snd
    · simp only [dif_neg hp]
      exact (((contDiff_const.sub (ha.mul (hP 1))).mul contDiff_const).add
        ((ha.mul (hP 1)).mul contDiff_const)).prodMk
        (contDiff_const.mul ((hP 0).sub (hc'.mul (hP 2))))
  · simp only [mul_zero, zero_sub, smoothTransition.zero,
      smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
    rw [hπ.slotFamily_zero ht.injective, Equiv.apply_symm_apply]
    rfl
  · -- the last stage is the row of the three tracks
    obtain ⟨j, rfl⟩ := π.surjective p
    simp only [mul_one, Equiv.symm_apply_apply, show (2 : ℝ) - 1 = 1 by norm_num,
      smoothTransition.one, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
    rcases le_or_gt τ (2 / 5) with hτ | hτ
    · rw [Track.appendAt_point_of_le _ _ hd₂ (by linarith),
        Track.appendAt_point_of_le _ _ hd₁ hτ]
      have hd : ∀ k : ℕ, k ≤ 2 → plateau k τ = rampUp k τ := fun k hk => by
        have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        rw [plateau, rampDown_eq_one (by linarith), mul_one]
      unfold slotFamily
      split_ifs with hj
      · rw [hmid _ τ (.inl (by linarith)), squashPoint_base, hd 1 (by norm_num)]
        simp only [T₁, carryTrack, carryPoint, Equiv.symm_apply_apply, not_le.2 hj, decide_false]
        rw [show (base (⟨j, hj⟩ : Fin 3)).1 = ((⟨j, hj⟩ : Fin 3) : ℝ) + 1 from rfl, spread_base,
          hπ.1 j hj]
        simp [base]
      · rw [hd 0 (by norm_num), hd 1 (by norm_num), hd 2 le_rfl]
        simp [T₁, carryTrack, carryPoint, not_lt.1 hj]
    rcases le_or_gt τ (3 / 5) with hτ' | hτ'
    · rw [Track.appendAt_point_of_le _ _ hd₂ hτ', Track.appendAt_point_of_ge _ _ hd₁ hτ.le]
      have hd : ∀ k : ℕ, k ≤ 2 → plateau k τ = 1 := fun k hk => by
        have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        exact plateau_eq_one (by linarith) (by linarith)
      unfold slotFamily
      simp only [T₁, carryTrack, B, Track.speedUp, firstTrack, Equiv.symm_apply_apply, firstPoint,
        hd 0 (by norm_num), hd 1 (by norm_num), hd 2 le_rfl]
      split_ifs with hj
      · simp [F₁, squashPoint, show (5 : ℝ) * (τ - 2 / 5) = (1 + 4) * (τ - 1 / 2) + 1 / 2 by ring]
      · simp [base]
    · rw [Track.appendAt_point_of_ge _ _ hd₂ hτ'.le]
      have hd : ∀ k : ℕ, k ≤ 2 → plateau k τ = rampDown k τ := fun k hk => by
        have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        rw [plateau, rampUp_eq_one (by linarith), one_mul]
      have hj' : (T₁.appendAt B (2 / 5) hd₁).perm (π j) = j := by
        simp [Track.appendAt, T₁, carryTrack, B, Track.speedUp, firstTrack]
      rw [hj']
      unfold slotFamily
      split_ifs with hj
      · rw [hmid _ τ (.inr (by linarith)), squashPoint_base, hd 1 (by norm_num)]
        simp only [T₃, carryTrack, carryPoint, sub_add_cancel, not_le.2 hj, decide_false]
        rw [show (base (⟨j, hj⟩ : Fin 3)).1 = ((⟨j, hj⟩ : Fin 3) : ℝ) + 1 from rfl, spread_base,
          hπ.1 j hj]
        simp [base]
        ring
      · rw [hd 0 (by norm_num), hd 1 (by norm_num), hd 2 le_rfl]
        simp [T₃, carryTrack, carryPoint, sub_add_cancel, not_lt.1 hj]
        ring

end StrandSystem

end Canon

end

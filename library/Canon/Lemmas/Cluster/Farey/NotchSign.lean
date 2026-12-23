/-
The vectors of notched cusps and positive Laurent expressions.
-/
import Canon.Lemmas.Cluster.Farey.LaurentSign

/-!
# Determinants with notched cusps are Laurent of one sign

One circuit around a cusp acts by a triangular matrix whose two coefficients are positive Laurent
expressions, and the second is the sum of one term for each corner at the cusp.  Its first and
last terms cancel the negative terms of the determinant of the notched cusps at the two ends of
an edge.  A vector whose direction lies between two neighbours of a cusp is a combination with
positive Laurent coefficients of the vectors of these neighbours, which gives the sign of every
other determinant with a notched cusp.

## Main results

* `Cluster.Farey.Chart.isLaurentPos_turnSum`: the sum over the corners at a cusp.
* `Cluster.Farey.Chart.laurentSign_det₂_notch_edge`: the notched cusps at the ends of an edge.
* `Cluster.Farey.Chart.laurentSign_det₂_notch_of_sector`: a vector between two neighbours.
-/

namespace Cluster.Farey.Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The first coordinate of turns around a cusp on `(1, 0)`, the sign removed. -/
noncomputable def turnWeight (n : ℕ) (e : D) : L :=
  (-1) ^ n * (C.act e (wordPow (turn false) n) (1, 0)).1

/-- The second coordinate of turns around a cusp on `(1, 0)`, negated, the sign removed: a sum
with one term for each turn. -/
noncomputable def turnSum (n : ℕ) (e : D) : L :=
  -((-1) ^ n * (C.act e (wordPow (turn false) n) (1, 0)).2)

/-- One turn more multiplies the weight. -/
theorem turnWeight_succ (n : ℕ) (e : D) :
    C.turnWeight (n + 1) e =
      C.cornerA e * C.y (C.rot e) * C.turnWeight n (C.dest e (turn false)) := by
  rw [turnWeight, turnWeight, wordPow, act_append, act_turn_false, pow_succ]
  ring

/-- One turn more adds a term to the sum. -/
theorem turnSum_succ (n : ℕ) (e : D) :
    C.turnSum (n + 1) e = C.turnSum n (C.dest e (turn false)) +
      C.cornerB e * C.y (C.rot e) * C.turnWeight n (C.dest e (turn false)) := by
  rw [turnSum, turnSum, turnWeight, wordPow, act_append, act_turn_false, pow_succ]
  ring

/-- No turn has weight one. -/
theorem turnWeight_zero (e : D) : C.turnWeight 0 e = 1 := by
  simp [turnWeight, wordPow, act]

/-- No turn has sum zero. -/
theorem turnSum_zero (e : D) : C.turnSum 0 e = 0 := by
  simp [turnSum, wordPow, act]

/-- The weight of turns is a positive Laurent expression. -/
theorem isLaurentPos_turnWeight (n : ℕ) (e : D) : C.IsLaurentPos (C.turnWeight n e) := by
  induction n generalizing e with
  | zero => rw [turnWeight_zero]; exact .one
  | succ n ih =>
    rw [turnWeight_succ]
    exact ((IsLaurentPos.cornerA e).mul (.mono (C.y_mem _))).mul (ih _)

/-- The sum of turns has the sign of their number. -/
theorem isLaurentPos_turnSum (n : ℕ) (e : D) : C.IsLaurentPos (C.turnSum (n + 1) e) := by
  induction n generalizing e with
  | zero =>
    rw [turnSum_succ, turnSum_zero, turnWeight_zero, zero_add, mul_one]
    exact (IsLaurentPos.cornerB e).mul (.mono (C.y_mem _))
  | succ n ih =>
    rw [turnSum_succ]
    exact (ih _).add
      (((IsLaurentPos.cornerB e).mul (.mono (C.y_mem _))).mul (C.isLaurentPos_turnWeight _ _))

/-- The sum of turns apart from its last term. -/
theorem exists_turnSum_eq (n : ℕ) (e : D) :
    ∃ R, (R = 0 ∨ C.IsLaurentPos R) ∧ C.turnSum (n + 1) e = R +
      C.cornerB ((fun c => C.glue (C.rot c))^[n] e) *
        C.y (C.rot ((fun c => C.glue (C.rot c))^[n] e)) := by
  induction n generalizing e with
  | zero =>
    exact ⟨0, .inl rfl, by simp [turnSum_succ, turnSum_zero, turnWeight_zero]⟩
  | succ n ih =>
    obtain ⟨R, hR, h⟩ := ih (C.dest e (turn false))
    have hy : C.IsLaurentPos
        (C.cornerB e * C.y (C.rot e) * C.turnWeight (n + 1) (C.dest e (turn false))) :=
      ((IsLaurentPos.cornerB e).mul (.mono (C.y_mem _))).mul (C.isLaurentPos_turnWeight _ _)
    refine ⟨R + C.cornerB e * C.y (C.rot e) * C.turnWeight (n + 1) (C.dest e (turn false)),
      .inr ?_, ?_⟩
    · rcases hR with rfl | hR
      · rwa [zero_add]
      · exact hR.add hy
    · rw [turnSum_succ, h, Function.iterate_succ_apply]
      simp only [turn, dest]
      ring

/-- The coefficients of the circuit in terms of turns. -/
theorem circuit_eq (e : D) :
    C.circuit e = (C.turnWeight (C.period e) e, -C.turnSum (C.period e) e) := by
  simp [circuit, turnWeight, turnSum]

/-- The vector of a notched cusp in terms of turns. -/
theorem notchVec_eq (e : D) :
    C.notchVec e =
      ((1 - C.turnWeight (C.period e) e) / C.x e, C.turnSum (C.period e) e / C.x e) := by
  simp [notchVec, circuit_eq]

/-- The weight of a circuit is a monomial. -/
theorem turnWeight_period_mem (e : D) : C.turnWeight (C.period e) e ∈ C.mono := by
  have h := C.circuit_fst_mem e
  rwa [circuit_eq] at h

variable [Finite D]

/-- The sum over the corners at the cusp of the dart, split into the terms at the two corners next
to the dart and the rest. -/
theorem turnSum_period (e : D) :
    (C.glue (C.rot e) = e ∧
      C.turnSum (C.period e) e =
        C.turnWeight (C.period e) e * (C.x (C.rot (C.rot e)) / C.x (C.rot e)) ∧
      C.turnSum (C.period e) e =
        C.y e * (C.x (C.rot (C.glue e)) / C.x (C.rot (C.rot (C.glue e))))) ∨
    ∃ R, (R = 0 ∨ C.IsLaurentPos R) ∧ C.turnSum (C.period e) e =
      C.turnWeight (C.period e) e * (C.x (C.rot (C.rot e)) / C.x (C.rot e)) +
        C.y e * (C.x (C.rot (C.glue e)) / C.x (C.rot (C.rot (C.glue e)))) + R := by
  obtain ⟨n, hn⟩ : ∃ n, C.period e = n + 1 :=
    Nat.exists_eq_add_of_le' (C.period_pos e)
  set g := (fun c => C.glue (C.rot c))^[n] e with hgdef
  have hg : C.rot g = C.glue e := by
    have h : C.glue (C.rot g) = e := by
      have := C.dest_wordPow_period e
      rwa [dest_wordPow_turn, hn, Function.iterate_succ_apply'] at this
    calc C.rot g = C.glue (C.glue (C.rot g)) := (C.glue_glue _).symm
      _ = C.glue e := by rw [h]
  have hg2 : C.rot (C.rot (C.glue e)) = g := by rw [← hg, C.rot_rot_rot]
  have hlast : C.cornerB g * C.y (C.rot g) =
      C.y e * (C.x (C.rot (C.glue e)) / C.x (C.rot (C.rot (C.glue e)))) := by
    rw [hg2, hg, C.y_glue, Chart.cornerB, hg, mul_comm]
  have h0 := C.x_ne_zero e
  have h1 := C.x_ne_zero (C.rot e)
  have hfirst : C.cornerB e * C.y (C.rot e) * C.turnWeight n (C.dest e (turn false)) =
      C.turnWeight (n + 1) e * (C.x (C.rot (C.rot e)) / C.x (C.rot e)) := by
    rw [turnWeight_succ, Chart.cornerA, Chart.cornerB]
    field_simp
  rcases n with _ | n
  · simp only [Function.iterate_zero, id_eq] at hgdef
    rw [hgdef] at hg hlast
    refine .inl ⟨by rw [hg, C.glue_glue], ?_, ?_⟩
    · rw [hn, ← hfirst, turnSum_succ, turnSum_zero, zero_add]
    · rw [hn, turnSum_succ, turnSum_zero, turnWeight_zero, zero_add, mul_one, hlast]
  · obtain ⟨R, hR, h⟩ := C.exists_turnSum_eq n (C.dest e (turn false))
    refine .inr ⟨R, hR, ?_⟩
    have hgn : (fun c => C.glue (C.rot c))^[n] (C.dest e (turn false)) = g := by
      rw [hgdef, Function.iterate_succ_apply]
      rfl
    rw [hgn, hlast] at h
    rw [hn, turnSum_succ, h, hfirst]
    ring

/-- The determinant of the plain cusp at the start of a dart with the notched cusp at its end. -/
theorem laurentSign_det₂_notch_neighbour (e : D) :
    C.LaurentSign (det₂ ((1, 0) : L × L) (C.notchVec e))
      (det₂ ((1, 0) : ℤ × ℤ) (0, (C.period e : ℤ))) := by
  obtain ⟨n, hn⟩ : ∃ n, C.period e = n + 1 := Nat.exists_eq_add_of_le' (C.period_pos e)
  rw [notchVec_eq, hn]
  refine LaurentSign.of_pos ?_ ?_
  · simp [det₂]
  · have := (C.isLaurentPos_turnSum n e).mul (IsLaurentPos.x_inv e)
    simpa [det₂, div_eq_mul_inv] using this

/-- The determinant of the third vertex of the face of a dart with the notched cusp at the end of
the dart. -/
theorem laurentSign_det₂_notch_rot (e : D) :
    C.LaurentSign (det₂ (C.act e [.rot] (0, 1)) (C.notchVec e))
      (det₂ (actInt [.rot] (0, 1)) (0, (C.period e : ℤ))) := by
  set e' := C.dest e (turn false) with he'
  obtain ⟨m, hm, h⟩ := C.exists_act_turn_endVec e true
  simp only [endVec, if_true, ← he'] at h
  have key := C.laurentSign_det₂_notch_neighbour e'
  rw [← C.laurentSign_det₂_act_iff e (turn false)] at key
  rw [show C.period e = C.period e' from (C.period_dest_turn e).symm]
  rw [h, act_turn_false, actInt_turn_false, actInt_turn_false] at key
  have hc : C.IsLaurentPos (C.y (C.rot e) * m)⁻¹ :=
    IsLaurentPos.mono_inv (C.mono.mul_mem (C.y_mem _) hm)
  refine LaurentSign.of_mul_left (c := C.y (C.rot e) * m) ?_
    (C.mono_ne_zero (C.mono.mul_mem (C.y_mem _) hm)) hc
  convert key.neg using 1
  · simp only [act, det₂]
    ring
  · simp [actInt, det₂]

/-- The notched cusps at the two ends of an edge. -/
theorem laurentSign_det₂_notch_edge (hrot : ∀ d, C.rot d ≠ d) (e : D) :
    C.LaurentSign (det₂ (C.act e [.glue] (C.notchVec (C.glue e))) (C.notchVec e))
      (det₂ (actInt [.glue] (0, (C.period (C.glue e) : ℤ))) (0, (C.period e : ℤ))) := by
  set f := C.glue e with hf
  have hfe : C.glue f = e := C.glue_glue e
  have hxf : C.x f = C.x e := C.x_glue e
  set c := C.turnWeight (C.period e) e with hc
  set c' := C.turnWeight (C.period f) f with hc'
  set S := C.turnSum (C.period e) e with hS
  set S' := C.turnSum (C.period f) f with hS'
  have hcL : C.IsLaurentPos c := .mono (C.turnWeight_period_mem e)
  have hc'L : C.IsLaurentPos c' := .mono (C.turnWeight_period_mem f)
  have hyL : C.IsLaurentPos (C.y e) := .mono (C.y_mem e)
  set q := C.x (C.rot (C.rot e)) / C.x (C.rot e) with hq
  set r := C.x (C.rot f) / C.x (C.rot (C.rot f)) with hr
  have hq0 : q ≠ 0 := div_ne_zero (C.x_ne_zero _) (C.x_ne_zero _)
  have hr0 : r ≠ 0 := div_ne_zero (C.x_ne_zero _) (C.x_ne_zero _)
  have hqL : C.IsLaurentPos q := .x_div_x _ _
  have hrL : C.IsLaurentPos r := .x_div_x _ _
  have hqiL : C.IsLaurentPos q⁻¹ := by rw [hq, inv_div]; exact .x_div_x _ _
  have hriL : C.IsLaurentPos r⁻¹ := by rw [hr, inv_div]; exact .x_div_x _ _
  have e1 : C.x (C.rot (C.rot f)) / C.x (C.rot f) = r⁻¹ := by rw [hr, inv_div]
  have e2 : C.x (C.rot e) / C.x (C.rot (C.rot e)) = q⁻¹ := by rw [hq, inv_div]
  have hyf : C.y f = C.y e := by rw [hf, C.y_glue]
  -- adding a nonnegative term keeps positivity
  have hadd : ∀ {a b : L}, C.IsLaurentPos a → (b = 0 ∨ C.IsLaurentPos b) →
      C.IsLaurentPos (a + b) := fun {a b} ha hb => by
    rcases hb with rfl | hb
    · rwa [add_zero]
    · exact ha.add hb
  have hmul : ∀ {a b : L}, C.IsLaurentPos a → (b = 0 ∨ C.IsLaurentPos b) →
      (a * b = 0 ∨ C.IsLaurentPos (a * b)) := fun {a b} ha hb =>
    hb.imp (fun h => by rw [h, mul_zero]) ha.mul
  have hmain : C.IsLaurentPos (S * S' + C.y e * (1 - c) * (1 - c')) := by
    rcases C.turnSum_period e with ⟨hE, ha, hb⟩ | ⟨R, hR, ha⟩ <;>
      rcases C.turnSum_period f with ⟨hF, ha', hb'⟩ | ⟨R', hR', ha'⟩ <;>
      simp only [← hS, ← hc, ← hq, ← hf, ← hr] at ha <;>
      simp only [← hS', ← hc', e1, hfe, e2, hyf] at ha' <;>
      (try simp only [← hS, ← hf, ← hr] at hb) <;>
      (try simp only [← hS', hfe, e2, hyf] at hb')
    · exfalso
      have h1 : C.rot e = f := by
        calc C.rot e = C.glue (C.glue (C.rot e)) := (C.glue_glue _).symm
          _ = f := by rw [hE, hf]
      have h2 : C.rot f = e := by
        calc C.rot f = C.glue (C.glue (C.rot f)) := (C.glue_glue _).symm
          _ = e := by rw [hF, hfe]
      refine hrot e ?_
      calc C.rot e = C.rot (C.rot (C.rot e)) := by rw [h1, h2, h1]
        _ = e := C.rot_rot_rot e
    · have key : S * S' + C.y e * (1 - c) * (1 - c') =
          C.y e + C.y e * c * c' + S * R' := by
        rw [ha'] at *
        have k1 : S * (c' * r⁻¹) = C.y e * c' := by rw [hb]; field_simp
        have k2 : S * (C.y e * q⁻¹) = C.y e * c := by rw [ha]; field_simp
        linear_combination k1 + k2
      rw [key]
      exact hadd (hyL.add ((hyL.mul hcL).mul hc'L))
        (hmul (by rw [ha]; exact hcL.mul hqL) hR')
    · have key : S * S' + C.y e * (1 - c) * (1 - c') =
          C.y e + C.y e * c * c' + S' * R := by
        have k1 : c * q * S' = C.y e * c := by rw [hb']; field_simp
        have k2 : C.y e * r * S' = C.y e * c' := by rw [ha']; field_simp
        rw [ha]
        linear_combination k1 + k2
      rw [key]
      exact hadd (hyL.add ((hyL.mul hcL).mul hc'L))
        (hmul (by rw [hb']; exact hyL.mul hqiL) hR)
    · have key : S * S' + C.y e * (1 - c) * (1 - c') =
          C.y e + C.y e * c * c' + c * c' * q * r⁻¹ + C.y e * C.y e * r * q⁻¹ +
            (c * q + C.y e * r) * R' + (c' * r⁻¹ + C.y e * q⁻¹) * R + R * R' := by
        rw [ha, ha']
        field_simp
        ring
      rw [key]
      refine hadd (hadd (hadd ((((hyL.add ((hyL.mul hcL).mul hc'L)).add
        (((hcL.mul hc'L).mul hqL).mul hriL)).add (((hyL.mul hyL).mul hrL).mul hqiL)))
        (hmul ((hcL.mul hqL).add (hyL.mul hrL)) hR'))
        (hmul ((hc'L.mul hriL).add (hyL.mul hqiL)) hR)) ?_
      rcases hR with rfl | hR
      · exact .inl (zero_mul R')
      · exact hmul hR hR'
  have hp : (0 : ℤ) < C.period f * C.period e :=
    mul_pos (by exact_mod_cast C.period_pos f) (by exact_mod_cast C.period_pos e)
  rw [notchVec_eq, notchVec_eq, hxf, ← hS, ← hS', ← hc, ← hc']
  have hfin := (LaurentSign.of_pos hp
    (((IsLaurentPos.x_inv e).mul (IsLaurentPos.x_inv e)).mul hmain)).neg
  convert hfin using 1
  · simp only [act, det₂]
    ring
  · simp [actInt, det₂]

/-- A vector between the two neighbours of a cusp on either side of a face has a determinant with
the notched cusp of the sign of the integers. -/
theorem laurentSign_det₂_notch_of_sector (e : D) (a : L × L) (n : ℤ × ℤ)
    (h₀ : C.LaurentSign (det₂ a (C.act e [.glue] (0, 1))) (det₂ n (actInt [.glue] (0, 1))))
    (h₁ : C.LaurentSign (det₂ a (C.act e [.rot] (0, 1))) (det₂ n (actInt [.rot] (0, 1))))
    (hs : 0 ≤ -n.2 * (n.1 + n.2)) :
    C.LaurentSign (det₂ a (C.notchVec e)) (det₂ n (0, (C.period e : ℤ))) := by
  have k₀ := C.laurentSign_det₂_notch_neighbour e
  have k₁ := (C.laurentSign_det₂_notch_rot e).neg
  have hg : det₂ a (C.act e [.glue] (0, 1)) = a.2 := by simp [act, det₂]
  have hg' : det₂ n (actInt [.glue] (0, 1)) = n.2 := by simp [actInt, det₂]
  rw [hg, hg'] at h₀
  set k := (C.period e : ℤ) with hk
  have e0 : det₂ ((1, 0) : ℤ × ℤ) (0, k) = k := by simp [det₂]
  have e1 : -det₂ (actInt [.rot] (0, 1)) ((0, k) : ℤ × ℤ) = k := by simp [actInt, det₂]
  have e2 : det₂ n (actInt [.rot] (0, 1)) = n.1 + n.2 := by simp [actInt, det₂]
  rw [e0] at k₀
  rw [e1] at k₁
  rw [e2] at h₁
  have hk0 : 0 < k := by
    rw [hk]
    exact_mod_cast C.period_pos e
  have h := (h₁.mul k₀).add (h₀.neg.mul k₁) (by nlinarith [mul_nonneg hs (mul_pos hk0 hk0).le])
  refine LaurentSign.of_mul_left (c := C.cornerB e) ?_
    (C.pos.ne_zero (C.cornerB_mem e).1) (by rw [Chart.cornerB, inv_div]; exact .x_div_x _ _)
  convert h using 1
  · simp [act, det₂]
    ring
  · simp [det₂]
    ring

end Cluster.Farey.Chart

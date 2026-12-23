import Canon.Lemmas.DefectTQFT.Gray.Blend
import Canon.Lemmas.DefectTQFT.Gray.Grid.Straightening

/-!
# Separating two bands of a converging profile

The surfaces of a step with `n₂` further surfaces after them, spaced evenly together, are carried
to two bands: the step in the first, the further surfaces spaced evenly in the second. The map
increases along every line, follows the surfaces in time and has prescribed values at both ends
of the time, so maps of consecutive steps fit together.

## Main definitions and results

* `DefectTQFT.spot`, `DefectTQFT.convergeSpot`: even positions and converging ones.
* `DefectTQFT.IsSplit`: maps that separate evenly spaced markers into two bands.
* `DefectTQFT.exists_isSplit`, `DefectTQFT.exists_profile_straightening`.
-/

open Set

namespace DefectTQFT

/-- The position with real index `j` of `N` evenly spaced positions counted from the top. -/
noncomputable def spot (N : ℕ) (j : ℝ) : ℝ := 1 - (j + 1) / ((N : ℝ) + 1)

/-- A later position is lower. -/
theorem spot_lt_spot (N : ℕ) {i j : ℝ} (h : i < j) : spot N j < spot N i :=
  sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) (by positivity)) 1

/-- A position is no higher than an earlier one. -/
theorem spot_le_spot (N : ℕ) {i j : ℝ} (h : i ≤ j) : spot N j ≤ spot N i :=
  sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) 1

/-- Positions with index between `-1` and `N` are inside the unit interval. -/
theorem spot_mem (N : ℕ) {j : ℝ} (h : -1 < j) (h' : j < N) : spot N j ∈ Ioo (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact ⟨sub_pos.2 ((div_lt_one hN).2 (by linarith)),
    sub_lt_self _ (div_pos (by linarith) hN)⟩

/-- Positions with the same index agree and conversely. -/
theorem spot_eq_spot (N : ℕ) {i j : ℝ} : spot N i = spot N j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (spot_lt_spot N h').ne'
  · exact h'
  · exact absurd h (spot_lt_spot N h').ne

/-- The position after converging of the surface with index `i`, a block of `m` surfaces after
the first `L` having become one. -/
def convergeIndex (L m i : ℕ) : ℕ := if i < L then i else if i < L + m then L else i + 1 - m

/-- The position of the surface with index `i` among `N`, a share `π` of the way to the point
where a block of `m` surfaces after the first `L` meets. -/
noncomputable def convergeSpot (π : ℝ) (L m N i : ℕ) : ℝ :=
  converge (spot N i) (spot (N - m + 1) (convergeIndex L m i)) π

/-- A map that carries `0` and `1` to `lo` and `hi` and `n₁ + n₂` evenly spaced positions to
evenly spaced positions in the bands from `c₁` of width `w₁` and from `c₂` of width `w₂`. -/
structure IsSplit (n₁ n₂ : ℕ) (lo hi c₁ w₁ c₂ w₂ : ℝ) (J : ℝ → ℝ) : Prop where
  piecewiseAffine : IsPiecewiseAffine J
  strictMono : StrictMono J
  of_le : ∀ x ≤ 0, J x = x + lo
  of_ge : ∀ x, 1 ≤ x → J x = x - 1 + hi
  first : ∀ i < n₁, J (spot (n₁ + n₂) i) = c₁ + w₁ * spot n₁ i
  second : ∀ r < n₂, J (spot (n₁ + n₂) (n₁ + r : ℕ)) = c₂ + w₂ * spot n₂ r

/-- The first `n₁` evenly spaced positions before converging are those of a splitting map. -/
theorem IsSplit.apply_convergeSpot_zero {L k R n₂ i : ℕ} {lo hi c₁ w₁ c₂ w₂ : ℝ} {J : ℝ → ℝ}
    (h : IsSplit (L + k + R) n₂ lo hi c₁ w₁ c₂ w₂ J) (hi' : i < L + k + R + n₂) :
    J (convergeSpot 0 L k (L + k + R + n₂) i) =
      if i < L + k + R then c₁ + w₁ * convergeSpot 0 L k (L + k + R) i
      else c₂ + w₂ * spot n₂ ((i - (L + k + R) : ℕ) : ℝ) := by
  simp only [convergeSpot, converge, zero_mul, add_zero]
  split_ifs with hs
  · exact h.first i hs
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hs)
    rw [Nat.add_sub_cancel_left]
    exact h.second r (by lia)

/-- The increasing markers `lo`, the values of `f` from the last to the first, and `hi`. -/
def withBounds (T : ℕ) (lo hi : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then lo else if k ≤ T then f (T - k) else hi

/-- The marker of the value `f q`. -/
theorem withBounds_sub {T : ℕ} (lo hi : ℝ) (f : ℕ → ℝ) {q : ℕ} (hq : q < T) :
    withBounds T lo hi f (T - q) = f q := by
  rw [withBounds, if_neg (by lia), if_pos (by lia), show T - (T - q) = q by lia]

/-- A property of neighbours that holds at both ends and inside holds for the markers. -/
theorem forall_withBounds {T : ℕ} {lo hi lo' hi' : ℝ} {f f' : ℕ → ℝ}
    {r : ℝ → ℝ → ℝ → ℝ → Prop} (h₀ : T = 0 → r lo hi lo' hi')
    (hlo : 0 < T → r lo (f (T - 1)) lo' (f' (T - 1)))
    (hmid : ∀ q, q + 1 < T → r (f (q + 1)) (f q) (f' (q + 1)) (f' q))
    (hhi : 0 < T → r (f 0) hi (f' 0) hi') :
    ∀ k < T + 1, r (withBounds T lo hi f k) (withBounds T lo hi f (k + 1))
      (withBounds T lo' hi' f' k) (withBounds T lo' hi' f' (k + 1)) := by
  intro k hk
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · obtain rfl : k = 0 := by lia
    simpa [withBounds] using h₀ rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa [withBounds, Nat.succ_le_of_lt hT] using hlo hT
  by_cases hkT : k + 1 ≤ T
  · simp only [withBounds, hk0.ne', show k ≤ T by lia, hkT, Nat.succ_ne_zero, if_false, if_true]
    rw [show T - k = T - (k + 1) + 1 by lia]
    exact hmid _ (by lia)
  · obtain rfl : k = T := by lia
    simp only [withBounds, hk0.ne', le_rfl, hkT, Nat.succ_ne_zero, if_false, if_true, Nat.sub_self]
    exact hhi hT

/-- Markers with bounds weakly increase. -/
theorem withBounds_le {T : ℕ} {lo hi : ℝ} {f : ℕ → ℝ} (hlh : lo ≤ hi)
    (hf : ∀ q, q + 1 < T → f (q + 1) ≤ f q) (hlo : ∀ q < T, lo ≤ f q) (hhi : ∀ q < T, f q ≤ hi) :
    ∀ k < T + 1, withBounds T lo hi f k ≤ withBounds T lo hi f (k + 1) :=
  forall_withBounds (r := fun a b _ _ => a ≤ b) (f' := f) (lo' := lo) (hi' := hi)
    (fun _ => hlh) (fun h => hlo _ (by lia)) hf fun h => hhi _ h

/-- Markers with strict bounds strictly increase. -/
theorem withBounds_lt {T : ℕ} {lo hi : ℝ} {f : ℕ → ℝ} (hlh : lo < hi)
    (hf : ∀ q, q + 1 < T → f (q + 1) < f q) (hlo : ∀ q < T, lo < f q) (hhi : ∀ q < T, f q < hi) :
    ∀ k < T + 1, withBounds T lo hi f k < withBounds T lo hi f (k + 1) :=
  forall_withBounds (r := fun a b _ _ => a < b) (f' := f) (lo' := lo) (hi' := hi)
    (fun _ => hlh) (fun h => hlo _ (by lia)) hf fun h => hhi _ h

/-- Two maps separating markers into bands are at most the width apart. -/
theorem abs_sub_le_of_bounds {J J' : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (hJ : Monotone J)
    (hJ' : Monotone J') (h₀ : ∀ x ≤ 0, J x = x + lo) (h₀' : ∀ x ≤ 0, J' x = x + lo)
    (h₁ : ∀ x, 1 ≤ x → J x = x - 1 + hi) (h₁' : ∀ x, 1 ≤ x → J' x = x - 1 + hi) (x : ℝ) :
    |J x - J' x| ≤ hi - lo := by
  rcases le_total x 0 with hx | hx
  · rw [h₀ x hx, h₀' x hx, sub_self, abs_zero]
    linarith
  rcases le_total 1 x with hx' | hx'
  · rw [h₁ x hx', h₁' x hx', sub_self, abs_zero]
    linarith
  have := hJ hx
  have := hJ' hx
  have := hJ hx'
  have := hJ' hx'
  rw [h₀ 0 le_rfl] at *
  rw [h₀' 0 le_rfl, h₁ 1 le_rfl, h₁' 1 le_rfl] at *
  rw [abs_le]
  constructor <;> linarith

/-- A family of increasing maps is given prescribed values at both ends of the time: there is a
family that is `J` before `0` and `J'` after `1`, and takes a value of the given family at every
point where, in the first and in the last quarter, `J` and `J'` take it too. -/
theorem exists_blend_ends {lo hi : ℝ} {H : ℝ × ℝ → ℝ} {J J' : ℝ → ℝ} (hlh : lo ≤ hi)
    (hH : IsPiecewiseAffine H) (hm : ∀ t, StrictMono fun x => H (x, t))
    (h₀ : ∀ t, ∀ x ≤ 0, H (x, t) = x + lo) (h₁ : ∀ t x, 1 ≤ x → H (x, t) = x - 1 + hi)
    (hJ : IsPiecewiseAffine J) (hJm : StrictMono J) (hJ₀ : ∀ x ≤ 0, J x = x + lo)
    (hJ₁ : ∀ x, 1 ≤ x → J x = x - 1 + hi)
    (hJ' : IsPiecewiseAffine J') (hJm' : StrictMono J') (hJ₀' : ∀ x ≤ 0, J' x = x + lo)
    (hJ₁' : ∀ x, 1 ≤ x → J' x = x - 1 + hi) :
    ∃ G : ℝ × ℝ → ℝ, IsPiecewiseAffine G ∧ (∀ t, StrictMono fun x => G (x, t)) ∧
      (∀ t, ∀ x ≤ 0, G (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → G (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, G (x, t) = J x) ∧ (∀ t, 1 ≤ t → ∀ x, G (x, t) = J' x) ∧
      ∀ t x y, H (x, t) = y → (t ≤ 1 / 4 → J x = y) → (3 / 4 ≤ t → J' x = y) → G (x, t) = y := by
  have hK : 0 ≤ hi - lo := sub_nonneg.2 hlh
  have hin : ∀ z : ℝ × ℝ, |H z - J' z.1| ≤ hi - lo := fun z =>
    abs_sub_le_of_bounds hlh (hm z.2).monotone hJm'.monotone (h₀ z.2) hJ₀' (h₁ z.2) hJ₁' z.1
  have hout : ∀ z : ℝ × ℝ,
      |J z.1 - blend (hi - lo) (4 * z.2 - 3) (H z) (J' z.1)| ≤ hi - lo := fun z =>
    abs_sub_le_of_bounds hlh hJm.monotone (blend_strictMono _ _ (hm z.2) hJm').monotone hJ₀
      (fun x hx => by simp only [h₀ z.2 x hx, hJ₀' x hx, blend_self]) hJ₁
      (fun x hx => by simp only [h₁ z.2 x hx, hJ₁' x hx, blend_self]) z.1
  have hpa := IsPiecewiseAffine.blend (E := ℝ × ℝ) (t := fun z => 4 * z.2) (f := fun z => J z.1)
    (g := fun z => blend (hi - lo) (4 * z.2 - 3) (H z) (J' z.1)) (hi - lo)
    (IsPiecewiseAffine.snd.const_mul 4) (hJ.comp IsPiecewiseAffine.fst)
    (IsPiecewiseAffine.blend (E := ℝ × ℝ) (t := fun z => 4 * z.2 - 3) (f := H)
      (g := fun z => J' z.1) (hi - lo)
      ((IsPiecewiseAffine.snd.const_mul 4).sub (IsPiecewiseAffine.const 3)) hH
      (hJ'.comp IsPiecewiseAffine.fst))
  refine ⟨_, hpa, fun t x y hxy => ?_, fun t x hx => ?_, fun t x hx => ?_, fun t ht x => ?_,
    fun t ht x => ?_, fun t x y hxy k1 k2 => ?_⟩
  · exact blend_lt_blend (hJm hxy) (blend_lt_blend (hm t hxy) (hJm' hxy))
  · simp only [hJ₀ x hx, hJ₀' x hx, h₀ t x hx, blend_self]
  · simp only [hJ₁ x hx, hJ₁' x hx, h₁ t x hx, blend_self]
  · exact blend_eq_left ((hout (x, t)).trans
      (le_mul_of_one_le_right hK (show (1 : ℝ) ≤ 1 - 4 * t by linarith)))
  · have e1 : max ((hi - lo) * (1 - (4 * t - 3))) 0 = 0 := max_eq_right (by nlinarith)
    have e2 : max ((hi - lo) * (1 - 4 * t)) 0 = 0 := max_eq_right (by nlinarith)
    simp [blend, e1, e2]
  · have hinner : blend (hi - lo) (4 * t - 3) (H (x, t)) (J' x) = y := by
      rcases le_total t (3 / 4) with ht | ht
      · rw [blend_eq_left ((hin (x, t)).trans (le_mul_of_one_le_right hK (by linarith))), hxy]
      · rw [hxy, k2 ht, blend_self]
    simp only [hinner]
    rcases le_total t (1 / 4) with ht | ht
    · rw [k1 ht, blend_self]
    · have : max ((hi - lo) * (1 - 4 * t)) 0 = 0 := max_eq_right (by nlinarith)
      simp [blend, this]

variable {lo hi c₁ w₁ c₂ w₂ : ℝ}

/-- Markers can be separated into two bands. -/
theorem exists_isSplit (n₁ n₂ : ℕ) (hlo : lo ≤ c₂) (hmid : c₂ + w₂ ≤ c₁) (hhi : c₁ + w₁ ≤ hi)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) : ∃ J, IsSplit n₁ n₂ lo hi c₁ w₁ c₂ w₂ J := by
  let f := fun q : ℕ => spot (n₁ + n₂) q
  let f' := fun q : ℕ =>
    if q < n₁ then c₁ + w₁ * spot n₁ q else c₂ + w₂ * spot n₂ ((q - n₁ : ℕ) : ℝ)
  have m₁ : ∀ q < n₁, spot n₁ (q : ℝ) ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    spot_mem _ (by linarith [q.cast_nonneg (α := ℝ)]) (by exact_mod_cast hq)
  have m₂ : ∀ r < n₂, spot n₂ (r : ℝ) ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    spot_mem _ (by linarith [q.cast_nonneg (α := ℝ)]) (by exact_mod_cast hq)
  have m : ∀ q < n₁ + n₂, f q ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    spot_mem _ (by linarith [q.cast_nonneg (α := ℝ)]) (by exact_mod_cast hq)
  have m' : ∀ q < n₁ + n₂, f' q ∈ Ioo lo hi := fun q hq => by
    by_cases h : q < n₁
    · simp only [f', h, if_true]
      obtain ⟨h1, h2⟩ := m₁ q h
      constructor <;> nlinarith
    · simp only [f', h, if_false]
      obtain ⟨h1, h2⟩ := m₂ (q - n₁) (by lia)
      constructor <;> nlinarith
  have hp := withBounds_lt (T := n₁ + n₂) one_pos
    (fun q _ => spot_lt_spot _ (by push_cast; linarith)) (fun q hq => (m q hq).1)
    fun q hq => (m q hq).2
  have hq := withBounds_lt (T := n₁ + n₂) (f := f') (by nlinarith : lo < hi)
    (fun q hq => by
      by_cases h : q < n₁ <;> by_cases h' : q + 1 < n₁
      · simp only [f', h, h', if_true]
        exact add_lt_add_right (mul_lt_mul_of_pos_left
          (spot_lt_spot _ (by push_cast; linarith)) hw₁) _
      · simp only [f', h, h', if_true, if_false]
        obtain ⟨h1, h2⟩ := m₁ q h
        obtain ⟨h3, h4⟩ := m₂ (q + 1 - n₁) (by lia)
        nlinarith
      · exact absurd h' (by lia)
      · simp only [f', h, h', if_false]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (spot_lt_spot _
          (Nat.cast_lt.2 (by lia))) hw₂) _) (fun q hq => (m' q hq).1) fun q hq => (m' q hq).2
  obtain ⟨Ψ, hΨ, -, -, hmono, hk, hb, ht⟩ :=
    exists_converging_straightening (E := ℝ) (π := fun _ => 0) (IsPiecewiseAffine.const 0)
      (fun _ => ⟨le_rfl, zero_le_one⟩) hp (fun k hk => (hp k hk).le) hq
      (fun k hk => (hq k hk).le)
      fun k hk => ⟨fun h => absurd h (hp k hk).ne, fun h => absurd h (hq k hk).ne⟩
  refine ⟨fun x => (Ψ (x, 0)).1,
    ⟨IsPiecewiseAffine.fst.comp (hΨ.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 0))),
      hmono 0, fun x hx => ?_, fun x hx => ?_, fun i hi => ?_, fun r hr => ?_⟩⟩
  · rw [hb x 0 (by simpa [withBounds, converge] using hx)]
    simp [withBounds, converge]
  · rw [ht x 0 (by simpa [withBounds, converge] using hx)]
    simp [withBounds, converge]
  · have e := congrArg Prod.fst (hk (n₁ + n₂ - i) (by lia) 0)
    simpa [withBounds, converge, f, f', hi, show n₁ + n₂ - i ≠ 0 by lia,
      show n₁ + n₂ - (n₁ + n₂ - i) = i by lia] using e
  · have e := congrArg Prod.fst (hk (n₂ - r) (by lia) 0)
    simpa [withBounds, converge, f, f', show n₂ - r ≠ 0 by lia,
      show n₂ - r ≤ n₁ + n₂ by lia, show n₁ + n₂ - (n₂ - r) = n₁ + r by lia] using e

/-- The index, before converging, of a marker in a block made `B` long by inserting markers. -/
noncomputable def spreadStart (L B m q : ℕ) : ℝ :=
  if q < L + m then q else if q < L + B then
    (L : ℝ) + m - 1 + ((q : ℝ) - L - m + 1) / ((B : ℝ) - m + 1) else (q : ℝ) - B + m

/-- The index, after converging, of a marker in a block made `B` long by inserting markers. -/
def spreadEnd (L B q : ℕ) : ℕ := if q < L then q else if q < L + B then L else q + 1 - B

/-- Inserted markers keep the indices increasing. -/
theorem spreadStart_lt {L B m : ℕ} (hm : m ≤ B) (q : ℕ) :
    spreadStart L B m q < spreadStart L B m (q + 1) := by
  have hB : (0 : ℝ) < (B : ℝ) - m + 1 := by
    have : (m : ℝ) ≤ B := by exact_mod_cast hm
    linarith
  have frac : ∀ x : ℝ, x < (B : ℝ) - m + 1 → x / ((B : ℝ) - m + 1) < 1 := fun x hx =>
    (div_lt_one hB).2 hx
  simp only [spreadStart]
  by_cases h1 : q + 1 < L + m
  · simp [h1, show q < L + m by lia]
  by_cases h2 : q < L + m
  · have e : (q : ℝ) + 1 = L + m := by exact_mod_cast (by lia : q + 1 = L + m)
    by_cases h3 : q + 1 < L + B
    · have : (0 : ℝ) < ((q : ℝ) + 1 - L - m + 1) / ((B : ℝ) - m + 1) := div_pos (by linarith) hB
      simp [h1, h2, h3]
      linarith
    · have : (B : ℝ) = m := by exact_mod_cast (by lia : B = m)
      simp [h1, h2, h3]
      linarith
  by_cases h3 : q + 1 < L + B
  · simp [h1, h2, h3, show q < L + B by lia]
    exact div_lt_div_of_pos_right (by linarith) hB
  by_cases h4 : q < L + B
  · have e : (q : ℝ) + 1 = L + B := by exact_mod_cast (by lia : q + 1 = L + B)
    have := frac ((q : ℝ) - L - m + 1) (by linarith)
    simp [h1, h2, h3, h4]
    linarith
  · simp [h1, h2, h3, h4]

/-- The indices before converging lie within the range. -/
theorem spreadStart_mem {L B m : ℕ} (hm : m ≤ B) {R q : ℕ} (hq : q < L + B + R) :
    -1 < spreadStart L B m q ∧ spreadStart L B m q < ((L + m + R : ℕ) : ℝ) := by
  have hmB : (m : ℝ) ≤ B := by exact_mod_cast hm
  have hR : (0 : ℝ) ≤ R := R.cast_nonneg
  have hL : (0 : ℝ) ≤ L := L.cast_nonneg
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  simp only [spreadStart]
  push_cast
  split_ifs with h1 h2
  · have : (q : ℝ) < L + m := by exact_mod_cast h1
    have : (0 : ℝ) ≤ q := q.cast_nonneg
    constructor <;> linarith
  · have h3 : (L : ℝ) + m ≤ q := by exact_mod_cast (by lia : L + m ≤ q)
    have h4 : (q : ℝ) + 1 ≤ L + B := by exact_mod_cast (by lia : q + 1 ≤ L + B)
    have hd : (0 : ℝ) < (B : ℝ) - m + 1 := by linarith
    have : 0 < ((q : ℝ) - L - m + 1) / ((B : ℝ) - m + 1) := div_pos (by linarith) hd
    have : ((q : ℝ) - L - m + 1) / ((B : ℝ) - m + 1) < 1 := (div_lt_one hd).2 (by linarith)
    constructor <;> linarith
  · have h3 : (L : ℝ) + B ≤ q := by exact_mod_cast (by lia : L + B ≤ q)
    have h4 : (q : ℝ) + 1 ≤ L + B + R := by exact_mod_cast (by lia : q + 1 ≤ L + B + R)
    constructor <;> linarith

/-- The place of the surface with index `i` among the markers. -/
def blockIndex (L B k i : ℕ) : ℕ := if i < L + k then i else i + B - k

/-- The first `n` values in the band from `c₁`, the others in the band from `c₂`. -/
noncomputable def bands (c₁ w₁ c₂ w₂ : ℝ) (n : ℕ) (f g : ℕ → ℝ) (q : ℕ) : ℝ :=
  if q < n then c₁ + w₁ * f q else c₂ + w₂ * g (q - n)

/-- Even positions with natural indices are inside the unit interval. -/
theorem spot_natCast_mem {N i : ℕ} (h : i < N) : spot N i ∈ Ioo (0 : ℝ) 1 :=
  spot_mem _ (by linarith [i.cast_nonneg (α := ℝ)]) (by exact_mod_cast h)

/-- Inserted markers keep the end indices increasing weakly. -/
theorem spreadEnd_le (L B q : ℕ) : spreadEnd L B q ≤ spreadEnd L B (q + 1) := by
  simp only [spreadEnd]; split_ifs <;> lia

/-- The end indices lie within the range. -/
theorem spreadEnd_lt {L B R q : ℕ} (hq : q < L + B + R) : spreadEnd L B q < L + 1 + R := by
  simp only [spreadEnd]; split_ifs <;> lia

/-- The start index of a surface is its index. -/
theorem spreadStart_blockIndex {L B k : ℕ} (hk : k ≤ B) (i : ℕ) :
    spreadStart L B k (blockIndex L B k i) = (i : ℝ) := by
  by_cases h : i < L + k
  · simp [spreadStart, blockIndex, h]
  · simp only [spreadStart, blockIndex, h, if_false, show ¬i + B - k < L + k by lia,
      show ¬i + B - k < L + B by lia]
    rw [Nat.cast_sub (by lia : k ≤ i + B)]
    push_cast
    ring

/-- The end index of a surface is its index after converging. -/
theorem spreadEnd_blockIndex {L B k : ℕ} (hk : k ≤ B) (i : ℕ) :
    spreadEnd L B (blockIndex L B k i) = convergeIndex L k i := by
  simp only [spreadEnd, blockIndex, convergeIndex]
  split_ifs <;> lia

variable (L B R n₂ : ℕ) (lo hi c₁ w₁ c₂ w₂ : ℝ)

/-- The markers of a step with `n₂` further surfaces, before converging. -/
noncomputable def sourceStart (k : ℕ) : ℕ → ℝ :=
  withBounds (L + B + R + n₂) 0 1 fun q => spot (L + k + R + n₂) (spreadStart L B k q)

/-- The markers of a step with `n₂` further surfaces, after converging. -/
noncomputable def sourceEnd : ℕ → ℝ :=
  withBounds (L + B + R + n₂) 0 1 fun q => spot (L + 1 + R + n₂) (spreadEnd L B q)

/-- The markers in the two bands, before converging. -/
noncomputable def targetStart (k : ℕ) : ℕ → ℝ :=
  withBounds (L + B + R + n₂) lo hi (bands c₁ w₁ c₂ w₂ (L + B + R)
    (fun q => spot (L + k + R) (spreadStart L B k q)) fun r => spot n₂ r)

/-- The markers in the two bands, after converging. -/
noncomputable def targetEnd : ℕ → ℝ :=
  withBounds (L + B + R + n₂) lo hi (bands c₁ w₁ c₂ w₂ (L + B + R)
    (fun q => spot (L + 1 + R) (spreadEnd L B q)) fun r => spot n₂ r)

variable {L B R n₂} {lo hi c₁ w₁ c₂ w₂}

/-- The two families of markers of one block are comparable. -/
theorem exists_markerPair_profile (hlo : lo ≤ c₂) (hmid : c₂ + w₂ ≤ c₁) (hhi : c₁ + w₁ ≤ hi)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {k : ℕ} (hk : k ≤ B) (π : ℝ → ℝ)
    (hπ : ∀ t, π t ∈ Icc (0 : ℝ) 1) :
    ∃ ε M, MarkerPair (L + B + R + n₂ + 1)
      (fun j t => converge (sourceStart L B R n₂ k j) (sourceEnd L B R n₂ j) (π t))
      (fun j t => converge (targetStart L B R n₂ lo hi c₁ w₁ c₂ w₂ k j)
        (targetEnd L B R n₂ lo hi c₁ w₁ c₂ w₂ j) (π t)) ε M := by
  have hlh : lo < hi := by linarith
  have mS : ∀ q < L + B + (R + n₂),
      spot (L + k + R + n₂) (spreadStart L B k q) ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    spot_mem _ (spreadStart_mem hk hq).1
      (by simpa [Nat.add_assoc] using (spreadStart_mem hk hq).2)
  have mS' : ∀ q < L + B + R, spot (L + k + R) (spreadStart L B k q) ∈ Ioo (0 : ℝ) 1 :=
    fun q hq => spot_mem _ (spreadStart_mem hk hq).1 (spreadStart_mem hk hq).2
  have mE : ∀ q < L + B + (R + n₂), spot (L + 1 + R + n₂) (spreadEnd L B q) ∈ Ioo (0 : ℝ) 1 :=
    fun q hq => spot_natCast_mem (by simpa [Nat.add_assoc] using spreadEnd_lt hq)
  have mE' : ∀ q < L + B + R, spot (L + 1 + R) (spreadEnd L B q) ∈ Ioo (0 : ℝ) 1 :=
    fun q hq => spot_natCast_mem (spreadEnd_lt hq)
  have memBands : ∀ f : ℕ → ℝ, (∀ q < L + B + R, f q ∈ Ioo (0 : ℝ) 1) →
      ∀ q < L + B + R + n₂,
        bands c₁ w₁ c₂ w₂ (L + B + R) f (fun r => spot n₂ r) q ∈ Ioo lo hi := fun f hf q hq => by
    simp only [bands]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := hf q h
      constructor <;> nlinarith
    · obtain ⟨h1, h2⟩ := spot_natCast_mem (show q - (L + B + R) < n₂ by lia)
      constructor <;> nlinarith
  have border : ∀ f : ℕ → ℝ, (∀ q < L + B + R, f q ∈ Ioo (0 : ℝ) 1) →
      ∀ q, q < L + B + R → ¬q + 1 < L + B + R → q + 1 < L + B + R + n₂ →
        bands c₁ w₁ c₂ w₂ (L + B + R) f (fun r => spot n₂ r) (q + 1) <
          bands c₁ w₁ c₂ w₂ (L + B + R) f (fun r => spot n₂ r) q := fun f hf q h h' h'' => by
    simp only [bands, if_pos h, if_neg h']
    obtain ⟨h1, h2⟩ := hf q h
    obtain ⟨h3, h4⟩ := spot_natCast_mem (show q + 1 - (L + B + R) < n₂ by lia)
    nlinarith
  refine exists_markerPair_converging π hπ _ _ _ _ _
    (withBounds_lt one_pos (fun q _ => spot_lt_spot _ (spreadStart_lt hk q))
      (fun q hq => (mS q (by lia)).1) fun q hq => (mS q (by lia)).2)
    (withBounds_le zero_le_one (fun q _ => spot_le_spot _ (by exact_mod_cast spreadEnd_le L B q))
      (fun q hq => (mE q (by lia)).1.le) fun q hq => (mE q (by lia)).2.le)
    (withBounds_lt hlh (fun q hq => ?_) (fun q hq => (memBands _ mS' q hq).1)
      fun q hq => (memBands _ mS' q hq).2)
    (withBounds_le hlh.le (fun q hq => ?_) (fun q hq => (memBands _ mE' q hq).1.le)
      fun q hq => (memBands _ mE' q hq).2.le)
    (forall_withBounds (r := fun a b a' b' => a = b ↔ a' = b') (fun _ => ?_) (fun h => ?_)
      (fun q hq => ?_) fun h => ?_)
  · by_cases h : q < L + B + R
    · by_cases h' : q + 1 < L + B + R
      · simp only [bands, if_pos h, if_pos h']
        exact add_lt_add_right (mul_lt_mul_of_pos_left (spot_lt_spot _ (spreadStart_lt hk q)) hw₁) _
      · exact border _ mS' q h h' hq
    · simp only [bands, if_neg h, if_neg (show ¬q + 1 < L + B + R by lia)]
      exact add_lt_add_right (mul_lt_mul_of_pos_left
        (spot_lt_spot _ (Nat.cast_lt.2 (by lia))) hw₂) _
  · by_cases h : q < L + B + R
    · by_cases h' : q + 1 < L + B + R
      · simp only [bands, if_pos h, if_pos h']
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (spot_le_spot _ (by exact_mod_cast spreadEnd_le L B q)) hw₁.le)
      · exact (border _ mE' q h h' hq).le
    · simp only [bands, if_neg h, if_neg (show ¬q + 1 < L + B + R by lia)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (spot_le_spot _ (Nat.cast_le.2 (by lia))) hw₂.le)
  · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h hlh.ne⟩
  · exact ⟨fun e => absurd e (mE _ (by lia)).1.ne,
      fun e => absurd e (memBands _ mE' _ (by lia)).1.ne⟩
  · rw [spot_eq_spot, Nat.cast_inj]
    by_cases h : q < L + B + R
    · by_cases h' : q + 1 < L + B + R
      · simp only [bands, if_pos h, if_pos h', add_right_inj, mul_eq_mul_left_iff, hw₁.ne',
          or_false, spot_eq_spot, Nat.cast_inj]
      · refine ⟨fun e => absurd e ?_, fun e => absurd e (border _ mE' q h h' hq).ne⟩
        simp only [spreadEnd]; split_ifs <;> lia
    · simp only [bands, if_neg h, if_neg (show ¬q + 1 < L + B + R by lia), add_right_inj,
        mul_eq_mul_left_iff, hw₂.ne', or_false, spot_eq_spot, Nat.cast_inj, spreadEnd]
      split_ifs <;> lia
  · exact ⟨fun e => absurd e (mE _ (by lia)).2.ne,
      fun e => absurd e (memBands _ mE' _ (by lia)).2.ne⟩

/-- The share of the way to the meeting point at time `t`. -/
noncomputable def meetShare (t : ℝ) : ℝ := max 0 (1 - |4 * t - 2|)

/-- The share is between `0` and `1`. -/
theorem meetShare_mem (t : ℝ) : meetShare t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

/-- The share is piecewise affine. -/
theorem isPiecewiseAffine_meetShare : IsPiecewiseAffine meetShare := by
  have h : IsPiecewiseAffine fun t : ℝ => 4 * t - 2 :=
    (IsPiecewiseAffine.id.const_mul 4).sub (IsPiecewiseAffine.const 2)
  exact (IsPiecewiseAffine.const (0 : ℝ)).max ((IsPiecewiseAffine.const (1 : ℝ)).sub (h.max h.neg))

/-- The share vanishes in the first and in the last quarter. -/
theorem meetShare_eq_zero {t : ℝ} (ht : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : meetShare t = 0 := by
  refine max_eq_left ?_
  rcases ht with ht | ht
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- Half way through the step the block has met. -/
theorem meetShare_half : meetShare (1 / 2) = 1 := by norm_num [meetShare]

/-- The value of a marker family at the surface with index `i`. -/
theorem converge_source {k i : ℕ} (hk : k ≤ B) (hi : i < L + k + R + n₂) (p : ℝ) :
    converge (sourceStart L B R n₂ k (L + B + R + n₂ - blockIndex L B k i))
        (sourceEnd L B R n₂ (L + B + R + n₂ - blockIndex L B k i)) p =
      convergeSpot p L k (L + k + R + n₂) i := by
  have hq : blockIndex L B k i < L + B + R + n₂ := by
    simp only [blockIndex]; split_ifs <;> lia
  rw [sourceStart, sourceEnd, withBounds_sub _ _ _ hq, withBounds_sub _ _ _ hq,
    spreadStart_blockIndex hk, spreadEnd_blockIndex hk, convergeSpot,
    show L + k + R + n₂ - k + 1 = L + 1 + R + n₂ by lia]

/-- The value of a family of markers in bands at the surface with index `i`. -/
theorem converge_target {k i : ℕ} (hk : k ≤ B) (hik : i < L + k + R + n₂) (p : ℝ) :
    converge (targetStart L B R n₂ lo hi c₁ w₁ c₂ w₂ k (L + B + R + n₂ - blockIndex L B k i))
        (targetEnd L B R n₂ lo hi c₁ w₁ c₂ w₂ (L + B + R + n₂ - blockIndex L B k i)) p =
      bands c₁ w₁ c₂ w₂ (L + k + R) (convergeSpot p L k (L + k + R)) (fun r => spot n₂ r) i := by
  have hq : blockIndex L B k i < L + B + R + n₂ := by
    simp only [blockIndex]; split_ifs <;> lia
  rw [targetStart, targetEnd, withBounds_sub _ _ _ hq, withBounds_sub _ _ _ hq]
  by_cases h : i < L + k + R
  · have h' : blockIndex L B k i < L + B + R := by simp only [blockIndex]; split_ifs <;> lia
    simp only [bands, if_pos h, if_pos h', spreadStart_blockIndex hk, spreadEnd_blockIndex hk,
      convergeSpot, show L + k + R - k + 1 = L + 1 + R by lia]
    simp only [converge]
    ring
  · have h' : ¬blockIndex L B k i < L + B + R := by simp only [blockIndex]; split_ifs <;> lia
    simp only [bands, if_neg h, if_neg h']
    rw [show blockIndex L B k i - (L + B + R) = i - (L + k + R) by
      simp only [blockIndex]; split_ifs <;> lia]
    simp [converge]

/-- A step is separated from `n₂` further surfaces: there is a piecewise affine map, increasing
along every line, which at times up to `1/2` follows the converging of the block of `m` surfaces
and afterwards that of the block of `m'`, carries the point where they meet to that point, and is
`J` before the time `0` and `J'` after the time `1`. -/
theorem exists_profile_straightening {m m' : ℕ} (hlo : lo ≤ c₂) (hmid : c₂ + w₂ ≤ c₁)
    (hhi : c₁ + w₁ ≤ hi) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {J J' : ℝ → ℝ}
    (hJ : IsSplit (L + m + R) n₂ lo hi c₁ w₁ c₂ w₂ J)
    (hJ' : IsSplit (L + m' + R) n₂ lo hi c₁ w₁ c₂ w₂ J') :
    ∃ F : ℝ × ℝ → ℝ, IsPiecewiseAffine F ∧ (∀ t, StrictMono fun x => F (x, t)) ∧
      (∀ t, ∀ x ≤ 0, F (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, F (x, t) = J x) ∧ (∀ t, 1 ≤ t → ∀ x, F (x, t) = J' x) ∧
      (∀ t ≤ 1 / 2, ∀ i < L + m + R + n₂,
        F (convergeSpot (meetShare t) L m (L + m + R + n₂) i, t) =
          bands c₁ w₁ c₂ w₂ (L + m + R) (convergeSpot (meetShare t) L m (L + m + R))
            (fun r => spot n₂ r) i) ∧
      (∀ t, 1 / 2 ≤ t → ∀ i < L + m' + R + n₂,
        F (convergeSpot (meetShare t) L m' (L + m' + R + n₂) i, t) =
          bands c₁ w₁ c₂ w₂ (L + m' + R) (convergeSpot (meetShare t) L m' (L + m' + R))
            (fun r => spot n₂ r) i) ∧
      F (spot (L + 1 + R + n₂) L, 1 / 2) = c₁ + w₁ * spot (L + 1 + R) L := by
  set B := m + m' + 1
  set T := L + B + R + n₂
  have hlh : lo < hi := by linarith
  obtain ⟨ε₀, M₀, h₀⟩ := exists_markerPair_profile (L := L) (B := B) (R := R) (n₂ := n₂) hlo hmid
    hhi hw₁ hw₂ (by lia : m ≤ B) _ meetShare_mem
  obtain ⟨ε₁, M₁, h₁⟩ := exists_markerPair_profile (L := L) (B := B) (R := R) (n₂ := n₂) hlo hmid
    hhi hw₁ hw₂ (by lia : m' ≤ B) _ meetShare_mem
  set e := sourceEnd L B R n₂ with he
  set e' := targetEnd L B R n₂ lo hi c₁ w₁ c₂ w₂ with he'
  let P := fun (j : ℕ) (t : ℝ) => if t ≤ 1 / 2
    then converge (sourceStart L B R n₂ m j) (e j) (meetShare t)
    else converge (sourceStart L B R n₂ m' j) (e j) (meetShare t)
  let Q := fun (j : ℕ) (t : ℝ) => if t ≤ 1 / 2
    then converge (targetStart L B R n₂ lo hi c₁ w₁ c₂ w₂ m j) (e' j) (meetShare t)
    else converge (targetStart L B R n₂ lo hi c₁ w₁ c₂ w₂ m' j) (e' j) (meetShare t)
  have hsplit : ∀ (a b c t : ℝ), 1 / 2 ≤ t →
      (if t ≤ 1 / 2 then converge a c (meetShare t) else converge b c (meetShare t)) =
        converge b c (meetShare t) := fun a b c t ht => by
    split_ifs with h
    · rw [le_antisymm h ht, meetShare_half]
      simp [converge]
    · rfl
  have hpair : MarkerPair (T + 1) P Q (min ε₀ ε₁) (max M₀ M₁) := by
    refine ⟨lt_min h₀.eps_pos h₁.eps_pos, lt_max_of_lt_left h₀.bound_pos, fun j hj t => ?_,
      fun j hj t => ?_, fun j hj t => ?_⟩ <;> simp only [P, Q] <;> split_ifs with ht
    · exact h₀.le j hj t
    · exact h₁.le j hj t
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.2 (h₀.le j hj t))).trans
        (h₀.lower j hj t)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.2 (h₁.le j hj t))).trans
        (h₁.lower j hj t)
    · exact (h₀.upper j hj t).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 (h₀.le j hj t)))
    · exact (h₁.upper j hj t).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 (h₁.le j hj t)))
  have hPQ : ∀ a b c : ℝ, IsPiecewiseAffine fun t => if t ≤ (1 / 2 : ℝ)
      then converge a c (meetShare t) else converge b c (meetShare t) := fun a b c =>
    IsPiecewiseAffine.if_le
      ((IsPiecewiseAffine.const a).add (isPiecewiseAffine_meetShare.mul_const _))
      ((IsPiecewiseAffine.const b).add (isPiecewiseAffine_meetShare.mul_const _))
      continuous_id continuous_const fun t (ht : t = 1 / 2) => by
        rw [ht, meetShare_half]; simp only [converge]; ring
  obtain ⟨Ψ, hΨ, -, -, hmono, hk, hb, ht⟩ :=
    exists_markerHomeomorph hpair (fun j _ => hPQ _ _ _) fun j _ => hPQ _ _ _
  have hbot : ∀ t, ∀ x ≤ 0, (Ψ (x, t)).1 = x + lo := fun t x hx => by
    have e0 : P 0 t = 0 := by simp [P, he, sourceStart, sourceEnd, withBounds, converge]
    have e1 : Q 0 t = lo := by simp [Q, he', targetStart, targetEnd, withBounds, converge]
    rw [hb x t (hx.trans_eq e0.symm), e0, e1]
    ring
  have htop : ∀ t x, 1 ≤ x → (Ψ (x, t)).1 = x - 1 + hi := fun t x hx => by
    have e0 : P (T + 1) t = 1 := by simp [P, T, he, sourceStart, sourceEnd, withBounds, converge]
    have e1 : Q (T + 1) t = hi := by simp [Q, T, he', targetStart, targetEnd, withBounds, converge]
    rw [ht x t (e0.trans_le hx), e0, e1]
  obtain ⟨G, g1, g2, g3, g4, g5, g6, keep⟩ := exists_blend_ends (H := fun z => (Ψ z).1) hlh.le
    (IsPiecewiseAffine.fst.comp hΨ) hmono hbot htop hJ.piecewiseAffine hJ.strictMono hJ.of_le
    hJ.of_ge hJ'.piecewiseAffine hJ'.strictMono hJ'.of_le hJ'.of_ge
  refine ⟨G, g1, g2, g3, g4, g5, g6, fun t ht i hik => ?_, fun t ht i hik => ?_, ?_⟩
  · have hq : T - blockIndex L B m i ≤ T + 1 := by lia
    have hP : P (T - blockIndex L B m i) t = convergeSpot (meetShare t) L m (L + m + R + n₂) i :=
      (if_pos ht).trans (converge_source (by lia) hik _)
    have hQ : Q (T - blockIndex L B m i) t = bands c₁ w₁ c₂ w₂ (L + m + R)
        (convergeSpot (meetShare t) L m (L + m + R)) (fun r => spot n₂ r) i :=
      (if_pos ht).trans (converge_target (lo := lo) (hi := hi) (c₁ := c₁) (w₁ := w₁)
      (c₂ := c₂) (w₂ := w₂) (by lia : m ≤ B) hik (meetShare t))
    refine keep t _ _ ?_ (fun h => ?_) fun h => absurd h (by linarith)
    · rw [← hP, hk _ hq]
      exact hQ
    · rw [meetShare_eq_zero (.inl h)]
      exact hJ.apply_convergeSpot_zero hik
  · have hq : T - blockIndex L B m' i ≤ T + 1 := by lia
    have hP : P (T - blockIndex L B m' i) t = convergeSpot (meetShare t) L m' (L + m' + R + n₂) i :=
      (hsplit _ _ _ t ht).trans (converge_source (by lia) hik _)
    have hQ : Q (T - blockIndex L B m' i) t = bands c₁ w₁ c₂ w₂ (L + m' + R)
        (convergeSpot (meetShare t) L m' (L + m' + R)) (fun r => spot n₂ r) i :=
      (hsplit _ _ _ t ht).trans (converge_target (lo := lo) (hi := hi) (c₁ := c₁)
      (w₁ := w₁) (c₂ := c₂) (w₂ := w₂) (by lia : m' ≤ B) hik (meetShare t))
    refine keep t _ _ ?_ (fun h => absurd h (by linarith)) fun h => ?_
    · rw [← hP, hk _ hq]
      exact hQ
    · rw [meetShare_eq_zero (.inr h)]
      exact hJ'.apply_convergeSpot_zero hik
  · have hL : L < T := by lia
    have hend : spreadEnd L B L = L := by
      simp [spreadEnd, show L < L + B by lia]
    have hP : P (T - L) (1 / 2) = spot (L + 1 + R + n₂) L := by
      simp only [P, le_refl, if_true, meetShare_half, converge, T, he, sourceEnd]
      rw [withBounds_sub _ _ _ hL, hend]
      ring
    have hQ : Q (T - L) (1 / 2) = c₁ + w₁ * spot (L + 1 + R) L := by
      simp only [Q, le_refl, if_true, meetShare_half, converge, T, he', targetEnd]
      rw [withBounds_sub _ _ _ hL, bands, if_pos (by lia : L < L + B + R), hend]
      ring
    refine keep _ _ _ ?_ (fun h => absurd h (by norm_num)) fun h => absurd h (by norm_num)
    rw [← hP, hk _ (by lia)]
    exact hQ

end DefectTQFT

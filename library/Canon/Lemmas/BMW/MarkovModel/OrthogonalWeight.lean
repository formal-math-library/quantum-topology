import Canon.Lemmas.BMW.MarkovModel.DiagramWeights

/-!
# The weights of the orthogonal series

For a highest weight `a` of `SO(m)` in the alcove at `l`, with `k = m / 2` entries, put
`L i = 2 a i + m - 2 - 2 i`.  The weight is the Weyl product of type B or D in `L`, twice that for
type D when the last entry is not zero, over that of the weight zero.  A step changes it by the
ratio of `BMW.Residues.weylRatio`, and where there is no step this ratio vanishes or is `-1` at the
node `exp (-π i / l)`.

## Main definitions

* `BMW.Orthogonal.InAlcove`: the highest weights that occur.
* `BMW.Orthogonal.rows`, `BMW.Orthogonal.rootFactor`, `BMW.Orthogonal.weight`.

## Main results

* `BMW.Orthogonal.weight_up`, `BMW.Orthogonal.weight_down`, `BMW.Orthogonal.root_identity`.
-/

open Finset

namespace BMW

namespace Orthogonal

open Residues

variable {m l : ℕ} {a : Fin (m / 2) → ℕ} {i j : Fin (m / 2)}

/-- The highest weights in the alcove at `l`. -/
def InAlcove (m l : ℕ) (a : Fin (m / 2) → ℕ) : Prop :=
  Antitone a ∧ (∀ i j : Fin (m / 2), i ≠ j → a i + a j + m < l + 3) ∧
    ∀ i : Fin (m / 2), a i + m < l + 3

/-- The shifted rows of a highest weight. -/
noncomputable def rows (a : Fin (m / 2) → ℕ) (i : Fin (m / 2)) : ℝ :=
  2 * (a i : ℝ) + m - 2 - 2 * (i : ℕ)

/-- The factor of the short root: a sine in type B, one in type D. -/
noncomputable def rootFactor (m l : ℕ) (x : ℝ) : ℝ :=
  if Odd m then Real.sin (Real.pi / l * x / 2) else 1

/-- The number of highest weights of `SO(m)` under a diagram. -/
noncomputable def multiplicity (a : Fin (m / 2) → ℕ) : ℝ :=
  if Even m ∧ ∀ i : Fin (m / 2), (i : ℕ) + 1 = m / 2 → a i ≠ 0 then 2 else 1

/-- The weight: the Weyl product over that of the weight zero, counted with multiplicity. -/
noncomputable def weight (l : ℕ) (a : Fin (m / 2) → ℕ) : ℝ :=
  multiplicity a * (weylProd (Real.pi / l) (rootFactor m l) (rows a) /
    weylProd (Real.pi / l) (rootFactor m l) (rows (0 : Fin (m / 2) → ℕ)))

/-- The weight zero is in the alcove. -/
theorem inAlcove_zero (hl : m + 1 ≤ l) : InAlcove m l 0 :=
  ⟨fun _ _ _ => le_rfl, fun i j _ => by simp; omega, fun i => by simp; omega⟩

/-- Moving one entry moves its shifted row by twice as much. -/
theorem rows_update (a : Fin (m / 2) → ℕ) (i : Fin (m / 2)) (c : ℕ) :
    rows (Function.update a i c) =
      Function.update (rows a) i (rows a i + 2 * ((c : ℝ) - a i)) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, rows, rows, Function.update_self]
    ring
  · rw [Function.update_of_ne hj, rows, rows, Function.update_of_ne hj]

/-- The shifted rows as integers: bounds. -/
theorem rows_facts (hm : 3 ≤ m) (ha : InAlcove m l a) (i : Fin (m / 2)) :
    0 ≤ rows a i ∧ rows a i < 2 * l ∧ (Odd m → 1 ≤ rows a i) := by
  have h1 := ha.2.2 i
  have h2 := i.2
  have h3 : (2 : ℝ) * (i : ℕ) + 2 ≤ m := by exact_mod_cast (show 2 * (i : ℕ) + 2 ≤ m by omega)
  have h4 : (a i : ℝ) + m ≤ l + 2 := by exact_mod_cast (show a i + m ≤ l + 2 by omega)
  have h5 : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg _
  have h6 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h7 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, fun ho => ?_⟩
  · unfold rows; linarith
  · unfold rows; linarith
  · obtain ⟨k, hk⟩ := ho
    have h8 : (2 : ℝ) * (i : ℕ) + 3 ≤ m := by exact_mod_cast (show 2 * (i : ℕ) + 3 ≤ m by omega)
    unfold rows; linarith

/-- The sum of two shifted rows. -/
theorem rows_pair (ha : InAlcove m l a) (h : i < j) :
    rows a j < rows a i ∧ rows a i + rows a j ≤ 2 * l - 2 := by
  have hij : (i : ℕ) < j := h
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
  have h2 : (a j : ℝ) ≤ a i := by exact_mod_cast ha.1 h.le
  have h3 : (a i : ℝ) + a j + m ≤ l + 2 := by
    exact_mod_cast (show a i + a j + m ≤ l + 2 by have := ha.2.1 i j h.ne; omega)
  have h4 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast (show 1 ≤ (j : ℕ) by omega)
  have h5 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  unfold rows
  constructor <;> linarith

/-- The cosines of the shifted rows increase. -/
theorem cos_lt (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (h : i < j) :
    Real.cos (Real.pi / l * rows a i) < Real.cos (Real.pi / l * rows a j) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  obtain ⟨h1, h2⟩ := rows_pair ha h
  have h0 := (rows_facts hm ha j).1
  have hθ : 0 < Real.pi / l := div_pos Real.pi_pos hl0
  have hsin : ∀ x : ℝ, 0 < x → x < 2 * l → 0 < Real.sin (Real.pi / l * x / 2) := fun x hx hx' => by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  rw [← sub_neg, Real.cos_sub_cos, ← mul_add, ← mul_sub]
  have := mul_pos (hsin (rows a i + rows a j) (by linarith) (by linarith))
    (hsin (rows a i - rows a j) (by linarith) (by have := (rows_facts hm ha i).2.1; linarith))
  linarith

/-- The cosines of the shifted rows are distinct. -/
theorem cos_ne (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (h : i ≠ j) :
    Real.cos (Real.pi / l * rows a i) ≠ Real.cos (Real.pi / l * rows a j) :=
  (lt_or_gt_of_ne h).elim (fun h => (cos_lt hm hl ha h).ne) fun h => (cos_lt hm hl ha h).ne'

/-- The root factor is positive on the shifted rows. -/
theorem rootFactor_pos (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (i : Fin (m / 2)) :
    0 < rootFactor m l (rows a i) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  obtain ⟨-, h2, h3⟩ := rows_facts hm ha i
  unfold rootFactor
  split_ifs with ho
  · have := h3 ho
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  · exact one_pos

/-- The root factor is odd in type B and even in type D. -/
theorem rootFactor_neg (m l : ℕ) (x : ℝ) :
    rootFactor m l (-x) = if Odd m then -rootFactor m l x else rootFactor m l x := by
  unfold rootFactor
  split_ifs
  · rw [mul_neg, neg_div, Real.sin_neg]
  · rfl

/-- The root factor does not vanish at the shifted rows and their opposites. -/
theorem rootFactor_ne (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (i : Fin (m / 2)) :
    rootFactor m l (rows a i) ≠ 0 ∧ rootFactor m l (-rows a i) ≠ 0 := by
  have h := (rootFactor_pos hm hl ha i).ne'
  refine ⟨h, ?_⟩
  rw [rootFactor_neg]
  split_ifs
  · exact neg_ne_zero.2 h
  · exact h

/-- The multiplicity is one or two. -/
theorem multiplicity_pos (a : Fin (m / 2) → ℕ) : 0 < multiplicity a := by
  unfold multiplicity
  split_ifs <;> norm_num

/-- The weights are positive. -/
theorem weight_pos (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) : 0 < weight l a :=
  mul_pos (multiplicity_pos a) (div_pos
    (weylProd_pos _ _ (rootFactor_pos hm hl ha) fun _ _ => cos_lt hm hl ha)
    (weylProd_pos _ _ (rootFactor_pos hm hl (inAlcove_zero hl))
      fun _ _ => cos_lt hm hl (inAlcove_zero hl)))

/-- The weight zero has weight one. -/
theorem weight_zero (hm : 3 ≤ m) (hl : m + 1 ≤ l) : weight l (0 : Fin (m / 2) → ℕ) = 1 := by
  have hw := weylProd_pos (Real.pi / l) (rootFactor m l) (rootFactor_pos hm hl (inAlcove_zero hl))
    fun _ _ => cos_lt hm hl (inAlcove_zero hl)
  rw [weight, div_self hw.ne', mul_one, multiplicity, if_neg]
  rintro ⟨-, h⟩
  exact h ⟨m / 2 - 1, by omega⟩ (show m / 2 - 1 + 1 = m / 2 by omega) rfl

/-- A weight of type D whose last entry vanishes. -/
def AtWall (a : Fin (m / 2) → ℕ) (i : Fin (m / 2)) : Prop :=
  Even m ∧ (i : ℕ) + 1 = m / 2 ∧ a i = 0

/-- The multiplicity when an entry moves. -/
theorem multiplicity_update (a : Fin (m / 2) → ℕ) (i : Fin (m / 2)) [Decidable (AtWall a i)] :
    multiplicity (Function.update a i (a i + 1)) =
      multiplicity a * (if AtWall a i then 2 else 1) := by
  unfold multiplicity AtWall at *
  by_cases h : Even m ∧ (i : ℕ) + 1 = m / 2 ∧ a i = 0
  · rw [if_pos h, if_pos, if_neg, one_mul]
    · exact fun hh => hh.2 i h.2.1 h.2.2
    · refine ⟨h.1, fun u hu => ?_⟩
      rw [show u = i from Fin.ext (by omega), Function.update_self]
      omega
  · rw [if_neg h, mul_one]
    congr 1
    refine propext (and_congr_right fun he => forall_congr' fun u => imp_congr_right fun hu => ?_)
    rcases eq_or_ne u i with rfl | hui
    · rw [Function.update_self]
      simp only [he, hu, true_and] at h
      simp [h]
    · rw [Function.update_of_ne hui]

/-- A step up multiplies the weight by the ratio. -/
theorem weight_up (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (i : Fin (m / 2))
    [Decidable (AtWall a i)] :
    weight l (Function.update a i (a i + 1)) = weight l a *
      weylRatio (Real.pi / l) (rootFactor m l) (rows a) i (rows a i) *
        (if AtWall a i then 2 else 1) := by
  rw [weight, weight, multiplicity_update, rows_update,
    show rows a i + 2 * (((a i + 1 : ℕ) : ℝ) - a i) = rows a i + 2 by push_cast; ring,
    weylProd_update _ _ _ _ _ (rows a i) (fun j hj => cos_ne hm hl ha hj.symm) rfl rfl
      (rootFactor_ne hm hl ha i).1]
  ring

/-- A step down multiplies the weight by the ratio. -/
theorem weight_down (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (hpos : 0 < a i)
    [Decidable (AtWall (Function.update a i (a i - 1)) i)] :
    weight l (Function.update a i (a i - 1)) *
        (if AtWall (Function.update a i (a i - 1)) i then 2 else 1) =
      weight l a * weylRatio (Real.pi / l) (rootFactor m l) (rows a) i (-rows a i) := by
  have hb : Function.update (Function.update a i (a i - 1)) i
      (Function.update a i (a i - 1) i + 1) = a := by
    rw [Function.update_idem, Function.update_self, Nat.sub_add_cancel hpos, Function.update_eq_self]
  have hf := multiplicity_update (Function.update a i (a i - 1)) i
  rw [hb] at hf
  have hw : weylProd (Real.pi / l) (rootFactor m l) (rows (Function.update a i (a i - 1))) =
      weylProd (Real.pi / l) (rootFactor m l) (rows a) *
        weylRatio (Real.pi / l) (rootFactor m l) (rows a) i (-rows a i) := by
    rw [rows_update, show rows a i + 2 * (((a i - 1 : ℕ) : ℝ) - a i) = rows a i - 2 by
        rw [Nat.cast_sub hpos]; push_cast; ring,
      weylProd_update _ _ _ _ _ (-rows a i) (fun j hj => cos_ne hm hl ha hj.symm) ?_ ?_
        (rootFactor_ne hm hl ha i).1]
    · rw [show -rows a i + 2 = -(rows a i - 2) by ring, rootFactor_neg, rootFactor_neg]
      split_ifs
      · rw [neg_div_neg_eq]
      · rfl
    · rw [show Real.pi / (l : ℝ) * (-rows a i + 2) = -(Real.pi / (l : ℝ) * (rows a i - 2)) by ring,
        Real.cos_neg]
  rw [weight, weight, hw, hf]
  ring

/-- Where there is no step up the ratio vanishes, or it is `-1` at the top for three rows. -/
theorem ratio_up_of_not (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (i : Fin (m / 2))
    (hno : ¬InAlcove m l (Function.update a i (a i + 1))) :
    weylRatio (Real.pi / l) (rootFactor m l) (rows a) i (rows a i) =
        (if m = 3 ∧ a i + 1 = l then -1 else 0) := by
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  by_cases hbot : ∃ u, u < i ∧ a u ≤ a i
  · obtain ⟨u, hu, hle⟩ := hbot
    have hu' : (u : ℕ) < i := hu
    rw [if_neg (by have := i.2; omega)]
    let w : Fin (m / 2) := ⟨(i : ℕ) - 1, by omega⟩
    have hwi : w < i := show (i : ℕ) - 1 < i by omega
    have haw : a w = a i := le_antisymm
      ((ha.1 (show u ≤ w from (by omega : (u : ℕ) ≤ (i : ℕ) - 1))).trans hle) (ha.1 hwi.le)
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.2 ⟨hwi.ne, mem_univ w⟩) ?_)
    have hw : rows a w = rows a i + 2 := by
      rw [rows, rows, haw, show ((w : ℕ) : ℝ) = ((i : ℕ) : ℝ) - 1 by
        rw [show (w : ℕ) = (i : ℕ) - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]]
      ring
    rw [hw, sub_self, zero_div]
  simp only [not_exists, not_and, not_le] at hbot
  have hanti : Antitone (Function.update a i (a i + 1)) := by
    intro u v huv
    rcases eq_or_ne v i with rfl | hv
    · rcases eq_or_ne u v with rfl | hu
      · exact le_rfl
      · rw [Function.update_self, Function.update_of_ne hu]
        exact hbot u (lt_of_le_of_ne huv hu)
    · rw [Function.update_of_ne hv]
      rcases eq_or_ne u i with rfl | hu
      · rw [Function.update_self]; exact (ha.1 huv).trans (Nat.le_succ _)
      · rw [Function.update_of_ne hu]; exact ha.1 huv
  by_cases hm3 : m / 2 = 1
  · have hm' : m = 3 := by
      by_contra h
      omega
    have hsub : ∀ u : Fin (m / 2), u = i := fun u => Fin.ext (by have := u.2; have := i.2; omega)
    have htop : a i + 1 + m = l + 3 := by
      have := ha.2.2 i
      by_contra hne
      exact hno ⟨hanti, fun u v huv => absurd ((hsub u).trans (hsub v).symm) huv, fun u => by
        rw [hsub u, Function.update_self]; omega⟩
    rw [if_pos ⟨hm', by omega⟩, weylRatio, prod_eq_one fun u hu => absurd (hsub u) (ne_of_mem_erase hu),
      mul_one]
    have hrow : rows a i = 2 * (l : ℝ) - 1 := by
      have h1 : (a i : ℝ) + 1 = l := by exact_mod_cast (show a i + 1 = l by omega)
      rw [rows, show ((i : ℕ) : ℝ) = 0 by
        rw [show (i : ℕ) = 0 by have := i.2; omega, Nat.cast_zero]]
      rw [← h1, hm']
      push_cast
      ring
    rw [rootFactor, rootFactor, if_pos (by rw [hm']; decide), if_pos (by rw [hm']; decide), hrow,
      show Real.pi / (l : ℝ) * (2 * (l : ℝ) - 1 + 2) / 2 = Real.pi / l / 2 + Real.pi by
        field_simp; ring,
      show Real.pi / (l : ℝ) * (2 * (l : ℝ) - 1) / 2 = Real.pi - Real.pi / l / 2 by
        field_simp,
      Real.sin_add_pi, Real.sin_pi_sub, neg_div, div_self]
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    rw [div_div, div_lt_iff₀ (by positivity)]
    exact lt_mul_of_one_lt_right Real.pi_pos (by linarith)
  rw [if_neg fun h => hm3 (by omega)]
  obtain ⟨u, hui, hu⟩ : ∃ u, u ≠ i ∧ l + 2 ≤ a i + a u + m := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    refine hno ⟨hanti, fun u v huv => ?_, fun u => ?_⟩
    · rcases eq_or_ne u i with rfl | hu
      · rw [Function.update_self, Function.update_of_ne huv.symm]
        have := hcon v huv.symm
        omega
      · rw [Function.update_of_ne hu]
        rcases eq_or_ne v i with rfl | hv
        · rw [Function.update_self]
          have := hcon u huv
          omega
        · rw [Function.update_of_ne hv]
          exact ha.2.1 u v huv
    · rcases eq_or_ne u i with rfl | hu
      · rw [Function.update_self]
        obtain ⟨v, hv⟩ : ∃ v, v ≠ u := by
          by_cases h0 : (u : ℕ) = 0
          · exact ⟨⟨1, by have := u.2; omega⟩, fun e => by
              rw [← e] at h0; exact one_ne_zero h0⟩
          · exact ⟨⟨0, by omega⟩, fun e => h0 (by rw [← e])⟩
        have := hcon v hv
        omega
      · rw [Function.update_of_ne hu]
        exact ha.2.2 u
  let o : Fin (m / 2) := ⟨0, by omega⟩
  let e : Fin (m / 2) := ⟨1, by omega⟩
  have hoe : o ≠ e := fun h => by simp [o, e, Fin.ext_iff] at h
  have hpair := ha.2.1 o e hoe
  have hai := ha.2.1 i u hui.symm
  have h0 : ∀ v : Fin (m / 2), a v ≤ a o := fun v =>
    ha.1 (show o ≤ v from Nat.zero_le (v : ℕ))
  have h1 : ∀ v : Fin (m / 2), v ≠ o → a v ≤ a e := fun v hv => ha.1 (show e ≤ v from by
    have : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
    exact (show 1 ≤ (v : ℕ) by omega))
  obtain ⟨w, hwi, hsum⟩ : ∃ w, w ≠ i ∧ a i + a w + m = l + 2 ∧ (i : ℕ) + (w : ℕ) = 1 := by
    by_cases hio : i = o
    · refine ⟨e, fun h => hoe (hio ▸ h.symm), ?_, by rw [hio]; rfl⟩
      have := h1 u (hio ▸ hui)
      rw [hio] at hu ⊢
      omega
    · by_cases hie : i = e
      · refine ⟨o, fun h => hoe (h.trans hie), ?_, by rw [hie]; rfl⟩
        have := h0 u
        rw [hie] at hu ⊢
        omega
      · have hlo := hbot o (lt_of_le_of_ne (Nat.zero_le (i : ℕ)) (Ne.symm hio))
        have hle := hbot e (by
          have h2 : (i : ℕ) ≠ 0 := fun h => hio (Fin.ext h)
          have h3 : (i : ℕ) ≠ 1 := fun h => hie (Fin.ext h)
          exact (show 1 < (i : ℕ) by omega))
        have := h0 u
        omega
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.2 ⟨hwi, mem_univ w⟩) ?_)
  have hr : rows a i + 2 = 2 * l - rows a w := by
    have h2 : (a i : ℝ) + a w + m = l + 2 := by exact_mod_cast hsum.1
    have h3 : ((i : ℕ) : ℝ) + (w : ℕ) = 1 := by exact_mod_cast hsum.2
    unfold rows
    linarith
  rw [hr, show Real.pi / (l : ℝ) * (2 * (l : ℝ) - rows a w) =
    2 * Real.pi - Real.pi / (l : ℝ) * rows a w by field_simp, Real.cos_two_pi_sub, sub_self,
    zero_div]

/-- A step down is possible when the entry exceeds the next. -/
theorem inAlcove_down (ha : InAlcove m l a) (h : ∀ v, i < v → a v < a i) :
    InAlcove m l (Function.update a i (a i - 1)) := by
  have hle : ∀ u, Function.update a i (a i - 1) u ≤ a u := fun u => by
    rcases eq_or_ne u i with rfl | hu
    · rw [Function.update_self]; exact Nat.sub_le _ _
    · rw [Function.update_of_ne hu]
  refine ⟨antitone_removeBox ha.1 h, fun u v huv => ?_, fun u => ?_⟩
  · have := ha.2.1 u v huv
    have := hle u
    have := hle v
    omega
  · have := ha.2.2 u
    have := hle u
    omega

/-- Where there is no step down the ratio vanishes, except at the last entry zero: in type B it
is `-1`, in type D it is the ratio upwards. -/
theorem ratio_down_of_not (hm : 3 ≤ m) (hl : m + 1 ≤ l) (ha : InAlcove m l a) (i : Fin (m / 2))
    (hno : ¬(0 < a i ∧ InAlcove m l (Function.update a i (a i - 1)))) :
    weylRatio (Real.pi / l) (rootFactor m l) (rows a) i (-rows a i) =
      (if (i : ℕ) + 1 = m / 2 ∧ a i = 0 then
        (if Odd m then -1 else weylRatio (Real.pi / l) (rootFactor m l) (rows a) i (rows a i))
      else 0) := by
  by_cases hlast : (i : ℕ) + 1 = m / 2 ∧ a i = 0
  · rw [if_pos hlast]
    have hlast' := hlast.1
    split_ifs with ho
    · have hrow : rows a i = 1 := by
        obtain ⟨k, hk⟩ := ho
        have h2 : (m : ℝ) = 2 * ((i : ℕ) : ℝ) + 3 := by
          exact_mod_cast (show m = 2 * (i : ℕ) + 3 by omega)
        rw [rows, hlast.2, h2, Nat.cast_zero]
        ring
      have h1 := (rootFactor_ne hm hl ha i).1
      rw [hrow] at h1
      rw [weylRatio, hrow, show (-1 : ℝ) + 2 = 1 by ring, rootFactor_neg, if_pos ho,
        prod_congr rfl fun j hj => div_self (sub_ne_zero.2 (by
          have := cos_ne hm hl ha (ne_of_mem_erase hj).symm
          rwa [hrow] at this)), prod_const_one, mul_one, div_neg, div_self h1]
    · have hrow : rows a i = 0 := by
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
        have h2 : (m : ℝ) = 2 * ((i : ℕ) : ℝ) + 2 := by
          exact_mod_cast (show m = 2 * (i : ℕ) + 2 by omega)
        rw [rows, hlast.2, h2, Nat.cast_zero]
        ring
      rw [hrow, neg_zero]
  rw [if_neg hlast]
  obtain ⟨v, hiv, hle⟩ : ∃ v, i < v ∧ a i ≤ a v := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    refine hno ⟨?_, inAlcove_down ha hcon⟩
    by_contra h0
    have hk : (i : ℕ) + 1 < m / 2 := by
      have := i.2
      by_contra h1
      exact hlast ⟨by omega, by omega⟩
    have := hcon ⟨(i : ℕ) + 1, hk⟩ (Nat.lt_succ_self (i : ℕ))
    omega
  have hv : (i : ℕ) < v := hiv
  let w : Fin (m / 2) := ⟨(i : ℕ) + 1, by have := v.2; omega⟩
  have hwi : i < w := show (i : ℕ) < (i : ℕ) + 1 by omega
  have haw : a w = a i := le_antisymm (ha.1 hwi.le)
    (hle.trans (ha.1 (show w ≤ v from (by omega : (i : ℕ) + 1 ≤ (v : ℕ)))))
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.2 ⟨hwi.ne', mem_univ w⟩) ?_)
  have hw : -rows a i + 2 = -rows a w := by
    rw [rows, rows, haw, show ((w : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 by
      rw [show (w : ℕ) = (i : ℕ) + 1 from rfl, Nat.cast_add, Nat.cast_one]]
    ring
  rw [hw, mul_neg, Real.cos_neg, sub_self, zero_div]

/-- The quadratic factor of type B or D and its root factor. -/
theorem root_identity (m l : ℕ) (x : ℝ) (hx : phase (Real.pi / l) x ^ 2 ≠ 1) :
    (phase (Real.pi / l) x ^ 2 +
          (if Odd m then 1 - phase (Real.pi / l) (-2) else 0) * phase (Real.pi / l) x +
          (if Odd m then -phase (Real.pi / l) (-2) else -1)) * (1 - phase (Real.pi / l) (-2)) /
        (phase (Real.pi / l) x ^ 2 - 1) =
      (if Odd m then phase (Real.pi / l) (-1) else 1) * (1 - phase (Real.pi / l) (-2)) *
        ((rootFactor m l (x + 2) / rootFactor m l x : ℝ) : ℂ) := by
  set θ := Real.pi / (l : ℝ)
  by_cases ho : Odd m
  · simp only [if_pos ho, rootFactor]
    have h0 := phase_sub_phase_neg θ (x / 2)
    have h2 := phase_sub_phase_neg θ ((x + 2) / 2)
    rw [← mul_div_assoc] at h0 h2
    rw [phase_neg] at h0 h2
    rw [show (x + 2) / 2 = x / 2 + 1 by ring, phase_add θ (x / 2) 1] at h2
    rw [show phase θ x = phase θ (x / 2) ^ 2 by rw [sq, ← phase_add, add_halves]] at hx ⊢
    rw [show phase θ (-2) = (phase θ 1 ^ 2)⁻¹ by
      rw [phase_neg, sq, ← phase_add]; norm_num, phase_neg θ 1]
    have ha := phase_ne_zero θ (x / 2)
    have he := phase_ne_zero θ 1
    have hd : (phase θ (x / 2) ^ 2) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hx
    have hd2 : phase θ (x / 2) ^ 2 - 1 ≠ 0 := fun h => hd (by
      linear_combination (phase θ (x / 2) ^ 2 + 1) * h)
    have hs : (2 * Complex.I * (Real.sin (θ * x / 2) : ℂ)) =
        (phase θ (x / 2) ^ 2 - 1) / phase θ (x / 2) := by
      rw [← h0]; field_simp
    rw [Complex.ofReal_div, ← mul_div_mul_left ((Real.sin (θ * (x + 2) / 2) : ℝ) : ℂ)
      (Real.sin (θ * x / 2) : ℂ) (mul_ne_zero two_ne_zero Complex.I_ne_zero), hs, ← h2]
    generalize phase θ (x / 2) = t at ha hd hd2 ⊢
    generalize phase θ 1 = w at he ⊢
    have hd3 : t ^ 2 + 1 ≠ 0 := fun h => hd (by linear_combination (t ^ 2 - 1) * h)
    rw [show (t ^ 2) ^ 2 + (1 - (w ^ 2)⁻¹) * t ^ 2 + -(w ^ 2)⁻¹ =
        (t ^ 2 + 1) * (t ^ 2 - (w ^ 2)⁻¹) by ring,
      show (t ^ 2) ^ 2 - 1 = (t ^ 2 + 1) * (t ^ 2 - 1) by ring, mul_assoc,
      mul_div_mul_left _ _ hd3]
    field_simp
  · simp only [if_neg ho, rootFactor, div_one, Complex.ofReal_one, zero_mul, add_zero, one_mul,
      mul_one]
    rw [← sub_eq_add_neg]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.2 hx)

end Orthogonal

end BMW

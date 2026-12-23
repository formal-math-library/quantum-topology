/-
Fans of surfaces about a point of a plane.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.StarColouring
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins

/-!
# Fans

A fan about the origin of the plane shows the stack of one word at the slopes `k` above the first
axis and that of a parallel word at the slopes `m` below it. Read counterclockwise from the
direction `0` it is one stack in the angle, of the upper word followed by the flipped lower one;
below the axis the signs of the surfaces are then reversed.

## Main definitions and results

* `DefectTQFT.fanLetters`, `DefectTQFT.fanAngle`, `DefectTQFT.fanMark`
* `DefectTQFT.stackMark_fan`
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- A slope carried to the first coordinate of the direction of unit size with this slope. -/
def slopeCoord (r : ℝ) : ℝ :=
  r / (|r| + 1)

theorem slopeCoord_mem (r : ℝ) : slopeCoord r ∈ Ioo (-1 : ℝ) 1 := by
  have hr : 0 < |r| + 1 := by positivity
  rw [slopeCoord, mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> linarith [le_abs_self r, neg_abs_le r]

theorem strictMono_slopeCoord : StrictMono slopeCoord := fun a b hab => by
  rw [slopeCoord, slopeCoord, div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rw [ha, hb] <;> nlinarith

/-- The angle of a vector off the first axis through its slope. -/
theorem squareAngle_of_slope {u : ℝ × ℝ} :
    (0 < u.2 → squareAngle u = 1 - slopeCoord (u.1 / u.2)) ∧
      (u.2 < 0 → squareAngle u = 3 + slopeCoord (u.1 / -u.2)) := by
  have key : ∀ c : ℝ, 0 < c → slopeCoord (u.1 / c) = u.1 / (|u.1| + c) := fun c hc => by
    rw [slopeCoord, abs_div, abs_of_pos hc]
    field_simp
  constructor <;> intro h
  · rw [squareAngle, if_pos h.le, key _ h, abs_of_pos h]
  · rw [squareAngle, if_neg (not_le.2 h), key _ (neg_pos.2 h), abs_of_neg h]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}

/-- The letters of a fan counterclockwise: those above, then those below backwards and flipped. -/
def fanLetters (U Lo : List (D.Label 2 × ℤˣ)) : List (D.Label 2 × ℤˣ) :=
  U ++ (Lo.map fun p => (p.1, -p.2)).reverse

/-- The angle of the letter with an index in a fan with `n` letters above at the slopes `k` and
`n'` below at the slopes `m`. -/
def fanAngle (n n' : ℕ) (k m : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n then 1 - slopeCoord (k i) else 3 + slopeCoord (m (n' - 1 - (i - n)))

variable (A) in
/-- The mark of the fan of the words `U` above and `Lo` below, from the bulk `s₀` to `e₀`, in the
direction `u`. -/
def fanMark (s₀ e₀ : D.Label 3) (U Lo : List (D.Label 2 × ℤˣ)) (k m : ℕ → ℝ) (u : ℝ × ℝ) :
    Mark D.Label :=
  if 0 < u.2 then stackMark A.source A.target s₀ (placed U k) (u.1 / u.2)
  else if u.2 < 0 then stackMark A.source A.target s₀ (placed Lo m) (u.1 / -u.2)
  else .bulk (if 0 < u.1 then s₀ else e₀)

variable {s₀ e₀ : D.Label 3} {U Lo : List (D.Label 2 × ℤˣ)} {k m : ℕ → ℝ}

theorem length_fanLetters : (fanLetters U Lo).length = U.length + Lo.length := by
  simp [fanLetters]

/-- The letters of a fan form a loop of bulks. -/
theorem isChainFrom_fanLetters (hU : IsChainFrom A.data s₀ U e₀)
    (hLo : IsChainFrom A.data s₀ Lo e₀) : IsChainFrom A.data s₀ (fanLetters U Lo) s₀ :=
  hU.append hLo.reverse

theorem strictMonoOn_fanAngle (hk : StrictAntiOn k (Iio U.length))
    (hm : StrictAntiOn m (Iio Lo.length)) :
    StrictMonoOn (fanAngle U.length Lo.length k m) (Iio (fanLetters U Lo).length) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio, length_fanLetters] at hi hj
  have h1 := fun r => slopeCoord_mem r
  unfold fanAngle
  split_ifs with hi' hj' hj'
  · linarith [strictMono_slopeCoord (hk (mem_Iio.2 hi') (mem_Iio.2 hj') hij)]
  · linarith [(h1 (k i)).1, (h1 (m (Lo.length - 1 - (j - U.length)))).1]
  · omega
  · have hlt : Lo.length - 1 - (j - U.length) < Lo.length - 1 - (i - U.length) := by omega
    linarith [strictMono_slopeCoord (hm (mem_Iio.2 (by omega)) (mem_Iio.2 (by omega)) hlt)]

theorem fanAngle_mem (n n' : ℕ) (k m : ℕ → ℝ) (i : ℕ) :
    fanAngle n n' k m i ∈ Ico (0 : ℝ) 4 := by
  unfold fanAngle
  split_ifs
  · constructor <;> linarith [(slopeCoord_mem (k i)).1, (slopeCoord_mem (k i)).2]
  · constructor <;>
      linarith [(slopeCoord_mem (m (n' - 1 - (i - n)))).1,
        (slopeCoord_mem (m (n' - 1 - (i - n)))).2]

/-- The fan does not change along rays. -/
theorem fanMark_smul {r : ℝ} (hr : 0 < r) (u : ℝ × ℝ) :
    fanMark A s₀ e₀ U Lo k m (r • u) = fanMark A s₀ e₀ U Lo k m u := by
  have h : r * u.2 < 0 ↔ u.2 < 0 :=
    ⟨fun h => neg_of_mul_neg_right h hr.le, mul_neg_of_pos_of_neg hr⟩
  simp only [fanMark, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pos_iff_of_pos_left hr, h,
    mul_div_mul_left _ _ hr.ne', neg_mul_eq_mul_neg]

/-- The first axis carries no surface of a fan. -/
theorem ne_zero_of_fanMark {u : ℝ × ℝ} {y : D.Label 2 × ℤˣ}
    (h : fanMark A s₀ e₀ U Lo k m u = .surface y) : u.2 ≠ 0 := fun h0 => by
  simp [fanMark, h0] at h

/-- A fan is a stack in the angle; below the axis the signs are reversed. -/
theorem stackMark_fan (hU : IsChainFrom A.data s₀ U e₀) (hLo : IsChainFrom A.data s₀ Lo e₀)
    (hm : StrictAntiOn m (Iio Lo.length)) {u : ℝ × ℝ} (hu : u ≠ 0) :
    stackMark A.source A.target s₀
        (placed (fanLetters U Lo) fun i => -fanAngle U.length Lo.length k m i) (-squareAngle u) =
      if 0 ≤ u.2 then fanMark A s₀ e₀ U Lo k m u
      else (fanMark A s₀ e₀ U Lo k m u).reverseSurface := by
  set R := (Lo.map fun p => (p.1, -p.2)).reverse
  have hsplit : placed (fanLetters U Lo) (fun i => -fanAngle U.length Lo.length k m i) =
      placed U (fun i => slopeCoord (k i) - 1) ++
        placed R fun j => -3 - slopeCoord (m (Lo.length - 1 - j)) := by
    rw [fanLetters, placed_append,
      placed_congr (h' := fun i => slopeCoord (k i) - 1) fun i hi => by
        rw [fanAngle, if_pos hi]; ring,
      placed_congr (l := R) (h' := fun j => -3 - slopeCoord (m (Lo.length - 1 - j))) fun j _ => by
        rw [fanAngle, if_neg (by omega), Nat.add_sub_cancel_left]; ring]
  have hbnd : (∀ p ∈ placed U (fun i => slopeCoord (k i) - 1), -2 < p.2 ∧ p.2 < 0) ∧
      ∀ p ∈ placed R (fun j => -3 - slopeCoord (m (Lo.length - 1 - j))), p.2 < -2 := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨i, -, e⟩ := exists_index_of_mem_placed hp
    · rw [e]
      constructor <;> linarith [(slopeCoord_mem (k i)).1, (slopeCoord_mem (k i)).2]
    · rw [e]
      linarith [(slopeCoord_mem (m (Lo.length - 1 - i))).1]
  have hend : bulkAfter A.source A.target s₀
      ((placed U fun i => slopeCoord (k i) - 1).map Prod.fst)
      (placed U fun i => slopeCoord (k i) - 1).length = e₀ := by
    rw [map_fst_placed, length_placed]
    exact IsChainFrom.bulkAfter_length hU
  rw [hsplit]
  rcases lt_trichotomy u.2 0 with h | h | h
  · rw [if_neg (not_le.2 h), squareAngle_of_slope.2 h, fanMark, if_neg h.not_gt, if_pos h]
    set r := u.1 / -u.2
    have hb := slopeCoord_mem r
    rw [stackMark_append_right s₀ _ _ fun p hp => by linarith [(hbnd.1 p hp).1, hb.1], hend,
      show -(3 + slopeCoord r) = -3 - slopeCoord r by ring]
    exact stackMark_flip hLo hm (ψ := fun x => -3 - slopeCoord x)
      (fun a b hab => sub_lt_sub_left (strictMono_slopeCoord hab) _) r
  · rw [if_pos h.ge, fanMark, if_neg h.not_gt, if_neg h.not_lt]
    have h1 : u.1 ≠ 0 := fun h1 => hu (Prod.ext h1 h)
    rcases h1.lt_or_gt with h1 | h1
    · have ha : squareAngle u = 2 := by
        rw [squareAngle, if_pos h.ge, h, abs_zero, add_zero, abs_of_neg h1, div_neg,
          div_self h1.ne]
        norm_num
      rw [ha, if_neg h1.not_gt, stackMark_append_left s₀ _ _ hbnd.2,
        stackMark_of_below s₀ _ fun p hp => (hbnd.1 p hp).1, hend]
    · have ha : squareAngle u = 0 := by
        rw [squareAngle, if_pos h.ge, h, abs_zero, add_zero, abs_of_pos h1,
          div_self h1.ne', sub_self]
      rw [ha, if_pos h1, neg_zero, stackMark_of_above s₀]
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact (hbnd.1 p hp).2
      · linarith [hbnd.2 p hp]
  · rw [if_pos h.le, squareAngle_of_slope.1 h, fanMark, if_pos h]
    set r := u.1 / u.2
    have hb := slopeCoord_mem r
    rw [stackMark_append_left s₀ _ _ fun p hp => by linarith [hbnd.2 p hp, hb.1],
      ← map_placed U k (fun x => slopeCoord x - 1), show -(1 - slopeCoord r) =
        slopeCoord r - 1 by ring,
      stackMark_map (ψ := fun x => slopeCoord x - 1)
        fun a b hab => sub_lt_sub_right (strictMono_slopeCoord hab) _]

end DefectTQFT

end

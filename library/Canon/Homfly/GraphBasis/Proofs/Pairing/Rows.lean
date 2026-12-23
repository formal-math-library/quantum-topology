/-
The ends on the coupons of the pairing and the joined legs.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Curves

/-!
# The rows of the coupons of the pairing

On a coupon come the ends of the row and then, hole by hole from the left, the two feet of a loop
or of a hook, with the places of `portPlace`.  The two halves of a leg agree near the sheet and
make one smooth ribbon.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.footEnds`: the ends of the feet, the lower for `false`.
* `SkeinStructure.GraphBasis.Pairing.legList`, `portList`: the bases on a coupon and their places.
* `SkeinStructure.GraphBasis.Pairing.joinedLeg`, `joinedLegNormal`: the joined legs.

## Main results

* `SkeinStructure.GraphBasis.Pairing.map_legColour_legList`: the colours of the bases.
* `SkeinStructure.GraphBasis.Pairing.joinedLeg_eventuallyEq_lower`,
  `joinedLeg_eventuallyEq_upper`: a joined leg is either half where it is defined.
-/

open scoped ContDiff Topology
open RibbonGraphB Set CategoryTheory MonoidalCategory
open DGGPR.Spanning (legPlace legPlace_mem_Ioo strictMono_legPlace endColour)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} {G n : ℕ}

/-- The ends of the feet of the loops of colours `l` on a coupon: for the lower one (`e = false`)
the left foot of each runs down and the right one up, for the upper one the other way round. -/
def footEnds (e : Bool) (l : Fin G → C) : List (C × Bool) :=
  (List.ofFn fun j => [(l j, e), (l j, !e)]).flatten

/-- The bases on a coupon: the ends `e` of the ribbons `f i` of the row, then both of each `g j`. -/
def legList {R : Type*} (f : Fin n → R) (g : Fin G → R) (e : Bool) : List (R × Bool) :=
  (List.ofFn fun i => (f i, e)) ++ (List.ofFn fun j => [(g j, false), (g j, true)]).flatten

/-- The parameters of the bases on a coupon, in their order. -/
def portList (G n : ℕ) : List ℝ :=
  (List.ofFn fun i => legPlace (n + 2 * G) (rowPort G n i)) ++
    (List.ofFn fun j => [legPlace (n + 2 * G) (footPort G n j false),
      legPlace (n + 2 * G) (footPort G n j true)]).flatten

/-- The bases on a coupon are the ends of the row and both ends of each loop. -/
theorem mem_legList {R : Type*} {f : Fin n → R} {g : Fin G → R} {e : Bool} {b : R × Bool} :
    b ∈ legList f g e ↔ (∃ i, b = (f i, e)) ∨ ∃ j, b.1 = g j := by
  simp only [legList, List.mem_append, List.mem_flatten, List.mem_ofFn]
  refine or_congr ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨j, rfl⟩, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨j, by rcases h with rfl | rfl <;> rfl⟩
  · rintro ⟨j, hj⟩
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    obtain ⟨r, e'⟩ := b
    obtain rfl : r = g j := hj
    cases e' <;> simp

/-- The bases on a coupon are different. -/
theorem nodup_legList {R : Type*} {f : Fin n → R} {g : Fin G → R} {e : Bool}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    (legList f g e).Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_ofFn.2 fun i j h => hf (congrArg Prod.fst h),
    List.nodup_flatten.2 ⟨?_, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp
  · refine List.pairwise_ofFn.2 fun i j hij a ha hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    refine hij.ne (hg ?_)
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> exact congrArg Prod.fst h
  · intro a ha b hb hab
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨_, hl, hb⟩ := List.mem_flatten.1 hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hfg i j (congrArg Prod.fst hab)

/-- The number of the port of a foot. -/
theorem footPort_val (j : Fin G) (e : Bool) : (footPort G n j e : ℕ) = n + 2 * j + e.toNat :=
  rfl

/-- The parameters of the bases increase. -/
theorem sortedLT_portList (G n : ℕ) : (portList G n).SortedLT := by
  have h {a b : Fin (n + 2 * G)} (hab : (a : ℕ) < b) :
      legPlace (n + 2 * G) a < legPlace (n + 2 * G) b := strictMono_legPlace _ hab
  rw [List.sortedLT_iff_pairwise]
  refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i j hij => h hij,
    List.pairwise_flatten.2 ⟨?_, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.pairwise_pair]
    exact h (by simp [footPort_val])
  · refine List.pairwise_ofFn.2 fun i j hij a ha b hb => ?_
    have : (i : ℕ) + 1 ≤ j := hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact h (by simp only [footPort_val, Bool.toNat_false, Bool.toNat_true]; omega)
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨_, hl, hb⟩ := List.mem_flatten.1 hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    have := i.2
    rcases hb with rfl | rfl <;>
      exact h (by simp only [footPort_val, rowPort, Fin.val_castAdd]; omega)

/-- The parameters of the bases are inside the base. -/
theorem mem_Ioo_of_mem_portList {x : ℝ} (hx : x ∈ portList G n) : x ∈ Ioo (0 : ℝ) 1 := by
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact legPlace_mem_Ioo _ _
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.1 h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact legPlace_mem_Ioo _ _

/-- The bases go with the parameters when each does. -/
theorem forall₂_legList {R : Type*} {f : Fin n → R} {g : Fin G → R} {e : Bool}
    {P : R × Bool → ℝ → Prop} (hf : ∀ i, P (f i, e) (legPlace (n + 2 * G) (rowPort G n i)))
    (hg : ∀ j e', P (g j, e') (legPlace (n + 2 * G) (footPort G n j e'))) :
    List.Forall₂ P (legList f g e) (portList G n) := by
  refine List.rel_append (List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩)
    (List.rel_flatten (List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩))
  · simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact hf _
  · simp only [List.get_eq_getElem, List.getElem_ofFn, List.forall₂_cons, List.Forall₂.nil,
      and_true]
    exact ⟨hg _ _, hg _ _⟩

section Colour

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {row : List (C × Bool)}

/-- The colours of the bases on a coupon whose ribbons of the row are directed by it and whose
loops run from right to left: those of the row and of the feet. -/
theorem map_legColour_legList (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C)
    (f : Fin row.length → Fin Γ.ribbons) (g : Fin G → Fin Γ.ribbons) (e : Bool) (l : Fin G → C)
    (hf : ∀ i, col (f i) = (row.get i).1 ∧ Γ.dir (f i) = (row.get i).2)
    (hg : ∀ j, col (g j) = l j ∧ Γ.dir (g j) = false) :
    (legList f g e).map (Γ.legColour col e) = (row ++ footEnds e l).map endColour := by
  simp only [legList, footEnds, List.map_append, List.map_flatten, List.map_ofFn]
  congr 1
  · conv_rhs => rw [← List.ofFn_get row, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, legColour, upward, endColour, (hf i).1, (hf i).2]
    cases e <;> cases (row.get i).2 <;> simp <;>
      exact congrArg (fun X : C => (Xᘁ : C)) (hf i).1
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
    simp only [Function.comp_apply, List.map_cons, List.map_nil, legColour, upward, endColour,
      (hg j).1, (hg j).2]
    cases e <;> simp <;> exact congrArg (fun X : C => (Xᘁ : C)) (hg j).1

end Colour

/-! ### Joined legs -/

/-- From three quarters on a leg of the lower coupon is vertical at its mark. -/
theorem lowerLeg_of_ge (i : Fin n) {s : ℝ} (hs : 3 / 4 ≤ s) :
    lowerLeg G n i s = (markPlace n i, 0, sheetHeight G * s) := by
  simp only [lowerLeg, lowerLegOrdinate, lowerLegDepth, lowerFan,
    smoothStep_of_ge (show (1 / 2 : ℝ) < 3 / 4 by norm_num) hs,
    smoothStep_of_ge (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ s by linarith),
    sub_self, mul_zero, mul_one,
    smoothStep_of_ge (show (-(3 / 2) : ℝ) < -(5 / 4) by norm_num)
      (show (-(5 / 4) : ℝ) ≤ 0 by norm_num)]
  simp

/-- Up to an eighth a leg of the upper coupon is vertical at its mark. -/
theorem upperLeg_of_le (i : Fin n) {s : ℝ} (hs : s ≤ 1 / 8) :
    upperLeg G n i s = (markPlace n i, 0, sheetHeight G * (1 + s)) := by
  have hY := upperLevel_pos G
  simp only [upperLeg, upperLegOrdinate, upperLegDepth, upperFan,
    smoothStep_of_le (show (1 / 8 : ℝ) < 1 / 4 by norm_num) hs,
    smoothStep_of_le (show (3 / 4 : ℝ) < 7 / 8 by norm_num) (show s ≤ 3 / 4 by linarith), mul_zero,
    smoothStep_of_le (show (15 / 16 : ℝ) * upperLevel G < upperLevel G by linarith)
      (show (0 : ℝ) ≤ 15 / 16 * upperLevel G by positivity)]
  simp

/-- There its normal is constant. -/
theorem lowerLegNormal_of_gt {s : ℝ} (hs : 3 / 4 < s) :
    lowerLegNormal G s = (0, -sheetHeight G, 0) := by
  have hy : deriv lowerLegOrdinate s = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
    filter_upwards [Ioi_mem_nhds hs] with x (hx : 3 / 4 < x)
    rw [lowerLegOrdinate, smoothStep_of_ge (show (1 / 2 : ℝ) < 3 / 4 by norm_num) hx.le]
    simp
  have hd : deriv (lowerLegDepth G) s = sheetHeight G := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun x => sheetHeight G * x)]
    · simp
    · filter_upwards [Ioi_mem_nhds hs] with x (hx : 3 / 4 < x)
      rw [lowerLegDepth, smoothStep_of_ge (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ x by linarith), mul_one]
  simp [lowerLegNormal, hy, hd]

/-- Near the sheet the normal of a leg of the upper coupon is the same. -/
theorem upperLegNormal_of_lt {s : ℝ} (hs : s < 1 / 8) :
    upperLegNormal G s = (0, -sheetHeight G, 0) := by
  have hy : deriv (upperLegOrdinate G) s = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
    filter_upwards [Iio_mem_nhds hs] with x (hx : x < 1 / 8)
    rw [upperLegOrdinate, smoothStep_of_le (show (1 / 8 : ℝ) < 1 / 4 by norm_num) hx.le]
    simp
  have hd : deriv (upperLegDepth G) s = sheetHeight G := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun x => sheetHeight G * (1 + x))]
    · simp
    · filter_upwards [Iio_mem_nhds hs] with x (hx : x < 1 / 8)
      simp [upperLegDepth, smoothStep_of_le (show (3 / 4 : ℝ) < 7 / 8 by norm_num)
        (show x ≤ 3 / 4 by linarith)]
  simp [upperLegNormal, hy, hd]

variable (G n) in
/-- A leg from the lower coupon through the sheet to the upper coupon. -/
def joinedLeg (i : Fin n) (u : ℝ) : ℝ × ℝ × ℝ :=
  if u ≤ 1 / 2 then lowerLeg G n i (2 * u) else upperLeg G n i (2 * u - 1)

variable (G) in
/-- The normal of a joined leg. -/
def joinedLegNormal (u : ℝ) : ℝ × ℝ × ℝ :=
  if u ≤ 1 / 2 then lowerLegNormal G (2 * u) else upperLegNormal G (2 * u - 1)

/-- Below `9/16` a joined leg is its lower half. -/
theorem joinedLeg_of_lt (i : Fin n) {u : ℝ} (hu : u < 9 / 16) :
    joinedLeg G n i u = lowerLeg G n i (2 * u) ∧
      joinedLegNormal G u = lowerLegNormal G (2 * u) := by
  unfold joinedLeg joinedLegNormal
  split_ifs with h
  · exact ⟨rfl, rfl⟩
  · rw [upperLeg_of_le i (by linarith), lowerLeg_of_ge i (by linarith),
      upperLegNormal_of_lt (by linarith), lowerLegNormal_of_gt (by linarith)]
    exact ⟨by ring_nf, rfl⟩

/-- Above `3/8` a joined leg is its upper half. -/
theorem joinedLeg_of_gt (i : Fin n) {u : ℝ} (hu : 3 / 8 < u) :
    joinedLeg G n i u = upperLeg G n i (2 * u - 1) ∧
      joinedLegNormal G u = upperLegNormal G (2 * u - 1) := by
  unfold joinedLeg joinedLegNormal
  split_ifs with h
  · rw [upperLeg_of_le i (by linarith), lowerLeg_of_ge i (by linarith),
      upperLegNormal_of_lt (by linarith), lowerLegNormal_of_gt (by linarith)]
    exact ⟨by ring_nf, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Near a parameter below `9/16` a joined leg is its lower half. -/
theorem joinedLeg_eventuallyEq_lower (i : Fin n) {u : ℝ} (hu : u < 9 / 16) :
    joinedLeg G n i =ᶠ[𝓝 u] fun x => lowerLeg G n i (2 * x) :=
  Filter.eventually_of_mem (Iio_mem_nhds hu) fun _ hx => (joinedLeg_of_lt i hx).1

/-- Near a parameter above `3/8` a joined leg is its upper half. -/
theorem joinedLeg_eventuallyEq_upper (i : Fin n) {u : ℝ} (hu : 3 / 8 < u) :
    joinedLeg G n i =ᶠ[𝓝 u] fun x => upperLeg G n i (2 * x - 1) :=
  Filter.eventually_of_mem (Ioi_mem_nhds hu) fun _ hx => (joinedLeg_of_gt i hx).1

/-- A joined leg is smooth. -/
theorem contDiff_joinedLeg (i : Fin n) : ContDiff ℝ ∞ (joinedLeg G n i) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u (9 / 16) with hu | hu
  · exact ((contDiff_lowerLeg G n i).comp (contDiff_const.mul contDiff_id)).contDiffAt
      |>.congr_of_eventuallyEq (joinedLeg_eventuallyEq_lower i hu)
  · exact ((contDiff_upperLeg G n i).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq (joinedLeg_eventuallyEq_upper i (by linarith))

/-- Its normal is smooth. -/
theorem contDiff_joinedLegNormal (i : Fin n) : ContDiff ℝ ∞ (joinedLegNormal G) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u (9 / 16) with hu | hu
  · refine ((contDiff_lowerLegNormal G).comp (g := lowerLegNormal G)
      (f := fun x : ℝ => 2 * x) (contDiff_const.mul contDiff_id)).contDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx using (joinedLeg_of_lt i hx).2
  · refine ((contDiff_upperLegNormal G).comp
      (f := fun x : ℝ => 2 * x - 1)
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (3 / 8 : ℝ) < u by linarith)] with x hx
      using (joinedLeg_of_gt i hx).2

end SkeinStructure.GraphBasis.Pairing

end

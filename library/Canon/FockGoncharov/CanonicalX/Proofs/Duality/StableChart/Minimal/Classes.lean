import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Backward
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Minimal.Crossings
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Minimal.Widest

/-!
# The classes of the legs in a chart of least width

In a chart of least total width a leg is an end of less than the greatest width `M` before an
edge of width `M`. The flips along the positive words of a point with one leg at such a place keep
the chart, keep the end of every leg, and meet no negative coordinate of a point with one leg at
another leg or of the rest after taking one from the widest edges. So such points are compatible
with each other and with this rest.

## Main definitions

* `IsLeg`: a leg.

## Main results

* `shear_widest`: the shear of the widest edges is carried by the legs.
* `compatible_of_isLeg`: two classes of legs are compatible.
* `compatible_sub_widest`: a class of a leg and the rest are compatible.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {g : E → ℤ} {M : ℤ}

/-- An end of width less than `M` before an edge of width `M` that is not a loop. -/
structure IsLeg [DecidableEq E] (Γ : TrivalentRibbonGraph E) (g : E → ℤ) (M : ℤ) (y : E × Bool) :
    Prop where
  lt : g y.1 < M
  eq : g (Γ.rot y).1 = M
  not_isLoop : ¬ Γ.IsLoop (Γ.rot y).1

variable [DecidableEq E] [Fintype E] {y y' : E × Bool} {c c' v : E → ℤ} {N N' : ℤ}

omit [DecidableEq E] [Fintype E] in
/-- If the edge after an end of width less than `M` has width `M` and is a loop, its other end is
the third end at the vertex. -/
theorem rot_rot_eq_otherEnd_of_isLoop (hy : g y.1 < M) (hK : g (Γ.rot y).1 = M)
    (hl : Γ.IsLoop (Γ.rot y).1) : Γ.rot (Γ.rot y) = otherEnd (Γ.rot y) := by
  have key : Γ.rot (Γ.rot y) = otherEnd (Γ.rot y) ∨ Γ.rot (otherEnd (Γ.rot y)) = Γ.rot y := by
    generalize Γ.rot y = d at hl ⊢
    obtain ⟨e, b⟩ := d
    rcases hl with h | h <;> cases b <;> simp [h, otherEnd]
  rcases key with h | h
  · exact h
  · rw [← Γ.rot.injective h] at hy
    exact absurd hK (show g (Γ.rot y).1 ≠ M from ne_of_lt hy)

variable (hu : ∀ e, g e ≤ M) (hM0 : 0 < M) (hmin : Least Γ g)

include hu hM0 hmin in
/-- At the vertex of a leg the two other edges have width `M`. -/
theorem width_rot_rot (hy : g y.1 < M) (hK : g (Γ.rot y).1 = M) :
    g (Γ.rot (Γ.rot y)).1 = M := by
  by_cases hl : Γ.IsLoop (Γ.rot y).1
  · rw [rot_rot_eq_otherEnd_of_isLoop hy hK hl]
    exact hK
  · exact (hmin.tropAFlip_leg hu hM0 rfl hy hK hl).side_eq

omit [DecidableEq E] [Fintype E] in
/-- The sum over the two ends of an edge as a sum over all the ends. -/
theorem sum_ends_eq [DecidableEq E] (e : E) (f : E × Bool → ℤ) [Fintype E] :
    f (e, false) + f (e, true) = ∑ d : E × Bool, if d.1 = e then f d else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp [add_comm]
  · intro x _ hx
    simp [hx]
  · simp

include hu hM0 hmin in
/-- **The shear of the widest edges.** It is carried by the legs: each counts one at the edge
after it and minus one at the third edge of its vertex. -/
theorem shear_widest (e : E) :
    shear Γ (widest g M) e = ∑ z : E × Bool, if g z.1 < M ∧ g (Γ.rot z).1 = M then
      (if (Γ.rot z).1 = e then 1 else 0) - (if (Γ.rot (Γ.rot z)).1 = e then 1 else 0) else 0 := by
  have hsplit : ∀ z : E × Bool, (if g z.1 < M ∧ g (Γ.rot z).1 = M then
      (if (Γ.rot z).1 = e then (1 : ℤ) else 0) - (if (Γ.rot (Γ.rot z)).1 = e then 1 else 0)
        else 0) =
      (if (Γ.rot z).1 = e then (if g z.1 < M ∧ g (Γ.rot z).1 = M then 1 else 0) else 0) -
        (if (Γ.rot (Γ.rot z)).1 = e then
          (if g z.1 < M ∧ g (Γ.rot z).1 = M then 1 else 0) else 0) := by
    intro z
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun z _ => hsplit z, Finset.sum_sub_distrib,
    shear_eq_endShear, sum_ends_eq e (endShear Γ (widest g M))]
  rw [← Equiv.sum_comp (Γ.rot * Γ.rot) (fun z => if (Γ.rot z).1 = e then _ else _),
    ← Equiv.sum_comp Γ.rot (fun z => if (Γ.rot (Γ.rot z)).1 = e then _ else _)]
  simp only [Equiv.Perm.mul_apply, Γ.rot_rot_rot]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d.1 = e
  · simp only [if_pos hd, endShear, widest]
    have h1 := width_rot_rot hu hM0 hmin (y := d)
    have h2 := width_rot_rot hu hM0 hmin (y := Γ.rot d)
    have h3 := width_rot_rot hu hM0 hmin (y := Γ.rot (Γ.rot d))
    have b1 := hu d.1
    have b2 := hu (Γ.rot d).1
    have b3 := hu (Γ.rot (Γ.rot d)).1
    simp only [Γ.rot_rot_rot] at h2 h3
    split_ifs <;> omega
  · simp only [if_neg hd, sub_zero]

omit [Fintype E] in
/-- The shear of a point with one leg at a leg. -/
theorem OneLeg.shear_at (h : OneLeg Γ c (otherEnd (Γ.rot y)) N) (e : E) :
    shear Γ c e = (if e = (Γ.rot y).1 then N else 0) -
      if e = (Γ.rot (Γ.rot y)).1 then N else 0 := by
  rw [h.shear_eq, otherEnd_otherEnd_eq]
  rfl

include hu hM0 hmin in
/-- **A flip at a leg and a class of a leg.** The coordinate of the class is not negative at the
flipped edge, and the class still sits at the same end. -/
theorem IsLeg.push (hy : IsLeg Γ g M y) (hy' : IsLeg Γ g M y')
    (hc : OneLeg Γ c' (otherEnd (Γ.rot y')) N') :
    0 ≤ shear Γ c' (Γ.rot y).1 ∧ IsLeg (Γ.flip (Γ.rot y).1) g M y' ∧
      OneLeg (Γ.flip (Γ.rot y).1) (tropAFlip Γ (Γ.rot y).1 c')
        (otherEnd ((Γ.flip (Γ.rot y).1).rot y')) N' := by
  have P := hmin.tropAFlip_leg hu hM0 rfl hy.lt hy.eq hy.not_isLoop
  set K := Γ.rot y with hKdef
  obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ := flip_vertices Γ K.1 (u := K) rfl P.not_isLoop
  rw [P.rot_rot_eq] at f2
  have hN := hc.pos
  have hself : shear Γ c' (Γ.rot y').1 = N' := hc.shear_self
  rcases eq_or_ne y' y with rfl | hne
  · -- the leg itself
    have h1 : OneLeg (Γ.flip K.1) (tropAFlip Γ K.1 c')
        (otherEnd ((Γ.flip K.1).rot y')) N' := by
      rw [f2]
      exact hc.flip
    refine ⟨by rw [hKdef, hself]; omega, ⟨hy.lt, ?_, ?_⟩, h1⟩
    · rw [f2]
      exact P.far_eq
    · exact h1.not_isLoop
  rcases eq_or_ne y' (Γ.rot (Γ.rot (otherEnd K))) with rfl | hne'
  · -- the leg at the far vertex
    have hr : Γ.rot (Γ.rot (Γ.rot (otherEnd K))) = otherEnd K := Γ.rot_rot_rot _
    rw [hr] at hc hself
    rw [otherEnd_otherEnd_eq] at hc
    have h1 : OneLeg (Γ.flip K.1) (tropAFlip Γ K.1 c')
        (otherEnd ((Γ.flip K.1).rot (Γ.rot (Γ.rot (otherEnd K))))) N' := by
      rw [f5]
      exact hc.flip
    refine ⟨?_, ⟨hy'.lt, ?_, ?_⟩, h1⟩
    · rw [show shear Γ c' K.1 = N' from hself]
      omega
    · rw [f5]
      exact P.side_eq
    · exact h1.not_isLoop
  -- a leg away from the two vertices
  have hlt := hy'.lt
  have h6 : ∀ z ∈ [K, otherEnd K, Γ.rot K, Γ.rot (Γ.rot K), Γ.rot (otherEnd K),
      Γ.rot (Γ.rot (otherEnd K))], y' ≠ z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      P.rot_rot_eq]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, hne, fun h => ?_, hne'⟩ <;> subst h
    · exact hlt.ne P.edge_eq
    · exact hlt.ne P.edge_eq
    · exact hlt.ne P.side_eq
    · exact hlt.ne P.far_eq
  have h6' := rot_ne_six h6
  have r1 := flip_rot_of_end_ne h6
  have r2 := flip_rot_of_end_ne h6'
  have off : ∀ {z : E × Bool}, (∀ w ∈ [K, otherEnd K, Γ.rot K, Γ.rot (Γ.rot K),
      Γ.rot (otherEnd K), Γ.rot (Γ.rot (otherEnd K))], z ≠ w) → z.1 ≠ K.1 := by
    intro z h hz
    obtain ⟨e, b⟩ := z
    have hh := h K (by simp)
    have hh' := h (otherEnd K) (by simp)
    obtain ⟨k, b'⟩ := K
    subst hz
    cases b <;> cases b' <;> simp [otherEnd] at hh hh'
  have hk0 : shear Γ c' K.1 = 0 := by
    rw [hc.shear_at, if_neg (Ne.symm (off h6')), if_neg (Ne.symm (off (rot_ne_six h6'))),
      sub_zero]
  have hsh : shear (Γ.flip K.1) (tropAFlip Γ K.1 c') = shear Γ c' := by
    rw [shear_tropAFlip]
    funext e
    by_cases he : e = K.1
    · rw [he, tropXFlip_self Γ _ P.not_isLoop, hk0, neg_zero]
    · rw [tropXFlip_apply Γ _ P.not_isLoop _ e he, hk0]
      simp
  have hnl : ¬ (Γ.flip K.1).IsLoop (Γ.rot y').1 := fun hl => by
    have h0 := shear_eq_zero_of_isLoop hl (tropAFlip Γ K.1 c')
    rw [hsh, hself] at h0
    omega
  refine ⟨hk0.ge, ⟨hlt, by rw [r1]; exact hy'.eq, by rw [r1]; exact hnl⟩, ?_⟩
  refine ⟨by rw [r1]; exact hnl, hN, fun e => ?_⟩
  rw [hsh, otherEnd_otherEnd_eq, r1, r2, hc.shear_at]
  rfl

omit hu hM0 hmin

/-- **The pairing with the class of another leg does not grow along positive words.** -/
theorem pairing_posWord_of_isLeg (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {c c' : E → ℤ},
    (∀ e, g e ≤ M) → 0 < M → Least Γ g → IsLeg Γ g M y → IsLeg Γ g M y' →
    OneLeg Γ c (otherEnd (Γ.rot y)) N → OneLeg Γ c' (otherEnd (Γ.rot y')) N' →
    PosWord Γ c w →
      pairing (tropAChart Γ c w) (tropXChart Γ (shear Γ c') w) = pairing c (shear Γ c') := by
  induction w with
  | nil => exact fun _ _ _ _ _ _ _ _ => rfl
  | cons k w ih =>
    intro Γ c c' hu hM0 hmin hy hy' hc hc' hw
    obtain ⟨-, hk, hw⟩ := hw
    obtain rfl : k = (Γ.rot y).1 := hc.eq_of_shear_pos hk
    have P := hmin.tropAFlip_leg hu hM0 rfl hy.lt hy.eq hy.not_isLoop
    obtain ⟨-, hy1, hc1⟩ := hy.push hu hM0 hmin hy hc
    obtain ⟨hs', hy1', hc1'⟩ := hy.push hu hM0 hmin hy' hc'
    have h := ih hu hM0 (hmin.flip P.flip_eq (by rw [hy.eq]; exact hM0.ne')) hy1 hy1' hc1 hc1' hw
    rw [shear_tropAFlip, pairing_flip_of_mul_nonneg Γ _ hy.not_isLoop c _
      (Or.inl ⟨hs', hk.le⟩)] at h
    exact h

/-- **The pairing with the rest does not grow along positive words.** -/
theorem pairing_posWord_sub_widest (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {c : E → ℤ},
    (∀ e, g e ≤ M) → 0 < M → Least Γ g → IsLeg Γ g M y →
    OneLeg Γ c (otherEnd (Γ.rot y)) N → PosWord Γ c w →
      pairing (tropAChart Γ c w) (tropXChart Γ (shear Γ (g - widest g M)) w) =
        pairing c (shear Γ (g - widest g M)) := by
  induction w with
  | nil => exact fun _ _ _ _ _ _ => rfl
  | cons k w ih =>
    intro Γ c hu hM0 hmin hy hc hw
    obtain ⟨-, hk, hw⟩ := hw
    obtain rfl : k = (Γ.rot y).1 := hc.eq_of_shear_pos hk
    have P := hmin.tropAFlip_leg hu hM0 rfl hy.lt hy.eq hy.not_isLoop
    obtain ⟨-, hy1, hc1⟩ := hy.push hu hM0 hmin hy hc
    -- the widths after taking one from the widest edges
    have hK : (g - widest g M) (Γ.rot y).1 = M - 1 := by simp [widest, hy.eq]
    have hp : (g - widest g M) (Γ.rot (Γ.rot y)).1 = M - 1 := by simp [widest, P.side_eq]
    have hr : (g - widest g M) (Γ.rot (otherEnd (Γ.rot y))).1 = M - 1 := by
      simp [widest, P.far_eq]
    have hle : ∀ e, (g - widest g M) e ≤ M - 1 := by
      intro e
      have := hu e
      simp only [Pi.sub_apply, widest]
      split_ifs <;> omega
    have hq := hle (Γ.rot (Γ.rot (Γ.rot y))).1
    have ht := hle (Γ.rot (Γ.rot (otherEnd (Γ.rot y)))).1
    have hflip : tropAFlip Γ (Γ.rot y).1 (g - widest g M) = g - widest g M := by
      funext e
      by_cases he : e = (Γ.rot y).1
      · subst he
        rw [tropAFlip_self_of_end hy.not_isLoop, hK, hp, hr]
        omega
      · exact tropAFlip_of_ne Γ _ _ e he
    have hsh : 0 ≤ shear Γ (g - widest g M) (Γ.rot y).1 := by
      rw [shear_fst, hp, hr]
      omega
    have h := ih hu hM0 (hmin.flip P.flip_eq (by rw [hy.eq]; exact hM0.ne')) hy1 hc1 hw
    nth_rewrite 1 [← hflip] at h
    nth_rewrite 2 [← hflip] at h
    rw [shear_tropAFlip, pairing_flip_of_mul_nonneg Γ _ hy.not_isLoop c _
      (Or.inl ⟨hsh, hk.le⟩)] at h
    exact h

include hu hM0 hmin

/-- **Two classes of legs are compatible.** -/
theorem compatible_of_isLeg (hy : IsLeg Γ g M y) (hy' : IsLeg Γ g M y')
    (hc : OneLeg Γ c (otherEnd (Γ.rot y)) N) (hc' : OneLeg Γ c' (otherEnd (Γ.rot y')) N') :
    Compatible Γ c c' :=
  .of_leftRightNonneg
    (hc.leftRightNonneg fun w hw =>
      (pairing_posWord_of_isLeg w hu hM0 hmin hy hy' hc hc' hw).le)
    (hc'.leftRightNonneg fun w hw =>
      (pairing_posWord_of_isLeg w hu hM0 hmin hy' hy hc' hc hw).le)

omit hu hM0 in
/-- The mirror image of a chart of least width has least width. -/
theorem least_mirror : Least (Reversal.mirror Γ) g := fun w hw => by
  rw [Reversal.tropAChart_mirror]
  exact hmin w hw

/-- A leg is a leg of the mirror image. -/
theorem IsLeg.mirror (hy : IsLeg Γ g M y) : IsLeg (Reversal.mirror Γ) g M y := by
  have P := hmin.tropAFlip_leg hu hM0 rfl hy.lt hy.eq hy.not_isLoop
  refine ⟨hy.lt, by rw [Reversal.rot_mirror]; exact P.side_eq, fun hl => ?_⟩
  rw [Reversal.isLoop_mirror, Reversal.rot_mirror] at hl
  have key : Γ.rot (Γ.rot (Γ.rot y)) = otherEnd (Γ.rot (Γ.rot y)) ∨
      Γ.rot (otherEnd (Γ.rot (Γ.rot y))) = Γ.rot (Γ.rot y) := by
    generalize Γ.rot (Γ.rot y) = d at hl ⊢
    obtain ⟨e, b⟩ := d
    rcases hl with h | h <;> cases b <;> simp [h, otherEnd]
  rcases key with h | h
  · rw [Γ.rot_rot_rot] at h
    exact hy.lt.ne ((congrArg (fun z => g z.1) h).trans P.side_eq)
  · -- the leg would be at a loop
    have h' : (Γ.rot (Γ.rot y)).1 = (Γ.rot y).1 := (congrArg Prod.fst (Γ.rot.injective h) : _)
    rw [h'] at hl
    exact hy.not_isLoop hl

/-- **A class of a leg and the rest are compatible.** -/
theorem compatible_sub_widest (hy : IsLeg Γ g M y)
    (hc : OneLeg Γ c (otherEnd (Γ.rot y)) N) : Compatible Γ c (g - widest g M) := by
  refine .of_leftRightNonneg
    (hc.leftRightNonneg fun w hw =>
      (pairing_posWord_sub_widest w hu hM0 hmin hy hc hw).le) ?_
  rw [leftRightNonneg_iff_rightLeftNonpos, Reversal.rightLeftNonpos_iff_mirror,
    ← Reversal.shear_mirror, ← Reversal.shear_mirror]
  have hc' := hc.mirror
  rw [otherEnd_otherEnd_eq, ← Reversal.rot_mirror] at hc'
  exact hc'.leftRightNonneg fun w hw =>
    (pairing_posWord_sub_widest w hu hM0 (least_mirror hmin) (hy.mirror hu hM0 hmin) hc' hw).le

end ConjectureProofs.FGDuality.StableChart

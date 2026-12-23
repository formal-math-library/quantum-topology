/-
Colours of points over the pieces of a link.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.LevineZemke.CarriedDots
import Canon.Lemmas.Knot.IntervalLift

/-!
# Colours of points over pieces

Colours of the ends of strands that change only at crossings give every point over a region of the
picture the colour of an end or of a circle of the piece there.  The end or the circle is the same
for all links that agree over the region.

## Main results

* `Canon.Link.AgreesOn.colour_eq`: colours along a stretch without crossings.
* `Canon.Link.IsPiece.exists_colour_eq`: the colour of a point is that of an end or of a circle.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.Link

variable {L L' : Link} {Ω : Set (ℝ × ℝ)} {i : Fin L.numComponents} {s t : ℝ}
  {col : PictureEnd → Bool} {circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool}

/-- At a double point of a link another point of the link lies over the same place. -/
theorem isDoublePoint_iff_curve_ne :
    L.IsDoublePoint (i, s) ↔ ∃ j u, L.curve j u ≠ L.curve i s ∧ L.shadow j u = L.shadow i s := by
  constructor
  · rintro ⟨⟨j, u⟩, -, hne, he⟩
    refine ⟨j, u, fun h => hne ?_, he⟩
    obtain ⟨hij, k, hk⟩ := L.eq_imp _ _ _ _ h
    exact ⟨hij, k, hk⟩
  · rintro ⟨j, u, hne, he⟩
    have hper : L.curve j (Int.fract u) = L.curve j u := by
      have := (L.periodic j).int_mul ⌊u⌋ (Int.fract u)
      rwa [mul_one, Int.fract_add_floor, eq_comm] at this
    refine ⟨(j, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_, ?_⟩
    · rintro ⟨rfl, k, hk⟩
      refine hne (hper.symm.trans ?_)
      have := (L.periodic j).int_mul k (Int.fract u)
      rw [mul_one, ← show s = Int.fract u + k from hk] at this
      exact this.symm
    · exact (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) hper).trans he

/-- Links that agree over a part of the plane have the same double points there. -/
theorem AgreesOn.isDoublePoint_iff (h : L.AgreesOn L' Ω) (hs : L.shadow i s ∈ Ω)
    {j : Fin L'.numComponents} (ht : L'.curve j t = L.curve i s) :
    L'.IsDoublePoint (j, t) ↔ L.IsDoublePoint (i, s) := by
  have hsh : L'.shadow j t = L.shadow i s := congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) ht
  rw [isDoublePoint_iff_curve_ne, isDoublePoint_iff_curve_ne, ht, hsh]
  constructor
  · rintro ⟨m, u, hne, he⟩
    obtain ⟨m', u', h'⟩ := mem_iUnion.1 ((h.mem_iff _ (mem_of_eq_of_mem he hs)).1
      (mem_iUnion.2 ⟨m, u, rfl⟩))
    exact ⟨m', u', h' ▸ hne, (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) h').trans he⟩
  · rintro ⟨m, u, hne, he⟩
    obtain ⟨m', u', h'⟩ := mem_iUnion.1 ((h.mem_iff _ (mem_of_eq_of_mem he hs)).2
      (mem_iUnion.2 ⟨m, u, rfl⟩))
    exact ⟨m', u', h' ▸ hne, (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) h').trans he⟩

/-- A stretch of a link is a stretch of every link that agrees with it there, run through in the
same direction. -/
theorem AgreesOn.exists_strictMonoOn (h : L.AgreesOn L' Ω) (hst : s ≤ t)
    (hΩ : ∀ u ∈ Icc s t, L.shadow i u ∈ Ω) :
    ∃ (m : Fin L'.numComponents) (σ : ℝ → ℝ), Continuous σ ∧ StrictMonoOn σ (Icc s t) ∧
      ∀ u ∈ Icc s t, L'.curve m (σ u) = L.curve i u := by
  have hp : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  obtain ⟨m, ψ, hψ, hval, hmono⟩ :=
    (Knot.Link.ofPeriodOne L' (Equiv.refl _)).exists_monotone_lift_Icc (L.smooth i) hst
    (fun u hu => by
      obtain ⟨j, v, hv⟩ := mem_iUnion.1 ((h.mem_iff _ (hΩ u hu)).2 (mem_iUnion.2 ⟨i, u, rfl⟩))
      exact mem_iUnion.2 ⟨j, 2 * π * v, by
        rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity)]
        exact hv⟩) false fun u hu j v hv => by
      obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i u (hΩ u (Ioo_subset_Icc_self hu)) j
        ((2 * π)⁻¹ * v) hv
      refine ⟨(2 * π)⁻¹ * a⁻¹, by positivity, ?_⟩
      refine (Knot.Link.deriv_curve_comp_const_mul (L'.curve j) (2 * π)⁻¹ v).trans ?_
      simp only [Bool.false_eq_true, if_false]
      rw [hd, mul_smul, inv_smul_smul₀ ha.ne']
  exact ⟨m, fun u => (2 * π)⁻¹ * ψ u, continuous_const.mul hψ,
    fun u hu v hv huv => mul_lt_mul_of_pos_left (hmono hu hv huv) hp, fun u hu => (hval u hu).symm⟩

/-- A stretch of a link without crossings has one colour in every link that agrees with it there. -/
theorem AgreesOn.colour_eq (h : L.AgreesOn L' Ω) (hcol : L'.IsEndColouring col circ) (hst : s < t)
    (hΩ : ∀ u ∈ Icc s t, L.shadow i u ∈ Ω) (hfree : ∀ u ∈ Ioo s t, ¬L.IsDoublePoint (i, u)) :
    col (L.curve i s, true) = col (L.curve i t, false) := by
  obtain ⟨m, σ, hσc, hmono, hσ⟩ := h.exists_strictMonoOn hst.le hΩ
  have hs := left_mem_Icc.2 hst.le
  have ht := right_mem_Icc.2 hst.le
  have key := hcol.gap m (σ s) (σ t - σ s) (sub_pos.2 (hmono hs ht hst)) fun w hw => by
    rw [add_sub_cancel] at hw
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo hst.le hσc.continuousOn hw
    rw [h.isDoublePoint_iff (hΩ u (Ioo_subset_Icc_self hu)) (hσ u (Ioo_subset_Icc_self hu))]
    exact hfree u hu
  rwa [add_sub_cancel, hσ s hs, hσ t ht] at key

/-- A component of a link is a component of every link that agrees with it over its shadow. -/
theorem AgreesOn.exists_range_curve_eq (h : L.AgreesOn L' Ω) (hΩ : ∀ u, L.shadow i u ∈ Ω) :
    ∃ j, range (L'.curve j) = range (L.curve i) := by
  obtain ⟨m, σ, hσc, hmono, hσ⟩ := h.exists_strictMonoOn (i := i) zero_le_one fun u _ => hΩ u
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨-, k, hk⟩ := L'.eq_imp m m (σ 0) (σ 1) (by
    rw [hσ 0 h0, hσ 1 h1, ← zero_add (1 : ℝ), L.periodic i])
  have hk1 : σ 0 + 1 ≤ σ 1 := by
    have hlt := hmono h0 h1 one_pos
    rw [hk] at hlt ⊢
    have : (1 : ℤ) ≤ k := by exact_mod_cast (lt_add_iff_pos_right _).1 hlt
    exact add_le_add_right (by exact_mod_cast this) _
  refine ⟨m, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw, he⟩ := (L'.periodic m).exists_mem_Ico zero_lt_one v (σ 0)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hσc.continuousOn
      ⟨hw.1, hw.2.le.trans hk1⟩
    exact ⟨u, (hσ u hu).symm.trans he.symm⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw, he⟩ := (L.periodic i).exists_mem_Ico₀ zero_lt_one v
    exact ⟨σ w, (hσ w (Ico_subset_Icc_self hw)).trans he.symm⟩

/-- No crossing lies on the rim of a disc that the link crosses in distinct places. -/
theorem IsRimList.not_isDoublePoint {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
    (h : L.IsRimList c r e) (hr : 0 < r)
    (ht : ((L.shadow i t).1 - c.1) ^ 2 + ((L.shadow i t).2 - c.2) ^ 2 = r ^ 2) :
    ¬L.IsDoublePoint (i, t) := by
  obtain ⟨-, honly, θ, hθ, hlt, hpos⟩ := h
  rw [isDoublePoint_iff_curve_ne]
  rintro ⟨j, u, hne, he⟩
  obtain ⟨a, ha⟩ := honly i t ht
  obtain ⟨b, hb⟩ := honly j u (by rwa [he])
  have hab := (hpos a).symm.trans ((congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) ha).trans
    (he.symm.trans ((congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) hb).symm.trans (hpos b))))
  rw [Prod.mk.injEq, add_right_inj, add_right_inj, mul_right_inj' hr.ne', mul_right_inj' hr.ne']
    at hab
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hab.1 hab.2)
  have h1 := hlt a b
  have h2 := hlt b a
  have hk0 : k = 0 := by
    have hp := Real.pi_pos
    have hk1 : (k : ℝ) < 1 := by nlinarith
    have hk2 : (-1 : ℝ) < k := by nlinarith
    have hk1' : k < 1 := by exact_mod_cast hk1
    have hk2' : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hne (hb.symm.trans ((congrArg (fun o => (e o).1) (hθ.injective hk)).symm.trans ha))

variable {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))} {arc : ArcCode.Point k l → ArcCode.Point k l}

/-- The strand through a crossing comes to one of its ends. -/
theorem IsSlotList.exists_incoming {P : ℝ × ℝ} {m : ℕ} {e : Fin m → PictureEnd}
    (h : L.IsSlotList P e) (ht : L.shadow i t = P) : ∃ o, e o = (L.curve i t, false) := by
  obtain ⟨hm, u, w, positive, -, -, -, -, -, honly, he⟩ := h
  subst hm
  rcases honly i t ht with h | h
  · cases positive
    · exact ⟨1, by rw [he, h]; rfl⟩
    · exact ⟨3, by rw [he, h]; rfl⟩
  · exact ⟨0, by rw [he, h]; rfl⟩

/-- **The colour of a point over a region** is that of an end or of a circle of the piece there, the
same in every link that agrees with the given one over the region. -/
theorem IsPiece.exists_colour_eq (h : L.IsPiece R hole rim circle arc)
    (hbig : ∀ u, L.shadow i u ∈ openRoundDisc R.centre R.radius) (hs : L.shadow i s ∈ R.interior) :
    ∃ z : (Σ a, Fin (k a)) ⊕ Fin n, ∀ (L' : Link) (Ω : Set (ℝ × ℝ)), L.AgreesOn L' Ω →
      (∀ P ∈ roundDisc R.centre R.radius,
        (∀ b c r, R.hole b = .disc c r → P ∉ openRoundDisc c r) → P ∈ Ω) →
      ∀ col circ, L'.IsEndColouring col circ →
        col (L.curve i s, true) =
          z.elim (fun y => col (hole y.1 y.2)) fun f => circ (circle f) := by
  have hfree : ∀ u, L.shadow i u ∈ R.interior → ¬L.IsDoublePoint (i, u) := fun u hu hd => by
    obtain ⟨j, v, hne, he⟩ := isDoublePoint_iff_curve_ne.1 hd
    exact hne (h.simple i j u v hu he.symm).symm
  by_cases hall : ∀ u, L.shadow i u ∈ R.interior
  · obtain ⟨f, hf⟩ := (Set.ext_iff.1 h.range_circle _).2 ⟨i, rfl, hall⟩
    refine ⟨.inr f, fun L' Ω hag hΩ col circ hcol => ?_⟩
    have hin : ∀ u, L.shadow i u ∈ Ω := fun u => hΩ _ (le_of_lt (α := ℝ) (hbig u))
      fun b c r hb hlt => (hall u).2 (mem_iUnion.2 ⟨b, hb ▸ le_of_lt (α := ℝ) hlt⟩)
    obtain ⟨j, hj⟩ := hag.exists_range_curve_eq hin
    obtain ⟨v, hv⟩ := hj.symm.subset (mem_range_self s)
    rw [Sum.elim_inr, hf, ← hj, ← hv]
    refine hcol.circle j v true fun u => ?_
    obtain ⟨w, hw⟩ := hj.subset (mem_range_self u)
    exact (hag.isDoublePoint_iff (hin w) hw.symm).not.2 (hfree w (hall w))
  obtain ⟨v, hv⟩ := not_forall.1 hall
  have hc : Continuous (L.shadow i) := by
    have := (L.smooth i).continuous
    unfold shadow
    fun_prop
  have hopen_disc : ∀ c r, IsOpen (openRoundDisc c r) := fun c r =>
    isOpen_lt (by fun_prop) continuous_const
  have hclosed : IsClosed {u : ℝ | L.shadow i u ∉ R.interior} := by
    refine (IsOpen.preimage hc ((hopen_disc _ _).sdiff
      (isClosed_iUnion_of_finite fun b => ?_))).isClosed_compl
    cases R.hole b with
    | disc c r => exact isClosed_le (by fun_prop) continuous_const
    | crossing P => exact isClosed_singleton
  -- the first time off the region
  obtain ⟨t, ⟨ht, htR⟩, hmin⟩ := ((isCompact_Icc (a := s) (b := s + 1)).inter_right
    hclosed).exists_isLeast (by
      obtain ⟨w, hw, he⟩ := (L.periodic i).exists_mem_Ico zero_lt_one v s
      refine ⟨w, Ico_subset_Icc_self hw, fun hm => hv ?_⟩
      rwa [show L.shadow i v = L.shadow i w from
        congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) he])
  have hst : s < t := ht.1.lt_of_ne fun e => htR (e ▸ hs)
  have hin : ∀ u ∈ Ico s t, L.shadow i u ∈ R.interior := fun u hu => by
    by_contra hno
    exact (hmin ⟨⟨hu.1, hu.2.le.trans ht.2⟩, hno⟩).not_gt hu.2
  have hopen : ∀ u ∈ Icc s t, ∀ b c r, R.hole b = .disc c r →
      L.shadow i u ∉ openRoundDisc c r := by
    intro u hu b c r hb hmem
    obtain ⟨w, hw, hwd⟩ := (closure_inter_open_nonempty_iff ((hopen_disc c r).preimage hc)).1
      ⟨u, by rwa [closure_Ico hst.ne], hmem⟩
    exact (hin w hw).2 (mem_iUnion.2 ⟨b, hb ▸ le_of_lt (α := ℝ) hwd⟩)
  obtain ⟨a, ha⟩ : ∃ a, L.shadow i t ∈ (R.hole a).carrier := by
    by_contra hno
    exact htR ⟨hbig t, fun hm => hno (mem_iUnion.1 hm)⟩
  have hcolour : ∀ (L' : Link) (Ω : Set (ℝ × ℝ)), L.AgreesOn L' Ω →
      (∀ P ∈ roundDisc R.centre R.radius,
        (∀ b c r, R.hole b = .disc c r → P ∉ openRoundDisc c r) → P ∈ Ω) →
      ∀ col circ, L'.IsEndColouring col circ →
        col (L.curve i s, true) = col (L.curve i t, false) := fun L' Ω hag hΩ col circ hcol =>
    hag.colour_eq hcol hst (fun u hu => hΩ _ (le_of_lt (α := ℝ) (hbig u)) (hopen u hu))
      fun u hu => hfree u (hin u (Ioo_subset_Ico_self hu))
  have hl := h.isHoleList a
  cases hH : R.hole a with
  | crossing P =>
    rw [hH] at hl ha
    obtain ⟨o, ho⟩ := IsSlotList.exists_incoming hl ha
    exact ⟨.inl ⟨a, o⟩, fun L' Ω hag hΩ col circ hcol =>
      (hcolour L' Ω hag hΩ col circ hcol).trans (congrArg col ho.symm)⟩
  | disc c r =>
    rw [hH] at hl ha
    have hon : ((L.shadow i t).1 - c.1) ^ 2 + ((L.shadow i t).2 - c.2) ^ 2 = r ^ 2 :=
      le_antisymm ha (not_lt.1 (hopen t (right_mem_Icc.2 hst.le) a c r hH))
    obtain ⟨o, ho⟩ := hl.2.1 i t hon
    refine ⟨.inl ⟨a, o⟩, fun L' Ω hag hΩ col circ hcol =>
      (hcolour L' Ω hag hΩ col circ hcol).trans ?_⟩
    have hmem := hΩ _ (le_of_lt (α := ℝ) (hbig t)) (hopen t (right_mem_Icc.2 hst.le))
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 ((hag.mem_iff _ hmem).2 (mem_iUnion.2 ⟨i, t, rfl⟩))
    have hflip := hcol.through j w ((hag.isDoublePoint_iff hmem hw).not.2
      (IsRimList.not_isDoublePoint hl (h.proper.2.1 a c r hH) hon))
    rw [hw, ← ho] at hflip
    rw [Sum.elim_inl, ← ho]
    cases hf : (hole a o).2
    · exact congrArg col (Prod.ext rfl hf.symm)
    · exact hflip.symm.trans (congrArg col (Prod.ext rfl hf.symm))

end Canon.Link

end

/-
The turn above a hole, carried along the loop down to its left foot.
-/
import Canon.DGGPR.StateSpace.Proofs.Twists.AxisTurn
import Canon.DGGPR.StateSpace.Proofs.Twists.FootPath
import Canon.DGGPR.StateSpace.Proofs.Twists.SlabTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopColumn

/-!
# The turn above a hole, carried to the left foot

After the turn above a hole, a turn about the loop from its left foot up over the top moves the
ribbon along the loop to the one with a turn at the foot only.  Along the loops both agree, up to
a multiple of the direction of the loop, with the turn about the line through the foot.

## Main definitions

* `FieldTheoryResults.DGGPR.footSlab`: the turn about the line through a foot, cut off nearer to the line.

## Main results

* `FieldTheoryResults.DGGPR.exists_footTurn`: the carrying turn.
-/

open scoped Manifold ContDiff Topology
open Set Filter RibbonGraphB DGGPR
open DGGPR.StateSpace (Handlebody.openSolid Handlebody.loopPlace Handlebody.loopProfile)
open DefectTQFT.HandlebodyModel (holeMiddle topOrdinate topOrdinate_mem topTurn topTurn_line
  topTurn_graphPoints topTurn_of_turns topAngle_eq topAngle_int_of_far graphPoints graphPoints_top
  turnRatio turnRatio_pos turnAngle footAbscissa footAbscissa_two_mul)

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- The turn about the line through the abscissa `m`, cut off at distance `1/20`. -/
def footSlab (m : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if |q.1 - m| < 1 / 20 then slabTurn m q else q

theorem footSlab_eventuallyEq_of_lt {m : ℝ} {q : ℝ × ℝ × ℝ} (h : |q.1 - m| < 1 / 20) :
    footSlab m =ᶠ[𝓝 q] slabTurn m := by
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - m|)
    continuous_const).mem_nhds h] with p hp
  exact if_pos hp

theorem footSlab_eventuallyEq {m : ℝ} {q : ℝ × ℝ × ℝ}
    (h : 1 / 20 < |q.1 - m| ∨ q.2.1 < -(17 / 10) ∨ -(13 / 10) < q.2.1) :
    footSlab m =ᶠ[𝓝 q] id := by
  rcases h with h | h
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - m|)).mem_nhds h] with p hp
    exact if_neg (not_lt.2 (show 1 / 20 < |p.1 - m| from hp).le)
  · filter_upwards [slabTurn_eventuallyEq (m := m) (q := q) (Or.inr h)] with p hp
    rw [footSlab, hp]
    exact ite_self _

/-- On the line the turn is the identity, and turns what is upright. -/
theorem fderiv_footSlab_line (m y : ℝ) :
    footSlab m (m, y, 0) = (m, y, 0) ∧ DifferentiableAt ℝ (footSlab m) (m, y, 0) ∧
      fderiv ℝ (footSlab m) (m, y, 0) (0, 1, 0) = (0, 1, 0) ∧
      fderiv ℝ (footSlab m) (m, y, 0) (0, 0, 1) =
        (turnRatio * Real.sin (turnAngle (-(17 / 10)) (-(13 / 10)) y), 0,
          Real.cos (turnAngle (-(17 / 10)) (-(13 / 10)) y)) := by
  have e := footSlab_eventuallyEq_of_lt (m := m) (q := (m, y, 0)) (by simp)
  have hd : DifferentiableAt ℝ (slabTurn m) (m, y, 0) :=
    differentiableAt_slabTurn (Or.inl (by simp))
  refine ⟨by simp [e.eq_of_nhds, slabTurn], hd.congr_of_eventuallyEq e, ?_, ?_⟩ <;>
    rw [e.fderiv_eq]
  · have hl : HasDerivAt (fun s : ℝ => ((m, s, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) y :=
      (hasDerivAt_const y m).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y 0))
    exact (hd.hasFDerivAt.comp_hasDerivAt y hl).unique
      (hl.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [slabTurn]))
  · set A := turnAngle (-(17 / 10)) (-(13 / 10)) y
    have hl : HasDerivAt (fun z : ℝ => ((m, y, z) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
      (hasDerivAt_const 0 m).prodMk ((hasDerivAt_const 0 y).prodMk (hasDerivAt_id 0))
    have hr : HasDerivAt (fun z : ℝ => ((m + turnRatio * z * Real.sin A, y, z * Real.cos A) :
        ℝ × ℝ × ℝ)) (turnRatio * Real.sin A, 0, Real.cos A) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul turnRatio).mul_const (Real.sin A)).const_add m
        |>.congr_deriv (by ring)).prodMk ((hasDerivAt_const 0 y).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos A)).congr_deriv (by ring)))
    exact (hd.hasFDerivAt.comp_hasDerivAt 0 hl).unique
      (hr.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [slabTurn, A]))

/-- Away from the middle of the hole and low down the turn above it is the identity. -/
theorem topTurn_eventuallyEq_of_far {j : ℕ} {q : ℝ × ℝ × ℝ}
    (h : q.2.1 < -(1 / 2) ∨ 1 / 10 < |q.1 - holeMiddle j|) : topTurn j =ᶠ[𝓝 q] id := by
  rcases h with h | h
  · filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1)
      continuous_const).mem_nhds h] with p hp
    rw [topTurn, if_neg fun hc => ?_]
    · rfl
    · have := (topOrdinate_mem (hc.1.trans (by norm_num))).1
      linarith [(abs_lt.1 hc.2).1, show p.2.1 < -(1 / 2) from hp]
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - holeMiddle j|)).mem_nhds h]
      with p hp
    obtain ⟨n, hn⟩ := topAngle_int_of_far (j := j) (q := (p.1, 0))
      (show 1 / 10 < |p.1 - holeMiddle j| from hp).le
    rw [topAngle_eq] at hn
    exact topTurn_of_turns hn

variable {g : ℕ}

/-- The loops lie in the solid. -/
theorem pathPoint_mem (i : Fin (g + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathPoint g i t ∈ graphPoints g ∧ pathPoint g i t ∈ Handlebody.openSolid g := by
  rw [pathPoint_eq_cubeToSpace]
  exact ⟨⟨_, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), rfl⟩,
    DefectTQFT.HandlebodyModel.cubeToSpace_mem_openSolid g
      (DGGPR.StateSpace.Handlebody.inDiscWithHoles_loopStrand g i ht)⟩

/-- Beyond short of the top the loop stays right of where it is at `3/5`. -/
theorem loopPlace_ge_right (j : Fin (g + 1)) {t : ℝ} (ht : t ∈ Icc (3 / 5 : ℝ) 1) :
    Handlebody.loopPlace g j (3 / 5) ≤ Handlebody.loopPlace g j t := by
  have h := DGGPR.StateSpace.Handlebody.loopProfile_le_cos (s := t) (by linarith [ht.1])
  have h' : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * (3 / 5)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, ht.2])
      (mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le)
  rw [loopPlace_mid (by norm_num) (by norm_num), Handlebody.loopPlace, holeMiddle]
  linarith

/-- The part of space in which the loop is turned: over the coupon, between the foot before and
short beyond the top. -/
def footRegion (g : ℕ) (j : Fin (g + 1)) : Set (ℝ × ℝ × ℝ) :=
  {q | -2 < q.2.1 ∧ footAbscissa (2 * (j : ℕ)) - 1 / 20 < q.1 ∧
    q.1 < Handlebody.loopPlace g j (3 / 5)}

theorem isOpen_footRegion (j : Fin (g + 1)) : IsOpen (footRegion g j) :=
  (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

/-- Outside the region the turn above the hole and the turn at the foot are the identity. -/
theorem eventuallyEq_of_notMem_footRegion {j : Fin (g + 1)} {q : ℝ × ℝ × ℝ}
    (h : q ∉ footRegion g j) (hx : q.1 ≠ footAbscissa (2 * (j : ℕ)) - 1 / 20) :
    topTurn j =ᶠ[𝓝 q] id ∧ footSlab (footAbscissa (2 * (j : ℕ))) =ᶠ[𝓝 q] id := by
  simp only [footRegion, mem_ofPred_eq, not_and_or, not_lt] at h
  rw [footAbscissa_two_mul] at h hx ⊢
  rcases h with h | h | h
  · exact ⟨topTurn_eventuallyEq_of_far (Or.inl (by linarith)),
      footSlab_eventuallyEq (Or.inr (Or.inl (by linarith)))⟩
  · have h' := lt_of_le_of_ne h hx
    exact ⟨topTurn_eventuallyEq_of_far (Or.inr (lt_abs.2 (Or.inr (by rw [holeMiddle]; linarith)))),
      footSlab_eventuallyEq (Or.inl (lt_abs.2 (Or.inr (by linarith))))⟩
  · have h' := (loopPlace_top_values (g := g) (j := j)).2
    have hm := monotoneOn_loopPlace (g := g) (j := j) (show (27 / 50 : ℝ) ∈ Icc (0 : ℝ) (3 / 5) by
      norm_num) (show (3 / 5 : ℝ) ∈ Icc (0 : ℝ) (3 / 5) by norm_num) (by norm_num)
    rw [holeMiddle] at h'
    exact ⟨topTurn_eventuallyEq_of_far (Or.inr (lt_abs.2 (Or.inl (by rw [holeMiddle]; linarith)))),
      footSlab_eventuallyEq (Or.inl (lt_abs.2 (Or.inl (by linarith))))⟩

/-- A loop is in the region over the used times only. -/
theorem notMem_footRegion_loop (i j : Fin (g + 1)) {t : ℝ}
    (h : i = j → t ∈ Icc (3 / 5 : ℝ) 1) :
    pathPoint g i t ∉ footRegion g j ∧
      (pathPoint g i t).1 ≠ footAbscissa (2 * (j : ℕ)) - 1 / 20 := by
  obtain ⟨l1, l2⟩ := DGGPR.StateSpace.Handlebody.loopPlace_mem g i t
  obtain ⟨r1, r2⟩ := DGGPR.StateSpace.Handlebody.loopPlace_mem g j (3 / 5)
  rw [footRegion, footAbscissa_two_mul]
  simp only [pathPoint, mem_ofPred_eq, not_and_or, not_lt]
  rcases lt_trichotomy (i : ℕ) j with hlt | he | hlt
  · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
    exact ⟨Or.inr (Or.inl (by linarith)), ne_of_lt (by linarith)⟩
  · obtain rfl := Fin.ext he
    have h1 := loopPlace_ge_right i (h rfl)
    have h2 := (loopPlace_top_values (g := g) (j := i)).2
    have h3 := monotoneOn_loopPlace (g := g) (j := i) (show (27 / 50 : ℝ) ∈ Icc (0 : ℝ) (3 / 5) by
      norm_num) (show (3 / 5 : ℝ) ∈ Icc (0 : ℝ) (3 / 5) by norm_num) (by norm_num)
    rw [holeMiddle] at h2
    exact ⟨Or.inr (Or.inr h1), ne_of_gt (by linarith)⟩
  · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
    exact ⟨Or.inr (Or.inr (by linarith)), ne_of_gt (by linarith)⟩

/-- **The carrying turn.** A turn of space with compact support in the solid right of `3/2`, the
identity outside the region about the loop, which after the turn above the hole agrees along the
loops with the turn at the left foot, up to the direction of the loops. -/
theorem exists_footTurn (j : Fin (g + 1)) :
    ∃ (P : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧
      K ⊆ Handlebody.openSolid g ∩ footRegion g j ∧ (∀ q ∉ K, P q = q) ∧
      (∀ q, 0 < det3 (fderiv ℝ P q (1, 0, 0)) (fderiv ℝ P q (0, 1, 0))
        (fderiv ℝ P q (0, 0, 1))) ∧
      ∀ i : Fin (g + 1), ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (topTurn j) (pathPoint g i t) →
        (P ∘ topTurn j) (pathPoint g i t) = pathPoint g i t ∧
        footSlab (footAbscissa (2 * (j : ℕ))) (pathPoint g i t) = pathPoint g i t ∧
        DifferentiableAt ℝ (footSlab (footAbscissa (2 * (j : ℕ)))) (pathPoint g i t) ∧
        fderiv ℝ (P ∘ topTurn j) (pathPoint g i t) (deriv (pathPoint g i) t) =
          fderiv ℝ (footSlab (footAbscissa (2 * (j : ℕ)))) (pathPoint g i t)
            (deriv (pathPoint g i) t) ∧
        ∃ c : ℝ, fderiv ℝ (P ∘ topTurn j) (pathPoint g i t) (0, 0, 1) =
          fderiv ℝ (footSlab (footAbscissa (2 * (j : ℕ)))) (pathPoint g i t) (0, 0, 1) +
            c • fderiv ℝ (footSlab (footAbscissa (2 * (j : ℕ)))) (pathPoint g i t)
              (deriv (pathPoint g i) t) := by
  set m := footAbscissa (2 * (j : ℕ)) with hm
  obtain ⟨X, ρ, α, hX, hρs, hρ, hα, hsupp, hax⟩ := exists_footAxis (g := g) (j := j)
  set U := pathLevel g j
  have hmv : m = 3 * (((j : ℕ) : ℝ) + 1) - 29 / 20 := footAbscissa_two_mul _
  -- the tube
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun r => axisPlace X (r.1, r.2.1, r.2.2 / ρ r.1)
  have hF : Continuous F := by
    have h1 : Continuous fun r : ℝ × ℝ × ℝ => X r.1 := hX.continuous.comp continuous_fst
    have h2 : Continuous fun r : ℝ × ℝ × ℝ => r.2.2 / ρ r.1 :=
      continuous_snd.snd.div (hρs.continuous.comp continuous_fst) fun r => (hρ r.1).ne'
    exact (continuous_snd.fst.add h1).prodMk
      (((continuous_fst.sub continuous_snd.fst).sub h1).prodMk h2)
  have hcentre : footSpan g j ×ˢ {((0, 0) : ℝ × ℝ)} ⊆
      F ⁻¹' (Handlebody.openSolid g ∩ footRegion g j) := by
    rintro ⟨u, w⟩ ⟨hu, rfl : w = (0, 0)⟩
    obtain ⟨t, ht, rfl⟩ := exists_time_of_mem_footSpan hu
    have e : F (U t, (0, 0)) = pathPoint g j t := by
      simp only [F, axisPlace, (hax t ht).1]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [U, pathLevel, pathPoint]
    show F (U t, (0, 0)) ∈ Handlebody.openSolid g ∩ footRegion g j
    rw [e]
    have hI : t ∈ Icc (0 : ℝ) (3 / 5) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨(pathPoint_mem j ⟨hI.1, by linarith [hI.2]⟩).2, ?_, ?_, ?_⟩
    · have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (by linarith [ht.1])) (by nlinarith [Real.pi_pos, ht.2])
      simp only [pathPoint]
      linarith
    · simp only [pathPoint]
      linarith [(DGGPR.StateSpace.Handlebody.loopPlace_mem g j t).1]
    · refine (monotoneOn_loopPlace hI ⟨by norm_num, by norm_num⟩ ht.2).trans_lt ?_
      rw [loopPlace_mid (by norm_num) (by norm_num), loopPlace_mid (by norm_num) (by norm_num)]
      have : Real.cos (Real.pi * (3 / 5)) < Real.cos (Real.pi * (29 / 50)) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
      linarith
  obtain ⟨O₁, O₂, -, hO₂, hs₁, hs₂, hO⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := ((0, 0) : ℝ × ℝ)))
    (((DGGPR.StateSpace.Handlebody.isOpen_openSolid g).inter (isOpen_footRegion j)).preimage hF)
    hcentre
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO₂ (0, 0) (hs₂ rfl)
  set δ := ε / 2 with hδd
  have hδ : δ ≠ 0 := (half_pos hε).ne'
  set K := axisTube ρ X (U (3 / 200)) (U (29 / 50)) δ
  have hKsub : K ⊆ Handlebody.openSolid g ∩ footRegion g j := by
    rintro _ ⟨r, ⟨hr, hw⟩, rfl⟩
    refine hO ⟨hs₁ hr, hball ?_⟩
    have hw' : r.2.1 ^ 2 + r.2.2 ^ 2 ≤ δ ^ 2 := hw
    have h1 : |r.2.1| ≤ δ := abs_le_of_sq_le_sq (by nlinarith) (half_pos hε).le
    have h2 : |r.2.2| ≤ δ := abs_le_of_sq_le_sq (by nlinarith) (half_pos hε).le
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)
  have hK : IsCompact K := isCompact_axisTube hX hρs hρ _ _
  have hfix : ∀ q ∉ K, axisTurn ρ α δ X q = q := fun q hq =>
    axisTurn_of_notMem hρ hδ hsupp hq
  obtain ⟨P, hP, hdet⟩ := exists_axisTurnDiffeo hX hρs hρ hα hδ hsupp
  refine ⟨P, K, hK, hKsub, fun q hq => (hP q).trans (hfix q hq), hdet, fun i t ht htop => ?_⟩
  have hP' : (P : ℝ × ℝ × ℝ → _) = axisTurn ρ α δ X := funext hP
  have hPout : ∀ q : ℝ × ℝ × ℝ, (q ∉ footRegion g j ∨ q.1 + q.2.1 ∉ footSpan g j) →
      axisTurn ρ α δ X =ᶠ[𝓝 q] id := fun q hq => by
    rcases hq with hq | hq
    · exact eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKsub h).2) hfix
    · have ho : IsOpen {q : ℝ × ℝ × ℝ | q.1 + q.2.1 ∉ footSpan g j} :=
        isClosed_Icc.isOpen_compl.preimage (continuous_fst.add continuous_snd.fst)
      refine eventually_of_mem (ho.mem_nhds hq) fun p hp => hfix p ?_
      rintro ⟨r, ⟨hr, -⟩, rfl⟩
      refine hp ?_
      simpa [axisPlace, footSpan] using hr
  set p := pathPoint g i t
  set γ := deriv (pathPoint g i) t
  rw [hP']
  -- where all three turns are the identity
  have hid : topTurn j =ᶠ[𝓝 p] id → footSlab m =ᶠ[𝓝 p] id →
      axisTurn ρ α δ X =ᶠ[𝓝 p] id →
      (axisTurn ρ α δ X ∘ topTurn j) p = p ∧ footSlab m p = p ∧
        DifferentiableAt ℝ (footSlab m) p ∧
        fderiv ℝ (axisTurn ρ α δ X ∘ topTurn j) p γ = fderiv ℝ (footSlab m) p γ ∧
        ∃ c : ℝ, fderiv ℝ (axisTurn ρ α δ X ∘ topTurn j) p (0, 0, 1) =
          fderiv ℝ (footSlab m) p (0, 0, 1) + c • fderiv ℝ (footSlab m) p γ := by
    intro e1 e2 e3
    have e : (axisTurn ρ α δ X ∘ topTurn j) =ᶠ[𝓝 p] id := by
      filter_upwards [e1, (htop.continuousAt.eventually (by rwa [e1.eq_of_nhds] :
        ∀ᶠ q in 𝓝 (topTurn j p), axisTurn ρ α δ X q = id q))] with q h1 h2
      exact h2.trans h1
    refine ⟨e.eq_of_nhds, e2.eq_of_nhds, differentiableAt_id.congr_of_eventuallyEq e2,
      by rw [e.fderiv_eq, e2.fderiv_eq], 0, ?_⟩
    rw [e.fderiv_eq, e2.fderiv_eq]
    simp
  by_cases hreg : i = j → t ∈ Icc (3 / 5 : ℝ) 1
  · obtain ⟨h1, h2⟩ := notMem_footRegion_loop i j hreg
    exact hid (eventuallyEq_of_notMem_footRegion h1 h2).1
      (eventuallyEq_of_notMem_footRegion h1 h2).2 (hPout p (Or.inl h1))
  obtain ⟨rfl, ht'⟩ := Classical.not_imp.1 hreg
  have hI : t ∈ Icc (0 : ℝ) (3 / 5) :=
    ⟨ht.1, le_of_not_gt fun h => ht' ⟨h.le, ht.2⟩⟩
  have hx : p.1 = Handlebody.loopPlace g i t := rfl
  have hy : p.2.1 = -2 + 207 / 50 * Real.sin (Real.pi * t) := rfl
  obtain ⟨v1, v2⟩ := loopPlace_top_values (g := g) (j := i)
  by_cases hcore : t ∈ Icc (3 / 200 : ℝ) (29 / 50)
  swap
  · have hu : p.1 + p.2.1 ∉ footSpan g i := by
      rw [hx, hy]
      exact fun h => hcore ((pathLevel_mem_footSpan_iff hI).1 h)
    simp only [mem_Icc, not_and_or, not_le] at hcore
    rcases hcore with hc | hc
    · have e : p.1 = m := by rw [hx, loopPlace_of_le (by linarith)]
      have hs : Real.sin (Real.pi * t) ≤ 48 / 1000 :=
        (Real.sin_le (mul_nonneg Real.pi_pos.le hI.1)).trans (by nlinarith [Real.pi_lt_d2, hI.1])
      exact hid (topTurn_eventuallyEq_of_far (Or.inr (lt_abs.2 (Or.inr
          (by rw [e, hmv, holeMiddle]; linarith)))))
        (footSlab_eventuallyEq (Or.inr (Or.inl (by rw [hy]; linarith)))) (hPout p (Or.inr hu))
    · have h27 := monotoneOn_loopPlace (g := g) (j := i)
        (show (27 / 50 : ℝ) ∈ Icc (0 : ℝ) (3 / 5) by norm_num) hI (by linarith)
      rw [holeMiddle] at v2
      exact hid (topTurn_eventuallyEq_of_far (Or.inr (lt_abs.2 (Or.inl
          (by rw [hx, holeMiddle]; linarith)))))
        (footSlab_eventuallyEq (Or.inl (lt_abs.2 (Or.inl (by rw [hx, hmv]; linarith)))))
        (hPout p (Or.inr hu))
  -- along the turned part
  obtain ⟨hXt, hXd, hρtop, hρfoot, hαt⟩ := hax t hcore
  set u := U t with hu
  have hp : p = (X u, u - X u, 0) := by
    rw [hXt, hu]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show _ = pathLevel g i t - _
    simp only [p, pathPoint, pathLevel]
    ring
  have hI' : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [hcore.1]) (by linarith [hcore.2])
  have hγ : γ = (deriv X u * deriv U t, deriv U t - deriv X u * deriv U t, 0) := by
    have hx' := (contDiff_loopPlace (g := g) (j := i)).differentiable (by simp) t |>.hasDerivAt
    have hd : HasDerivAt (pathPoint g i)
        (deriv (Handlebody.loopPlace g i) t, deriv U t - deriv (Handlebody.loopPlace g i) t, 0) t :=
      hx'.prodMk ((((contDiff_pathLevel.differentiable (by simp) t).hasDerivAt.sub hx'
        ).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [pathLevel])).prodMk
          (hasDerivAt_const t 0))
    rw [hXd]
    exact hd.deriv
  have hUpos : 0 < deriv U t := deriv_pathLevel_pos hI
  have hγtop : fderiv ℝ (topTurn i) p γ = γ := by
    have hd := ((contDiff_pathPoint (g := g) (j := i)).differentiable (by simp) t).hasDerivAt
    refine (htop.hasFDerivAt.comp_hasDerivAt t hd).unique (hd.congr_of_eventuallyEq ?_)
    filter_upwards [hI'] with s hs
    exact topTurn_graphPoints i (pathPoint_mem i hs).1
  have htp : topTurn i p = p := topTurn_graphPoints i (pathPoint_mem i ht).1
  obtain ⟨hfix', -⟩ := fderiv_axisTurn hX hρs hρ hα hδ u (0, 0, 0)
  have hda := (contDiff_axisTurn (δ := δ) hX hρs hρ hα).differentiable (by simp) p
  have hD : ∀ v, fderiv ℝ (axisTurn ρ α δ X ∘ topTurn i) p v =
      fderiv ℝ (axisTurn ρ α δ X) (X u, u - X u, 0) (fderiv ℝ (topTurn i) p v) := fun v => by
    rw [fderiv_comp p (by rwa [htp]) htop, htp, hp]
    rfl
  have hfixp : (axisTurn ρ α δ X ∘ topTurn i) p = p := by
    rw [Function.comp_apply, htp, hp, hfix']
  have hDγ : fderiv ℝ (axisTurn ρ α δ X ∘ topTurn i) p γ = γ := by
    rw [hD, hγtop, (fderiv_axisTurn hX hρs hρ hα hδ u γ).2, hγ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  -- the turn above the hole on the upright direction
  set A := turnAngle (holeMiddle i - 1 / 10) (holeMiddle i + 1 / 10) (Handlebody.loopPlace g i t)
    with hAd
  have htopz : fderiv ℝ (topTurn i) p (0, 0, 1) =
      (0, -(turnRatio * Real.sin A), Real.cos A) := by
    have hl : HasDerivAt (fun z : ℝ => ((p.1, p.2.1, z) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
      (hasDerivAt_const 0 _).prodMk ((hasDerivAt_const 0 _).prodMk (hasDerivAt_id 0))
    by_cases hfar : 1 / 10 < |p.1 - holeMiddle i|
    · obtain ⟨n, hn⟩ := topAngle_int_of_far (j := i) (q := (p.1, 0)) hfar.le
      rw [topAngle_eq, show ((p.1, (0 : ℝ)) : ℝ × ℝ).1 = p.1 from rfl, hx, ← hAd] at hn
      have hs : Real.sin A = 0 := by
        rw [hn, show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi _
      rw [(topTurn_eventuallyEq_of_far (Or.inr hfar)).fderiv_eq, hs,
        hn, Real.cos_int_mul_two_pi]
      simp
    · have hy' : p.2.1 = topOrdinate i p.1 := by
        obtain ⟨-, h | h | ⟨-, h⟩⟩ := graphPoints_top i (pathPoint_mem i ht).1
        · have h8 : 1 / 8 ≤ t := by
            by_contra h8
            refine hfar ?_
            rw [hx, loopPlace_of_le (not_le.1 h8).le, footAbscissa_two_mul, holeMiddle]
            exact lt_abs.2 (Or.inr (by linarith))
          have hz : 23 / 50 < t ∧ t < 27 / 50 := by
            by_contra hz
            have := abs_loopPlace_sub_ge (g := g) (j := i) hI hz
            rw [hx] at hfar
            linarith [not_lt.1 hfar]
          have hs : 9 / 10 ≤ Real.sin (Real.pi * t) := by
            rw [show Real.pi * t = Real.pi * (t - 1 / 2) + Real.pi / 2 by ring,
              Real.sin_add_pi_div_two]
            have : (Real.pi * (t - 1 / 2)) ^ 2 ≤ (1 / 5) ^ 2 := sq_le_sq'
              (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
              (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
            linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * (t - 1 / 2))]
          linarith [hy]
        · exact absurd (lt_trans (by norm_num) h) hfar
        · exact h
      have he : p = (p.1, topOrdinate i p.1, 0) := Prod.ext rfl (Prod.ext hy' rfl)
      have hr : HasDerivAt (fun z : ℝ => ((p.1, topOrdinate i p.1 -
          turnRatio * z * Real.sin A, z * Real.cos A) : ℝ × ℝ × ℝ))
          (0, -(turnRatio * Real.sin A), Real.cos A) 0 :=
        (hasDerivAt_const 0 _).prodMk
          ((((((hasDerivAt_id (0 : ℝ)).const_mul turnRatio).mul_const (Real.sin A)).const_sub
            (topOrdinate i p.1)).congr_deriv (by ring)).prodMk
            (((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos A)).congr_deriv (by ring)))
      refine (htop.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (Prod.ext rfl (Prod.ext rfl rfl))).unique
        (hr.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
      simp only [Function.comp_apply, hy', topTurn_line, hAd, hx]
  have hDz := (hD (0, 0, 1)).trans (by rw [htopz, (fderiv_axisTurn hX hρs hρ hα hδ u _).2])
  rcases lt_or_ge t (1 / 8) with h8 | h8
  · -- at the foot
    have hxm : Handlebody.loopPlace g i t = m := loopPlace_of_le h8.le
    have hA : A = 0 := by
      rw [hAd, turnAngle, smoothStep_of_le (by linarith)
        (by rw [hxm, hmv, holeMiddle]; linarith), mul_zero]
    have hX0 : deriv X u = 0 := by
      have : deriv (Handlebody.loopPlace g i) t = 0 := by
        have e : Handlebody.loopPlace g i =ᶠ[𝓝 t] fun _ => m :=
          eventually_of_mem (Iio_mem_nhds h8) fun s hs => loopPlace_of_le (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
      rw [← hXd] at this
      exact (mul_eq_zero.1 this).resolve_right hUpos.ne'
    have hum : u - m = p.2.1 := by rw [hp, hXt, hxm]
    have hαy : α u = turnAngle (-(17 / 10)) (-(13 / 10)) p.2.1 := by
      rw [hαt, hum, hA, sub_zero]
    obtain ⟨s1, s2, s3, s4⟩ := fderiv_footSlab_line m p.2.1
    have he : p = (m, p.2.1, 0) := Prod.ext (hx.trans hxm) (Prod.ext rfl rfl)
    rw [← he] at s1 s2 s3 s4
    have hγ' : γ = deriv U t • ((0, 1, 0) : ℝ × ℝ × ℝ) := by simp [hγ, hX0]
    have hSγ : fderiv ℝ (footSlab m) p γ = γ := by rw [hγ', map_smul, s3]
    refine ⟨hfixp, s1, s2, hDγ.trans hSγ.symm, -(turnRatio * Real.sin (α u)) / deriv U t, ?_⟩
    rw [hDz, hSγ, s4, ← hαy, hγ', hρfoot h8.le, hA, hX0]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hUpos.ne']
  -- higher up the turn at the foot is not seen
  have hsl : footSlab m =ᶠ[𝓝 p] id := footSlab_eventuallyEq (Or.inr (Or.inr
    (by rw [hy]; exact (pathLevel_sub_foot (g := g) (j := i) ⟨h8, hI.2⟩).1)))
  have hα2 : α u = 2 * Real.pi - A := by
    rw [hαt, turnAngle, smoothStep_of_ge (by norm_num)
      (pathLevel_sub_foot (g := g) (j := i) ⟨h8, hI.2⟩).2.le, mul_one]
  have hcos : Real.cos (α u) = Real.cos A := by rw [hα2, Real.cos_two_pi_sub]
  have hsin : Real.sin (α u) = -Real.sin A := by rw [hα2, Real.sin_two_pi_sub]
  refine ⟨hfixp, hsl.eq_of_nhds, differentiableAt_id.congr_of_eventuallyEq hsl,
    by rw [hsl.fderiv_eq, fderiv_id]; exact hDγ,
    -(turnRatio * Real.sin A) / deriv U t, ?_⟩
  rw [hDz, hsl.fderiv_eq, fderiv_id, hcos, hsin, hγ]
  by_cases hz : t ∈ Icc (23 / 50 : ℝ) (27 / 50)
  · have h1 := hρtop hz
    have h2 : deriv X u ≠ 0 := fun h => by simpa [h1, h] using (hρ u)
    have hsc := Real.sin_sq_add_cos_sq A
    have hr := turnRatio_pos.ne'
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [h1] <;> field_simp
    · ring
    · ring
    · linear_combination hsc
  · have hs : Real.sin A = 0 ∧ Real.cos A = 1 := by
      have hfar := abs_loopPlace_sub_ge (g := g) (j := i) hI fun h => hz (Ioo_subset_Icc_self h)
      obtain ⟨n, hn⟩ := topAngle_int_of_far (j := i) (q := (p.1, 0))
        (by dsimp only; rw [hx]; linarith)
      rw [topAngle_eq, show ((p.1, (0 : ℝ)) : ℝ × ℝ).1 = p.1 from rfl, hx, ← hAd] at hn
      refine ⟨?_, by rw [hn, Real.cos_int_mul_two_pi]⟩
      rw [hn, show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hs]

end FieldTheoryResults.DGGPR

end

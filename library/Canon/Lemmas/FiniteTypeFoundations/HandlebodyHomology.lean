/-
The first homology of the standard handlebodies.
-/
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyWindings
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.TwoPieces
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Mathlib.RingTheory.OrzechProperty

/-!
# The Lagrangian is the kernel of the windings along the handles

The handlebody is the union of an open neighbourhood of its box and of the handles above the
square; both are deformed into the box and meet in two stubs for each handle.  So the first
homology embeds in a free module of rank `g`, on which the windings along the handles are
surjective, hence bijective.  So a class of the surface dies in the handlebody exactly when all
these windings vanish on it.

## Main results

* `FiniteTypeFoundations.Windings.mem_surfaceLagrangian_iff`: the kernel of the windings.
* `FiniteTypeFoundations.Windings.add_sum_parallelClass_mem`: with the parallels the Lagrangian
  spans the first homology of the surface.
-/

open Set Topology CategoryTheory AlgebraicTopology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The height of a point of the handlebody. -/
abbrev handlebodyHeight (x : standardHandlebody g) : ℝ :=
  (x : Space) 2

/-- The index of the handle over a point above the square is unique. -/
theorem handle_unique {q : Space} {i j : Fin g} (hi : coreDistSq g i q ≤ (1 / 12) ^ 2)
    (hj : coreDistSq g j q ≤ (1 / 12) ^ 2) : i = j := by
  by_contra h
  exact absurd hj (not_le.2 (lt_coreDistSq_of_ne (Ne.symm h)
    (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le hi) (by norm_num))))

/-- Below height `1/12` a point of a solid tube is off the middle of its handle. -/
theorem handleCoord_ne_zero {i : Fin g} {q : Space} (hi : coreDistSq g i q ≤ (1 / 12) ^ 2)
    (h0 : 0 ≤ q 2) (h : q 2 < 1 / 12) : handleCoord g i q ≠ 0 := fun e => by
  have := (bounds_of_coreDistSq_le hi).1
  rw [e, zero_pow two_ne_zero, zero_add, Real.sqrt_sq h0] at this
  linarith

/-- The point of the half plane `u` turned to the distance from the centre of handle `i` that a
point `q` has, with the second coordinate of `q`. -/
def foldPoint (i : Fin g) (u : ℝ × ℝ) (q : Space) : Space :=
  handlePoint i (√(handleCoord g i q ^ 2 + q 2 ^ 2) * u.1 / √(u.1 ^ 2 + u.2 ^ 2)) (q 1)
    (√(handleCoord g i q ^ 2 + q 2 ^ 2) * u.2 / √(u.1 ^ 2 + u.2 ^ 2))

/-- Turning keeps a point in its solid tube. -/
theorem foldPoint_mem {i : Fin g} {u : ℝ × ℝ} {q : Space} (hu : u ≠ 0) (hu2 : 0 ≤ u.2)
    (hi : coreDistSq g i q ≤ (1 / 12) ^ 2) :
    foldPoint i u q ∈ standardHandlebody g ∧ coreDistSq g i (foldPoint i u q) ≤ (1 / 12) ^ 2 := by
  set R := √(handleCoord g i q ^ 2 + q 2 ^ 2)
  set m := √(u.1 ^ 2 + u.2 ^ 2)
  have hpos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    rcases not_and_or.1 (fun h : u.1 = 0 ∧ u.2 = 0 => hu (Prod.ext h.1 h.2)) with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg u.2]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg u.1]
  have hm : m ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt hpos.le
  have hm0 : 0 < m := Real.sqrt_pos.2 hpos
  have hsum : (R * u.1 / m) ^ 2 + (R * u.2 / m) ^ 2 = R ^ 2 := by
    field_simp
    rw [hm]
  have hd : coreDistSq g i (foldPoint i u q) = coreDistSq g i q := by
    rw [coreDistSq, foldPoint, handleCoord_handlePoint, sub_self, add_zero]
    show (√((R * u.1 / m) ^ 2 + (R * u.2 / m) ^ 2) - 1 / 4) ^ 2 + q 1 ^ 2 = _
    rw [hsum, Real.sqrt_sq (Real.sqrt_nonneg _)]
    rfl
  have hX := abs_handleCoord_le_of_coreDistSq_le (hd.trans_le hi)
  rw [foldPoint, handleCoord_handlePoint, sub_self, add_zero] at hX
  refine ⟨⟨abs_handlePoint_zero_le i (hX.trans (by norm_num)) _ _, ?_, Or.inr ⟨?_, i,
    hd.trans_le hi⟩⟩, hd.trans_le hi⟩
  · show |q 1| ≤ 1
    exact (bounds_of_coreDistSq_le hi).2.2.trans (by norm_num)
  · show 0 ≤ R * u.2 / m
    positivity

/-- Turning to the point's own direction changes nothing. -/
theorem foldPoint_self {i : Fin g} {q : Space} (hi : coreDistSq g i q ≤ (1 / 12) ^ 2) :
    foldPoint i (handleCoord g i q, q 2) q = q := by
  have hR : √(handleCoord g i q ^ 2 + q 2 ^ 2) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le hi).1)
  simp only [foldPoint]
  rw [mul_div_assoc, mul_div_assoc, mul_div_cancel₀ _ hR, mul_div_cancel₀ _ hR,
    handlePoint_handleCoord]

/-- A part of the handlebody whose points in the solid tubes can be turned down to the square is
null-homotopic in the handlebody. -/
theorem map_val_eq_zero_of_fold (A : Set (standardHandlebody g))
    (u : Fin g → ℝ × Space → ℝ × ℝ) (hu : ∀ i, Continuous (u i))
    (hne : ∀ i, ∀ s : I, ∀ x ∈ A, 0 ≤ handlebodyHeight x →
      coreDistSq g i (x : Space) ≤ (1 / 12) ^ 2 → u i ((s : ℝ), x) ≠ 0 ∧ 0 ≤ (u i ((s : ℝ), x)).2)
    (hbase : ∀ i, ∀ s : I, ∀ x ∈ A, handlebodyHeight x = 0 →
      coreDistSq g i (x : Space) ≤ (1 / 12) ^ 2 →
        u i ((s : ℝ), x) = (handleCoord g i x, (x : Space) 2))
    (h0 : ∀ i q, u i (0, q) = (handleCoord g i q, q 2)) (h1 : ∀ i q, (u i (1, q)).2 = 0) :
    integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, standardHandlebody g)) = 0 := by
  classical
  let sheet (i : Fin g) : Set A :=
    {x | 0 ≤ handlebodyHeight x.1 ∧ coreDistSq g i (x.1 : Space) ≤ (1 / 12) ^ 2}
  let S : Option (Fin g) → Set (I × A) := fun o => Prod.snd ⁻¹'
    (o.elim {x | handlebodyHeight x.1 ≤ 0} sheet)
  let K : I × A → Space := fun p =>
    if h : 0 < handlebodyHeight p.2.1 ∧ ∃ i, coreDistSq g i (p.2.1 : Space) ≤ (1 / 12) ^ 2
    then foldPoint h.2.choose (u h.2.choose ((p.1 : ℝ), (p.2.1 : Space))) (p.2.1 : Space)
    else (p.2.1 : Space)
  have hflat : ∀ p : I × A, handlebodyHeight p.2.1 ≤ 0 → K p = (p.2.1 : Space) :=
    fun p hp => dif_neg fun h => absurd h.1 (not_lt.2 hp)
  have hsheet : ∀ (p : I × A) (i : Fin g), p.2 ∈ sheet i →
      K p = foldPoint i (u i ((p.1 : ℝ), (p.2.1 : Space))) (p.2.1 : Space) := by
    intro p i hp
    rcases hp.1.lt_or_eq with hz | hz
    · have h : 0 < handlebodyHeight p.2.1 ∧
          ∃ j, coreDistSq g j (p.2.1 : Space) ≤ (1 / 12) ^ 2 := ⟨hz, i, hp.2⟩
      rw [show K p = _ from dif_pos h, handle_unique h.2.choose_spec hp.2]
    · rw [hflat p hz.ge, hbase i p.1 p.2.1 p.2.2 hz.symm hp.2, foldPoint_self hp.2]
  have hzc : Continuous fun x : A => handlebodyHeight x.1 := by fun_prop
  have hcont : Continuous K := by
    refine (locallyFinite_of_finite S).continuous (eq_univ_of_forall fun p => ?_) (fun o => ?_)
      fun o => ?_
    · rcases p.2.1.2.2.2 with h | ⟨h, i, hi⟩
      · exact mem_iUnion.2 ⟨none, h.2⟩
      · exact mem_iUnion.2 ⟨some i, h, hi⟩
    · refine IsClosed.preimage continuous_snd ?_
      cases o with
      | none => exact isClosed_le hzc continuous_const
      | some i =>
        exact (isClosed_le continuous_const hzc).and (isClosed_le
          ((continuous_coreDistSq i).comp (continuous_subtype_val.comp continuous_subtype_val))
          continuous_const)
    · cases o with
      | none => exact ((continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_snd)).continuousOn).congr fun p hp => hflat p hp
      | some i =>
        refine ContinuousOn.congr ?_ fun p hp => hsheet p i hp
        have hq : Continuous fun p : I × A => (p.2.1 : Space) := by fun_prop
        have huc : Continuous fun p : I × A => u i ((p.1 : ℝ), (p.2.1 : Space)) :=
          (hu i).comp ((continuous_subtype_val.comp continuous_fst).prodMk hq)
        have hR : Continuous fun p : I × A =>
            √(handleCoord g i (p.2.1 : Space) ^ 2 + (p.2.1 : Space) 2 ^ 2) :=
          (((continuous_handleCoord i).comp hq).pow 2 |>.add
            (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hq).pow 2)).sqrt
        have hn : ∀ p ∈ S (some i), √((u i ((p.1 : ℝ), (p.2.1 : Space))).1 ^ 2 +
            (u i ((p.1 : ℝ), (p.2.1 : Space))).2 ^ 2) ≠ 0 := fun p hp => by
          obtain ⟨h, -⟩ := hne i p.1 p.2.1 p.2.2 hp.1 hp.2
          refine (Real.sqrt_pos.2 ?_).ne'
          rcases not_and_or.1 (fun e => h (Prod.ext e.1 e.2) :
            ¬((u i ((p.1 : ℝ), (p.2.1 : Space))).1 = 0 ∧ _ = (0 : ℝ))) with h | h
          · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u i ((p.1 : ℝ), (p.2.1 : Space))).2]
          · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u i ((p.1 : ℝ), (p.2.1 : Space))).1]
        unfold foldPoint handlePoint
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
        have hm : Continuous fun p : I × A => √((u i ((p.1 : ℝ), (p.2.1 : Space))).1 ^ 2 +
            (u i ((p.1 : ℝ), (p.2.1 : Space))).2 ^ 2) :=
          ((huc.fst.pow 2).add (huc.snd.pow 2)).sqrt
        fin_cases k
        · exact (continuousOn_const.mul (continuousOn_const.add ((hR.mul huc.fst).continuousOn.div
            hm.continuousOn hn))).div_const _ |>.sub continuousOn_const
        · exact (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp hq)).continuousOn
        · exact (hR.mul huc.snd).continuousOn.div hm.continuousOn hn
  have hmem : ∀ p, K p ∈ standardHandlebody g := fun p => by
    rcases le_or_gt (handlebodyHeight p.2.1) 0 with h | h
    · rw [hflat p h]; exact p.2.1.2
    · obtain ⟨-, i, hi⟩ := p.2.1.2.2.2.resolve_left fun e => absurd e.2 (not_le.2 h)
      rw [hsheet p i ⟨h.le, hi⟩]
      obtain ⟨a, b⟩ := hne i p.1 p.2.1 p.2.2 h.le hi
      exact (foldPoint_mem a b hi).1
  have hbox : ∀ x : A, K (1, x) ∈ lowerBox := fun x => by
    refine ⟨(hmem _).1, (hmem _).2.1, ?_⟩
    rcases le_or_gt (handlebodyHeight x.1) 0 with h | h
    · rw [hflat (1, x) h]
      rcases x.1.2.2.2 with h' | ⟨h', -⟩
      · exact h'
      · exact ⟨le_trans (by norm_num) h', h⟩
    · obtain ⟨-, i, hi⟩ := x.1.2.2.2.resolve_left fun e => absurd e.2 (not_le.2 h)
      rw [hsheet (1, x) i ⟨h.le, hi⟩]
      show √_ * (u i (((1 : I) : ℝ), _)).2 / _ ∈ Icc (-2 : ℝ) 0
      rw [Icc.coe_one, h1, mul_zero, zero_div]
      norm_num
  have hsub : ∀ q ∈ lowerBox, q ∈ standardHandlebody g := fun q hq =>
    ⟨hq.1, hq.2.1, Or.inl hq.2.2⟩
  let c : Space := !₂[0, 0, -1]
  have hc : c ∈ lowerBox := ⟨by simp [c], by simp [c], by simp [c]⟩
  let H₀ : C(I × A, standardHandlebody g) := ⟨fun p => ⟨K p, hmem p⟩, hcont.subtype_mk _⟩
  let end₀ : C(A, standardHandlebody g) := H₀.comp ⟨fun x => (1, x), by fun_prop⟩
  have hh : ContinuousMap.Homotopic
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, standardHandlebody g)) end₀ := by
    refine ⟨⟨H₀, fun x => Subtype.ext ?_, fun x => rfl⟩⟩
    show K (0, x) = (x.1 : Space)
    rcases le_or_gt (handlebodyHeight x.1) 0 with h | h
    · exact hflat (0, x) h
    · obtain ⟨-, i, hi⟩ := x.1.2.2.2.resolve_left fun e => absurd e.2 (not_le.2 h)
      rw [hsheet (0, x) i ⟨h.le, hi⟩, Icc.coe_zero, h0, foldPoint_self hi]
  refine integralH1.map_eq_zero_of_homotopic_const (y := ⟨c, hsub c hc⟩) (hh.trans ?_)
  have hl : ∀ p : I × A, (1 - (p.1 : ℝ)) • K (1, p.2) + (p.1 : ℝ) • c ∈ lowerBox := fun p =>
    convex_lowerBox (hbox p.2) hc (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  exact ⟨⟨⟨fun p => ⟨_, hsub _ (hl p)⟩, by fun_prop⟩, fun x => Subtype.ext (by simp; rfl),
    fun x => Subtype.ext (by simp)⟩⟩

/-- The first homology of the handlebody embeds in a free module of rank `g`. -/
theorem exists_injective_handlebodyHomology (g : ℕ) :
    ∃ ι : firstHomology (standardHandlebody g) →ₗ[ℤ] (Fin g → ℤ), Function.Injective ι := by
  classical
  let M := ModuleCat.of ℤ (ULift.{0} ℤ)
  let U : Set (standardHandlebody g) := {x | handlebodyHeight x < 1 / 12}
  let W : Set (standardHandlebody g) := {x | 0 < handlebodyHeight x}
  have hzc : Continuous (handlebodyHeight (g := g)) := by fun_prop
  have hsq : IsCoverSquare (U ∩ W) U W univ :=
    ⟨isOpen_lt hzc continuous_const, isOpen_lt continuous_const hzc, rfl,
      eq_univ_of_forall fun x => (lt_or_ge (handlebodyHeight x) (1 / 12)).imp id fun h =>
        lt_of_lt_of_le (by norm_num) h⟩
  have hU := map_val_eq_zero_of_fold U
    (fun i p => (handleCoord g i p.2, (1 - p.1) * p.2 2))
    (fun i => ((continuous_handleCoord i).comp continuous_snd).prodMk (by fun_prop))
    (fun i s x hx h0 hi => ⟨fun e => handleCoord_ne_zero hi h0 hx (congrArg Prod.fst e),
      mul_nonneg (by linarith [s.2.2]) h0⟩)
    (fun i s x _ h0 _ => by simp [show (x : Space) 2 = 0 from h0]) (fun i q => by simp)
    (fun i q => by simp)
  have hW := map_val_eq_zero_of_fold W
    (fun i p => ((1 - p.1) * handleCoord g i p.2 + p.1, (1 - p.1) * p.2 2))
    (fun i => (((continuous_const.sub continuous_fst).mul ((continuous_handleCoord i).comp
      continuous_snd)).add continuous_fst).prodMk (by fun_prop))
    (fun i s x hx h0 _ => ⟨fun e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero] at e1 e2
      rcases e2 with e2 | e2
      · rw [e2, zero_mul, zero_add] at e1
        linarith [show (s : ℝ) = 0 from e1]
      · exact hx.ne' e2, mul_nonneg (by linarith [s.2.2]) h0⟩)
    (fun i s x hx h0 _ => absurd h0 hx.ne') (fun i q => by simp) (fun i q => by simp)
  -- the labels of the stubs and of the handles
  have hidx : ∀ x : ↥W, ∃ i, coreDistSq g i (x.1 : Space) ≤ (1 / 12) ^ 2 := fun x =>
    (x.1.2.2.2.resolve_left fun h => absurd h.2 (not_le.2 x.2)).2
  choose idx hidx using hidx
  have hlc : IsLocallyConstant idx := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_
    filter_upwards [(isOpen_biInter_finset (s := Finset.univ.erase (idx x)) fun j _ =>
      isOpen_lt continuous_const ((continuous_coreDistSq j).comp
        (continuous_subtype_val.comp continuous_subtype_val))).mem_nhds (x := x)
      (mem_iInter₂.2 fun j hj => not_le.1 fun h => (Finset.mem_erase.1 hj).1
        (handle_unique h (hidx x)))] with y hy
    by_contra hne
    exact absurd (hidx y) (not_le.2 (mem_iInter₂.1 hy (idx y) (by simpa using hne)))
  let inW : C(↥(U ∩ W), ↥W) := restrictPair (ContinuousMap.id _) hsq.subset_right
  let stub : ↥(U ∩ W) → Fin g × Bool := fun x =>
    (idx (inW x), decide (0 < handleCoord g (idx (inW x)) (x.1 : Space)))
  have hstub : IsLocallyConstant stub := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_
    have hX : handleCoord g (idx (inW x)) (x.1 : Space) ≠ 0 :=
      handleCoord_ne_zero (hidx (inW x)) (le_of_lt (show 0 < _ from x.2.2)) x.2.1
    have hc : Continuous fun y : ↥(U ∩ W) => handleCoord g (idx (inW x)) (y.1 : Space) :=
      (continuous_handleCoord _).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hsign : ∀ᶠ y in 𝓝 x, decide (0 < handleCoord g (idx (inW x)) (y.1 : Space)) =
        decide (0 < handleCoord g (idx (inW x)) (x.1 : Space)) := by
      rcases hX.lt_or_gt with h | h
      · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
        simp [not_lt.2 (le_of_lt (show _ < (0:ℝ) from hy)), not_lt.2 h.le]
      · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
        simp [show (0:ℝ) < _ from hy, h]
    filter_upwards [(inW.continuous.tendsto x).eventually
      ((IsLocallyConstant.iff_eventually_eq _).1 hlc (inW x)), hsign] with y hy hs
    simp only [stub, hy, hs]
  have hconn : ∀ x y, stub x = stub y → Joined x y := by
    intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    set i := idx (inW x)
    let sgn : ℝ := if 0 < handleCoord g i (x.1 : Space) then 1 else -1
    let rad : ↥(U ∩ W) → ℝ := fun z => √(handleCoord g i (z.1 : Space) ^ 2 + (z.1 : Space) 2 ^ 2)
    have key : ∀ z : ↥(U ∩ W), idx (inW z) = i →
        decide (0 < handleCoord g i (z.1 : Space)) = decide (0 < handleCoord g i (x.1 : Space)) →
        (rad z - 1 / 4) ^ 2 + (z.1 : Space) 1 ^ 2 ≤ (1 / 12) ^ 2 ∧ 0 ≤ rad z ∧
          0 < (z.1 : Space) 2 ∧ (z.1 : Space) 2 < 1 / 12 ∧
          handlePoint i (sgn * √(rad z ^ 2 - (z.1 : Space) 2 ^ 2)) ((z.1 : Space) 1)
            ((z.1 : Space) 2) = z.1 := by
      intro z hzi hzs
      refine ⟨by simp only [rad]; rw [← hzi]; exact hidx (inW z), Real.sqrt_nonneg _, z.2.2, z.2.1, ?_⟩
      have e : sgn * √(rad z ^ 2 - (z.1 : Space) 2 ^ 2) = handleCoord g i (z.1 : Space) := by
        rw [Real.sq_sqrt (by positivity), add_sub_cancel_right, Real.sqrt_sq_eq_abs]
        simp only [sgn]
        by_cases hx : 0 < handleCoord g i (x.1 : Space)
        · rw [if_pos hx, one_mul, abs_of_pos (by simpa [hx] using hzs)]
        · rw [if_neg hx, neg_one_mul, abs_of_nonpos (by simpa [hx] using hzs), neg_neg]
      rw [e, handlePoint_handleCoord]
    obtain ⟨x1, x2, x3, x4, x5⟩ := key x rfl rfl
    obtain ⟨y1, y2, y3, y4, y5⟩ := key y h₁.symm (by rw [← h₁] at h₂; exact h₂.symm)
    let P : I → ℝ × ℝ × ℝ := fun s =>
      ((1 - (s : ℝ)) * rad x + s * rad y, (1 - (s : ℝ)) * (x.1 : Space) 1 + s * (y.1 : Space) 1,
        (1 - (s : ℝ)) * (x.1 : Space) 2 + s * (y.1 : Space) 2)
    have hP : ∀ s, ((P s).1 - 1 / 4) ^ 2 + (P s).2.1 ^ 2 ≤ (1 / 12) ^ 2 ∧ 0 ≤ (P s).1 ∧
        0 < (P s).2.2 ∧ (P s).2.2 < 1 / 12 := fun s => by
      have a := s.2.1
      have b := s.2.2
      refine ⟨?_, by simp only [P]; nlinarith, ?_, ?_⟩
      · simp only [P]
        nlinarith [mul_nonneg (mul_nonneg a (sub_nonneg.2 b)) (sq_nonneg (rad x - rad y)),
          mul_nonneg (mul_nonneg a (sub_nonneg.2 b))
            (sq_nonneg ((x.1 : Space) 1 - (y.1 : Space) 1))]
      · rcases b.lt_or_eq with b | b
        · simp only [P]; nlinarith
        · simp only [P, b]; linarith
      · rcases b.lt_or_eq with b | b
        · simp only [P]; nlinarith
        · simp only [P, b]; linarith
    let Q : I → Space := fun s =>
      handlePoint i (sgn * √((P s).1 ^ 2 - (P s).2.2 ^ 2)) (P s).2.1 (P s).2.2
    have hQd : ∀ s, coreDistSq g i (Q s) ≤ (1 / 12) ^ 2 := fun s => by
      obtain ⟨a, b, c, d⟩ := hP s
      have h6 := abs_le_of_sq_le_sq' (a := (P s).1 - 1 / 4) (b := 1 / 12)
        (by nlinarith [sq_nonneg (P s).2.1]) (by norm_num)
      rw [coreDistSq, handleCoord_handlePoint, sub_self, add_zero]
      show (√((sgn * √((P s).1 ^ 2 - (P s).2.2 ^ 2)) ^ 2 + (P s).2.2 ^ 2) - 1 / 4) ^ 2 +
        (P s).2.1 ^ 2 ≤ _
      rw [mul_pow, show sgn ^ 2 = 1 by simp only [sgn]; split_ifs <;> norm_num, one_mul,
        Real.sq_sqrt (by nlinarith [h6.1]), sub_add_cancel, Real.sqrt_sq b]
      exact a
    have hQV : ∀ s, Q s ∈ standardHandlebody g := fun s => by
      have hX := abs_handleCoord_le_of_coreDistSq_le (hQd s)
      simp only [Q, handleCoord_handlePoint, sub_self, add_zero] at hX
      exact ⟨abs_handlePoint_zero_le i (hX.trans (by norm_num)) _ _,
        show |(P s).2.1| ≤ 1 from (bounds_of_coreDistSq_le (hQd s)).2.2.trans (by norm_num),
        Or.inr ⟨(hP s).2.2.1.le, i, hQd s⟩⟩
    exact ⟨{
      toFun := fun s => ⟨⟨Q s, hQV s⟩, (hP s).2.2.2, (hP s).2.2.1⟩
      continuous_toFun := by unfold Q P handlePoint; fun_prop
      source' := Subtype.ext (Subtype.ext (by
        show Q 0 = _
        simp only [Q, P, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        exact x5))
      target' := Subtype.ext (Subtype.ext (by
        show Q 1 = _
        simp only [Q, P, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
        exact y5)) }⟩
  let ψ : ZerothHomotopy ↥(U ∩ W) → Fin g × Bool := Quotient.lift stub fun a b h =>
    h.elim fun γ => by
      simpa using (hstub.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 0 1
  have hψ : Function.Injective ψ := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound (hconn a b h)
  let φ : ZerothHomotopy ↥W → Fin g := Quotient.lift idx fun a b h => h.elim fun γ => by
    simpa using (hlc.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 0 1
  let coord : subspaceHomology M (U ∩ W) 0 →ₗ[ℤ] (Fin g → ℤ) :=
    LinearMap.pi fun i => ULift.moduleEquiv.toLinearMap ∘ₗ (Finsupp.lapply (i, true) ∘ₗ
      (Finsupp.lmapDomain M ℤ ψ ∘ₗ (singularHomologyZeroLinearEquiv M ↥(U ∩ W)).toLinearMap))
  refine ⟨coord ∘ₗ hsq.bd M 0 ∘ₗ (univHomologyEquiv M 1).symm.toLinearMap,
    LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)⟩
  obtain ⟨x, rfl⟩ := (univHomologyEquiv M 1).surjective x
  have hx' : coord (hsq.bd M 0 x) = 0 := by
    rw [← (univHomologyEquiv M 1).symm_apply_apply x]
    exact hx
  set z := hsq.bd M 0 x with hz
  -- the two stubs of a handle have opposite coefficients
  let n := Finsupp.mapDomain ψ (singularHomologyZeroLinearEquiv M ↥(U ∩ W) z)
  have hsum : Finsupp.mapDomain Prod.fst n = 0 := by
    rw [← Finsupp.mapDomain_comp, ← mapDomain_singularHomologyZeroLinearEquiv_map M inW φ
      (Prod.fst ∘ ψ) (fun _ => rfl) z]
    erw [hsq.incl_right_bd M 0 x]
    simp
  have hn : n = 0 := by
    have ht : ∀ i, n (i, true) = 0 := fun i =>
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).injective ((congrFun hx' i).trans (map_zero _).symm)
    ext ⟨i, sgn⟩
    cases sgn with
    | true => exact congrArg ULift.down (ht i)
    | false =>
      have h' := DFunLike.congr_fun hsum i
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp),
        Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        Fintype.sum_bool] at h'
      simpa [ht i] using congrArg ULift.down h'
  have hz0 : z = 0 :=
    (singularHomologyZeroLinearEquiv M ↥(U ∩ W)).map_eq_zero_iff.1
      (Finsupp.mapDomain_injective hψ (hn.trans Finsupp.mapDomain_zero.symm))
  obtain ⟨v, w, hvw⟩ := (hsq.bd_eq_zero_iff M 0 x).1 hz0
  rw [← hvw, map_sub, univHomologyEquiv_incl, univHomologyEquiv_incl]
  exact sub_eq_zero.2 ((LinearMap.congr_fun hU v).trans (LinearMap.congr_fun hW w).symm)

namespace Windings

/-- **The Lagrangian is the kernel of the windings along the handles.** -/
theorem mem_surfaceLagrangian_iff {x : firstHomology (standardSurface g)} :
    x ∈ surfaceLagrangian g ↔ ∀ i, winding (alongMap i) x = 0 := by
  refine ⟨fun hx i => winding_alongMap_eq_zero i hx, fun hx => ?_⟩
  choose G hG using fun i : Fin g => exists_extension_alongMap i
  obtain ⟨ι, hι⟩ := exists_injective_handlebodyHomology g
  let w : firstHomology (standardHandlebody g) →ₗ[ℤ] (Fin g → ℤ) := LinearMap.pi fun i =>
    (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toLinearMap ∘ₗ
      firstHomologyMap (G i)
  have hw : ∀ (c : firstHomology (standardSurface g)) i,
      w (firstHomologyMap (handlebodyInclusion g) c) i = winding (alongMap i) c := fun c i => by
    have e : firstHomologyMap (alongMap i) c =
        firstHomologyMap (G i) (firstHomologyMap (handlebodyInclusion g) c) :=
      hG i ▸ congrArg (fun m => m.hom c) ((singularHomologyB ℤ 1).map_comp
        (TopCat.ofHom (handlebodyInclusion g)) (TopCat.ofHom (G i)))
    show _ = (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
      (firstHomologyMap (alongMap i) c)
    rw [e]
    rfl
  have hsurj : Function.Surjective w := fun n =>
    ⟨firstHomologyMap (handlebodyInclusion g) (-∑ j, n j • parallelClass j), funext fun i => by
      rw [hw]
      simp [along_parallelClass]⟩
  refine OrzechProperty.injective_of_surjective_of_injective ι w hι hsurj ?_
  exact (funext fun i => (hw x i).trans (hx i)).trans (map_zero w).symm

/-- **With the parallels the Lagrangian spans the first homology of the surface.** -/
theorem add_sum_parallelClass_mem (x : firstHomology (standardSurface g)) :
    x + ∑ i, winding (alongMap i) x • parallelClass i ∈ surfaceLagrangian g :=
  mem_surfaceLagrangian_iff.2 fun i => by simp [along_parallelClass]

end Windings

end FiniteTypeFoundations

end

import Canon.BraidRep.Homological.PlatDisc
import Canon.Lemmas.Braid.Homological.Conf.RaySlots
import Canon.Lemmas.Braid.Homological.Conf.Transfer

/-!
# From the punctures of a plat disc to the standard punctures

The homeomorphism that rescales the chords of the disc carries the punctures of a plat disc to the
standard ones.  Its lift to the covers is normalised at the boundary configuration by the branches
`lowerLog`; it commutes with the covering transformations and exchanges the lifts of the
homeomorphisms and of their transports.

## Main definitions and results

* `Braid.PlatDisc.toStandardTuple`, `Braid.PlatDisc.standardBase`: the image of the boundary points
  and the point above it with the logarithms `lowerLog`.
* `Braid.PlatDisc.toStandardCover`: the homeomorphism of the covers.
* `Braid.PlatDisc.exists_toStandardCover_eq_deck`: it is a translate of the lift along the straight
  family; `Braid.PlatDisc.log_toStandardCover`: its logarithms.
* `Braid.PlatDisc.toStandardCover_lift`: it exchanges the lifts.
-/

open Set Metric Function UnorderedConfigurationSpace

open scoped Real

namespace Braid

open LKCover

namespace Config

variable {P Q : Finset (ball (0 : ℂ) 1)} {n : ℕ}
  {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
  {hφ : ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P}
  {E : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := Q) (n := n))}

include hφ in
/-- Along the straight family of a map that keeps the vertical order, each logarithm less the sum
of `lowerLog` over its differences is preserved. -/
theorem log_transfer_lineFamily (hord : KeepsVerticalOrder φ)
    (hl : ∀ x, LogCover.log (E x) 0 = LogCover.log x 0 +
        Complex.logChange (fun s => movedProd (lineFamily φ s) (LogCover.proj x)) ∧
      LogCover.log (E x) 1 = LogCover.log x 1 +
        Complex.logChange (fun s => movedSep (lineFamily φ s) (LogCover.proj x)))
    {x : LogCover.Total (funs (P := P) (n := n))} {w : Tuples P n}
    (hw : LogCover.proj x = mk w) :
    LogCover.log (E x) 0 - ∑ i, ∑ q ∈ Q, lowerLog ((φ (w.1 i).1 : ℂ) - q) =
        LogCover.log x 0 - ∑ i, ∑ p ∈ P, lowerLog (point w i - p) ∧
      LogCover.log (E x) 1 - ∑ i, ∑ j ∈ Finset.Ioi i, lowerSep (φ (w.1 i).1) (φ (w.1 j).1) =
        LogCover.log x 1 - ∑ i, ∑ j ∈ Finset.Ioi i, lowerSep (point w i) (point w j) := by
  obtain ⟨e0, e1⟩ := hl x
  rw [hw, logChange_movedProd continuous_lineFamily (injective_lineFamily hord) w] at e0
  rw [hw, logChange_movedSep continuous_lineFamily (injective_lineFamily hord) w,
    Finset.mul_sum] at e1
  constructor
  · have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      sum_lowerLog_add_logChange_lineFamily (hφ := hφ) hord (w.1 i)
    rw [Finset.sum_add_distrib] at h
    simp only [point] at h ⊢
    linear_combination e0 + h
  · have h : ∀ i, ∀ j ∈ Finset.Ioi i, lowerSep (point w i) (point w j) +
        2 * Complex.logChange (fun s => lineFamily φ s (w.1 i).1 - lineFamily φ s (w.1 j).1) =
        lowerSep (φ (w.1 i).1) (φ (w.1 j).1) := fun i j hj => by
      have hne : (w.1 i).1 ≠ (w.1 j).1 := fun e =>
        (Finset.mem_Ioi.1 hj).ne (w.2 (Subtype.ext e))
      rw [lowerSep, lowerSep, ← logChange_lineFamily_comm hord hne, ← mul_add,
        show point w j - point w i = ((w.1 j).1 : ℂ) - (w.1 i).1 from rfl,
        lowerLog_add_logChange_lineFamily hord hne.symm]
    have h' := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      Finset.sum_congr (s₁ := Finset.Ioi i) rfl (h i)
    simp only [Finset.sum_add_distrib] at h'
    simp only [Finset.mul_sum] at e1
    linear_combination e1 + h'

end Config

namespace PlatDisc

variable {n : ℕ} (D : PlatDisc n)

/-- The rescaling of chords keeps the vertical order. -/
theorem keepsVerticalOrder_toStandard : Config.KeepsVerticalOrder D.toStandard :=
  Config.keepsVerticalOrder_chordHomeomorph _ _ _ _

/-- The images of the boundary points among the standard punctures. -/
noncomputable def toStandardTuple : Config.Tuples (standardPunctures (2 * n)) n :=
  ⟨Config.pointHomeo D.toStandard_mem_iff ∘ D.baseTuple.1,
    (Config.pointHomeo D.toStandard_mem_iff).injective.comp D.baseTuple.2⟩

/-- The point above the images of the boundary points with the logarithms `lowerLog` of all
differences. -/
noncomputable def standardBase :
    LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)) :=
  ⟨(UnorderedConfigurationSpace.mk D.toStandardTuple,
      ![∑ i, Config.rayLog (2 * n) (Config.point D.toStandardTuple i),
        ∑ i, ∑ j ∈ Finset.Ioi i,
          Config.lowerSep (Config.point D.toStandardTuple i) (Config.point D.toStandardTuple j)]),
    fun k => by
      fin_cases k
      · show Complex.exp (∑ i, Config.rayLog (2 * n) (Config.point D.toStandardTuple i)) =
          Config.punctureProd (UnorderedConfigurationSpace.mk D.toStandardTuple)
        rw [Complex.exp_sum, Config.punctureProd_mk]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Config.rayLog, Complex.exp_sum]
        exact Finset.prod_congr rfl fun p hp => exp_lowerLog (sub_ne_zero.2 fun e =>
          (D.toStandardTuple.1 i).2 ⟨p, hp, e.symm⟩)
      · show Complex.exp (∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep
            (Config.point D.toStandardTuple i) (Config.point D.toStandardTuple j)) =
          Config.sepSq (UnorderedConfigurationSpace.mk D.toStandardTuple)
        rw [Complex.exp_sum, Config.sepSq_mk]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Complex.exp_sum]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Config.lowerSep, two_mul, Complex.exp_add, exp_lowerLog (sub_ne_zero.2 fun e =>
          (Finset.mem_Ioi.1 hj).ne' (Config.point_injective _ e))]
        ring⟩

variable (c : D.BaseLift)

/-- The base point lies above the image of the boundary configuration. -/
theorem proj_standardBase : LogCover.proj D.standardBase =
    Config.spaceHomeo D.toStandard_mem_iff n (LogCover.proj c.1) := by
  rw [c.2]
  rfl

/-- **The homeomorphism of the covers over the rescaling of chords** that carries the chosen point
to `standardBase`. -/
noncomputable def toStandardCover :
    D.Cover ≃ₜ LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)) :=
  (Config.exists_transfer_eq D.toStandard_mem_iff Config.continuous_lineFamily
    (Config.injective_lineFamily D.keepsVerticalOrder_toStandard) Config.lineFamily_zero
    Config.lineFamily_one (D.proj_standardBase c)).choose

/-- It lies above the rescaling of chords. -/
theorem proj_toStandardCover (x : D.Cover) :
    LogCover.proj (D.toStandardCover c x) =
      Config.spaceHomeo D.toStandard_mem_iff n (LogCover.proj x) :=
  (Config.exists_transfer_eq D.toStandard_mem_iff Config.continuous_lineFamily
    (Config.injective_lineFamily D.keepsVerticalOrder_toStandard) Config.lineFamily_zero
    Config.lineFamily_one (D.proj_standardBase c)).choose_spec.1 x

/-- It commutes with the covering transformations. -/
theorem toStandardCover_deck (a : Fin 2 → ℤ) (x : D.Cover) :
    D.toStandardCover c (LogCover.deck a x) = LogCover.deck a (D.toStandardCover c x) :=
  (Config.exists_transfer_eq D.toStandard_mem_iff Config.continuous_lineFamily
    (Config.injective_lineFamily D.keepsVerticalOrder_toStandard) Config.lineFamily_zero
    Config.lineFamily_one (D.proj_standardBase c)).choose_spec.2.1 a x

/-- It carries the chosen point to the base point. -/
@[simp]
theorem toStandardCover_base : D.toStandardCover c c.1 = D.standardBase :=
  (Config.exists_transfer_eq D.toStandard_mem_iff Config.continuous_lineFamily
    (Config.injective_lineFamily D.keepsVerticalOrder_toStandard) Config.lineFamily_zero
    Config.lineFamily_one (D.proj_standardBase c)).choose_spec.2.2.1

/-- It is a translate of the lift along the straight family. -/
theorem exists_toStandardCover_eq_deck :
    ∃ (E : D.Cover ≃ₜ LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)))
      (a : Fin 2 → ℤ),
      (∀ x, LogCover.proj (E x) = Config.spaceHomeo D.toStandard_mem_iff n (LogCover.proj x)) ∧
      (∀ b x, E (LogCover.deck b x) = LogCover.deck b (E x)) ∧
      (∀ x, LogCover.log (E x) 0 = LogCover.log x 0 +
          Complex.logChange
            (fun s => Config.movedProd (Config.lineFamily D.toStandard s) (LogCover.proj x)) ∧
        LogCover.log (E x) 1 = LogCover.log x 1 +
          Complex.logChange
            (fun s => Config.movedSep (Config.lineFamily D.toStandard s) (LogCover.proj x))) ∧
      ∀ x, D.toStandardCover c x = LogCover.deck a (E x) := by
  obtain ⟨E, hp, hd, hl⟩ := Config.exists_transfer D.toStandard_mem_iff n
    Config.continuous_lineFamily (Config.injective_lineFamily D.keepsVerticalOrder_toStandard)
    Config.lineFamily_zero Config.lineFamily_one
  obtain ⟨a, ha⟩ := Config.transfer_eq_deck (hφ := D.toStandard_mem_iff) E hp hd
    (D.toStandardCover c).continuous (D.proj_toStandardCover c) (D.toStandardCover_deck c) c.1
  exact ⟨E, a, hp, hd, hl, ha⟩

/-- **The logarithms of the image of a point** above the configuration of a tuple. -/
theorem log_toStandardCover {x : D.Cover} {w : Config.Tuples D.marked n}
    (hw : LogCover.proj x = UnorderedConfigurationSpace.mk w) :
    LogCover.log (D.toStandardCover c x) 0 = LogCover.log x 0 - LogCover.log c.1 0 +
          (∑ i, ∑ p ∈ D.marked, lowerLog (D.bdry i - p)) -
          (∑ i, ∑ p ∈ D.marked, lowerLog (Config.point w i - p)) +
          ∑ i, Config.rayLog (2 * n) (D.toStandard (w.1 i).1) ∧
      LogCover.log (D.toStandardCover c x) 1 = LogCover.log x 1 - LogCover.log c.1 1 +
          (∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.bdry i) (D.bdry j)) -
          (∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (Config.point w i) (Config.point w j)) +
          ∑ i, ∑ j ∈ Finset.Ioi i,
            Config.lowerSep (D.toStandard (w.1 i).1) (D.toStandard (w.1 j).1) := by
  obtain ⟨E, a, -, -, hl, ha⟩ := D.exists_toStandardCover_eq_deck c
  obtain ⟨x0, x1⟩ := Config.log_transfer_lineFamily (hφ := D.toStandard_mem_iff)
    D.keepsVerticalOrder_toStandard hl hw
  obtain ⟨c0, c1⟩ := Config.log_transfer_lineFamily (hφ := D.toStandard_mem_iff)
    D.keepsVerticalOrder_toStandard hl c.2
  have b0 := congrArg (fun y => LogCover.log y 0) ((D.toStandardCover_base c).symm.trans (ha c.1))
  have b1 := congrArg (fun y => LogCover.log y 1) ((D.toStandardCover_base c).symm.trans (ha c.1))
  simp only [LogCover.log_deck] at b0 b1
  rw [ha x, LogCover.log_deck, LogCover.log_deck]
  change ∑ i, ∑ q ∈ standardPunctures (2 * n),
    lowerLog (Config.point D.toStandardTuple i - q) = _ at b0
  change ∑ i, ∑ j ∈ Finset.Ioi i,
    Config.lowerSep (Config.point D.toStandardTuple i) (Config.point D.toStandardTuple j) = _ at b1
  change LogCover.log (E c.1) 0 - ∑ i, ∑ q ∈ standardPunctures (2 * n),
    lowerLog (Config.point D.toStandardTuple i - q) =
      LogCover.log c.1 0 - ∑ i, ∑ p ∈ D.marked, lowerLog (D.bdry i - p) at c0
  change LogCover.log (E c.1) 1 - ∑ i, ∑ j ∈ Finset.Ioi i,
    Config.lowerSep (Config.point D.toStandardTuple i) (Config.point D.toStandardTuple j) =
      LogCover.log c.1 1 - ∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.bdry i) (D.bdry j) at c1
  simp only [Config.rayLog]
  constructor
  · linear_combination x0 - c0 - b0
  · linear_combination x1 - c1 - b1

/-- **The lifts are exchanged**: the lift of the transport of `h` fixing the chosen point goes to
the lift of `h` fixing the base point. -/
theorem toStandardCover_lift (h : discHomeoGroup (standardPunctures (2 * n)))
    {F : LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)) →
      LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n))}
    (hF : Continuous F) (hFp : ∀ y, LogCover.proj (F y) = Config.mapFun h (LogCover.proj y))
    (hFd : ∀ a y, F (LogCover.deck a y) = LogCover.deck a (F y))
    (hFb : F D.standardBase = D.standardBase) (x : D.Cover) :
    D.toStandardCover c (D.lift c (D.transport h) x) = F (D.toStandardCover c x) := by
  obtain ⟨hG, hGp, hGd, hGx⟩ := D.isLift_liftFun c (D.transport h)
  exact Config.transfer_lift (hφ := D.toStandard_mem_iff) (D.toStandardCover c)
    (D.proj_toStandardCover c) (D.toStandardCover_deck c) (h := D.transport h) (h' := h)
    (fun z => (D.toStandard.apply_symm_apply _).symm) hG hGp hGd hF hFp hFd hGx
    (by rw [D.toStandardCover_base]; exact hFb) x

end PlatDisc

end Braid

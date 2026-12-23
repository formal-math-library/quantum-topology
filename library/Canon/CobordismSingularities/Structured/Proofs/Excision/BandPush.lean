import Canon.CobordismSingularities.Proofs.Excision.BandPush
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushCollared

/-!
# Moving structured configurations with a band away from the wall

A move of the top radial which does not bring points nearer to the wall moves a family with
weights and recorded classes: the new weight is the old one, cut down to the height of the band
at the new radial, and the recorded class is stretched where the new radial is less than one.

## Main definitions

* `CobordismSingularities.Structured.Excision.pushTop r t o`: recorded classes, stretched and cut.
* `CobordismSingularities.Structured.Excision.pushBand x h`: the moved family with weights.

## Main results

* `CobordismSingularities.Structured.Excision.pullField_pushBand`: naturality.
* `CobordismSingularities.Structured.Excision.IsBand.pushBand`: the band is kept.
* `CobordismSingularities.Structured.Excision.IsBand.pushBand_eq_self`: no shift does nothing.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullField pullPoint)
open CobordismSingularities.Excision (coordPart RadialMove pushPoint)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- A recorded class stretched by `t` where the radial `r` is less than one, none elsewhere. -/
def pushTop (r t : ℝ) (o : Option (StratumValue X (Fin.last k).succ)) :
    Option (StratumValue X (Fin.last k).succ) :=
  if |r| < 1 then o.map (pushStratum t) else none

variable (x : StructuredFamily (fieldStructure (bandType X)) m K a)
  (h : RadialMove (TopologicalSimplex a.len))

/-- A family with weights and classes moved in the top radial. -/
def pushBand : StructuredFamily (fieldStructure (bandType X)) m K a :=
  ⟨(pushField (forgetBand x) h).family, ({
    value := fun p ↦
      let q := (fits_move (forgetBand x) h).oldPoint p
      (value (pushField (forgetBand x) h) p,
        (min (value x q).2.1 (max (1 - |p.1.1.1 (n + 2)|) 0),
          ⟨pushTop (p.1.1.1 (n + 2)) (h.speed q.1.2 (q.1.1.1 (n + 2))) (value x q).2.2.get⟩))
    continuous_value := by
      let o : (pushField (forgetBand x) h).family.total → x.family.total :=
        fun p ↦ (fits_move (forgetBand x) h).oldPoint p
      have ho : Continuous o :=
        ((h.move (pushCoord (forgetBand x))).homeo.symm.continuous.comp
          continuous_subtype_val).subtype_mk _
      refine ((pushField (forgetBand x) h).str : TangentField (configType X) _).continuous_value
        |>.prodMk (Continuous.prodMk ?_ continuous_top)
      have hv :=
        (((x.str : TangentField (bandType X) x.family.total).continuous_value.comp ho).snd).fst
      have hr : Continuous fun p : (pushField (forgetBand x) h).family.total ↦
          p.1.1.1 (n + 2) :=
        (continuous_apply (n + 2)).comp
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
      exact hv.min ((continuous_const.sub hr.abs).max continuous_const)
    isAdmissible := fun _ ↦ ⟨trivial, trivial⟩ } :
    TangentField (bandType X) (pushField (forgetBand x) h).family.total)⟩

/-- The parts are the moved parts. -/
theorem part_pushBand (β : Fin m) :
    (pushBand x h).family.part β = pushPoint h '' x.family.part β :=
  part_pushField (forgetBand x) h β

/-- The points are the moved points. -/
theorem total_pushBand : (pushBand x h).family.total = pushPoint h '' x.family.total :=
  total_pushField (forgetBand x) h

/-- The value at a moved point. -/
theorem value_pushBand (p : x.family.total) (hp : pushPoint h p.1 ∈ (pushBand x h).family.total) :
    value (pushBand x h) ⟨pushPoint h p.1, hp⟩ =
      (pushValue (h.speed p.1.2 (p.1.1.1 (n + 2))) (value x p).1,
        (min (value x p).2.1 (max (1 - |h.toFun p.1.2 (p.1.1.1 (n + 2))|) 0),
          ⟨pushTop (h.toFun p.1.2 (p.1.1.1 (n + 2))) (h.speed p.1.2 (p.1.1.1 (n + 2)))
            (value x p).2.2.get⟩)) := by
  have e := value_pushField (forgetBand x) h p hp
  have hq : (fits_move (forgetBand x) h).oldPoint ⟨pushPoint h p.1, hp⟩ = p :=
    Subtype.ext ((h.move (pushCoord (forgetBand x))).homeo.symm_apply_eq.2
      (apply_move_pushCoord (forgetBand x) h p.1).symm)
  refine Prod.ext e ?_
  have hr : (pushPoint h p.1).1.1 (n + 2) = h.toFun p.1.2 (p.1.1.1 (n + 2)) :=
    Function.update_self _ _ _
  refine (congrArg (fun q : x.family.total ↦ ((min (value x q).2.1
      (max (1 - |(pushPoint h p.1).1.1 (n + 2)|) 0),
      ⟨pushTop ((pushPoint h p.1).1.1 (n + 2)) (h.speed q.1.2 (q.1.1.1 (n + 2)))
        (value x q).2.2.get⟩) : ℝ × TopDatum X)) hq).trans ?_
  exact congrArg (fun r : ℝ ↦ ((min (value x p).2.1 (max (1 - |r|) 0),
    ⟨pushTop r (h.speed p.1.2 (p.1.1.1 (n + 2))) (value x p).2.2.get⟩) : ℝ × TopDatum X)) hr

/-- **Moves commute with pullbacks.** -/
theorem pullField_pushBand (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    pullField u (pushBand x h) = pushBand (pullField u x) (h.pull u) := by
  have hc := pullField_pushField (forgetBand x) h u
  refine StructuredFamily.eq_of_value_eq (congrArg Sigma.fst hc :) fun p hp hp' ↦ ?_
  obtain ⟨q, hq, rfl⟩ := (total_pushBand (pullField u x) (h.pull u)).subset hp'
  exact ((value_pushBand x h (pullPoint u x.1 ⟨q, hq⟩)
    (pullPoint u (pushBand x h).1 ⟨_, hp⟩).2).trans
    (value_pushBand (pullField u x) (h.pull u) ⟨q, hq⟩ hp').symm :)

variable {x h}

/-- **The band is kept.** A family with the fixed band has it after a move which does not bring
points nearer to the wall. -/
theorem IsBand.pushBand (hx : IsBand x) (hh : ∀ s r, 0 ≤ r → r ≤ h.toFun s r) :
    IsBand (Excision.pushBand x h) := by
  refine ⟨hx.collared.push h (fun _ hq ↦ hq) (fun β ↦ part_pushBand x h β)
    (fun p hp ↦ value_pushField (forgetBand x) h p hp)
    (fun s r hr hr' ↦ (hh s r hr).trans hr') (fun s r hr hr' ↦ (hh s r hr).trans_lt hr')
    (Iio_mem_nhds one_pos) (fun p hp hE ↦ ?_) (fun p hp hE ↦ ?_), ?_⟩
  · refine (congrArg (fun v : (bandType X).Value ↦ v.2.2.get) (value_pushBand x h p hp)).trans ?_
    exact if_pos (lt_of_eq_of_lt (h.toFun_abs _ _).symm hE)
  · refine (congrArg (fun v : (bandType X).Value ↦ v.2.2.get) (value_pushBand x h p hp)).trans ?_
    exact if_neg fun hlt ↦ hE (lt_of_eq_of_lt (h.toFun_abs _ _) hlt)
  · rintro ⟨p', hp'⟩
    obtain ⟨q, hq, rfl⟩ := (total_pushBand x h).subset hp'
    rw [value_pushBand x h ⟨q, hq⟩ hp']
    have hq' : coordPart n (pushPoint h q).1.1 0 = h.toFun q.2 (q.1.1 (n + 2)) :=
      Function.update_self _ _ _
    rw [hq', hx.weight ⟨q, hq⟩]
    have hle : |q.1.1 (n + 2)| ≤ |h.toFun q.2 (q.1.1 (n + 2))| :=
      (hh q.2 _ (abs_nonneg _)).trans_eq (h.toFun_abs _ _)
    by_cases hc : codim (value x ⟨q, hq⟩).1 ≤ k
    · rw [if_pos hc, if_pos (by exact hc)]
      refine min_eq_right (max_le_max ?_ le_rfl)
      show 1 - |h.toFun q.2 (q.1.1 (n + 2))| ≤ 1 - |q.1.1 (n + 2)|
      linarith
    · rw [if_neg hc, if_neg (by exact hc)]
      exact min_eq_left (le_max_right _ _)

/-- Without a shift a family with the fixed band is unchanged. -/
theorem IsBand.pushBand_eq_self (hx : IsBand x) (h₀ : ∀ q, h.shift q = 0) :
    Excision.pushBand x h = x := by
  have hf := pushField_eq_self (forgetBand x) h h₀
  refine StructuredFamily.eq_of_value_eq (congrArg Sigma.fst hf :) fun p hp hp' ↦ ?_
  have hfix : pushPoint h p = p := by simp [pushPoint, RadialMove.toFun, h₀]
  have hp'' : pushPoint h p ∈ (Excision.pushBand x h).family.total := hfix.symm ▸ hp
  refine Eq.trans ((congrArg (value (Excision.pushBand x h))
    (Subtype.ext hfix.symm : (⟨p, hp⟩ : (Excision.pushBand x h).family.total) = ⟨_, hp''⟩)).trans
    (value_pushBand x h ⟨p, hp'⟩ hp'')) ?_
  have hspeed : h.speed p.2 (p.1.1 (n + 2)) = 1 :=
    h.speed_eq_one_of_fixed _ (δ := |p.1.1 (n + 2)| + 1) (fun r _ ↦ h₀ _) (lt_add_one _)
  have hg : h.toFun p.2 (p.1.1 (n + 2)) = p.1.1 (n + 2) := by simp [RadialMove.toFun, h₀]
  rw [hspeed]
  refine Prod.ext (pushValue_one _) (Prod.ext ?_ ?_)
  · show min _ (max (1 - |h.toFun p.2 (p.1.1 (n + 2))|) 0) = _
    rw [hg, hx.weight ⟨p, hp'⟩]
    split_ifs
    · exact min_self _
    · exact min_eq_left (le_max_right _ _)
  · refine congrArg TopDatum.mk ?_
    rw [hg]
    unfold pushTop
    split_ifs with hr
    · cases (value x ⟨p, hp'⟩).2.2.get with
      | none => rfl
      | some q => exact congrArg some (pushStratum_one q)
    · exact (hx.collared.off ⟨p, hp'⟩ (Or.inr hr)).symm

end CobordismSingularities.Structured.Excision

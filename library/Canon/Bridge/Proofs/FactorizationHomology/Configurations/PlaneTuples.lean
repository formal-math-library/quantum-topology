/-
Motions of points of the plane up to full turns of neighbours.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.FullTurns

/-!
# Motions of points of the plane

Paths of tuples of distinct points of the plane are raised into the upper half plane, so a functor
on their fundamental groupoid that sends the full turns of neighbours to identities sees only the
ends of a path.

## Main results

* `FactorizationHomology.Bridge.map_eq_of_planeFullTurns`
-/

open CategoryTheory Set Topology
open Canon Canon.HalfPlaneTuple
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

/-- Tuples of distinct points of the plane. -/
abbrev PlaneTuple (r : ℕ) : Type :=
  {z : Fin r → ℂ // Function.Injective z}

variable {r : ℕ}

/-- The tuples of the upper half plane among those of the plane. -/
def planeInclusion (r : ℕ) : C(HalfPlaneTuple r, PlaneTuple r) :=
  ⟨fun z => ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- A tuple moved upwards by `s`. -/
def raise (z : PlaneTuple r) (s : ℝ) : PlaneTuple r :=
  ⟨fun i => z.1 i + s * Complex.I, fun _ _ e => z.2 (add_right_cancel e)⟩

theorem continuous_raise : Continuous fun x : PlaneTuple r × ℝ => raise x.1 x.2 :=
  (continuous_pi fun i => ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).subtype_mk _

/-- The path that moves a tuple upwards by `B`. -/
def raisePath (z : PlaneTuple r) (B : ℝ) : Path z (raise z B) where
  toFun t := raise z ((t : ℝ) * B)
  continuous_toFun := continuous_raise.comp
    (continuous_const.prodMk (continuous_subtype_val.mul continuous_const))
  source' := by simp [raise]
  target' := by simp

/-- A functor that sends the full turns of neighbours to identities does not tell apart paths
of tuples of the plane with the same ends. -/
theorem map_eq_of_planeFullTurns {C : Type*} [Category C]
    (F : FundamentalGroupoid (PlaneTuple r) ⥤ C)
    (hfull : ∀ (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1),
      (FundamentalGroupoid.map (planeInclusion r) ⋙ F).map (pathClass (halfTurn ν m m' hm)) ≫
        (FundamentalGroupoid.map (planeInclusion r) ⋙ F).map (pathClass
          ((halfTurn (ν * Equiv.swap m m') m m' hm).cast rfl (by simp [mul_assoc]))) =
        𝟙 ((FundamentalGroupoid.map (planeInclusion r) ⋙ F).obj ⟨standard ν⟩))
    {x y : FundamentalGroupoid (PlaneTuple r)} (f g : x ⟶ y) : F.map f = F.map g := by
  induction f using Quotient.inductionOn with | _ p => ?_
  induction g using Quotient.inductionOn with | _ q => ?_
  obtain ⟨P, hP⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_subtype_val.comp p.continuous).continuousOn
  obtain ⟨Q, hQ⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_subtype_val.comp q.continuous).continuousOn
  set B := max P Q + 1
  have hpos (w : Path x.as y.as) (hw : ∀ t, ‖(w t).1‖ ≤ max P Q) (t : I) (i : Fin r) :
      0 < ((raise (w t) B).1 i).im := by
    have h := abs_le.1 ((Complex.abs_im_le_norm _).trans
      ((norm_le_pi_norm (w t).1 i).trans (hw t)))
    simp [raise, B]
    linarith
  have hp := hpos p fun t => (hP t (mem_univ t)).trans (le_max_left _ _)
  have hq := hpos q fun t => (hQ t (mem_univ t)).trans (le_max_right _ _)
  let a : HalfPlaneTuple r := ⟨(raise x.as B).1, (raise x.as B).2, by simpa using hp 0⟩
  let b : HalfPlaneTuple r := ⟨(raise y.as B).1, (raise y.as B).2, by simpa using hp 1⟩
  let up (w : Path x.as y.as) (hw : ∀ t i, 0 < ((raise (w t) B).1 i).im) : Path a b :=
    { toFun := fun t => ⟨(raise (w t) B).1, (raise (w t) B).2, hw t⟩
      continuous_toFun := (continuous_subtype_val.comp
        (continuous_raise.comp (w.continuous.prodMk continuous_const))).subtype_mk _
      source' := Subtype.ext (by simp [a])
      target' := Subtype.ext (by simp [b]) }
  have key (w : Path x.as y.as) (hw : ∀ t i, 0 < ((raise (w t) B).1 i).im) :
      F.map (pathClass w) ≫ F.map (pathClass (raisePath y.as B)) =
        F.map (pathClass (raisePath x.as B)) ≫
          (FundamentalGroupoid.map (planeInclusion r) ⋙ F).map (pathClass (up w hw)) := by
    show F.map _ ≫ F.map _ = F.map _ ≫ F.map (pathClass ((up w hw).map (planeInclusion r).continuous))
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    refine congrArg F.map (pathClass_eq (trans_homotopic_trans_of_square
      ⟨fun z => raise (w z.1) ((z.2 : ℝ) * B), continuous_raise.comp
        ((w.continuous.comp continuous_fst).prodMk
          ((continuous_subtype_val.comp continuous_snd).mul continuous_const))⟩ _ _ _ _
      (fun t => by simp [raise]) (fun t => ?_) (fun s => ?_) fun s => ?_))
    · exact Subtype.ext (funext fun i => by simp [raise, up, planeInclusion]; rfl)
    · simp [raisePath]
      rfl
    · simp [raisePath]
      rfl
  have h := map_eq_of_fullTurns (FundamentalGroupoid.map (planeInclusion r) ⋙ F) hfull
    (pathClass (up p hp)) (pathClass (up q hq))
  have h' := key q hq
  rw [← h, ← key p hp] at h'
  exact (cancel_mono (F.map (pathClass (raisePath y.as B)))).1 h'.symm

end FactorizationHomology.Bridge

end

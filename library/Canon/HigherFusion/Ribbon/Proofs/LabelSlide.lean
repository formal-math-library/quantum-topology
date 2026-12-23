import Canon.TangleGeneral.Continuous.Proofs.Member

/-!
# Sliding labels along paths of points

A label is a point with a path of planes that ends at its plane.  Along a path from the point its
path of planes extends by the planes of the path, up to any time of it, without moving the start,
and at time zero it is the label itself.  So a homotopy of a piece of the space of labels slides
the labels of continuous families over the piece.

## Main definitions

* `HigherFusion.slideLabel z f hf d`: the label slid along a path up to a time.
* `HigherFusion.slideMember H d μ`: a member with labels slid along a homotopy.

## Main results

* `HigherFusion.continuous_slideLabel`, `HigherFusion.isTangFamily_slideMember`
-/

open Set TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

section Slide

variable {G X : Type} [TopologicalSpace G] [TopologicalSpace X] {π : C(X, G)}

/-- The path of planes followed, at the speed `1 + d`, by the planes of a path of points. -/
def slideValue (z : PathSpace π) (f : C(I, X)) (d t : I) : G :=
  if (t : ℝ) * (1 + d) ≤ 1 then z.1.2 (projIcc 0 1 zero_le_one ((t : ℝ) * (1 + d)))
  else π (f (projIcc 0 1 zero_le_one ((t : ℝ) * (1 + d) - 1)))

/-- The extended paths depend continuously on the label, the path, the time and the parameter. -/
theorem continuous_slideValue {Y : Type} [TopologicalSpace Y] {z : Y → PathSpace π}
    {f : Y → C(I, X)} {d : Y → I} {t : Y → I} (hz : Continuous z) (hf : Continuous f)
    (hd : Continuous d) (ht : Continuous t) (hfz : ∀ y, f y 0 = (z y).1.1) :
    Continuous fun y ↦ slideValue (z y) (f y) (d y) (t y) := by
  have hu : Continuous fun y ↦ (t y : ℝ) * (1 + (d y : ℝ)) :=
    (continuous_subtype_val.comp ht).mul
      (continuous_const.add (continuous_subtype_val.comp hd))
  refine Continuous.if_le ?_ ?_ hu continuous_const fun y hy ↦ ?_
  · exact continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp hz)).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp hu))
  · exact π.continuous.comp (continuous_eval.comp (hf.prodMk
      ((continuous_projIcc (h := zero_le_one)).comp (hu.sub continuous_const))))
  · rw [hy, sub_self, projIcc_right, projIcc_left]
    exact (z y).2.trans (congrArg π (hfz y).symm)

/-- **A label slid along a path from its point**, up to a time. -/
def slideLabel (z : PathSpace π) (f : C(I, X)) (hf : f 0 = z.1.1) (d : I) : PathSpace π :=
  ⟨(f d, ⟨slideValue z f d, continuous_slideValue (Y := I) continuous_const continuous_const
    continuous_const continuous_id fun _ ↦ hf⟩), by
    show slideValue z f d 1 = π (f d)
    simp only [slideValue, Icc.coe_one, one_mul]
    split_ifs with h
    · have hd : d = 0 := Subtype.ext (le_antisymm (show (d : ℝ) ≤ 0 by linarith) d.2.1)
      rw [hd, Icc.coe_zero, add_zero, projIcc_right, hf]
      exact z.2
    · rw [add_sub_cancel_left, projIcc_val]⟩

/-- A label slid keeps the start of its path. -/
theorem slideLabel_start (z : PathSpace π) (f : C(I, X)) (hf : f 0 = z.1.1) (d : I) :
    (slideLabel z f hf d).1.2 0 = z.1.2 0 := by
  show slideValue z f d 0 = _
  simp only [slideValue, Icc.coe_zero, zero_mul, zero_le_one, if_true, projIcc_left]
  rfl

/-- A label slid up to time zero is the label. -/
theorem slideLabel_zero (z : PathSpace π) (f : C(I, X)) (hf : f 0 = z.1.1) :
    slideLabel z f hf 0 = z := by
  refine Subtype.ext (Prod.ext hf (ContinuousMap.ext fun t ↦ ?_))
  show slideValue z f 0 t = _
  simp only [slideValue, Icc.coe_zero, add_zero, mul_one, t.2.2, if_true, projIcc_val]

/-- Slid labels depend continuously on the label, the path and the time. -/
theorem continuous_slideLabel {Y : Type} [TopologicalSpace Y] {z : Y → PathSpace π}
    {f : Y → C(I, X)} {d : Y → I} (hz : Continuous z) (hf : Continuous f) (hd : Continuous d)
    (hfz : ∀ y, f y 0 = (z y).1.1) :
    Continuous fun y ↦ slideLabel (z y) (f y) (hfz y) (d y) := by
  refine ((continuous_eval.comp (hf.prodMk hd)).prodMk ?_).subtype_mk _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_slideValue (hz.comp continuous_fst) (hf.comp continuous_fst)
    (hd.comp continuous_fst) continuous_snd fun p ↦ hfz p.1

end Slide

section Member

variable {k n : ℕ} {K : Fin (k + n) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {S : Set X} (H : C(I × S, S))

/-- The path of a point of the piece in the homotopy. -/
def homotopyPath (x : S) : C(I, X) :=
  ⟨fun u ↦ (H (u, x)).1, continuous_subtype_val.comp
    (H.continuous.comp (continuous_id.prodMk continuous_const))⟩

variable (h₀ : ∀ x, H (0, x) = x) (d : I)

open Classical in
/-- A label over the piece slid along the homotopy. -/
def slidePoint (z : PathSpace π) : PathSpace π :=
  if h : z.1.1 ∈ S then
    slideLabel z (homotopyPath H ⟨z.1.1, h⟩) (congrArg Subtype.val (h₀ ⟨z.1.1, h⟩)) d
  else z

/-- A label over the piece, slid, is at the point of the homotopy. -/
theorem slidePoint_point (z : PathSpace π) (h : z.1.1 ∈ S) :
    (slidePoint H h₀ d z).1.1 = (H (d, ⟨z.1.1, h⟩)).1 := by
  classical
  rw [slidePoint, dif_pos h]
  rfl

/-- A label slid up to time zero is the label. -/
theorem slidePoint_zero (z : PathSpace π) : slidePoint H h₀ 0 z = z := by
  classical
  unfold slidePoint
  split_ifs
  · exact slideLabel_zero _ _ _
  · rfl

/-- **A member with its labels slid along the homotopy.** -/
def slideMember (μ : TangMember π K) : TangMember π K :=
  ⟨μ.base, fun e ↦ (μ.label e).map (slidePoint H h₀ d)⟩

/-- A member slid up to time zero is the member. -/
theorem slideMember_zero (μ : TangMember π K) : slideMember H h₀ 0 μ = μ :=
  TangMember.ext rfl (funext fun e ↦ by
    show (μ.label e).map _ = _
    rw [show slidePoint H h₀ 0 = (id : PathSpace π → PathSpace π) from
      funext (slidePoint_zero H h₀), Option.map_id_fun, id_eq])

/-- The labels of a slid member are over the points of the homotopy. -/
theorem slideMember_label {μ : TangMember π K} (hμ : ∀ e, ∀ z ∈ μ.label e, z.1.1 ∈ S)
    {e : Canon.Bordism.Ambient (k + n)} {w : PathSpace π}
    (hw : w ∈ (slideMember H h₀ d μ).label e) :
    ∃ z, ∃ hz : z ∈ μ.label e, w.1.1 = (H (d, ⟨z.1.1, hμ e z hz⟩)).1 := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hw
  exact ⟨z, hz, slidePoint_point H h₀ d z (hμ e z hz)⟩

/-- **Sliding keeps families**, at times that follow the parameters. -/
theorem isTangFamily_slideMember {P : Type} [TopologicalSpace P] {v : P → TangMember π K}
    (hv : IsTangFamily v) (hS : ∀ s e, ∀ z ∈ (v s).label e, z.1.1 ∈ S) (θ : C(P, I)) :
    IsTangFamily fun s ↦ slideMember H h₀ (θ s) (v s) := by
  classical
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  have hwS : ∀ p, (w p).1.1 ∈ S := fun p ↦ hS p.1.2 p.1.1 (w p) (hwv p).1
  have e₀ : ∀ p, slidePoint H h₀ (θ p.1.2) (w p) =
      slideLabel (w p) (homotopyPath H ⟨_, hwS p⟩) (congrArg Subtype.val (h₀ ⟨_, hwS p⟩))
        (θ p.1.2) := fun p ↦ dif_pos (hwS p)
  refine ⟨hv.isMemberFamily, hv.fst_eq_zero,
    fun s e he ↦ congrArg (Option.map _) (hv.label_eq_none s e he),
    ⟨fun p ↦ slidePoint H h₀ (θ p.1.2) (w p), ?_,
      fun p ↦ ⟨congrArg (Option.map _) (hwv p).1, ?_⟩⟩⟩
  · refine Continuous.congr ?_ fun p ↦ (e₀ p).symm
    refine continuous_slideLabel hw ?_ (θ.continuous.comp
      (continuous_snd.comp continuous_subtype_val)) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_subtype_val.comp (H.continuous.comp (continuous_snd.prodMk
      (((continuous_fst.comp (continuous_subtype_val.comp hw)).subtype_mk hwS).comp
        continuous_fst)))
  · have e := (congrArg (fun q : PathSpace π ↦ q.1.2 0) (e₀ p)).trans
      (slideLabel_start (w p) _ _ _)
    exact (congrArg RealGrassmannian.toSubmodule e).trans (hwv p).2

end Member

end HigherFusion

end

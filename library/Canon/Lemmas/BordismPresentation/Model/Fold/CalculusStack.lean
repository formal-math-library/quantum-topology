/-
The shape of a fold with a cell stacked on the seam of its target.
-/
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.BordismPresentation.Model.Fold.StackShape
import Canon.Lemmas.BordismPresentation.Model.Fold.StackTiles

/-!
# A cell stacked on a fold

Let `W` be a fold of `S` and `S'`, whose points are matched by a homeomorphism carrying the
outgoing collar of `S` to the incoming collar of `S'`, and let `b` be a 2-cell from the cylinder
over the middle object.  The fold followed by `b` put into the seam of the target by the left
unit isomorphism has as shape any space covered by `[0, 1] × S` and a shape of `b` which meet
only along the segments over the outgoing end of `S`, read on the quarters as the side, the
source and the other side of `b`.  The quarters over the incoming end are again the arms.  The
target face is only located: it lies in the two ends of `[0, 1] × S` and the target of the shape of
`b`.

## Main results

* `BordismPresentation.Fold.IsFoldMap.hasShape_stack`: this shape.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open BordismPresentation.Model (CellShape HasShape shapeOf)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- In a shape of a class the sides end at the target. -/
theorem HasShape.sides_one {a : Class S T} {Q : CellShape S T} (ha : HasShape a Q) :
    (∀ x, Q.inSide (1, x) = Q.tgt (T.inCollar (halfLineMk 0, x))) ∧
      ∀ y, Q.outSide (1, y) = Q.tgt (T.outCollar (halfLineMk 0, y)) := by
  obtain ⟨W, -, h, -, h₂, h₃, h₄⟩ := ha
  exact ⟨fun x => (h₃ _).symm.trans ((congrArg h (shapeOf_inSide_one W x)).trans (h₂ _)),
    fun y => (h₄ _).symm.trans ((congrArg h (shapeOf_outSide_one W y)).trans (h₂ _))⟩

end BordismPresentation.Model

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N M}

/-- The left cylinder reaches the edge of height one of `[0, 1] × S` at the parameter zero and the
right cylinder at the parameter one. -/
theorem stack_one_fst (P : SqueezeProfile) (p : S.carrier) :
    (stackLeft S P (right, p)).1 = left ∧ (stackRight S (right, p)).1 = right := by
  rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
  · constructor <;> refine Subtype.ext ?_
    · simp [stackLeft, collarLift_colIn, BandMap.square, stackLeftInMap, stackLeftIn]
    · simp [stackRight, collarLift_colIn, BandMap.square, stackRightInMap, stackRightIn]
  · constructor <;> refine Subtype.ext ?_
    · simp [stackLeft, collarLift_colOut, BandMap.square, stackLeftOutMap, stackLeftOut]
    · simp [stackRight, collarLift_colOut, BandMap.square, stackRightOutMap, stackRightOut]
      norm_num
  · constructor <;> refine Subtype.ext ?_
    · simp [stackLeft, collarLift_core _ hp, BandMap.bandIcc, stackLeftInMap]
    · simp [stackRight, collarLift_core _ hp, BandMap.bandIcc, stackRightInMap]
      norm_num

/-- **The shape of a cell stacked on a fold.** -/
theorem IsFoldMap.hasShape_stack {r : S.carrier ≃ₜ S'.carrier}
    {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : IsFoldMap r W q)
    (hr : ∀ t y, r (S.outCollar (t, y)) = S'.inCollar (t, y))
    (hr' : ∀ x, r (S.inCollar (halfLineMk 0, x)) = S'.outCollar (halfLineMk 0, x))
    {T : BordismB N N} {b : Class (BordismB.cylinder N) T}
    {Qb : CellShape (BordismB.cylinder N) T} (hb : HasShape b Qb)
    (Q : CellShape (BordismB.cylinder M) (glue S (glue T S'))) [T2Space Q.carrier]
    (j : Icc (0 : ℝ) 1 × S.carrier → Q.carrier) (k : Qb.carrier → Q.carrier)
    (hj : Continuous j) (hk : Continuous k) (hji : Injective j) (hki : Injective k)
    (hcover : range j ∪ range k = univ)
    (hmeet : ∀ a z, j a = k z → ∃ y, a.2 = S.outCollar (halfLineMk 0, y))
    (hdown : ∀ u y, j (downArm u, S.outCollar (halfLineMk 0, y)) = k (Qb.inSide (u, y)))
    (hbottom : ∀ u y, j (bottomArm u, S.outCollar (halfLineMk 0, y)) =
      k (Qb.src ((cylinderDiffeomorph N).symm (u, y))))
    (hup : ∀ u y, j (upArm u, S.outCollar (halfLineMk 0, y)) = k (Qb.outSide (u, y)))
    (hsrc : ∀ u x, Q.src ((cylinderDiffeomorph M).symm (u, x)) =
      j (bottomArm u, S.inCollar (halfLineMk 0, x)))
    (hin : ∀ u x, Q.inSide (u, x) = j (downArm u, S.inCollar (halfLineMk 0, x)))
    (hout : ∀ u x, Q.outSide (u, x) = j (upArm u, S.inCollar (halfLineMk 0, x))) :
    ∃ tgt, (∀ z, (∃ s p, (s = left ∨ s = right) ∧ tgt z = j (s, p)) ∨ ∃ x, tgt z = k (Qb.tgt x)) ∧
      HasShape (Class.vcomp (Class.mk W) (Class.hglue (Class.id S) (Class.vcomp
      (Class.ofDiffeo (leftUnitDiffeo S' 1 one_pos).symm) (Class.hglue b (Class.id S')))))
      { Q with tgt := tgt } := by
  obtain ⟨P, hP⟩ := exists_isSqueeze (M := M) S'
  let U : S'.carrier ≃ (glue (BordismB.cylinder N) S').carrier :=
    (leftUnitDiffeo S' 1 one_pos).toDiffeomorph.symm.toEquiv
  have hU : IsSqueeze P U := hP
  obtain ⟨hcl, hcf, hcr⟩ := continuous_stack (S := S) (T := P)
  -- the piece of the fold factors through the fold
  have hquot : Topology.IsQuotientMap q :=
    hq.continuous.isClosedMap.isQuotientMap hq.continuous hq.surjective
  let w : W.carrier → Q.carrier := fun z => j (stackFold S P (surjInv hq.surjective z))
  have hw : ∀ a, w (q a) = j (stackFold S P a) := fun a => congrArg j
    ((stackFold_eq_iff _ _).2 ((hq.eq_iff _ _).1 (surjInv_eq hq.surjective _)))
  have hwc : Continuous w := hquot.continuous_iff.2 ((hj.comp hcf).congr fun a => (hw a).symm)
  have hwi : Injective w := fun z z' h => by
    obtain ⟨a, rfl⟩ := hq.surjective z
    obtain ⟨a', rfl⟩ := hq.surjective z'
    rw [hw, hw] at h
    exact (hq.eq_iff _ _).2 ((stackFold_eq_iff _ _).1 (hji h))
  let jS : Icc (0 : ℝ) 1 × S.carrier → Q.carrier := fun c => j (stackLeft S P c)
  let k' : Icc (0 : ℝ) 1 × S'.carrier → Q.carrier := fun c => j (stackRight S (c.1, r.symm c.2))
  have hr₀ : ∀ y, r.symm (S'.inCollar (halfLineMk 0, y)) = S.outCollar (halfLineMk 0, y) :=
    fun y => r.symm_apply_eq.2 (hr _ y).symm
  have hleft : ∀ p, w (q (left, p)) = jS (left, p) := fun p => (hw _).trans
    (congrArg j ((stackFold_eq_left_iff _ _).2 ⟨p, rfl, rfl⟩))
  obtain ⟨hb₁, hb₂⟩ := hb.sides_one
  -- the target
  have hseam : ∀ y, k (Qb.tgt (T.outCollar (halfLineMk 0, y))) =
      k' (1, S'.inCollar (halfLineMk 0, y)) := fun y => by
    rw [← hb₂, ← hup]
    simp only [k', hr₀, stackRight_out]
  let g := (isGluing_glueL_glueR T S').desc (fun z => k (Qb.tgt z)) fun p => k' (1, p)
  have hgL : ∀ z, g (glueL T S' z) = k (Qb.tgt z) := IsGluing.desc_left _ _ _
  have hgR : ∀ p, g (glueR T S' p) = k' (1, p) := IsGluing.desc_right _ hseam
  have hseam' : ∀ y, jS (1, S.outCollar (halfLineMk 0, y)) =
      g ((glue T S').inCollar (halfLineMk 0, y)) := fun y => by
    rw [← (isGluing_glueL_glueR T S').inCollar_zero, hgL, ← hb₁, ← hdown]
    simp only [jS, stackLeft_out]
  let tgt := (isGluing_glueL_glueR S (glue T S')).desc (fun p => jS (1, p)) g
  have htL : ∀ p, tgt (glueL S (glue T S') p) = jS (1, p) := IsGluing.desc_left _ _ _
  have htR : ∀ z, tgt (glueR S (glue T S') z) = g z := IsGluing.desc_right _ hseam'
  refine ⟨tgt, fun z => ?_, ?_⟩
  · rcases glue_cases S (glue T S') z with ⟨p, rfl⟩ | ⟨z, rfl⟩
    · exact .inl ⟨_, (stackLeft S P (right, p)).2, .inl (stack_one_fst P p).1, htL p⟩
    rcases glue_cases T S' z with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact .inr ⟨x, (htR _).trans (hgL x)⟩
    · exact .inl ⟨_, (stackRight S (right, r.symm p)).2, .inr (stack_one_fst P _).2,
        (htR _).trans (hgR p)⟩
  let Q' : CellShape (BordismB.cylinder M) (glue S (glue T S')) := { Q with tgt := tgt }
  have : T2Space Q'.carrier := inferInstanceAs (T2Space Q.carrier)
  refine HasShape.stack ⟨W, rfl, Model.isShapeOf_shapeOf W⟩ hb Q' w jS k k' hwc
    (hj.comp hcl) hk (hj.comp (hcr.comp (continuous_fst.prodMk
      (r.symm.continuous.comp continuous_snd)))) hwi (hji.comp injective_stackLeft) hki
    (fun c c' h => ?_) ?_ (fun u p x => ?_) (fun x u p => ?_)
    (fun c c' h => stackLeft_ne_stackRight _ _ (hji h)) (fun z hz => ?_) (fun p => ?_)
    (fun c => ?_) (fun p => ?_) (fun c => ?_) htL (fun z => (htR _).trans (hgL z))
    (fun p => (htR _).trans (hgR p)) (fun u x => ?_) (fun u x => ?_) (fun u x => ?_)
    (fun u x => ?_)
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (injective_stackRight (hji h))
    exact Prod.ext e₁ (r.symm.injective e₂)
  · refine eq_univ_of_forall fun z => ?_
    rcases (hcover.symm ▸ mem_univ z : z ∈ range j ∪ range k) with ⟨c, rfl⟩ | hz
    · rcases stack_cover (T := P) c with (⟨d, rfl⟩ | ⟨d, rfl⟩) | ⟨d, rfl⟩
      · exact .inr (.inl ⟨d, rfl⟩)
      · exact .inl ⟨q d, hw d⟩
      · exact .inr (.inr (.inr ⟨(d.1, r d.2), by simp [k']⟩))
    · exact .inr (.inr (.inl hz))
  · constructor
    · intro h
      obtain ⟨y, hy⟩ := hmeet _ _ h
      obtain rfl : p = _ := (stackLeft_snd_eq_out_iff (u, p) y).1 hy
      refine ⟨y, rfl, hki (h.symm.trans ?_)⟩
      simp only [jS, stackLeft_out, hdown]
    · rintro ⟨y, rfl, rfl⟩
      simp only [jS, stackLeft_out, hdown]
  · constructor
    · intro h
      obtain ⟨y, hy⟩ := hmeet _ _ h.symm
      have hp : r.symm p = _ := (stackRight_snd_eq_out_iff (u, r.symm p) y).1 hy
      refine ⟨y, hki (h.trans ?_), (r.symm_apply_eq.1 hp).trans (hr _ y)⟩
      simp only [k', hp, stackRight_out, hup]
    · rintro ⟨y, rfl, rfl⟩
      simp only [k', hr₀, stackRight_out, hup]
  · obtain ⟨a, rfl⟩ := hq.surjective z
    rw [hw] at hz
    have key : ∀ c, stackFold S P a = stackFold S P c → q a = q c := fun c h =>
      (hq.eq_iff _ _).2 ((stackFold_eq_iff _ _).1 h)
    rcases hz with ⟨c, hc⟩ | ⟨x, hx⟩ | ⟨c, hc⟩
    · obtain ⟨p, hp, -⟩ := (stackFold_eq_left_iff a c).1 (hji hc).symm
      exact ⟨glueL S S' p, ((key _ hp).trans (hq.target_left p)).symm⟩
    · obtain ⟨y, hy⟩ := hmeet _ _ hx.symm
      obtain ⟨p, u, -, hp⟩ := exists_of_stackFold_eq_out hr hU hy
      exact ⟨glueR S S' (r p), ((key _ hp).trans (hq.target_right p)).symm⟩
    · obtain ⟨p, p', -, hp, -⟩ := (stackFold_eq_right_iff hr hU a _).1 (hji hc).symm
      exact ⟨glueR S S' (r p), ((key _ hp).trans (hq.target_right p)).symm⟩
  · exact (congrArg w (hq.target_left p).symm).trans (hleft p)
  · obtain ⟨p, hp⟩ := r.surjective (leftUnitDiffeo S' 1 one_pos (glueL _ S' c))
    obtain ⟨⟨u, y⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective c
    refine (congrArg (fun e => w ((shapeOf W).tgt (glueR S S' e))) hp.symm).trans ?_
    refine (congrArg w (hq.target_right p).symm).trans ((hw _).trans ?_)
    have hp' : U (r p) = glueL _ S' ((cylinderDiffeomorph N).symm (u, y)) := by
      rw [hp]; exact (leftUnitDiffeo S' 1 one_pos).toDiffeomorph.symm_apply_apply _
    rw [stackFold_of_squeezed hr hU hp', hbottom]
    rfl
  · obtain ⟨p₀, hp⟩ := r.surjective (leftUnitDiffeo S' 1 one_pos (glueR (BordismB.cylinder N) S' p))
    refine (congrArg (fun e => w ((shapeOf W).tgt (glueR S S' e))) hp.symm).trans ?_
    refine (congrArg w (hq.target_right p₀).symm).trans ((hw _).trans (congrArg j ?_))
    refine (stackFold_eq_right_iff hr hU _ _).2 ⟨p₀, r.symm p, ?_, rfl, rfl⟩
    rw [hp, r.apply_symm_apply]
    exact (leftUnitDiffeo S' 1 one_pos).toDiffeomorph.symm_apply_apply _
  · obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph M).symm.surjective c
    refine (hsrc u x).trans (Eq.trans ?_ (congrArg w (hq.source u x)))
    rw [hw, (stackFold_arms u x).2.1]
  · refine (hin _ x).trans (Eq.trans ?_ (congrArg w (hq.inSide u x)))
    rw [hw, (stackFold_arms u x).1]
  · refine (hin _ x).trans ?_
    simp only [jS, stackLeft_in]
  · refine (hout _ x).trans (Eq.trans ?_ (congrArg w (hq.outSide u x)))
    rw [hw, (stackFold_arms u x).2.2]
  · refine (hout _ x).trans ?_
    simp only [k', r.symm_apply_eq.2 (hr' x).symm, stackRight_in]

end BordismPresentation.Fold

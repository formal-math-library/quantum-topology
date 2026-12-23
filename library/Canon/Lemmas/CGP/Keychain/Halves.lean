/-
The two halves of `S² × S¹` as bordisms.
-/
import Canon.Lemmas.Bordism.BentCylinderLoop
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.CGP.Keychain.Model
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The two halves of `S² × S¹`

The cylinder over the sphere, bent to the outgoing side and read on the disjoint union of the
mirror sphere and the sphere through the reflection, is the half of `S² × S¹` over the angles
`[0, π]`; the cylinder bent to the incoming side is the half over `[π, 2π]`.  The mirror sphere
is at the angle `0` and the sphere at the angle `π`.

## Main definitions and results

* `CGP.Keychain.slice`: the slice map `(s, x) ↦ (x, exp (π i s))`.
* `CGP.Keychain.inHalf`, `CGP.Keychain.outHalf`: the two bordisms.
* `CGP.Keychain.halfMap β c`: the inclusion of a half, shifted by `c` half turns.
* `CGP.Keychain.isGluing_halves`: the gluing.
-/

open scoped Manifold ContDiff
open BordismB Manifold Set

noncomputable section

namespace CGP

namespace Keychain

/-- The point `(x, exp (π i s))` of `S² × S¹`. -/
def slice (p : ℝ × (ClosedOrientedManifold.sphere 2).carrier) : Space :=
  ofProd (p.2, Circle.exp (Real.pi * p.1))

/-- The slice map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_slice :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ slice := fun p =>
  (((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ (ClosedOrientedManifold.sphere 2).carrier
      ∞).isLocalDiffeomorph p).comp _ _
    (((Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞).isLocalDiffeomorph
      p.2).prodMap ((isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero) p.1))).comp _ _
    (ofProd.isLocalDiffeomorph (p.2, Circle.exp (Real.pi * p.1)))

/-- The slice map is surjective. -/
theorem surjective_slice : Function.Surjective slice := fun y => by
  obtain ⟨⟨x, u⟩, rfl⟩ := ofProd.surjective y
  refine ⟨((u : ℂ).arg / Real.pi, x), ?_⟩
  show ofProd (x, Circle.exp (Real.pi * ((u : ℂ).arg / Real.pi))) = _
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  rfl

/-- Two points have the same slice exactly when they differ by an even number of half turns. -/
theorem slice_eq_slice_iff (s s' : ℝ) (x x' : (ClosedOrientedManifold.sphere 2).carrier) :
    slice (s, x) = slice (s', x') ↔ x = x' ∧ ∃ k : ℤ, s - s' = 2 * k := by
  rw [slice, slice, EmbeddingLike.apply_eq_iff_eq]
  refine Prod.mk_inj.trans ?_
  rw [Circle.exp_eq_exp]
  refine and_congr Iff.rfl (exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩)
  · refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linear_combination h
  · linear_combination Real.pi * h

/-- The closed bordism on `S² × S¹`. -/
def closedBordism :
    BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2) :=
  BordismB.ofClosed Space orientation

/-- The slice map preserves orientation from the line times the sphere. -/
theorem preserves_slice :
    (lineOrientation.prod ((ClosedOrientedManifold.sphere 2)).orientation).Preserves orientation
        slice := by
  intro p
  have : IsManifold (𝓡 2) 1 ((ClosedOrientedManifold.sphere 2)).carrier := IsManifold.of_le (n := ∞)
      (by simp)
  have : IsManifold (𝓡∂ 1) 1 (OverHalfSpace 1 Circle) := IsManifold.of_le (n := ∞) (by simp)
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
    ((isLocalDiffeomorph_circleExp_mul (n := ∞) Real.pi_ne_zero) p.1).mdifferentiableAt (by simp)
  have hpi : lineOrientation.PreservesAt Surface.circleOrientation
      (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
    (Surface.preserves_circleExp _).comp
      (BordismB.preservesAt_lineOrientation_of_deriv_pos (by simp [Real.pi_pos]))
      (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero)
      (((differentiable_id.const_mul Real.pi) p.1).mdifferentiableAt)
  have hover : Surface.circleOrientation.Preserves
      (OverHalfSpace.orientation 1 Surface.circleOrientation)
      (OverHalfSpace.diffeomorph 1 Circle ∞) := Manifold.ModelChange.preserves_equiv _ _ _
  have hd : MDifferentiableAt (𝓡 1) (𝓡∂ 1) (OverHalfSpace.diffeomorph 1 Circle ∞)
      (Circle.exp (Real.pi * p.1)) := (OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable
    (by simp) _
  have h1 : (lineOrientation.prod ((ClosedOrientedManifold.sphere 2)).orientation).PreservesAt
      (((ClosedOrientedManifold.sphere 2)).orientation.prod (OverHalfSpace.orientation 1
          Surface.circleOrientation))
      (Prod.map id (fun s : ℝ => OverHalfSpace.diffeomorph 1 Circle ∞
        (Circle.exp (Real.pi * s))) ∘ Prod.swap) p :=
    (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _)
      ((hover _).comp hpi hd hexp) mdifferentiableAt_id (hd.comp p.1 hexp)).comp
      (Orientation.preserves_prod_swap_of_even _ _ (by simp) p)
      (mdifferentiableAt_id.prodMap (hd.comp p.1 hexp))
      (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
  refine Manifold.Orientation.PreservesAt.comp
    (g := EuclideanProdOverHalfSpace.diffeomorph coord coord_inr_zero
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × OverHalfSpace 1 Circle) ∞)
    (o' := (Manifold.sphereOrientation 2).prod
      (OverHalfSpace.orientation 1 Surface.circleOrientation))
    ?_ h1 ?_ ?_
  · exact Manifold.ModelChange.preserves_equiv _ _ _ _
  · exact (EuclideanProdOverHalfSpace.diffeomorph coord coord_inr_zero _ ∞).mdifferentiable
      (by simp) _
  · exact ((mdifferentiableAt_id (I := 𝓡 2)).prodMap (hd.comp p.1 hexp)).comp p
      (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)

/-- The reflection preserves orientation from the mirror sphere to the reversed sphere. -/
theorem preserves_mirror :
    ((ClosedOrientedManifold.sphere 2)).orientation.Preserves ((ClosedOrientedManifold.sphere
        2)).reverse.orientation mirror :=
  (reverses_sphereIsometry_iff _).2 (det_axisReflection 0 ▸ by norm_num)

/-- The two ends of the bent cylinders read in the disjoint union of the mirror sphere and the
sphere: the first summand goes to the reversed sphere by the reflection. -/
def endsDiffeomorph :
    (((ClosedOrientedManifold.sphere 2)).sum (ClosedOrientedManifold.sphere 2)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡
        2⟯ (((ClosedOrientedManifold.sphere 2)).reverse.sum (ClosedOrientedManifold.sphere
        2)).carrier :=
  ClosedOrientedManifold.sumCongr mirror (Diffeomorph.refl (𝓡 2) ((ClosedOrientedManifold.sphere
      2)).carrier ∞)

/-- The reading of the two ends preserves orientation. -/
theorem preserves_endsDiffeomorph :
    (((ClosedOrientedManifold.sphere 2)).sum (ClosedOrientedManifold.sphere
        2)).orientation.Preserves (((ClosedOrientedManifold.sphere 2)).reverse.sum
        (ClosedOrientedManifold.sphere 2)).orientation endsDiffeomorph :=
  ClosedOrientedManifold.preserves_sumCongr preserves_mirror
    (fun x => Manifold.Orientation.preservesAt_id _ x)

/-- The cylinder over the sphere with both ends outgoing, to the mirror sphere and the sphere. -/
def inHalf : BordismB (ClosedOrientedManifold.empty 2) (((ClosedOrientedManifold.sphere 2)).sum
    (ClosedOrientedManifold.sphere 2)) :=
  (cylinder (ClosedOrientedManifold.sphere 2)).bendIn.relabelOut
    ((ClosedOrientedManifold.sumComm (ClosedOrientedManifold.sphere 2)
        ((ClosedOrientedManifold.sphere 2)).reverse).trans endsDiffeomorph.symm)
    ((preserves_symm _ preserves_endsDiffeomorph).comp
      (ClosedOrientedManifold.preserves_sumComm _ _)
      (endsDiffeomorph.symm.mdifferentiable (by simp))
      ((ClosedOrientedManifold.sumComm (ClosedOrientedManifold.sphere 2)
          ((ClosedOrientedManifold.sphere 2)).reverse).mdifferentiable (by simp)))

/-- The cylinder over the sphere with both ends incoming, from the mirror sphere and the
sphere. -/
def outHalf : BordismB (((ClosedOrientedManifold.sphere 2)).sum (ClosedOrientedManifold.sphere 2))
    (ClosedOrientedManifold.empty 2) :=
  (cylinder (ClosedOrientedManifold.sphere 2)).bendOut.relabelIn endsDiffeomorph
      preserves_endsDiffeomorph

/-- The inclusion of a half: the point of height `t` over `x` goes to the slice `c + β t` over
`x`. -/
def halfMap (β : ℝ → ℝ) (c : ℝ) (w : (cylinder (ClosedOrientedManifold.sphere 2)).carrier) : Space
    :=
  slice (c + β ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1 : ℝ),
      (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).2)

/-- **`S² × S¹` is the gluing of the two halves.** -/
theorem isGluing_halves {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    BordismB.IsGluing inHalf outHalf closedBordism (halfMap β 0) (halfMap β 1) := by
  have h := isGluing_bentCylinder_loop (X := closedBordism) (M := (ClosedOrientedManifold.sphere 2))
      isLocalDiffeomorph_slice
    preserves_slice slice_eq_slice_iff surjective_slice hβ
  unfold inHalf outHalf
  refine (IsGluing.relabelOut_left_iff _ _).2 ?_
  unfold halfMap
  simp only [zero_add]
  have hg : ((ClosedOrientedManifold.sumComm (ClosedOrientedManifold.sphere 2)
      ((ClosedOrientedManifold.sphere 2)).reverse).trans endsDiffeomorph.symm).trans
      endsDiffeomorph = ClosedOrientedManifold.sumComm (ClosedOrientedManifold.sphere 2)
          ((ClosedOrientedManifold.sphere 2)).reverse :=
    Diffeomorph.ext fun x => endsDiffeomorph.apply_symm_apply _
  have key : ∀ (f : (((ClosedOrientedManifold.sphere 2)).sum ((ClosedOrientedManifold.sphere
      2)).reverse).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (((ClosedOrientedManifold.sphere 2)).reverse.sum (ClosedOrientedManifold.sphere 2)).carrier)
          (hf : _),
      f = ClosedOrientedManifold.sumComm (ClosedOrientedManifold.sphere 2)
          ((ClosedOrientedManifold.sphere 2)).reverse →
      BordismB.IsGluing (cylinder (ClosedOrientedManifold.sphere 2)).bendIn ((cylinder
          (ClosedOrientedManifold.sphere 2)).bendOut.relabelIn f hf) closedBordism
        (fun w => slice (β ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1 : ℝ),
            (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).2))
        (fun w => slice (1 + β ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1 : ℝ),
          (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).2)) := by
    rintro f hf rfl
    exact h
  exact IsGluing.relabelIn_relabelIn_right (W₂ := (cylinder (ClosedOrientedManifold.sphere
      2)).bendOut) endsDiffeomorph
    preserves_endsDiffeomorph _ _ _
    (key _ (by rw [hg]; exact ClosedOrientedManifold.preserves_sumComm _ _) hg)

end Keychain

end CGP

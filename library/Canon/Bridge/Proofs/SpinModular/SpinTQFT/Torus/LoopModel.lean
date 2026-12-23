/-
The three torus as a loop of tori.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.FrameClass
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Model
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder

/-!
# The three torus as a loop of tori

The line times the flat torus covers the three torus, with period `2` in the line, by a local
diffeomorphism; oriented so that it preserves orientations, the three torus is a closed manifold
and, charted over the half-space, a bordism between empty surfaces.

## Main definitions

* `Canon.ThreeTorus.circles`, `Canon.ThreeTorus.loopMap`
* `Canon.ThreeTorus.loopManifold`, `Canon.ThreeTorus.loopBordism`

## Main results

* `Canon.ThreeTorus.isLocalDiffeomorph_loopMap`, `loopMap_eq_iff`, `surjective_loopMap`
* `Canon.ThreeTorus.preserves_loopMap`
-/

noncomputable section

open Set Function Real Module
open scoped Manifold ContDiff

namespace Canon.ThreeTorus

open SectorTrace (productModel)
open _root_.Manifold.FlatTorus (piCircle)
open _root_.Manifold (contMDiff_pi contMDiff_pi_apply isLocalDiffeomorph_circleExp_mul)

/-- The flat torus as the product of two circles. -/
def torusCircles : _root_.Manifold.FlatTorus 2 ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Torus where
  toFun x := (piCircle x 0, piCircle x 1)
  invFun z := piCircle.symm ![z.1, z.2]
  left_inv x := by
    refine Eq.trans (congrArg piCircle.symm ?_) (piCircle.symm_apply_apply x)
    funext i; fin_cases i <;> rfl
  right_inv z := by
    simp only [Diffeomorph.apply_symm_apply]
    rfl
  contMDiff_toFun :=
    ((contMDiff_pi_apply (M := fun _ : Fin 2 => Circle) (fun _ : Fin 2 => 𝓡 1) 0).comp
      piCircle.contMDiff).prodMk
      ((contMDiff_pi_apply (M := fun _ : Fin 2 => Circle) (fun _ : Fin 2 => 𝓡 1) 1).comp
        piCircle.contMDiff)
  contMDiff_invFun := piCircle.symm.contMDiff.comp
    (contMDiff_pi (M := fun _ : Fin 2 => Circle) (fun _ : Fin 2 => 𝓡 1)
      (f := fun z : Torus => ![z.1, z.2]) fun i => by
      fin_cases i
      · exact contMDiff_fst
      · exact contMDiff_snd)

/-- The product of three circles as the flat torus. -/
def circles : (Torus × Circle) ≃ₘ^∞⟮productModel, 𝓡 3⟯ _root_.Manifold.FlatTorus 3 where
  toFun z := piCircle.symm ![z.1.1, z.1.2, z.2]
  invFun x := ((piCircle x 0, piCircle x 1), piCircle x 2)
  left_inv z := by
    simp only [Diffeomorph.apply_symm_apply]
    rfl
  right_inv x := by
    refine Eq.trans (congrArg piCircle.symm ?_) (piCircle.symm_apply_apply x)
    funext i; fin_cases i <;> rfl
  contMDiff_toFun := piCircle.symm.contMDiff.comp
    (contMDiff_pi (M := fun _ : Fin 3 => Circle) (fun _ : Fin 3 => 𝓡 1)
      (f := fun z : Torus × Circle => ![z.1.1, z.1.2, z.2]) fun i => by
      fin_cases i
      · exact contMDiff_fst.comp contMDiff_fst
      · exact contMDiff_snd.comp contMDiff_fst
      · exact contMDiff_snd)
  contMDiff_invFun :=
    (((contMDiff_pi_apply (M := fun _ : Fin 3 => Circle) (fun _ : Fin 3 => 𝓡 1) 0).comp
      piCircle.contMDiff).prodMk
      ((contMDiff_pi_apply (M := fun _ : Fin 3 => Circle) (fun _ : Fin 3 => 𝓡 1) 1).comp
        piCircle.contMDiff)).prodMk
      ((contMDiff_pi_apply (M := fun _ : Fin 3 => Circle) (fun _ : Fin 3 => 𝓡 1) 2).comp
        piCircle.contMDiff)

/-- The torus at the times of the circle, of period `2`. -/
def loopMap (z : ℝ × _root_.Manifold.FlatTorus 2) : _root_.Manifold.FlatTorus 3 :=
  circles (torusCircles z.2, Circle.exp (π * z.1))

/-- The loop of tori covers the three torus by a local diffeomorphism. -/
theorem isLocalDiffeomorph_loopMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ loopMap := by
  have h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞
      (Prod.map (fun s : ℝ => Circle.exp (π * s)) torusCircles) :=
    (isLocalDiffeomorph_circleExp_mul (n := ∞) Real.pi_pos.ne').prodMap
      torusCircles.isLocalDiffeomorph
  exact (Diffeomorph.trans (Diffeomorph.prodComm (𝓡 1) ((𝓡 1).prod (𝓡 1)) Circle Torus ∞)
    circles).isLocalDiffeomorph.comp h

/-- Two points cover one point just when the tori points agree and the times differ by an even
integer. -/
theorem loopMap_eq_iff (s s' : ℝ) (x x' : _root_.Manifold.FlatTorus 2) :
    loopMap (s, x) = loopMap (s', x') ↔ x = x' ∧ ∃ k : ℤ, s - s' = 2 * k := by
  show circles (torusCircles x, Circle.exp (π * s)) =
    circles (torusCircles x', Circle.exp (π * s')) ↔ _
  refine circles.injective.eq_iff.trans ?_
  refine Prod.ext_iff.trans (and_congr torusCircles.injective.eq_iff (Circle.exp_eq_exp.trans ?_))
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · refine mul_left_cancel₀ Real.pi_pos.ne' ?_
    linarith
  · linear_combination π * h

/-- The loop of tori covers the whole three torus. -/
theorem surjective_loopMap : Surjective loopMap := by
  intro y
  obtain ⟨t, ht⟩ := Circle.exp_surjective (circles.symm y).2
  refine ⟨(t / π, torusCircles.symm (circles.symm y).1), ?_⟩
  rw [loopMap, torusCircles.apply_symm_apply, mul_div_cancel₀ t Real.pi_pos.ne', ht,
    Prod.mk.eta, circles.apply_symm_apply]

/-- There is an orientation of the three torus that the loop of tori preserves. -/
theorem exists_preserves_loopMap : ∃ o :
    _root_.Manifold.Orientation (𝓡 3) (_root_.Manifold.FlatTorus 3),
    (_root_.Manifold.lineOrientation.prod
      (_root_.Manifold.FlatTorus.orientation 2)).Preserves o loopMap := by
  have : ConnectedSpace (_root_.Manifold.FlatTorus 2) := _root_.Manifold.FlatTorus.connectedSpace
  rcases _root_.Manifold.Orientation.forall_preservesAt_or_forall_neg
      (_root_.Manifold.lineOrientation.prod
      (_root_.Manifold.FlatTorus.orientation 2)) (_root_.Manifold.FlatTorus.orientation 3)
      (n := ∞) (by simp) isPreconnected_univ fun x _ => isLocalDiffeomorph_loopMap x with h | h
  · exact ⟨_, fun x => h x (mem_univ x)⟩
  · exact ⟨_, fun x => h x (mem_univ x)⟩

/-- The orientation of the three torus as a loop of tori. -/
def loopOrientation : _root_.Manifold.Orientation (𝓡 3) (_root_.Manifold.FlatTorus 3) :=
  exists_preserves_loopMap.choose

theorem preserves_loopMap :
    (_root_.Manifold.lineOrientation.prod
      (_root_.Manifold.FlatTorus.orientation 2)).Preserves loopOrientation
      loopMap :=
  exists_preserves_loopMap.choose_spec

/-- **The three torus as a closed oriented manifold.** -/
@[reducible]
def loopManifold : ClosedOrientedManifold 3 where
  carrier := _root_.Manifold.FlatTorus 3
  orientation := loopOrientation.toOther

/-- **The three torus as a bordism between empty surfaces.** -/
def loopBordism :
    BordismB (BordismB.ClosedOrientedManifold.empty 2) (BordismB.ClosedOrientedManifold.empty 2) :=
  BordismB.ofClosed (_root_.Manifold.OverHalfSpace 3 (_root_.Manifold.FlatTorus 3))
    (_root_.Manifold.OverHalfSpace.orientation 3 loopOrientation)

/-- The three torus over the half-space. -/
def overLoop : _root_.Manifold.FlatTorus 3 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ loopBordism.carrier :=
  _root_.Manifold.OverHalfSpace.diffeomorph 3 (_root_.Manifold.FlatTorus 3) ∞

theorem preserves_overLoop : loopOrientation.Preserves loopBordism.orientation overLoop :=
  _root_.Manifold.ModelChange.preserves_equiv _ _ _

theorem preserves_overLoop_comp_loopMap :
    (_root_.Manifold.lineOrientation.prod
      (_root_.Manifold.FlatTorus.orientation 2)).Preserves
      loopBordism.orientation (overLoop ∘ loopMap) := fun x =>
  (preserves_overLoop _).comp (preserves_loopMap x) (overLoop.mdifferentiable (by simp) _)
    (isLocalDiffeomorph_loopMap.mdifferentiable (by simp) _)

theorem isLocalDiffeomorph_overLoop_comp_loopMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (overLoop ∘ loopMap) :=
  overLoop.isLocalDiffeomorph.comp isLocalDiffeomorph_loopMap

end Canon.ThreeTorus

end

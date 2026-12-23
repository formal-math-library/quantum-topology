/-
The isotopies at the marked point over the standard ones of a disc attached to the plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBesideReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSitePaths

/-!
# The isotopies at the marked point as lifts

Forgetting the mark, the isotopy of associativity at the marked point is the standard one run
backwards and the loop round the centre is the standard clockwise loop; the loop of a disc at the
marked point, anticlockwise, is that loop run backwards.

* `FactorizationHomology.Bridge.forgetFam_dotAssocPath_symm`: associativity.
* `forgetFam_centreLoopHom`: the clockwise loop.
* `dotLoopPath_homotopic`: the anticlockwise loop.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap Mfld2Op

/-- A convex combination read from the other end. -/
theorem mix_symm (t : I) (a b : IncreasingMap) :
    IncreasingMap.mix (unitInterval.symm t) a b = IncreasingMap.mix t b a :=
  IncreasingMap.ext fun x => by
    simp only [IncreasingMap.mix_apply, unitInterval.coe_symm_eq]
    ring

/-- Three strips of the marked plane lie over three strips of the collar of the plane. -/
theorem forgetFam_dotStrips {β a₁ a₂ : IncreasingMap} (hβ : β 0 = 0) (h₁ h₂ h h')
    (hf : β.FixesNonpos) :
    forgetFam.map (dotStrips.{w} β a₁ a₂ hβ h₁ h₂ h h').1 ≍
      pushHom₃ (𝟙 (Surface.plane.{w + 1} false)) isProperAtEnd_id β hf a₁ a₂ h h' := by
  refine heq_forgetFam_map (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ _
    (fun i => ?_) _
    (fun _ => rfl) _ fun _ => rfl
  fin_cases i
  exacts [heq_of_eq (push_id_collar β hf).symm,
    heq_of_eq ((stripIn_val a₁ h₁).trans (Category.comp_id _).symm),
    heq_of_eq ((stripIn_val a₂ h₂).trans (Category.comp_id _).symm)]

/-- Associativity at the marked point lies over the standard one run backwards. -/
theorem forgetFam_dotAssocPath_symm (t : I) :
    forgetFam.map (dotAssocPath.{w}.symm t).1 ≍
      Mfld2Op.attachAssocPath (𝟙 (Surface.plane.{w + 1} false)) isProperAtEnd_id t := by
  refine (forgetFam_dotStrips _ _ _ (fun x y => (assocOrder_lt (unitInterval.symm t) x y).1)
    (fun x y => (assocOrder_lt (unitInterval.symm t) x y).2)
    ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze _)).trans ?_
  exact heq_of_eq (pushHom₃_congr _ _ (mix_symm t _ _) (mix_symm t _ _) (mix_symm t _ _)
    _ ((fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze)) t) _ _
    (fun x y => (attachAssoc_lt t x y).1) (fun x y => (attachAssoc_lt t x y).2))

/-- The loop round the marked point lies over the clockwise loop round the centre. -/
theorem forgetFam_centreLoopHom (t : I) :
    forgetFam.map (centreLoopHom.{w + 1} t).1 ≍ Mfld2Op.centreLoop.{w + 1} t := by
  refine heq_forgetFam_map (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ _
    (fun i => ?_) _
    (fun _ => rfl) _ fun _ => rfl
  fin_cases i
  exacts [heq_of_eq (centreLoopHom_component t).1.symm,
    heq_of_eq (centreLoopHom_component t).2.symm]

/-- The clockwise turn run backwards is the anticlockwise turn. -/
theorem turnLoopBack_symm {u : Surface.plane.{w} false ⟶ puncturedPlane} :
    (turnLoopBack u).symm = turnLoop u := by
  refine Path.ext (funext fun t => ?_)
  change turned u ((1 - (unitInterval.symm t : ℝ)) * 0 +
    (unitInterval.symm t : ℝ) * -(2 * Real.pi)) = turned u ((1 - (t : ℝ)) * 0 + t * (2 * Real.pi))
  rw [unitInterval.coe_symm_eq]
  conv_rhs => rw [← turned_neg_two_pi (turned u _), turned_turned]
  exact congrArg (turned u) (by ring)

/-- A loop carried along a path, run backwards. -/
theorem symm_homotopic_conj {X : Type*} [TopologicalSpace X] {x y : X} {c : Path y y}
    {b : Path x x} {q : Path y x} (h : (c.trans q).Homotopic (q.trans b)) :
    ((q.trans b.symm).trans q.symm).Homotopic c.symm := by
  have h' := Path.Homotopic.Quotient.eq.2 h
  refine Path.Homotopic.Quotient.exact ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h' ⊢
  generalize Path.Homotopic.Quotient.mk c = C at h' ⊢
  generalize Path.Homotopic.Quotient.mk q = Q at h' ⊢
  generalize Path.Homotopic.Quotient.mk b = B at h' ⊢
  calc (Q.trans B.symm).trans Q.symm
      = C.symm.trans ((C.trans Q).trans (B.symm.trans Q.symm)) := by
        simp [← Path.Homotopic.Quotient.trans_assoc]
    _ = C.symm := by
        rw [h', Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc B]
        simp

/-- The anticlockwise loop at the marked point is the loop round the centre run backwards. -/
theorem dotLoopPath_homotopic :
    dotLoopPath.{w}.Homotopic centreLoopHom.{w + 1}.symm := by
  have h := symm_homotopic_conj centreLoopHom_homotopic.{w + 1}
  rw [Path.map_symm, turnLoopBack_symm, Path.symm_symm] at h
  exact h

end FactorizationHomology.Bridge

end

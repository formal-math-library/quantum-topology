/-
The type D structure of a collection of decorated curves is well defined.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass

/-!
# The type D structure of a collection is well defined

The reduced word of a closed curve is unique up to its first letter.  So two type D structures of
one collection of decorated curves, in one parametrisation, are homotopy equivalent.

## Main results

* `BorderedFloer.CurveUniqueness.isHomotopyEquivalent_of_isTypeDOfCurves`
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

/-- **The type D structure of a collection of decorated curves in a parametrisation is unique up to
homotopy equivalence.** -/
theorem isHomotopyEquivalent_of_isTypeDOfCurves {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'} {r : ℕ}
    {C : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : IsTypeDOfCurves N C H)
    (h' : IsTypeDOfCurves N' C H) : N.IsHomotopyEquivalent N' := by
  obtain ⟨k, w, hw, hwC, hN⟩ := exists_wordTypeD h
  obtain ⟨l, u, hu, huC, hN'⟩ := exists_wordTypeD h'
  choose pos hletter hpos using fun c => exists_pos_of_parallel (hw c) (hu c) true
    (isFreelyHomotopic_trans (isFreelyHomotopic_symm (hwC c)) (huC c))
  let e (b : Fin r) : ((c : {c : Fin r // id c = b}) → Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (C b).rank → ZMod 2) :=
    { toFun := fun f => f ⟨b, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v c => Eq.recOn (motive := fun x _ => Fin (C x).rank → ZMod 2)
        (show b = (c : Fin r) from c.2.symm) v
      left_inv := fun f => funext fun ⟨c, hc⟩ => by subst hc; rfl
      right_inv := fun _ => rfl }
  let F : WordFold w (fun c => (C c).monodromy) u (fun c => (C c).monodromy) :=
    { image := id
      dir := fun _ => true
      pos := pos
      letter := hletter
      pos_add_one := hpos
      mark := fun c => (pos c).symm (Fin.last _)
      pos_mark := fun c => (pos c).apply_symm_apply _
      sum := e
      sum_single := by rintro b ⟨c, rfl⟩ v; simp [e] }
  exact CurveExistence.isHomotopyEquivalent_trans hN (CurveExistence.isHomotopyEquivalent_trans
    (F.isHomotopyEquivalent hw hu _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl)
    (CurveExistence.isHomotopyEquivalent_symm hN'))

end BorderedFloer.CurveUniqueness

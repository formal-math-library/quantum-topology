/-
Elements of the homotopy spectral sequence of a tower that lift further have differential zero.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.PointedTower

/-!
# The differentials on elements that lift further

An element of `E_{r+1}^{s,t}` comes from the homotopy fibre of `X_{s+r+1} → X_s`. If it comes from the
homotopy fibre of `X_{s+r+2} → X_s`, its differential `d_{r+1}` is trivial.
-/

universe u

open CategoryTheory Opposite
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.PointedTower

variable (T : ℕᵒᵖ ⥤ PointedTop.{u}) {i j i' j' : ℕ}

/-- The map of loop spaces that a based map induces. -/
def loopMap {X Y : PointedTop.{u}} (f : X ⟶ Y) : C(Path X.base X.base, Path Y.base Y.base) :=
  ⟨fun p => { toFun := fun t => f.1 (p t)
              continuous_toFun := f.1.continuous.comp p.continuous
              source' := (congrArg f.1 p.source).trans f.2
              target' := (congrArg f.1 p.target).trans f.2 },
    Path.continuous_uncurry_iff.1 (f.1.continuous.comp continuous_eval)⟩

/-- The boundary of an element of `πₙ₊₁ F(i, j)` in `πₙ F(i, j')` is trivial: it comes from a loop of
`Xᵢ`. -/
theorem boundary_self (h : j ≤ i) (h' : j' ≤ i) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (fiber T h) (fiber T h).base) :
    boundary T h h' h' n x = Quotient.mk' GenLoop.const := by
  induction x using Quotient.inductionOn with
  | _ γ =>
    let κ : GenLoop (Fin n) (Path (T.obj (op i)).base (T.obj (op i)).base) (Path.refl _) :=
      GenLoop.toLoops ⟨(fiberProj T h).1.comp γ.1,
        fun y hy => (congrArg (fiberProj T h).1 (γ.2 y hy)).trans (fiberProj T h).2⟩
    exact Quotient.sound ⟨ContinuousMap.MappingFiber.ofLoopMapHomotopy (restriction T h').1
      (restriction T h').2 (loopMap (restriction T h')) (fun _ _ => rfl) κ⟩

/-- The differential `d_{r+1}` of an element of `E_{r+1}^{s,s+n+1}` that comes from
`πₙ₊₁ F(s + r + 2, s)` is trivial. -/
theorem differential_eq_const (r s n : ℕ) (x : page T r s (n + 1))
    (y : HomotopyGroup (Fin (n + 1)) (fiber T (show s ≤ s + r + 2 by omega))
      (fiber T (show s ≤ s + r + 2 by omega)).base)
    (hy : basedHomotopyMap (fiberMap T _ _ (by omega) (by omega)) (n + 1) y = x.1) :
    (differential T r s n x).1 = Quotient.mk' GenLoop.const := by
  have h := boundary_fiberMap T (show s ≤ s + r + 2 by omega)
    (show s + r + 1 - r ≤ s + r + 2 by omega) (by omega) (show s - r ≤ s + 1 by omega)
    (show s + r + 1 - r ≤ s + r + 1 + 1 by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) n y
  rw [boundary_self, hy] at h
  refine h.trans (congrArg Quotient.mk' (GenLoop.ext _ _ fun z => ?_))
  exact (fiberMap T _ _ _ _).2

end ComplementaryLemmas.PointedTower

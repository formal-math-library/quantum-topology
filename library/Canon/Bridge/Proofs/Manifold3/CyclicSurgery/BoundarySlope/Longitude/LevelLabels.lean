/-
Labels of path classes by the lift of a map to the circle.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse
import Mathlib.Topology.Homotopy.Lifting

/-!
# Labels by the lift of a map to the circle

A map to the circle gives each path class from the base point the end of the lift of its image to
the line, which a loop in front moves by whole turns, as many as the degree of the loop.  A step
function on the line that drops by one each turn and is constant near the angles of a set labels
the set.

## Main definitions

* `Canon.liftEnd`

## Main results

* `Canon.exists_labelling_liftEnd`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

variable {M : Type*} [TopologicalSpace M] (G : C(M, Circle)) {x₀ : M}

/-- A lift of the image of a path computes the monodromy of the line over the circle. -/
theorem monodromy_exp_of_lift {x y : M} (γ : Path x y) (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = G (γ s)) (e : Circle.exp ⁻¹' {G x}) (he : L 0 = e) :
    (Circle.isCoveringMap_exp.monodromy ((qmk γ).map G) e : ℝ) = L 1 := by
  have key : L = Circle.isCoveringMap_exp.liftPath (γ.map G.continuous) (e : ℝ)
      ((γ.map G.continuous).source.trans e.2.symm) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext hL, he⟩
  rw [key]
  rfl

/-- The lift of the image of a path class moves along with its start. -/
theorem monodromy_exp_add {x y : M} (q : Quotient x y) (e e' : Circle.exp ⁻¹' {G x}) (k : ℤ)
    (h : (e' : ℝ) = e + 2 * π * k) :
    (Circle.isCoveringMap_exp.monodromy (q.map G) e' : ℝ) =
      Circle.isCoveringMap_exp.monodromy (q.map G) e + 2 * π * k := by
  induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (G.comp γ.toContinuousMap) (e : ℝ) (by simpa using e.2.symm)
  have hlift : ∀ s, Circle.exp (L s) = G (γ s) := congrFun hL
  rw [monodromy_exp_of_lift G γ L hlift e hL0,
    monodromy_exp_of_lift G γ ⟨fun s => L s + 2 * π * k, by fun_prop⟩ (fun s => by
      show Circle.exp (L s + 2 * π * k) = _
      rw [Circle.exp_add, hlift, mul_comm (2 * π) (k : ℝ), Circle.exp_int_mul_two_pi, mul_one])
      e' (by show L 0 + 2 * π * k = _; rw [hL0, h])]
  rfl

/-- The end of the lift of the image of a path class from a chosen angle. -/
def liftEnd (a₀ : Circle.exp ⁻¹' {G x₀}) {x : M} (p : Quotient x₀ x) : ℝ :=
  Circle.isCoveringMap_exp.monodromy (p.map G) a₀

variable {G} (a₀ : Circle.exp ⁻¹' {G x₀})

/-- The end of the lift is an angle of the image. -/
theorem exp_liftEnd {x : M} (p : Quotient x₀ x) : Circle.exp (liftEnd G a₀ p) = G x :=
  (Circle.isCoveringMap_exp.monodromy (p.map G) a₀).2

/-- A loop in front moves the end of the lift by its degree in turns. -/
theorem liftEnd_loop_trans (g : FundamentalGroup M x₀) {x : M} (p : Quotient x₀ x) :
    liftEnd G a₀ (g.toPath.trans p) = liftEnd G a₀ p + 2 * π * (windingHom G x₀ g).toAdd := by
  have htrans : ∀ {y : M} (q : Quotient x₀ x₀) (r : Quotient x₀ y),
      (q.trans r).map G = (q.map G).trans (r.map G) := fun {y} q r => by
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
    exact congrArg qmk (Path.map_trans q r G.continuous)
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop G l
  have hk : windingHom G x₀ (qmk l) = Multiplicative.ofAdd k := windingHom_of_lift G l L hL hd
  have h0 : Circle.exp (L 0) = Circle.exp (a₀ : ℝ) := by
    rw [hL, l.source]
    exact a₀.2.symm
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h0.symm
  have h1 : (Circle.isCoveringMap_exp.monodromy ((qmk l).map G) a₀ : ℝ) = a₀ + 2 * π * k := by
    rw [monodromy_exp_of_lift G l ⟨fun s => L s + m * (2 * π), by fun_prop⟩ (fun s => by
      show Circle.exp (L s + m * (2 * π)) = _
      rw [Circle.exp_add, hL, Circle.exp_int_mul_two_pi, mul_one]) a₀ hm.symm]
    show L 1 + m * (2 * π) = _
    rw [hm]
    linarith
  rw [hk, toAdd_ofAdd, liftEnd, liftEnd, htrans]
  show (Circle.isCoveringMap_exp.monodromy
    (((qmk l).map G).trans (p.map G)) a₀ : ℝ) = _
  rw [Circle.isCoveringMap_exp.monodromy_trans_apply]
  exact monodromy_exp_add G p a₀ _ k h1

/-- **Labels by a step function of the lift.**  A function on the line that drops by one each turn
and is constant near the angles of a set labels the set. -/
theorem exists_labelling_liftEnd (h : ℝ → ℤ) (hper : ∀ t (k : ℤ), h (t + 2 * π * k) = h t - k)
    {W : Set M} (hloc : ∀ x ∈ W, ∀ t, Circle.exp t = G x → ∀ᶠ s in 𝓝 t, h s = h t) :
    ∃ L : Labelling (fun g (n : ℤ) => (windingHom G x₀ g).toAdd + n) W,
      ∀ x hx p, L.toFun x hx p = h (liftEnd G a₀ p) := by
  refine ⟨{
    toFun := fun x _ p => h (liftEnd G a₀ p)
    map_loop := fun x _ g p => ?_
    map_path := fun x y hx hy p η hη => ?_ }, fun _ _ _ => rfl⟩
  · rw [liftEnd_loop_trans, hper, map_inv, toAdd_inv]
    ring
  · have hsplit : (p.trans (qmk η)).map G = (p.map G).trans ((qmk η).map G) := by
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      exact congrArg qmk (Path.map_trans p η G.continuous)
    set e := Circle.isCoveringMap_exp.monodromy (p.map G) a₀
    obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      (G.comp η.toContinuousMap) (e : ℝ) (by simpa using e.2.symm)
    have hlift : ∀ s, Circle.exp (L s) = G (η s) := congrFun hL
    have hconst : IsLocallyConstant fun s => h (L s) :=
      IsLocallyConstant.iff_eventually_eq _ |>.2 fun s =>
        L.continuous.continuousAt.eventually (hloc (η s) (hη s) (L s) (hlift s))
    rw [liftEnd, liftEnd, hsplit, Circle.isCoveringMap_exp.monodromy_trans_apply,
      monodromy_exp_of_lift G η L hlift e hL0, ← hL0]
    exact hconst.apply_eq_of_preconnectedSpace 1 0

end Canon

end

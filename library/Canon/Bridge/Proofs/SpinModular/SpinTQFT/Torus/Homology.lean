/-
Homomorphisms on the first homology of the three torus.
-/
import Canon.Other.Proofs.Lemmas.Topology.CircleHom
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Pi

/-!
# Homomorphisms on the first homology of the three torus

A homomorphism on the first homology of a space homeomorphic to a product of three circles is
known from its values on the three axes.  On a straight loop that runs `a` and `b` times, zero or
one, along the first two circles and once along the third it is the sum of the values on these
axes.

## Main definitions

* `Canon.ThreeTorus.axis`: the three axes.
* `Canon.ThreeTorus.lineLoop`: the straight loops.

## Main results

* `Canon.ThreeTorus.apply_lineLoop`
* `Canon.ThreeTorus.addMonoidHom_ext_axes`
-/

noncomputable section

open Function
open scoped ContinuousMap

namespace Canon.ThreeTorus

/-- The product of three circles. -/
abbrev Circles : Type := (Circle × Circle) × Circle

/-- One factor of a straight loop: translated by `p`, run once or not at all. -/
def line (a : Bool) (p : Circle) : C(Circle, Circle) :=
  ⟨fun z => if a then p * z else p, by cases a <;> simp <;> fun_prop⟩

/-- The straight loop through `p` that runs along the first two circles as told by `a` and `b` and
along the third by `c`. -/
def lineLoop (a b c : Bool) (p : Circles) : C(Circle, Circles) :=
  ((line a p.1.1).prodMk (line b p.1.2)).prodMk (line c p.2)

/-- The axis numbered `i`. -/
def axis : Fin 3 → C(Circle, Circles) :=
  ![lineLoop true false false 1, lineLoop false true false 1, lineLoop false false true 1]

theorem homotopic_line (a : Bool) (p : Circle) : (line a p).Homotopic (line a 1) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective p
  refine ⟨⟨⟨fun y => if a then Circle.exp ((1 - (y.1 : ℝ)) * t) * y.2
    else Circle.exp ((1 - (y.1 : ℝ)) * t), by cases a <;> simp <;> fun_prop⟩, ?_, ?_⟩⟩
  · intro z; cases a <;> simp [line]
  · intro z; cases a <;> simp [line]

theorem homotopic_lineLoop (a b c : Bool) (p : Circles) :
    (lineLoop a b c p).Homotopic (lineLoop a b c 1) :=
  ((homotopic_line a p.1.1).prodMk (homotopic_line b p.1.2)).prodMk (homotopic_line c p.2)

theorem lineLoop_false : lineLoop false false false 1 = ContinuousMap.const Circle 1 :=
  ContinuousMap.ext fun _ => rfl

variable {X : Type} [TopologicalSpace X] {G : Type*} [AddCommGroup G]

/-- The value on a straight loop is the sum of the values on its axes. -/
theorem apply_lineLoop (h : singularHomology 1 X →+ G) (f : C(Circles, X)) (a b c : Bool)
    (p : Circles) :
    h (closedCurveClass (f.comp (lineLoop a b c p))) =
      (if a then h (closedCurveClass (f.comp (axis 0))) else 0) +
        (if b then h (closedCurveClass (f.comp (axis 1))) else 0) +
          if c then h (closedCurveClass (f.comp (axis 2))) else 0 := by
  have hp : closedCurveClass (f.comp (lineLoop a b c p)) =
      closedCurveClass (f.comp (lineLoop a b c 1)) :=
    closedCurveClass_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl f).comp (homotopic_lineLoop a b c p))
  have h0 : closedCurveClass (f.comp (lineLoop false false false 1)) = 0 := by
    rw [lineLoop_false, show f.comp (ContinuousMap.const Circle 1) =
      ContinuousMap.const Circle (f 1) from rfl, closedCurveClass_const]
  have h1 : ∀ a b c, closedCurveClass (f.comp (lineLoop a b c 1)) =
      closedCurveClass (f.comp (lineLoop a b false 1)) +
        closedCurveClass (f.comp (lineLoop false false c 1)) := fun a b c => by
    rw [lineLoop, closedCurveClass_comp_prodMk]
    refine congrArg₂ (· + ·) (congrArg closedCurveClass (ContinuousMap.ext fun z => ?_))
      (congrArg closedCurveClass (ContinuousMap.ext fun z => ?_))
    · cases c <;> simp [lineLoop, line]
    · cases a <;> cases b <;> simp [lineLoop, line]
  have h2 : ∀ a b, closedCurveClass (f.comp (lineLoop a b false 1)) =
      closedCurveClass (f.comp (lineLoop a false false 1)) +
        closedCurveClass (f.comp (lineLoop false b false 1)) := fun a b => by
    let g : C(Circle × Circle, X) :=
      f.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
    rw [show f.comp (lineLoop a b false 1) = g.comp ((line a 1).prodMk (line b 1)) from rfl,
      closedCurveClass_comp_prodMk]
    refine congrArg₂ (· + ·) (congrArg closedCurveClass (ContinuousMap.ext fun z => ?_))
      (congrArg closedCurveClass (ContinuousMap.ext fun z => ?_))
    · cases a <;> cases b <;> simp [lineLoop, line, g]
    · cases a <;> cases b <;> simp [lineLoop, line, g]
  rw [hp, h1, h2, map_add, map_add]
  cases a <;> cases b <;> cases c <;> simp [axis, h0]

/-- **Homomorphisms on the first homology are known from the axes.** -/
theorem addMonoidHom_ext_axes (e : Circles ≃ₜ X) {h h' : singularHomology 1 X →+ G}
    (H : ∀ i, h (closedCurveClass ((e : C(Circles, X)).comp (axis i))) =
      h' (closedCurveClass ((e : C(Circles, X)).comp (axis i)))) : h = h' := by
  refine addMonoidHom_ext_closedCurveClass fun γ => ?_
  let c : C(Circle, Circles) := (e.symm : C(X, Circles)).comp γ
  let c₁ : C(Circle, Circle) := ⟨fun z => (c z).1.1, by fun_prop⟩
  let c₂ : C(Circle, Circle) := ⟨fun z => (c z).1.2, by fun_prop⟩
  let c₃ : C(Circle, Circle) := ⟨fun z => (c z).2, by fun_prop⟩
  have hγ : γ = (e : C(Circles, X)).comp ((c₁.prodMk c₂).prodMk c₃) :=
    ContinuousMap.ext fun z => (e.apply_symm_apply (γ z)).symm
  let g (q : Circle) : C(Circle × Circle, X) :=
    (e : C(Circles, X)).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ q))
  have hs : ∀ h : singularHomology 1 X →+ G, h (closedCurveClass γ) =
      h (closedCurveClass ((g (c₃ 1)).comp (c₁.prodMk (ContinuousMap.const _ (c₂ 1))))) +
      h (closedCurveClass ((g (c₃ 1)).comp ((ContinuousMap.const _ (c₁ 1)).prodMk c₂))) +
      h (closedCurveClass ((e : C(Circles, X)).comp
        ((ContinuousMap.const _ (c₁ 1, c₂ 1)).prodMk c₃))) := fun h => by
    rw [hγ, closedCurveClass_comp_prodMk, map_add]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [← map_add, ← closedCurveClass_comp_prodMk]
    rfl
  -- each part is an image of a loop of one circle
  have key : ∀ (k : C(Circle, X)) (i : Fin 3),
      closedCurveClass k = closedCurveClass ((e : C(Circles, X)).comp (axis i)) →
      ∀ d : C(Circle, Circle), h (closedCurveClass (k.comp d)) = h' (closedCurveClass (k.comp d)) :=
    fun k i hk d => by
    have := DFunLike.congr_fun (addMonoidHom_ext_circle
      (u := h.comp (singularHomologyMap 1 k)) (v := h'.comp (singularHomologyMap 1 k)) (by
        simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
          ContinuousMap.comp_id, hk]
        exact H i)) (closedCurveClass d)
    simpa only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] using this
  have hax : ∀ (a b c : Bool) (p : Circles) (i : Fin 3), axis i = lineLoop a b c 1 →
      closedCurveClass ((e : C(Circles, X)).comp (lineLoop a b c p)) =
        closedCurveClass ((e : C(Circles, X)).comp (axis i)) := fun a b c p i hi => by
    rw [hi]
    exact closedCurveClass_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl _).comp (homotopic_lineLoop a b c p))
  rw [hs h, hs h']
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Eq.trans (congrArg (fun x => h (closedCurveClass x)) ?_) ((key _ 0 (hax true false false
      ((1, c₂ 1), c₃ 1) 0 rfl) c₁).trans (congrArg (fun x => h' (closedCurveClass x)) ?_)) <;>
      exact ContinuousMap.ext fun z => by simp [lineLoop, line, g]
  · refine Eq.trans (congrArg (fun x => h (closedCurveClass x)) ?_) ((key _ 1 (hax false true false
      ((c₁ 1, 1), c₃ 1) 1 rfl) c₂).trans (congrArg (fun x => h' (closedCurveClass x)) ?_)) <;>
      exact ContinuousMap.ext fun z => by simp [lineLoop, line, g]
  · refine Eq.trans (congrArg (fun x => h (closedCurveClass x)) ?_) ((key _ 2 (hax false false true
      ((c₁ 1, c₂ 1), 1) 2 rfl) c₃).trans (congrArg (fun x => h' (closedCurveClass x)) ?_)) <;>
      exact ContinuousMap.ext fun z => by simp [lineLoop, line]

end Canon.ThreeTorus

end

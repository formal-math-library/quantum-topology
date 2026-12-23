/-
A raw code marked on a plane diagram is planar.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.Raw.Drawing.Planar

/-!
# Raw codes marked on a plane diagram are planar

A marking places the darts of a raw code on a plane diagram (`Diagram.RawPD.IsMarking`).  If an
oriented raw code `(P, o)` carries a marking on a plane diagram, then `P` satisfies Euler's
formula for the sphere: `P.IsPlanar`.

## Main definitions and results

* `Diagram.RawPD.IsMarking`: the conditions on a marking.
* `Diagram.RawPD.IsMarking.exists_complexDrawing`: the plane diagram as a drawing of the raw code.
* `Diagram.RawPD.IsMarking.isPlanar`: a marked raw code is planar.

The plane diagram, seen in the complex plane, is a drawing of the raw code in the sense of
`Diagram.RawPD.ComplexDrawing`, and raw codes with a drawing are planar
(`Diagram.RawPD.ComplexDrawing.isPlanar`): the winding numbers of the flows on the code about the
points of the faces are face potentials.  The Jordan curve theorem is not used.
-/

open Set ComplexCurve

namespace Diagram

/-- The Euclidean plane as the complex plane: the point `(x, y)` is the number `x + y i`. -/
noncomputable def planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight Complex.I

theorem planeToComplex_re (v : EuclideanSpace ℝ (Fin 2)) : (planeToComplex v).re = v 0 := by
  simp [planeToComplex]

theorem planeToComplex_im (v : EuclideanSpace ℝ (Fin 2)) : (planeToComplex v).im = v 1 := by
  simp [planeToComplex]

theorem planeToComplex_injective : Function.Injective planeToComplex := by
  intro u v h
  have h0 : u 0 = v 0 := by rw [← planeToComplex_re, ← planeToComplex_re, h]
  have h1 : u 1 = v 1 := by rw [← planeToComplex_im, ← planeToComplex_im, h]
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The determinant of two plane vectors is the determinant of the two complex numbers. -/
theorem cross_planeToComplex (u v : EuclideanSpace ℝ (Fin 2)) :
    cross (planeToComplex u) (planeToComplex v) = planeDet u v := by
  simp only [cross, planeDet, planeToComplex_re, planeToComplex_im]

namespace RawPD

variable {k : ℕ}

/-- The functions `comp` and `par` place the darts of the raw code `P` on the plane diagram `D`: the
dart `d` sits at the point of parameter `par d` of the component `comp d`, which is a crossing of
`D`, and `d` is one of the two ends at that crossing of the branch through this parameter.  The
conditions, in the order in which they are written:

* the two darts of a strand through a crossing of `P` sit at the same parameter point;
* the darts `(c, 0)` and `(c, 1)` sit at the two different parameter points of one crossing of `D`;
* the strand through `(c, 1)` is the overcrossing of `P` exactly when the branch of `D` at the
  parameter of `(c, 1)` is the chosen one;
* the four darts at `c`, in their order `0`, `1`, `2`, `3`, leave the crossing counterclockwise,
  where a dart `d` leaves along the tangent vector of its branch if `o.out d` is true and against
  it otherwise: the tangent vectors at `(c, 0)` and `(c, 1)` form a positive pair exactly when
  these two darts are directed alike;
* the crossings of `P` correspond bijectively to the crossings of `D`;
* if the curve runs out of a crossing along the dart `d`, the first crossing that it meets
  afterwards is met at the parameter point of the dart `P.edge d`;
* the loops of `P` are as many as the components of `D` that pass through no crossing. -/
def IsMarking (P : RawPD) (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k)
    (par : P.Dart → ℝ) : Prop :=
  (∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d) ∧
    (∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1))) ∧
    (∀ c, P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1))) ∧
    (∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0))) (deriv (D (comp (c, 1))) (par (c, 1)))) ∧
    Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings ∧
    (∀ d, o.out d = true → ∃ δ > 0,
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
        ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings) ∧
    P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings}

variable {P : RawPD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The four darts at a crossing sit at two parameter points: the darts `0`, `2` at one of them and
the darts `1`, `3` at the other. -/
theorem IsMarking.dart_cases (h : P.IsMarking o D comp par) (c : P.Crossing) (i : ZMod 4) :
    (comp (c, i) = comp (c, 0) ∧ par (c, i) = par (c, 0) ∧ (i = 0 ∨ i = 2)) ∨
      (comp (c, i) = comp (c, 1) ∧ par (c, i) = par (c, 1) ∧ (i = 1 ∨ i = 3)) := by
  have h0 := h.1 (c, 0)
  have h1 := h.1 (c, 1)
  fin_cases i
  · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  · exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
  · exact Or.inl ⟨h0.1, h0.2, Or.inr rfl⟩
  · exact Or.inr ⟨h1.1, h1.2, Or.inr rfl⟩

/-- Every dart sits over the crossing point of its crossing. -/
theorem IsMarking.apply_dart_eq (h : P.IsMarking o D comp par) (d : P.Dart) :
    D (comp d) (par d) = D (comp (d.1, 0)) (par (d.1, 0)) := by
  obtain ⟨c, i⟩ := d
  rcases h.dart_cases c i with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact (h.2.1 c).1.symm

/-- The place of a dart is a crossing of the diagram. -/
theorem IsMarking.mem_crossings (h : P.IsMarking o D comp par) (d : P.Dart) :
    D (comp d) (par d) ∈ D.crossings := by
  rw [h.apply_dart_eq]
  exact h.2.2.2.2.1.mapsTo (mem_univ _)

/-- Two darts at the same parameter point are equal or opposite. -/
theorem IsMarking.eq_or_eq_opp (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hs : SameParam (comp d) (comp d') (par d) (par d')) : d' = d ∨ d' = P.opp d := by
  have himg : D (comp (d.1, 0)) (par (d.1, 0)) = D (comp (d'.1, 0)) (par (d'.1, 0)) := by
    rw [← h.apply_dart_eq d, ← h.apply_dart_eq d']
    exact D.apply_eq_of_sameParam hs
  have hc : d.1 = d'.1 := h.2.2.2.2.1.injOn (mem_univ _) (mem_univ _) himg
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := hc
  have hne := (h.2.1 c).2
  have key : ∀ i j : ZMod 4, (i = 0 ∨ i = 2) → (j = 0 ∨ j = 2) → j = i ∨ j = i + 2 := by decide
  have key' : ∀ i j : ZMod 4, (i = 1 ∨ i = 3) → (j = 1 ∨ j = 3) → j = i ∨ j = i + 2 := by decide
  rcases h.dart_cases c i with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases h.dart_cases c j with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  · rcases key i j a3 b3 with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e]; rfl)
  · rw [a1, a2, b1, b2] at hs
    exact absurd hs hne
  · rw [a1, a2, b1, b2] at hs
    exact absurd hs.symm hne
  · rcases key' i j a3 b3 with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e]; rfl)

/-- A dart and the next dart counterclockwise sit at the two parameter points of their crossing,
and the product of their signs is the product of the signs of the darts `0` and `1` if the first
of them lies on the strand of the dart `0`, and the opposite otherwise. -/
theorem IsMarking.rot_cases (h : P.IsMarking o D comp par) (d : P.Dart) :
    (comp d = comp (d.1, 0) ∧ par d = par (d.1, 0) ∧ comp (P.rot d) = comp (d.1, 1) ∧
        par (P.rot d) = par (d.1, 1) ∧
          o.sgn d * o.sgn (P.rot d) = o.sgn (d.1, 0) * o.sgn (d.1, 1)) ∨
      (comp d = comp (d.1, 1) ∧ par d = par (d.1, 1) ∧ comp (P.rot d) = comp (d.1, 0) ∧
        par (P.rot d) = par (d.1, 0) ∧
          o.sgn d * o.sgn (P.rot d) = -(o.sgn (d.1, 0) * o.sgn (d.1, 1))) := by
  obtain ⟨c, i⟩ := d
  have h0 := h.1 (c, 0)
  have h1 := h.1 (c, 1)
  have s0 : o.sgn (c, 2) = -o.sgn (c, 0) := o.sgn_opp (c, 0)
  have s1 : o.sgn (c, 3) = -o.sgn (c, 1) := o.sgn_opp (c, 1)
  fin_cases i
  · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine Or.inr ⟨rfl, rfl, h0.1, h0.2, ?_⟩
    change o.sgn (c, 1) * o.sgn (c, 2) = _
    rw [s0]
    ring
  · refine Or.inl ⟨h0.1, h0.2, h1.1, h1.2, ?_⟩
    change o.sgn (c, 2) * o.sgn (c, 3) = _
    rw [s0, s1]
    ring
  · refine Or.inr ⟨h1.1, h1.2, rfl, rfl, ?_⟩
    change o.sgn (c, 3) * o.sgn (c, 0) = _
    rw [s1]
    ring

/-- The signs of the darts `0` and `1` of a crossing and the determinant of the tangent vectors of
their branches have a positive product. -/
theorem IsMarking.sgn_mul_sgn_mul_planeDet_pos (h : P.IsMarking o D comp par) (c : P.Crossing) :
    0 < o.sgn (c, 0) * o.sgn (c, 1) *
      planeDet (deriv (D (comp (c, 0))) (par (c, 0))) (deriv (D (comp (c, 1))) (par (c, 1))) := by
  have hne := D.planeDet_deriv_ne_zero (h.2.1 c).1 (h.2.1 c).2
  have h4 := h.2.2.2.1 c
  by_cases heq : o.out (c, 0) = o.out (c, 1)
  · have hs : o.sgn (c, 0) * o.sgn (c, 1) = 1 := by
      have : o.sgn (c, 0) = o.sgn (c, 1) := by
        unfold Orientation.sgn
        rw [heq]
      rw [this]
      exact o.sgn_mul_self _
    rw [hs, one_mul]
    exact h4.1 heq
  · have hs : o.sgn (c, 0) * o.sgn (c, 1) = -1 := by
      unfold Orientation.sgn
      cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;> simp_all
    rw [hs]
    have hlt : planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
        (deriv (D (comp (c, 1))) (par (c, 1))) < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hpos => heq (h4.2 hpos)) hne
    linarith

/-- A marking of the darts of a code on a plane diagram makes the diagram, seen in the complex
plane, a drawing of the code: the curves of the drawing are the components of the diagram, their
velocities are the derivatives, and the darts sit on the components and at the parameters of the
marking. -/
theorem IsMarking.exists_complexDrawing (h : P.IsMarking o D comp par) :
    ∃ A : P.ComplexDrawing o k, (∀ i t, A.curve i t = planeToComplex (D i t)) ∧
      (∀ i t, A.velocity i t = planeToComplex (deriv (D i) t)) ∧ A.comp = comp ∧ A.par = par := by
  choose! δ hδ using h.2.2.2.2.2.1
  have hD : ∀ i t, HasDerivAt (D i) (deriv (D i) t) t := fun i t =>
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt
  refine ⟨
    { curve := fun i t => planeToComplex (D i t)
      velocity := fun i t => planeToComplex (deriv (D i) t)
      comp := comp
      par := par
      step := δ
      hasDerivAt := fun i t => planeToComplex.hasFDerivAt.comp_hasDerivAt t (hD i t)
      continuous_velocity := fun i =>
        planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp))
      velocity_ne_zero := fun i t h0 => D.deriv_ne_zero i t
        (planeToComplex_injective (h0.trans (map_zero planeToComplex).symm))
      periodic := fun i t => congrArg planeToComplex (D.periodic i t)
      periodic_velocity := fun i t => congrArg planeToComplex
        (D.deriv_eq_of_sameParam ⟨rfl, 1, by push_cast; ring⟩)
      comp_opp := fun d => (h.1 d).1
      par_opp := fun d => (h.1 d).2
      curve_rot := fun d => congrArg planeToComplex
        ((h.apply_dart_eq (P.rot d)).trans (h.apply_dart_eq d).symm)
      sameParam_of_curve_eq := ?_
      not_sameParam_rot := ?_
      cross_pos := ?_
      step_pos := fun d hd => (hδ d hd).1
      sameParam_edge := fun d hd => (hδ d hd).2.1
      simple_of_mem := ?_
      eq_of_sameParam := ?_ }, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  · intro d i s heq
    have heq' : D i s = D (comp (d.1, 0)) (par (d.1, 0)) :=
      (planeToComplex_injective heq).trans (h.apply_dart_eq d)
    have hor := D.sameParam_or_sameParam (h.2.1 d.1).1 heq' (h.2.1 d.1).2
    rcases h.rot_cases d with ⟨e1, e2, e3, e4, -⟩ | ⟨e1, e2, e3, e4, -⟩
    · rw [e1, e2, e3, e4]
      exact hor
    · rw [e1, e2, e3, e4]
      exact hor.symm
  · intro d
    rcases h.rot_cases d with ⟨e1, e2, e3, e4, -⟩ | ⟨e1, e2, e3, e4, -⟩
    · rw [e1, e2, e3, e4]
      exact (h.2.1 d.1).2
    · rw [e1, e2, e3, e4]
      exact fun hs => (h.2.1 d.1).2 hs.symm
  · intro d
    have hpos := h.sgn_mul_sgn_mul_planeDet_pos d.1
    rw [cross_real_mul_left, cross_real_mul_right, cross_planeToComplex, ← mul_assoc]
    rcases h.rot_cases d with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩
    · rw [e1, e2, e3, e4, e5]
      exact hpos
    · rw [e1, e2, e3, e4, e5, planeDet_swap]
      linarith
  · intro d hd θ hθ i s heq
    by_contra hne
    have heq' : D i s = D (comp d) (par d + θ) := planeToComplex_injective heq
    exact (hδ d hd).2.2 θ hθ (heq' ▸ D.mem_crossings heq' hne)
  · intro d d' hd hd' hs
    rcases h.eq_or_eq_opp hs with rfl | rfl
    · rfl
    · rw [o.out_opp, hd] at hd'
      exact absurd hd' (by simp)

/-- **A raw code marked on a plane diagram is planar**: a marking of the darts of a raw code on a
plane diagram makes the diagram a drawing of the code in the complex plane. -/
theorem IsMarking.isPlanar (h : P.IsMarking o D comp par) : P.IsPlanar := by
  obtain ⟨A, -⟩ := h.exists_complexDrawing
  exact A.isPlanar

end RawPD

end Diagram

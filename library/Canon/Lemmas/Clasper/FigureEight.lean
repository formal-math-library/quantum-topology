/-
Curve systems in normed spaces, frames in Euclidean 3-space, single closed curves, the
figure-eight family, and concentric circles in the plane.
-/
import Canon.Clasper.CurveSystem
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Vassiliev.FigureEightCurve
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Examples of curve systems: the figure-eight family and concentric circles

In a normed space the velocity and the drift of a curve system are ordinary derivatives, and in
Euclidean `3`-space with its standard orientation a frame is positive exactly when its
determinant is.  With these facts the family `t ↦ (cos t, sin 2t, u sin t)` of
`Canon.Lemmas.Vassiliev.FigureEightCurve` is read as a family of curve systems with one closed
curve: it is smooth, its members are immersed, only the member at `u = 0` has a double point, and
there the two velocities and the velocity of separation form a positively oriented basis.

The last section is about the plane: two concentric circles form a link with two components,
which is homotopic but not equivalent to the same circles with their labels exchanged, because
no homeomorphism of the plane exchanges two concentric circles.
-/

open scoped Manifold ContDiff
open Set Module

namespace Clasper

variable {a c k : ℕ}

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a normed space the velocity of a closed curve of a curve system is its derivative. -/
theorem velocity_inr_eq_deriv (S : CurveParam a c → F) (j : Fin c) (s : ℝ) :
    velocity 𝓘(ℝ, F) S (Sum.inr (j, s)) = deriv (fun t => S (Sum.inr (j, t))) s := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun t => S (Sum.inr (j, t))) s =
      fderiv ℝ (fun t => S (Sum.inr (j, t))) s := mfderiv_eq_fderiv
  rw [← fderiv_apply_one_eq_deriv, velocity_inr, h]
  rfl

/-- In a normed space the drift of a point of a family of curve systems is a derivative. -/
theorem drift_eq_deriv (G : (Fin k → ℝ) → CurveParam a c → F) (u : Fin k → ℝ) (l : Fin k)
    (x : CurveParam a c) :
    drift 𝓘(ℝ, F) G u l x = deriv (fun s => G (Function.update u l s) x) (u l) := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => G (Function.update u l s) x) (u l) =
      fderiv ℝ (fun s => G (Function.update u l s) x) (u l) := mfderiv_eq_fderiv
  rw [← fderiv_apply_one_eq_deriv]
  unfold drift
  rw [h]
  rfl

end NormedSpace

/-- A system of closed curves in a manifold without boundary sits properly in it. -/
theorem isProper_of_boundaryless {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] (S : CurveParam 0 c → M) :
    IsProper I S :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun j s => by
    rw [ModelWithCorners.interior_eq_univ]
    trivial⟩

/-- Three vectors of Euclidean `3`-space are a basis with the orientation of the standard basis
exactly when their determinant with respect to the standard basis is positive. -/
theorem exists_basis_orientation_eq_iff (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :
    (∃ (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3))),
      (∀ i, b i = v (Fin.cast h i)) ∧ b.orientation =
        Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr hfin.symm)
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v := by
  constructor
  · rintro ⟨h, b, hb, hor⟩
    have hb' : ((b.reindex (finCongr h) : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) = v := by
      funext i
      rw [Basis.reindex_apply, hb]
      rfl
    have hor' : (b.reindex (finCongr h)).orientation =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
      rw [Basis.orientation_reindex, hor]
      exact (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr hfin.symm)).symm_apply_apply _
    have h1 := (Basis.orientation_eq_iff_det_pos _ _).1 hor'.symm
    rw [hb'] at h1
    exact h1
  · intro hdet
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2
      (IsUnit.mk0 _ hdet.ne')
    have hb' : ((Basis.mk hli hsp.ge : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) = v := Basis.coe_mk hli hsp.ge
    refine ⟨hfin, (Basis.mk hli hsp.ge).reindex (finCongr hfin.symm), fun i => ?_, ?_⟩
    · rw [Basis.reindex_apply, hb']
      rfl
    · rw [Basis.orientation_reindex]
      congr 1
      symm
      rw [Basis.orientation_eq_iff_det_pos, hb']
      exact hdet

/-- In Euclidean `3`-space with its standard orientation, three vectors form a positively
oriented basis exactly when their determinant with respect to the standard basis is positive. -/
theorem isPositiveFrame_euclidean_iff (p : EuclideanSpace ℝ (Fin 3))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame (Manifold.Orientation.euclidean 3) p v ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v :=
  exists_basis_orientation_eq_iff v finrank_euclideanSpace_fin

/-- The determinant of three vectors of Euclidean `3`-space with respect to the standard basis,
in coordinates. -/
theorem det_basisFun_eq (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v =
      v 0 0 * v 1 1 * v 2 2 - v 0 0 * v 2 1 * v 1 2 - v 1 0 * v 0 1 * v 2 2 +
        v 1 0 * v 2 1 * v 0 2 + v 2 0 * v 0 1 * v 1 2 - v 2 0 * v 1 1 * v 0 2 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

/-! ### The figure-eight family -/

/-- The figure-eight family as a family of curve systems with one closed curve and no arcs:
the member at `u` is the curve `t ↦ (cos t, sin 2t, u 0 * sin t)`. -/
noncomputable def figureEightFamily (u : Fin 1 → ℝ) : CurveParam 0 1 → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun p => p.1.elim0) (fun p => Vassiliev.figureEight (u 0) p.2)

/-- The first parameter `π/2` of the double point of the figure-eight curve. -/
noncomputable def figureEightA : Fin 1 → CurveParam 0 1 := fun _ => Sum.inr (0, Real.pi / 2)

/-- The second parameter `3π/2` of the double point of the figure-eight curve. -/
noncomputable def figureEightB : Fin 1 → CurveParam 0 1 := fun _ => Sum.inr (0, 3 * Real.pi / 2)

/-- The value of a member of the figure-eight family at a parameter. -/
theorem figureEightFamily_inr (u : Fin 1 → ℝ) (p : Fin 1 × ℝ) :
    figureEightFamily u (Sum.inr p) = Vassiliev.figureEight (u 0) p.2 := rfl

/-- The figure-eight family is smooth in the parameter of the family and of the curve. -/
theorem contMDiff_figureEightFamily (j : Fin 1) :
    ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun p : (Fin 1 → ℝ) × ℝ => figureEightFamily p.1 (Sum.inr (j, p.2)) := by
  have h0 : ContDiff ℝ ∞ fun p : (Fin 1 → ℝ) × ℝ => (p.1 0, p.2) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContMDiff 𝓘(ℝ, (Fin 1 → ℝ) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : (Fin 1 → ℝ) × ℝ => Vassiliev.figureEight (p.1 0) p.2 :=
    (Vassiliev.contDiff_figureEight.comp h0).contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
  exact h1

/-- The velocity of a member of the figure-eight family. -/
theorem velocity_figureEightFamily (u : Fin 1 → ℝ) (j : Fin 1) (t : ℝ) :
    velocity (𝓡 3) (figureEightFamily u) (Sum.inr (j, t)) =
      deriv (Vassiliev.figureEight (u 0)) t :=
  velocity_inr_eq_deriv _ j t

/-- The members of the figure-eight family have nowhere vanishing velocity. -/
theorem velocity_figureEightFamily_ne_zero (u : Fin 1 → ℝ) (x : CurveParam 0 1) :
    velocity (𝓡 3) (figureEightFamily u) x ≠ 0 := by
  rcases x with p | p
  · exact p.1.elim0
  · rw [velocity_figureEightFamily]
    exact Vassiliev.deriv_figureEight_ne_zero _ _

/-- The drift of a point of the figure-eight family is vertical. -/
theorem drift_figureEightFamily (u : Fin 1 → ℝ) (l : Fin 1) (j : Fin 1) (t : ℝ) :
    drift (𝓡 3) figureEightFamily u l (Sum.inr (j, t)) = !₂[0, 0, Real.sin t] := by
  rw [drift_eq_deriv]
  have h : (fun s => figureEightFamily (Function.update u l s) (Sum.inr (j, t))) =
      fun s => Vassiliev.figureEight s t := by
    funext s
    rw [figureEightFamily_inr]
    have hl : l = 0 := Subsingleton.elim _ _
    rw [hl, Function.update_self]
  rw [h]
  exact (Vassiliev.hasDerivAt_figureEight_left _ t).deriv

/-- The coincidences of the members of the figure-eight family: only the member at `0` has a
double point, at the parameters `π/2` and `3π/2`. -/
theorem figureEightFamily_eq_iff (u : Fin 1 → ℝ) (x y : CurveParam 0 1) :
    figureEightFamily u x = figureEightFamily u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (figureEightA l) ∧ SameParam y (figureEightB l)) ∨
        (SameParam x (figureEightB l) ∧ SameParam y (figureEightA l))) := by
  rcases x with p | ⟨j, s⟩
  · exact p.1.elim0
  rcases y with q | ⟨j', t⟩
  · exact q.1.elim0
  have hj : j = j' := Subsingleton.elim _ _
  subst hj
  rw [figureEightFamily_inr, figureEightFamily_inr, Vassiliev.figureEight_eq_iff]
  simp only [figureEightA, figureEightB, sameParam_inr_inr, true_and,
    Subsingleton.elim _ (0 : Fin 1), Fin.exists_fin_one, exists_and_left, exists_and_right]

/-- The determinant of the frame of the figure-eight family at its double point: the velocities
`(-1, -2, 0)` and `(1, -2, 0)` of the two branches and `r` times the vertical unit vector. -/
theorem det_figureEight_frame (r : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![(!₂[-1, -2, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, -2, 0], !₂[0, 0, r]] = 4 * r := by
  rw [det_basisFun_eq]
  simp
  ring

/-- The frame of the figure-eight family at its double point. -/
theorem figureEight_frame_eq (u : Fin 1 → ℝ) (l : Fin 1) :
    ![velocity (𝓡 3) (figureEightFamily u) (figureEightA l),
      velocity (𝓡 3) (figureEightFamily u) (figureEightB l),
      drift (𝓡 3) figureEightFamily u l (figureEightA l) -
        drift (𝓡 3) figureEightFamily u l (figureEightB l)] =
    ![(!₂[-1, -2, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, -2, 0], !₂[0, 0, 2]] := by
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hd : (!₂[0, 0, Real.sin (Real.pi / 2)] : EuclideanSpace ℝ (Fin 3)) -
      !₂[0, 0, Real.sin (3 * Real.pi / 2)] = !₂[0, 0, 2] := by
    rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp
    norm_num
  simp only [figureEightA, figureEightB, velocity_figureEightFamily, drift_figureEightFamily,
    Vassiliev.deriv_figureEight_pi_div_two, Vassiliev.deriv_figureEight_three_pi_div_two, hd]

/-- At the double point of the figure-eight family the two velocities and the velocity of
separation form a positively oriented basis. -/
theorem isPositiveFrame_figureEightFamily (u : Fin 1 → ℝ) (l : Fin 1) :
    IsPositiveFrame (Manifold.Orientation.euclidean 3) (figureEightFamily u (figureEightA l))
      ![velocity (𝓡 3) (figureEightFamily u) (figureEightA l),
        velocity (𝓡 3) (figureEightFamily u) (figureEightB l),
        drift (𝓡 3) figureEightFamily u l (figureEightA l) -
          drift (𝓡 3) figureEightFamily u l (figureEightB l)] := by
  rw [isPositiveFrame_euclidean_iff, figureEight_frame_eq, det_figureEight_frame]
  norm_num

/-- The drift of a point of the figure-eight family run backwards. -/
theorem drift_figureEightFamily_neg (u : Fin 1 → ℝ) (l : Fin 1) (j : Fin 1) (t : ℝ) :
    drift (𝓡 3) (fun u => figureEightFamily (-u)) u l (Sum.inr (j, t)) =
      !₂[0, 0, -Real.sin t] := by
  rw [drift_eq_deriv]
  have h : (fun s => figureEightFamily (-Function.update u l s) (Sum.inr (j, t))) =
      fun s => Vassiliev.figureEight (-s) t := by
    funext s
    rw [figureEightFamily_inr]
    have hl : l = 0 := Subsingleton.elim _ _
    rw [hl, Pi.neg_apply, Function.update_self]
  rw [h]
  have h1 := (Vassiliev.hasDerivAt_figureEight_left (-(u l)) t).scomp (u l) (hasDerivAt_neg (u l))
  have h2 : ((-1 : ℝ) • (!₂[0, 0, Real.sin t] : EuclideanSpace ℝ (Fin 3))) =
      !₂[0, 0, -Real.sin t] := by
    ext i
    fin_cases i <;> simp
  rw [h2] at h1
  exact h1.deriv

/-- The frame of the figure-eight family run backwards, at its double point. -/
theorem figureEight_frame_neg_eq (l : Fin 1) :
    ![velocity (𝓡 3) (figureEightFamily (-0)) (figureEightA l),
      velocity (𝓡 3) (figureEightFamily (-0)) (figureEightB l),
      drift (𝓡 3) (fun u => figureEightFamily (-u)) 0 l (figureEightA l) -
        drift (𝓡 3) (fun u => figureEightFamily (-u)) 0 l (figureEightB l)] =
    ![(!₂[-1, -2, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, -2, 0], !₂[0, 0, -2]] := by
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hd : (!₂[0, 0, -Real.sin (Real.pi / 2)] : EuclideanSpace ℝ (Fin 3)) -
      !₂[0, 0, -Real.sin (3 * Real.pi / 2)] = !₂[0, 0, -2] := by
    rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp
    norm_num
  simp only [figureEightA, figureEightB, velocity_figureEightFamily, drift_figureEightFamily_neg,
    Vassiliev.deriv_figureEight_pi_div_two, Vassiliev.deriv_figureEight_three_pi_div_two, hd]

/-- The frame of the figure-eight family run backwards is not positively oriented. -/
theorem not_isPositiveFrame_figureEight_neg (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsPositiveFrame (Manifold.Orientation.euclidean 3) p
      ![(!₂[-1, -2, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, -2, 0], !₂[0, 0, -2]] := by
  rw [isPositiveFrame_euclidean_iff, det_figureEight_frame]
  norm_num

/-- The knot `t ↦ (cos t, sin 2t, u sin t)`, for `u ≠ 0`, as a link without arcs. -/
noncomputable def figureEightKnot (u : ℝ) (hu : u ≠ 0) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1 where
  toLink := Knot.Link.ofContDiff (fun _ => Vassiliev.figureEight u)
    (fun _ => Vassiliev.contDiff_figureEight_right u) (fun _ => Vassiliev.periodic_figureEight u)
    (fun _ t => Vassiliev.deriv_figureEight_ne_zero u t)
    (fun i j s t h => ⟨Subsingleton.elim _ _, by
      rcases (Vassiliev.figureEight_eq_iff u s t).1 h with h | ⟨h0, -⟩
      · exact h
      · exact absurd h0 hu⟩)
  arc i := i.elim0
  arc_zero' i := i.elim0
  arc_one' i := i.elim0
  arc_contMDiff' i := i.elim0
  arc_mfderiv_ne_zero' i := i.elim0
  arc_injective' i := i.elim0
  arc_ne_circle' i := i.elim0
  arc_mem_boundary_iff' i := i.elim0
  arc_transverse' i := i.elim0
  circle_mem_interior' j s := by
    rw [ModelWithCorners.interior_eq_univ]
    trivial

/-- The knot `t ↦ (cos t, sin 2t, u sin t)` is the member of the figure-eight family at `u`. -/
theorem curves_figureEightKnot (u : ℝ) (hu : u ≠ 0) :
    (figureEightKnot u hu).curves = figureEightFamily fun _ => u := by
  funext x
  rcases x with p | p
  · exact p.1.elim0
  · rfl

/-- The circle of the knot of the figure-eight family at `1`. -/
theorem figureEightKnot_one_toFun (t : ℝ) :
    (figureEightKnot 1 one_ne_zero).toFun 0 t =
      !₂[Real.cos t, Real.sin (2 * t), Real.sin t] := by
  change Vassiliev.figureEight 1 t = _
  rw [Vassiliev.figureEight, one_mul]

/-- The circle of the knot of the figure-eight family at `-1`. -/
theorem figureEightKnot_neg_one_toFun (t : ℝ) :
    (figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero)).toFun 0 t =
      !₂[Real.cos t, Real.sin (2 * t), -Real.sin t] := by
  change Vassiliev.figureEight (-1) t = _
  rw [Vassiliev.figureEight, neg_one_mul]

/-- A link without arcs whose only circle is the curve `t ↦ (cos t, sin 2t, sin t)` is the knot
of the figure-eight family at `1`. -/
theorem eq_figureEightKnot_one
    {γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1}
    (h : ∀ t, γ.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) :
    γ = figureEightKnot 1 one_ne_zero := by
  refine Link.ext (fun i => i.elim0) fun j s => ?_
  rw [Subsingleton.elim j 0, h, figureEightKnot_one_toFun]

/-- A link without arcs whose only circle is the curve `t ↦ (cos t, sin 2t, -sin t)` is the knot
of the figure-eight family at `-1`. -/
theorem eq_figureEightKnot_neg_one
    {γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1}
    (h : ∀ t, γ.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t]) :
    γ = figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero) := by
  refine Link.ext (fun i => i.elim0) fun j s => ?_
  rw [Subsingleton.elim j 0, h, figureEightKnot_neg_one_toFun]

/-! ### Single closed curves -/

section ClosedCurve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A closed curve as a curve system with one closed curve and no arcs. -/
def closedCurve {X : Type*} (g : ℝ → X) : CurveParam 0 1 → X :=
  Sum.elim (fun p => p.1.elim0) (fun p => g p.2)

/-- The velocity of a closed curve in a normed space is its derivative. -/
theorem velocity_closedCurve (g : ℝ → F) (j : Fin 1) (t : ℝ) :
    velocity 𝓘(ℝ, F) (closedCurve g) (Sum.inr (j, t)) = deriv g t :=
  velocity_inr_eq_deriv _ j t

end ClosedCurve

/-- The two parameters of the double point of the figure-eight curve are different points of
the circle. -/
theorem not_sameParam_figureEightA_B (l : Fin 1) :
    ¬ SameParam (figureEightA l) (figureEightB l) := by
  intro h
  obtain ⟨-, n, hn⟩ := sameParam_inr_inr.1 h
  simp only at hn
  have h1 : (n : ℝ) * 2 = -1 := by
    have hpi := Real.pi_pos
    have h2 : (n : ℝ) * 2 * Real.pi = -1 * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' h2
  have h3 : (n * 2 : ℤ) = -1 := by exact_mod_cast h1
  omega

/-- The figure-eight family is continuous in the parameter of the family and the point of the
curve together. -/
theorem continuous_figureEightFamily :
    Continuous fun p : (Fin 1 → ℝ) × CurveParam 0 1 => figureEightFamily p.1 p.2 :=
  continuous_prod_curveParam (fun i => i.elim0) fun j => (contMDiff_figureEightFamily j).continuous

/-- Every member of the figure-eight family is homotopic to the figure-eight curve. -/
theorem curveHomotopic_figureEightFamily (u : Fin 1 → ℝ) :
    CurveHomotopic (figureEightFamily 0) (figureEightFamily u) :=
  curveHomotopic_of_family continuous_figureEightFamily (fun _ i => i.elim0)
    (fun u x y hxy => (figureEightFamily_eq_iff u x y).2 (Or.inl hxy)) u

/-- The frame of the figure-eight family at its double point when the separation of the two
branches is measured the other way round. -/
theorem figureEight_frame_rev_eq (u : Fin 1 → ℝ) (l : Fin 1) :
    ![velocity (𝓡 3) (figureEightFamily u) (figureEightA l),
      velocity (𝓡 3) (figureEightFamily u) (figureEightB l),
      drift (𝓡 3) figureEightFamily u l (figureEightB l) -
        drift (𝓡 3) figureEightFamily u l (figureEightA l)] =
    ![(!₂[-1, -2, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, -2, 0], !₂[0, 0, -2]] := by
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hd : (!₂[0, 0, Real.sin (3 * Real.pi / 2)] : EuclideanSpace ℝ (Fin 3)) -
      !₂[0, 0, Real.sin (Real.pi / 2)] = !₂[0, 0, -2] := by
    rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp
    norm_num
  simp only [figureEightA, figureEightB, velocity_figureEightFamily, drift_figureEightFamily,
    Vassiliev.deriv_figureEight_pi_div_two, Vassiliev.deriv_figureEight_three_pi_div_two, hd]

/-! ### Concentric circles in the plane -/

section Plane

/-- The circle of radius `r` about the origin of the complex plane, run counterclockwise. -/
noncomputable def circleCurve (r : ℝ) (t : ℝ) : ℂ := (r : ℂ) * Complex.exp (t * Complex.I)

/-- The points of the circle of radius `r` have norm `r`. -/
theorem norm_circleCurve {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖circleCurve r t‖ = r := by
  rw [circleCurve, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

/-- The circle is a smooth curve. -/
theorem contDiff_circleCurve (r : ℝ) : ContDiff ℝ ∞ (circleCurve r) := by
  unfold circleCurve
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const))

/-- The circle has period `2π`. -/
theorem periodic_circleCurve (r : ℝ) : Function.Periodic (circleCurve r) (2 * Real.pi) := by
  intro t
  unfold circleCurve
  have h : ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I = t * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_periodic]

/-- The velocity of the circle of radius `r` at the parameter `t` is `r * exp (t * I) * I`. -/
theorem hasDerivAt_circleCurve (r t : ℝ) :
    HasDerivAt (circleCurve r) ((r : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  exact (h1.cexp).const_mul (r : ℂ)

/-- The velocity of a circle of non-zero radius vanishes nowhere. -/
theorem deriv_circleCurve_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) : deriv (circleCurve r) t ≠ 0 := by
  rw [(hasDerivAt_circleCurve r t).deriv]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr)
    (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)

/-- Every point of the plane lies on the circle about the origin through it. -/
theorem circleCurve_norm_arg (z : ℂ) : circleCurve ‖z‖ (Complex.arg z) = z :=
  Complex.norm_mul_exp_arg_mul_I z

/-- A circle of non-zero radius passes through the same point at two parameters exactly when
they differ by a multiple of `2π`. -/
theorem circleCurve_eq_iff {r : ℝ} (hr : r ≠ 0) (s t : ℝ) :
    circleCurve r s = circleCurve r t ↔ ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
  unfold circleCurve
  rw [mul_right_inj' (Complex.ofReal_ne_zero.2 hr), Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    have h1 : ((s : ℂ) - t - n * (2 * Real.pi)) * Complex.I = 0 := by
      rw [sub_mul, sub_mul, h]
      ring
    have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
    have h3 : ((s - t - n * (2 * Real.pi) : ℝ) : ℂ) = 0 := by
      push_cast
      exact h2
    have h4 := Complex.ofReal_eq_zero.1 h3
    linarith
  · intro h
    have h1 : s = t + n * (2 * Real.pi) := by linarith
    rw [h1]
    push_cast
    ring

/-- Two concentric circles in the complex plane, of different radii `r₀` and `r₁`, as a link
with two circle components and no arcs: the component `0` has radius `r₀` and the component `1`
has radius `r₁`. -/
noncomputable def concentricCircles (r₀ r₁ : ℝ) (h₀ : 0 < r₀) (h₁ : 0 < r₁) (h : r₀ ≠ r₁) :
    Link 𝓘(ℝ, ℂ) ℂ (fun e : Fin 0 × Bool => e.1.elim0) 2 where
  toLink := Knot.Link.ofContDiff (fun j => circleCurve (![r₀, r₁] j))
    (fun j => contDiff_circleCurve _) (fun j => periodic_circleCurve _)
    (fun j t => deriv_circleCurve_ne_zero (by fin_cases j <;> simp [h₀.ne', h₁.ne']) t)
    (fun i j s t hst => by
      have hpos : ∀ j : Fin 2, 0 < ![r₀, r₁] j := by
        intro j
        fin_cases j <;> simp [h₀, h₁]
      have hnorm : ![r₀, r₁] i = ![r₀, r₁] j := by
        rw [← norm_circleCurve (hpos i).le s, ← norm_circleCurve (hpos j).le t, hst]
      have hij : i = j := by
        fin_cases i <;> fin_cases j <;> simp_all
      subst hij
      exact ⟨rfl, (circleCurve_eq_iff (hpos i).ne' s t).1 hst⟩)
  arc i := i.elim0
  arc_zero' i := i.elim0
  arc_one' i := i.elim0
  arc_contMDiff' i := i.elim0
  arc_mfderiv_ne_zero' i := i.elim0
  arc_injective' i := i.elim0
  arc_ne_circle' i := i.elim0
  arc_mem_boundary_iff' i := i.elim0
  arc_transverse' i := i.elim0
  circle_mem_interior' j s := by
    rw [ModelWithCorners.interior_eq_univ]
    trivial

/-- The component `0` of two concentric circles is the circle of radius `r₀`. -/
theorem concentricCircles_zero (r₀ r₁ : ℝ) (h₀ : 0 < r₀) (h₁ : 0 < r₁) (h : r₀ ≠ r₁) (t : ℝ) :
    (concentricCircles r₀ r₁ h₀ h₁ h).toFun 0 t = circleCurve r₀ t := rfl

/-- The component `1` of two concentric circles is the circle of radius `r₁`. -/
theorem concentricCircles_one (r₀ r₁ : ℝ) (h₀ : 0 < r₀) (h₁ : 0 < r₁) (h : r₀ ≠ r₁) (t : ℝ) :
    (concentricCircles r₀ r₁ h₀ h₁ h).toFun 1 t = circleCurve r₁ t := rfl

/-- In a normed space any two links without arcs and with the same number of circles are
homotopic: their curve systems are joined by the straight-line homotopy. -/
theorem Link.curveHomotopic_of_normedSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℕ} {P : Fin 0 × Bool → F} (γ γ' : Link 𝓘(ℝ, F) F P c) :
    CurveHomotopic γ.curves γ'.curves := by
  refine ⟨fun s x => (1 - s) • γ.curves x + s • γ'.curves x, ?_, ?_, ?_, fun s i => i.elim0,
    fun s x y hxy => ?_⟩
  · have h1 : Continuous fun p : ℝ × CurveParam 0 c => γ.curves p.2 :=
      γ.continuous_curves.comp continuous_snd
    have h2 : Continuous fun p : ℝ × CurveParam 0 c => γ'.curves p.2 :=
      γ'.continuous_curves.comp continuous_snd
    exact ((continuous_const.sub continuous_fst).smul h1).add (continuous_fst.smul h2)
  · funext x
    simp
  · funext x
    simp
  · simp only [γ.curves_eq_of_sameParam hxy, γ'.curves_eq_of_sameParam hxy]

/-- The complement of a closed disc about the origin of the plane is connected. -/
theorem isPreconnected_setOf_lt_norm {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {z : ℂ | r < ‖z‖} := by
  have h : {z : ℂ | r < ‖z‖} = (fun p : ℝ × ℝ => circleCurve p.1 p.2) '' (Ioi r ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, circleCurve_norm_arg z⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      have hρ' : r < ρ := hρ
      change r < ‖circleCurve ρ θ‖
      rw [norm_circleCurve (hr.trans hρ'.le)]
      exact hρ'
  rw [h]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleCurve
  fun_prop

/-- No homeomorphism of the plane maps the circle of radius `r₀` onto the larger circle of
radius `r₁` and some point outside the smaller circle into the disc bounded by the larger one:
the outside of the smaller circle would be mapped into that disc, and the whole plane to a
bounded set. -/
theorem not_homeomorph_circle_outside {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (g : ℂ ≃ₜ ℂ)
    (hcirc : ∀ w : ℂ, ‖w‖ = r₁ → ∃ z : ℂ, ‖z‖ = r₀ ∧ g z = w)
    (hpt : ∃ z : ℂ, r₀ < ‖z‖ ∧ ‖g z‖ < r₁) : False := by
  have hcont : Continuous fun z : ℂ => ‖g z‖ := g.continuous.norm
  have hne : ∀ z : ℂ, r₀ < ‖z‖ → ‖g z‖ ≠ r₁ := by
    intro z hz hgz
    obtain ⟨z', hz', hgz'⟩ := hcirc (g z) hgz
    rw [g.injective hgz'] at hz'
    exact hz.ne' hz'
  obtain ⟨z₀, hz₀, hgz₀⟩ := hpt
  have hlt : ∀ z : ℂ, r₀ < ‖z‖ → ‖g z‖ < r₁ := by
    intro z hz
    by_contra hnot
    have hmem : r₁ ∈ Icc ‖g z₀‖ ‖g z‖ := ⟨hgz₀.le, not_lt.1 hnot⟩
    obtain ⟨w, hw, hgw⟩ := (isPreconnected_setOf_lt_norm h₀).intermediate_value hz₀ hz
      hcont.continuousOn hmem
    exact hne w hw hgw
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
    hcont.continuousOn
  have hbound : ∀ z : ℂ, ‖g z‖ ≤ max C r₁ := by
    intro z
    rcases le_or_gt ‖z‖ r₀ with hz | hz
    · have h1 := hC z (by simpa using hz)
      rw [norm_norm] at h1
      exact h1.trans (le_max_left _ _)
    · exact (hlt z hz).le.trans (le_max_right _ _)
  have h1 := hbound (g.symm ((max C r₁ + 1 : ℝ) : ℂ))
  rw [g.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := le_abs_self (max C r₁ + 1)
  linarith

/-- Two concentric circles in the plane are not equivalent, as a link, to the same two circles
with their labels exchanged: no homeomorphism of the plane exchanges them. -/
theorem not_equivalent_concentricCircles_swap (r₀ r₁ : ℝ) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (h : r₀ ≠ r₁) :
    ¬ (concentricCircles r₀ r₁ h₀ h₁ h).Equivalent (concentricCircles r₁ r₀ h₁ h₀ h.symm) := by
  have key : ∀ (r₀ r₁ : ℝ) (h₀ : 0 < r₀) (h₁ : 0 < r₁) (h : r₀ ≠ r₁), r₀ < r₁ →
      ¬ (concentricCircles r₀ r₁ h₀ h₁ h).Equivalent (concentricCircles r₁ r₀ h₁ h₀ h.symm) := by
    rintro r₀ r₁ h₀ h₁ h hlt ⟨ψ, -, -, -, -, hcirc⟩
    obtain ⟨φ₀, -, hφ₀⟩ := hcirc 0
    obtain ⟨φ₁, -, hφ₁⟩ := hcirc 1
    refine not_homeomorph_circle_outside (r₁ := r₁) h₀.le (ψ 1).toHomeomorph (fun w hw => ?_) ?_
    · refine ⟨circleCurve r₀ (φ₀ (Complex.arg w)), norm_circleCurve h₀.le _, ?_⟩
      have h1 := hφ₀ (Complex.arg w)
      rw [concentricCircles_zero, concentricCircles_zero] at h1
      rw [Diffeomorph.coe_toHomeomorph, ← h1, ← hw]
      exact circleCurve_norm_arg w
    · refine ⟨circleCurve r₁ (φ₁ 0), ?_, ?_⟩
      · rw [norm_circleCurve h₁.le]
        exact hlt
      · have h1 := hφ₁ 0
        rw [concentricCircles_one, concentricCircles_one] at h1
        rw [Diffeomorph.coe_toHomeomorph, ← h1, norm_circleCurve h₀.le]
        exact hlt
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact key r₀ r₁ h₀ h₁ h hlt
  · intro heq
    exact key r₁ r₀ h₁ h₀ h.symm hgt heq.symm

end Plane

end Clasper

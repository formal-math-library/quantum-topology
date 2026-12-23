/-
Tests for plane isotopy of diagrams.
-/
import Canon.Diagram.PlaneIsotopy
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.PlaneIsotopyRelabel
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlanePictures
import Canon.Lemmas.Diagram.PlaneSymmetry

/-!
# Tests for `Diagram.PlaneDiagram.PlaneIsotopic` and `UnorientedPlaneIsotopic`

* Changes of parameter of the circle: shifts are allowed, the reversal `t ↦ -t` and the doubling
  `t ↦ 2 * t` are not.
* Plane isotopy is an equivalence relation, and so is the relation `NumberedIsotopic` on which it
  is built.
* Examples: a diagram is plane isotopic to the same diagram with shifted parameters, to its
  translates and to its rotated copies; the figure-eight diagram is plane isotopic to its reverse,
  by the half turn of the plane.
* An isotopy which is no rigid motion: every diagram is plane isotopic to its image under a shear
  of the plane; the round circle is plane isotopic to an ellipse two of whose points are further
  apart than the diameter of the circle.
* The numbering of the curves is not part of a diagram: a diagram is plane isotopic to each of its
  renumberings.  Two concentric circles numbered from the inside and from the outside are plane
  isotopic, although no isotopy of the plane carries the inner circle onto the outer one; two
  circles side by side are exchanged by a half turn.  For knot diagrams there is nothing to
  renumber.
* Invariants: plane isotopic diagrams have the same number of crossings and the same writhe, and
  are diagrams of the same links up to the numbering of the components.
* The pictures of plane isotopic diagrams are ambient isotopic subsets of the plane.
* Non-examples: the figure-eight diagram is not plane isotopic to the round circle, nor to its
  mirror image; no diagram with nonzero writhe is plane isotopic to its mirror image; the round
  circle run counterclockwise is not plane isotopic to the round circle run clockwise.
* Diagrams without directions: `UnorientedPlaneIsotopic` is an equivalence relation that does not
  depend on the directions chosen for the curves; the round circle is plane isotopic to its
  reverse as a diagram without directions; the number of crossings, and for knot diagrams the
  writhe, are invariants; the figure-eight diagram is still different from the round circle and
  from its mirror image.
* Concentric circles and circles side by side: two concentric circles are not plane isotopic to
  two circles lying side by side, with or without directions, although both diagrams have two
  components, no crossings and the same writhe.
-/

namespace Diagram

namespace PlaneDiagram

open scoped Manifold ContDiff

variable {n : ℕ}

/-! ### Changes of parameter of the circle -/

/-- A shift of the parameter is a change of parameter of the circle. -/
theorem isCircleReparam_add_const (c : ℝ) : IsCircleReparam fun t => t + c := by
  refine ⟨contDiff_id.add contDiff_const, fun t => by ring, fun t => ?_⟩
  rw [deriv_add_const, deriv_id'']
  exact one_pos

/-- The reversal of the parameter is not a change of parameter of the circle: the direction of the
circle has to be kept. -/
theorem not_isCircleReparam_neg : ¬ IsCircleReparam fun t : ℝ => -t := by
  rintro ⟨-, h, -⟩
  have h0 := h 0
  have hpi := Real.pi_pos
  simp only [zero_add, neg_zero] at h0
  linarith

/-- The doubling of the parameter is not a change of parameter of the circle: it winds the circle
twice around itself. -/
theorem not_isCircleReparam_two_mul : ¬ IsCircleReparam fun t : ℝ => 2 * t := by
  rintro ⟨-, h, -⟩
  have h0 := h 0
  have hpi := Real.pi_pos
  simp only [zero_add, mul_zero] at h0
  linarith

/-- A change of parameter of the circle is a bijection of the line. -/
theorem isCircleReparam_bijective {φ : ℝ → ℝ} (h : IsCircleReparam φ) : Function.Bijective φ :=
  ⟨h.strictMono.injective, h.surjective⟩

/-! ### Plane isotopy is an equivalence relation -/

/-- Every diagram is plane isotopic to itself. -/
theorem planeIsotopic_refl (D : PlaneDiagram n) : D.PlaneIsotopic D := PlaneIsotopic.refl D

/-- Plane isotopy is symmetric. -/
theorem planeIsotopic_symm {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') : D'.PlaneIsotopic D :=
  h.symm

/-- Plane isotopy is transitive. -/
theorem planeIsotopic_trans {D D' D'' : PlaneDiagram n} (h : D.PlaneIsotopic D')
    (h' : D'.PlaneIsotopic D'') : D.PlaneIsotopic D'' := h.trans h'

/-- Any two diagrams without components are plane isotopic. -/
theorem planeIsotopic_of_isEmpty (D D' : PlaneDiagram 0) : D.PlaneIsotopic D' := by
  have h : D = D' := ext (fun i => i.elim0) fun i => i.elim0
  rw [h]
  exact PlaneIsotopic.refl D'

/-- The relation that keeps the numbering, on which plane isotopy is built, is reflexive. -/
theorem numberedIsotopic_refl (D : PlaneDiagram n) : D.NumberedIsotopic D :=
  NumberedIsotopic.refl D

/-- The relation that keeps the numbering is symmetric. -/
theorem numberedIsotopic_symm {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D') :
    D'.NumberedIsotopic D := h.symm

/-- The relation that keeps the numbering is transitive. -/
theorem numberedIsotopic_trans {D D' D'' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    (h' : D'.NumberedIsotopic D'') : D.NumberedIsotopic D'' := h.trans h'

/-- An isotopy of the plane that carries the `i`-th curve of `D` onto the `i`-th curve of `D'` for
every `i` is a plane isotopy of the two diagrams. -/
theorem planeIsotopic_of_numberedIsotopic {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D') :
    D.PlaneIsotopic D' := h.planeIsotopic

/-! ### Examples -/

/-- A diagram is plane isotopic to the same diagram with shifted parameters: the picture has not
moved at all. -/
theorem planeIsotopic_shift (D : PlaneDiagram n) (c : Fin n → ℝ) : D.PlaneIsotopic (D.shift c) :=
  NumberedIsotopic.planeIsotopic ⟨fun i t => t + c i, fun i => isCircleReparam_add_const (c i),
    Knot.SmoothAmbientIsotopic.refl _, fun _ _ => Iff.rfl⟩

/-- A translation of the plane carries a diagram onto its translate, curve by curve. -/
theorem numberedIsotopic_of_translate {D D' : PlaneDiagram n} (v : EuclideanSpace ℝ (Fin 2))
    (h : ∀ i t, D' i t = D i t + v) (ho : ∀ i t, D'.IsOver i t ↔ D.IsOver i t) :
    D.NumberedIsotopic D' := by
  refine ⟨fun _ => id, fun _ => isCircleReparam_id, ?_, ho⟩
  have h1 := smoothAmbientIsotopic_add_const (fun x : Fin n × ℝ => D x.1 x.2) v
  have h2 : (fun x : Fin n × ℝ => D x.1 x.2 + v) = fun x : Fin n × ℝ => D' x.1 x.2 :=
    funext fun x => (h x.1 x.2).symm
  rw [h2] at h1
  exact h1

/-- A diagram is plane isotopic to each of its translates. -/
theorem planeIsotopic_of_translate {D D' : PlaneDiagram n} (v : EuclideanSpace ℝ (Fin 2))
    (h : ∀ i t, D' i t = D i t + v) (ho : ∀ i t, D'.IsOver i t ↔ D.IsOver i t) :
    D.PlaneIsotopic D' :=
  (numberedIsotopic_of_translate v h ho).planeIsotopic

/-- A rotation of the plane about the origin carries a diagram onto its rotated copy, curve by
curve. -/
theorem numberedIsotopic_of_rotate {D D' : PlaneDiagram n} (θ : ℝ)
    (h : ∀ i t, D' i t = planeRot θ (D i t)) (ho : ∀ i t, D'.IsOver i t ↔ D.IsOver i t) :
    D.NumberedIsotopic D' := by
  refine ⟨fun _ => id, fun _ => isCircleReparam_id, ?_, ho⟩
  have h1 := smoothAmbientIsotopic_planeRot (fun x : Fin n × ℝ => D x.1 x.2) θ
  have h2 : (fun x : Fin n × ℝ => planeRot θ (D x.1 x.2)) = fun x : Fin n × ℝ => D' x.1 x.2 :=
    funext fun x => (h x.1 x.2).symm
  rw [h2] at h1
  exact h1

/-- A diagram is plane isotopic to each of its copies rotated about the origin. -/
theorem planeIsotopic_of_rotate {D D' : PlaneDiagram n} (θ : ℝ)
    (h : ∀ i t, D' i t = planeRot θ (D i t)) (ho : ∀ i t, D'.IsOver i t ↔ D.IsOver i t) :
    D.PlaneIsotopic D' :=
  (numberedIsotopic_of_rotate θ h ho).planeIsotopic

/-- The figure-eight diagram is plane isotopic to its reverse: the half turn of the plane about the
crossing carries the curve to itself with the opposite direction. -/
theorem planeIsotopic_kinkPlane_reverse :
    Example.kinkPlane.PlaneIsotopic Example.kinkPlane.reverse := by
  refine planeIsotopic_of_rotate Real.pi (fun i t => ?_) fun i t => ?_
  · rw [planeRot_pi]
    show kinkCurve (-t) = -kinkCurve t
    ext k
    fin_cases k <;> simp [kinkCurve]
  · show Real.cos (-t) = 1 ↔ Real.cos t = 1
    rw [Real.cos_neg]

/-! ### An isotopy which is no rigid motion -/

/-- The shears `(x, y) ↦ (x + a y, y)` of the plane depend smoothly on `a` and on the point. -/
theorem contDiff_shear : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
    (!₂[p.2 0 + p.1 * p.2 1, p.2 1] : EuclideanSpace ℝ (Fin 2)) := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (contDiff_euclidean.1 contDiff_snd) 0
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (contDiff_euclidean.1 contDiff_snd) 1
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0.add (contDiff_fst.mul h1)
  · exact h1

/-- The shear `(x, y) ↦ (x + a y, y)` of the plane, as a diffeomorphism. -/
noncomputable def shearDiffeo (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0 + a * x 1, x 1]
  invFun x := !₂[x 0 + -a * x 1, x 1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := by
    have h : ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (!₂[p.2 0 + p.1 * p.2 1, p.2 1] : EuclideanSpace ℝ (Fin 2))) ∘
        fun x : EuclideanSpace ℝ (Fin 2) => (a, x)) :=
      contDiff_shear.comp (contDiff_const.prodMk contDiff_id)
    exact h.contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (!₂[p.2 0 + p.1 * p.2 1, p.2 1] : EuclideanSpace ℝ (Fin 2))) ∘
        fun x : EuclideanSpace ℝ (Fin 2) => (-a, x)) :=
      contDiff_shear.comp (contDiff_const.prodMk contDiff_id)
    exact h.contMDiff

/-- The diffeomorphism `shearDiffeo a` is the shear `(x, y) ↦ (x + a y, y)`. -/
theorem shearDiffeo_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearDiffeo a x = !₂[x 0 + a * x 1, x 1] := rfl

/-- Example of an isotopy which is no rigid motion: every diagram is plane isotopic to its image
under the shear `(x, y) ↦ (x + a y, y)` of the plane, the diagram with the sheared curves and
the same overcrossings.  The isotopy runs through the shears `(x, y) ↦ (x + u a y, y)`. -/
theorem exists_planeIsotopic_shear (D : PlaneDiagram n) (a : ℝ) :
    ∃ D' : PlaneDiagram n, (∀ i t, D' i t = !₂[D i t 0 + a * D i t 1, D i t 1]) ∧
      (∀ i t, D'.IsOver i t ↔ D.IsOver i t) ∧ D.PlaneIsotopic D' := by
  have hder : ∀ i t, HasDerivAt (fun u => shearDiffeo a (D i u))
      !₂[deriv (D i) t 0 + a * deriv (D i) t 1, deriv (D i) t 1] t := by
    intro i t
    have hd : HasDerivAt (D i) (deriv (D i) t) t :=
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt
    have h0 := (Knot.hasDerivAt_euclidean_iff.1 hd) 0
    have h1 := (Knot.hasDerivAt_euclidean_iff.1 hd) 1
    rw [Knot.hasDerivAt_euclidean_iff]
    intro k
    fin_cases k
    · exact h0.add (h1.const_mul a)
    · exact h1
  have hinj : ∀ {i j : Fin n} {s t : ℝ}, shearDiffeo a (D i s) = shearDiffeo a (D j t) →
      D i s = D j t := fun h => (shearDiffeo a).injective h
  let D' : PlaneDiagram n :=
    { toFun := fun i t => shearDiffeo a (D i t)
      contDiff' := fun i => (shearDiffeo a).contMDiff.contDiff.comp (D.contDiff i)
      periodic' := fun i t => congrArg (shearDiffeo a) (D.periodic i t)
      deriv_ne_zero' := fun i t h0 => by
        rw [(hder i t).deriv] at h0
        have e1 : deriv (D i) t 1 = 0 :=
          congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h0
        have e0 : deriv (D i) t 0 + a * deriv (D i) t 1 = 0 :=
          congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
        rw [e1, mul_zero, add_zero] at e0
        refine D.deriv_ne_zero i t ?_
        ext k
        fin_cases k
        · exact e0
        · exact e1
      transversal' := fun i j s t h hne => by
        rw [(hder i s).deriv, (hder j t).deriv]
        refine linearIndependent_of_planeDet_ne_zero ?_
        have h1 := D.planeDet_deriv_ne_zero (hinj h) hne
        have h2 : planeDet (!₂[deriv (D i) s 0 + a * deriv (D i) s 1, deriv (D i) s 1] :
            EuclideanSpace ℝ (Fin 2)) !₂[deriv (D j) t 0 + a * deriv (D j) t 1, deriv (D j) t 1] =
            planeDet (deriv (D i) s) (deriv (D j) t) := by
          show (deriv (D i) s 0 + a * deriv (D i) s 1) * deriv (D j) t 1 -
            deriv (D i) s 1 * (deriv (D j) t 0 + a * deriv (D j) t 1) =
            deriv (D i) s 0 * deriv (D j) t 1 - deriv (D i) s 1 * deriv (D j) t 0
          ring
        rw [h2]
        exact h1
      no_triple' := fun i j k s t u h h' => D.no_triple (hinj h) (hinj h')
      IsOver := D.IsOver
      isOver_periodic' := D.isOver_periodic
      isOver_crossing' := fun i s h => by
        obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
        exact ⟨j, t, congrArg (shearDiffeo a) h1, h2⟩
      isOver_xor' := fun i j s t h hne => D.isOver_xor (hinj h) hne }
  refine ⟨D', fun _ _ => rfl, fun _ _ => Iff.rfl, NumberedIsotopic.planeIsotopic
    ⟨fun _ => id, fun _ => isCircleReparam_id,
      ⟨inferInstance, inferInstance, fun u => shearDiffeo (u * a), ?_, ?_, ?_⟩,
      fun _ _ => Iff.rfl⟩⟩
  · refine contMDiff_line_prod_of_contDiff ?_
    have h : ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (!₂[p.2 0 + p.1 * p.2 1, p.2 1] : EuclideanSpace ℝ (Fin 2))) ∘
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1 * a, p.2)) :=
      contDiff_shear.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
    exact h
  · refine Diffeomorph.ext fun x => ?_
    rw [shearDiffeo_apply]
    ext i
    fin_cases i <;> simp
  · funext x
    show shearDiffeo (1 * a) (D x.1 x.2) = shearDiffeo a (D x.1 x.2)
    rw [one_mul]

/-- The round circle is plane isotopic to an ellipse, the image of the circle under the shear
`(x, y) ↦ (x + y, y)`.  No rigid motion of the plane carries the circle onto this ellipse: two
of its points are further apart than the diameter of the circle. -/
theorem exists_planeIsotopic_roundPlane_ellipse :
    ∃ D' : PlaneDiagram 1, (∀ i t, D' i t = !₂[Real.cos t + Real.sin t, Real.sin t]) ∧
      Example.roundPlane.PlaneIsotopic D' ∧
      2 < dist (D' 0 (Real.pi / 2)) (D' 0 (-(Real.pi / 2))) ∧
      ∀ s t, dist (Example.roundPlane 0 s) (Example.roundPlane 0 t) ≤ 2 := by
  obtain ⟨D', h, -, hiso⟩ := exists_planeIsotopic_shear Example.roundPlane 1
  have h' : ∀ i t, D' i t = !₂[Real.cos t + Real.sin t, Real.sin t] := by
    intro i t
    rw [h, Example.roundPlane_apply, roundCurve_apply_zero, roundCurve_apply_one, one_mul]
  refine ⟨D', h', hiso, ?_, fun s t => ?_⟩
  · rw [h', h', Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two, EuclideanSpace.dist_eq, Real.lt_sqrt (by norm_num),
      Fin.sum_univ_two]
    show (2 : ℝ) ^ 2 < dist ((0 : ℝ) + 1) (0 + -1) ^ 2 + dist (1 : ℝ) (-1) ^ 2
    rw [Real.dist_eq, Real.dist_eq]
    norm_num
  · rw [Example.roundPlane_apply, Example.roundPlane_apply]
    have hd := dist_le_norm_add_norm (roundCurve s) (roundCurve t)
    rw [norm_roundCurve, norm_roundCurve] at hd
    linarith

/-! ### The numbering of the curves is not part of a diagram -/

/-- A diagram is plane isotopic to each of its renumberings. -/
theorem planeIsotopic_self_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    D.PlaneIsotopic (D.reindex σ) :=
  ⟨σ, NumberedIsotopic.refl _⟩

/-- Two diagrams are plane isotopic exactly if an isotopy of the plane carries the first, curve by
curve, onto some renumbering of the second. -/
theorem planeIsotopic_iff_exists_numberedIsotopic_reindex {D D' : PlaneDiagram n} :
    D.PlaneIsotopic D' ↔ ∃ σ : Equiv.Perm (Fin n), D.NumberedIsotopic (D'.reindex σ) := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ⁻¹, ?_⟩
    have h1 := h.reindex σ⁻¹
    rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h1
  · rintro ⟨σ, h⟩
    refine ⟨σ⁻¹, ?_⟩
    have h1 := h.reindex σ⁻¹
    rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h1

/-- Plane isotopy does not see how the two diagrams are numbered. -/
theorem planeIsotopic_reindex_reindex_iff {D D' : PlaneDiagram n} (σ τ : Equiv.Perm (Fin n)) :
    (D.reindex σ).PlaneIsotopic (D'.reindex τ) ↔ D.PlaneIsotopic D' :=
  ⟨fun h => ((planeIsotopic_self_reindex D σ).trans h).trans (planeIsotopic_self_reindex D' τ).symm,
    fun h => ((planeIsotopic_self_reindex D σ).symm.trans h).trans
      (planeIsotopic_self_reindex D' τ)⟩

/-- Two concentric circles numbered from the inside and the same circles numbered from the outside:
no isotopy of the plane carries the inner circle onto the outer one and the outer one onto the
inner one, and yet the two diagrams are plane isotopic, being the same picture. -/
theorem nestedPlane_not_numberedIsotopic_and_planeIsotopic :
    ¬ Example.nestedPlane.NumberedIsotopic (Example.nestedPlane.reindex (Equiv.swap 0 1)) ∧
      Example.nestedPlane.PlaneIsotopic (Example.nestedPlane.reindex (Equiv.swap 0 1)) :=
  ⟨not_numberedIsotopic_nestedPlane_reindex_swap, planeIsotopic_self_reindex _ _⟩

/-- Two circles side by side are exchanged by an isotopy of the plane, a half turn about the point
half way between them. -/
theorem numberedIsotopic_splitCircles_swap :
    (PlaneExample.splitCircles 2).NumberedIsotopic
      ((PlaneExample.splitCircles 2).reindex (Equiv.swap 0 1)) :=
  numberedIsotopic_splitCircles_reindex_swap

/-- For knot diagrams there is nothing to renumber: two of them are plane isotopic exactly if an
isotopy of the plane carries the curve of the first onto the curve of the second, with its
direction and its overcrossings. -/
theorem planeIsotopic_knot_iff {D D' : PlaneDiagram 1} :
    D.PlaneIsotopic D' ↔ D.NumberedIsotopic D' := planeIsotopic_iff_numberedIsotopic

/-! ### Invariants -/

/-- Plane isotopic diagrams have the same number of crossings. -/
theorem crossingNumber_eq_of_planeIsotopic {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    D'.crossingNumber = D.crossingNumber := h.crossingNumber_eq

/-- Plane isotopic diagrams have the same writhe. -/
theorem writhe_eq_of_planeIsotopic {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    D'.writhe = D.writhe := h.writhe_eq

/-- A diagram that is plane isotopic to a diagram of the link `L` is a diagram of `L` with its
components renumbered. -/
theorem exists_isDiagramOf_of_planeIsotopic {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D')
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) : ∃ σ : Equiv.Perm (Fin n), D'.IsDiagramOf (L.reindex σ) := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, h.isDiagramOf (hL.reindex σ)⟩

/-- Plane isotopic diagrams are diagrams of equivalent links: links that are isotopic after a
renumbering of the components. -/
theorem equivalent_of_planeIsotopic {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D')
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L') : L.Equivalent L' := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, (h.isDiagramOf (hL.reindex σ)).isotopic hL'⟩

/-- Plane isotopic knot diagrams are diagrams of the same knots. -/
theorem isDiagramOf_iff_of_planeIsotopic {D D' : PlaneDiagram 1} (h : D.PlaneIsotopic D')
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    D.IsDiagramOf K ↔ D'.IsDiagramOf K :=
  ⟨(planeIsotopic_iff_numberedIsotopic.1 h).isDiagramOf,
    (planeIsotopic_iff_numberedIsotopic.1 h).symm.isDiagramOf⟩

/-- An isotopy of the plane that carries a diagram onto another curve by curve keeps the links of
which it is a diagram, with their numbering. -/
theorem isDiagramOf_iff_of_numberedIsotopic {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L :=
  ⟨h.isDiagramOf, h.symm.isDiagramOf⟩

/-- The picture of a diagram, the union of its curves, does not change when the curves are
renumbered and some of them are reversed. -/
theorem range_reorient_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (Set.range fun x : Fin n × ℝ => ((D.reindex σ).reorient ε) x.1 x.2) =
      Set.range fun x : Fin n × ℝ => D x.1 x.2 := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(σ x.1, flipParam (ε x.1) x.2), rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(σ⁻¹ x.1, flipParam (ε (σ⁻¹ x.1)) x.2), ?_⟩
    show D (σ (σ⁻¹ x.1)) (flipParam (ε (σ⁻¹ x.1)) (flipParam (ε (σ⁻¹ x.1)) x.2)) = D x.1 x.2
    rw [flipParam_involutive]
    simp

/-- The pictures of two diagrams of which an isotopy of the plane carries the first onto the
second, curve by curve, are ambient isotopic subsets of the plane. -/
theorem ambientIsotopic_range_of_numberedIsotopic {D D' : PlaneDiagram n}
    (h : D.NumberedIsotopic D') :
    Knot.AmbientIsotopic (Set.range fun x : Fin n × ℝ => D x.1 x.2)
      (Set.range fun x : Fin n × ℝ => D' x.1 x.2) := by
  obtain ⟨φ, hφ, hψ, -⟩ := h
  have h1 := hψ.ambientIsotopic_range
  have h2 : (Set.range fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) =
      Set.range fun x : Fin n × ℝ => D x.1 x.2 := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x.1, φ x.1 x.2), rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := (hφ x.1).surjective x.2
      exact ⟨(x.1, t), by simp only [ht]⟩
  rw [h2] at h1
  exact h1

/-- The pictures of plane isotopic diagrams, as subsets of the plane, are ambient isotopic: some
continuous family of homeomorphisms of the plane starting at the identity ends at a homeomorphism
carrying the curves of the first diagram onto the curves of the second. -/
theorem ambientIsotopic_range_of_planeIsotopic {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    Knot.AmbientIsotopic (Set.range fun x : Fin n × ℝ => D x.1 x.2)
      (Set.range fun x : Fin n × ℝ => D' x.1 x.2) := by
  obtain ⟨σ, h⟩ := h
  have h1 := ambientIsotopic_range_of_numberedIsotopic h
  have h2 := range_reorient_reindex D σ fun _ => false
  rw [reorient_false] at h2
  rwa [h2] at h1

/-! ### Diagrams that are not plane isotopic -/

/-- The figure-eight diagram is not plane isotopic to the round circle: they differ in the number
of crossings. -/
theorem not_planeIsotopic_kinkPlane_roundPlane :
    ¬ Example.kinkPlane.PlaneIsotopic Example.roundPlane := by
  intro h
  have h1 := h.crossingNumber_eq
  rw [Example.kinkPlane_crossingNumber, crossingNumber, Example.roundPlane_crossings,
    Set.ncard_empty] at h1
  exact absurd h1 (by norm_num)

/-- A diagram with nonzero writhe is not plane isotopic to its mirror image. -/
theorem not_planeIsotopic_mirror_of_writhe_ne_zero (D : PlaneDiagram n) (hD : D.writhe ≠ 0) :
    ¬ D.PlaneIsotopic D.mirror := by
  intro h
  have h1 := h.writhe_eq
  rw [writhe_mirror] at h1
  exact hD (by linarith)

/-- The figure-eight diagram is not plane isotopic to its mirror image, although the two have the
same curve: the overcrossings have to correspond. -/
theorem not_planeIsotopic_kinkPlane_mirror :
    ¬ Example.kinkPlane.PlaneIsotopic Example.kinkPlane.mirror :=
  not_planeIsotopic_mirror_of_writhe_ne_zero _ (by rw [Example.kinkPlane_writhe]; norm_num)

/-! ### Diagrams without directions -/

/-- The round circle run counterclockwise and the round circle run clockwise are not plane
isotopic, plane isotopy keeping the directions of the curves; they are plane isotopic as diagrams
without directions. -/
theorem roundPlane_not_planeIsotopic_and_unorientedPlaneIsotopic :
    ¬ Example.roundPlane.PlaneIsotopic Example.roundPlane.reverse ∧
      Example.roundPlane.UnorientedPlaneIsotopic Example.roundPlane.reverse :=
  ⟨fun h => (planeIsotopic_iff_numberedIsotopic.1 h).not_roundCurve_neg 0 (fun _ => rfl)
    fun _ => rfl, fun _ => true, PlaneIsotopic.refl _⟩

/-- Plane isotopy of diagrams without directions is reflexive. -/
theorem unorientedPlaneIsotopic_refl (D : PlaneDiagram n) : D.UnorientedPlaneIsotopic D :=
  UnorientedPlaneIsotopic.refl D

/-- Plane isotopy of diagrams without directions is symmetric. -/
theorem unorientedPlaneIsotopic_symm {D D' : PlaneDiagram n} (h : D.UnorientedPlaneIsotopic D') :
    D'.UnorientedPlaneIsotopic D := h.symm

/-- Plane isotopy of diagrams without directions is transitive. -/
theorem unorientedPlaneIsotopic_trans {D D' D'' : PlaneDiagram n}
    (h : D.UnorientedPlaneIsotopic D') (h' : D'.UnorientedPlaneIsotopic D'') :
    D.UnorientedPlaneIsotopic D'' := h.trans h'

/-- Plane isotopic diagrams are plane isotopic as diagrams without directions. -/
theorem unorientedPlaneIsotopic_of_planeIsotopic {D D' : PlaneDiagram n}
    (h : D.PlaneIsotopic D') : D.UnorientedPlaneIsotopic D' := h.unorientedPlaneIsotopic

/-- A diagram is plane isotopic, as a diagram without directions, to the same diagram with some of
its curves reversed. -/
theorem unorientedPlaneIsotopic_self_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) :
    D.UnorientedPlaneIsotopic (D.reorient ε) :=
  ⟨ε, PlaneIsotopic.refl _⟩

/-- The relation does not depend on the directions chosen for the curves of the two diagrams. -/
theorem unorientedPlaneIsotopic_reorient_reorient_iff {D D' : PlaneDiagram n}
    (ε δ : Fin n → Bool) :
    (D.reorient ε).UnorientedPlaneIsotopic (D'.reorient δ) ↔ D.UnorientedPlaneIsotopic D' :=
  ⟨fun h => ((unorientedPlaneIsotopic_self_reorient D ε).trans h).trans
      (unorientedPlaneIsotopic_self_reorient D' δ).symm,
    fun h => ((unorientedPlaneIsotopic_self_reorient D ε).symm.trans h).trans
      (unorientedPlaneIsotopic_self_reorient D' δ)⟩

/-- Nor does it depend on the numbering of the curves. -/
theorem unorientedPlaneIsotopic_self_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    D.UnorientedPlaneIsotopic (D.reindex σ) :=
  (planeIsotopic_self_reindex D σ).unorientedPlaneIsotopic

/-- Two diagrams are plane isotopic as diagrams without directions exactly if an isotopy of the
plane carries the first, curve by curve, onto the second with its curves renumbered and some of
them reversed. -/
theorem unorientedPlaneIsotopic_iff_exists_numberedIsotopic {D D' : PlaneDiagram n} :
    D.UnorientedPlaneIsotopic D' ↔ ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
      D.NumberedIsotopic ((D'.reindex σ).reorient ε) := by
  constructor
  · rintro ⟨ε, h⟩
    obtain ⟨σ, h1⟩ := planeIsotopic_iff_exists_numberedIsotopic_reindex.1 h
    refine ⟨σ, ε, ?_⟩
    have h2 := h1.reorient ε
    rwa [reorient_reorient] at h2
  · rintro ⟨σ, ε, h⟩
    have h1 : D.UnorientedPlaneIsotopic ((D'.reindex σ).reorient ε) :=
      h.planeIsotopic.unorientedPlaneIsotopic
    exact (h1.trans (unorientedPlaneIsotopic_self_reorient _ ε).symm).trans
      (unorientedPlaneIsotopic_self_reindex D' σ).symm

/-- Diagrams that are plane isotopic as diagrams without directions have the same number of
crossings. -/
theorem crossingNumber_eq_of_unorientedPlaneIsotopic {D D' : PlaneDiagram n}
    (h : D.UnorientedPlaneIsotopic D') : D'.crossingNumber = D.crossingNumber :=
  h.crossingNumber_eq

/-- Knot diagrams that are plane isotopic as diagrams without directions have the same writhe: the
writhe of a knot diagram does not depend on its direction. -/
theorem writhe_eq_of_unorientedPlaneIsotopic {D D' : PlaneDiagram 1}
    (h : D.UnorientedPlaneIsotopic D') : D'.writhe = D.writhe := by
  obtain ⟨ε, h⟩ := h
  rw [h.writhe_eq, writhe_reorient_of_knot]

/-- A diagram that is plane isotopic, as a diagram without directions, to a diagram of the link `L`
is a diagram of `L` with some components reversed and the components renumbered. -/
theorem exists_isDiagramOf_of_unorientedPlaneIsotopic {D D' : PlaneDiagram n}
    (h : D.UnorientedPlaneIsotopic D')
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) : ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
      D'.IsDiagramOf ((L.reorient ε).reindex σ) := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨σ, h1⟩ := exists_isDiagramOf_of_planeIsotopic h (hL.reorient ε)
  exact ⟨σ, ε, h1⟩

/-- The pictures of diagrams that are plane isotopic as diagrams without directions are ambient
isotopic subsets of the plane. -/
theorem ambientIsotopic_range_of_unorientedPlaneIsotopic {D D' : PlaneDiagram n}
    (h : D.UnorientedPlaneIsotopic D') :
    Knot.AmbientIsotopic (Set.range fun x : Fin n × ℝ => D x.1 x.2)
      (Set.range fun x : Fin n × ℝ => D' x.1 x.2) := by
  obtain ⟨ε, h⟩ := h
  have h1 := ambientIsotopic_range_of_planeIsotopic h
  have h2 := range_reorient_reindex D 1 ε
  rw [reindex_one] at h2
  rwa [h2] at h1

/-- The figure-eight diagram is not plane isotopic to the round circle, even as a diagram without
directions. -/
theorem not_unorientedPlaneIsotopic_kinkPlane_roundPlane :
    ¬ Example.kinkPlane.UnorientedPlaneIsotopic Example.roundPlane := by
  intro h
  have h1 := h.crossingNumber_eq
  rw [Example.kinkPlane_crossingNumber, crossingNumber, Example.roundPlane_crossings,
    Set.ncard_empty] at h1
  exact absurd h1 (by norm_num)

/-- The figure-eight diagram is not plane isotopic to its mirror image, even as a diagram without
directions: the overcrossings have to correspond whatever the directions are. -/
theorem not_unorientedPlaneIsotopic_kinkPlane_mirror :
    ¬ Example.kinkPlane.UnorientedPlaneIsotopic Example.kinkPlane.mirror := by
  intro h
  have h1 := writhe_eq_of_unorientedPlaneIsotopic h
  rw [writhe_mirror, Example.kinkPlane_writhe] at h1
  norm_num at h1

/-! ### Concentric circles and circles side by side -/

/-- Two concentric circles are not plane isotopic to two circles lying side by side, however the
circles are numbered: no homeomorphism of the plane carries the first pair of circles onto the
second. -/
theorem not_planeIsotopic_nestedPlane_splitCircles :
    ¬ Example.nestedPlane.PlaneIsotopic (PlaneExample.splitCircles 2) := fun h =>
  not_exists_homeomorph_image_nestedPlane_splitCircles
    h.unorientedPlaneIsotopic.exists_homeomorph_image_range

/-- Two concentric circles and two circles lying side by side have the same number of components,
no crossings and the same writhe, and yet they are not plane isotopic, even as diagrams without
directions: the number of crossings and the writhe do not tell all diagrams apart. -/
theorem not_unorientedPlaneIsotopic_nestedPlane_splitCircles :
    Example.nestedPlane.crossingNumber = (PlaneExample.splitCircles 2).crossingNumber ∧
      Example.nestedPlane.writhe = (PlaneExample.splitCircles 2).writhe ∧
      ¬ Example.nestedPlane.UnorientedPlaneIsotopic (PlaneExample.splitCircles 2) := by
  refine ⟨?_, ?_, fun h =>
    not_exists_homeomorph_image_nestedPlane_splitCircles h.exists_homeomorph_image_range⟩
  · rw [crossingNumber, crossingNumber, crossings_nestedPlane,
      PlaneExample.crossings_splitCircles]
  · rw [writhe_eq_zero_of_crossings_eq_empty _ crossings_nestedPlane,
      writhe_eq_zero_of_crossings_eq_empty _ (PlaneExample.crossings_splitCircles 2)]

end PlaneDiagram

end Diagram

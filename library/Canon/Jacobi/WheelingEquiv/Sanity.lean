import Canon.Jacobi.WheelingEquiv
import Canon.Jacobi.CompletedWheeling
import Canon.Jacobi.Wheeling.Sanity
import Canon.Lemmas.Jacobi.Wheeling.StrutSquare
import Canon.Lemmas.Jacobi.SymmetrizationLegCount

/-!
# Tests for the wheeling automorphism of the completed space of open diagrams

* Term by term: the term of degree `d` of the image of a series is the wheeling map of the
  library applied to its term of degree `d`.
* The formula of the source: on the term of degree `d` the automorphism is the exponential of
  the operator `∑ b_m ∂_{w_m}`, namely `∑_{j ≤ N} (∑_{m ≤ N} b_m ∂_{w_m}) ^ j / j!` for every
  `N` that bounds the number of legs, and `N = 2 d + 1` always does.
* Values: it fixes the unit, the series of the empty diagram; a term of degree one equal to the
  strut stays the strut and a term of degree two equal to the wheel `w₂` stays `w₂`; a term of
  degree two equal to the square of the strut, or to two struts drawn as one diagram, gains
  `w₂ / 6`; so the automorphism is not the identity, and its inverse takes `w₂ / 6` away.
* It keeps the degree: a series with the one term `a` in degree `d` goes to the series with the
  one term `∂_Ω a` in degree `d`, and a series starts in degree `n` exactly when its image does.
* Its inverse is the operator of the inverse of the wheels element.
* Followed by the symmetrization map it is the Wheeling map of the completed algebras.
-/

namespace Jacobi

namespace WheelingEquivSanity

open WheelingSanity GlueSanity WheelSanity TangleSpace GradedCompletion

/-- Term by term: the term of degree `d` of the image of a series is the wheeling map of open
diagrams applied to the term of degree `d` of the series. -/
theorem component_wheelingEquiv (k : Type*) [Field k] [CharZero k] (d : ℕ)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    component _ d (wheelingEquiv k x) = wheelingMap k () (Or.inl rfl) (component _ d x) :=
  component_mapL (wheelingMap k () (Or.inl rfl))
    (fun _ _ hx => _root_.Jacobi.wheelingMap_mem_degreePart k () (Or.inl rfl) hx) d x

/-- An open diagram of degree `d` has at most `2 d + 1` legs, so the part of degree `d` lies in
the span of the diagrams with at most `2 d + 1` legs. -/
theorem degreePart_le_span_numLegs_le (k : Type*) [CommRing k] (d : ℕ) :
    degreePart k (fun _ : Unit => SiteKind.asterisk) d ≤
      Submodule.span k
        {x | ∃ D : TangleDiagram Unit, D.numLegs () ≤ 2 * d + 1 ∧ x = TangleSpace.of k _ D} := by
  refine Submodule.span_mono ?_
  rintro _ ⟨D, hD, rfl⟩
  refine ⟨D, ?_, rfl⟩
  have h1 : D.numLegs () = Fintype.card D.L := by
    rw [← D.sum_numLegs, Fintype.sum_unique]
  have h2 : D.degree = (Fintype.card D.V + Fintype.card D.L) / 2 := rfl
  change D.numLegs () ≤ 2 * d + 1
  omega

/-- The formula of the source: on the term of degree `d` of a series the wheeling map is the
exponential of the operator `∑ b_m ∂_{w_m}` of the wheels with the modified Bernoulli numbers
as coefficients. If the term is a combination of diagrams with at most `N` legs, then
`∂_Ω = ∑_{j ≤ N} (∑_{m ≤ N} b_m ∂_{w_m}) ^ j / j!` on it, the powers being composites; the
further terms of both sums act by zero, and `b_m = 0` unless `m` is even and positive. -/
theorem component_wheelingEquiv_eq_sum_pow (k : Type*) [Field k] [CharZero k] {N d : ℕ}
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hx : component _ d x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram Unit, D.numLegs () ≤ N ∧ x = TangleSpace.of k _ D}) :
    component _ d (wheelingEquiv k x)
      = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
          ((∑ m ∈ Finset.range (N + 1),
            algebraMap ℚ k (modifiedBernoulli m) • diffOp k () (Or.inl rfl) (wheel k m)) ^ j)
            (component _ d x) := by
  rw [component_wheelingEquiv]
  exact _root_.Jacobi.wheelingMap_eq_sum_pow k () (Or.inl rfl) hx

/-- The formula of the source in every degree: on the term of degree `d` of any series, the sums
up to `2 d + 1` give the wheeling map. -/
theorem component_wheelingEquiv_eq_sum_pow_degree (k : Type*) [Field k] [CharZero k] (d : ℕ)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    component _ d (wheelingEquiv k x)
      = ∑ j ∈ Finset.range (2 * d + 1 + 1), (j.factorial : k)⁻¹ •
          ((∑ m ∈ Finset.range (2 * d + 1 + 1),
            algebraMap ℚ k (modifiedBernoulli m) • diffOp k () (Or.inl rfl) (wheel k m)) ^ j)
            (component _ d x) :=
  component_wheelingEquiv_eq_sum_pow k (degreePart_le_span_numLegs_le k d (component_mem d x))

/-- The wheeling map fixes the unit, the series whose only term is the empty diagram. -/
theorem wheelingEquiv_one (k : Type*) [Field k] [CharZero k] : wheelingEquiv k 1 = 1 := by
  ext d
  rw [component_wheelingEquiv, component_one]
  split_ifs with h
  · exact _root_.Jacobi.wheelingMap_one k
  · rw [map_zero]

/-- The wheeling map fixes the strut: if the term of degree one of a series is the strut, so is
the term of degree one of its image. -/
theorem component_one_wheelingEquiv (k : Type*) [Field k] [CharZero k]
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 1 x = TangleSpace.of k _ SmallDiagram.strut) :
    component _ 1 (wheelingEquiv k x)
      = TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut := by
  rw [component_wheelingEquiv, hx, wheelingMap_of_strut]

/-- The wheeling map on the square of the strut, `∂_Ω (⌢²) = ⌢² + w₂ / 6`: if the term of
degree two of a series is the square of the strut, the term of degree two of its image is the
square of the strut plus a sixth of the wheel with two spokes. -/
theorem component_two_wheelingEquiv
    (x : GradedCompletion (degreePart ℚ (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 2 x
      = TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ^ 2) :
    component _ 2 (wheelingEquiv ℚ x)
      = TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ^ 2
        + (1 / 6 : ℚ) • wheel ℚ 2 := by
  rw [component_wheelingEquiv, hx, wheelingMap_strut_sq, component_two_wheelsElement_eq,
    smul_smul]
  norm_num

/-- The wheeling map on two struts side by side, as one open diagram with four legs: the series
with this one term, in degree two, goes to a series whose term of degree two is the diagram
plus `w₂ / 6`. -/
theorem component_two_wheelingEquiv_parallelChords :
    component _ 2 (wheelingEquiv ℚ (ofHomogeneous _ 2
        ⟨TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.parallelChords,
          of_mem_degreePart ℚ _ SmallDiagram.parallelChords⟩))
      = TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.parallelChords
        + (1 / 6 : ℚ) • wheel ℚ 2 := by
  rw [component_wheelingEquiv, component_ofHomogeneous_self]
  exact wheelingMap_of_parallelChords ℚ

/-- The same value on two struts drawn as another diagram with four legs. -/
theorem component_two_wheelingEquiv_twoStruts
    (x : GradedCompletion (degreePart ℚ (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 2 x = TangleSpace.of ℚ _ twoStruts) :
    component _ 2 (wheelingEquiv ℚ x)
      = TangleSpace.of ℚ _ twoStruts + (1 / 6 : ℚ) • wheel ℚ 2 := by
  rw [component_wheelingEquiv, hx]
  exact wheelingMap_twoStruts

/-- The wheeling map is not the identity. -/
theorem wheelingEquiv_ne_refl : wheelingEquiv ℚ ≠ LinearEquiv.refl ℚ _ := by
  intro h
  have h1 := component_two_wheelingEquiv_parallelChords
  rw [h, LinearEquiv.refl_apply, component_ofHomogeneous_self] at h1
  exact smul_ne_zero (by norm_num) wheel_two_rat_ne_zero (add_eq_left.mp h1.symm)

/-- The wheeling map fixes the wheel `w₂`: if the term of degree two of a series is the wheel
with two spokes, so is the term of degree two of its image. -/
theorem component_two_wheelingEquiv_of_wheel (k : Type*) [Field k] [CharZero k]
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 2 x = wheel k 2) :
    component _ 2 (wheelingEquiv k x) = wheel k 2 := by
  rw [component_wheelingEquiv, hx, wheelingMap_wheel_two]

/-- The inverse of the wheeling map on the square of the strut: if the term of degree two of a
series is the square of the strut, the term of degree two of its image under the inverse is
the square of the strut minus `w₂ / 6`. -/
theorem component_two_wheelingEquiv_symm
    (x : GradedCompletion (degreePart ℚ (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 2 x
      = TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ^ 2) :
    component _ 2 ((wheelingEquiv ℚ).symm x)
      = TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ^ 2
        - (1 / 6 : ℚ) • wheel ℚ 2 := by
  have hinj := (_root_.Jacobi.wheelingMap_bijective (k := ℚ)
    (κ := fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)).1
  apply hinj
  rw [← component_wheelingEquiv, LinearEquiv.apply_symm_apply, hx, map_sub, map_smul,
    wheelingMap_strut_sq, component_two_wheelsElement_eq, wheelingMap_wheel_two, smul_smul]
  module

/-- The wheeling map keeps the degree: the series with the one term `a` in degree `d` goes to
the series with the one term `∂_Ω a` in degree `d`. -/
theorem wheelingEquiv_ofHomogeneous (k : Type*) [Field k] [CharZero k] (d : ℕ)
    (a : degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    wheelingEquiv k (ofHomogeneous _ d a)
      = ofHomogeneous _ d ⟨wheelingMap k () (Or.inl rfl) a,
          _root_.Jacobi.wheelingMap_mem_degreePart k () (Or.inl rfl) a.2⟩ := by
  ext e
  rw [component_wheelingEquiv, component_ofHomogeneous, component_ofHomogeneous]
  split_ifs with h
  · rfl
  · rw [map_zero]

/-- A series of open diagrams has no terms of degree below `n` exactly when its image under
the wheeling map has none. -/
theorem wheelingEquiv_mem_degreeGE_iff (k : Type*) [Field k] [CharZero k] {n : ℕ}
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} :
    wheelingEquiv k x ∈ degreeGE _ n ↔ x ∈ degreeGE _ n := by
  have hinj := (_root_.Jacobi.wheelingMap_bijective (k := k)
    (κ := fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)).1
  rw [mem_degreeGE, mem_degreeGE]
  refine forall₂_congr fun d _ => ?_
  rw [component_wheelingEquiv]
  exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

/-- The inverse of the wheeling map is the operator of the inverse of the wheels element: the
wheels element has an inverse `Ω⁻¹` in the completed algebra of open diagrams, and on a term of
degree `d` that is a combination of diagrams with at most `N` legs the inverse of the wheeling
map is the sum of the operators of the terms of `Ω⁻¹` of degree at most `N`. -/
theorem wheelingEquiv_symm_eq (k : Type*) [Field k] [CharZero k] :
    ∃ Ω' : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)),
      wheelsElement k * Ω' = 1 ∧
        ∀ (N d : ℕ) (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))),
          component _ d x ∈ Submodule.span k
            {x | ∃ D : TangleDiagram Unit, D.numLegs () ≤ N ∧ x = TangleSpace.of k _ D} →
          component _ d ((wheelingEquiv k).symm x)
            = (∑ e ∈ Finset.range (N + 1),
                diffOp k () (Or.inl rfl) (component _ e Ω')) (component _ d x) := by
  obtain ⟨Ω', h1, h2⟩ := _root_.Jacobi.exists_wheelsElement_inverse k
    (κ := fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)
  have hinj := (_root_.Jacobi.wheelingMap_bijective (k := k)
    (κ := fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)).1
  refine ⟨Ω', h1, fun N d x hx => hinj ?_⟩
  rw [← component_wheelingEquiv, LinearEquiv.apply_symm_apply]
  exact ((h2 N _ hx).2).symm

/-- Link: the Wheeling map of the completed algebras, from series of open diagrams to series
of diagrams on a circle, is the wheeling map followed by the symmetrization map. -/
theorem completedWheeling_eq (k : Type*) [Field k] [CharZero k]
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    completedWheeling k x = completedSymmetrization k (wheelingEquiv k x) :=
  rfl

end WheelingEquivSanity

end Jacobi

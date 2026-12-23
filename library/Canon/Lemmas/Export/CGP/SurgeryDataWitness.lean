/-
Examples of surgery along framed links and of values of classes on closed curves.
-/
import Canon.Export.CGP.SurgeryData
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.CGP.Modification.CubeClass
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold3.SurgeryMapOrientation
import Canon.Lemmas.Manifold3.UnknotTwistSurgery
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Examples of surgery along framed links and of values on closed curves

The empty link with the identity and the unknot of framing `-1` with the twist both give the
3-sphere; another framing on the same tube, or the other orientation, does not fit.  On the
circle the class of winding number takes the degree of a closed curve times its coefficient.

## Main results

* `Export.isSurgeryAlong_empty`, `Export.isSurgeryAlong_unknot_neg_one`: the 3-sphere as surgery.
* `Export.loopValue_circleValueClass`: the value on a curve of the circle is its degree.
* `Export.isNotIntegral_circleValueClass_iff`: integrality of the classes of the circle.
-/

open AlgebraicTopology CGP Metric
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace Export

open Knot.SphereTube Manifold3.UnknotSurgery

/-- The 3-sphere is surgery on the empty framed link, through the identity. -/
theorem isSurgeryAlong_empty (f : Fin 0 → ℤ) :
    IsSurgeryAlong ⟨CGP.emptyLink, f⟩ CGP.emptyTube (Manifold.sphereOrientation 3) id :=
  ⟨fun i => i.elim0, CGP.isSurgeryMap_id_emptyTube⟩

/-- The 3-sphere is surgery on the unknot of framing `-1`, through the twist. -/
theorem isSurgeryAlong_unknot_neg_one :
    IsSurgeryAlong ⟨greatCircle, fun _ => -1⟩ (tube (-1)) (Manifold.sphereOrientation 3)
      unknotTwist :=
  ⟨fun i => by rw [Subsingleton.elim i 0]; exact sphereLinkingNumber_corePair_tube (-1),
    isSurgeryMap_unknotTwist⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- One map exhibits a manifold as surgery on a link for one orientation only, when the link
does not fill the sphere. -/
theorem not_isSurgeryAlong_neg
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Tb : Knot.Tube L.toLink} {o : Manifold.Orientation I M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryAlong L Tb o g)
    (hne : Nonempty L.toLink.complement) : ¬ IsSurgeryAlong L Tb (-o) g := fun h' =>
  h.2.not_neg hne h'.2

section Values

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {G : Type v} [AddCommGroup G]

/-- The value on a closed curve is additive in the class. -/
theorem loopValue_add (w w' : singularCohomologyB ℤ X G 1) (μ : C(Circle, X)) :
    loopValue (w + w') μ = loopValue w μ + loopValue w' μ :=
  map_add _ _ _

/-- The value of a pulled-back class on a closed curve is the value on the image curve. -/
theorem loopValue_map (f : C(X, Y)) (w : singularCohomologyB ℤ Y G 1) (μ : C(Circle, X)) :
    loopValue (singularCohomologyB.map ℤ G 1 f w) μ = loopValue w (f.comp μ) :=
  singularCohomologyB.evalLoop_map f _ w

/-- The zero class is integral. -/
theorem not_isNotIntegral_zero :
    ¬ IsNotIntegral (0 : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) := by
  rintro ⟨y, γ, h⟩
  exact h 0 (by rw [map_zero, Int.cast_zero, QuotientAddGroup.mk_zero])

end Values

section Circle

variable {G : Type} [AddCommGroup G]

/-- On a closed curve of the circle, the winding class with coefficient `a` takes the degree
times `a`. -/
theorem loopValue_circleValueClass (a : G) (μ : C(Circle, Circle)) :
    loopValue (circleValueClass G a) μ = Circle.degree μ • a := by
  have h := evalLoop_map_circleValueClass μ a
    (FundamentalGroup.circleLoop (ContinuousMap.id Circle))
  rw [singularCohomologyB.evalLoop_map] at h
  refine Eq.trans h ?_
  congr 1
  exact congrArg Multiplicative.toAdd (Circle.fundamentalGroupEquiv_circleClass μ)

/-- The winding class with coefficient `a` takes `a` on the circle run once. -/
theorem loopValue_circleValueClass_id (a : G) :
    loopValue (circleValueClass G a) (ContinuousMap.id Circle) = a := by
  rw [loopValue_circleValueClass, Circle.degree_id, one_zsmul]

end Circle

/-- The winding class of the circle is not integral exactly when its coefficient is not the
residue of an integer. -/
theorem isNotIntegral_circleValueClass_iff (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsNotIntegral (circleValueClass (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) a) ↔
      ∀ k : ℤ, a ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · rintro ⟨y, γ, h⟩ k rfl
    obtain ⟨d, hd⟩ : ∃ d : ℤ, singularCohomologyB.evalLoop ℤ _ γ (circleValueClass
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
          d • ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
      have h1 := evalLoop_map_circleValueClass (ContinuousMap.id Circle)
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ
      rw [singularCohomologyB.evalLoop_map] at h1
      exact ⟨_, h1⟩
    refine h (d * k) (hd.trans ?_)
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_mul]
  · intro h
    refine ⟨_, FundamentalGroup.circleLoop (ContinuousMap.id Circle), fun k hk => h k ?_⟩
    exact (loopValue_circleValueClass_id a).symm.trans hk

end Export

end

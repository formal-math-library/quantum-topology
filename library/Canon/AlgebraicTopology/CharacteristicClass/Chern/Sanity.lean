import Canon.AlgebraicTopology.CharacteristicClass.Chern

/-!
# Tests for Chern classes

* The chart of the torus sends `1` to the anticlockwise quarter turn of the first factor and `i`
  to that of the second.
* Both a class and its negative can only be the class of the complex orientation when twice the
  product of the two degree-one classes of the torus vanishes.
* In rank zero `c₀ = 1`, and the classes above the rank vanish.
-/

namespace Bundle.ChernSanity

open CategoryTheory Opposite Bundle TopPair

/-- The vector `1` goes a quarter turn anticlockwise in the first factor. -/
theorem torusChart_one : Complex.torusChart (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) =
    (Circle.exp (Real.pi / 2), 1) := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (2 * Real.arctan ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) 0).re) = _
    rw [show ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) 0).re = 1 by simp, Real.arctan_one]
    congr 1; ring
  · show Circle.exp (2 * Real.arctan ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) 0).im) = _
    simp

/-- The vector `i` goes a quarter turn anticlockwise in the second factor. -/
theorem torusChart_I : Complex.torusChart (EuclideanSpace.single (0 : Fin 1) Complex.I) =
    (1, Circle.exp (Real.pi / 2)) := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (2 * Real.arctan ((EuclideanSpace.single (0 : Fin 1) Complex.I) 0).re) = _
    simp
  · show Circle.exp (2 * Real.arctan ((EuclideanSpace.single (0 : Fin 1) Complex.I) 0).im) = _
    rw [show ((EuclideanSpace.single (0 : Fin 1) Complex.I) 0).im = 1 by simp, Real.arctan_one]
    congr 1; ring

variable {T : OrdinaryCohomologyWithCup.{0} ℤ}

/-- The conjugate orientation is excluded: if `w` and `-w` both are the class of the complex
orientation, twice the product of the two degree-one classes of the torus vanishes. -/
theorem add_self_eq_zero_of_isComplexOrientationClass_neg
    {w : (T.A ((2 * 1 : ℕ) : ℤ)).obj (op (TopPair.ofSubset (X := TopCat.of (EuclideanSpace ℂ (Fin 1))) {v | v ≠ 0}))}
    (h : IsComplexOrientationClass T w) (h' : IsComplexOrientationClass T (-w))
    (a : (incl.op ⋙ T.A 1).obj (op (TopCat.of Circle))) (ha : AddSubgroup.zmultiples a = ⊤)
    (v : (T.A ((2 * 1 : ℕ) : ℤ)).obj
      (op (TopPair.ofSubset (X := TopCat.of (Circle × Circle)) {p | p ≠ 1})))
    (hv : ((T.A _).map Complex.torusChartPair.op).hom v = w) :
    ((T.A _).map (TopPair.j _).op).hom v + ((T.A _).map (TopPair.j _).op).hom v = 0 := by
  have h1 := h a ha v hv
  have h2 := h' a ha (-v) (by rw [map_neg, hv])
  rw [map_neg, ← h1] at h2
  exact (congrArg (_ + ·) h2.symm).trans (add_neg_cancel _)

/-- The zeroth Chern class of a bundle of rank zero is the unit. -/
theorem chernClass_zero_rankZero (c : ChernClasses T) {B : Type} [TopologicalSpace B]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin 0)) E)] [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace ℂ (Fin 0)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin 0)) E] : c.chernClass 0 0 E = T.one (TopCat.of B) := by
  rw [c.chernClass_self 0 E, c.thomClass_zero E]
  exact T.map_one _

/-- Above the rank the classes vanish. -/
theorem chernClass_succ_rankZero (c : ChernClasses T) (i : ℕ) {B : Type} [TopologicalSpace B]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin 0)) E)] [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace ℂ (Fin 0)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin 0)) E] : c.chernClass (i + 1) 0 E = 0 :=
  c.chernClass_of_lt _ _ (Nat.succ_pos i) E

end Bundle.ChernSanity

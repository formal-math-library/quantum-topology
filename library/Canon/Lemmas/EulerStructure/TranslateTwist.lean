/-
Translates of Euler structures are given by twists.
-/
import Canon.EulerStructure.Translate
import Canon.Lemmas.EulerStructure.CurveNeighborhood
import Canon.Lemmas.FurtherTheory.ChargeChern.TubeAction

/-!
# Translates of Euler structures are given by twists

A vector field which is twisted along a knot gives the translate of the Euler structure by the class
of the knot, and all translates arise so.

* `SmoothEulerStructure.isTranslate_iff_exists_isTwist`: translates are classes of twisted fields.
* `SmoothEulerStructure.IsTranslate.of_isTwistOn`: the case of a knot with a tube.
-/

universe u v w

open scoped Manifold ContDiff
open Set AlgebraicTopology FurtherTheory.IsEulerChernClass

namespace SmoothEulerStructure

section Boundary

variable {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] {V : ℝ × ℂ → M}

/-- A solid torus about a knot is a regular neighbourhood. -/
theorem isRegularNeighborhood_of_isSolidTorus (hV : IsSolidTorus I V) :
    IsRegularNeighborhood I V :=
  ⟨hV.1, 1, .inl rfl, (isSolidTorus_iff.1 hV).2⟩

variable [IsManifold I ∞ M] {h : ((singularHomologyFunctor (ModuleCat.{w} ℤ) 1).obj
  (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of M)} {s t : SmoothEulerStructure I M}

/-- The class of a field twisted along a knot is a translate by the class of the knot. -/
theorem IsTranslate.of_isTwist {γ : C(stdSimplex ℝ (Fin 2), M)} {u v : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v)
    (hγ : ∀ x, γ x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0))
    (hh : cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) = h)
    (huv : IsTwist V u v) : IsTranslate h (mk u hu) (mk v hv) :=
  ⟨V, γ, u, v, hu, hv, isRegularNeighborhood_of_isSolidTorus huv.1, hγ, hh, huv.2.1, huv.2.2, rfl,
    rfl⟩

/-- In an oriented manifold the translates are the classes of the fields twisted along a knot. -/
theorem isTranslate_iff_exists_isTwist (o : Manifold.Orientation I M) :
    IsTranslate h s t ↔ ∃ (V : ℝ × ℂ → M) (γ : C(stdSimplex ℝ (Fin 2), M))
      (u v : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u)
      (hv : IsRelativeVectorField I v), IsTwist V u v ∧
        (∀ x, γ x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)) ∧
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) = h ∧
        mk u hu = s ∧ mk v hv = t := by
  constructor
  · rintro ⟨V, γ, u, v, hu, hv, ⟨hd, τ, hτ, hV⟩, hγ, hh, hon, hoff, hs, ht⟩
    exact ⟨V, γ, u, v, hu, hv, ⟨isSolidTorus_of_orientation o hd hτ hV, hon, hoff⟩, hγ, hh, hs, ht⟩
  · rintro ⟨V, γ, u, v, hu, hv, huv, hγ, hh, rfl, rfl⟩
    exact .of_isTwist hu hv hγ hh huv

end Boundary

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {s t : SmoothEulerStructure (𝓡 3) M}

/-- The class of a field twisted along a knot with a tube is a translate by the class of the
knot. -/
theorem IsTranslate.of_isTwistOn {K : Knot.Link (𝓡 3) M 1} (V : Knot.Tube K)
    {γ : C(stdSimplex ℝ (Fin 2), M)} {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (hγ : ∀ x, γ x = K 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hh : cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) = h)
    (huv : Manifold3.IsChargeStructure.IsTwistOn univ V u v) :
    IsTranslate h (mk u hu) (mk v hv) :=
  .of_isTwist hu hv (fun x => (hγ x).trans (V.core 0 _).symm) hh ((isTwist_tube_iff V).2 huv)

end SmoothEulerStructure

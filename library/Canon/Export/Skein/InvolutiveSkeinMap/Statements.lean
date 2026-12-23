import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic

/-!
# Involutive maps of skein algebras

A self map of a surface that is an involution on the generic skein algebra and the identity at
`A = -1` is the identity at every parameter over every complex algebra.
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u v w t

namespace Export

/-- Let `F` be an oriented smooth surface, possibly with boundary, and `f` a smooth injective
orientation-preserving map of `F` to itself.  Suppose the map that `f` induces on the Kauffman
bracket skein algebra over `ℂ[T, T⁻¹]` at `A = T` is an involution and the one over `ℂ` at
`A = -1` is the identity.  Then the induced map is the identity over every commutative ring `S`
with a ring homomorphism from `ℂ`, at every unit of `S`.

Catalogue: qt-thm-w-export-map-eq-self-of-involutive -/
theorem skeinMap_eq_id_of_involutive {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type v} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type w} [TopologicalSpace F] [T2Space F]
    [ChartedSpace H F] [IsManifold I ∞ F] (o : Manifold.Orientation I F) (f : F → F)
    (hf : ContMDiff I I ∞ f) (hinj : Function.Injective f) (ho : o.Preserves o f)
    (hinv :
      (Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o)
          ℂ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit (Prod.map f id)).comp
        (Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o)
          ℂ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit (Prod.map f id)) = LinearMap.id)
    (hid : Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) ℂ
      (-1 : ℂˣ) (Prod.map f id) = LinearMap.id)
    (S : Type t) [CommRing S] (hS : Nonempty (ℂ →+* S)) (a : Sˣ) :
    Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) S a
      (Prod.map f id) = LinearMap.id :=
  sorry

end Export

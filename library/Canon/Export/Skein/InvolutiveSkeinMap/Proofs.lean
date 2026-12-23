import Canon.Export.Skein.InvolutiveSkeinMap.Statements
import Canon.Lemmas.Export.Skein.InvolutiveMap

/-!
# Proof that involutive skein maps trivial at `A = -1` are trivial
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u v w t

attribute [local instance 10000] ContMDiffAdd.toIsManifold

namespace Export

-- the imports put the multiplicative path to `IsManifold` first; the statement has the additive one
attribute [local instance 10000] ContMDiffAdd.toIsManifold

/-- A surface map that is an involution on the generic skein algebra and trivial at `A = -1` is
trivial at every parameter over every ring under `ℂ`.

Route: the generic skein algebra is free, so the difference `d` of the induced map and the
identity, which satisfies `d² = -2d` and vanishes modulo `T + 1`, has coordinates divisible by
every power of `T + 1` and is zero; the other parameters follow by change of coefficients. -/
theorem skeinMap_eq_id_of_involutive_proved {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
      (Prod.map f id) = LinearMap.id := by
  obtain ⟨g⟩ := hS
  exact LinearMap.ext fun x => map_eq_self_of_generic_involution hE hf hinj ho
    (LaurentPolynomial.isUnit_T 1).unit_spec (fun y => LinearMap.congr_fun hinv y)
    (fun y => LinearMap.congr_fun hid y) g a x

end Export

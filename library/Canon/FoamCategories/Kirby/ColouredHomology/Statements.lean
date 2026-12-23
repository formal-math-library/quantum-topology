/-
Invariance of Kirby-coloured Khovanov homology: statement.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Kirby.HandleSlide
import Canon.Kirby.TwoHandlebody
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Kirby-coloured Khovanov homology is an invariant of 2-handlebodies

Framed oriented links of the 3-sphere with orientation-preservingly diffeomorphic 2-handlebodies
have isomorphic bigraded Kirby-coloured Khovanov homology.
-/

open CategoryTheory
open scoped Manifold ContDiff
open Metric

namespace FoamCat.KirbyColour

/-- **Kirby-coloured Khovanov homology is an invariant of 2-handlebodies.**  Over a field of
characteristic zero there is a lasagna algebra of functorial `gl₂` Khovanov–Rozansky homology
`KhR₂`, every framed oriented link `L` of `S³` has a 2-handlebody `X_L`, and it has the homology
`KhR₂(L(ω))` of its satellite with the Kirby colour, bigraded by half-integers.  If the
2-handlebodies of two links are diffeomorphic preserving the orientations, these homologies are
isomorphic in each bidegree, with no shift.  In particular they are for links isotopic as framed
links, with components renumbered or any of them reversed, and for links related by a handle slide.
Which of these algebras stands for `KhR₂` does not matter: it may be chosen differently for the two
links.

Catalogue: qt-thm-w-kirby-coloured-khovanov-homology-is-an-invariant

First proved or stated (we believe): Hogancamp, Rose, Wedrich (2022), A Kirby color for Khovanov homology; Ren, Willis (2024), Khovanov homology and exotic 4-manifolds.
See more: hrw-kirby-color-khovanov p.6
See more: ren-willis-khovanov-homology-exotic p.45
Convention: `KhR₂` enters as any lasagna algebra with `IsFoamKhRAlgebra`, one of which exists; the choice plays no role, so `K` and `K'` may differ; `L(ω)` has no orientation, so it has the renormalized homology (Ren–Willis p.45, `IsRenormalizedKirbyKhR`): in oriented degrees reversing a component shifts summands and the claim is false. -/
theorem kirbyColouredKhR_invariant (k : Type) [Field k] [CharZero k] :
    (∃ A : Lasagna.Theory.{0} k 2, IsFoamKhRAlgebra A) ∧
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W),
        haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
        _root_.Kirby.IsTwoHandlebody L W o) ∧
    ∀ K : {A : Lasagna.Theory.{0} k 2 // IsFoamKhRAlgebra A},
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ H, IsRenormalizedKirbyKhR K.1 L H) ∧
    ∀ (K' : {A : Lasagna.Theory.{0} k 2 // IsFoamKhRAlgebra A}) (n n' : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (H H' : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)),
      IsRenormalizedKirbyKhR K.1 L H → IsRenormalizedKirbyKhR K'.1 L' H' →
      (∀ (W W' : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W']
        [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
        (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W'),
        haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
        haveI : IsManifold (𝓡∂ 4) 1 W' := IsManifold.of_le (n := ∞) (by simp)
        _root_.Kirby.IsTwoHandlebody L W o → _root_.Kirby.IsTwoHandlebody L' W' o' →
        (∃ f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W', o.Preserves o' f) →
        ∀ p, Nonempty (H p ≅ H' p)) ∧
      (L.IsotopicB L' ∨ _root_.Kirby.IsHandleSlide L L' →
        ∀ p, Nonempty (H p ≅ H' p)) :=
  sorry

end FoamCat.KirbyColour

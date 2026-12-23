/-
The Mumford–Morita–Miller classes of the mapping class group of a closed surface.
-/
import Canon.StableMappingClass.Kappa

/-!
# Mumford–Morita–Miller classes of closed surfaces

The universal bundle of closed surfaces of genus at least two is read through fundamental groups:
it is the homomorphism `Mod(S, x) → Mod(S)` that forgets the point `x`.  Its vertical tangent bundle
has an Euler class `e`, and the integral of `e ^ (i + 1)` along the fibre is the `i`th
Mumford–Morita–Miller class `e_i`.

## Main definitions

* `FurtherTheorems.MMMClass.IsEulerClass k o x e`: `e` is the Euler class of the vertical tangent
  bundle.
* `FurtherTheorems.MMMClass.IsMMMClass k o i κ`: `κ` is the `i`th Mumford–Morita–Miller class.
-/

open scoped Manifold ContDiff
open StableMappingClass

noncomputable section

namespace FurtherTheorems.MMMClass

variable (k : Type) [CommRing k] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S)

/-- The class `e ∈ H²(Mod(S, x); k)` is the **Euler class of the vertical tangent bundle** of the
universal bundle of closed surfaces, read at the marked point `x` of the fibre: the class of the
central extension `0 → ℤ → Mod(S₁) → Mod(S, x) → 1`.  Here `S₁` is a surface with boundary from
which `S` arises by gluing on a disc around `x`, the map of mapping class groups is the extension by
the identity, and the integer `1` is the left Dehn twist along the boundary.

Original citation: Morita, Characteristic classes of surface bundles.
See more: standard notion (Morita, Structure of the mapping class groups of surfaces: a survey and a prospect,
arXiv:math/9911258, §3 (after Morita, 1987))
Convention: the factor set stands on the left and `1` is the left twist, so the class is the Euler class for the orientation of the surface, of value `2 - 2g` on the fibre; `S₁`, the gluing and the twist are no data, any serve. -/
def IsEulerClass (x : S)
    (e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2) : Prop :=
  ∃ (S₁ : Type) (_ : TopologicalSpace S₁) (_ : ChartedSpace (EuclideanHalfSpace 2) S₁)
    (_ : IsManifold (𝓡∂ 2) ∞ S₁) (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (f : S₁ → S)
    (cap : Surface.Mod o₁ (∅ : Set S₁) →* Surface.Mod o ({x} : Set S))
    (t : Surface.Mod o₁ (∅ : Set S₁)),
    IsGluingOn o₁ o f 0 1 ∧ x ∉ Set.range f ∧ IsPointedExtensionHom o₁ o x cap f ∧
      IsLeftBoundaryTwist o₁ t ∧ IsExtensionClass cap t e

/-- The class `κ ∈ H^(2i)(Mod(S); k)` is the **`i`th Mumford–Morita–Miller class** `e_i` of the
closed oriented surface `S` of genus `g ≥ 2`: the integral of `e ^ (i + 1)` along the fibre of the
universal bundle `Mod(S, x) → Mod(S)`, for the Euler class `e` of the vertical tangent bundle and
the fundamental class of the fibre on which `e` takes the value `2 - 2g`.

See more: mss-torelli-group-johnson p.2
See more: standard notion (Morita, Structure of the mapping class groups of surfaces: a survey and a prospect,
arXiv:math/9911258, §3; Church, Farb and Thibault, On the geometric nature of characteristic classes
of surface bundles, arXiv:1103.0218 (after Morita, 1987))
Convention: p.2 has the first class, `i = 1`, for `k = ℤ`; here `k` is any integral domain of characteristic zero, where `2 - 2g ≠ 0` fixes the fundamental class of the fibre; bundles are read through fundamental groups, which needs `g ≥ 2`; in genus 0 and 1 no class satisfies this. -/
@[nolint unusedArguments]
def IsMMMClass [IsDomain k] [CharZero k] (i : ℕ)
    (κ : groupCohomology (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) (2 * i)) : Prop :=
  ∃ (g : ℕ) (x : S) (e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2)
    (T : ∀ n : ℕ, (Fin n → Surface.Mod o (∅ : Set S)) →
      FibreChain k (Surface.Mod o (∅ : Set S)) (Surface.Mod o ({x} : Set S)) (n + 2)),
    2 ≤ g ∧ Surface.IsOfType S g 0 0 ∧ IsEulerClass k o x e ∧
      IsFibreValue (forgetMarked o {x}) e (T 0 ![]) (2 - 2 * (g : k)) ∧
      IsFibreIntegral (forgetMarked o {x}) T (cupPow e i) κ

end FurtherTheorems.MMMClass

end

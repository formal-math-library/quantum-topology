/-
Links in a 3-manifold with an arc joining two components.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Links with an arc

Singular instanton homology `I^ω(Y, K)` of a closed oriented connected 3-manifold `Y` depends
on a link `K` in `Y` and on a 1-manifold `ω` with ends on `K`, which records the second
Stiefel-Whitney class of a bundle on the link complement.  This file holds the pair `(K, ω)` in
the case used for knots and links: `ω` is a single arc from one component of `K` to another.
The components are unoriented and `ω` stands for a class modulo 2, so the pair makes no use of
an orientation of the ambient manifold, and it is defined in every Hausdorff smooth manifold
modelled on `ℝ³`; the constructions that need the orientation take it as an argument.  The triples
`(Y, K, ω)` with a general curve `ω` are `InstantonFloer.LinkWithCurve`; a link with an arc in
the 3-sphere gives one, non-integral condition included
(`SingularInstanton.ArcLink.toLinkWithCurve`).  For the
unit sphere of `ℝ⁴` the arc is also given as a curve in `ℝ⁴`, and the sphere is read as the
group of unit quaternions.

## Main definitions

* `SingularInstanton.ArcLink M n`: a link with `n` components in the 3-manifold `M` with an arc
  joining two different components.
* `SingularInstanton.ArcLink.arcCoe`: for a link with an arc in the 3-sphere, the arc as a curve
  in `ℝ⁴`.
* `SingularInstanton.toQuaternion`: the point `(x₀, x₁, x₂, x₃)` of `ℝ⁴` as the quaternion
  `x₀ + x₁ i + x₂ j + x₃ k`, under which the 3-sphere is the group of unit quaternions.
* `SingularInstanton.ArcLink.singularSet`, `SingularInstanton.ArcLink.complement`: the union of the
  link and the arc, a subset of the unit quaternions, and its complement in the unit quaternions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Metric

namespace SingularInstanton

/-- A link `K` in a 3-manifold `M` together with an arc `ω` that runs from one component of
`K` to another one: the decoration `(K, ω)` of `M` from which Kronheimer and Mrowka form the
bundle on the link complement, whose second Stiefel-Whitney class is dual to `ω`.  The link is
`link`, a link in `M`, so that `M` is a Hausdorff smooth manifold modelled on `ℝ³`; its
components are parametrized circles, and neither their directions nor their order are used.
The arc `ω` is the image of `[0, 1]` under the smooth curve `arc`: on `[0, 1]` the curve has
non-zero velocity and is injective; it starts on one component of `K` and ends on another one,
and at neither end is its velocity a multiple of the velocity of `K` there; between its ends it
does not meet `K`.

See more: kronheimer-mrowka-unknot-detector p.52
See more: kronheimer-mrowka-unknot-detector p.53
Convention: section 4.3's setting, where `ω` is one arc between two components (`K♮`, `K♯`), general `ω` being `InstantonFloer.LinkWithCurve`; `K`, `ω` parametrised, only images matter; `M` any Hausdorff 3-manifold, its orientation given where needed; normal means not tangent. -/
structure ArcLink (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (n : ℕ) where
  /-- The link `K`. -/
  link : Knot.Link (𝓡 3) M n
  /-- The arc `ω`, as a curve that is used on `[0, 1]`. -/
  arc : ℝ → M
  /-- The curve is smooth. -/
  contMDiff_arc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ arc
  /-- The velocity of the arc vanishes nowhere. -/
  mfderiv_arc_ne_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) arc s ≠ 0
  /-- The arc has no double points. -/
  injOn_arc : Set.InjOn arc (Set.Icc 0 1)
  /-- Between its ends the arc does not meet the link. -/
  arc_ne_link : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ i t, arc s ≠ link i t
  /-- The arc starts on one component of the link and ends on another one, and at neither end
  is it tangent to the link. -/
  exists_ends : ∃ (i j : Fin n) (s t : ℝ), i ≠ j ∧ arc 0 = link i s ∧ arc 1 = link j t ∧
    (∀ c : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) arc 0 (1 : ℝ) ≠
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (link i) s (1 : ℝ)) ∧
    ∀ c : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) arc 1 (1 : ℝ) ≠
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (link j) t (1 : ℝ)

/-- The point `(x₀, x₁, x₂, x₃)` of `ℝ⁴` as the quaternion `x₀ + x₁ i + x₂ j + x₃ k`.  The unit
sphere of `ℝ⁴` becomes the group of quaternions of norm one. -/
def toQuaternion (x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] := ⟨x 0, x 1, x 2, x 3⟩

namespace ArcLink

variable {n : ℕ}

/-- The arc of a link with an arc in the 3-sphere, as a curve in `ℝ⁴`. -/
def arcCoe (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  (Γ.arc s : EuclideanSpace ℝ (Fin 4))

/-- The union of the link and the arc, as a set of quaternions of norm one. -/
def singularSet (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Set ℍ[ℝ] :=
  {q | (∃ i t, q = toQuaternion (Γ.link i t)) ∨
    ∃ s ∈ Set.Icc (0 : ℝ) 1, q = toQuaternion (Γ.arcCoe s)}

/-- The complement of the link and the arc in the 3-sphere of quaternions of norm one. -/
def complement (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Set ℍ[ℝ] :=
  {q | ‖q‖ = 1 ∧ q ∉ Γ.singularSet}

section Sphere

variable (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The arc of a link with an arc in the 3-sphere lies on the unit sphere of `ℝ⁴`. -/
theorem arcCoe_mem_sphere (s : ℝ) : Γ.arcCoe s ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (Γ.arc s).2

/-- The arc of a link with an arc in the 3-sphere is a smooth curve in `ℝ⁴`. -/
theorem contDiff_arcCoe : ContDiff ℝ ∞ Γ.arcCoe := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp Γ.contMDiff_arc)

/-- The velocity in `ℝ⁴` of the arc of a link with an arc in the 3-sphere vanishes nowhere on
`[0, 1]`. -/
theorem deriv_arcCoe_ne_zero {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : deriv Γ.arcCoe s ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    (Γ.contMDiff_arc.mdifferentiableAt (by simp)) (Γ.mfderiv_arc_ne_zero s hs)

/-- The arc of a link with an arc in the 3-sphere has no double points on `[0, 1]`. -/
theorem injOn_arcCoe : Set.InjOn Γ.arcCoe (Set.Icc 0 1) := fun _ hs _ ht h =>
  Γ.injOn_arc hs ht (Subtype.ext h)

/-- Between its ends the arc of a link with an arc in the 3-sphere does not meet the link. -/
theorem arcCoe_ne_link {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (i : Fin n) (t : ℝ) :
    Γ.arcCoe s ≠ Γ.link i t := fun h => Γ.arc_ne_link s hs i t (Subtype.ext h)

end Sphere

end ArcLink

end SingularInstanton

/-
Reduced singular instanton homology detects the unknot: statement.
-/
import Canon.InstantonFloer.Natural
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Reduced singular instanton homology detects the unknot

Kronheimer and Mrowka proved that the reduced singular instanton homology `I♮(K)` of a knot `K` in
the 3-sphere is infinite cyclic when `K` is the unknot and has rank at least `2` otherwise.

The group `I♮(K)` is formed from a basepoint `K 0 t` on the knot, a normal vector `v` there, a
meridian disk `D` at the basepoint, a model connection `A₀`, which records the singular bundle
data of the arc, auxiliary data `a` for the instanton complex of the link `K♮` with its arc, and
a vector field `J` tangent to `K♮`, which orients the moduli spaces: it is
`SingularInstanton.reducedHomology D a J`.  Accordingly the statement says that every point of
the knot is the centre of a meridian disk, that every meridian disk carries a model connection
with auxiliary data and a tangent vector field, and it speaks of the group of every such
choice.  The unknot of the 3-sphere is the image `Knot.unknot.toSphere` of the round plane
circle.
-/

open scoped Manifold Quaternion

namespace SingularInstanton

/-- **Reduced singular instanton homology detects the unknot** (Kronheimer and Mrowka).  Let `K`
be a knot in the 3-sphere.  Every point of `K` is the centre of a meridian disk of `K`, and every
meridian disk `D` of `K` carries a model connection with auxiliary data for the instanton
complex of the link `K♮` with its arc and a vector field without zeros that is tangent to `K♮`.
For every meridian disk `D`, every model connection `A₀`, a connection form on the 3-sphere in
the left-invariant frame, all auxiliary data `a` and every such vector field `J`, the reduced
singular instanton homology `I♮(K)`, an abelian group, satisfies: if `K` is the unknot, that is, isotopic to the standard
unknotted circle of the 3-sphere, then `I♮(K)` is isomorphic to the group of integers; the rank
of `I♮(K)` is `1` if and only if `K` is the unknot; and if `K` is not the unknot then the rank of
`I♮(K)` is at least `2`.

Catalogue: qt-thm-newst-146
Convention: the singular bundle data are given by the model connection `A₀`, which is not free: auxiliary data require it to be a model singular connection (`SingularInstanton.IsSingularModel`), flat near `K♮ ∪ ω` with traceless holonomy around `K♮` and holonomy `-1` around `ω`, so that `w₂` is dual to `ω`.
First proved or stated (we believe): Kronheimer, Mrowka (2010), Knots, sutures, and excision; Kronheimer, Mrowka (2011), Khovanov homology is an unknot-detector. -/
theorem reducedHomology_detects_unknot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ t : ℝ, ∃ v : TangentSpace (𝓡 3) (K 0 t), Nonempty (MeridianDisk K 0 t v)) ∧
      (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K 0 t)) (D : MeridianDisk K 0 t v),
        (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData D.arcLink A₀)) ∧
          Nonempty (TangentField D.arcLink.link)) ∧
      ∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K 0 t)) (D : MeridianDisk K 0 t v)
        (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link),
        (K.IsotopicB Knot.unknot.toSphere → Nonempty (reducedHomology D a J ≃+ ℤ)) ∧
          (Module.rank ℤ (reducedHomology D a J) = 1 ↔ K.IsotopicB Knot.unknot.toSphere) ∧
          (¬K.IsotopicB Knot.unknot.toSphere → 2 ≤ Module.rank ℤ (reducedHomology D a J)) :=
  sorry

end SingularInstanton

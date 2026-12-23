/-
The spectral sequence of Kronheimer and Mrowka from reduced Khovanov cohomology to reduced
singular instanton homology: statement.
-/
import Canon.Diagram.Pointed
import Canon.Homology.FiniteFiltration
import Canon.Homology.SpectralSequence
import Canon.InstantonFloer.Natural
import Canon.Khovanov.Reduced
import Mathlib.Algebra.DirectSum.Basic

/-!
# From reduced Khovanov cohomology to reduced singular instanton homology

Kronheimer and Mrowka's spectral sequence starts at the reduced Khovanov cohomology of the mirror
image of a link in the 3-sphere and converges to the reduced singular instanton homology `I♮` of
the link, all as abelian groups.

The group `I♮(K)` is formed from a basepoint `K i t` on the component `i` of the link, a normal
vector `v` there, a meridian disk `D` at the basepoint, a model connection `A₀`, which records
the singular bundle data of the arc, auxiliary data `a` for the instanton complex and a vector
field `J` tangent to the link `K♮`, which orients the moduli spaces: it is
`SingularInstanton.reducedHomology D a J`.  The reduced Khovanov cohomology of the
mirror image is computed from a diagram: `(P, o)` is a diagram of `K` with a marked arc `p` on
the component `i`, as `Diagram.PD.IsPointedDiagramOfSphere` says, the mirror image `P.mirror` of
the diagram has the same arcs and is a diagram of the mirror image of `K`, and the group is the
direct sum of the groups `KhovanovB.reducedHomology ℤ P.mirror o' p i j` over all bidegrees.  A
spectral sequence is given by a filtered differential group, as in
`Canon.Homology.SpectralSequence`.
-/

open scoped Manifold Quaternion

namespace SingularInstanton

/-- **The spectral sequence of Kronheimer and Mrowka.**  Let `K` be a link in the 3-sphere and
`i` one of its components.  Every point of the component `i` is the centre of a meridian disk of
`K` with any given normal vector, that is, any tangent vector at the point that is not a multiple
of the velocity of `K` there; every meridian disk `D` carries a model connection with auxiliary
data for the instanton complex of the link `K♮` with its arc and a vector field without zeros
that is tangent to `K♮`; and `K` has a diagram with a marked arc on the component `i`.  Let `D`
be a meridian disk at a point `x = K i t` with the normal vector `v`, let `A₀` be a model
connection, a connection form on the 3-sphere in the left-invariant frame, `a` auxiliary data and
`J` such a vector field, so that `I♮(K)` is the group `reducedHomology D a J`. Let `(P, o)` be a
diagram of `K` with a marked arc `p` on the component `i`, where `p` is taken among the arcs of the
mirror image `P.mirror`, which are the arcs of `P`, and let `o'` be an orientation of `P.mirror`, a
diagram of the mirror image of `K`. Then there are a complex `C` of
abelian groups with one chain group, that is, an abelian group with an endomorphism `d` of square
zero, and a finite length filtration `F` of `C` with the following properties. The
second page of the spectral sequence of `(C, d, F)`, the sum of its terms `E_2^q`, is isomorphic to
the reduced Khovanov cohomology of `P.mirror` marked at `p`, the sum of its groups over all
bidegrees, which does not depend on the orientation `o'`. The spectral sequence converges to the
homology `ker d / im d`. And this homology is isomorphic to `I♮(K)`.

Catalogue: qt-thm-kronheimer-mrowka-spectral-sequence
Convention: the second page and the reduced Khovanov cohomology are compared as abelian groups, each the sum of its graded parts; the mirror of the link enters as the mirror of the diagram, with the same arcs, so its marked component is the mirror of the component of the basepoint; the filtration is decreasing.
First proved or stated (we believe): Kronheimer, Mrowka (2011), Khovanov homology is an unknot-detector. -/
theorem exists_spectralSequence_reducedKhovanov_reducedHomology {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) :
    (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)),
        (∀ c : ℝ, v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)) →
          Nonempty (MeridianDisk K i t v)) ∧
      (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v),
        (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData D.arcLink A₀)) ∧
          Nonempty (TangentField D.arcLink.link)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation) (p : P.Edge),
        P.IsPointedDiagramOfSphere o p K i) ∧
      ∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v)
        (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)
        (P : Diagram.PD) (o : P.Orientation) (p : P.mirror.Edge),
        P.IsPointedDiagramOfSphere o p K i → ∀ o' : P.mirror.Orientation,
          ∃ (C : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.refl Unit))
            (F : FilteredComplex.FiniteLengthFiltration C),
            Nonempty ((DirectSum ℤ fun q => FilteredComplex.page (C.d () ()).hom (C.d () ()).hom
                (fun k => F.term k ()) (fun k => F.term k ()) (fun k => F.term k ()) 2 q) ≃+
              DirectSum (ℤ × ℤ) fun ij =>
                KhovanovB.reducedHomology ℤ P.mirror o' p ij.1 ij.2) ∧
            FilteredComplex.Converges (C.d () ()).hom (C.d () ()).hom (fun k => F.term k ())
              (fun k => F.term k ()) (fun k => F.term k ()) ∧
            Nonempty ((↥(LinearMap.ker (C.d () ()).hom) ⧸
                (LinearMap.range (C.d () ()).hom).submoduleOf (LinearMap.ker (C.d () ()).hom)) ≃+
              reducedHomology D a J) :=
  sorry

end SingularInstanton

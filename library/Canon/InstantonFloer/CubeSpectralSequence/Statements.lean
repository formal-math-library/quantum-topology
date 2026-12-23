/-
The spectral sequence of Kronheimer and Mrowka from Khovanov cohomology to unreduced singular
instanton homology: statement.
-/
import Canon.Diagram.Presents
import Canon.Homology.SpectralSequence
import Canon.InstantonFloer.CubeComplex
import Canon.Khovanov.Homology
import Mathlib.Algebra.DirectSum.Basic

/-!
# From Khovanov cohomology to unreduced singular instanton homology

For a diagram of a link `K` in the 3-sphere, Kronheimer and Mrowka's spectral sequence of the
cube of resolutions has as its first page the Khovanov complex of the mirror image of the
diagram, hence as its second page the Khovanov cohomology of the mirror image of `K`, and it
converges to the unreduced singular instanton homology `I♯(K)`, all as abelian groups.

The group `I♯(K)` is formed from a ball `B` away from `K`, which carries the Hopf link, a model
connection `A₀`, which records the singular bundle data of the arc, auxiliary data `a` for the
instanton complex and a vector field `J` tangent to the link `K♯`, which orients the moduli
spaces: it is `SingularInstanton.unreducedHomology B a J`.
A diagram of `K` is an oriented code `(P, o)` with `P.IsDiagramOfSphere o K`; its mirror image
`P.mirror`, with all crossings reversed, is a diagram of the mirror image of `K`.  The cube of
resolutions of the diagram, with the smoothings `K_v` directed by a checkerboard colouring, the
cobordisms `S_vu` of its edges with their I-orientations and all the data that the instanton
groups need, is a `SingularInstanton.ResolutionCubeData P o`; the first page of its spectral
sequence is the sum of the groups `I♯(K_v)` over the vertices `v` of the cube `{0, 1}^N` with the
differential `d₁ = ∑ (-1)^{δ̃(v, u)} I♯(S_vu)`, which is
`SingularInstanton.ResolutionCubeData.firstDifferential`.  The Khovanov complex of `P.mirror` is
the free abelian group on its enhanced states with the differential
`KhovanovB.differential ℤ P.mirror`, and the Khovanov cohomology is the direct sum of the groups
`KhovanovB.homology ℤ P.mirror o' i j` over all bidegrees.  The spectral sequence of the cube is
the spectral sequence, as in `Canon.Homology.SpectralSequence`, of a filtered differential
group, a cube complex of the cube of resolutions
(`SingularInstanton.ResolutionCubeData.IsCubeComplex`): the sum of the instanton chain groups of
the links `K_v`, filtered by the sum of the coordinates of the vertices, with a differential
whose terms at the vertices and along the edges of the cube are the instanton differentials
and the chain maps of the cobordisms `S_vu`, with signs.
-/

open scoped Manifold Quaternion

namespace SingularInstanton

/-- **The spectral sequence from Khovanov cohomology to `I♯`** (Kronheimer and Mrowka).  Let `K`
be a link in the 3-sphere.  There is a ball away from `K` to carry the Hopf link, every such
ball carries a model connection with auxiliary data for the instanton complex of the link `K♯`
with its arc and a vector field without zeros that is tangent to `K♯`, and `K` has a diagram.
Let `(P, o)` be a diagram of `K` with `N` crossings.  Then the diagram has a cube of
resolutions with all its data: the smoothings `K_v`, directed by a checkerboard colouring, and
the I-oriented cobordisms `S_vu` between them.  Let `X` be such a cube, and let
`d₁ = ∑ (-1)^{δ̃(v, u)} I♯(S_vu)` be its differential on the sum `E` of the groups `I♯(K_v)` over
the vertices `v` of `{0, 1}^N`.

1. The group `E` with the differential `d₁` is isomorphic to the Khovanov complex of
   `P.mirror`, the diagram with all crossings reversed, a diagram of the mirror image of `K`:
   there is an isomorphism from `E` onto the free abelian group on the enhanced states of
   `P.mirror` that carries `d₁` to the Khovanov differential.

Let moreover `B` be a ball away from `K`, `A₀` a model connection, a connection form on the
3-sphere in the left-invariant frame, `a` auxiliary data and `J` a vector field, so that
`I♯(K)` is the group `unreducedHomology B a J`, and let `o'` be an orientation of `P.mirror`.
Then there is a cube complex of `X`: an abelian group `C` with an endomorphism `d`, `d ∘ d = 0`,
and a filtration `F` by subgroups, which is the sum of the instanton chain groups of the links
`K_v` with the filtration of the cube and with a differential whose terms at the vertices and
along the edges of the cube are the instanton differentials and the chain maps of the
cobordisms `S_vu`, with signs.  Its spectral sequence, the spectral sequence of the cube, has
the following properties.

2. Its first page with its differential is `(E, d₁)`: there is an isomorphism from the sum of
   the terms `E_1^q` onto `E` that carries the differential `E_1^q → E_1^(q+1)` to `d₁`.
3. Its second page, the sum of the terms `E_2^q`, is isomorphic to the Khovanov cohomology of
   `P.mirror`, the sum of its groups over all bidegrees.
4. It converges to the homology `ker d / im d`, and this homology is isomorphic to `I♯(K)`.

Catalogue: qt-thm-spectral-sequence-from-khovanov-homology-to-instanton-knot-h
Convention: the spectral sequence of the cube is that of a cube complex of the cube of resolutions, a filtered differential group with decreasing filtration, asserted to exist with these properties; pages are compared with the Khovanov complex and cohomology as abelian groups, without gradings.
First proved or stated (we believe): Kronheimer, Mrowka (2011), Khovanov homology is an unknot-detector. -/
theorem exists_spectralSequence_khovanov_unreducedHomology {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (HopfBall K) ∧
      (∀ B : HopfBall K, (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData B.arcLink A₀)) ∧
        Nonempty (TangentField B.arcLink.link)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
        Nonempty (ResolutionCubeData P o) ∧
        ∀ X : ResolutionCubeData P o,
          (∃ e : (DirectSum (Fin P.numCrossings → Fin 2) fun v =>
                unreducedHomology (X.ball v) (X.aux v) (X.field v)) ≃+
              (KhovanovB.EnhancedState P.mirror → ℤ),
            ∀ x, e (X.firstDifferential x) = KhovanovB.differential ℤ P.mirror (e x)) ∧
          ∀ (B : HopfBall K) (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData B.arcLink A₀)
            (J : TangentField B.arcLink.link) (o' : P.mirror.Orientation),
            ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (hd : d ∘ₗ d = 0)
              (F : ℤ → Submodule ℤ C),
              X.IsCubeComplex d F ∧
              (∃ e : (DirectSum ℤ fun q => FilteredComplex.page d d F F F 1 q) ≃+
                  DirectSum (Fin P.numCrossings → Fin 2) fun v =>
                    unreducedHomology (X.ball v) (X.aux v) (X.field v),
                ∀ (q : ℤ) (x : FilteredComplex.page d d F F F 1 q),
                  e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) (q + 1)
                      (FilteredComplex.pageDifferential d d d F F F F hd hd 1 q x)) =
                    X.firstDifferential
                      (e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) q x))) ∧
              Nonempty ((DirectSum ℤ fun q => FilteredComplex.page d d F F F 2 q) ≃+
                DirectSum (ℤ × ℤ) fun ij => KhovanovB.homology ℤ P.mirror o' ij.1 ij.2) ∧
              FilteredComplex.Converges d d F F F ∧
              Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
                unreducedHomology B a J) :=
  sorry

end SingularInstanton

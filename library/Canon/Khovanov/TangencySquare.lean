/-
The square of chain maps between the Khovanov complexes of the four smoothings of two crossings.
-/
import Canon.Lemmas.Khovanov.TangencySquare

/-!
# The square of the tangency move

A tangency move pushes one strand of a link diagram `D` over another and creates two crossings
`a` and `b`; the new diagram is `D₁`.  Smoothing `a` and `b` in the four possible ways gives four
diagrams `D₁(∗uv)`, which all have the crossings of `D`, and Khovanov's proof that the homology
does not change under the move compares the complexes of these four diagrams.  They are joined by
four maps of the cubes of smoothings, the sides of a commutative square, and by the four chain
maps that these induce: each changes the smoothing of one of the two crossings from `0` to `1`,
which is the passage through a saddle point, and each lowers the degree by one, so that it is a
map into the cube and the complex with the degrees shifted by `{-1}`.

The diagram `D(∗uv)`, with the crossing `a` smoothed by `u` and the crossing `b` smoothed by `v`,
is `Diagram.PD.resolveTwo D a b hab u v`.

## Main definitions

* `KhovanovB.SquareCubeMap R D₁ a b hab u v u' v'`: the maps of cubes `V(∗uv) → V(∗u'v'){-1}`
  between the cubes of two of the four diagrams, with the chain maps that they induce.
* `KhovanovB.tangencyMaps R D₁ a b hab`: the four sides of the square.  Its first component at
  `v` changes the smoothing of `a`, a map of cubes and chain map
  `C(D₁(∗0v)) → C(D₁(∗1v)){-1}`; its second component at `u` changes the smoothing of `b`, a map
  of cubes and chain map `C(D₁(∗u0)) → C(D₁(∗u1)){-1}`.
-/

namespace KhovanovB

open Diagram

universe w

/-- The maps of cubes `V(∗uv) → V(∗u'v'){-1}` between the cubes of two of the four diagrams
`D₁(∗uv)`, each with the chain map `C(D₁(∗uv)) → C(D₁(∗u'v')){-1}` that it induces, over the
ring `R`.  Both diagrams have the crossings of `D₁` other than `a` and `b`.  The cube of a
diagram has, for every smoothing `s` of its crossings, the module of the chains over the
enhanced states with the state `s`, and its complex `C` of graded modules is the module of all
chains with its submodules `bracketPiece` of the chains of height `i` and degree `j` and with
the Khovanov differential.  A map of cubes is given by a linear map `f` between the chains with
four properties: `f` is a sum of maps between the modules of the single smoothings `s`, that is,
it commutes with the multiplication of the coefficients by any function of the state; `f`
commutes with the maps of the edges of the two cubes; `f` keeps the height and lowers the degree
by one, which is the shift `{-1}`; and `f` commutes with the differentials. -/
def SquareCubeMap (R : Type w) [CommRing R] (D₁ : PD) (a b : D₁.Crossing) (hab : a ≠ b)
    (u v u' v' : Bool) : Type w :=
  {f : (EnhancedState (D₁.resolveTwo a b hab u v) → R) →ₗ[R]
      (EnhancedState (D₁.resolveTwo a b hab u' v') → R) //
    (∀ (g : (Fin (D₁.numCrossings - 1 - 1) → Bool) → R)
        (y : EnhancedState (D₁.resolveTwo a b hab u v) → R),
        f (fun x => g x.state * y x) = fun x' => g x'.state * f y x') ∧
      (∀ (c : Fin (D₁.numCrossings - 1 - 1))
        (y : EnhancedState (D₁.resolveTwo a b hab u v) → R),
        f (edgeMap R (D₁.resolveTwo a b hab u v) c y) =
          edgeMap R (D₁.resolveTwo a b hab u' v') c (f y)) ∧
      (∀ (i j : ℤ) (y : EnhancedState (D₁.resolveTwo a b hab u v) → R),
        y ∈ bracketPiece R (D₁.resolveTwo a b hab u v) i j →
          f y ∈ bracketPiece R (D₁.resolveTwo a b hab u' v') i (j - 1)) ∧
      ∀ y : EnhancedState (D₁.resolveTwo a b hab u v) → R,
        f (differential R (D₁.resolveTwo a b hab u v) y) =
          differential R (D₁.resolveTwo a b hab u' v') (f y)}

/-- The four maps of cubes `φ₁`, `φ₂`, `φ₃`, `φ₄` of the square of a tangency move, with the
chain maps `ψ₁`, `ψ₂`, `ψ₃`, `ψ₄` that they induce between the Khovanov complexes of the four
diagrams `D₁(∗uv)`.  Let `a` and `b` be two different crossings of a diagram `D₁`; for a tangency
move these are the two crossings that the move creates.  The diagrams `D₁(∗uv)`
(`Diagram.PD.resolveTwo`), in which `a` is smoothed by `u` and `b` by `v`, are the corners of a
square, and `tangencyMaps R D₁ a b hab` is the pair of its two pairs of opposite sides.  Each side
is one linear map between the chains (`KhovanovB.SquareCubeMap`): it is a map of cubes, a sum of
maps between the modules of the single smoothings of the other crossings that commutes with the
maps of the edges of the cubes; it keeps the height and lowers the degree by one, so that it is a
map into the cube and the complex with the degrees shifted by `{-1}`; and it commutes with the
Khovanov differentials, so that it is a chain map.

The first component is the family of the two sides that change the smoothing of `a`: for each `v`
the map of cubes `V(∗0v) → V(∗1v){-1}` and chain map `C(D₁(∗0v)) → C(D₁(∗1v)){-1}`, which are
`φ₁` and `ψ₁` for `v = false`, `φ₃` and `ψ₃` for `v = true`.  The two diagrams are the two
smoothings of `a` in a diagram where `b` is smoothed by `v`, so they differ by a saddle at `a`,
and the map is the map of this saddle: a chain of `D₁(∗0v)` is taken as a chain of the
`0`-smoothing of `a` in `D₁`, over the enhanced states with the smoothing `v` at `b`
(`KhovanovB.resolveIncl`); the saddle map at the crossing `a` of `D₁` is applied
(`KhovanovB.saddleMap`), which multiplies the labels of two circles that meet at `a` and sends the
label of one circle that meets itself at `a` to its coproduct; and the part of the result over the
enhanced states with the smoothing `v` at `b` is read as a chain of `D₁(∗1v)`.  The result has no
other part.

The second component is the family of the two sides that change the smoothing of `b`: for each
`u` the map of cubes `V(∗u0) → V(∗u1){-1}` and chain map `C(D₁(∗u0)) → C(D₁(∗u1)){-1}`, which
are `φ₂` and `ψ₂` for `u = false`, `φ₄` and `ψ₄` for `u = true`.  The two diagrams are the two
smoothings of the crossing `b` in the diagram `D₁` smoothed by `u` at `a`, so they differ by a
saddle at `b`, and the map is the saddle map at this crossing: it multiplies the labels of two
circles that meet at `b`, sends the label of one circle that meets itself at `b` to its
coproduct, and keeps the labels of the other circles.  No sign enters the four maps.

See more: khovanov-functor-valued-tangles p.40
See more: khovanov-functor-valued-tangles p.40
Convention: for any two crossings; `C(D)` is the chains with pieces by height and degree and the differential; the label `1` has degree 1, so a map into `{-1}` lowers degree by 1; the cube map `φᵢ` and `ψᵢ` are one linear map, vertexwise, commuting with edge maps; shifts common to source and target are omitted.
-/
def tangencyMaps (R : Type w) [CommRing R] (D₁ : PD) (a b : D₁.Crossing) (hab : a ≠ b) :
    ((v : Bool) → SquareCubeMap R D₁ a b hab false v true v) ×
      ((u : Bool) → SquareCubeMap R D₁ a b hab u false u true) :=
  (fun v =>
      Subtype.mk
        (resolvePart R (D₁.resolve a true) (PD.unskip a b hab.symm) v ∘ₗ saddleMap R D₁ a ∘ₗ
          resolveIncl R (D₁.resolve a false) (PD.unskip a b hab.symm) v)
        ⟨fun g y => tangencyMaps_fst_mul_state R hab v g y,
          fun c y => tangencyMaps_fst_edgeMap R hab v c y,
          fun _ _ _ hy => tangencyMaps_fst_mem_bracketPiece R hab v hy,
          fun y => (differential_tangencyMaps_fst R hab v y).symm⟩,
    fun u =>
      Subtype.mk (saddleMap R (D₁.resolve a u) (PD.unskip a b hab.symm))
        ⟨fun g y => tangencyMaps_snd_mul_state R hab u g y,
          fun c y => tangencyMaps_snd_edgeMap R hab u c y,
          fun _ _ _ hy => tangencyMaps_snd_mem_bracketPiece R hab u hy,
          fun y => (differential_tangencyMaps_snd R hab u y).symm⟩)

end KhovanovB

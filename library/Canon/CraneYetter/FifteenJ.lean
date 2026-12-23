/-
The generalised 15j symbol of Crane, Kauffman and Yetter.
-/
import Canon.CraneYetter.Colouring
import Canon.SimplicialComplex.OrdFourSimplex
import Canon.TensorCat.Basic
import Canon.TensorCat.Ribbon
import Canon.TensorCat.Scalar
import Canon.Triangulation.Simplex
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The generalised 15j symbol

The weight of a coloured 4-simplex in the state sum of Crane, Kauffman and Yetter is the
value of a closed network in a ribbon category: each of the five boundary tetrahedra
contributes a pair of trivalent vertices joined by an edge (a dumbbell), the ten triangles
are the strands joining them, and the strand of one triangle passes over the dumbbell of the
tetrahedron opposite to it.

* `CraneYetter.fifteenJ.splitting k b i`: the splitting of a basis vector, a member of the
  dual basis.
* `CraneYetter.fifteenJ.inward`, `CraneYetter.fifteenJ.outward`: the two dumbbells of a
  coloured tetrahedron `a < b < c < d`. The inward one has the objects of the faces `abc`,
  `acd` as its upper left and right legs and those of `abd`, `bcd` as its lower left and
  right legs; the outward one is a morphism of the dual objects, made of the duals of a
  splitting and of a basis vector, with left and right exchanged.
* `CraneYetter.fifteenJ.network`, `CraneYetter.fifteenJ.networkMirror`: the closed network
  and its mirror image, which has a dual on every object and on every morphism; the strands
  that join a morphism of dual objects to the rest turn back through a coevaluation and an
  evaluation.
* `CraneYetter.fifteenJ.symbol k θ S B c ξ positive`: the scalar of the network of a
  4-simplex of a coloured complex, or of its mirror image.
* `CraneYetter.fifteenJ k θ S B o c ξ`: the generalised 15j symbol `‖c, ξ‖` of a 4-simplex of
  a coloured triangulation with orientation `o`, for a ribbon structure `θ` of a
  semisimple category.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

namespace fifteenJ

section Splitting

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- The splitting `b̄ᵢ : S ⟶ X` of the `i`-th vector of a basis `b` of the space of morphisms
`X ⟶ S`: the morphism with `b̄ᵢ ≫ bᵢ = 𝟙 S` and `b̄ᵢ ≫ bⱼ = 0` for every other member `bⱼ`
of the basis, and `0` when no morphism, or more than one, satisfies these equations. When
the endomorphisms of `S` are the scalars and composition is a perfect pairing between
`S ⟶ X` and `X ⟶ S`, as for a simple object `S` of a semisimple category, the splittings
form the dual basis of `b`: they are the inclusions of the direct sum decomposition of `X`
whose projections onto the summands isomorphic to `S` are the basis vectors. -/
noncomputable def splitting {X S : C} {ι : Type*} (b : Module.Basis ι k (X ⟶ S)) (i : ι) :
    S ⟶ X :=
  if h : ∃! s : S ⟶ X, ∀ j, s ≫ b j = if j = i then 𝟙 S else 0 then h.choose else 0

end Splitting

section Dumbbell

variable {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)

/-- The inward dumbbell of a coloured tetrahedron `τ` with vertices `a < b < c < d`. Its
upper legs are the objects of the faces `{a, b, c}`, on the left, and `{a, c, d}`, on the
right; its lower legs are those of `{a, b, d}`, on the left, and `{b, c, d}`, on the right.
The upper end is the basis vector `minus τ`, from the objects of `{a, c, d}` and `{a, b, c}`
to the object of `τ`, preceded by the braiding of the two upper legs; the lower end is the
splitting of the basis vector `plus τ`, from the object of `τ` to the objects of `{b, c, d}`
and `{a, b, d}`, followed by the braiding of these two. -/
noncomputable def inward (τ : K.OrdTetrahedron) :
    S (c.face τ.face3) ⊗ S (c.face τ.face1) ⟶ S (c.face τ.face2) ⊗ S (c.face τ.face0) :=
  (β_ (S (c.face τ.face3)) (S (c.face τ.face1))).hom ≫ B _ _ _ (c.minus τ) ≫
    splitting k (B _ _ _) (c.plus τ) ≫ (β_ (S (c.face τ.face0)) (S (c.face τ.face2))).hom

/-- The outward dumbbell of a coloured tetrahedron `τ` with vertices `a < b < c < d`, a
morphism of dual objects: from the dual of the two upper legs of the inward dumbbell to the
dual of its two lower legs, so that its legs are those of the inward dumbbell with left and
right exchanged, the dual of a tensor product being the tensor product of the duals in the
opposite order. The upper end is the dual of the splitting of the basis vector `minus τ`,
preceded by the dual of the inverse of the braiding of the upper legs of the inward
dumbbell; the lower end is the dual of the basis vector `plus τ`, followed by the dual of
the inverse of the braiding of its lower legs. -/
noncomputable def outward (τ : K.OrdTetrahedron) :
    (S (c.face τ.face3) ⊗ S (c.face τ.face1))ᘁ ⟶ (S (c.face τ.face2) ⊗ S (c.face τ.face0))ᘁ :=
  ((β_ (S (c.face τ.face3)) (S (c.face τ.face1))).inv)ᘁ ≫
    (splitting k (B _ _ _) (c.minus τ))ᘁ ≫ (B _ _ _ (c.plus τ))ᘁ ≫
    ((β_ (S (c.face τ.face0)) (S (c.face τ.face2))).inv)ᘁ

end Dumbbell

section Network

variable (θ : 𝟭 C ≅ 𝟭 C) {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

/-- The closed network of a 4-simplex with vertices `0 < 1 < 2 < 3 < 4`, for objects `Xᵢⱼₖ`
on its ten triangles, morphisms `u₄`, `u₂`, `u₀` for the tetrahedra `0123`, `0134`, `1234`
and morphisms `d₃`, `d₁` of dual objects for the tetrahedra `0124`, `0234`: the trace of the
endomorphism of `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` that applies `u₄`, `u₂`, `u₀`, arriving at
`X₀₁₄ ⊗ X₁₂₄ ⊗ X₂₃₄`, and returns by `d₃` and `d₁`. The strand of the triangle `123` leaves
`u₄` between the two upper legs of `u₂` and enters `u₀` between the two lower legs of `u₂`:
it passes over the right legs `X₀₃₄` and `X₁₃₄` of `u₂`, by the braiding of `X₁₂₃` with
`X₀₃₄` and the inverse of the braiding of `X₁₂₃` with `X₁₃₄`. The strands that enter `d₃`
and `d₁` turn back through a coevaluation, those that leave through an evaluation: each of
the two enters the composite as its left mate `ᘁd`, the morphism whose dual it is. -/
def network (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ)
    (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ) : End (𝟙_ C) :=
  ribbonTrace θ
    ((α_ X₀₁₂ X₀₂₃ X₀₃₄).inv ≫ u₄ ▷ X₀₃₄ ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).hom ≫
      X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).hom ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).inv ≫ u₂ ▷ X₁₂₃ ≫
      (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).inv ≫ X₀₁₄ ◁ u₀ ≫
      (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ (ᘁd₃) ▷ X₂₃₄ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).hom ≫ X₀₁₂ ◁ (ᘁd₁))

/-- The mirror image of the closed network of a 4-simplex, with a dual on every object and on
every morphism, for morphisms `u₁`, `u₃` for the tetrahedra `0234`, `0124` and morphisms
`d₀`, `d₂`, `d₄` of dual objects for the tetrahedra `1234`, `0134`, `0123`: the trace, on the
dual of `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`, of the dual of the endomorphism that applies `u₁` and `u₃`,
arriving at `X₀₁₄ ⊗ X₁₂₄ ⊗ X₂₃₄`, and returns by `d₀`, `d₂`, `d₄`, each entering as its left
mate `ᘁd`, the morphism whose dual it is. The strand of the triangle `123` passes from `d₀`
to `d₄` by the inverses, in the opposite order, of the two crossings of the network: the
braiding of `X₁₂₃` with `X₁₃₄` and the inverse of the braiding of `X₁₂₃` with `X₀₃₄`. The
dual of a composite is the composite of the duals in the opposite order: on the dual
objects the mirror image applies `d₄`, `d₂`, `d₀` themselves and the duals of `u₃`, `u₁`, in
the order of the network, with the duals of the inverse crossings. -/
def networkMirror (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄) (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ) (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ)
    (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) : End (𝟙_ C) :=
  ribbonTrace θ
    ((X₀₁₂ ◁ u₁ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫ u₃ ▷ X₂₃₄ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫
      X₀₁₄ ◁ (ᘁd₀) ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).hom ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫
      (ᘁd₂) ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫ X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫
      (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv ≫ (ᘁd₄) ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom)ᘁ)

end Network

section Symbol

variable (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)

open Classical in
/-- The symbol of a 4-simplex `ξ` with vertices `0 < 1 < 2 < 3 < 4` of a coloured complex,
taken as positive when `positive` holds and as negative otherwise. For a positive 4-simplex
it is the scalar of the closed network of the inward dumbbells of the faces `ξ̂₄`, `ξ̂₂`,
`ξ̂₀` and the outward dumbbells of `ξ̂₃`, `ξ̂₁` (the face `ξ̂ᵢ` omits the `i`-th vertex); for
a negative one it is the scalar of the mirror image, with the inward dumbbells of `ξ̂₁`,
`ξ̂₃` and the outward dumbbells of `ξ̂₀`, `ξ̂₂`, `ξ̂₄`. -/
noncomputable def symbol (ξ : K.OrdFourSimplex) (positive : Prop) : k :=
  if positive then
    endScalar k (network θ (inward k S B c ξ.face4) (inward k S B c ξ.face2)
      (inward k S B c ξ.face0) (outward k S B c ξ.face3) (outward k S B c ξ.face1))
  else
    endScalar k (networkMirror θ (inward k S B c ξ.face1) (inward k S B c ξ.face3)
      (outward k S B c ξ.face0) (outward k S B c ξ.face2) (outward k S B c ξ.face4))

end Symbol

end fifteenJ

variable (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

open Classical in
/-- The generalised 15j symbol `‖c, ξ‖` of a 4-simplex `ξ` with vertices `0 < 1 < 2 < 3 < 4`
of a coloured triangulation with orientation `o`, in a semisimple braided category with
duals and a ribbon structure `θ`, for objects `S a` on the labels and bases `B` of the
spaces of morphisms `S a ⊗ S b ⟶ S c`: the scalar of a closed network with a dumbbell for
each of the five tetrahedra `ξ̂ᵢ` of the boundary (`ξ̂ᵢ` omits the `i`-th vertex) and a
strand for each of the ten triangles, which carries the object `Xᵢⱼₖ` of its label.

The inward dumbbell of a tetrahedron `a < b < c < d` has the faces `abc`, `acd` as its upper
left and right legs and `abd`, `bcd` as its lower left and right legs. Its upper end is the
basis vector of the colouring from the objects of `acd` and `abc`, its lower end the
splitting of the basis vector from the objects of `bcd` and `abd`, and at each end the
braiding of the two legs joins the legs to that vector. The outward dumbbell is made of the
duals of the splitting of the first vector, of the second vector and of the inverses of the
two braidings: a morphism of the dual objects, with the legs of the inward dumbbell, left
and right exchanged; the strands that join it to the rest turn back through coevaluations
and evaluations.

* If the sign of `ξ` in `o` is `1` (the vertex order of `ξ` gives the orientation): the
  trace of the composite, from `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄` to itself, of the inward dumbbells of
  `ξ̂₄`, `ξ̂₂`, `ξ̂₀` and the outward dumbbells of `ξ̂₃`, `ξ̂₁`, in which the strand `X₁₂₃`
  from `ξ̂₄` to `ξ̂₀` passes over the right legs of the dumbbell of `ξ̂₂`.
* Otherwise the mirror image, with a dual on every object and on every morphism: the trace,
  on the dual of `X₀₁₂ ⊗ X₀₂₃ ⊗ X₀₃₄`, of the dual of the composite of the inward dumbbells
  of `ξ̂₁`, `ξ̂₃` and the outward dumbbells of `ξ̂₀`, `ξ̂₂`, `ξ̂₄`, in which the strand
  `X₁₂₃` passes by the inverse crossings. The dual of a composite is the composite of the
  duals in the opposite order: the outward dumbbells of `ξ̂₄`, `ξ̂₂`, `ξ̂₀` and the duals of
  the inward dumbbells of `ξ̂₃`, `ξ̂₁` follow one another as the five dumbbells of the
  network do, the dumbbells having changed roles.

When the category is not semisimple or `θ` is not a ribbon structure the symbol is `0`. The
splitting `s` of a basis vector is the one of Lemma 2.10 (p.17): `s` followed by the `j`-th basis
vector is `δ_ij` times the identity of the label, so it is not normalised by the trace. A
splitting that does not exist or is not unique is `0`, as for a tetrahedron whose label is
not a simple object, and so is the scalar of an endomorphism of the unit object that is
not a multiple of the identity.

See more: crane-kauffman-yetter-state-sum p.20
See more: crane-kauffman-yetter-state-sum p.17
See more: crane-kauffman-yetter-state-sum p.22
Convention: `0` unless semisimple and `θ` ribbon, at a non-simple label (no splitting) or non-scalar value; overline = dual basis for composition (Lemma 2.9), `b̄ᵢ ≫ bⱼ = δᵢⱼ 𝟙`, not the trace pairing; legs as on p.22, braided to Definition 3.1's vectors; `123` over `0134`; mirror image dualises all. -/
noncomputable def fifteenJ (o : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) : k :=
  if IsSemisimple C ∧ IsRibbon θ then
    fifteenJ.symbol k θ S B c ξ (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1)
  else 0

end CraneYetter

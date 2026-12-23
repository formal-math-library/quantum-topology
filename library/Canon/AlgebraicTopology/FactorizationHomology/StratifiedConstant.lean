/-
Locally constant factorization algebras on spaces stratified by closed submanifolds.
-/
import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Canon.TopManifold.Submanifold
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Locally constant factorization algebras on stratified spaces

A factorization algebra that is locally constant along a stratification inverts the inclusion of
one open set into another as soon as the two sets sit in the same way in the stratification and
the smaller can be pushed back onto the larger by an isotopy that respects it.

## Main definitions

* `SubmanifoldStratification X n`: an increasing chain of closed subsets of `X`, the `i`th a
  locally flat `i`-submanifold, the last equal to `X`.
* `SubmanifoldStratification.IsGoodNeighborhood`: good neighbourhoods of a member of the chain.
* `SubmanifoldStratification.IsIsotopyEquivalence`: inclusions of open sets that are isotopy
  equivalences compatibly with the chain.
* `SubmanifoldStratification.LocallyConstantFactorizationAlgebra`: factorization algebras on
  `X` that are locally constant with respect to the chain.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits TopologicalSpace Topology

universe w u u₁

/-- A chain of closed subsets of a Hausdorff space `X`, indexed by `0, …, n` and ending with `X`,
whose `i`th member is a locally flat submanifold of dimension `i` without boundary: near each of
its points `X` has a chart to `ℝⁿ` that carries the member onto `ℝⁱ × 0`.  For `i = n` this says
that `X` is a topological `n`-manifold.  Members may be empty.

See more: brochier-jordan-snyder-dualizability p.32
Convention: a closed submanifold is a closed, locally flat topological one without boundary; a manifold is Hausdorff and locally Euclidean, with no countability asked. -/
structure SubmanifoldStratification (X : Type u) [TopologicalSpace X] [T2Space X] (n : ℕ) where
  /-- The `i`th member of the chain. -/
  stratum : Fin (n + 1) → Set X
  mono : Monotone stratum
  stratum_last : stratum (Fin.last n) = Set.univ
  isClosed (i : Fin (n + 1)) : IsClosed (stratum i)
  hasFlatChartAt (i : Fin (n + 1)) :
    ∀ x ∈ stratum i, TopManifold.HasFlatChartAt n i (stratum i) x

namespace SubmanifoldStratification

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ}
  (P : SubmanifoldStratification X n)

/-- The member before the `i`th one, the union of all earlier members; it is empty for `i = 0`. -/
def below (i : Fin (n + 1)) : Set X := ⋃ k ∈ Set.Iio i, P.stratum k

/-- `U` is a good neighbourhood of the `i`th member: it meets that member and lies in one connected
component of the complement of the member before. -/
def IsGoodNeighborhood (i : Fin (n + 1)) (U : Opens X) : Prop :=
  ((U : Set X) ∩ P.stratum i).Nonempty ∧
    ∃ x, (U : Set X) ⊆ connectedComponentIn (P.below i)ᶜ x

/-- An open embedding of one open subset of `X` in another that respects every member of the
chain: it sends the points of the member into the member and all other points off it. -/
def IsStratifiedEmbedding {U V : Opens X} (f : C(U, V)) : Prop :=
  IsOpenEmbedding f ∧ ∀ i (x : U), (f x : X) ∈ P.stratum i ↔ (x : X) ∈ P.stratum i

/-- The inclusion of `U` in `V` is an isotopy equivalence: some open embedding `j` of `V` in `U`
has both composites with the inclusion isotopic to the identity through open embeddings, all of
these maps sending each member of the chain into itself and all other points off it. -/
def IsIsotopyEquivalence {U V : Opens X} (h : U ≤ V) : Prop :=
  let incl : C(U, V) := ⟨Set.inclusion h, continuous_inclusion h⟩
  ∃ j : C(V, U), P.IsStratifiedEmbedding j ∧
    (ContinuousMap.id U).HomotopicWith (j.comp incl) P.IsStratifiedEmbedding ∧
    (ContinuousMap.id V).HomotopicWith (incl.comp j) P.IsStratifiedEmbedding

/-- A functor on open sets is locally constant along the chain if it sends an inclusion to an
isomorphism whenever the inclusion is an isotopy equivalence of two good neighbourhoods of the
same member. -/
def InvertsIsotopyEquivalences {S : Type u₁} [Category.{w} S] (F : Opens X ⥤ S) : Prop :=
  ∀ ⦃U V : Opens X⦄ (h : U ≤ V) (i : Fin (n + 1)),
    P.IsGoodNeighborhood i U → P.IsGoodNeighborhood i V → P.IsIsotopyEquivalence h →
      IsIso (F.map (homOfLE h))

/-- A factorization algebra on `X`, with values in a symmetric monoidal category `S`, that is
locally constant with respect to the chain `P`: a functor on open sets with coherent
isomorphisms from tensor products to the values at disjoint unions and from the unit to the
value at the empty set, which turns an isotopy equivalence between two good neighbourhoods of
the same member into an isomorphism, and which recovers its value at `U` as the colimit over any
Weiss cover of `U`.

See more: brochier-jordan-snyder-dualizability p.32; brochier-jordan-snyder-dualizability p.32
Convention: a closed submanifold is a closed, locally flat one without boundary in the Hausdorff space; equivalences in the coefficient category are isomorphisms; isotopy equivalences replace retracts, as the entry allows. -/
structure LocallyConstantFactorizationAlgebra (S : Type u₁) [Category.{w} S] [MonoidalCategory S]
    [SymmetricCategory S] where
  /-- The precosheaf. -/
  toFunctor : Opens X ⥤ S
  locallyConstant : P.InvertsIsotopyEquivalences toFunctor
  /-- The multiplication of two disjoint open sets. -/
  mul (U V : Opens X) : Disjoint U V → (toFunctor.obj U ⊗ toFunctor.obj V ⟶ toFunctor.obj (U ⊔ V))
  isIso_mul (U V : Opens X) (h : Disjoint U V) : IsIso (mul U V h)
  /-- The unit, at the empty set. -/
  unit : 𝟙_ S ⟶ toFunctor.obj ⊥
  isIso_unit : IsIso unit
  mul_naturality {U U' V V' : Opens X} (hU : U ≤ U') (hV : V ≤ V') (h : Disjoint U' V') :
    (toFunctor.map (homOfLE hU) ⊗ₘ toFunctor.map (homOfLE hV)) ≫ mul U' V' h =
      mul U V (h.mono hU hV) ≫ toFunctor.map (homOfLE (sup_le_sup hU hV))
  mul_assoc (U V W : Opens X) (h₁ : Disjoint U V) (h₂ : Disjoint (U ⊔ V) W) (h₃ : Disjoint V W)
    (h₄ : Disjoint U (V ⊔ W)) :
    mul U V h₁ ▷ toFunctor.obj W ≫ mul _ W h₂ ≫ toFunctor.map (homOfLE (sup_assoc U V W).le) =
      (α_ _ _ _).hom ≫ toFunctor.obj U ◁ mul V W h₃ ≫ mul U _ h₄
  mul_comm (U V : Opens X) (h : Disjoint U V) :
    (β_ _ _).hom ≫ mul V U h.symm = mul U V h ≫ toFunctor.map (homOfLE (sup_comm U V).le)
  unit_mul (U : Opens X) :
    unit ▷ toFunctor.obj U ≫ mul ⊥ U disjoint_bot_left =
      (λ_ _).hom ≫ toFunctor.map (homOfLE le_sup_right)
  glue (U : Opens X) {ι : Type u} (V : ι → Opens X) (hV : U.IsWeissCover V) :
    Nonempty (IsColimit (toFunctor.mapCocone (U.weissCocone V hV.1)))

end SubmanifoldStratification

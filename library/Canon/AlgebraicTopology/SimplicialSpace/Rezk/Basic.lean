import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Mathlib.CategoryTheory.Monoidal.PushoutProduct

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace SSet

/-- The simplicial space `[n] ↦ K_n` with each set `K_n` regarded as a discrete space.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Catalogue: ht-con-representable-simplicial-space. -/
def discreteSpace : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- `F(k)`: the simplicial space `[n] ↦ Δ([n], [k])`, each set of `Δ`-morphisms a discrete space;
functorial in `[k]`, so `d^i`, `s^i` and `α_i` induce maps `F(m) ⟶ F(n)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Catalogue: ht-con-representable-simplicial-space. -/
def representableSpace : SimplexCategory ⥤ SimplicialObject SSet.{u} :=
  stdSimplex ⋙ discreteSpace

namespace stdSimplex

/-- The Segal core (spine) of `Δ[k]`: the smallest subcomplex containing every vertex and the
edges `α_i = (i, i + 1)`, `0 ≤ i < k`; for `k = 0` it is all of `Δ[0]`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §4.1, unnumbered
(the subobject G(k)).
Catalogue: ht-con-spine-segal-core-of-the-k-simplex. -/
def segalCore (k : ℕ) : (Δ[k] : SSet.{u}).Subcomplex :=
  (⨆ j : Fin (k + 1), face {j}) ⊔ ⨆ i : Fin k, face {i.castSucc, i.succ}

/-- `G ⊆ F(n)` is a cover: it contains the Segal core `G(n)`, and every simplex of `G` lies in an
interval face `α_i F(k) = face [i, i + k] ⊆ G` with `k ≥ 1` (with `k = 0` allowed only when
`n = 0`). Rezk's first clause, `G_0 = F(n)_0`, is read as `G(n) ⊆ G`: his remark that `G(n)` is
the smallest cover, and Lemma 10.1 (which uses the inclusion `G(n) ⟶ G` and asserts that
`G ⟶ F(n)` is a Segal equivalence), both presuppose it, while the literal vertex clause also
admits disconnected unions such as `face {0, 1} ∪ face {2, 3} ⊆ F(3)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §10, unnumbered
(before Lemma 10.1).
Catalogue: ht-def-cover-of-f-n. -/
def IsCover {n : ℕ} (G : (Δ[n] : SSet.{u}).Subcomplex) : Prop :=
  segalCore n ≤ G ∧
    ∀ (d : ℕ) (x : (Δ[n] : SSet.{u}) _⦋d⦌), x ∈ G.obj (op ⦋d⦌) →
      ∃ i j : Fin (n + 1), (i < j ∨ n = 0) ∧ face (Finset.Icc i j) ≤ G ∧
        x ∈ (face (Finset.Icc i j)).obj (op ⦋d⦌)

/-- The nerve of the zig-zag category `0 → 2 ← 1 → 3` as a subcomplex of `Δ[3]`: the union of
the edges `0 → 2`, `1 → 2`, `1 → 3` (no two of them compose).
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.5, unnumbered
(the category Z(3)).
Catalogue: ht-con-the-zig-zag-category-z-3. -/
def zigZag : (Δ[3] : SSet.{u}).Subcomplex :=
  face {0, 2} ⊔ face {1, 2} ⊔ face {1, 3}

end stdSimplex

/-- `G(k)`: the Segal core as a sub-simplicial space of `F(k)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §4.1, unnumbered
(the subobject G(k)).
Catalogue: ht-con-spine-segal-core-of-the-k-simplex. -/
def segalCoreSpace (k : ℕ) : SimplicialObject SSet.{u} :=
  discreteSpace.obj (stdSimplex.segalCore k : SSet.{u})

/-- The inclusion `ϕ_k : G(k) ⟶ F(k)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §4.1, unnumbered
(the subobject G(k)).
Catalogue: ht-con-spine-segal-core-of-the-k-simplex. -/
def segalCoreSpaceι (k : ℕ) : segalCoreSpace.{u} k ⟶ representableSpace.obj ⦋k⦌ :=
  discreteSpace.map (stdSimplex.segalCore k).ι

/-- `Z(3) = discnerve(0 → 2 ← 1 → 3)`, a sub-simplicial space of `F(3)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.5, unnumbered
(the category Z(3)).
Catalogue: ht-con-the-zig-zag-category-z-3. -/
def zigZagSpace : SimplicialObject SSet.{u} :=
  discreteSpace.obj (stdSimplex.zigZag : SSet.{u})

/-- The inclusion `Z(3) ⟶ F(3)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §5.5, unnumbered
(the category Z(3)).
Catalogue: ht-con-the-zig-zag-category-z-3. -/
def zigZagSpaceι : zigZagSpace.{u} ⟶ representableSpace.obj ⦋3⦌ :=
  discreteSpace.map stdSimplex.zigZag.ι

end SSet

namespace CategoryTheory.SimplicialObject

/-- Reedy weak equivalences of simplicial spaces: maps that are degreewise weak equivalences.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.4, unnumbered.
Catalogue: ht-def-reedy-model-structure. -/
def reedyWeakEquivalences : MorphismProperty (SimplicialObject SSet.{u}) :=
  fun _ _ f => ∀ n, SSet.IsWeakEquivalence (f.app n)

/-- Reedy fibrations: `p : X ⟶ Y` such that every `X_k = {Δ[k], X} ⟶ {Δ[k], Y} ×_{{∂Δ[k], Y}}
{∂Δ[k], X}` (`Map(F(k), -)`, `Map(Ḟ(k), -)` with `Ḟ(k)` the discrete `∂Δ[k]`) is a Kan fibration.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.4, unnumbered.
Catalogue: ht-def-reedy-model-structure. -/
def reedyFibrations : MorphismProperty (SimplicialObject SSet.{u}) :=
  fun _ _ p => Functor.IsLeibnizWeightedLocal SSet.modelCategoryQuillen.J.rlp
    SSet.modelCategoryQuillen.I.{0} p

/-- Reedy trivial fibrations: the same maps are required to be trivial fibrations.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.4, unnumbered.
Catalogue: ht-def-reedy-model-structure. -/
def reedyTrivialFibrations : MorphismProperty (SimplicialObject SSet.{u}) :=
  fun _ _ p => Functor.IsLeibnizWeightedLocal SSet.trivialFibrations
    SSet.modelCategoryQuillen.I.{0} p

/-- Reedy cofibrations: the maps with the left lifting property with respect to the
Reedy trivial fibrations.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.4, unnumbered.
Catalogue: ht-def-reedy-model-structure. -/
def reedyCofibrations : MorphismProperty (SimplicialObject SSet.{u}) :=
  reedyTrivialFibrations.llp

/-- Compatibility with the cartesian closure: for cofibrations `i`, `j` the pushout-product
`A × D ⊔_{A × C} B × C ⟶ B × D` is a cofibration, a weak equivalence if `i` or `j` is.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.5, unnumbered.
Catalogue: ht-def-pushout-product-axiom. -/
def PushoutProductAxiom (cof W : MorphismProperty (SimplicialObject SSet.{u})) : Prop :=
  ∀ i j : Arrow (SimplicialObject SSet.{u}), cof i.hom → cof j.hom →
    cof (i □ j).hom ∧ (W i.hom ∨ W j.hom → W (i □ j).hom)

/-- Segal's `Δ`-space: every `X_n ⟶ (X_1)^n`, induced by the edges `i → i + 1`, is a weak
equivalence (for `n = 0`: `X_0` is weakly contractible).
See more: Rezk, A model for the homotopy theory of homotopy theory, §4, unnumbered, prose.
Catalogue: ht-def-space-segal. -/
def IsDeltaSpace (X : SimplicialObject SSet.{u}) : Prop :=
  ∀ n : ℕ, SSet.IsWeakEquivalence
    (Pi.lift fun i : Fin n => X.map (SimplexCategory.mkOfSucc i).op :
      X.obj (op ⦋n⦌) ⟶ ∏ᶜ fun _ : Fin n => X.obj (op ⦋1⦌))

/-- `diag′ : s(sS) ⥤ sS`, `(diag′ W)_n = diag([m] ↦ W(m)_n)`, where `diag : sS ⥤ S` is the
diagonal `(diag X)_k = (X_k)_k` of §2.3. The outer index `m` is diagonalized against the
simplicial direction of the spaces, while the `sS` index `n` is kept, so the `k`-simplices of
`(diag′ W)_n` are `((W(k))_n)_k`.
See more: Rezk, A model for the homotopy theory of homotopy theory, proof of Proposition 8.15
(p. 20).
See more: Rezk, A model for the homotopy theory of homotopy theory, §14, unnumbered (p. 32, prose).
Catalogue: ht-con-diag-the-prolongation-of-the-diagonal-functor. -/
def diagPrime : SimplicialObject (SimplicialObject SSet.{u}) ⥤ SimplicialObject SSet.{u} :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ))

end CategoryTheory.SimplicialObject

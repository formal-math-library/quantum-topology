import Canon.InfinityCat.InfinityOperad
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullSubcomplex
import Canon.AlgebraicTopology.Quasicategory.Basic

/-!
# Commuting objects of a monoidal ∞-category over an ∞-operad

Let `r : O ⟶ N(Fin_*)` be an ∞-operad whose underlying ∞-category is a contractible Kan complex
and let `q : C ⟶ O` be a coCartesian fibration of ∞-operads.  Every binary operation of `O`
gives a tensor product of two objects of the underlying ∞-category of `C`, and two objects
commute when this tensor product does not depend on the operation, up to coherent equivalence.

## Main definitions

* `InfinityCat.binaryOperations`: the space of binary operations of an ∞-operad.
* `InfinityCat.IsTensorFamily`: a family of tensor products, indexed by the binary operations,
  of a pair of objects.
* `SSet.CommutesWith`: two objects commute.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {C O : SSet.{u}}

/-- The map `Δ¹ × Map_O(y, x) ⟶ O` that evaluates a morphism from `y` to `x`. -/
def evalHom (y x : O _⦋0⦌) : Δ[1] ⊗ O.homSpace y x ⟶ O :=
  (Δ[1] ◁ pullback.fst _ _) ≫ (ihom.ev Δ[1]).app O

/-- The edge of `O` that a vertex of the mapping space `Map_O(y, x)` stands for. -/
def evalHomEdge {y x : O _⦋0⦌} (η : (O.homSpace y x) _⦋0⦌) : O _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ evalHom y x)

/-- The *binary operations* of `r : O ⟶ N(Fin_*)` from a vertex `y` over `{*, 1, 2}` to a vertex
`x` over `{*, 1}`: the summand of the mapping space `Map_O(y, x)` made up of the active
morphisms, those that lie over the map sending `1` and `2` to `1`.

See more: lurie-ha p.906
Convention: the mapping space is the fibre over the two ends of the simplicial set of edges of `O`, and a summand is the full simplicial subset on a set of its vertices; the only active map from {*, 1, 2} to {*, 1} is the one sending 1 and 2 to 1; for an ∞-operad with contractible underlying Kan complex the vertices y and x are unique up to a contractible choice. If y or x lies over another pointed set there are no binary operations. -/
def binaryOperations (r : O ⟶ NFin.{u}) (y x : O _⦋0⦌) : (O.homSpace y x).Subcomplex :=
  fullSubcomplex (O.homSpace y x) {η | r.app _ (evalHomEdge η) = (NFin.fold 2).edge}

/-- A map `T` from the binary operations `η : q v ⟶ x` to the underlying ∞-category of `C` is a
*family of tensor products* of the object `v`: there is a map `Δ¹ × Bin ⟶ C` over the evaluation
of operations, constant at `v` on the end `0`, equal to `T` on the end `1`, all of whose edges
`Δ¹ × {η}` are `q`-coCartesian.  So `T η` is the value at `v` of the transport along `η`. -/
def IsTensorFamily (r : O ⟶ NFin.{u}) (q : C ⟶ O) (v : C _⦋0⦌) (x : O _⦋0⦌)
    (T : (binaryOperations r (q.app _ v) x : SSet.{u}) ⟶ (underlying (q ≫ r) : SSet.{u})) :
    Prop :=
  ∃ h : Δ[1] ⊗ (binaryOperations r (q.app _ v) x : SSet.{u}) ⟶ C,
    h ≫ q = (Δ[1] ◁ (binaryOperations r (q.app _ v) x).ι) ≫ evalHom _ _ ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h = const v ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ h = T ≫ (underlying (q ≫ r)).ι ∧
      ∀ η, IsCoCartesianEdge q (yonedaEquiv (lift (𝟙 Δ[1]) (const η) ≫ h))

/-- Let `r : O ⟶ N(Fin_*)` be an ∞-operad whose underlying ∞-category is a contractible Kan
complex and `q : C ⟶ O` a coCartesian fibration of ∞-operads, so that the underlying
∞-category of `C` is an `O`-monoidal ∞-category.  The object `c` of it *commutes with* the
object `d` if the map from the binary operations of `O` to this ∞-category that sends `η` to
`c ⊗_η d` is null-homotopic: there are an object `z` and an invertible natural transformation
to the constant map at `z`, that is equivalences `c ⊗_η d ≃ z` functorial in `η`.

The pair `(c, d)` is seen as an object `v` over `{*, 1, 2}` with inert coCartesian edges to `c`
and to `d`, and `η ↦ c ⊗_η d` as a family of tensor products of `v`.

See more: standard textbooks
See more: lurie-ha p.906
Convention: the hypotheses on r and q are part of the predicate, so it is false when they fail; a coCartesian fibration of ∞-operads is a coCartesian fibration whose composite with r is an ∞-operad; the underlying ∞-category of C is the fibre of q ≫ r over {*, 1}; the tensor product is determined up to a contractible space of choices, so the object v over {*, 1, 2}, the target x of the operations and the family are quantified existentially; a null-homotopic map is one that is naturally equivalent to a constant map. -/
def _root_.SSet.CommutesWith (r : O ⟶ NFin.{u}) (q : C ⟶ O)
    (c d : (underlying (q ≫ r) : SSet.{u}) _⦋0⦌) : Prop :=
  IsInfinityOperad r ∧ trivialFibrations (toUnit (underlying r : SSet.{u})) ∧
    IsCoCartesianFibration q ∧ IsInfinityOperad (q ≫ r) ∧
    ∃ (v : C _⦋0⦌) (x : O _⦋0⦌), r.app _ x = NFin.pt 1 ∧
      (∀ i : Fin 2, ∃ e : C _⦋1⦌, C.δ 1 e = v ∧ C.δ 0 e = (![c, d] i).1 ∧
        (q ≫ r).app _ e = (NFin.rho 2 i).edge ∧ IsCoCartesianEdge (q ≫ r) e) ∧
      ∃ T z, IsTensorFamily r q v x T ∧ AreNaturallyEquivalent T (const z)

end InfinityCat

end

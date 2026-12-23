import Canon.InfinityCat.Colimit
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Fibrations over infinity-operads compatible with colimits

For a map `q : C ⟶ O` over a simplicial set `O` with a map `r : O ⟶ N(Fin_*)`, as for a
coCartesian fibration of infinity-operads, we describe the functors between fibres of `q`
given by an operation of `O` in which all variables but one are fixed, and say when `q` is
compatible with colimits of a given shape: the fibres over the objects of `O` have these
colimits and the operations preserve them separately in each variable.  For `r` the identity
of `N(Fin_*)` this is the case of a symmetric monoidal infinity-category, whose operations are
the `n`-fold tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

variable {C O : SSet.{u}}

/-- Let `e j`, for `j` among `n` indices, be edges of `O` from a vertex `Xs` to vertices `X j`
and let `f` be an edge from `Xs` to `Y`.  A map `G` from the fibre of `q : C ⟶ O` over `X i`
to the fibre over `Y` is *the functor of `f` in the `i`-th variable, the other variables
being fixed at the objects `V j`*, if `G = L ≫ T` where `T`, from the fibre over `Xs` to the
fibre over `Y`, is a functor associated to `f`, and `L` is a map from the fibre over `X i` to
the fibre over `Xs` whose `i`-th coordinate is naturally equivalent to the identity and whose
`j`-th coordinate, for `j ≠ i`, is naturally equivalent to the constant map at `V j`; the
coordinates are taken with functors associated to the edges `e j`. -/
def IsCompatibleWithColimitsOfShape.IsTensorFunctor (q : C ⟶ O) {n : ℕ} {Xs Y : O _⦋0⦌}
    {X : Fin n → O _⦋0⦌} (e : ∀ j, Edge Xs (X j)) (f : Edge Xs Y) (i : Fin n)
    (V : ∀ j : {j : Fin n // j ≠ i}, (fibre q (X j) : SSet.{u}) _⦋0⦌)
    (G : (fibre q (X i) : SSet.{u}) ⟶ fibre q Y) : Prop :=
  ∃ (F : ∀ j, (fibre q Xs : SSet.{u}) ⟶ fibre q (X j))
    (T : (fibre q Xs : SSet.{u}) ⟶ fibre q Y)
    (L : (fibre q (X i) : SSet.{u}) ⟶ fibre q Xs),
    (∀ j, IsAssociatedFunctor q (e j) (F j)) ∧ IsAssociatedFunctor q f T ∧
      G = L ≫ T ∧ AreNaturallyEquivalent (L ≫ F i) (𝟙 _) ∧
        ∀ j : {j : Fin n // j ≠ i}, AreNaturallyEquivalent (L ≫ F j) (const (V j))

/-- The map `q : C ⟶ O`, over a simplicial set `O` with a map `r : O ⟶ N(Fin_*)`, is
*compatible with `K`-indexed colimits* if the fibre of `q` over every object of `O`, a vertex
lying over `{*, 1}`, admits `K`-indexed colimits and every operation of `O` preserves
`K`-indexed colimits separately in each variable.  An operation with `n` variables, an element
of `Mul_O({X j}, Y)` in the notation of the source, is an edge `f` from `Xs` to `Y` lying over
the edge of `N(Fin_*)` that sends every point of `{*, 1, …, n}` other than the base point to
`1`, where `Xs` is the source of `n` edges `e j` that are `r`-coCartesian and lie over the
edges `ρ^j`; their targets `X j` are the variables, and for an infinity-operad `Xs` is their
sum `X 0 ⊕ … ⊕ X (n - 1)`.
The condition is that every functor of `f` in one variable, the others being fixed, carries
colimit cocones on `K`-indexed diagrams to colimit cocones.

See more: lurie-ha p.328
Convention: stated for all maps `r` and `q`; the source's case is an infinity-operad `r` and a coCartesian fibration of infinity-operads `q`, where the edges `e j` exhibit `Xs` as the sum of the `X j`; for `r` the identity of `N(Fin_*)` the operations are the `n`-fold tensor products. -/
def IsCompatibleWithColimitsOfShape (K : SSet.{u}) (r : O ⟶ NFin.{u}) (q : C ⟶ O) : Prop :=
  (∀ Y : O _⦋0⦌, r.app _ Y = NFin.pt 1 → HasColimitsOfShape K (fibre q Y : SSet.{u})) ∧
    ∀ (n : ℕ) (Xs Y : O _⦋0⦌) (X : Fin n → O _⦋0⦌) (e : ∀ j, Edge Xs (X j)) (f : Edge Xs Y),
      (∀ j, r.app _ (e j).edge = (NFin.rho n j).edge ∧ IsCoCartesianEdge r (e j).edge) →
      r.app _ f.edge = (NFin.fold n).edge →
      ∀ (i : Fin n) (V : ∀ j : {j : Fin n // j ≠ i}, (fibre q (X j) : SSet.{u}) _⦋0⦌)
        (G : (fibre q (X i) : SSet.{u}) ⟶ fibre q Y),
        IsCompatibleWithColimitsOfShape.IsTensorFunctor q e f i V G →
          PreservesColimitsOfShape K G

end InfinityCat

import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The twisted arrows of a simplicial set

The edgewise subdivision `sd A` of a simplicial set `A` has the simplices `Δⁿᵒᵖ ⋆ Δⁿ ⟶ A`.  For an
infinity-category `A` it is the infinity-category of twisted arrows: its objects are the arrows of
`A`, and a morphism from `f` to `g` writes `g` as a composite around `f`.  The restrictions to the
two halves of the join make it a left fibration over `Aᵒᵖ × A`, whose fibre over `(a, b)` is the
space of maps from `a` to `b`.

## Main definitions

* `SimplexCategory.edgewise`: the functor `⦋n⦌ ↦ ⦋n⦌ᵒᵖ ⋆ ⦋n⦌`.
* `SSet.edgewiseSubdivision`: the simplicial set of twisted arrows.
* `SSet.twistedDiagonal`: its projection to the sources and the targets.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplexCategory

namespace SimplexCategory

/-- The edgewise subdivision functor `⦋n⦌ ↦ ⦋n⦌ᵒᵖ ⋆ ⦋n⦌ = ⦋2n + 1⦌` on `Δ`, `f ↦ fᵒᵖ ⋆ f`.
Lurie's functor `Q : I ↦ I ⋆ Iᵒᵖ` (Construction 5.2.1.1) has the two factors in the other order
and is not this functor.
Original citation: Riehl, Categorical Homotopy Theory, p. 94.
See more: Kock, Spivak, Decomposition-space slices are toposes, arXiv:1807.06000, §2, 'Twisted arrow
categories'; Weibel, The K-book, Chapter IV, 3.10.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.6.1.
See more: Lurie, Kerodon, Construction 8.1.1.1 (Tag 03JG); Notation 8.1.1.6 (Tag 03JK).
See more: Lurie, Higher algebra, Construction 5.2.1.1.
Catalogue: ht-con-twisted-arrow-category. -/
def edgewise : SimplexCategory ⥤ SimplexCategory where
  obj n := AugmentedSimplexCategory.tensorObjOf n n
  map f := AugmentedSimplexCategory.tensorHomOf (rev.map f) f
  map_id n := by
    rw [rev.map_id]
    exact AugmentedSimplexCategory.tensor_id (.of n) (.of n)
  map_comp {n m k} f g := by
    rw [rev.map_comp]
    exact (AugmentedSimplexCategory.tensorHom_comp_tensorHom
      (show WithInitial.of (rev.obj n) ⟶ .of (rev.obj m) from rev.map f)
      (show WithInitial.of n ⟶ .of m from f)
      (show WithInitial.of (rev.obj m) ⟶ .of (rev.obj k) from rev.map g)
      (show WithInitial.of m ⟶ .of k from g)).symm

end SimplexCategory

namespace SSet

/-- The edgewise subdivision `sd_e X = X ∘ edgewiseᵒᵖ`, `(sd_e X)ₙ = X_{2n+1}`: Cisinski's `S(X)`.
Lurie's `TwArr(X)` (Construction 5.2.1.1) is the opposite simplicial set of `sd_e X`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.254.
See more: Barwick, On the Q construction for exact ∞-categories, arXiv:1301.4725, Example 2.5; Loregian,
Coend calculus (arXiv v6), arXiv:1501.02503, Definition 7.3.1
Convention: it is the diagonal of Cisinski's bisimplicial `S(X)`, written through the joins `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` in the simplex category.

Original citation: Riehl, Categorical Homotopy Theory, p. 94.
See more: Kock, Spivak, Decomposition-space slices are toposes, arXiv:1807.06000, §2, 'Twisted arrow
categories'; Weibel, The K-book, Chapter IV, 3.10.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.6.1.
See more: Lurie, Kerodon, Construction 8.1.1.1 (Tag 03JG); Barwick, On the Q construction for exact
∞-categories, arXiv:1301.4725, Example 2.5; Loregian, Coend calculus (arXiv v6), arXiv:1501.02503,
Definition 7.3.1.
See more: Lurie, Higher algebra, Construction 5.2.1.1.
Catalogue: ht-con-twisted-arrow-category. -/
def edgewiseSubdivision : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj SimplexCategory.edgewise.op

/-- The twisted diagonal `S(A) = sd_e A → Aᵒᵖ × A`: an `n`-simplex `Δⁿᵒᵖ ⋆ Δⁿ → A` goes to its
restrictions to the two summands. On vertices it sends an edge `a → b` to `(a, b)`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.254.
See more: Barwick, On the Q construction for exact ∞-categories, arXiv:1301.4725, Example 2.5; Loregian,
Coend calculus (arXiv v6), arXiv:1501.02503, Definition 7.3.1
Convention: `A` is any simplicial set; it is a left fibration when `A` is an ∞-category.

Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.6.1.
See more: Lurie, Kerodon, Construction 8.1.1.1 (Tag 03JG); Barwick, On the Q construction for exact
∞-categories, arXiv:1301.4725, Example 2.5; Loregian, Coend calculus (arXiv v6), arXiv:1501.02503,
Definition 7.3.1.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.7.1.
See more: Lurie, Kerodon, Notation 8.1.1.6 (Tag 03JK).
Catalogue: ht-def-locally-small-category. -/
def twistedDiagonal (A : SSet.{w}) : edgewiseSubdivision.obj A ⟶ A.op ⊗ A :=
  lift (Functor.whiskerRight (NatTrans.op (
    { app n := AugmentedSimplexCategory.inl' (rev.obj n) n
      naturality n m f := (congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
        (show WithInitial.of (rev.obj n) ⟶ .of (rev.obj m) from rev.map f)
        (show WithInitial.of n ⟶ .of m from f))).symm } : rev ⟶ edgewise)) A)
  (Functor.whiskerRight (NatTrans.op (
    { app n := AugmentedSimplexCategory.inr' n n
      naturality n m f := (congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
        (show WithInitial.of (rev.obj n) ⟶ .of (rev.obj m) from rev.map f)
        (show WithInitial.of n ⟶ .of m from f))).symm } : 𝟭 SimplexCategory ⟶ edgewise)) A)

end SSet

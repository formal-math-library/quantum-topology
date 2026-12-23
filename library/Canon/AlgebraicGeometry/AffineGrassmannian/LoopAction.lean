import Canon.CategoryTheory.Monoidal.BalancedQuotient.Functor
import Canon.ClassicalLanglands.LoopQuotient

/-!
# The loop group acts on the affine Grassmannian

The loop group `LG`, the arc group `L⁺G` and the affine Grassmannian `Gr = LG/L⁺G` of an affine
group scheme `G` are functors on the algebras over the base ring. The first two are group objects
among the functors of sets and act on the third.

## Main definitions

* `ComplementaryLemmas.loopGroup k H`, `ComplementaryLemmas.arcGroup k H`: the group objects `LG` and `L⁺G`.
* `ComplementaryLemmas.convolutionGrassmannian k H`: the quotients `Gr = LG/L⁺G` and `LG ×^{L⁺G} Gr`.
* `ComplementaryLemmas.tensorPoints k H A`: the functor `R ↦ G(R ⊗ A)`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra TensorProduct

namespace ComplementaryLemmas

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The loop group `LG` as a group object. -/
abbrev loopGroup : Grp (CommAlgCat.{u} k ⥤ Type u) :=
  functorGrp (loopGroupPresheaf k H)

/-- The arc group `L⁺G` as a group object. -/
abbrev arcGroup : Grp (CommAlgCat.{u} k ⥤ Type u) :=
  functorGrp (arcGroupFunctor k H)

/-- The loop group acts on the affine Grassmannian by left translations. -/
instance : ModObj (loopGroup k H).X (loopCosetFunctor k H) :=
  inferInstanceAs (ModObj (loopGroup k H).X (cosetFunctor (arcGroupToLoopGroup k H)))

/-- The arc group acts on the affine Grassmannian by left translations. -/
instance : ModObj (arcGroup k H).X (loopCosetFunctor k H) :=
  Mod.scalarRestriction (functorGrpMap (arcGroupToLoopGroup k H)) (loopCosetFunctor k H)

/-- The arc group acts on the loop group by right translations. -/
instance : RightActObj (arcGroup k H).X (loopGroup k H).X :=
  rightTranslations (arcGroupToLoopGroup k H)

/-- The affine Grassmannian `Gr = LG/L⁺G` and its convolution product `LG ×^{L⁺G} Gr`, which is
`Gr × Gr` by `[g, x] ↦ (g L⁺G, g x)`. -/
def convolutionGrassmannian : BalancedQuotient (arcGroup k H).X (loopGroup k H).X
    (loopCosetFunctor k H) (loopCosetFunctor k H) (loopCosetFunctor k H ⊗ loopCosetFunctor k H) :=
  cosetQuotient (arcGroupToLoopGroup k H) (loopCosetFunctor k H)

/-- The functor `R ↦ G(R ⊗ A)` of groups, for a `k`-algebra `A`. -/
def tensorPoints (A : Type u) [CommRing A] [Algebra k A] :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Points k H (R ⊗[k] A))
  map φ := GrpCat.ofHom (pointsMap k H (Algebra.TensorProduct.map φ.hom (AlgHom.id k A)))
  map_id R := by
    ext g : 2
    exact congrArg (fun t => pointsMap k H t g) Algebra.TensorProduct.map_id
  map_comp φ ψ := by
    ext g : 2
    exact congrArg (fun t => pointsMap k H t g) (Algebra.TensorProduct.map_comp ψ.hom φ.hom
      (AlgHom.id k A) (AlgHom.id k A))

/-- The map `G(R ⊗ O) → G(R ⊗ K)` of a `k`-algebra map `O → K`. -/
def tensorPointsMap {O K : Type u} [CommRing O] [Algebra k O] [CommRing K]
    [Algebra k K] (ι : O →ₐ[k] K) :
    tensorPoints k H O ⟶ tensorPoints k H K where
  app R := GrpCat.ofHom (pointsMap k H (Algebra.TensorProduct.map (AlgHom.id k R) ι))
  naturality R S φ := by
    have h : (Algebra.TensorProduct.map (AlgHom.id k S) ι).comp
        (Algebra.TensorProduct.map φ.hom (AlgHom.id k O)) =
        (Algebra.TensorProduct.map φ.hom (AlgHom.id k K)).comp
          (Algebra.TensorProduct.map (AlgHom.id k R) ι) := by
      ext <;> simp
    ext g : 2
    exact congrArg (fun t => pointsMap k H t g) h

end ComplementaryLemmas

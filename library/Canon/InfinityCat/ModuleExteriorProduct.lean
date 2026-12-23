import Canon.InfinityCat.TensorPairing

/-!
# Modules of symmetric monoidal functors and their external tensor product

A symmetric monoidal functor `f : V ⟶ B` makes `B` a module over `V`: `B` acts on itself and `V`
acts through `f`.  Given functors `hB : B ⟶ T` and `hC : C ⟶ T` that agree on `V`, the external
tensor product `(b, c) ↦ hB b ⊗ hC c` is a bilinear functor from the modules `B` and `C` to `T`.
It is determined by coCartesian edges, with no functor of two variables chosen: from the family
`(v, hB b, hC c)`, in which `hB b` is an ordinary point, one edge forgets `hB b` and the other
lets it act on `hC c`.

## Main definitions

* `InfinityCat.functorModule qB f`: the module, with `functorModule.toBase` and
  `functorModule.toAlgebra`.
* `InfinityCat.IsExternalTensorProduct`: a map out of pairs is the external tensor product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace NMarked

/-- A set with two marked points goes to the edge that forgets the point made from the first. -/
noncomputable def forgetPromotedArrow :
    NMarked.{u} (Fin 2) ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) :=
  MonoidalClosed.curry
    (lift (snd _ _) (fst _ _) ≫ nerveHomotopy MarkedFin.forgetPromoted)

/-- A set with two marked points goes to the edge that lets the point made from the first act on
the marked point. -/
noncomputable def mergePromotedArrow :
    NMarked.{u} (Fin 2) ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) :=
  MonoidalClosed.curry
    (lift (snd _ _) (fst _ _) ≫ nerveHomotopy MarkedFin.mergePromoted)

end NMarked

variable {V B C T : SSet.{u}} (qB : B ⟶ NFin.{u}) (qC : C ⟶ NFin.{u}) (qT : T ⟶ NFin.{u})
  (fB : V ⟶ B) (fC : V ⟶ C) (fT : V ⟶ T) (hB : B ⟶ T) (hC : C ⟶ T)

/-- `B`, as a module over `V` through a map `f : V ⟶ B` over pointed finite sets: an object is
an object of `B`, as a module over itself, with a family of `V` whose image is the family that
acts.

See more: lurie-ha p.538 ; gaitsgory-rozenblyum-vol1 p.53
Convention: defined for any maps; for a symmetric monoidal functor `f` the action is `v • b = f v ⊗ b`. -/
noncomputable abbrev functorModule : SSet.{u} :=
  pullback (selfModule.toAlgebra qB) fB

namespace functorModule

/-- The map of `B`, as a module over `V`, to the sets with a marked point. -/
noncomputable def toBase : functorModule qB fB ⟶ NMarked.{u} Unit :=
  pullback.fst _ _ ≫ selfModule.toBase qB

/-- The family of `V` that acts. -/
noncomputable def toAlgebra : functorModule qB fB ⟶ V :=
  pullback.snd _ _

/-- The edge that an object of `B`, as a module over itself, is given by, taken to `T` by a map
`hB : B ⟶ T`: it forgets the image of the object. -/
noncomputable def arrow : functorModule qB fB ⟶ (ihom (Δ[1] : SSet.{u})).obj T :=
  pullback.fst _ _ ≫ selfModule.arrow qB ≫ (ihom (Δ[1] : SSet.{u})).map hB

end functorModule

/-- The pairs of an object of `B` and an object of `C`, as modules over `V`. -/
noncomputable abbrev functorPairs : SSet.{u} :=
  modulePairs (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
    (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC)

/-- Let `fB : V ⟶ B`, `fC : V ⟶ C`, `hB : B ⟶ T` and `hC : C ⟶ T` be symmetric monoidal functors
with `fB ≫ hB = fT` and `fC ≫ hC = fT`, such as the pullbacks of sheaves from a point to two spaces
and from these to their product.  A map `P` from the pairs of an object `b` of `B` and an object `c`
of `C` to `T`, as modules over `V`, is the *external tensor product* `(b, c) ↦ hB b ⊗ hC c`, also
called external product and written `⊠`, if it is linear over `V` in each variable and has these
values: there are objects `F = (v, hB b, hC c)` and `G = (v, hC c)` of `T`, as a module over itself,
with natural coCartesian edges from `F` to `G`, which forget `hB b`, and from `F` to the values of
`P`, which let `hB b` act on `hC c`.  That `P` preserves small colimits in each variable is not
asked: it does so where `hB`, `hC` and the tensor product of `T` do.

See more: ben-zvi-francis-nadler-integral-transforms p.31 ; gaitsgory-rozenblyum-vol1 p.53
Convention: the tensor product of `T` is fixed up to equivalence, so `P` is pinned up to natural equivalence by the coCartesian edges on the contractible choices of families; the compatibility of the functors is part of the predicate, which makes sense for any maps over pointed finite sets; any symmetric monoidal functors replace the pullbacks to the product; `P` is the bilinear functor that induces the one on the tensor product, and that this is an equivalence is no part of the notion. -/
def IsExternalTensorProduct (P : functorPairs qB qC fB fC ⟶ functorModule qT fT) : Prop :=
  (IsSymmetricMonoidal (fT ≫ qT) ∧ IsSymmetricMonoidal qB ∧ IsSymmetricMonoidal qC ∧
    IsSymmetricMonoidal qT) ∧
  (IsSymMonFunctor (fT ≫ qT) qB fB ∧ IsSymMonFunctor (fT ≫ qT) qC fC ∧
    IsSymMonFunctor qB qT hB ∧ IsSymMonFunctor qC qT hC ∧ fB ≫ hB = fT ∧ fC ≫ hC = fT) ∧
  (P ≫ functorModule.toBase qT fT =
      bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth ∧
    P ≫ functorModule.toAlgebra qT fT = bilinearDomain.toAlgebra _ _ _ _ ∧
    ∀ e, IsCoCartesianEdge (bilinearDomain.toBase _ _ _ _) e →
      IsCoCartesianEdge (functorModule.toBase qT fT) (P.app _ e)) ∧
  ∃ F G : functorPairs qB qC fB fC ⟶ selfModule qT,
    G ≫ selfModule.arrow qT = bilinearDomain.sndVar _ _ _ _ ≫ functorModule.arrow qC fC hC ∧
    HasCoCartesianEdges (selfModule.toBase qT) (selfModule.toAlgebra qT) F G
      (bilinearDomain.toBase _ _ _ _ ≫ NMarked.forgetPromotedArrow)
      (bilinearDomain.fstVar _ _ _ _ ≫ functorModule.arrow qB fB hB) ∧
    HasCoCartesianEdges (selfModule.toBase qT) (selfModule.toAlgebra qT) F (P ≫ pullback.fst _ _)
      (bilinearDomain.toBase _ _ _ _ ≫ NMarked.mergePromotedArrow)
      (bilinearDomain.fstVar _ _ _ _ ≫ functorModule.arrow qB fB hB)

end InfinityCat

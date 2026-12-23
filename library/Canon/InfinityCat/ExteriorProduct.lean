import Canon.InfinityCat.MonoidalFunctorModule
import Canon.InfinityCat.StableRelativeTensor

/-!
# The exterior product of a square of monoidal functors

For monoidal functors `hB : B ⟶ E` and `hC : C ⟶ E` that agree on `A`, the exterior product
sends an object `b` of `B` and an object `c` of `C` to `hB b ⊗ hC c`.  It extends to the
two-sided bar construction `B ×_A C` by `(b, a₁, …, aₙ, c) ↦ hB b ⊗ (images of the aᵢ) ⊗ hC c`,
a map that is determined up to natural equivalence by a family of coCartesian squares.

## Main definitions

* `InfinityCat.IsExteriorProduct`: a map out of the bar construction is an exterior product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

namespace DeltaN

/-- The inclusion of `[1]` into `[n + 2]` at the first and the last vertex, natural in `[n]`. -/
def outerInterval : (Functor.const (DeltaN.{u} 1)).obj (corolla.{u} 1) ⟶
    addMarkedFirst.{u} ⋙ addMarked.{u} where
  app X := fun k => SimplexCategory.mkHom (n := 1) (m := (X.shape k).len + 2)
    ⟨fun i => if i = 0 then 0 else Fin.last _, fun i j h => by
      fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  naturality X Y f := funext fun k => by
    ext i : 3
    change (if i = 0 then (0 : Fin ((Y.shape k).len + 3)) else Fin.last _) =
      (SimplexCategory.addTop.map (SimplexCategory.addBottom.map (f k))).toOrderHom
        (if i = 0 then (0 : Fin ((X.shape k).len + 3)) else Fin.last _)
    fin_cases i
    · exact (SimplexCategory.addTop_map_apply_castSucc
        (SimplexCategory.addBottom.map (f k)) 0).symm
    · exact (SimplexCategory.addTop_map_apply_last _).symm

end DeltaN

namespace NDelta

/-- The map that sends a vertex `[n]` of `N(Δᵒᵖ)` to the edge from `[n + 2]` to `[1]` given by
the first and the last vertex, the active edge that tensors all entries. -/
noncomputable def outerArrow : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  MonoidalClosed.curry
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫
      nerveHomotopy (NatTrans.op DeltaN.outerInterval :
        (DeltaN.addMarkedFirst ⋙ DeltaN.addMarked).op ⟶ _))

end NDelta

variable {A B C E : SSet.{u}}

/-- The squares of the exterior product: an object over `[n]` is a coCartesian square of
families of `E` over `[n + 2]`, over `[n + 1]` with the last entry left out, over `[n + 1]`
with the first entry left out, and over `[n]`, with a coCartesian edge from the family over
`[n + 2]` to the tensor product of its entries. -/
noncomputable abbrev exteriorSquares (qE : E ⟶ NDelta.{u} 1) : SSet.{u} :=
  pullback
    ((coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (CartesianMonoidalCategory.lift
      (rightSelfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (rightSelfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.outerArrow))

/-- The value of a square of the exterior product: the tensor product of all entries. -/
noncomputable def exteriorSquares.value (qE : E ⟶ NDelta.{u} 1) : exteriorSquares qE ⟶ E :=
  pullback.fst _ _ ≫ (coCartesianArrows qE).ι ≫ arrowEnd E 1

/-- The two sides of a square of the exterior product: the edge that forgets the first entry
of the family with the last left out, and the edge that forgets the last entry of the family
with the first left out. -/
noncomputable def exteriorSquares.sides (qE : E ⟶ NDelta.{u} 1) : exteriorSquares qE ⟶
    (ihom (Δ[1] : SSet.{u})).obj E ⊗ (ihom (Δ[1] : SSet.{u})).obj E :=
  pullback.snd _ _ ≫
    CartesianMonoidalCategory.lift
      ((rightSelfTensored (selfTensored.toBase qE)).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad qE))
      (rightSelfTensored.toOperad (selfTensored.toBase qE) ≫ (selfTensored qE).ι)

variable (qB : B ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1) (qE : E ⟶ NDelta.{u} 1)
  (f : A ⟶ B) (g : A ⟶ C) (hB : B ⟶ E) (hC : C ⟶ E)

/-- The two-sided bar construction `B ×_A C` of two monoidal functors out of `A`: the fibre
product over `A` of `B` as tensored from the right and `C` as tensored from the left.  An object
over `[n]` is a family `(b, a₁, …, aₙ, c)`, given by the edge from `(b, f a₁, …, f aₙ)` that
forgets `b` and the edge from `(g a₁, …, g aₙ, c)` that forgets `c`.  It lies over `N(Δᵒᵖ)`
through either projection to `A`.  The maps `f` and `g` may be any: every fibre product over `A` of
two tensored infinity-categories is equivalent to the one of two such maps.

See more: lurie-ha p.734
Convention: the source's `M ×_A N` for the two tensored infinity-categories given by `f` and `g` when these are monoidal functors; as a fibre product it is defined for any maps, and with these every `M ×_A N` of the source is of this form, up to equivalence. -/
noncomputable abbrev functorBar : SSet.{u} :=
  pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)

/-- The images in `E` of the two edges that give an object of the bar construction. -/
noncomputable def functorBar.sides : functorBar qB qC f g ⟶
    (ihom (Δ[1] : SSet.{u})).obj E ⊗ (ihom (Δ[1] : SSet.{u})).obj E :=
  CartesianMonoidalCategory.lift
    (pullback.fst _ _ ≫ rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB)
    (pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)

/-- Let `hB : B ⟶ E` and `hC : C ⟶ E` be monoidal functors that agree on `A`, through
`f : A ⟶ B` and `g : A ⟶ C`, so that `f ≫ hB = g ≫ hC`: a commutative square of monoidal
functors, such as that of the pullbacks of sheaves along a fibre square of stacks.  The
*exterior product* is the balanced functor that induces the canonical map from the relative
tensor product of `B` and `C` over `A` to `E`.  A map `P` from the two-sided bar construction
`B ×_A C` to the underlying infinity-category of `E` is one if it is, naturally, the tensor product
`(b, a₁, …, aₙ, c) ↦ hB b ⊗ hB (f a₁) ⊗ ⋯ ⊗ hB (f aₙ) ⊗ hC c`: on the simplicial set of objects
of the bar construction together with a coCartesian square in `E` on their images and a tensor
product of the entries of that square, `P` is naturally equivalent to this tensor product.  In a
monoidal infinity-category `E` every object has such a square, so that an exterior product exists
and is unique up to natural equivalence.  For the pullbacks to a fibre product of prestacks it is
the external product of sheaves.

See more: ben-zvi-francis-nadler-integral-transforms p.31
See more: gaitsgory-rozenblyum-vol1 p.195 ; gaitsgory-rozenblyum-vol1 p.197
Convention: the functor on the tensor product is given by the balanced one that induces it; where `qB`, `qC`, `qE` are not monoidal, a default outside the source; any monoidal functors, part of the predicate; the square commutes on the nose, as sheaf pullbacks do; one up to equivalence enters via an equivalent `C`, always possible; tensors, and so `P`, fixed up to equivalence. -/
def IsExteriorProduct (p : A ⟶ NDelta.{u} 1)
    (P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})) : Prop :=
  IsMonoidalFunctor p qB f ∧ IsMonoidalFunctor p qC g ∧ IsMonoidalFunctor qB qE hB ∧
    IsMonoidalFunctor qC qE hC ∧ f ≫ hB = g ≫ hC ∧
    AreNaturallyEquivalent
      (pullback.fst (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE) ≫ P ≫
        (deltaUnderlying 1 qE).ι)
      (pullback.snd (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE) ≫
        exteriorSquares.value qE)

end InfinityCat

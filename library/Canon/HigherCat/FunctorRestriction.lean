import Canon.HigherCat.Cell
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.ConstFunctorSpace
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# Restriction of symmetric monoidal functors along representables

The universal property of the functor category compares, for an n-uple simplicial space `E`,
the homotopy coherent transformations out of the product of a `Γ`-object `A` with `E` and the
homotopy coherent maps from `E` to the functor category out of `A`.  A cell of `E` of multi-index
`k` is a map out of the n-uple simplicial space represented by `k`, and in general it does not
factor through the walking cell.  So the comparison goes through the n-uple simplicial space in
which the walking cells are replaced by the represented ones: restriction along the cells of `E`
lands there, and the collapse of the represented object onto the walking cell maps the functor
category to it.

## Main definitions

* `HigherCat.symmMonoidalNUpleFun A B`: the n-uple simplicial space of coherent transformations
  from the products of `A` with the representables to `B`.
* `HigherCat.symmMonoidalNUpleFun.restrictCells A B E`: restriction along the cells of `E`.
* `HigherCat.symmMonoidalFun.toNUpleFun A B E`: the map induced by the collapse of the
  representables onto the walking cells.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {n : ℕ}

/-- The represented n-uple simplicial spaces as a functor of the multi-index: it sends `k` to
`representable k` and a morphism of multi-indices to composition with it. -/
def representableFunctor (n : ℕ) :
    (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} n :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj
    (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))

/-- The quotient maps from the sets of morphisms of multi-indices to the sets of cells of the
walking cells, natural in both multi-indices. -/
def NUpleSimplicialSpace.toCellSet (n : ℕ) :
    yoneda (C := Fin n → SimplexCategory) ⟶ NUpleSimplicialSpace.cellSet n where
  app k := { app := fun _ => ↾fun f => Quot.mk _ f }

/-- The n-uple simplicial space of symmetric monoidal functors of n-uple simplicial spaces
between two functors `A`, `B` from Segal's category `Γ`: its level at a multi-index `k` is the
simplicial set of homotopy coherent natural transformations, over the product of `Γ` with the
category of multi-indices, from the diagram `(⟨m⟩, l) ↦ A⟨m⟩_l × Δ(k)_l` to the diagram
`(⟨m⟩, l) ↦ B⟨m⟩_l`, where `Δ(k)` is the n-uple simplicial space represented by `k`.  A morphism
of multi-indices acts by composition in the factor `Δ(k)_l`.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: an intermediate form of the functor category of symmetric monoidal functors, with the represented n-uple simplicial spaces in place of the walking cells; it need not be globular in general. -/
def symmMonoidalNUpleFun (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.{u} n where
  obj k := coherentNat (Functor.uncurry.obj A ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (representableFunctor.{u} n).obj k.unop)) (Functor.uncurry.obj B)
  map f := coherentNat.precomp
    (Functor.uncurry.obj A ◁ Functor.whiskerLeft
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
      ((representableFunctor.{u} n).map f.unop)) (Functor.uncurry.obj B)
  map_id k := by
    rw [unop_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id',
      MonoidalCategory.whiskerLeft_id, coherentNat.precomp_id]
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp, Functor.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, coherentNat.precomp_comp]

/-- Precomposition with the collapse of the represented n-uple simplicial spaces onto the
walking cells, as a map of n-uple simplicial spaces. -/
def symmMonoidalFun.collapse (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun A B ⟶ symmMonoidalNUpleFun A B where
  app k := coherentNat.precomp
    (Functor.uncurry.obj A ◁ Functor.whiskerLeft
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
      (Functor.whiskerRight ((NUpleSimplicialSpace.toCellSet n).app k.unop)
        (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)))) (Functor.uncurry.obj B)
  naturality k k' f := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    rfl

/-- The pairing that defines restriction along the cells of `E` of multi-index `l`: it sends an
element of `A⟨m⟩_d`, a morphism `f` from `d` to `l` and a simplex of `E_l` to the same element of
`A⟨m⟩_d` and the image of the simplex in `E_d` under `f`. -/
def symmMonoidalNUpleFun.cellPairing (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (l : (Fin n → SimplexCategory)ᵒᵖ)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (representableFunctor.{u} n).obj l.unop)).obj d ⊗ E.obj l ⟶
      (Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ E)).obj d where
  app q := ↾fun x => (x.1.1, (E.map x.1.2.down.op).app q x.2)
  naturality q q' g := by
    ext ⟨⟨a, f⟩, e⟩
    refine Prod.ext rfl ?_
    show (E.map f.down.op).app q' ((E.obj l).map g e) =
      (E.obj d.2).map g ((E.map f.down.op).app q e)
    exact NatTrans.naturality_apply (E.map f.down.op) g e

/-- The pairing is natural in the objects of the product category. -/
theorem symmMonoidalNUpleFun.cellPairing_natural (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (l : (Fin n → SimplexCategory)ᵒᵖ)
    (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d') :
    (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (representableFunctor.{u} n).obj l.unop)).map f ▷ E.obj l ≫
          symmMonoidalNUpleFun.cellPairing A E l d' =
      symmMonoidalNUpleFun.cellPairing A E l d ≫ (Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ E)).map f := by
  ext q x
  refine Prod.ext rfl ?_
  show (E.map (f.2.unop ≫ x.1.2.down).op).app q x.2 =
    (E.map f.2).app q ((E.map x.1.2.down.op).app q x.2)
  rw [op_comp, E.map_comp]
  rfl

/-- Restriction along the cells of multi-index `l`, with the transformations as parameters: the
components of a natural transformation from the product of `E` with the transformations out of
`A × E` to `symmMonoidalNUpleFun A B`. -/
def symmMonoidalNUpleFun.restrictCellsTrans (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) :
    E ⊗ (Functor.const _).obj (coherentNat (Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ E))
        (Functor.uncurry.obj B)) ⟶ symmMonoidalNUpleFun A B where
  app l := lift (snd _ _) (fst _ _) ≫ coherentNat.pair
    (symmMonoidalNUpleFun.cellPairing A E l) (symmMonoidalNUpleFun.cellPairing_natural A E l) _
  naturality l l' g := by
    ext q ⟨e, Z⟩
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q' ⟨⟨a, f⟩, t, s⟩
    refine congrArg (fun z => (Z.1 m σ).app q' (((a, z) :
      ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ E)).obj σ.left).obj q'), t, s))
      (?_ : (E.map f.down.op).app q'
        ((SSet.yonedaEquiv.symm ((E.map g).app q e)).app q' s) =
          (E.map (f.down ≫ g.unop).op).app q' ((SSet.yonedaEquiv.symm e).app q' s))
    rw [← SSet.yonedaEquiv_symm_comp, op_comp, Quiver.Hom.op_unop, E.map_comp]
    rfl

/-- Restriction along the cells of `E`: the natural map from the simplicial set of homotopy
coherent natural transformations from the product of `A` with `E`, constant in `Γ`, to `B`, to
the simplicial set of homotopy coherent maps from `E` to `symmMonoidalNUpleFun A B`.  A
transformation `Z` goes to the map that sends a cell `e` of `E` of multi-index `l` to the
restriction `(a, f) ↦ Z (a, f* e)` of `Z` to the product of `A` with the n-uple simplicial space
represented by `l`.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: defined for all A, B and E; the map is the first leg of a zigzag whose second leg is the collapse onto the walking cells. -/
def symmMonoidalNUpleFun.restrictCells (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) :
    coherentNat (Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ E))
      (Functor.uncurry.obj B) ⟶ coherentNat E (symmMonoidalNUpleFun A B) :=
  coherentNat.curry (symmMonoidalNUpleFun.restrictCellsTrans A B E)

/-- The map from the homotopy coherent maps `E ⟶ symmMonoidalFun A B` to the homotopy coherent
maps `E ⟶ symmMonoidalNUpleFun A B` induced by the collapse of each represented n-uple simplicial
space `Δ(k)` onto the walking cell `Θ(k)`: on the level `k` of the target it precomposes a
transformation out of `A × Θ(k)` with the quotient map `Δ(k) ⟶ Θ(k)`.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: defined for all A, B and E; it points backwards in the zigzag that compares transformations out of A × E with maps into the functor category. -/
def symmMonoidalFun.toNUpleFun (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) :
    coherentNat E (symmMonoidalFun A B) ⟶ coherentNat E (symmMonoidalNUpleFun A B) :=
  coherentNat.postcomp E (symmMonoidalFun.collapse A B)

end HigherCat

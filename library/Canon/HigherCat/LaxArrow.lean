import Canon.HigherCat.Extension
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.PastingComplex
import Canon.Lemmas.HigherCat.CoherentYoneda

/-!
# Lax arrows

For an n-uple simplicial space `X`, a cell of multi-index `l` of the lax arrow category is a map
into `X` from the lax Gray tensor product of the grid `l` with an arrow: for an object an arrow
of `X`, for an arrow a square filled by a 2-morphism, and so on, with the squares of
n-morphisms commuting up to homotopy. The tensor product has one dimension more than the grid,
so the maps are taken among (n+1)-uple simplicial spaces, into the extension of `X`. Its two
ends land in the cells of the form "maps from the representable at `l`", which `X` maps to by an
equivalence, the coherent Yoneda lemma.

## Main definitions

* `HigherCat.laxArrow C`, `HigherCat.laxArrowEnd ε C`: lax arrows of `C` and their ends.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The multi-index with a last entry `⦋0⦌` appended. -/
def appendZero (n : ℕ) : (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Functor.pi' fun i =>
    if h : (i : ℕ) < n then Pi.eval (fun _ : Fin n => SimplexCategory) ⟨i, h⟩
    else (Functor.const _).obj ⦋0⦌

/-- The entry `i` of the appended multi-index is the entry `i` of the multi-index. -/
theorem appendZero_entry (i : Fin n) :
    (if h : (i.castSucc : ℕ) < n then Pi.eval (fun _ : Fin n => SimplexCategory) ⟨i.castSucc, h⟩
      else (Functor.const _).obj ⦋0⦌) = Pi.eval (fun _ : Fin n => SimplexCategory) i :=
  dif_pos i.isLt

/-- The morphism that forgets the appended entry. -/
def appendZeroInit (n : ℕ) : appendZero n ⋙ initFunctor n ⟶ 𝟭 _ where
  app l i := (eqToHom (appendZero_entry i)).app l
  naturality _ _ f := funext fun i => (eqToHom (appendZero_entry i)).naturality f

/-- The represented (n+1)-uple simplicial spaces at the multi-indices `(l, 0)`. -/
def representedZero (n : ℕ) : (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  appendZero n ⋙ yoneda ⋙ (Functor.whiskeringRight _ _ _).obj
    (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))

/-- The nerves of the lax Gray tensor products of the grids with an arrow. -/
def arrowGrid (n : ℕ) : (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  appendZero n ⋙ BasedComplex.pasting (n + 1) ⋙ BasedComplex.withArrow ⋙
    BasedComplex.nerve.{u} (n + 1)

/-- A morphism of multi-indices goes to its map of grids followed by the inclusion at the end
`ε` of the arrow. -/
def pastingEnd (n : ℕ) (ε : Fin 2) :
    yoneda ⟶ BasedComplex.pasting n ⋙ BasedComplex.withArrow ⋙ yoneda ⋙
      (Functor.whiskeringLeft _ _ _).obj (BasedComplex.pasting n).op where
  app l :=
    { app := fun K => ↾fun f => (BasedComplex.pasting n).map f ≫
        (BasedComplex.endInclusion ε).app ((BasedComplex.pasting n).obj l)
      naturality := fun _ _ g => by
        ext f
        exact (congrArg (· ≫ _) (Functor.map_comp _ g.unop f)).trans (Category.assoc _ _ _) }
  naturality l l' g := by
    ext K f
    refine (congrArg (· ≫ _) (Functor.map_comp _ f g)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) ((BasedComplex.endInclusion ε).naturality _)).trans
      (Category.assoc _ _ _).symm

/-- The end `ε` of the tensor product of a grid with an arrow, on nerves. -/
def arrowGridEnd (n : ℕ) (ε : Fin 2) : representedZero.{u} n ⟶ arrowGrid n :=
  Functor.whiskerLeft (appendZero n)
    (Functor.whiskerRight (pastingEnd (n + 1) ε) ((Functor.whiskeringRight _ _ _).obj
      (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))))

/-- The n-uple simplicial space of coherent maps from a family `S` of (n+1)-uple simplicial
spaces, indexed by the multi-indices, into the extension of an n-uple one. -/
def mapsFrom (S : (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n where
  obj X :=
    { obj := fun l => coherentNat (S.obj l.unop) X.extension
      map := fun f => coherentNat.precomp (S.map f.unop) _
      map_id := fun l => by
        rw [unop_id, CategoryTheory.Functor.map_id, coherentNat.precomp_id]
      map_comp := fun f g => by
        rw [unop_comp, Functor.map_comp, coherentNat.precomp_comp] }
  map f :=
    { app := fun l => coherentNat.postcomp _ (Functor.whiskerLeft (initFunctor n).op f)
      naturality := fun _ _ _ => rfl }
  map_id X := by
    ext l q φ
    rfl
  map_comp f g := by
    ext l q φ
    rfl

/-- A map of families gives a map of the spaces of maps out of them. -/
def mapsFromPrecomp {S T : (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (α : S ⟶ T) : mapsFrom T ⟶ mapsFrom S where
  app X :=
    { app := fun l => coherentNat.precomp (α.app l.unop) _
      naturality := fun l l' f => by
        change coherentNat.precomp _ _ ≫ coherentNat.precomp _ _ =
          coherentNat.precomp _ _ ≫ coherentNat.precomp _ _
        rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, α.naturality] }
  naturality X Y f := by
    ext l q φ
    rfl

/-- The universal element of the represented space at `(l, 0)`. -/
def representedZero.universalElement (l : Fin n → SimplexCategory) :
    UniversalElement (yoneda.obj ((appendZero n).obj l) ⋙ uliftFunctor.{u, 0})
      (op ((appendZero n).obj l)) where
  elt := ⟨𝟙 _⟩
  arrow p := p.down.op
  map_arrow p := congrArg ULift.up (Category.comp_id p.down)
  arrow_map f := congrArg Quiver.Hom.op (Category.comp_id f.unop)

/-- The map of a composite, applied to a simplex. -/
theorem map_comp_app_apply {J : Type*} [Category J] (X : J ⥤ SSet.{u}) {a b c : J} (f : a ⟶ b)
    (g : b ⟶ c) (r : SimplexCategoryᵒᵖ) (x : (X.obj a).obj r) :
    (X.map (f ≫ g)).app r x = (X.map g).app r ((X.map f).app r x) := by
  rw [X.map_comp]
  rfl

/-- The value of the section at a point of the represented space: the image of the simplex under
the composite multi-index morphism. -/
theorem section_app_apply (X : NUpleSimplicialSpace.{u} n) (l : (Fin n → SimplexCategory)ᵒᵖ)
    {q r : SimplexCategoryᵒᵖ} (y : (X.obj l).obj q) (m : ℕ)
    (σ : ComposableArrows (Fin (n + 1) → SimplexCategory)ᵒᵖ m)
    (p : (((representedZero.{u} n).obj l.unop).obj σ.left).obj r)
    (t : (Δ[m] : SSet.{u}).obj r) (s : (SSet.stdSimplex.{u}.obj q.unop).obj r) :
    ((((X.map ((appendZeroInit n).app l.unop).op ≫
      (representedZero.universalElement l.unop).coherentNatSection X.extension).app q) y).1
        m σ).app r (p, t, s) =
      (X.map (((appendZeroInit n).app l.unop).op ≫
        (initFunctor n).op.map (p.down.op ≫ σ.hom))).app r
          ((SSet.yonedaEquiv.symm y).app r s) := by
  change (X.extension.map (p.down.op ≫ σ.hom)).app r
      ((SSet.yonedaEquiv.symm ((X.map ((appendZeroInit n).app l.unop).op).app q y)).app r s) = _
  refine (congrArg (fun g => (X.extension.map (p.down.op ≫ σ.hom)).app r (g.app r s))
    (SSet.yonedaEquiv_symm_comp y _).symm).trans ?_
  exact (map_comp_app_apply X _ ((initFunctor n).op.map _) r _).symm

/-- An n-uple simplicial space maps, by an equivalence at every level, to the space of maps out
of the represented spaces. -/
def toMapsFromRepresented : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ mapsFrom (representedZero n) where
  app X :=
    { app := fun l => X.map ((appendZeroInit n).app l.unop).op ≫
        (representedZero.universalElement l.unop).coherentNatSection X.extension
      naturality := fun l l' f => by
        ext q y
        refine Subtype.ext (funext fun m => funext fun σ => ?_)
        ext r ⟨p, t, s⟩
        refine (section_app_apply X l' ((X.map f).app q y) m σ p t s).trans ?_
        refine Eq.trans ?_ (section_app_apply X l y m σ
          ((((representedZero n).map f.unop).app σ.left).app r p) t s).symm
        refine (congrArg (fun g => (X.map _).app r (g.app r s))
          (SSet.yonedaEquiv_symm_comp y _).symm).trans ?_
        refine (map_comp_app_apply X f _ r ((SSet.yonedaEquiv.symm y).app r s)).symm.trans ?_
        refine congrArg (fun g => (X.map g).app r ((SSet.yonedaEquiv.symm y).app r s)) ?_
        apply Quiver.Hom.unop_inj
        change ((initFunctor n).map (σ.hom.unop ≫ p.down) ≫ (appendZeroInit n).app l'.unop) ≫
            f.unop = (initFunctor n).map (σ.hom.unop ≫ p.down ≫ (appendZero n).map f.unop) ≫
              (appendZeroInit n).app l.unop
        have h := (appendZeroInit n).naturality f.unop
        dsimp at h
        rw [← Category.assoc σ.hom.unop, Functor.map_comp (initFunctor n) (_ ≫ _),
          Category.assoc, Category.assoc, ← h] }
  naturality X Y f := by
    ext l q y
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext r ⟨p, t, s⟩
    refine (section_app_apply Y l ((f.app l).app q y) m σ p t s).trans ?_
    refine Eq.trans ?_ (congrArg ((f.app ((initFunctor n).op.obj σ.right)).app r)
      (section_app_apply X l y m σ p t s)).symm
    refine (congrArg (fun g => (Y.map _).app r (g.app r s))
      (SSet.yonedaEquiv_symm_comp y _).symm).trans ?_
    exact (congrArg (fun g : X.obj l ⟶ _ => g.app r ((SSet.yonedaEquiv.symm y).app r s))
      (f.naturality _)).symm

/-- The lax arrows of a functor `C` from Segal's category to n-uple simplicial spaces, formed
at every `⟨m⟩`: the cells of multi-index `l` are the coherent maps into `C` from the lax Gray
tensor product of the grid `l` with an arrow. -/
def laxArrow (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  C ⋙ mapsFrom (arrowGrid n)

/-- The model of `C` in which the ends of lax arrows are taken. -/
def laxArrowEndsModel (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  C ⋙ mapsFrom (representedZero n)

/-- The end `ε` of lax arrows: `0` is the source and `1` the target. -/
def laxArrowEnd (ε : Fin 2) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    laxArrow C ⟶ laxArrowEndsModel C :=
  Functor.whiskerLeft C (mapsFromPrecomp (arrowGridEnd n ε))

/-- The equivalence from `C` to the model in which the ends of lax arrows are taken. -/
def toLaxArrowEndsModel (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : C ⟶ laxArrowEndsModel C :=
  Functor.whiskerLeft C toMapsFromRepresented

/-- The composite of a symmetric monoidal functor with a natural transformation of the
targets. -/
def symmMonoidalFun.postcompObj {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (g : B ⟶ B')
    (Z : (symmMonoidalFun A B).Obj) : (symmMonoidalFun A B').Obj :=
  (coherentNat.postcomp _ (Functor.uncurry.map g)).app (op ⦋0⦌) Z

end HigherCat

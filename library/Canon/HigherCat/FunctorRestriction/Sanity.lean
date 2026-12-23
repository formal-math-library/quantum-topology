import Canon.HigherCat.FunctorRestriction
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.FunctorRestrictionValues

/-!
# Tests of restriction along representables

* The functor of represented n-uple simplicial spaces has the represented spaces as its values.
* Restriction along the cells of `E` sends a transformation `Z` and a cell `e` to the restriction
  `(a, f) ↦ Z (a, f* e)`, and for a represented `E` it is inverse to evaluation at the identity.
* The collapse sends a functor to its values on the classes of the walking cells; with one
  direction it is an isomorphism, and with two directions it is not surjective.
* For the point, the represented square with two objects in one direction and the projection,
  restriction sends each cell to its own value, and the result is not in the image of the
  collapse.
* With one direction the walking cells are the represented sets; with two, the walking cell of
  `(0, 1)` is a point and that of `(1, 1)` has two objects.
* For a represented `E` restriction is a weak equivalence, and the collapse leg is injective,
  with one direction invertible and with two not surjective.
* With one direction the transformations out of the products with the representables form a
  complete Segal space for a free source and a symmetric monoidal target.
-/

namespace HigherCat

namespace FunctorRestrictionSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ}

/-- The values of the functor of represented n-uple simplicial spaces are the representables. -/
theorem representableFunctor_obj (k : Fin n → SimplexCategory) :
    (representableFunctor.{u} n).obj k = representable.{u} k :=
  rfl

variable (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- Restriction along the cells of `E` of a transformation `Z`, evaluated at a cell `e` and then
at a pair `(a, f)`, is the value of `Z` at `(a, f* e)`. -/
theorem evalAt_restrictCells (E : NUpleSimplicialSpace.{u} n)
    (Z : (coherentNat (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ E)) (Functor.uncurry.obj B)) _⦋0⦌)
    (l : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj l) _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌)
    (f : d.2.unop ⟶ l.unop) :
    (coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{u} n).obj l.unop)) d
          (a, ULift.up f)).app (op ⦋0⦌)
        ((coherentNat.evalAt l e).app (op ⦋0⦌)
          ((symmMonoidalNUpleFun.restrictCells A B E).app (op ⦋0⦌) Z)) =
      (coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ E)) d (a, (E.map f.op).app (op ⦋0⦌) e)).app (op ⦋0⦌) Z := by
  refine (congrArg _ ((congrArg _ (coherentNat.curry_app_zero _ Z)).trans
    (coherentNat.evalAt_ofNatTrans _ _ _))).trans ?_
  exact coherentNat.evalAt_restrict (symmMonoidalNUpleFun.cellPairing A E l)
    (symmMonoidalNUpleFun.cellPairing_natural A E l) Z e d (a, ULift.up f)

/-- The cell of the identity of the represented n-uple simplicial space of `k`. -/
def identityCell (k : Fin n → SimplexCategory) :
    (((representableFunctor.{u} n).obj k).obj (op k)) _⦋0⦌ :=
  ULift.up (𝟙 k)

/-- The value at a vertex `x` of the family of a transformation with parameters is the component
of the transformation at that vertex. -/
theorem evalAt_ofParam {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}}
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) (d : D) (x : (F.obj d) _⦋0⦌) :
    (CoherentFamily.ofParam τ y).evalAt d x = lift (SSet.const x) y ≫ τ.app d := by
  ext q p
  refine congrArg (fun z => (τ.app d).app q (z, y.app q p)) ?_
  show (F.map (𝟙 d)).app q ((SSet.const x).app q p) = _
  rw [F.map_id]
  rfl

/-- For a represented `E`, restriction along its cells followed by evaluation at the cell of the
identity does nothing: the transformations out of `A × Δ(k)` are the cells of multi-index `k` of
`symmMonoidalNUpleFun A B`. -/
theorem restrictCells_representable_evalAt (k : Fin n → SimplexCategory) :
    symmMonoidalNUpleFun.restrictCells A B ((representableFunctor.{u} n).obj k) ≫
      coherentNat.evalAt (op k) (identityCell k) = 𝟙 _ := by
  ext q Z
  show SSet.yonedaEquiv ((CoherentFamily.ofParam
    (symmMonoidalNUpleFun.restrictCellsTrans A B ((representableFunctor.{u} n).obj k))
      (SSet.yonedaEquiv.symm Z)).evalAt (op k) (identityCell k)) = Z
  refine (congrArg SSet.yonedaEquiv (evalAt_ofParam _ _ _ _)).trans
    ((SSet.yonedaEquiv_comp _ _).trans ?_)
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext q' ⟨⟨a, f⟩, t, s⟩
  refine (congrArg (fun z => (z.1 m σ).app q' (((a, ULift.up (f.down ≫ 𝟙 k)) :
    ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (representableFunctor.{u} n).obj k)).obj σ.left).obj q'), t, s))
        (SSet.yonedaEquiv.apply_symm_apply Z)).trans ?_
  rw [Category.comp_id]
  rfl

/-- The collapse evaluates a functor at the class of a morphism to the multi-index. -/
theorem evalAt_collapse (k : (Fin n → SimplexCategory)ᵒᵖ)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌)
    (f : d.2.unop ⟶ k.unop) :
    (symmMonoidalFun.collapse A B).app k ≫
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{u} n).obj k.unop)) d
            (a, ULift.up f) =
      coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) d
            (a, ULift.up (Quot.mk _ f)) :=
  coherentNat.precomp_evalAt _ _ _

/-- The map to the transformations out of the products with the representables, evaluated at a
cell of `E`, is evaluation followed by the collapse. -/
theorem toNUpleFun_evalAt (E : NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌) :
    symmMonoidalFun.toNUpleFun A B E ≫ coherentNat.evalAt k e =
      coherentNat.evalAt k e ≫ (symmMonoidalFun.collapse A B).app k :=
  coherentNat.postcomp_evalAt _ _ _

/-- With one direction the collapse is an isomorphism at every multi-index. -/
theorem isIso_collapse_one (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : IsIso ((symmMonoidalFun.collapse A B).app k) := by
  have h : IsIso ((NUpleSimplicialSpace.toCellSet 1).app k.unop) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    rw [isIso_iff_bijective]
    refine ⟨fun f g hfg => ?_, fun c => Quot.exists_rep c⟩
    exact congrArg (Quot.lift (fun f => f) fun _ _ h => MonoidalFunSanity.eq_of_cellRel_one h) hfg
  exact MonoidalFunSanity.isIso_precomp _ _

/-- With one direction, out of the free `Γ`-object into a symmetric monoidal target the
transformations out of the products with the representables form a complete Segal space. -/
theorem isCompleteNFoldSegal_freeGamma_one (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (hB : IsSymmetricMonoidalComplete B) :
    IsCompleteNFoldSegal (symmMonoidalNUpleFun (MonoidalFunSanity.freeGamma 1) B) := by
  refine (isCompleteNFoldSegal_iff_of_isWeakEquivalence
    (symmMonoidalFun.collapse (MonoidalFunSanity.freeGamma 1) B)
    (fun k => ?_) (fun _ => coherentNat.kanComplex_of_kanComplex fun d => (hB.2 d.1).2.1 d.2.unop)
    (fun _ => coherentNat.kanComplex_of_kanComplex fun d => (hB.2 d.1).2.1 d.2.unop)).1
      (MonoidalFunSanity.isCompleteNFoldSegal_symmMonoidalFun_freeGamma hB)
  have := isIso_collapse_one (MonoidalFunSanity.freeGamma 1) B k
  exact isWeakEquivalence_of_isIso _

/-- The `Γ`-object with one point in every value. -/
def pointGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  (Functor.const _).obj (NUpleSimplicialSpace.const n Δ[0])

/-- The `Γ`-object constant at the represented space of the multi-index `(0, 1)`, which is not
globular. -/
def squareGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  (Functor.const _).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])

/-- The projection to the second factor is a transformation out of the product of the point with
the representable of `(0, 1)`. -/
def projection :
    Functor.uncurry.obj (pointGamma 2) ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin 2 → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]) ⟶
      Functor.uncurry.obj squareGamma where
  app d := snd _ _
  naturality d d' f := by ext q x; rfl

/-- A natural transformation out of the product with a representable that is the collapse of a
functor takes equal values at two morphisms that give the same cell. -/
theorem app_eq_of_collapse_eq (k : (Fin n → SimplexCategory)ᵒᵖ)
    (τ : Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (representableFunctor.{u} n).obj k.unop) ⟶ Functor.uncurry.obj B)
    (Z : ((symmMonoidalFun A B).obj k) _⦋0⦌)
    (hZ : ((symmMonoidalFun.collapse A B).app k).app (op ⦋0⦌) Z = coherentNat.ofNatTrans τ)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌)
    {f g : d.2.unop ⟶ k.unop} (h : NUpleSimplicialSpace.CellRel f g) :
    (τ.app d).app (op ⦋0⦌) (a, ULift.up f) = (τ.app d).app (op ⦋0⦌) (a, ULift.up g) := by
  have e : ∀ f : d.2.unop ⟶ k.unop,
      (coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) d
            (a, ULift.up (Quot.mk _ f))).app (op ⦋0⦌) Z =
        (τ.app d).app (op ⦋0⦌) (a, ULift.up f) := fun f =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (evalAt_collapse A B k d a f) (op ⦋0⦌))
      Z).symm.trans ((congrArg _ hZ).trans (coherentNat.evalAt_ofNatTrans τ d _))
  exact (e f).symm.trans ((congrArg (fun c => (coherentNat.evalAt (F := Functor.uncurry.obj A ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) d (a, ULift.up c)).app (op ⦋0⦌) Z)
        (Quot.sound h)).trans (e g))

/-- A morphism of multi-indices from `(0, 0)` to `(0, 1)`, the vertex `c` in the second
direction. -/
def vertexHom (c : Fin 2) : zeroIndex 2 ⟶ (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) := fun i =>
  match i with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ c

/-- The two vertices of `(0, 1)` give the same cell of the walking cell. -/
theorem cellRel_vertexHom : NUpleSimplicialSpace.CellRel (vertexHom 0) (vertexHom 1) :=
  ⟨0, fun j hj => by rw [Fin.le_zero_iff.1 hj]; rfl, 0,
    SimplexCategory.isTerminalZero.hom_ext _ _⟩

/-- With two directions the collapse is not surjective on vertices, so the transformations out of
the products with the representables are not the functors: the projection out of the product
with the representable of `(0, 1)` separates two morphisms that give one cell. -/
theorem not_surjective_collapse :
    ¬ Function.Surjective ⇑(ConcreteCategory.hom
      (((symmMonoidalFun.collapse (pointGamma 2) squareGamma).app
        (op ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌))) := by
  intro h
  obtain ⟨Z, hZ⟩ := h (coherentNat.ofNatTrans projection)
  have e : (ULift.up (vertexHom 0) : ULift (zeroIndex 2 ⟶ _)) = ULift.up (vertexHom 1) :=
    app_eq_of_collapse_eq (pointGamma 2) squareGamma (op ![⦋0⦌, ⦋1⦌]) projection Z hZ
      ((0 : ℕ), op (zeroIndex 2)) (SSet.stdSimplex.obj₀Equiv.symm 0) cellRel_vertexHom
  have e1 := congrArg (fun g : ULift (zeroIndex 2 ⟶ _) => (g.down 1).toOrderHom 0) e
  exact absurd e1 (by decide)

/-- Restriction of the projection along a cell `e` of the square, at a vertex `f` of the
represented object of its multi-index, is the vertex `f ≫ e` of the square. -/
theorem restrictCells_projection (l : (Fin 2 → SimplexCategory)ᵒᵖ)
    (e : l.unop ⟶ (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory))
    (f : zeroIndex 2 ⟶ l.unop) :
    (coherentNat.evalAt (F := Functor.uncurry.obj (pointGamma 2) ⊗ (CategoryTheory.Prod.snd
        SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ ⋙ (representableFunctor.{0} 2).obj l.unop))
          ((0 : ℕ), op (zeroIndex 2))
          (SSet.stdSimplex.obj₀Equiv.symm 0, ULift.up f)).app (op ⦋0⦌)
        ((coherentNat.evalAt l (ULift.up e :
            (((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]).obj l) _⦋0⦌)).app (op ⦋0⦌)
          ((symmMonoidalNUpleFun.restrictCells (pointGamma 2) squareGamma
            ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)
              (coherentNat.ofNatTrans projection))) =
      (ULift.up (f ≫ e) : ULift (zeroIndex 2 ⟶ _)) :=
  (evalAt_restrictCells (pointGamma 2) squareGamma ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])
    (coherentNat.ofNatTrans projection) l (ULift.up e) ((0 : ℕ), op (zeroIndex 2))
      (SSet.stdSimplex.obj₀Equiv.symm 0) f).trans (coherentNat.evalAt_ofNatTrans projection _ _)

/-- The two vertices of `(0, 1)`, cells of multi-index `(0, 0)`, are sent to different vertices:
restriction of the projection uses the cell. -/
theorem restrictCells_projection_separates :
    (coherentNat.evalAt (op (zeroIndex 2)) (ULift.up (vertexHom 0) :
        (((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]).obj (op (zeroIndex 2))) _⦋0⦌)).app
          (op ⦋0⦌) ((symmMonoidalNUpleFun.restrictCells (pointGamma 2) squareGamma
            ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)
              (coherentNat.ofNatTrans projection)) ≠
      (coherentNat.evalAt (op (zeroIndex 2)) (ULift.up (vertexHom 1) :
        (((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]).obj (op (zeroIndex 2))) _⦋0⦌)).app
          (op ⦋0⦌) ((symmMonoidalNUpleFun.restrictCells (pointGamma 2) squareGamma
            ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)
              (coherentNat.ofNatTrans projection)) := by
  intro h
  have e := (restrictCells_projection (op (zeroIndex 2)) (vertexHom 0) (𝟙 _)).symm.trans
    ((congrArg _ h).trans (restrictCells_projection (op (zeroIndex 2)) (vertexHom 1) (𝟙 _)))
  exact absurd (congrArg (fun g : ULift (zeroIndex 2 ⟶ _) => (g.down 1).toOrderHom 0) e)
    (by decide)

/-- The restriction of the projection is not a map into the functors: it is outside the image of
the collapse leg. -/
theorem restrictCells_projection_notMem_range :
    (symmMonoidalNUpleFun.restrictCells (pointGamma 2) squareGamma
        ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)
          (coherentNat.ofNatTrans projection) ∉
      Set.range ((symmMonoidalFun.toNUpleFun (pointGamma 2) squareGamma
        ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)) :=
  symmMonoidalFun.restrictCells_notMem_range_toNUpleFun _ _ _ projection
    ((0 : ℕ), op (zeroIndex 2)) (SSet.stdSimplex.obj₀Equiv.symm 0) cellRel_vertexHom
    fun e => absurd (congrArg (fun g : ULift (zeroIndex 2 ⟶ _) => (g.down 1).toOrderHom 0) e)
      (by decide)

/-- With one direction the walking cell is the represented set. -/
theorem bijective_toCellSet_one (k : Fin 1 → SimplexCategory)
    (l : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Function.Bijective (((NUpleSimplicialSpace.toCellSet 1).app k).app l) :=
  ⟨fun _ _ h => congrArg (Quot.lift (fun f => f)
    fun _ _ h => MonoidalFunSanity.eq_of_cellRel_one h) h, fun c => Quot.exists_rep c⟩

/-- The walking cell of `(0, 1)` is a point in every multi-index. -/
theorem subsingleton_cellSet_zero_one (l : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Subsingleton (((NUpleSimplicialSpace.cellSet 2).obj ![⦋0⦌, ⦋1⦌]).obj l) :=
  ⟨fun a b => Quot.induction_on₂ a b fun f g => Quot.sound ⟨0, fun j hj => by
    rw [Fin.le_zero_iff.1 hj]; exact SimplexCategory.isTerminalZero.hom_ext _ _, 0,
    SimplexCategory.isTerminalZero.hom_ext _ _⟩⟩

/-- The walking cell of `(1, 1)`, the free 2-cell, has two objects: the class of a vertex of the
square is its first coordinate. -/
theorem card_cellSet_one_one :
    Nat.card (((NUpleSimplicialSpace.cellSet 2).obj ![⦋1⦌, ⦋1⦌]).obj (op (zeroIndex 2))) = 2 := by
  refine (Nat.card_eq_of_bijective (Quot.lift
    (fun f : zeroIndex 2 ⟶ (![⦋1⦌, ⦋1⦌] : Fin 2 → SimplexCategory) => (f 0).toOrderHom 0)
    fun f g ⟨i, hi, _⟩ => congrArg (fun h : ⦋0⦌ ⟶ ⦋1⦌ => h.toOrderHom 0) (hi 0 (Fin.zero_le i)))
    ⟨?_, fun c => ?_⟩).trans (Nat.card_fin 2)
  · rintro ⟨f⟩ ⟨g⟩ h
    refine Quot.sound ⟨0, fun j hj => ?_, (f 0).toOrderHom 0, ?_⟩
    · rw [Fin.le_zero_iff.1 hj]
      exact (SimplexCategory.eq_const_of_zero (f 0)).trans
        ((congrArg (SimplexCategory.const ⦋0⦌ ⦋1⦌) h).trans
          (SimplexCategory.eq_const_of_zero (g 0)).symm)
    · exact SimplexCategory.eq_const_of_zero (f 0)
  · exact ⟨Quot.mk _ fun j => match j with
      | ⟨0, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ c
      | ⟨1, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, rfl⟩

/-- For a represented `E` restriction along the cells is a weak homotopy equivalence. -/
theorem isWeakEquivalence_restrictCells_representable (k : Fin n → SimplexCategory) :
    IsWeakEquivalence
      (symmMonoidalNUpleFun.restrictCells A B ((representableFunctor.{u} n).obj k)) :=
  symmMonoidalNUpleFun.isWeakEquivalence_restrictCells_representable A B k

/-- The collapse leg is injective in every dimension. -/
theorem toNUpleFun_app_injective (E : NUpleSimplicialSpace.{u} n) (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((symmMonoidalFun.toNUpleFun A B E).app q) :=
  symmMonoidalFun.toNUpleFun_app_injective A B E q

/-- With one direction the collapse leg is invertible for every `E`, so both legs are weak
equivalences on the simplices. -/
theorem isIso_toNUpleFun_one (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (E : NUpleSimplicialSpace.{u} 1) : IsIso (symmMonoidalFun.toNUpleFun A B E) :=
  symmMonoidalFun.isIso_toNUpleFun_one A B E

/-- With two directions the collapse leg is not surjective for the square. -/
theorem not_surjective_toNUpleFun :
    ¬ Function.Surjective ((symmMonoidalFun.toNUpleFun (pointGamma 2) squareGamma
      ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)) :=
  fun h => restrictCells_projection_notMem_range (h _)

end FunctorRestrictionSanity

end HigherCat

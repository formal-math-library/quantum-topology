import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.DiscreteHom
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Constant symmetric monoidal functors to a simplicial space

For a 1-uple simplicial space `X`, the functor from Segal's category that is constant at `X`
receives from every `Γ`-object `A` the constant functors at the objects of `X`, and these are
the objects in the image of a map of 1-uple simplicial spaces
`HigherCat.symmMonoidalFun.constFunctorMap A X` from `X` to the symmetric monoidal functors from
`A`: a cell of `X` of multi-index `k` goes to the homotopy coherent map on the product of `A`
with the walking cell of multi-index `k` that forgets `A` and is that cell on the walking cell.
So an equivalence between two objects of `X` gives an equivalence between the constant functors
at them, also when no path of the space of objects of `X` joins the two objects: when the
levels of `X` are discrete, the constant functors at two different objects lie in different
path components of the space of functors
(`HigherCat.symmMonoidalFun.eq_of_π₀_mk_ofNatTrans_constObjTrans_eq`).

The map rests on `HigherCat.coherentNat.curry`: a natural transformation from the product of a
diagram `F` with the constant diagram at a simplicial set `K` to a diagram `G` gives a map from
`K` to the homotopy coherent natural transformations from `F` to `G`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

open NUpleSimplicialSpace

section Curry

variable {D : Type} [SmallCategory D]

/-- The family of a natural transformation `τ` from the product of `F` with the constant diagram
at `K` to `G`, and of a map `y` from the parameter object to `K`: on a chain it applies
`F(d₀ ⟶ dₙ)`, pairs the result with the image under `y` of the parameter and applies `τ`. -/
def CoherentFamily.ofParam {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}}
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) : CoherentFamily F G K' :=
  fun m σ => lift (fst (F.obj σ.left) (Δ[m] ⊗ K') ≫ F.map σ.hom)
    (snd (F.obj σ.left) (Δ[m] ⊗ K') ≫ snd Δ[m] K' ≫ y) ≫ τ.app σ.right

/-- The family of a transformation with parameters is coherent. -/
theorem CoherentFamily.ofParam_isCoherent {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}}
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) :
    (CoherentFamily.ofParam τ y).IsCoherent := by
  intro k n θ σ
  have hc : σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
      ComposableArrows.hom ((nerve D).map θ.op σ) ≫
        σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))) = σ.hom := by
    erw [← σ.map_comp, ← σ.map_comp]
    rfl
  have hnat := τ.naturality (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))
  ext q ⟨a, t, p⟩
  have h2 := congrFun (congrArg (fun t => ((t.app q : _ → _))) hnat)
    ((F.map (ComposableArrows.hom ((nerve D).map θ.op σ))).app q
      ((F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app q a), y.app q p)
  refine h2.symm.trans ?_
  have hF : F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
      F.map (ComposableArrows.hom ((nerve D).map θ.op σ)) ≫
        F.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) = F.map σ.hom :=
    ((F.map_comp _ _).trans (congrArg (F.map _ ≫ ·) (F.map_comp _ _))).symm.trans
      (congrArg F.map hc)
  have h3 := congrFun (congrArg (fun t => ((t.app q : _ → _))) hF) a
  exact congrArg (fun b => (τ.app σ.right).app q (b, y.app q p)) h3

/-- Reparametrising the family of a transformation with parameters composes the map to `K`. -/
theorem CoherentFamily.ofParam_comap {F G : D ⥤ SSet.{u}} {K K' K'' : SSet.{u}}
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) (κ : K'' ⟶ K') :
    (CoherentFamily.ofParam τ y).comap κ = CoherentFamily.ofParam τ (κ ≫ y) := by
  funext m σ
  ext q ⟨a, t, p⟩
  rfl

/-- Precomposing the family of a transformation with parameters with a natural transformation
of the source diagrams precomposes the transformation. -/
theorem CoherentFamily.ofParam_precomp {F F' G : D ⥤ SSet.{u}} {K K' : SSet.{u}}
    (α : F' ⟶ F) (τ : F ⊗ (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) :
    (CoherentFamily.ofParam τ y).precomp α =
      CoherentFamily.ofParam (α ▷ (Functor.const D).obj K ≫ τ) y := by
  funext m σ
  ext q ⟨a, t, p⟩
  exact congrArg (fun b => (τ.app σ.right).app q (b, y.app q p))
    (congrFun (congrArg (fun t => ((t.app q : _ → _))) (α.naturality σ.hom)) a).symm

/-- The map from `K` to the homotopy coherent natural transformations from `F` to `G` given by
a natural transformation `τ` from the product of `F` with the constant diagram at `K` to `G`:
a simplex of `K` goes to the family of `τ` and of the simplex. -/
def coherentNat.curry {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) : K ⟶ coherentNat F G where
  app q := ↾fun x => ⟨CoherentFamily.ofParam τ (SSet.yonedaEquiv.symm x),
    CoherentFamily.ofParam_isCoherent τ _⟩
  naturality q q' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Eq.trans ?_ (CoherentFamily.ofParam_comap τ _ _).symm
    exact congrArg (CoherentFamily.ofParam τ)
      (SSet.yonedaEquiv_symm_naturality_left f.unop x).symm

/-- The map of a transformation with parameters, followed by precomposition with `α`, is the
map of the transformation precomposed with `α`. -/
theorem coherentNat.curry_precomp {F F' G : D ⥤ SSet.{u}} {K : SSet.{u}} (α : F' ⟶ F)
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) :
    coherentNat.curry τ ≫ coherentNat.precomp α G =
      coherentNat.curry (α ▷ (Functor.const D).obj K ≫ τ) := by
  ext q x
  exact Subtype.ext (CoherentFamily.ofParam_precomp α τ _)

/-- A map `κ` of parameter objects, followed by the map of a transformation with parameters,
is the map of the transformation precomposed with `κ` in the parameter. -/
theorem coherentNat.comp_curry {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}} (κ : K' ⟶ K)
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) :
    κ ≫ coherentNat.curry τ =
      coherentNat.curry (F ◁ (Functor.const D).map κ ≫ τ) := by
  ext q x
  refine Subtype.ext ?_
  refine (congrArg (CoherentFamily.ofParam τ) (SSet.yonedaEquiv_symm_comp x κ).symm).trans ?_
  funext m σ
  ext q' ⟨a, t, p⟩
  rfl

/-- At a vertex `v` of `K`, the map of a transformation with parameters is the vertex of the
natural transformation obtained by fixing the parameter at `v`. -/
theorem coherentNat.curry_app_zero {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (τ : F ⊗ (Functor.const D).obj K ⟶ G) (v : K _⦋0⦌) :
    (coherentNat.curry τ).app (op ⦋0⦌) v =
      coherentNat.ofNatTrans (lift (𝟙 F) (constNatTrans F v) ≫ τ) := by
  refine Subtype.ext ?_
  refine (congrArg (CoherentFamily.ofParam τ) (SSet.yonedaEquiv_symm_zero v)).trans ?_
  funext m σ
  ext q ⟨a, t, p⟩
  rfl

end Curry

/-! ### The walking cells in one direction -/

/-- With one direction the walking cells are the represented simplices: two morphisms of
multi-indices with a single entry that give the same cell are equal. -/
theorem NUpleSimplicialSpace.CellRel.eq_of_one {l k : Fin 1 → SimplexCategory} {f g : l ⟶ k}
    (h : NUpleSimplicialSpace.CellRel f g) : f = g := by
  obtain ⟨i, hi, -⟩ := h
  funext j
  exact hi j (le_of_eq (Subsingleton.elim j i))

/-- With one direction, the morphism of multi-indices of a cell of a walking cell. -/
def NUpleSimplicialSpace.cellHom {l k : Fin 1 → SimplexCategory}
    (c : Quot (NUpleSimplicialSpace.CellRel (l := l) (k := k))) : l ⟶ k :=
  Quot.lift (fun f => f) (fun _ _ h => h.eq_of_one) c

/-- The action of the walking cell of multi-index `k` on a 1-uple simplicial space `X`: a cell
of multi-index `l` of the walking cell, a morphism from `l` to `k`, sends the simplices of the
level `k` of `X` to simplices of the level `l`. -/
def NUpleSimplicialSpace.cellAct (X : NUpleSimplicialSpace.{u} 1) (k : Fin 1 → SimplexCategory)
    (l : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((NUpleSimplicialSpace.cell.{u} 1).obj k).obj l ⊗ X.obj (op k) ⟶ X.obj l where
  app q := ↾fun p => (X.map (NUpleSimplicialSpace.cellHom p.1.down).op).app q p.2
  naturality q q' f := by
    ext p
    exact NatTrans.naturality_apply (X.map _) f p.2

/-! ### Constant functors -/

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (X : NUpleSimplicialSpace.{u} 1)

/-- The natural transformation, with parameters in the level `k` of `X`, from the product of
`A` with the walking cell of multi-index `k` to the constant `Γ`-object at `X`: it forgets `A`
and lets the walking cell act on the parameter. -/
def constCellTrans (k : Fin 1 → SimplexCategory) :
    (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} 1).obj k)) ⊗ (Functor.const _).obj (X.obj (op k)) ⟶
      Functor.uncurry.obj ((Functor.const SegalGamma).obj X) where
  app d := snd _ _ ▷ _ ≫ NUpleSimplicialSpace.cellAct X k d.2
  naturality d d' g := by
    ext q ⟨⟨a, θ⟩, x⟩
    obtain ⟨θ⟩ := θ
    induction θ using Quot.inductionOn with
    | _ f =>
      show (X.map (g.2.unop ≫ f).op).app q x = (X.map g.2).app q ((X.map f.op).app q x)
      rw [op_comp, X.map_comp]
      rfl

/-- The constant functors to the constant `Γ`-object at a 1-uple simplicial space `X`, as a map
of 1-uple simplicial spaces from `X` to the symmetric monoidal functors from `A`: a cell of `X`
of multi-index `k` goes to the homotopy coherent map from the product of `A` with the walking
cell of multi-index `k` that forgets `A` and is the cell on the walking cell. -/
def symmMonoidalFun.constFunctorMap :
    X ⟶ symmMonoidalFun A ((Functor.const SegalGamma).obj X) where
  app k := coherentNat.curry (constCellTrans A X k.unop)
  naturality k k' g := by
    show X.map g ≫ coherentNat.curry (constCellTrans A X k'.unop) =
      coherentNat.curry (constCellTrans A X k.unop) ≫
        coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft _
          ((NUpleSimplicialSpace.cell.{u} 1).map g.unop)) _
    rw [coherentNat.comp_curry, coherentNat.curry_precomp]
    congr 1
    ext d q ⟨⟨a, θ⟩, x⟩
    obtain ⟨θ⟩ := θ
    induction θ using Quot.inductionOn with
    | _ f =>
      show (X.map f.op).app q ((X.map g).app q x) = (X.map (f ≫ g.unop).op).app q x
      rw [op_comp, X.map_comp]
      rfl

/-- The natural transformation from `A` to the constant `Γ`-object at `X` that sends every cell
to the degenerate cell of the object `x` of `X`. -/
def constObjTrans (x : X.Obj) : A ⟶ (Functor.const SegalGamma).obj X where
  app m :=
    { app := fun l => SSet.const ((X.map (toZero l.unop).op).app (op ⦋0⦌) x)
      naturality := fun l l' g => by
        have h : (toZero l'.unop).op = (toZero l.unop).op ≫ g :=
          Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
        rw [SSet.comp_const, SSet.const_comp, h, X.map_comp]
        rfl }
  naturality m m' f := by
    ext l q a
    rfl

/-- The map of the constant functors sends an object `x` of `X` to the functor of the natural
transformation that is constant at `x`. -/
theorem symmMonoidalFun.objMap_constFunctorMap (x : X.Obj) :
    objMap (symmMonoidalFun.constFunctorMap A X) x =
      symmMonoidalFun.ofNatTrans (constObjTrans A X x) := by
  refine (coherentNat.curry_app_zero _ x).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1
  ext d q ⟨a, θ⟩
  obtain ⟨θ⟩ := θ
  induction θ using Quot.inductionOn with
  | _ f =>
    have hf : f = toZero _ := funext fun _ => Subsingleton.elim _ _
    subst hf
    exact NatTrans.naturality_apply (X.map (toZero d.2.unop).op) (q.unop.const ⦋0⦌ 0).op x

/-- The value of the constant functor at the object `x` of `X` at every object of `A` is `x`. -/
theorem symmMonoidalFun.evalAt_ofNatTrans_constObjTrans (x : X.Obj) (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalAt ((Functor.const SegalGamma).obj X) (op (zeroIndex 1)) p).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (constObjTrans A X x)) = x := by
  refine (symmMonoidalFun.evalAt_ofNatTrans (constObjTrans A X x) (op (zeroIndex 1)) p).trans ?_
  show ((X.obj (op (zeroIndex 1))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op)
    ((X.map (toZero (zeroIndex 1)).op).app (op ⦋0⦌) x) = x
  have h0 : toZero (zeroIndex 1) = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
  rw [h0, SimplexCategory.const_eq_id]
  simp

/-- For a simplicial set `N`, viewed as a 1-uple simplicial space with discrete levels, the
constant functors at two vertices of `N` that lie in the same path component of the space of
symmetric monoidal functors are equal, as soon as the source has an object: the value at the
object is a map to a discrete space. -/
theorem symmMonoidalFun.eq_of_π₀_mk_ofNatTrans_constObjTrans_eq (N : SSet.{u})
    (p : (A.obj (1 : ℕ)).Obj) {x y : N _⦋0⦌}
    (h : SSet.π₀.mk
        (X := (symmMonoidalFun A ((Functor.const SegalGamma).obj (discreteSpace.obj N))).core)
        (symmMonoidalFun.ofNatTrans (constObjTrans A (discreteSpace.obj N) x)) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (constObjTrans A (discreteSpace.obj N) y))) :
    x = y := by
  have h1 := congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt
    ((Functor.const SegalGamma).obj (discreteSpace.obj N)) (op (zeroIndex 1)) p)) h
  have h2 := (SSet.mapπ₀_mk _ _).symm.trans (h1.trans (SSet.mapπ₀_mk _ _))
  have h3 : SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) x =
      SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) y :=
    (congrArg SSet.π₀.mk
      (symmMonoidalFun.evalAt_ofNatTrans_constObjTrans A (discreteSpace.obj N) x p)).symm.trans
      (h2.trans (congrArg SSet.π₀.mk
        (symmMonoidalFun.evalAt_ofNatTrans_constObjTrans A (discreteSpace.obj N) y p)))
  exact (π₀DiscreteEquiv_mk _).symm.trans
    ((congrArg (π₀DiscreteEquiv _) h3).trans (π₀DiscreteEquiv_mk _))

/-- With values in the category with two objects `true` and `false` and exactly one morphism
between any two of them, regarded through its nerve as a 1-uple simplicial space with discrete
levels, the constant functors at the two objects lie in different path components of the space
of symmetric monoidal functors, as soon as the source has an object. -/
theorem symmMonoidalFun.π₀_mk_ofNatTrans_constObjTrans_codiscrete_ne
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (p : (A.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun A ((Functor.const SegalGamma).obj
          (discreteSpace.obj (nerve (Codiscrete Bool))))).core)
        (symmMonoidalFun.ofNatTrans (constObjTrans A
          (discreteSpace.obj (nerve (Codiscrete Bool))) (nerveEquiv.symm ⟨true⟩))) ≠
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (constObjTrans A
        (discreteSpace.obj (nerve (Codiscrete Bool))) (nerveEquiv.symm ⟨false⟩))) := fun h =>
  Bool.noConfusion (congrArg Codiscrete.as (nerveEquiv.symm.injective
    (symmMonoidalFun.eq_of_π₀_mk_ofNatTrans_constObjTrans_eq A _ p h)))

end HigherCat

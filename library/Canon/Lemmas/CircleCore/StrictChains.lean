import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.CircleCore.Fillers.Faces
import Canon.Lemmas.CircleCore.FirstIndex
import Canon.Lemmas.CircleCore.PathLifts
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherFusion.Pants.FibrantLifts
import Canon.Lemmas.HigherFusion.Pants.PointedRetract

/-!
# Strict chains of endomorphisms

A chain of endomorphisms of an object `y` is a cell with paths from its vertices to `y`. The strict
chains are the cells with vertices `y`. In an injectively fibrant diagram they are all chains up to
weak equivalence.

## Main definitions and results

* `AdditionalLemmas.CircleCore.strictChains y a`: the strict chains of length `a`.
* `AdditionalLemmas.CircleCore.toEndChains`: strict chains as chains.
* `AdditionalLemmas.CircleCore.isWeakEquivalence_toEndChains`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
open HomotopicalAlgebra SSet.modelCategoryQuillen
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- A comparison map with a homotopy fibre product, followed by a map of cospans. -/
theorem lift_comp_hoPullbackFunctor_map {J : Type*} [Category J] {W F G H F' G' H' : J ⥤ SSet.{u}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} {a : W ⟶ F} {b : W ⟶ G}
    (w : a ≫ f = b ≫ g) (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') (hα : f ≫ γ = α ≫ f')
    (hβ : g ≫ γ = β ≫ g') {V : J ⥤ SSet.{u}} (p : W ⟶ V) {a' : V ⟶ F'} {b' : V ⟶ G'}
    (w' : a' ≫ f' = b' ≫ g') (ha : a ≫ α = p ≫ a') (hb : b ≫ β = p ≫ b') :
    hoPullbackFunctor.lift w ≫ hoPullbackFunctor.map α β γ hα hβ = p ≫ hoPullbackFunctor.lift w' :=
  NatTrans.ext (funext fun j => (hoPullback.lift_map (a := a.app j) (b := b.app j)
    (NatTrans.congr_app w j) (α.app j) (β.app j) (γ.app j) (NatTrans.congr_app hα j)
    (NatTrans.congr_app hβ j)).trans ((hoPullback.lift_congr _ (NatTrans.congr_app ha j)
      (NatTrans.congr_app hb j)).trans
        (hoPullback.comp_lift (NatTrans.congr_app w' j) (p.app j)).symm))

variable {n : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)

/-- The cells with vertices `y` in the first direction. -/
def strictCells (a : SimplexCategory) (M : (Fin n → SimplexCategory)ᵒᵖ) :
    ((Y.curry.obj (op a)).obj M).Subcomplex where
  obj l := {p | ∀ v, ((Y.curry.map (SimplexCategory.const ⦋0⦌ a v).op).app M).app l p =
    ((Y.objPoint y).app M).app l (SSet.stdSimplex.objEquiv.symm (l.unop.const ⦋0⦌ 0))}
  map θ p hp v :=
    (NatTrans.naturality_apply ((Y.curry.map _).app M) θ p).trans
      ((congrArg (((Y.curry.obj (op ⦋0⦌)).obj M).map θ) (hp v)).trans
        (NatTrans.naturality_apply ((Y.objPoint y).app M) θ _).symm)

/-- The strict chains of endomorphisms of `y`: the cells with vertices `y` in the first
direction. -/
def strictChains (a : SimplexCategory) : NUpleSimplicialSpace.{u} n :=
  subdiagram (S := strictCells y a) fun _ _ f l p hp v =>
    (congrArg (fun q => q.app l p)
      ((Y.curry.map (SimplexCategory.const ⦋0⦌ a v).op).naturality f)).trans
      ((congrArg (((Y.curry.obj (op ⦋0⦌)).map f).app l) (hp v)).trans
        (congrArg (fun q => q.app l (SSet.stdSimplex.objEquiv.symm (l.unop.const ⦋0⦌ 0)))
          ((Y.objPoint y).naturality f)).symm)

/-- The underlying cells of strict chains. -/
def strictChains.ι (a : SimplexCategory) : strictChains y a ⟶ Y.curry.obj (op a) :=
  subdiagramι _

instance (a : SimplexCategory) : Mono (strictChains.ι y a) :=
  have (M : (Fin n → SimplexCategory)ᵒᵖ) : Mono ((strictChains.ι y a).app M) :=
    inferInstanceAs (Mono (strictCells y a M).ι)
  NatTrans.mono_of_mono_app _

variable {y}

theorem strictChains.ι_comp_vertex (a : SimplexCategory) (v : Fin (a.len + 1)) :
    strictChains.ι y a ≫ Y.curry.map (SimplexCategory.const ⦋0⦌ a v).op =
      toPoint _ ≫ Y.objPoint y := by
  ext M l p
  exact p.2 v

theorem strictChains.ι_comp_vertices (a : SimplexCategory) :
    strictChains.ι y a ≫ chainVertices Y a = toPoint _ ≫ Pi.lift fun _ => Y.objPoint y := by
  refine Pi.hom_ext _ _ fun v => ?_
  simp only [chainVertices, Category.assoc, Pi.lift_π]
  exact strictChains.ι_comp_vertex a v

/-- A map to cells with vertices `y`, as a map to strict chains. -/
def strictChains.lift {Z : NUpleSimplicialSpace.{u} n} {a : SimplexCategory}
    (f : Z ⟶ Y.curry.obj (op a))
    (hf : ∀ v, f ≫ Y.curry.map (SimplexCategory.const ⦋0⦌ a v).op = toPoint Z ≫ Y.objPoint y) :
    Z ⟶ strictChains y a where
  app M :=
    { app l := ↾fun p => ⟨(f.app M).app l p, fun v =>
        congrArg (fun q => (q.app M).app l p) (hf v)⟩
      naturality l l' θ := ConcreteCategory.hom_ext _ _ fun p =>
        Subtype.ext (NatTrans.naturality_apply (f.app M) θ p) }
  naturality M M' φ := by
    ext l p
    exact Subtype.ext (congrArg (fun q => q.app l p) (f.naturality φ))

@[reassoc (attr := simp)]
theorem strictChains.lift_ι {Z : NUpleSimplicialSpace.{u} n} {a : SimplexCategory}
    (f : Z ⟶ Y.curry.obj (op a))
    (hf : ∀ v, f ≫ Y.curry.map (SimplexCategory.const ⦋0⦌ a v).op = toPoint Z ≫ Y.objPoint y) :
    strictChains.lift f hf ≫ strictChains.ι y a = f :=
  rfl

/-- The structure maps of strict chains. -/
def strictChains.map {a b : SimplexCategory} (φ : b ⟶ a) : strictChains y a ⟶ strictChains y b :=
  strictChains.lift (strictChains.ι y a ≫ Y.curry.map φ.op) fun v => by
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    exact strictChains.ι_comp_vertex a _

/-- Strict chains as chains. -/
def toEndChains (a : SimplexCategory) : strictChains y a ⟶ endChainSpace Y y a :=
  hoPullbackFunctor.lift (strictChains.ι_comp_vertices a)

/-- Strict chains as chains, under structure maps. -/
theorem toEndChains_comp_map {a b : SimplexCategory} (φ : b ⟶ a) :
    toEndChains a ≫ endChainsMap y φ = strictChains.map φ ≫ toEndChains b :=
  lift_comp_hoPullbackFunctor_map _ _ _ _ _ _ _ _ rfl rfl

variable {y' : Y'.Obj}

/-- The map of strict chains induced by a map that carries `y` to `y'`. -/
def strictChains.push (g : Y ⟶ Y') (h : objMap g y = y') (a : SimplexCategory) :
    strictChains y a ⟶ strictChains y' a :=
  strictChains.lift (strictChains.ι y a ≫ (curryMap g).app (op a)) fun v => by
    subst h
    rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, strictChains.ι_comp_vertex,
      Category.assoc, objPoint_comp_curryMap]

/-- Strict chains as chains, under maps. -/
theorem toEndChains_comp_push (g : Y ⟶ Y') (h : objMap g y = y') (a : SimplexCategory) :
    toEndChains a ≫ endChainsPush g h a = strictChains.push g h a ≫ toEndChains a :=
  lift_comp_hoPullbackFunctor_map _ _ _ _ _ _ _ _ rfl rfl

/-- The vertex `v` of a simplex in the first direction. -/
abbrev vertexMap (a : SimplexCategory) (v : Fin (a.len + 1)) (M : (Fin n → SimplexCategory)ᵒᵖ) :
    op ((consFunctor n).obj (a, M.unop)) ⟶ op ((consFunctor n).obj (⦋0⦌, M.unop)) :=
  ((consFunctor n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a v) (𝟙 M.unop))).op

theorem eq_of_vertexMap_comp {a : SimplexCategory} {v v' : Fin (a.len + 1)}
    {M : (Fin n → SimplexCategory)ᵒᵖ} {d} {t t' : op ((consFunctor n).obj (⦋0⦌, M.unop)) ⟶ d}
    (h : vertexMap a v M ≫ t = vertexMap a v' M ≫ t') : v = v' ∧ t = t' := by
  have h' := congrArg Quiver.Hom.unop h
  refine ⟨congrArg (fun q => q.toOrderHom 0) (congrFun h' 0), Quiver.Hom.unop_inj (funext
    (Fin.cases (SimplexCategory.isTerminalZero.hom_ext _ _) fun i => ?_))⟩
  exact ((Category.comp_id _).symm.trans (congrFun h' i.succ)).trans (Category.comp_id _)

/-- Restriction to the vertices is a fibration if the diagram is injectively fibrant. -/
theorem fibration_chainVertices (hY : IsInjectivelyFibrant Y) (a : SimplexCategory) (M) :
    Fibration ((chainVertices Y a).app M) := by
  refine HigherFusion.Pants.fibration_of_faces (Z := Y) hY
    (c₀ := op ((consFunctor n).obj (a, M.unop))) ((chainVertices Y a).app M)
    (fun v => vertexMap a v M) (fun v => (Pi.π (fun _ => Y.curry.obj (op ⦋0⦌)) v).app M)
    (fun v => ?_) (fun {T f g} h => ?_) (fun {v v' d} t t' h => ?_)
  · exact congrArg (fun q => q.app M)
      (Pi.lift_π (fun i => Y.curry.map (SimplexCategory.const ⦋0⦌ a i).op) v)
  · exact (isLimitOfPreserves ((evaluation _ SSet.{u}).obj M) (productIsProduct _)).hom_ext
      fun v => h v.as
  · obtain ⟨rfl, rfl⟩ := eq_of_vertexMap_comp h
    rfl

/-- **The strict chains are all chains**, up to weak equivalence, if the diagram is injectively
fibrant. -/
theorem isWeakEquivalence_toEndChains (hY : IsInjectivelyFibrant Y) (a : SimplexCategory) (M) :
    IsWeakEquivalence ((toEndChains (y := y) a).app M) := by
  have := fibration_chainVertices hY a M
  have sq : IsPullback ((strictChains.ι y a).app M) ((toPoint _).app M) ((chainVertices Y a).app M)
      ((Pi.lift fun _ => Y.objPoint y).app M) := by
    refine isPullback_of_forall_app (NatTrans.congr_app (strictChains.ι_comp_vertices a) M)
      (fun l s t h _ => Subtype.ext h) fun l p t h => ⟨⟨p, fun v => ?_⟩, rfl, ?_⟩
    · refine (congrArg (fun q => (q.app M).app l p)
        (Pi.lift_π (fun i => Y.curry.map (SimplexCategory.const ⦋0⦌ a i).op) v)).symm.trans ?_
      refine (congrArg (((Pi.π (fun _ => Y.curry.obj (op ⦋0⦌)) v).app M).app l) h).trans ?_
      exact congrArg (fun q => (q.app M).app l t) (Pi.lift_π (fun _ => Y.objPoint y) v)
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst sq

/-- Strict chains in an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_strictChains (hY : IsInjectivelyFibrant Y) (a : SimplexCategory) :
    IsInjectivelyFibrant (strictChains y a) := by
  intro A B i _ hi f
  let s (v : Fin (a.len + 1)) : op a ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ a v).op
  have := hasLiftingProperty_toFaces (s := s) (isInjectivelyFibrant_curry hY) i hi
  let b : B ⟶ faces Y.curry s := faces.lift (fun _ => toPoint B ≫ Y.objPoint y) fun t t' _ => by
    rw [show t = t' from Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)]
  have sq : CommSq (f ≫ strictChains.ι y a) i (toFaces Y.curry s) b :=
    ⟨faces.hom_ext fun v => by
      rw [Category.assoc, toFaces_proj, Category.assoc, strictChains.ι_comp_vertex]
      rfl⟩
  refine ⟨strictChains.lift sq.lift fun v => ?_, ?_⟩
  · refine (congrArg (sq.lift ≫ ·) (toFaces_proj (Z := Y.curry) (s := s) v).symm).trans ?_
    exact sq.fac_right_assoc _
  · rw [← cancel_mono (strictChains.ι y a), Category.assoc, strictChains.lift_ι, sq.fac_left]

end AdditionalLemmas.CircleCore

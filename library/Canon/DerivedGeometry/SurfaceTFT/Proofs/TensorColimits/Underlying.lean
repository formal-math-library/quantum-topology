import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.InfinityCat.PrR.Proofs.LimitsAndColimits
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Presentable quasicategories as the underlying quasicategory of their operad

The one-member families identify `PrL` with the fibre of `PrLTensor` over one point, which
therefore has small colimits (Lurie, *Higher algebra*, Proposition 4.8.1.15; *Higher topos
theory*, Theorem 5.5.3.18).

## Main definitions

* `FieldTheoryResults.SurfaceTFT.Unary.toUnderlying`: the map from `PrL`.

## Main results

* `FieldTheoryResults.SurfaceTFT.Unary.isIso_toUnderlying`
* `FieldTheoryResults.SurfaceTFT.Unary.hasColimitsOfShape_underlying`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite InfinityCat InfinityCat.PresentableFamily
open SSet hiding fullSubcomplex core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace FieldTheoryResults.SurfaceTFT.Unary

variable {X Y : PresentableObj.{w, u}}

/-- The index of an operation with one input and one output. -/
abbrev unaryIndex : Fin 1 → Option (Fin 1) := fun _ => some 0

variable (X) in
/-- The inputs of such an operation. -/
abbrev Input (k : Fin 1) : SSet.{u} :=
  piSSet fun _ : {i : Fin 1 // unaryIndex i = some k} => X.carrier

variable (X) in
/-- The single input of such an operation. -/
def inputProj (k : Fin 1) : Input X k ⟶ X.carrier :=
  piSSetProj (X := fun _ : {i : Fin 1 // unaryIndex i = some k} => X.carrier)
    ⟨(0 : Fin 1), congrArg some (Subsingleton.elim _ _)⟩

variable (X) in
/-- The single input is the whole input. -/
theorem isIso_inputProj (k : Fin 1) : IsIso (inputProj X k) :=
  ⟨piSSetLift (X := fun _ : {i : Fin 1 // unaryIndex i = some k} => X.carrier) fun _ => 𝟙 _,
    piSSet_hom_ext fun i => by
      obtain rfl : i = ⟨(0 : Fin 1), congrArg some (Subsingleton.elim _ _)⟩ :=
        Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
      rfl, piSSetLift_proj _ _⟩

/-- Precomposition with the projection of the input preserves colimits separately exactly when
the map preserves colimits. -/
theorem preservesColimitsSeparately_inputProj_comp (k : Fin 1) (f : X.carrier ⟶ Y.carrier) :
    PreservesColimitsSeparately.{w} (inputProj X k ≫ f) ↔ PreservesSmallColimits.{w} f := by
  let i₀ : {i : Fin 1 // unaryIndex i = some k} :=
      ⟨(0 : Fin 1), congrArg some (Subsingleton.elim _ _)⟩
  have hsub : ∀ i : {i : Fin 1 // unaryIndex i = some k}, i = i₀ :=
    fun i => Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨fun h => ?_, fun h i x => ?_⟩
  · have h' := h i₀ fun i hi => (hi (hsub i)).elim
    refine cast (congrArg PreservesSmallColimits.{w} ?_) h'
    rw [← Category.assoc]
    exact (congrArg (· ≫ f) (piSSetInsert_proj_self _ _)).trans (Category.id_comp f)
  · obtain rfl := hsub i
    refine cast (congrArg PreservesSmallColimits.{w} ?_) h
    rw [← Category.assoc]
    exact ((congrArg (· ≫ f) (piSSetInsert_proj_self _ _)).trans (Category.id_comp f)).symm

/-- A simplex of a mapping space, as operations with one input. -/
def toOperation (k : Fin 1) : (PresentableObj.mappingSpace X Y : SSet.{u}) ⟶
    sHom (Input X k) Y.carrier :=
  (PresentableObj.mappingSpace X Y).ι ≫ (MonoidalClosed.pre (inputProj X k)).app Y.carrier

/-- A vertex of such operations from a cocontinuous map is multilinear. -/
theorem mem_multilinearMaps_pre (k : Fin 1) (w : ((ihom X.carrier).obj Y.carrier) _⦋0⦌)
    (h : PreservesSmallColimits.{w} ((homEquiv' X.carrier Y.carrier).symm w)) :
    ((MonoidalClosed.pre (inputProj X k)).app Y.carrier).app _ w ∈
      multilinearMaps.{w} (fun _ : {i : Fin 1 // unaryIndex i = some k} => X.carrier)
          Y.carrier := by
  have e : (homEquiv' X.carrier Y.carrier).symm w = homOfVertex w :=
    (homEquiv' _ _).symm_apply_eq.2 (SSet.diagramVertex_homOfVertex_eq _).symm
  have e' : homOfVertex (((MonoidalClosed.pre (inputProj X k)).app Y.carrier).app _ w) =
      inputProj X k ≫ homOfVertex w := homOfVertex_pre_app_vertex _ _
  change PreservesColimitsSeparately.{w} (homOfVertex _)
  exact e'.symm ▸ (preservesColimitsSeparately_inputProj_comp k _).2 (e ▸ h)

/-- The operations with one input of cocontinuous maps are multilinear. -/
theorem range_toOperation (k : Fin 1) :
    Subcomplex.range (toOperation (X := X) (Y := Y) k) ≤
      fullSubcomplex _ (multilinearMaps.{w}
        (fun _ : {i : Fin 1 // unaryIndex i = some k} => X.carrier) Y.carrier) := by
  rintro d _ ⟨s, rfl⟩ v
  have n := NatTrans.naturality_apply ((MonoidalClosed.pre (inputProj X k)).app Y.carrier) v.op s.1
  exact cast (congrArg (fun r => r ∈ multilinearMaps.{w}
    (fun _ : {i : Fin 1 // unaryIndex i = some k} => X.carrier) Y.carrier) n)
    (mem_multilinearMaps_pre k _ (s.2.2 v))

/-- A simplex of a mapping space, as a multilinear operation. -/
def toMultilinear (k : Fin 1) : (PresentableObj.mappingSpace X Y : SSet.{u}) ⟶
    (fullSubcomplex ((ihom (Input X k)).obj Y.carrier) (multilinearMaps.{w}
      (fun _ : {i : Fin 1 // unaryIndex i = some k} => X.carrier) Y.carrier) : SSet.{u}) :=
  Subcomplex.lift (toOperation k) (range_toOperation k)

/-- These operations have invertible edges. -/
theorem range_toMultilinear (k : Fin 1) :
    Subcomplex.range (toMultilinear (X := X) (Y := Y) k) ≤ core _ := by
  rintro d _ ⟨s, rfl⟩ e
  refine isInvertibleEdge_fullSubcomplex _ ?_
  exact isInvertibleEdge_of_edge_eq
    (NatTrans.naturality_apply ((MonoidalClosed.pre (inputProj X k)).app Y.carrier) e.op s.1)
    ((s.2.1 e).map ((MonoidalClosed.pre (inputProj X k)).app Y.carrier))

/-- A mapping space, as operations between one-member families. -/
def toOverSpace : (PresentableObj.mappingSpace X Y : SSet.{u}) ⟶
    overSpace (single X) (single Y) unaryIndex :=
  piSSetLift (X := fun k => (core (operations (single X) (single Y) unaryIndex k : SSet.{u}) :
    SSet.{u})) fun k => Subcomplex.lift (toMultilinear k) (range_toMultilinear k)

variable (X Y) in
/-- A mapping space of presentable quasicategories, among the mapping objects of families. -/
def homMap : (PresentableObj.mappingSpace X Y : SSet.{u}) ⟶ sHom (single X) (single Y) :=
  toOverSpace ≫ overSpaceIncl (X := single X) (Y := single Y) unaryIndex

/-- The values of these simplices. -/
theorem evalSimplex_homMap {d : SimplexCategoryᵒᵖ}
    (s : (PresentableObj.mappingSpace X Y : SSet.{u}).obj d) (k : Fin 1)
    (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : (Input X k).obj c) :
    CatFamily.evalSimplex (((homMap X Y).app d s).1.2 k).1 c f x =
      CatFamily.evalSimplex s.1 c f (x ⟨(0 : Fin 1), congrArg some (Subsingleton.elim _ _)⟩) :=
  CatFamily.evalSimplex_pre (inputProj X k) s.1 c f x

/-- The one-member families, as a simplicial functor. -/
def functor : EnrichedFunctor SSet.{u} PresentableObj.{w, u}
    PresentableFamily.subcategory.{w, u}.Obj where
  obj X := single X
  map X Y := homMap X Y
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext (CatFamily.mapObj_ext (funext fun i => congrArg some
      (Subsingleton.elim (α := Fin 1) _ _)) fun k c f x => ?_)
    refine (evalSimplex_homMap _ k c f _).trans ?_
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  map_comp X Y Z := by
    ext d ⟨a, b⟩
    refine Subtype.ext (CatFamily.mapObj_ext (funext fun i => rfl) fun k c f x => ?_)
    refine (evalSimplex_homMap _ k c f _).trans ?_
    refine Eq.trans ?_ (evalSimplex_sComp (Z := single Z) ((homMap X Y).app d a)
      ((homMap Y Z).app d b) k c f x).symm
    refine Eq.trans ?_ (evalSimplex_homMap b k c f _).symm
    refine congrArg (CatFamily.evalSimplex b.1 c f) ?_
    exact (evalSimplex_homMap a _ c f _).symm

/-- The simplicial functor is bijective on mapping objects over the one index map. -/
theorem exists_homMap_eq {d : SimplexCategoryᵒᵖ} (v : (sHom (single X) (single Y)).obj d)
    (hv : v.1.1 = unaryIndex) : ∃ s, (homMap X Y).app d s = v := by
  obtain ⟨t, rfl⟩ := exists_overSpaceIncl_app_eq (X := single X) (Y := single Y) v hv
  have := isIso_inputProj X (0 : Fin 1)
  let π := inputProj X (0 : Fin 1)
  let ψ := (MonoidalClosed.pre (inv π)).app Y.carrier
  let s₀ := ψ.app d (t (0 : Fin 1)).1.1
  have h₁ : ∀ e : ⦋1⦌ ⟶ d.unop,
      IsInvertibleEdge (Edge.mk' ((sHom X.carrier Y.carrier).map e.op s₀)) :=
    fun e => isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply ψ e.op (t (0 : Fin 1)).1.1)
      ((((t (0 : Fin 1)).2 e).map (fullSubcomplex _ _).ι).map ψ)
  have h₂ : s₀ ∈ (fullSubcomplex (sHom X.carrier Y.carrier)
      {v | PreservesSmallColimits.{w} ((homEquiv' X.carrier Y.carrier).symm v)}).obj d := by
    intro v
    have n := NatTrans.naturality_apply ψ v.op (t (0 : Fin 1)).1.1
    change PreservesSmallColimits.{w} ((homEquiv' X.carrier Y.carrier).symm
      ((sHom X.carrier Y.carrier).map v.op s₀))
    have hm : PreservesColimitsSeparately.{w} (homOfVertex
      (((ihom (Input X (0 : Fin 1))).obj Y.carrier).map v.op (t (0 : Fin 1)).1.1)) :=
      (t (0 : Fin 1)).1.2 v
    have e : ∀ w : ((ihom X.carrier).obj Y.carrier) _⦋0⦌,
        (homEquiv' X.carrier Y.carrier).symm w = homOfVertex w := fun w =>
      (homEquiv' _ _).symm_apply_eq.2 (SSet.diagramVertex_homOfVertex_eq w).symm
    refine cast (congrArg PreservesSmallColimits.{w} (Eq.trans ?_ (e _).symm))
      ((preservesColimitsSeparately_inputProj_comp (0 : Fin 1) (inv π ≫ homOfVertex
        (((ihom (Input X (0 : Fin 1))).obj Y.carrier).map v.op (t (0 : Fin 1)).1.1))).1
        ((IsIso.hom_inv_id_assoc π _).symm ▸ hm))
    exact (homOfVertex_pre_app_vertex (inv π) _).symm.trans (congrArg homOfVertex n)
  refine ⟨⟨s₀, h₁, h₂⟩, Subtype.ext (CatFamily.mapObj_ext rfl fun k c f x => ?_)⟩
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (evalSimplex_homMap _ (0 : Fin 1) c f _).trans ?_
  refine (CatFamily.evalSimplex_pre (inv π) (t (0 : Fin 1)).1.1 c f _).trans ?_
  refine congrArg (CatFamily.evalSimplex (t (0 : Fin 1)).1.1 c f) ?_
  exact congrArg (fun m => m.app c x) (IsIso.hom_inv_id π)

/-- The simplicial functor is injective on mapping objects. -/
theorem homMap_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((homMap X Y).app d) := by
  intro s t h
  refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
  ext x
  have e := evalSimplex_congr (X := single X) (Y := single Y) h (0 : Fin 1) c f fun _ => x
  exact ((evalSimplex_homMap s (0 : Fin 1) c f fun _ => x).symm.trans e).trans
    (evalSimplex_homMap t (0 : Fin 1) c f fun _ => x)

/-- The map from `PrL` to the operad. -/
def toPrLTensor : InfinityCat.PrL.{w, u} ⟶ PrLTensor.{w, u} :=
  CoherentNerve.mapOfEnriched functor

/-- The image lies over one point. -/
theorem isOver_one {d : SimplexCategoryᵒᵖ} (S : InfinityCat.PrL.{w, u}.obj d) :
    IsOver 1 (toPrLTensor.app d S) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- The map from `PrL` to the underlying quasicategory of the operad. -/
def toUnderlying : InfinityCat.PrL.{w, u} ⟶ fibre PrLTensor.proj.{w, u} (NFin.pt.{u + 1} 1) :=
  Subcomplex.lift toPrLTensor (by
    rintro d _ ⟨S, rfl⟩
    exact mem_ofSimplex_of_isOver (isOver_one S))

/-- **`PrL` is the underlying quasicategory of its operad.** -/
theorem isIso_toUnderlying : IsIso toUnderlying.{w, u} := by
  have hinj : Function.Injective (fun X : PresentableObj.{w, u} =>
      (single X : PresentableFamily.subcategory.{w, u}.Obj)) :=
    fun X Y h => congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1)
  have hmap : ∀ X Y d, Function.Injective ((functor.{w, u}.map X Y).app d) :=
    fun X Y d => homMap_injective d
  have : ∀ d, IsIso (toUnderlying.{w, u}.app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun S T h => CoherentNerve.comp_injective (G := functor.{w, u}) hinj hmap
      (congrArg Subtype.val h), fun τ => ?_⟩
    have hτ := isOver_of_mem_ofSimplex τ.2
    have key : ∀ {d' : SimplexCategoryᵒᵖ} (X Y X' Y' : PresentableFamily.subcategory.{w, u}.Obj)
        (hX : X = X') (hY : Y = Y') (w : (sHom X Y).obj d'),
        (∀ i, ∃ j, w.1.1 i = some j) → ∀ i, ∃ j, (CoherentNerve.sCast hX hY w).1.1 i = some j := by
      rintro d' X Y _ _ rfl rfl w hw
      exact hw
    have hobj := fun a => eq_single_of_fst_eq_one _ (hτ.card a)
    have hval : ∀ a b d' s, ∃ r, (homMap _ _).app d'
        r = CoherentNerve.sCast (hobj a) (hobj b) ((τ.1.map ⟨a⟩ ⟨b⟩).app d' s) := fun a b d' s => by
      refine exists_homMap_eq _ (funext fun i => ?_)
      obtain ⟨j, hj⟩ := key _ _ _ _ (hobj a) (hobj b) ((τ.1.map ⟨a⟩ ⟨b⟩).app d' s)
        (fun i => ⟨_, hτ.index a b d' s i⟩) i
      exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))
    obtain ⟨T, -, hT⟩ := CoherentNerve.exists_comp_eq_with_obj
      (G := functor.{w, u}) hmap τ.1 (fun a => (τ.1.obj ⟨a⟩).2 (Fin.cast (hτ.card a).symm 0)) hobj
          (fun a b d' s => hval a b d' s)
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

/-- **The underlying quasicategory has small colimits.** -/
theorem hasColimitsOfShape_underlying {K : SSet.{w + 2}} (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K (fibre PrLTensor.proj.{w, w + 1} (NFin.pt.{w + 2} 1) : SSet.{w + 2}) := by
  have := isIso_toUnderlying.{w, w + 1}
  have := quasicategory_prL.{w, w + 1}
  obtain ⟨_, _, _, _, _, _, _, _, hcolim⟩ := exists_prL_op_equivalence_prR_proved.{w}
  intro p
  obtain ⟨⟨c⟩, -⟩ := hcolim K hK (p ≫ inv toUnderlying.{w, w + 1})
  refine ⟨coconeCylinder c.1 ≫ toUnderlying, toUnderlying.app _ (coconeApex c.1), ?_,
    (isColimitCocone_comp_iso_iff toUnderlying _ _).2 (isColimitCocone_of_sset c.2)⟩
  rw [← Category.assoc, ι₀_coconeCylinder, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end FieldTheoryResults.SurfaceTFT.Unary

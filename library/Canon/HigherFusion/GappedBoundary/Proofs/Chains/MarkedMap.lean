/-
Maps of fold Segal spaces are maps of the readings in homotopy bicategories.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PinsNaturality
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.MarkedReading
import Canon.Lemmas.HigherFusion.GappedBoundary.LiftedLoops
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingPush

/-!
# Maps of fold Segal spaces in the readings of homotopy bicategories

A map `g` of complete fold Segal spaces that carries `y` to `y'` acts on the homotopy bicategories
of cells by a pseudofunctor, hence monoidally on endomorphisms.  This monoidal functor is a map
from the reading at `y` to the reading at `y'` pulled back along `g`.

* `HigherFusion.mopEndFunctor`: a pseudofunctor on endomorphisms in the usual order.
* `HigherFusion.chainPins_pinnedMap`: chains as pinned simplices are natural in the space.
* `HigherFusion.markedMapIso`, `HigherFusion.isReadingMap_markedMap`: the map of readings.
-/

universe u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.Reading (pointFunctor)
open Functor.LaxMonoidal (μ ε)
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Functor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) (a : B)

/-- A pseudofunctor on the endomorphisms of an object, in the usual order of composition. -/
def mopEndFunctor : (EndMonoidal a)ᴹᵒᵖ ⥤ (EndMonoidal (F.obj a))ᴹᵒᵖ :=
  unmopFunctor _ ⋙ F.toPrelaxFunctor.mapFunctor a a ⋙ mopFunctor _

/-- A pseudofunctor is monoidal on endomorphisms. -/
instance mopEndFunctorMonoidal : (mopEndFunctor F a).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (F.mapId a).symm.mop
      μIso f g := (F.mapComp g.unmop f.unmop).symm.mop
      μIso_hom_natural_left η g := MonoidalOpposite.hom_ext (by
        change Bicategory.whiskerLeft (F.map g.unmop) (F.map₂ η.unmop) ≫
            (F.mapComp g.unmop _).inv =
          (F.mapComp g.unmop _).inv ≫ F.map₂ (Bicategory.whiskerLeft g.unmop η.unmop)
        simp [F.map₂_whisker_left])
      μIso_hom_natural_right f η := MonoidalOpposite.hom_ext (by
        change Bicategory.whiskerRight (F.map₂ η.unmop) (F.map f.unmop) ≫
            (F.mapComp _ f.unmop).inv =
          (F.mapComp _ f.unmop).inv ≫ F.map₂ (Bicategory.whiskerRight η.unmop f.unmop)
        simp [F.map₂_whisker_right])
      associativity f g k := MonoidalOpposite.hom_ext (by
        change Bicategory.whiskerLeft (F.map k.unmop) (F.mapComp g.unmop f.unmop).inv ≫
            (F.mapComp k.unmop (g.unmop ≫ f.unmop)).inv ≫
              F.map₂ (Bicategory.associator k.unmop g.unmop f.unmop).inv =
          (Bicategory.associator _ _ _).inv ≫
            Bicategory.whiskerRight (F.mapComp k.unmop g.unmop).inv (F.map f.unmop) ≫
            (F.mapComp (k.unmop ≫ g.unmop) f.unmop).inv
        rw [Lift.map₂_associator_inv F]
        simp)
      left_unitality f := MonoidalOpposite.hom_ext (by
        change (Bicategory.rightUnitor (F.map f.unmop)).hom =
          Bicategory.whiskerLeft (F.map f.unmop) (F.mapId a).inv ≫
          (F.mapComp f.unmop (𝟙 a)).inv ≫ F.map₂ (Bicategory.rightUnitor f.unmop).hom
        simp [F.map₂_right_unitor])
      right_unitality f := MonoidalOpposite.hom_ext (by
        change (Bicategory.leftUnitor (F.map f.unmop)).hom =
          Bicategory.whiskerRight (F.mapId a).inv (F.map f.unmop) ≫
          (F.mapComp (𝟙 a) f.unmop).inv ≫ F.map₂ (Bicategory.leftUnitor f.unmop).hom
        simp [F.map₂_left_unitor]) }

end Functor

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 2)} (g : X ⟶ X') {y : X.Obj} {y' : X'.Obj}
  (h : objMap g y = y')

/-- **Chains as pinned simplices are natural in the space.** -/
theorem chainPins_pinnedMap (a : SimplexCategory) (b : SimplexCategoryᵒᵖ) :
    (endChainsPush g h a).app ((onePlace n).op.obj b) ≫ (chainPins X' y' a).app b =
      (chainPins X y a).app b ≫ ((pinnedMap (Bridge.cellsMap 1 g)).app (op a)).app b := by
  subst h
  dsimp only [endChainsPush, chainPins, hoPullbackFunctor.map, Bridge.pinnedMap,
    hoPullbackRows.map, endChainSpace, hoPullbackFunctor, Bridge.pinned, hoPullbackRows]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ (curryMap_placeInv g _ b) ?_ ?_
  · refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (funext fun _ => (mapPoint_objMark g y).symm)
  · refine vertexPower.hom_ext fun v => ?_
    refine (congrArg (fun t => t.app ((onePlace n).op.obj b) ≫ (placeInv X' (op ⦋0⦌)).app b)
      (Pi.lift_π (fun i => Pi.π (fun _ : Fin (a.len + 1) => X.curry.obj (op ⦋0⦌)) i ≫
        (curryMap g).app (op ⦋0⦌)) v)).trans ?_
    exact congrArg ((Pi.π (fun _ : Fin (a.len + 1) => X.curry.obj (op ⦋0⦌)) v).app
      ((onePlace n).op.obj b) ≫ ·) (curryMap_placeInv g _ b)

variable (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X')

/-- The map of the homotopy bicategories of cells. -/
abbrev markedMap : MarkMap (isMarked_cells hX) (isMarked_cells hX') :=
  pinnedMarkMap (Bridge.cellsMap 1 g) (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (fun a => hX'.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega) b)

include h in
/-- The image of a mark of `y` is a mark of `y'`. -/
theorem markedMap_mark {m : MarkedBicat (isMarked_cells hX)} (hm : m.mark = objMark X y) :
    ((markedMap g hX hX').obj m).mark = objMark X' y' :=
  (congrArg (mapPoint (Bridge.cellsMap 1 g)) hm).trans
    ((mapPoint_objMark g y).trans (congrArg (objMark X') h))

/-- The simplices of chains are natural in the space. -/
theorem chainPoints_pinnedMap (a : ℕ) :
    pushChain g h ⦋a⦌ ⋙ chainPoints hX' y' a =
      chainPoints hX y a ⋙ HoPoint.map ((pinnedMap (Bridge.cellsMap 1 g)).app (op ⦋a⦌)) := by
  have hn : pushChain g h ⦋a⦌ ⋙ zeroFunctor (isCompleteNFoldSegal_endChainSpace hX' y' a) =
      zeroFunctor (isCompleteNFoldSegal_endChainSpace hX y a) ⋙
        HoPoint.map (levelsMap (endChainsPush g h ⦋a⦌)) :=
    BraidedDualizability.toPoints_naturality (isCompleteNFoldSegal_endChainSpace hX y a)
      (isCompleteNFoldSegal_endChainSpace hX' y' a) (endChainsPush g h ⦋a⦌)
  have hc : levelsMap (endChainsPush g h ⦋a⦌) ≫ chainPins X' y' ⦋a⦌ =
      chainPins X y ⦋a⦌ ≫ (pinnedMap (Bridge.cellsMap 1 g)).app (op ⦋a⦌) :=
    NatTrans.ext (funext fun c => chainPins_pinnedMap g h ⦋a⦌ c)
  rw [chainPoints, chainPoints, ← Functor.assoc, hn, Functor.assoc, ← HoPoint.map_comp, hc,
    HoPoint.map_comp]
  rfl

section Images

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {k : IsMarked σ}
  {k' : IsMarked σ'} (F : MarkMap k k') {a b : MarkedBicat k} {N : ℕ} {ω : levelPoint W N}
  {i j : Fin (N + 1)} {f : MarkedArr k a b}

/-- An edge of an image simplex, named by an edge. -/
theorem edgeOf_mapPoint (e : edgeOf W ω i j = f.edge) :
    edgeOf W' (mapPoint F.space ω) i j = (F.arr f).edge :=
  (IsPinned.mapPoint_edgeOf F.space ω i j).symm.trans (congrArg (mapPoint F.space) e)

/-- The image of an identity of names is one. -/
theorem toArr_eqToHom (e : edgeOf W ω i j = f.edge) :
    F.toArr (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (edgeOf_mapPoint F e)) := by
  have key : ∀ {x y : levelPoint W 1} {x' y' : levelPoint W' 1} (hx : mapPoint F.space x = x')
      (hy : mapPoint F.space y = y') (e : x = y),
      k.isPinned.mapCell k'.isPinned F.space hx hy (eqToHom (congrArg HoPoint.mk e)) =
        eqToHom (congrArg HoPoint.mk (hx.symm.trans ((congrArg _ e).trans hy))) := by
    intro x y x' y' hx hy e
    subst e hx hy
    exact k.isPinned.mapCell_id k'.isPinned F.space
  exact key _ _ e

/-- The image of a comparison at a triangle is the comparison at the image triangle. -/
theorem map_comparison_transport {c : MarkedBicat k} {i j l : Fin (N + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) {f : a ⟶ b} {g : b ⟶ c} {r : a ⟶ c} (q₁ : edgeOf W ω i j = f.edge)
    (q₂ : edgeOf W ω j l = g.edge) (q₃ : edgeOf W ω i l = r.edge)
    (τ : CategoryStruct.comp f g ⟶ r)
    (hτ : bracket (h := k) hij hjl (eqToHom (congrArg HoPoint.mk q₁))
        (eqToHom (congrArg HoPoint.mk q₂)) ≫ τ =
      eqToHom (congrArg (HoPoint.mk (hZ := k.isPinned.segal 1)) q₃))
    {ω' : levelPoint W' N} (hω : mapPoint F.space ω = ω') {f' : F.obj a ⟶ F.obj b}
    {g' : F.obj b ⟶ F.obj c} {r' : F.obj a ⟶ F.obj c} (r₁ : edgeOf W' ω' i j = f'.edge)
    (r₂ : edgeOf W' ω' j l = g'.edge) (r₃ : edgeOf W' ω' i l = r'.edge)
    (τ' : CategoryStruct.comp f' g' ⟶ r')
    (hτ' : bracket (h := k') hij hjl (eqToHom (congrArg HoPoint.mk r₁))
        (eqToHom (congrArg HoPoint.mk r₂)) ≫ τ' =
      eqToHom (congrArg (HoPoint.mk (hZ := k'.isPinned.segal 1)) r₃))
    (ef : F.mapHom f = f') (eg : F.mapHom g = g') (er : r' = F.mapHom r) :
    (F.mapCompIso f g).inv ≫ F.mapHom₂ τ =
      (Bicategory.whiskerRight (eqToHom ef) (F.mapHom g) ≫
        Bicategory.whiskerLeft f' (eqToHom eg)) ≫ τ' ≫ eqToHom er := by
  subst hω
  have k₁ := edgeOf_mapPoint F q₁
  have k₂ := edgeOf_mapPoint F q₂
  have hB := F.toArr_bracket hij hjl (eqToHom (congrArg HoPoint.mk q₁))
    (eqToHom (congrArg HoPoint.mk q₂))
  rw [toArr_eqToHom F q₁, toArr_eqToHom F q₂] at hB
  have hl := congrArg F.toArr hτ
  rw [F.toArr_comp, toArr_eqToHom F q₃] at hl
  let B := bracket (h := k') hij hjl (eqToHom (congrArg HoPoint.mk k₁))
    (eqToHom (congrArg HoPoint.mk k₂))
  have : IsIso B := isIso_bracket _ _
  refine (cancel_epi B).1 (Eq.trans ?_ (bracket_transport hij hjl hij hjl rfl ef eg er k₁ k₂
    (edgeOf_mapPoint F q₃) r₁ r₂ r₃ τ' hτ').symm)
  change B ≫ inv (F.compCell f g) ≫ F.cell τ = _
  refine Eq.trans (congrArg (· ≫ _) hB.symm) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  rw [IsIso.hom_inv_id_assoc]
  exact hl

/-- The image of a comparison at a vertex is the comparison at the image vertex. -/
theorem map_unit_transport {f : a ⟶ a} (q : edgeOf W ω i i = f.edge) (hi : markAt σ ω i = a.mark)
    (u : 𝟙 a ⟶ f)
    (hu : unitCell (h := k) ω i hi ≫ u =
      eqToHom (congrArg (HoPoint.mk (hZ := k.isPinned.segal 1)) q))
    {ω' : levelPoint W' N} (hω : mapPoint F.space ω = ω') {f' : F.obj a ⟶ F.obj a}
    (r : edgeOf W' ω' i i = f'.edge) (hi' : markAt σ' ω' i = (F.obj a).mark)
    (u' : 𝟙 (F.obj a) ⟶ f')
    (hu' : unitCell (h := k') ω' i hi' ≫ u' =
      eqToHom (congrArg (HoPoint.mk (hZ := k'.isPinned.segal 1)) r))
    (e : F.mapHom f = f') :
    inv (F.idCell a) ≫ F.cell u = u' ≫ eqToHom e.symm := by
  subst hω e
  have k₁ := edgeOf_mapPoint F q
  have h₁ := F.toArr_unitCell (h := k) hi
  have hl := congrArg F.toArr hu
  rw [F.toArr_comp, toArr_eqToHom F q] at hl
  rw [eqToHom_refl, Category.comp_id]
  refine (cancel_epi (unitCell (h := k') (mapPoint F.space ω) i hi')).1 (Eq.trans ?_ hu'.symm)
  change unitCell (h := k') (mapPoint F.space ω) i (F.markAt_mapPoint hi) ≫ _ = _
  rw [← h₁, Category.assoc, IsIso.hom_inv_id_assoc]
  exact hl

end Images

variable (m : MarkedBicat (isMarked_cells hX)) (hm : m.mark = objMark X y)

/-- Arrows as endomorphisms are natural in the space, on points. -/
theorem endArr_pointFunctor_map :
    (endArr hX y m hm ⋙ (markedMap g hX hX').homFunctor m m) ⋙ pointFunctor _ _ =
      (pushArrow g h ⋙ endArr hX' y' _ (markedMap_mark g h hX hX' hm)) ⋙ pointFunctor _ _ := by
  have hn : pushArrow g h ⋙ zeroFunctor (isCompleteNFoldSegal_homSpace hX' y' y') =
      zeroFunctor (isCompleteNFoldSegal_homSpace hX y y) ⋙
        HoPoint.map (levelsMap (homSpaceMapOfEq g h h)) :=
    BraidedDualizability.toPoints_naturality (isCompleteNFoldSegal_homSpace hX y y)
      (isCompleteNFoldSegal_homSpace hX' y' y') (homSpaceMapOfEq g h h)
  have hc : levelsMap (homSpaceMapOfEq g h h) ≫ pairPins X' y' y' =
      pairPins X y y ≫ (pinnedMap (Bridge.cellsMap 1 g)).app (op ⦋1⦌) :=
    NatTrans.ext (funext fun c => homSpaceMapOfEq_comp_pairPins g h h c)
  change zeroFunctor (isCompleteNFoldSegal_homSpace hX y y) ⋙ HoPoint.map (pairPins X y y) ⋙
      HoPoint.map ((pinnedMap (Bridge.cellsMap 1 g)).app (op ⦋1⦌)) =
    pushArrow g h ⋙ zeroFunctor (isCompleteNFoldSegal_homSpace hX' y' y') ⋙
      HoPoint.map (pairPins X' y' y')
  rw [← Functor.assoc (pushArrow g h), hn, Functor.assoc, ← HoPoint.map_comp, ← HoPoint.map_comp,
    hc]

/-- The image of an arrow as an endomorphism is the endomorphism of its image. -/
theorem homFunctor_endArr_obj (p : hoCat (X.homSpace y y)) :
    ((markedMap g hX hX').homFunctor m m).obj ((endArr hX y m hm).obj p) =
      (endArr hX' y' _ (markedMap_mark g h hX hX' hm)).obj ((pushArrow g h).obj p) :=
  MarkedArr.ext' (congrArg HoPoint.point
    (Functor.congr_obj (endArr_pointFunctor_map g h hX hX' m hm) p))

/-- The reading at `y'` pulled back along `g`. -/
abbrev markedPull : EndReading X y (EndMonoidal ((markedMap g hX hX').obj m))ᴹᵒᵖ :=
  (markedReading hX' y' _ (markedMap_mark g h hX hX' hm)).pull g h

/-- A commuting square with identities of names, in the opposite monoidal category. -/
theorem mop_natural {D : Type*} [Category D] {a b a' b' : D} {φ : a ⟶ b} {ψ : a' ⟶ b'}
    (ea : a = a') (eb : b = b') (h : φ ≫ eqToHom eb = eqToHom ea ≫ ψ) :
    φ.mop ≫ eqToHom (congrArg MonoidalOpposite.mop eb) =
      eqToHom (congrArg MonoidalOpposite.mop ea) ≫ ψ.mop := by
  subst ea eb
  simp_all

/-- The map of the homotopy bicategories on endomorphisms. -/
def markedMapFunctor :
    (EndMonoidal m)ᴹᵒᵖ ⥤ (EndMonoidal ((markedMap g hX hX').obj m))ᴹᵒᵖ :=
  mopEndFunctor (markedMap g hX hX').pseudofunctor m

instance : (markedMapFunctor g hX hX' m).Monoidal :=
  mopEndFunctorMonoidal (markedMap g hX hX').pseudofunctor m

/-- The comparison of the image of the reading at `y` with the pulled-back reading. -/
def markedMapIso :
    (markedReading hX y m hm).realize ⋙ markedMapFunctor g hX hX' m ≅
      (markedPull g h hX hX' m hm).realize :=
  NatIso.ofComponents
    (fun p => eqToIso (congrArg MonoidalOpposite.mop (homFunctor_endArr_obj g h hX hX' m hm p)))
    fun {p q} f => by
    refine mop_natural (homFunctor_endArr_obj g h hX hX' m hm p)
      (homFunctor_endArr_obj g h hX hX' m hm q) (φ := ((markedMap g hX hX').homFunctor m m).map
        ((endArr hX y m hm).map f))
      (ψ := (endArr hX' y' _ (markedMap_mark g h hX hX' hm)).map ((pushArrow g h).map f)) ?_
    apply (pointFunctor _ _).map_injective
    change (pointFunctor _ _).map (((markedMap g hX hX').homFunctor m m).map
        ((endArr hX y m hm).map f) ≫
          eqToHom (homFunctor_endArr_obj g h hX hX' m hm q)) =
      (pointFunctor _ _).map (eqToHom (homFunctor_endArr_obj g h hX hX' m hm p) ≫
        (endArr hX' y' _ (markedMap_mark g h hX hX' hm)).map ((pushArrow g h).map f))
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have e := Functor.congr_hom (endArr_pointFunctor_map g h hX hX' m hm) f
    simp only [Functor.comp_map] at e
    rw [e]
    simp

/-- Transported comparisons agree. -/
theorem tensor_transport {D : Type*} [Category D] [MonoidalCategory D] {A A₁ A₂ B B₁ B₂ C C₁ : D}
    {L : A ⊗ B ⟶ C} {K : A₁ ⊗ B₁ ⟶ C₁} {ea : A = A₁} {eb : B = B₁} {ec : C₁ = C}
    (key : L = (eqToHom ea ⊗ₘ eqToHom eb) ≫ K ≫ eqToHom ec) {C₂ : D} (el : C = C₂)
    (pa : A = A₂) (pb : B = B₂) (qa : A₂ = A₁) (qb : B₂ = B₁) (qc : C₁ = C₂) :
    L ≫ eqToHom el =
      (eqToHom pa ⊗ₘ eqToHom pb) ≫ (eqToHom qa ⊗ₘ eqToHom qb) ≫ K ≫ eqToHom qc := by
  subst key ea eb ec pa pb qc
  simp

/-- The endomorphism at an edge of a chain. -/
abbrev edgeEnd {a : ℕ} (T : hoCat (endChainSpace X y ⦋a⦌)) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    m ⟶ m :=
  (endArr hX y m hm).obj ((edgeArrow X y θ).obj T)

/-- The comparison at a chain of two, as a cell of the homotopy bicategory. -/
def markedTensorHom (T : hoCat (endChainSpace X y ⦋2⦌)) :
    CategoryStruct.comp (edgeEnd hX m hm T (SimplexCategory.δ (2 : Fin 3)))
        (edgeEnd hX m hm T (SimplexCategory.δ (0 : Fin 3))) ⟶
      edgeEnd hX m hm T (SimplexCategory.δ (1 : Fin 3)) :=
  ((markedTensor hX y m hm).app T).hom.unmop

/-- The cell at a chain of two is the comparison at its triangle. -/
theorem markedTensorHom_bracket (T : hoCat (endChainSpace X y ⦋2⦌)) :
    bracket (h := isMarked_cells hX) (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk
          (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (2 : Fin 3)) (by decide) rfl rfl T)))
        (eqToHom (congrArg HoPoint.mk
          (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (0 : Fin 3)) (by decide) rfl rfl T))) ≫
        markedTensorHom hX m hm T =
      eqToHom (congrArg (HoPoint.mk (hZ := (isMarked_cells hX).isPinned.segal 1))
        (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (1 : Fin 3)) (by decide) rfl rfl T)) :=
  markedTensor_bracket hX y m hm T
    (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (2 : Fin 3)) (by decide) rfl rfl T)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (0 : Fin 3)) (by decide) rfl rfl T)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (1 : Fin 3)) (by decide) rfl rfl T)

/-- The image of the cell at a chain of two is the cell at the image chain. -/
theorem map_markedTensorHom (T : hoCat (endChainSpace X y ⦋2⦌))
    (eo : ∀ θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌,
      (markedMap g hX hX').mapHom (edgeEnd hX m hm T θ) =
        edgeEnd hX' _ (markedMap_mark g h hX hX' hm) ((pushChain g h ⦋2⦌).obj T) θ) :
    ((markedMap g hX hX').mapCompIso (edgeEnd hX m hm T (SimplexCategory.δ (2 : Fin 3)))
        (edgeEnd hX m hm T (SimplexCategory.δ (0 : Fin 3)))).inv ≫
          (markedMap g hX hX').mapHom₂ (markedTensorHom hX m hm T) =
      (Bicategory.whiskerRight (eqToHom (eo _)) _ ≫ Bicategory.whiskerLeft _ (eqToHom (eo _))) ≫
        markedTensorHom hX' _ (markedMap_mark g h hX hX' hm) ((pushChain g h ⦋2⦌).obj T) ≫
          eqToHom (eo _).symm :=
  map_comparison_transport (markedMap g hX hX') (by decide) (by decide)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (2 : Fin 3)) (by decide) rfl rfl T)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (0 : Fin 3)) (by decide) rfl rfl T)
    (edgeOf_chainPoints hX y m hm (SimplexCategory.δ (1 : Fin 3)) (by decide) rfl rfl T) _
    (markedTensorHom_bracket hX m hm T)
    (ω' := ((chainPoints hX' y' 2).obj ((pushChain g h ⦋2⦌).obj T)).point)
    (congrArg HoPoint.point (Functor.congr_obj (chainPoints_pinnedMap g h hX hX' 2) T)).symm
    (edgeOf_chainPoints hX' y' _ (markedMap_mark g h hX hX' hm)
      (SimplexCategory.δ (2 : Fin 3)) (by decide) rfl rfl _)
    (edgeOf_chainPoints hX' y' _ (markedMap_mark g h hX hX' hm)
      (SimplexCategory.δ (0 : Fin 3)) (by decide) rfl rfl _)
    (edgeOf_chainPoints hX' y' _ (markedMap_mark g h hX hX' hm)
      (SimplexCategory.δ (1 : Fin 3)) (by decide) rfl rfl _) _
    (markedTensorHom_bracket hX' _ (markedMap_mark g h hX hX' hm) ((pushChain g h ⦋2⦌).obj T))
    (eo _) (eo _) (eo _).symm

/-- A transported composite, read in the usual order of composition. -/
theorem mop_transport {B : Type*} [Bicategory B] {x : B} {a a' b b' : x ⟶ x} {c c' : x ⟶ x}
    (ea : a = a') (eb : b = b') (ec : c = c') (τ : CategoryStruct.comp a' b' ⟶ c) :
    (Bicategory.whiskerRight (eqToHom ea) b ≫ Bicategory.whiskerLeft a' (eqToHom eb)) ≫
        τ ≫ eqToHom ec =
      ((eqToHom (congrArg (MonoidalOpposite.mop (C := EndMonoidal x)) eb) ⊗ₘ
          eqToHom (congrArg (MonoidalOpposite.mop (C := EndMonoidal x)) ea)) ≫
        Quiver.Hom.mop (C := EndMonoidal x) τ ≫
          eqToHom (congrArg (MonoidalOpposite.mop (C := EndMonoidal x)) ec)).unmop := by
  subst ea eb ec
  simp

/-- The comparisons of composites match, in the usual order of composition. -/
theorem markedMapFunctor_markedTensorHom (T : hoCat (endChainSpace X y ⦋2⦌))
    (eo : ∀ θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌,
      (markedMap g hX hX').mapHom (edgeEnd hX m hm T θ) =
        edgeEnd hX' _ (markedMap_mark g h hX hX' hm) ((pushChain g h ⦋2⦌).obj T) θ) :
    μ (markedMapFunctor g hX hX' m)
        (MonoidalOpposite.mop (edgeEnd hX m hm T (SimplexCategory.δ (0 : Fin 3))))
        (MonoidalOpposite.mop (edgeEnd hX m hm T (SimplexCategory.δ (2 : Fin 3)))) ≫
      (markedMapFunctor g hX hX' m).map (markedTensorHom hX m hm T).mop =
      (eqToHom (congrArg MonoidalOpposite.mop (eo (SimplexCategory.δ (0 : Fin 3)))) ⊗ₘ
          eqToHom (congrArg MonoidalOpposite.mop (eo (SimplexCategory.δ (2 : Fin 3))))) ≫
        (markedTensorHom hX' _ (markedMap_mark g h hX hX' hm)
            ((pushChain g h ⦋2⦌).obj T)).mop ≫
          eqToHom (congrArg MonoidalOpposite.mop (eo (SimplexCategory.δ (1 : Fin 3))).symm) := by
  apply MonoidalOpposite.hom_ext
  exact (map_markedTensorHom g h hX hX' m hm T eo).trans (mop_transport _ _ _ _)

/-- The comparison of the readings at an arrow. -/
theorem readingApp_markedMapIso (p : hoCat (X.homSpace y y)) :
    (readingApp (markedReading hX y m hm) (markedPull g h hX hX' m hm)
        (markedMapIso g h hX hX' m hm) p).hom =
      eqToHom (congrArg MonoidalOpposite.mop (homFunctor_endArr_obj g h hX hX' m hm p)) :=
  rfl

/-- The comparison of the reading at a chain of two. -/
theorem tensorCell_markedReading (T : hoCat (endChainSpace X y ⦋2⦌)) :
    ((markedReading hX y m hm).tensorCell T).hom =
      Quiver.Hom.mop (C := EndMonoidal m) (markedTensorHom hX m hm T) :=
  rfl

/-- The comparison of the pulled-back reading at a chain of two. -/
theorem tensorCell_markedPull (T : hoCat (endChainSpace X y ⦋2⦌)) :
    ((markedPull g h hX hX' m hm).tensorCell T).hom =
      (EndReading.pullTensorApp g h
        (markedReading hX' y' _ (markedMap_mark g h hX hX' hm)) T).hom :=
  rfl

/-- The cell at a chain of length zero is the comparison at its vertex. -/
theorem unitCell_markedUnitApp (T : hoCat (endChainSpace X y ⦋0⦌)) :
    CobordismLow.DimensionTwo.DualPart.unitCell (h := isMarked_cells hX)
        ((chainPoints hX y 0).obj T).point 0 (markAt_chain hX y m hm T 0) ≫
        (markedUnitApp hX y m hm T).hom =
      eqToHom (congrArg (HoPoint.mk (hZ := (isMarked_cells hX).isPinned.segal 1))
        (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1)) le_rfl rfl rfl T)) :=
  IsIso.hom_inv_id_assoc _ _

/-- The image of the cell at a chain of length zero is the cell at the image chain. -/
theorem map_markedUnitApp (T : hoCat (endChainSpace X y ⦋0⦌))
    (e : (markedMap g hX hX').mapHom (edgeEnd hX m hm T (SimplexCategory.σ (0 : Fin 1))) =
      edgeEnd hX' _ (markedMap_mark g h hX hX' hm) ((pushChain g h ⦋0⦌).obj T)
        (SimplexCategory.σ (0 : Fin 1))) :
    (((markedMap g hX hX').pseudofunctor.mapId m).inv ≫
        (markedMap g hX hX').mapHom₂ (markedUnitApp hX y m hm T).hom :
      𝟙 ((markedMap g hX hX').obj m) ⟶
        (markedMap g hX hX').mapHom (edgeEnd hX m hm T (SimplexCategory.σ (0 : Fin 1)))) =
      (markedUnitApp hX' y' _ (markedMap_mark g h hX hX' hm) ((pushChain g h ⦋0⦌).obj T)).hom ≫
        eqToHom e.symm :=
  map_unit_transport (markedMap g hX hX') (i := (0 : Fin 1))
    (edgeOf_chainPoints hX y m hm (SimplexCategory.σ (0 : Fin 1)) le_rfl rfl rfl T)
    (markAt_chain hX y m hm T 0) _ (unitCell_markedUnitApp hX m hm T)
    (ω' := ((chainPoints hX' y' 0).obj ((pushChain g h ⦋0⦌).obj T)).point)
    (congrArg HoPoint.point (Functor.congr_obj (chainPoints_pinnedMap g h hX hX' 0) T)).symm
    (edgeOf_chainPoints hX' y' _ (markedMap_mark g h hX hX' hm)
      (SimplexCategory.σ (0 : Fin 1)) le_rfl rfl rfl _)
    (markAt_chain hX' y' _ (markedMap_mark g h hX hX' hm) _ 0) _
    (unitCell_markedUnitApp hX' _ (markedMap_mark g h hX hX' hm) _) e

/-- A composite with an identity of names, in the usual order of composition. -/
theorem mop_comp_transport {D : Type*} [Category D] {a b c : D} (φ : a ⟶ b) (e : b = c) :
    (φ ≫ eqToHom e).mop = φ.mop ≫ eqToHom (congrArg MonoidalOpposite.mop e) := by
  subst e
  simp

/-- The comparisons of units match, in the usual order of composition. -/
theorem markedMapFunctor_markedUnitApp (T : hoCat (endChainSpace X y ⦋0⦌))
    (e : (markedMap g hX hX').mapHom (edgeEnd hX m hm T (SimplexCategory.σ (0 : Fin 1))) =
      edgeEnd hX' _ (markedMap_mark g h hX hX' hm) ((pushChain g h ⦋0⦌).obj T)
        (SimplexCategory.σ (0 : Fin 1))) :
    ε (markedMapFunctor g hX hX' m) ≫
        (markedMapFunctor g hX hX' m).map
          (Quiver.Hom.mop (C := EndMonoidal m) (markedUnitApp hX y m hm T).hom) =
      Quiver.Hom.mop (C := EndMonoidal _)
          (markedUnitApp hX' y' _ (markedMap_mark g h hX hX' hm)
            ((pushChain g h ⦋0⦌).obj T)).hom ≫
        eqToHom (congrArg MonoidalOpposite.mop e.symm) :=
  (congrArg Quiver.Hom.mop (map_markedUnitApp g h hX hX' m hm T e)).trans
    (mop_comp_transport _ _)

/-- The comparison of the reading at a chain of length zero. -/
theorem unitCell_markedReading (T : hoCat (endChainSpace X y ⦋0⦌)) :
    ((markedReading hX y m hm).unitCell T).hom =
      Quiver.Hom.mop (C := EndMonoidal m) (markedUnitApp hX y m hm T).hom :=
  rfl

/-- The comparison of the pulled-back reading at a chain of length zero. -/
theorem unitCell_markedPull (T : hoCat (endChainSpace X y ⦋0⦌)) :
    ((markedPull g h hX hX' m hm).unitCell T).hom =
      (EndReading.pullUnitApp g h (markedReading hX' y' _ (markedMap_mark g h hX hX' hm)) T).hom :=
  rfl

/-- **A map of fold Segal spaces is a map of the readings in homotopy bicategories.** -/
theorem isReadingMap_markedMap :
    IsReadingMap (markedReading hX y m hm) (markedPull g h hX hX' m hm)
      (markedMapFunctor g hX hX' m) (markedMapIso g h hX hX' m hm) where
  tensor T := by
    have eo := fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ =>
      (homFunctor_endArr_obj g h hX hX' m hm ((edgeArrow X y θ).obj T)).trans
        (congrArg (endArr hX' y' _ (markedMap_mark g h hX hX' hm)).obj
          (edgeArrow_obj_push g h θ T).symm)
    rw [readingApp_markedMapIso, readingApp_markedMapIso, readingApp_markedMapIso,
      tensorCell_markedReading, tensorCell_markedPull, EndReading.pullTensorApp, Iso.trans_hom,
      Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom,
      tensorCell_markedReading]
    exact (Category.assoc _ _ _).symm.trans
      (tensor_transport (markedMapFunctor_markedTensorHom g h hX hX' m hm T eo) _ _ _ _ _ _)
  unit T := by
    have e := (homFunctor_endArr_obj g h hX hX' m hm
        ((edgeArrow X y (SimplexCategory.σ (0 : Fin 1))).obj T)).trans
      (congrArg (endArr hX' y' _ (markedMap_mark g h hX hX' hm)).obj
        (edgeArrow_obj_push g h (SimplexCategory.σ (0 : Fin 1)) T).symm)
    rw [readingApp_markedMapIso, unitCell_markedReading, unitCell_markedPull,
      EndReading.pullUnitApp, Iso.trans_hom, eqToIso.hom, unitCell_markedReading]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (markedMapFunctor_markedUnitApp g h hX hX' m hm T e))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

end HigherFusion

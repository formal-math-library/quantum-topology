import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ArrowClass
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPairings

/-!
# The 1-morphisms of the model read in the truncation

An edge of the cells of the model of a symmetric monoidal complete target, with a zero index in
the second direction, is an edge of the levels of the model of the truncation.  So an object of
the homotopy bicategory of the cells over some labels is an object of the homotopy category of
those levels, and a 1-morphism is a morphism there, which only depends on its isomorphism class,
respects composition and commutes with the maps of labels.

## Main definitions

* `CobordismLow.Slices.objectReading`, `CobordismLow.Slices.edgeReading`

## Main results

* `CobordismLow.Slices.edgeReading_congr`, `edgeReading_comp`, `isIso_edgeReading`
* `CobordismLow.Slices.edgeReading_valueArr`: an edge gives its class.
* `CobordismLow.Slices.map_edgeReading`: naturality in the labels.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismLow.Slices

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The cells of the model over some labels. -/
abbrev modelCells (m : SegalGamma) : SimplicialObject (SimplicialObject SSet.{0}) :=
  NUpleSimplicialSpace.cells 1 ((Functor.curry.obj (Local.model C)).obj m)

/-- The levels of the model of the truncation. -/
abbrev readLevels : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  DimensionOne.levelsOf (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1))

/-- A simplex with a zero index appended, as an index of the cells. -/
def columnIndex (a : SimplexCategory) :
    (appendZeroFunctor 1 1).obj ((consFunctor 0).obj (a, zeroIndex 0)) ⟶
      (cellIndexFunctor 1 2).obj (a, ⦋0⦌) := fun i ↦ match i with
  | ⟨0, _⟩ => 𝟙 a
  | ⟨1, _⟩ => 𝟙 ⦋0⦌

/-- The comparison of the model with that of the truncation at an index in one direction. -/
abbrev readAt (k : Local.Index 1) : (Local.model C).obj (appendLast.obj k) ⟶
    (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)).obj k :=
  (Canon.InjectiveReplacement.reindex appendLast (Functor.uncurry.obj C)).app k

/-- The comparison after maps of indices of the cells is natural. -/
theorem readAt_naturality {k k' : Local.Index 1} (g : k ⟶ k') {d d' : Local.Index 2}
    (h : d ⟶ d') (p : d ⟶ appendLast.obj k) (p' : d' ⟶ appendLast.obj k')
    (e : h ≫ p' = p ≫ appendLast.map g) :
    (Local.model C).map h ≫ (Local.model C).map p' ≫ readAt C k' =
      ((Local.model C).map p ≫ readAt C k) ≫
        (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)).map g :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ readAt C k') (((Local.model C).map_comp h p').symm.trans
      ((congrArg (Local.model C).map e).trans ((Local.model C).map_comp p _))))).trans
    ((Category.assoc _ _ _).trans ((congrArg ((Local.model C).map p ≫ ·)
      ((Canon.InjectiveReplacement.reindex appendLast (Functor.uncurry.obj C)).naturality g)).trans
        (Category.assoc _ _ _).symm))

/-- The index of the cells of a simplex, with zero appended. -/
def columnArrow (m : SegalGamma) (a : SimplexCategory) :
    ((m, op ((cellIndexFunctor 1 2).obj (a, ⦋0⦌))) : Local.Index 2) ⟶
      appendLast.obj (m, op ((consFunctor 0).obj (a, zeroIndex 0))) :=
  Prod.mkHom (𝟙 m) (columnIndex a).op

/-- The edges of the cells as edges of the levels of the truncation. -/
def levelReading (m : SegalGamma) :
    modelCells C m ⋙ (evaluation _ _).obj (op ⦋0⦌) ⟶ ((readLevels C).obj m).zeroSlice where
  app a := (Local.model C).map (columnArrow m a.unop) ≫
    readAt C (m, op ((consFunctor 0).obj (a.unop, zeroIndex 0)))
  naturality a a' ψ :=
    readAt_naturality C
      (Prod.mkHom (𝟙 m) ((consFunctor 0).map (Prod.mkHom ψ.unop (𝟙 (zeroIndex 0)))).op)
      (Prod.mkHom (𝟙 m) ((cellIndexFunctor 1 2).map (Prod.mkHom ψ.unop (𝟙 ⦋0⦌))).op)
      (columnArrow m a.unop) (columnArrow m a'.unop)
      (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ match i with
        | ⟨0, _⟩ => (Category.id_comp ψ.unop).trans (Category.comp_id ψ.unop).symm
        | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)))

/-- The readings are natural in the labels. -/
theorem levelReading_naturality {m m' : SegalGamma} (g : m ⟶ m') (a : SimplexCategoryᵒᵖ) :
    ((cellsMap 1 ((Functor.curry.obj (Local.model C)).map g)).app a).app (op ⦋0⦌) ≫
        (levelReading C m').app a =
      (levelReading C m).app a ≫ (zeroSliceMap ((readLevels C).map g)).app a := by
  exact readAt_naturality C (Prod.mkHom g (𝟙 (op ((consFunctor 0).obj (a.unop, zeroIndex 0)))))
    (Prod.mkHom g (𝟙 (op ((cellIndexFunctor 1 2).obj (a.unop, ⦋0⦌)))))
    (columnArrow m a.unop) (columnArrow m' a.unop)
    (Prod.ext ((Category.comp_id g).trans (Category.id_comp g).symm)
      (Quiver.Hom.unop_inj (funext fun i ↦ match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)))

/-- The one index of objects written with the first entry apart. -/
def fromZero : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
  fun i ↦ Fin.cases (motive := fun i ↦ ⦋0⦌ ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) i) (𝟙 _)
    (fun j ↦ j.elim0) i

/-- The object of a point of the levels at zero. -/
def readObj {X : NUpleSimplicialSpace.{0} 1} (z : (X.zeroSlice _⦋0⦌) _⦋0⦌) : X.Obj :=
  (X.map fromZero.op).app (op ⦋0⦌) z

/-- The point of the object of a point is the point. -/
theorem objZero_readObj {X : NUpleSimplicialSpace.{0} 1} (z : (X.zeroSlice _⦋0⦌) _⦋0⦌) :
    X.objZero (readObj z) = z := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) z).symm.trans ?_
  have h : fromZero.op ≫ (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op = 𝟙 _ :=
    Quiver.Hom.unop_inj (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  exact (congrArg (fun t ↦ (X.map t).app (op ⦋0⦌) z) h).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) (op ⦋0⦌)) z)

/-- The object of a point in the model of the truncation. -/
def levelObject (m : SegalGamma) (x : Bridge.levelPoint (modelCells C m) 0) :
    ((readLevels C).obj m).Obj :=
  readObj (((levelReading C m).app (op ⦋0⦌)).app (op ⦋0⦌) x)

/-- The objects of points commute with the maps of labels. -/
theorem levelObject_naturality {m m' : SegalGamma} (g : m ⟶ m')
    (x : Bridge.levelPoint (modelCells C m) 0) :
    NUpleSimplicialSpace.objMap ((readLevels C).map g) (levelObject C m x) =
      levelObject C m'
        (Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj (Local.model C)).map g)) x) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (((readLevels C).map g).naturality
    fromZero.op) (op ⦋0⦌)) _).symm.trans ?_
  exact congrArg (readObj (X := (readLevels C).obj m'))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (levelReading_naturality C g (op ⦋0⦌))
      (op ⦋0⦌)) x).symm

/-- The pinned edges of the cells as edges of the levels of the truncation. -/
def pinnedReading (m : SegalGamma) :
    pinnedColumn (modelCells C m) ⟶ ((readLevels C).obj m).zeroSlice :=
  Functor.whiskerRight (pinnedι (modelCells C m)) ((evaluation _ _).obj (op ⦋0⦌)) ≫
    levelReading C m

/-- The reading of the constant pin of a point is the point of its object. -/
theorem pinnedReading_pinPoint (m : SegalGamma) (x : Bridge.levelPoint (modelCells C m) 0) :
    ((pinnedReading C m).app (op ⦋0⦌)).app (op ⦋0⦌) (pinPoint (Y := modelCells C m) x) =
      ((readLevels C).obj m).objZero (levelObject C m x) := by
  rw [levelObject, objZero_readObj]
  exact congrArg (((levelReading C m).app (op ⦋0⦌)).app (op ⦋0⦌)) (mapPoint_pinnedι_pinPoint x)

variable {C}

/-- The levels of the model of the truncation are Segal spaces. -/
theorem isSegalSpace_readLevels (hC : IsSymmetricMonoidalComplete C) (m : SegalGamma) :
    IsSegalSpace ((readLevels C).obj m).zeroSlice :=
  ((DimensionOne.isSymmetricMonoidalComplete_model
    (isSymmetricMonoidalComplete_truncation hC)).1.1 m).isSegalSpace_zeroSlice

variable {m m' : SegalGamma} {hm : IsMarked (pinnedMark (modelCells C m))}
  {a b c : MarkedBicat hm}

/-- The object of an object of the homotopy bicategory. -/
def objectReading (a : MarkedBicat hm) : hoCat ((readLevels C).obj m) :=
  hoCat.mk (levelObject C m a.mark)

variable (hC : IsSymmetricMonoidalComplete C)

/-- The class of a 1-morphism in the levels of the truncation. -/
def readClass (f : a ⟶ b) :
    (⟨((readLevels C).obj m).objZero (levelObject C m a.mark)⟩ :
      HoPoint (isSegalSpace_readLevels hC m)) ⟶
      ⟨((readLevels C).obj m).objZero (levelObject C m b.mark)⟩ :=
  eqToHom (congrArg HoPoint.mk (pinnedReading_pinPoint C m a.mark).symm) ≫
    (HoPoint.map (pinnedReading C m)).map (pinnedClass f) ≫
      eqToHom (congrArg HoPoint.mk (pinnedReading_pinPoint C m b.mark))

/-- Its arrow is the reading of that of the pinned edge. -/
theorem arrow_readClass (f : a ⟶ b) :
    HoPoint.arrow (readClass hC f) = (HoPoint.arrow (pinnedClass f)).map (pinnedReading C m) :=
  HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _

/-- **The morphism of a 1-morphism** in the homotopy category of the truncation. -/
def edgeReading (f : a ⟶ b) : objectReading a ⟶ objectReading b :=
  DimensionOne.classHom (readClass hC f)

/-- **Isomorphic 1-morphisms have one morphism.** -/
theorem edgeReading_congr (hM : ∀ n, IsCompleteSegalSpace ((modelCells C m).obj n)) {f g : a ⟶ b}
    (i : f ≅ g) : edgeReading hC f = edgeReading hC g := by
  rw [edgeReading, edgeReading, readClass, readClass, pinnedClass_congr hM i]

/-- **Composites go to composites.** -/
theorem edgeReading_comp (hM : ∀ n, IsCompleteSegalSpace ((modelCells C m).obj n)) (f : a ⟶ b)
    (g : b ⟶ c) : edgeReading hC (f ≫ g) = edgeReading hC f ≫ edgeReading hC g := by
  have e : readClass hC (f ≫ g) = readClass hC f ≫ readClass hC g := by
    refine ((HoPoint.isComposite_arrow_iff _ _ _).1 ?_).symm
    rw [arrow_readClass, arrow_readClass, arrow_readClass, pinnedClass_comp hM]
    exact (HoPoint.isComposite_arrow (pinnedClass f) (pinnedClass g)).map (pinnedReading C m)
  rw [edgeReading, e]
  exact (DimensionOne.classHom_comp (HoPoint.isComposite_composite _ _ _)).symm

/-- Identities go to identities. -/
theorem edgeReading_id : edgeReading hC (𝟙 a) = 𝟙 (objectReading a) := by
  have e : readClass hC (𝟙 a) = 𝟙 _ := by
    refine HoPoint.arrow_injective ?_
    rw [arrow_readClass, pinnedClass_id]
    exact (HoArrow.map_id_arrow _ _).trans
      (congrArg HoArrow.id (pinnedReading_pinPoint C m a.mark))
  rw [edgeReading, e]
  exact DimensionOne.classHom_idPoint _

/-- Invertible 1-morphisms go to isomorphisms. -/
theorem isIso_edgeReading (hM : ∀ n, IsCompleteSegalSpace ((modelCells C m).obj n)) {f : a ⟶ b}
    (hf : IsInvertible f) : IsIso (edgeReading hC f) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hf
  exact ⟨edgeReading hC g,
    by rw [← edgeReading_comp hC hM, ← edgeReading_congr hC hM i, edgeReading_id],
    by rw [← edgeReading_comp hC hM, edgeReading_congr hC hM j, edgeReading_id]⟩

/-- **An edge between given points gives the class of its reading.** -/
theorem edgeReading_valueArr (hrows : ∀ n, IsSegalSpace ((modelCells C m).obj n))
    (hcols : ∀ n, IsSegalSpace (modelCells C m ⋙ (evaluation _ _).obj n))
    (e : Bridge.levelPoint (modelCells C m) 1) {x y : Bridge.levelPoint (modelCells C m) 0}
    (hx : startOf e = x) (hy : endOf e = y)
    (hs : edgeSource ((readLevels C).obj m).zeroSlice
      (((levelReading C m).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
        ((readLevels C).obj m).objZero (levelObject C m x))
    (ht : edgeTarget ((readLevels C).obj m).zeroSlice
      (((levelReading C m).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
        ((readLevels C).obj m).objZero (levelObject C m y)) :
    edgeReading hC (valueArr hrows hcols e hx hy) =
      hoCat.homOfEdge (((levelReading C m).app (op ⦋1⦌)).app (op ⦋0⦌) e) hs ht := by
  rw [← DimensionOne.classHom_mk_point]
  refine congrArg DimensionOne.classHom (HoPoint.arrow_injective (Eq.trans ?_
    (HoArrow.mk_point_eq_ofEdge _ hs ht).symm))
  refine (arrow_readClass hC _).trans ?_
  rw [arrow_pinnedClass_valueArr hrows hcols e hx hy, HoArrow.map_ofEdge]
  exact congrArg (fun w ↦ HoArrow.ofEdge (((levelReading C m).app (op ⦋1⦌)).app (op ⦋0⦌) w))
    (mapPoint_pinnedι_pinAt e)

/-- The classes of two arrows with one value, between objects with equal names. -/
theorem classHom_eq_of_arrow {X : NUpleSimplicialSpace.{0} 1} {x y x' y' : X.Obj}
    (hx : x = x') (hy : y = y')
    (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)))
    (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x') (X.objZero y')))
    (h : (⟨_, _, u⟩ : HoArrow X.zeroSlice) = ⟨_, _, v⟩) :
    DimensionOne.classHom u = eqToHom (congrArg hoCat.mk hx) ≫ DimensionOne.classHom v ≫
      eqToHom (congrArg hoCat.mk hy.symm) := by
  subst hx hy
  obtain rfl : u = v := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  simp

/-- The map of classes of arrows of a map of spaces is that of their levels. -/
theorem arrow_homSpaceMap {X Y : NUpleSimplicialSpace.{0} 1} (φ : X ⟶ Y) {x y : X.Obj}
    (c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) :
    (⟨Y.objZero (NUpleSimplicialSpace.objMap φ x), Y.objZero (NUpleSimplicialSpace.objMap φ y),
        SSet.mapπ₀ ((NUpleSimplicialSpace.homSpaceMap φ x y).app (op (zeroIndex 0))) c⟩ :
      HoArrow Y.zeroSlice) =
      HoArrow.map (zeroSliceMap φ) ⟨X.objZero x, X.objZero y, c⟩ := by
  have key : ∀ (x' y' : (Y.zeroSlice _⦋0⦌) _⦋0⦌)
      (hx : ((zeroSliceMap φ).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = x')
      (hy : ((zeroSliceMap φ).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero y) = y') hf hg,
      (⟨x', y', SSet.mapπ₀ (hoPullback.map ((zeroSliceMap φ).app (op ⦋1⦌)) (𝟙 (Δ[0] : SSet.{0}))
        (MonoidalCategory.tensorHom ((zeroSliceMap φ).app (op ⦋0⦌))
          ((zeroSliceMap φ).app (op ⦋0⦌))) hf hg :
        mapSpace X.zeroSlice (X.objZero x) (X.objZero y) ⟶ mapSpace Y.zeroSlice x' y') c⟩ :
        HoArrow Y.zeroSlice) = HoArrow.map (zeroSliceMap φ) ⟨X.objZero x, X.objZero y, c⟩ := by
    rintro _ _ rfl rfl hf hg
    rfl
  have hz : ∀ z : X.Obj, ((zeroSliceMap φ).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero z) =
      Y.objZero (NUpleSimplicialSpace.objMap φ z) := fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (φ.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) z
  exact key _ _ (hz x) (hz y) (by ext : 1 <;> simp)
    (by ext : 1 <;> simp [SSet.const_comp, hz])

/-- **The morphisms commute with the maps of labels.** -/
theorem map_edgeReading (g : m ⟶ m') {hm' : IsMarked (pinnedMark (modelCells C m'))}
    {a' b' : MarkedBicat hm'}
    (ha : Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj (Local.model C)).map g)) a.mark = a'.mark)
    (hb : Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj (Local.model C)).map g)) b.mark = b'.mark)
    (f : a ⟶ b) (f' : a' ⟶ b')
    (hf : Bridge.mapPoint (pinnedMap (cellsMap 1 ((Functor.curry.obj (Local.model C)).map g)))
      f.edge = f'.edge) :
    (hoCat.map ((readLevels C).map g)).map (edgeReading hC f) =
      eqToHom (congrArg hoCat.mk ((levelObject_naturality C g a.mark).trans
          (congrArg (levelObject C m') ha))) ≫ edgeReading hC f' ≫
        eqToHom (congrArg hoCat.mk ((levelObject_naturality C g b.mark).trans
          (congrArg (levelObject C m') hb)).symm) := by
  let Γ := cellsMap 1 ((Functor.curry.obj (Local.model C)).map g)
  have e : pinnedReading C m ≫ zeroSliceMap ((readLevels C).map g) =
      Functor.whiskerRight (pinnedMap Γ) ((evaluation _ _).obj (op ⦋0⦌)) ≫
        pinnedReading C m' := by
    refine NatTrans.ext (funext fun n ↦ ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (levelReading_naturality C g n).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (congrArg (fun t ↦ (t.app n).app (op ⦋0⦌))
          (pinnedMap_comp_pinnedι Γ)).symm).trans (Category.assoc _ _ _))))
  refine (DimensionOne.map_classHom _ _).trans (classHom_eq_of_arrow
    ((levelObject_naturality C g a.mark).trans (congrArg (levelObject C m') ha))
    ((levelObject_naturality C g b.mark).trans (congrArg (levelObject C m') hb)) _ _ ?_)
  refine (arrow_homSpaceMap _ _).trans ?_
  show HoArrow.map _ (HoPoint.arrow (readClass hC f)) = HoPoint.arrow (readClass hC f')
  rw [arrow_readClass, arrow_readClass, HoArrow.map_map, e, ← HoArrow.map_map,
    arrow_map_pinnedClass Γ ha hb f f' hf]

end CobordismLow.Slices

import Canon.CobordismGeneral.Values.Proofs.CapGood.ValueClass
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PathClass
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.EdgeReading

/-!
# 1-morphisms read in the homotopy category of the truncation

For a 2-uple simplicial space whose cells have complete rows and Segal columns, the column of
edges of the cells is the truncation, so the isomorphism classes of 1-morphisms of the homotopy
bicategory between two objects are the morphisms of the homotopy category of the truncation.

## Main definitions and results

* `CobordismProgram.Noncompact.HasCompleteCells`, `hasCompleteCells`
* `CobordismProgram.Noncompact.Reads`: a 1-morphism has a given morphism.
* `CobordismProgram.Noncompact.Reads.comp`, `Reads.eq_iff`, `Reads.isInvertible_iff`, `Reads.map`
* `CobordismProgram.Noncompact.reads_valueArr`: an edge has the class of the edge.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismGeneral.Values CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (fromZero readObj objZero_readObj arrow_homSpaceMap)
open CobordismLow.DimensionOne (classHom classHom_bijective classHom_comp classHom_idPoint
  map_classHom classHom_mk_point)

noncomputable section

namespace CobordismProgram.Noncompact

variable {X Y : NUpleSimplicialSpace.{0} 2}

/-- The cells of 1-morphisms and 2-morphisms have complete rows and Segal columns. -/
structure HasCompleteCells (X : NUpleSimplicialSpace.{0} 2) : Prop where
  row : ∀ a, IsCompleteSegalSpace ((X.cells 1).obj a)
  column : ∀ b, IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b)

/-- The values of a complete target have complete cells. -/
theorem hasCompleteCells {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (m : SegalGamma) : HasCompleteCells (C.obj m) :=
  ⟨isCompleteSegalSpace_cells_row hC m, isSegalSpace_cells_column hC m⟩

/-- The rows of complete cells are Segal spaces. -/
theorem HasCompleteCells.segalRow (H : HasCompleteCells X) (a) :
    IsSegalSpace ((X.cells 1).obj a) :=
  (H.row a).1

/-- The points of complete cells mark their pinned cells. -/
theorem HasCompleteCells.isMarked (H : HasCompleteCells X) :
    IsMarked (pinnedMark (X.cells 1)) :=
  isMarked_pinned H.segalRow H.column

/-- The homotopy bicategory of the cells. -/
abbrev HasCompleteCells.Bicat (H : HasCompleteCells X) : Type :=
  MarkedBicat H.isMarked

/-- The index of an edge of the cells as an index of the truncation. -/
def cellsIndexIso (a : SimplexCategory) :
    (cellIndexFunctor 1 2).obj (a, ⦋0⦌) ≅
      (appendZeroFunctor 1 1).obj ((consFunctor 0).obj (a, zeroIndex 0)) :=
  Pi.isoMk fun i ↦ match i with
    | ⟨0, _⟩ => Iso.refl a
    | ⟨1, _⟩ => Iso.refl ⦋0⦌

variable (X) in
/-- The column of edges of the cells is the truncation. -/
def cellsColumnIso :
    zeroColumn (X.cells 1) ≅ ((truncation 1 1).obj X).zeroSlice :=
  NatIso.ofComponents (fun a ↦ X.mapIso (cellsIndexIso a.unop).symm.op) fun f ↦ by
    refine (X.map_comp _ _).symm.trans (Eq.trans ?_ (X.map_comp _ _))
    refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    match i with
    | ⟨0, _⟩ => exact (Category.id_comp f.unop).trans (Category.comp_id f.unop).symm
    | ⟨1, _⟩ => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The truncation has a Segal space of arrows. -/
theorem HasCompleteCells.segalTrunc (H : HasCompleteCells X) :
    IsSegalSpace ((truncation 1 1).obj X).zeroSlice :=
  (H.column (op ⦋0⦌)).of_iso (cellsColumnIso X)

/-- An object of the truncation as a point of the cells. -/
def cellPoint (a : ((truncation 1 1).obj X).Obj) : levelPoint (X.cells 1) 0 :=
  ((cellsColumnIso X).inv.app (op ⦋0⦌)).app (op ⦋0⦌) (((truncation 1 1).obj X).objZero a)

/-- A point of the cells as an object of the truncation. -/
def readPoint (z : levelPoint (X.cells 1) 0) : ((truncation 1 1).obj X).Obj :=
  readObj (((cellsColumnIso X).hom.app (op ⦋0⦌)).app (op ⦋0⦌) z)

/-- The point of the object of a point is the point. -/
theorem cellPoint_readPoint (z : levelPoint (X.cells 1) 0) : cellPoint (readPoint z) = z := by
  rw [cellPoint, readPoint, objZero_readObj]
  exact congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌) z) (cellsColumnIso X).hom_inv_id

/-- The object of the point of an object is the object. -/
theorem readObj_objZero {Z : NUpleSimplicialSpace.{0} 1} (a : Z.Obj) :
    readObj (Z.objZero a) = a := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp _ _).symm (op ⦋0⦌)) a).trans ?_
  exact (congrArg (fun t ↦ (Z.map t).app (op ⦋0⦌) a)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ (𝟙 _)) :
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫ fromZero.op = 𝟙 _)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id _) (op ⦋0⦌)) a)

/-- The object of the point of an object is that object. -/
theorem readPoint_cellPoint (a : ((truncation 1 1).obj X).Obj) :
    readPoint (cellPoint a) = a := by
  rw [readPoint, cellPoint]
  refine (congrArg readObj ?_).trans (readObj_objZero a)
  exact congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌) (((truncation 1 1).obj X).objZero a))
    (cellsColumnIso X).inv_hom_id

/-- Objects with equal points are equal. -/
theorem cellPoint_injective : Function.Injective (cellPoint (X := X)) :=
  Function.LeftInverse.injective readPoint_cellPoint

/-- The two descriptions of the edges are natural. -/
theorem cellsColumnIso_naturality (φ : X ⟶ Y) :
    Functor.whiskerRight (cellsMap 1 φ) ((evaluation _ _).obj (op ⦋0⦌)) ≫ (cellsColumnIso Y).hom =
      (cellsColumnIso X).hom ≫ zeroSliceMap ((truncation 1 1).map φ) :=
  NatTrans.ext (funext fun a ↦ (φ.naturality (cellsIndexIso a.unop).symm.hom.op).symm)

/-- The identification of the edges is natural, backwards. -/
theorem zeroSliceMap_comp_cellsColumnIso_inv (φ : X ⟶ Y) :
    zeroSliceMap ((truncation 1 1).map φ) ≫ (cellsColumnIso Y).inv =
      (cellsColumnIso X).inv ≫
        Functor.whiskerRight (cellsMap 1 φ) ((evaluation _ _).obj (op ⦋0⦌)) := by
  rw [Iso.comp_inv_eq, Category.assoc, cellsColumnIso_naturality, Iso.inv_hom_id_assoc]

/-- The points of objects are natural. -/
theorem mapPoint_cellPoint (φ : X ⟶ Y) (a : ((truncation 1 1).obj X).Obj) :
    mapPoint (cellsMap 1 φ) (cellPoint a) = cellPoint (objMap ((truncation 1 1).map φ) a) := by
  have h := congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌)
    (((truncation 1 1).obj X).objZero a)) (zeroSliceMap_comp_cellsColumnIso_inv φ)
  refine h.symm.trans (congrArg (((cellsColumnIso Y).inv.app (op ⦋0⦌)).app (op ⦋0⦌)) ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (((truncation 1 1).map φ).naturality
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) a

section Classes

variable (H : HasCompleteCells X) {A B D : hoCat ((truncation 1 1).obj X)}

/-- A morphism of the homotopy category as a class of arrows. -/
def homClass (f : A ⟶ B) :
    (⟨((truncation 1 1).obj X).objZero A.as⟩ : HoPoint H.segalTrunc) ⟶
      ⟨((truncation 1 1).obj X).objZero B.as⟩ :=
  (Equiv.ofBijective _ (classHom_bijective H.segalTrunc A.as B.as)).symm f

/-- The morphism of the class of a morphism is the morphism. -/
theorem classHom_homClass (f : A ⟶ B) : classHom (homClass H f) = f :=
  (Equiv.ofBijective _ (classHom_bijective H.segalTrunc A.as B.as)).apply_symm_apply f

/-- Classes of arrows respect composition. -/
theorem homClass_comp (f : A ⟶ B) (g : B ⟶ D) :
    homClass H (f ≫ g) = homClass H f ≫ homClass H g := by
  refine (classHom_bijective H.segalTrunc A.as D.as).1 ((classHom_homClass H _).trans ?_)
  refine (congrArg₂ (· ≫ ·) (classHom_homClass H f).symm (classHom_homClass H g).symm).trans ?_
  exact classHom_comp (HoPoint.isComposite_composite _ _ _)

/-- Classes of arrows respect identities. -/
theorem homClass_id (A : hoCat ((truncation 1 1).obj X)) :
    homClass H (𝟙 A) = 𝟙 _ :=
  (classHom_bijective H.segalTrunc A.as A.as).1
    ((classHom_homClass H _).trans (classHom_idPoint A.as).symm)

/-- A morphism of the homotopy category as a class of edges of the cells. -/
def cellClass (f : A ⟶ B) :
    edgeHoPoint H.column (cellPoint A.as) ⟶ edgeHoPoint H.column (cellPoint B.as) :=
  (HoPoint.map (cellsColumnIso X).inv).map (homClass H f)

/-- The arrow of a class of edges of the cells. -/
theorem arrow_cellClass (f : A ⟶ B) :
    HoPoint.arrow (cellClass H f) =
      (HoPoint.arrow (homClass H f)).map (cellsColumnIso X).inv :=
  rfl

/-- Classes of edges respect composition. -/
theorem cellClass_comp (f : A ⟶ B) (g : B ⟶ D) :
    cellClass H (f ≫ g) = cellClass H f ≫ cellClass H g := by
  exact (congrArg (HoPoint.map (cellsColumnIso X).inv).map (homClass_comp H f g)).trans
    ((HoPoint.map (cellsColumnIso X).inv).map_comp _ _)

/-- Classes of edges respect identities. -/
theorem cellClass_id (A : hoCat ((truncation 1 1).obj X)) : cellClass H (𝟙 A) = 𝟙 _ := by
  exact (congrArg (HoPoint.map (cellsColumnIso X).inv).map (homClass_id H A)).trans
    ((HoPoint.map (cellsColumnIso X).inv).map_id _)

/-- Every class of edges between points of objects is that of exactly one morphism. -/
theorem cellClass_bijective : Function.Bijective (cellClass H (A := A) (B := B)) := by
  refine ⟨fun f g h ↦ ?_, fun u ↦ ?_⟩
  · have h' := congrArg (fun w ↦ (HoPoint.arrow w).map (cellsColumnIso X).hom) h
    simp only [arrow_cellClass, HoArrow.map_map, Iso.inv_hom_id, HoPoint.map_id_arrow_eq] at h'
    rw [← classHom_homClass H f, HoPoint.arrow_injective h', classHom_homClass]
  · have e : ∀ a, ((cellsColumnIso X).hom.app (op ⦋0⦌)).app (op ⦋0⦌) (cellPoint a) =
        ((truncation 1 1).obj X).objZero a := fun a ↦
      congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌) (((truncation 1 1).obj X).objZero a))
        (cellsColumnIso X).inv_hom_id
    obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq (hZ := H.segalTrunc)
      ((HoPoint.arrow u).map (cellsColumnIso X).hom) (p := ⟨_⟩) (q := ⟨_⟩) (e A.as) (e B.as)
    refine ⟨classHom v, HoPoint.arrow_injective ?_⟩
    have hw : homClass H (A := A) (B := B) (classHom v) = v :=
      (Equiv.ofBijective _ (classHom_bijective H.segalTrunc A.as B.as)).symm_apply_apply v
    refine (congrArg (fun w ↦ (HoPoint.arrow w).map (cellsColumnIso X).inv) hw).trans ?_
    refine (congrArg (fun w ↦ HoArrow.map (cellsColumnIso X).inv w) hv).trans ?_
    rw [HoArrow.map_map, Iso.hom_inv_id, HoPoint.map_id_arrow_eq]

/-- The 1-morphism has the morphism `f`: their classes of edges are equal, ends included. -/
def Reads {a b : H.Bicat} (F : a ⟶ b) (f : A ⟶ B) : Prop :=
  HoPoint.arrow (edgeClass H.segalRow H.column F) = HoPoint.arrow (cellClass H f)

variable {H} {a b c : H.Bicat} {F : a ⟶ b} {G : b ⟶ c} {f : A ⟶ B} {g : B ⟶ D}

/-- A 1-morphism with a morphism starts at the point of its source. -/
theorem Reads.src_eq (h : Reads H F f) : a.mark = cellPoint A.as :=
  congrArg HoArrow.src h

/-- A 1-morphism with a morphism ends at the point of its target. -/
theorem Reads.tgt_eq (h : Reads H F f) : b.mark = cellPoint B.as :=
  congrArg HoArrow.tgt h

variable (H) in
/-- Every morphism is that of a 1-morphism between the points of its ends. -/
theorem exists_reads (f : A ⟶ B) {a b : H.Bicat} (ha : a.mark = cellPoint A.as)
    (hb : b.mark = cellPoint B.as) : ∃ F : a ⟶ b, Reads H F f := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  subst ha hb
  obtain ⟨F, hF⟩ := exists_edgeClass_eq H.segalRow H.column (a := ⟨_⟩) (b := ⟨_⟩) (cellClass H f)
  exact ⟨F, congrArg HoPoint.arrow hF⟩

/-- Every 1-morphism between points of objects has a morphism between them. -/
theorem exists_morphism (F : a ⟶ b) (ha : a.mark = cellPoint A.as)
    (hb : b.mark = cellPoint B.as) : ∃ f : A ⟶ B, Reads H F f := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  subst ha hb
  obtain ⟨f, hf⟩ := (cellClass_bijective H).2 (edgeClass H.segalRow H.column F)
  exact ⟨f, congrArg HoPoint.arrow hf.symm⟩

/-- Equal morphisms are isomorphic 1-morphisms. -/
theorem Reads.eq_iff {F' : a ⟶ b} {f' : A ⟶ B} (h : Reads H F f) (h' : Reads H F' f') :
    f = f' ↔ Nonempty (F ≅ F') := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain rfl : a = cellPoint A.as := h.src_eq
  obtain rfl : b = cellPoint B.as := h.tgt_eq
  refine Iff.trans ?_ (edgeClass_eq_iff H.segalRow H.column H.row)
  rw [HoPoint.arrow_injective h, HoPoint.arrow_injective h']
  exact ((cellClass_bijective H).1.eq_iff).symm

/-- Isomorphic 1-morphisms have one morphism. -/
theorem Reads.congr {F' : a ⟶ b} (h : Reads H F f) (i : F ≅ F') : Reads H F' f :=
  (congrArg HoPoint.arrow ((edgeClass_eq_iff H.segalRow H.column H.row).2 ⟨i⟩)).symm.trans h

/-- Composites have the composite morphism. -/
theorem Reads.comp (h : Reads H F f) (h' : Reads H G g) : Reads H (F ≫ G) (f ≫ g) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain rfl : a = cellPoint A.as := h.src_eq
  obtain rfl : b = cellPoint B.as := h.tgt_eq
  obtain rfl : c = cellPoint D.as := h'.tgt_eq
  refine congrArg HoPoint.arrow ((edgeClass_comp H.segalRow H.column H.row F G).trans ?_)
  rw [HoPoint.arrow_injective h, HoPoint.arrow_injective h', cellClass_comp]

variable (H) in
/-- Identities have identities. -/
theorem reads_id {a : H.Bicat} (ha : a.mark = cellPoint A.as) : Reads H (𝟙 a) (𝟙 A) := by
  obtain ⟨a⟩ := a
  subst ha
  refine congrArg HoPoint.arrow ((edgeClass_id H.segalRow H.column H.row _).trans ?_)
  rw [cellClass_id]

/-- Invertible 1-morphisms have isomorphisms. -/
theorem Reads.isInvertible_iff (h : Reads H F f) : IsInvertible F ↔ IsIso f := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rintro ⟨G, hi, hj⟩
    obtain ⟨g, hg⟩ := exists_morphism G h.tgt_eq h.src_eq
    exact ⟨g, ((h.comp hg).eq_iff (reads_id H h.src_eq)).2 (hi.map Iso.symm),
      ((hg.comp h).eq_iff (reads_id H h.tgt_eq)).2 hj⟩
  · obtain ⟨G, hG⟩ := exists_reads H (inv f) h.tgt_eq h.src_eq
    exact ⟨G, (((h.comp hG).eq_iff (reads_id H h.src_eq)).1 (IsIso.hom_inv_id f)).map Iso.symm,
      ((hG.comp h).eq_iff (reads_id H h.tgt_eq)).1 (IsIso.inv_hom_id f)⟩

/-- The map of homotopy bicategories of a map. -/
abbrev cellsMarkMap (φ : X ⟶ Y) (HX : HasCompleteCells X) (HY : HasCompleteCells Y) :
    MarkMap HX.isMarked HY.isMarked :=
  pinnedMarkMap (cellsMap 1 φ) HX.segalRow HX.column HY.segalRow HY.column

/-- **Naturality.** The image of a 1-morphism has the image morphism. -/
theorem Reads.map (h : Reads H F f) (φ : X ⟶ Y) (HY : HasCompleteCells Y) :
    Reads HY ((cellsMarkMap φ H HY).arr F)
      ((hoCat.map ((truncation 1 1).map φ)).map f) := by
  have e : HoPoint.arrow (homClass HY ((hoCat.map ((truncation 1 1).map φ)).map f)) =
      (HoPoint.arrow (homClass H f)).map (zeroSliceMap ((truncation 1 1).map φ)) := by
    refine Eq.trans ?_ (arrow_homSpaceMap ((truncation 1 1).map φ) (homClass H f))
    refine congrArg HoPoint.arrow ((classHom_bijective HY.segalTrunc _ _).1 ?_)
    refine (classHom_homClass HY _).trans ?_
    conv_lhs => rw [← classHom_homClass H f]
    exact map_classHom _ (homClass H f)
  refine (arrow_map_edgeClass H.segalRow H.column HY.segalRow HY.column (cellsMap 1 φ)
    (a' := (cellsMarkMap φ H HY).obj a) (b' := (cellsMarkMap φ H HY).obj b)
    rfl rfl F _ rfl).symm.trans
      ?_
  rw [h, arrow_cellClass, arrow_cellClass, e, HoArrow.map_map, HoArrow.map_map,
    zeroSliceMap_comp_cellsColumnIso_inv]

/-- The ends of an edge in the truncation. -/
theorem edgeSource_hom_app (e : levelPoint (X.cells 1) 1) :
    edgeSource ((truncation 1 1).obj X).zeroSlice
        (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      ((cellsColumnIso X).hom.app (op ⦋0⦌)).app (op ⦋0⦌) (startOf e) ∧
    edgeTarget ((truncation 1 1).obj X).zeroSlice
        (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      ((cellsColumnIso X).hom.app (op ⦋0⦌)).app (op ⦋0⦌) (endOf e) :=
  ⟨(congrArg (fun k ↦ k.app (op ⦋0⦌) e) ((cellsColumnIso X).hom.naturality
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).symm.trans
        (congrArg (((cellsColumnIso X).hom.app (op ⦋0⦌)).app (op ⦋0⦌))
          (edgeSource_zeroColumn (H := X.cells 1) e).1),
    (congrArg (fun k ↦ k.app (op ⦋0⦌) e) ((cellsColumnIso X).hom.naturality
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm.trans
        (congrArg (((cellsColumnIso X).hom.app (op ⦋0⦌)).app (op ⦋0⦌))
          (edgeSource_zeroColumn (H := X.cells 1) e).2)⟩

variable (H) in
/-- **An edge has the class of the edge.** -/
theorem reads_valueArr (e : levelPoint (X.cells 1) 1) {x y : levelPoint (X.cells 1) 0}
    (hx : startOf e = x) (hy : endOf e = y)
    (hs : edgeSource ((truncation 1 1).obj X).zeroSlice
        (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      ((truncation 1 1).obj X).objZero A.as)
    (ht : edgeTarget ((truncation 1 1).obj X).zeroSlice
        (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      ((truncation 1 1).obj X).objZero B.as) :
    Reads H (valueArr H.segalRow H.column e hx hy)
      (hoCat.homOfEdge (x := A.as) (y := B.as)
        (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e) hs ht) := by
  refine (arrow_edgeClass_valueArr H.segalRow H.column e hx hy).trans ?_
  rw [arrow_cellClass]
  have hc : homClass H (A := A) (B := B) (hoCat.homOfEdge (x := A.as) (y := B.as)
      (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e) hs ht) =
      SSet.π₀.mk (mapSpace.point ((truncation 1 1).obj X).zeroSlice _ hs ht) :=
    (classHom_bijective H.segalTrunc A.as B.as).1
      ((classHom_homClass H _).trans (classHom_mk_point _ hs ht).symm)
  have hp : HoPoint.arrow (SSet.π₀.mk (mapSpace.point ((truncation 1 1).obj X).zeroSlice _ hs ht) :
      (⟨((truncation 1 1).obj X).objZero A.as⟩ : HoPoint H.segalTrunc) ⟶
        ⟨((truncation 1 1).obj X).objZero B.as⟩) =
      HoArrow.ofEdge (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e) :=
    HoArrow.mk_point_eq_ofEdge _ hs ht
  refine Eq.trans ?_ (congrArg (fun u ↦ HoArrow.map (cellsColumnIso X).inv u)
    ((congrArg HoPoint.arrow hc).trans hp)).symm
  rw [HoArrow.map_ofEdge]
  exact congrArg HoArrow.ofEdge
    (congrArg (fun k ↦ (k.app (op ⦋1⦌)).app (op ⦋0⦌) e) (cellsColumnIso X).hom_inv_id).symm

end Classes

end CobordismProgram.Noncompact

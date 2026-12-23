import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismProgram.Strata.Proofs.Excision.Side

/-!
# Colours become labels inside a class

Let a class of families contain the split families of its members, be kept by pullbacks and be
decided near each parameter: for instance the families with a side condition, or a hereditary
class.  Then inside it the families that lie in one allowed open set include locally in the narrow
ones.

## Main definitions

* `CobordismProgram.Excision.splitWithinMarking hG C`: the families in the class all of whose
  parts are allowed.
* `CobordismProgram.Excision.colouredWithinMarking hG C`: the coloured families in the class.

## Main results

* `CobordismProgram.Excision.isWeakEquivalence_toPoint_within`.
* `CobordismProgram.Excision.isLocal_singleSub_le_narrowSub_within`: the locality.
* `CobordismProgram.Excision.isLocal_singleSub_le_narrowSub_side`,
  `isLocal_singleSub_le_narrowSub_of_isHereditary`: the two instances.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PartProperty IsPartProperty singleSub narrowSub partSub splitMarking
  colouredMarking Splitting)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

variable {n : ℕ} {D : FieldType n} {G : PartProperty D} (hG : IsPartProperty G)
  (C : Local.Sub (Opens.fieldBord D))

/-- The families in the class all of whose parts are allowed. -/
def splitWithinMarking : Local.Marking (Opens.fieldBord D) PUnit where
  Holds σ T := (splitMarking hG).Holds σ T ∧ C.Mem σ
  pull f _ _ h := ⟨(splitMarking hG).pull f h.1, C.mem_map f h.2⟩

/-- The coloured families in the class. -/
abbrev colouredWithinMarking : Local.StableMarking (Opens.fieldBord D) PUnit :=
  Local.subMarking (Local.Sub.inter (partSub hG) C)

/-- A family in the class whose parts are allowed is coloured. -/
theorem splitWithinMarking_le {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((Opens.fieldBord D).obj d).obj L} {T : PUnit} (h : (splitWithinMarking hG C).Holds σ T) :
    (colouredWithinMarking hG C).Holds σ T :=
  ⟨Tower.splitMarking_le hG h.1, h.2⟩

variable {hG C}
variable {L : SimplexCategoryᵒᵖ} {d : Local.Index n} {I : Type} [SmallCategory I]

/-- Forgetting the class of an arrow. -/
def forgetWithin : Local.MarkedArrow (splitWithinMarking hG C) Local.allMarking L d ⥤
    Local.MarkedArrow (splitMarking hG) Local.allMarking L d where
  obj x := ⟨x.idx, x.fam, x.mark, x.out, x.source.1, trivial⟩
  map g := ⟨g.1, g.2⟩

/-- A functor to arrows out of families in the class. -/
def liftWithin (F : I ⥤ Local.MarkedArrow (splitMarking hG) Local.allMarking L d)
    (h : ∀ c, C.Mem (F.obj c).fam) :
    I ⥤ Local.MarkedArrow (splitWithinMarking hG C) Local.allMarking L d where
  obj c := ⟨(F.obj c).idx, (F.obj c).fam, (F.obj c).mark, (F.obj c).out, ⟨(F.obj c).source, h c⟩,
    trivial⟩
  map g := ⟨(F.map g).1, (F.map g).2⟩
  map_id c := Subtype.ext (congrArg Subtype.val (F.map_id c) :)
  map_comp g g' := Subtype.ext (congrArg Subtype.val (F.map_comp g g') :)

/-- A transformation of functors to arrows out of families in the class. -/
def liftWithinHom {F F' : I ⥤ Local.MarkedArrow (splitMarking hG) Local.allMarking L d}
    {h : ∀ c, C.Mem (F.obj c).fam} {h' : ∀ c, C.Mem (F'.obj c).fam}
    (α : F ⟶ F') : liftWithin F h ⟶ liftWithin F' h' where
  app c := ⟨(α.app c).1, (α.app c).2⟩
  naturality _ _ g := Subtype.ext (congrArg Subtype.val (α.naturality g) :)

/-- Forgetting the class of a point. -/
def forgetWithinPoint : Local.MarkedPoint (colouredWithinMarking hG C) L d ⥤
    Local.MarkedPoint (colouredMarking hG) L d where
  obj z := ⟨z.fam, z.mark, z.holds.1⟩
  map g := homOfLE ⟨(leOfHom g).1, (leOfHom g).2⟩

/-- The image of an arrow out of a family in the class is in it. -/
theorem mem_within_image (x : Local.MarkedArrow (splitWithinMarking hG C) Local.allMarking L d) :
    C.Mem x.image :=
  C.mem_app x.out x.source.2

variable (hG C)
variable (hsplit : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n} (x : Splitting G L d),
    C.Mem x.fam → C.Mem (x.arrow hG).fam)
  (hpull : ∀ {d : Local.Index n} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    {x : ((Opens.fieldBord D).obj d).obj (op (SimplexCategory.mk l))},
      C.Mem x → C.Mem ((Stage.fieldPullbacks D).pull u x))
  (hloc : Tower.IsLocalInParameter C)

include hsplit in
/-- **Colours become labels among the families in the class.** Over every index the
arrows out of such families with allowed parts map by a weak equivalence to the coloured ones. -/
theorem isWeakEquivalence_toPoint_within (L : SimplexCategoryᵒᵖ) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence (nerveMap (Local.toPoint (R := Local.allMarking) (L := L) (d := d)
      (splitWithinMarking_le hG C))) := by
  let A := Splitting.ofArrows hG (L := L) (d := d)
  let T := Splitting.toArrows hG (L := L) (d := d)
  let U : Local.MarkedArrow (splitWithinMarking hG C) Local.allMarking L d ⥤
      Local.MarkedArrow (splitMarking hG) Local.allMarking L d := forgetWithin
  let s := liftWithin (C := C)
    (forgetWithinPoint (hG := hG) (C := C) ⋙ Splitting.ofPoints hG ⋙ T)
    fun z ↦ hsplit _ z.holds.2
  have h₀ : ∀ x, C.Mem (U.obj x).fam := fun x ↦ x.source.2
  have h₁ : ∀ x, C.Mem ((U ⋙ A ⋙ T).obj x).fam := fun x ↦
    hsplit _ (mem_within_image x)
  have h₂ : ∀ x, C.Mem ((U ⋙ A ⋙ Splitting.refineFunctor hG ⋙ T).obj x).fam :=
    fun x ↦ hsplit _ (mem_within_image x)
  have h₃ : ∀ x, C.Mem
      ((U ⋙ A ⋙ (Splitting.toPoints hG ⋙ Splitting.ofPoints hG) ⋙ T).obj x).fam :=
    fun x ↦ hsplit _ (mem_within_image x)
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap s) ?_ ?_
  · rw [← nerveMap_comp, ← nerveMap_id]
    have e : liftWithin _ h₃ = Local.toPoint (splitWithinMarking_le hG C) ⋙ s :=
      Local.MarkedArrow.functor_ext (fun _ ↦ rfl) fun _ ↦ HEq.rfl
    have e₀ : liftWithin U h₀ = 𝟭 _ :=
      Local.MarkedArrow.functor_ext (fun _ ↦ rfl) fun _ ↦ HEq.rfl
    rw [← e, ← e₀]
    exact ((homotopyClass_nerveMap_eq (liftWithinHom (h := h₂) (h' := h₃) (Functor.whiskerLeft U
      (Functor.whiskerLeft A (Functor.whiskerRight (Splitting.refineToChosen hG) T))))).symm.trans
      (homotopyClass_nerveMap_eq (liftWithinHom (h := h₂) (h' := h₁) (Functor.whiskerLeft U
        (Functor.whiskerLeft A (Functor.whiskerRight (Splitting.refineToId hG) T)))))).trans
      (homotopyClass_nerveMap_eq (liftWithinHom (h := h₀) (h' := h₁) (Functor.whiskerLeft U
        (Splitting.toSplit hG)))).symm
  · rw [← nerveMap_comp, ← nerveMap_id]
    refine congrArg (fun F ↦ HomotopyClass.mk (nerveMap F)) ?_
    exact Local.MarkedPoint.functor_ext (fun z ↦ Splitting.image_arrow hG _)
      fun _ ↦ Subsingleton.elim _ _

/-- The maps into the families inside one allowed open set in the class are local when
all parts are allowed and the family is in the class. -/
theorem isLocal_imageSub_singleSub_within {L : SimplexCategoryᵒᵖ}
    (x : Local.Marked (splitWithinMarking hG C) L) :
    Local.IsLocal (Local.imageSub
      (Local.subMarking (Local.Sub.inter (singleSub hG) C)) x).ι := by
  have e : Local.imageSub (Local.subMarking (Local.Sub.inter (singleSub hG) C)) x =
      Local.imageSub (Local.subMarking (singleSub hG))
        (⟨x.idx, x.fam, x.mark, x.source.1⟩ : Local.Marked (splitMarking hG) L) :=
    Local.Sub.ext fun f ↦ ⟨And.left, fun h ↦ ⟨h, C.mem_app _ x.source.2⟩⟩
  rw [e]
  exact Tower.isLocal_imageSub_singleSub hG _

include hpull in
/-- Coloured families in the class stay so after pulling back along maps of
parameters. -/
theorem colouredWithinMarking_pull {d : Local.Index n} {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    {σ : ((Opens.fieldBord D).obj d).obj (op (SimplexCategory.mk b))} {T : PUnit}
    (h : (colouredWithinMarking hG C).Holds σ T) :
    (colouredWithinMarking hG C).Holds ((Stage.fieldPullbacks D).pull u σ) T :=
  ⟨Tower.colouredMarking_pull hG u (S := T) h.1, hpull u h.2⟩

include hpull hloc in
/-- The families coloured near each parameter in the class are the narrow families in
it. -/
theorem locallyMarked_colouredWithinMarking :
    Local.locallyMarked (colouredWithinMarking hG C) (Stage.fieldPullbacks D) =
      Local.Sub.inter (narrowSub hG) C := by
  refine Local.Sub.ext fun σ ↦ ⟨fun h ↦ ⟨fun x ↦ ?_,
    hloc σ fun x ↦ ?_⟩, fun h x ↦ ?_⟩
  · obtain ⟨T, O, hO, hx, hu⟩ := h x
    exact ⟨T, O, hO, hx, fun u hu' ↦ (hu u hu').1⟩
  · obtain ⟨T, O, hO, hx, hu⟩ := h x
    exact ⟨O, hO, hx, fun u hu' ↦ (hu u hu').2⟩
  · obtain ⟨T, O, hO, hx, hu⟩ := h.1 x
    exact ⟨T, O, hO, hx, fun u hu' ↦ ⟨hu u hu', hpull u h.2⟩⟩

/-- The marks on a family in the class form a contractible nerve: there is one mark. -/
theorem isContractible_nerve_colouredWithinMarking {d : Local.Index n} {m : ℕ}
    (σ : ((Opens.fieldBord D).obj d).obj (op (SimplexCategory.mk m))) (T : PUnit)
    (h : (colouredWithinMarking hG C).Holds σ T) :
    Canon.IsContractibleSSet
      (CategoryTheory.nerve {T : PUnit // (colouredWithinMarking hG C).Holds σ T}) :=
  isContractible_nerve_of_exhaustion (S := fun _ ↦ univ) monotone_const
    (fun _ ↦ ⟨0, trivial⟩) (p₀ := ⟨T, h⟩) trivial fun _ ↦ Relation.EqvGen.rel _ _ ⟨
      { app := fun _ ↦ homOfLE (le_of_eq (Subsingleton.elim _ _))
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- The families inside one allowed open set in the class are narrow and in it. -/
theorem singleSub_le_narrowSub_within :
    Local.Sub.inter (singleSub hG) C ≤ Local.Sub.inter (narrowSub hG) C :=
  fun _ _ σ h ↦ ⟨Tower.singleSub_le_narrowSub hG σ h.1, h.2⟩

include hsplit hpull hloc in
/-- **The Gamma step in the class.** Among the families in the class those
inside one allowed open set include locally in the narrow ones. -/
theorem isLocal_singleSub_le_narrowSub_within :
    Local.IsLocal (Local.Sub.homOfLE (singleSub_le_narrowSub_within hG C)) := by
  let Y := Local.Sub.inter (singleSub hG) C
  let V := colouredWithinMarking hG C
  let top : PUnit := PUnit.unit
  have htop : ∀ T : PUnit, T ≤ top := fun _ ↦ le_rfl
  have hYG : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      {y : ((Opens.fieldBord D).obj d).obj L},
      Y.Mem y → (splitWithinMarking hG C).Holds y top :=
    fun h ↦ ⟨Tower.splitMarking_of_singleSub hG h.1, h.2⟩
  have hYV : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      {y : ((Opens.fieldBord D).obj d).obj L},
      Y.Mem y → V.Holds y top := fun h ↦ splitWithinMarking_le hG C (hYG (L := _) h)
  have hbar : Local.IsLocal (Local.diagonal.map (Local.imageToPoints (V := V) (Y := Y) top
      hYV)) := by
    refine (Local.isLocal_barToImage (G := splitWithinMarking hG C) (R := Local.topMarking Y top)
      (Y := Y) (fun h ↦ h.1) top htop hYG fun h ↦ ⟨h, rfl⟩).of_comp_left ?_
    rw [← CategoryTheory.Functor.map_comp, ← Local.barIncl_barToPoints
      (R := Local.topMarking Y top) (R' := Local.allMarking) top (fun h ↦ h.1) hYV
      (fun h ↦ h.2) (fun _ ↦ trivial) (splitWithinMarking_le hG C)]
    have e : Local.barIncl (G := splitWithinMarking hG C) (R := Local.topMarking Y top)
        (R' := Local.allMarking) (fun _ ↦ trivial) =
        Local.barIncl (R := Local.topMarking Y top) (R' := Local.subMarking Y) (fun h ↦ h.1) ≫
          Local.barIncl (fun _ ↦ trivial) := by ext; rfl
    rw [e, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact ((Local.isLocal_barIncl_top Y top htop hYG).comp
      (Local.isLocal_barIncl_sub Y fun _ x ↦ isLocal_imageSub_singleSub_within hG C x)).comp
      (Local.isLocal_diagonal_map_of_levelwise _ fun L d ↦
        isWeakEquivalence_toPoint_within hG C hsplit L d)
  have hV := @colouredWithinMarking_pull _ _ _ hG C hpull
  suffices ∀ T, T = Local.locallyMarked V (Stage.fieldPullbacks D) → ∀ h : Y ≤ T,
      Local.IsLocal (Local.Sub.homOfLE h) from
    this _ (locallyMarked_colouredWithinMarking hG C hpull hloc).symm _
  rintro T rfl h
  have e : Local.Sub.homOfLE h = (Local.degreesIso Y.toDiagram).inv ≫
        Local.diagonal.map (Local.imageToPoints (V := V) top hYV) ≫
          Local.pointsToMarks V ≫ Local.markToLocally V (Stage.fieldPullbacks D) hV := by
    ext d l z
    exact Subtype.ext rfl
  rw [e]
  exact (Local.isLocal_of_isIso _).comp (hbar.comp
    ((Local.isLocal_of_isIso (Local.pointsToMarks V)).comp (Local.isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Local.isWeakEquivalence_markToLocally V
        (Stage.fieldPullbacks D) hV (isContractible_nerve_colouredWithinMarking hG C) d))))

/-- **The Gamma step with a side condition.** Among the families with a side condition those
inside one allowed open set include locally in the narrow ones. -/
theorem isLocal_singleSub_le_narrowSub_side (S : Side D) :
    Local.IsLocal (Local.Sub.homOfLE (singleSub_le_narrowSub_within hG (sideSub S))) :=
  isLocal_singleSub_le_narrowSub_within hG (sideSub S) (fun _ h ↦ IsAdmissible.splitField S h _)
    (mem_pull_sideSub S) (isLocalInParameter_sideSub S)

/-- **The Gamma step in a hereditary class.** Among the families of a hereditary class decided
near each parameter those inside one allowed open set include locally in the narrow ones. -/
theorem isLocal_singleSub_le_narrowSub_of_isHereditary (C : Local.Sub (Opens.fieldBord D))
    (hC : Stage.IsHereditary C 0) (hloc : Tower.IsLocalInParameter C) :
    Local.IsLocal (Local.Sub.homOfLE (singleSub_le_narrowSub_within hG C)) :=
  isLocal_singleSub_le_narrowSub_within hG C
    (fun _ h ↦ hC _ _ _ (Tower.isPiece_splitField _ _ _) h) (Tower.mem_pull_of_isHereditary hC)
    hloc

end CobordismProgram.Excision

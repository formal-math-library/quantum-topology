import Canon.CobordismSingularities.Proofs.Looping.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract

/-!
# The suspension of a diagram in one more direction

A diagram in `d` directions gives one in `d + 1`: at an index whose first entry is `e` the pairs
of a map `e ⟶ ⦋1⦌` and a value of the diagram at the other entries, fixed by the zero map of the
labels when the map is constant.  Its maps into a diagram are the arrows in the first direction
with both ends at the unit, strictly.

## Main definitions

* `CobordismSingularities.Looping.tailIndex d`, `consIndex d e`: the index functors.
* `CobordismSingularities.Looping.zeroMap d`: the zero map of the labels.
* `CobordismSingularities.Looping.arrowSusp d`: the suspension.

## Main results

* `CobordismSingularities.Looping.mono_arrowSusp_map`,
  `CobordismSingularities.Looping.isWeakEquivalence_arrowSusp_map_app`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow

noncomputable section

namespace CobordismSingularities.Looping

variable (d : ℕ)

/-! ### The index functors -/

/-- The index without its first entry. -/
def tailIndex : Local.Index (d + 1) ⥤ Local.Index d where
  obj X := (X.1, op fun j : Fin d ↦ X.2.unop j.succ)
  map {X X'} f := Prod.mkHom f.1
    (show (fun j : Fin d ↦ X'.2.unop j.succ) ⟶ fun j : Fin d ↦ X.2.unop j.succ from
      fun j : Fin d ↦ f.2.unop j.succ).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The index with one more first entry `e`. -/
def consIndex (e : SimplexCategory) : Local.Index d ⥤ Local.Index (d + 1) where
  obj Y := (Y.1, op ((consFunctor d).obj (e, Y.2.unop)))
  map f := Prod.mkHom f.1 ((consFunctor d).map (Prod.mkHom (𝟙 e) f.2.unop)).op
  map_id Y := Prod.ext rfl (Quiver.Hom.unop_inj ((consFunctor d).map_id (e, Y.2.unop)))
  map_comp _ _ := Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.cases
    (Category.id_comp (𝟙 e)).symm fun _ ↦ rfl)))

/-- A map of first entries gives a map of the extended indices. -/
def consIndexMap {e e' : SimplexCategory} (t : e ⟶ e') : consIndex d e' ⟶ consIndex d e where
  app Y := Prod.mkHom (𝟙 _) ((consFunctor d).map (Prod.mkHom t (𝟙 Y.2.unop))).op
  naturality _ _ f := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (funext (Fin.cases ((Category.comp_id t).trans (Category.id_comp t).symm)
      fun j ↦ (Category.id_comp (f.2.unop j)).trans (Category.comp_id (f.2.unop j)).symm)))

/-- The index with no labels. -/
def zeroPart : Local.Index d ⥤ Local.Index d where
  obj Y := Local.Index.mk 0 Y.2.unop
  map f := Prod.mkHom (𝟙 _) f.2
  map_id _ := rfl
  map_comp _ _ := Prod.ext (Category.id_comp _).symm rfl

/-- Forgetting the labels. -/
def originMap : 𝟭 (Local.Index d) ⟶ zeroPart d where
  app Y := Prod.mkHom (toOrigin Y.1 0) (𝟙 _)
  naturality _ _ _ := Prod.ext (hom_ext_of_eq_zero rfl _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The base labels. -/
def baseLabel : zeroPart d ⟶ 𝟭 (Local.Index d) where
  app Y := Prod.mkHom (SegalGamma.unitHom Y.1) (𝟙 _)
  naturality _ _ _ := Prod.ext (SegalGamma.hom_zero_ext _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The zero map of the labels. -/
def zeroMap : 𝟭 (Local.Index d) ⟶ 𝟭 (Local.Index d) :=
  originMap d ≫ baseLabel d

variable {d}

/-- The base labels followed by forgetting them are the identity. -/
theorem baseLabel_originMap : baseLabel d ≫ originMap d = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ Prod.ext (SegalGamma.hom_zero_ext _ _) (Category.id_comp _))

/-- The zero map is idempotent. -/
theorem zeroMap_zeroMap : zeroMap d ≫ zeroMap d = zeroMap d := by
  unfold zeroMap
  rw [Category.assoc, ← Category.assoc (baseLabel d), baseLabel_originMap, Category.id_comp]

/-- Forgetting the labels of the zero map gives the identity. -/
theorem zeroPart_map_zeroMap (Y : Local.Index d) :
    (zeroPart d).map ((zeroMap d).app Y) = 𝟙 _ :=
  Prod.ext rfl (Category.id_comp _)

/-- With no labels the zero map is the identity. -/
theorem zeroMap_zeroPart (Y : Local.Index d) : (zeroMap d).app ((zeroPart d).obj Y) = 𝟙 _ :=
  Prod.ext (SegalGamma.hom_zero_ext _ _) (Category.id_comp _)

/-! ### The suspension -/

/-- A map to `⦋1⦌` with one value. -/
def IsConstHead {e : SimplexCategory} (φ : e ⟶ ⦋1⦌) : Prop :=
  ∃ a, ∀ x, φ.toOrderHom x = a

/-- Constant maps stay constant after composition. -/
theorem IsConstHead.comp {e e' : SimplexCategory} (u : e' ⟶ e) {φ : e ⟶ ⦋1⦌}
    (h : IsConstHead φ) : IsConstHead (u ≫ φ) :=
  ⟨h.choose, fun _ ↦ h.choose_spec _⟩

/-- The identity of `⦋1⦌` is not constant. -/
theorem not_isConstHead_id : ¬ IsConstHead (𝟙 (⦋1⦌ : SimplexCategory)) := fun ⟨_, h⟩ ↦
  absurd ((h (0 : Fin 2)).trans (h (1 : Fin 2)).symm) (by decide)

/-- The constant maps are constant. -/
theorem isConstHead_const (i : Fin 2) : IsConstHead (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) :=
  ⟨i, fun _ ↦ rfl⟩

variable {A A' : Local.Diagram d} {Y Y' : Local.Index d}

open scoped Classical in
/-- A value moved by the zero map when a head is constant. -/
def fixHead (A : Local.Diagram d) {Y : Local.Index d} {e : SimplexCategory} (φ : e ⟶ ⦋1⦌)
    {l : SimplexCategoryᵒᵖ} (a : (A.obj Y).obj l) : (A.obj Y).obj l :=
  if IsConstHead φ then (A.map ((zeroMap d).app Y)).app l a else a

/-- A value is moved by the zero map when the head is constant. -/
theorem fixHead_of_isConstHead {e : SimplexCategory} {φ : e ⟶ ⦋1⦌} (h : IsConstHead φ)
    {l : SimplexCategoryᵒᵖ} (a : (A.obj Y).obj l) :
    fixHead A φ a = (A.map ((zeroMap d).app Y)).app l a :=
  if_pos h

/-- A value is kept when the head is not constant. -/
theorem fixHead_of_not {e : SimplexCategory} {φ : e ⟶ ⦋1⦌} (h : ¬ IsConstHead φ)
    {l : SimplexCategoryᵒᵖ} (a : (A.obj Y).obj l) : fixHead A φ a = a :=
  if_neg h

/-- Moving twice is moving once. -/
theorem fixHead_fixHead {e : SimplexCategory} (φ : e ⟶ ⦋1⦌) {l : SimplexCategoryᵒᵖ}
    (a : (A.obj Y).obj l) : fixHead A φ (fixHead A φ a) = fixHead A φ a := by
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead h, fixHead_of_isConstHead h, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, ← A.map_comp, ← NatTrans.comp_app, zeroMap_zeroMap]
  · rw [fixHead_of_not h, fixHead_of_not h]

/-- Moving commutes with the structure maps, up to moving again. -/
theorem fixHead_map_fixHead (f : Y ⟶ Y') {e e' : SimplexCategory} (u : e' ⟶ e) (φ : e ⟶ ⦋1⦌)
    {l : SimplexCategoryᵒᵖ} (a : (A.obj Y).obj l) :
    fixHead A (u ≫ φ) ((A.map f).app l (fixHead A φ a)) =
      fixHead A (u ≫ φ) ((A.map f).app l a) := by
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead (h.comp u), fixHead_of_isConstHead (h.comp u),
      fixHead_of_isConstHead h]
    simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← A.map_comp]
    have hn : (zeroMap d).app Y ≫ f = f ≫ (zeroMap d).app Y' := ((zeroMap d).naturality f).symm
    rw [hn, Category.assoc, ← NatTrans.comp_app, zeroMap_zeroMap]
  · rw [fixHead_of_not h]

/-- Moving is natural in the simplex. -/
theorem fixHead_map {e : SimplexCategory} (φ : e ⟶ ⦋1⦌) {l l' : SimplexCategoryᵒᵖ} (w : l ⟶ l')
    (a : (A.obj Y).obj l) :
    fixHead A φ ((A.obj Y).map w a) = (A.obj Y).map w (fixHead A φ a) := by
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead h, fixHead_of_isConstHead h]
    exact NatTrans.naturality_apply (A.map ((zeroMap d).app Y)) w a
  · rw [fixHead_of_not h, fixHead_of_not h]

/-- Moving is natural in the diagram. -/
theorem app_fixHead (α : A ⟶ A') {e : SimplexCategory} (φ : e ⟶ ⦋1⦌) {l : SimplexCategoryᵒᵖ}
    (a : (A.obj Y).obj l) :
    (α.app Y).app l (fixHead A φ a) = fixHead A' φ ((α.app Y).app l a) := by
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead h, fixHead_of_isConstHead h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) l) a
  · rw [fixHead_of_not h, fixHead_of_not h]

/-- A head and a value at the tail fixed by the zero map when the head is constant. -/
abbrev HeadPair (A : Local.Diagram d) (X : Local.Index (d + 1)) (l : SimplexCategoryᵒᵖ) : Type :=
  {p : (X.2.unop 0 ⟶ ⦋1⦌) × (A.obj ((tailIndex d).obj X)).obj l // fixHead A p.1 p.2 = p.2}

/-- The pairs of a head and a value fixed by the zero map when the head is constant. -/
def headPairs (A : Local.Diagram d) (X : Local.Index (d + 1)) : SSet.{0} where
  obj l := HeadPair A X l
  map {l l'} w := ↾fun p ↦ ⟨(p.1.1, (A.obj _).map w p.1.2), by rw [fixHead_map, p.2]⟩
  map_id l := ConcreteCategory.hom_ext _ _ fun p ↦ by
    exact Subtype.ext (Prod.ext rfl (CategoryTheory.Functor.map_id_apply (A.obj _) l p.1.2))
  map_comp {l l' l''} w w' := ConcreteCategory.hom_ext _ _ fun p ↦ by
    exact Subtype.ext (Prod.ext rfl
      (CategoryTheory.Functor.map_comp_apply (A.obj _) w w' p.1.2))

/-- The structure maps of the pairs. -/
def headPairsMap (A : Local.Diagram d) {X X' : Local.Index (d + 1)} (f : X ⟶ X') :
    headPairs A X ⟶ headPairs A X' where
  app l := ↾fun p : HeadPair A X l ↦ (⟨(f.2.unop 0 ≫ p.1.1, fixHead A (f.2.unop 0 ≫ p.1.1)
    ((A.map ((tailIndex d).map f)).app l p.1.2)), fixHead_fixHead _ _⟩ : HeadPair A X' l)
  naturality l l' w := ConcreteCategory.hom_ext _ _ fun p : HeadPair A X l ↦ by
    refine Subtype.ext (Prod.ext rfl ?_)
    show fixHead A _ ((A.map _).app l' ((A.obj _).map w p.1.2)) =
      (A.obj _).map w (fixHead A _ ((A.map _).app l p.1.2))
    rw [← fixHead_map]
    exact congrArg _ (NatTrans.naturality_apply (A.map _) w p.1.2)

variable (d) in
/-- **The suspension**: at an index the pairs of a head and a value at the tail fixed by the zero
map when the head is constant. -/
def arrowSusp : Local.Diagram d ⥤ Local.Diagram (d + 1) where
  obj A :=
    { obj := headPairs A
      map := headPairsMap A
      map_id := fun X ↦ SSet.hom_ext fun l ↦
        ConcreteCategory.hom_ext _ _ fun p : HeadPair A X l ↦ by
          refine Subtype.ext (Prod.ext (Category.id_comp _) ?_)
          show fixHead A (𝟙 _ ≫ p.1.1) ((A.map ((tailIndex d).map (𝟙 X))).app l p.1.2) = p.1.2
          rw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id]
          exact p.2
      map_comp := fun {X X' X''} f g ↦ SSet.hom_ext fun l ↦
        ConcreteCategory.hom_ext _ _ fun p : HeadPair A X l ↦ by
          refine Subtype.ext (Prod.ext (Category.assoc (g.2.unop 0) (f.2.unop 0) p.1.1) ?_)
          show fixHead A ((g.2.unop 0 ≫ f.2.unop 0) ≫ p.1.1)
              ((A.map ((tailIndex d).map (f ≫ g))).app l p.1.2) =
            fixHead A (g.2.unop 0 ≫ f.2.unop 0 ≫ p.1.1) ((A.map ((tailIndex d).map g)).app l
              (fixHead A (f.2.unop 0 ≫ p.1.1) ((A.map ((tailIndex d).map f)).app l p.1.2)))
          rw [fixHead_map_fixHead, CategoryTheory.Functor.map_comp,
            CategoryTheory.Functor.map_comp, Category.assoc]
          rfl }
  map {A A'} α :=
    { app := fun X ↦
        { app := fun l ↦ ↾fun p : HeadPair A X l ↦ (⟨(p.1.1, (α.app _).app l p.1.2), by
            rw [← app_fixHead, p.2]⟩ : HeadPair A' X l)
          naturality := fun l l' w ↦ ConcreteCategory.hom_ext _ _ fun p : HeadPair A X l ↦ by
            refine Subtype.ext (Prod.ext rfl ?_)
            exact NatTrans.naturality_apply (α.app ((tailIndex d).obj X)) w p.1.2 }
      naturality := fun X X' f ↦ SSet.hom_ext fun l ↦
        ConcreteCategory.hom_ext _ _ fun p : HeadPair A X l ↦ by
          refine Subtype.ext (Prod.ext rfl ?_)
          exact (app_fixHead α _ _).trans (congrArg (fixHead A' _) (ConcreteCategory.congr_hom
            (NatTrans.congr_app (α.naturality ((tailIndex d).map f)) l) p.1.2)) }
  map_id _ := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _
    fun _ ↦ rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The suspension commutes with products with a simplicial set. -/
def arrowSuspTensorIso (A : Local.Diagram d) (S : SSet.{0}) :
    (arrowSusp d).obj (A ⋙ tensorRight S) ≅ (arrowSusp d).obj A ⋙ tensorRight S :=
  have key : ∀ {Y : Local.Index d} {e : SimplexCategory} (φ : e ⟶ ⦋1⦌) {l : SimplexCategoryᵒᵖ}
      (a : (A.obj Y).obj l) (s : S.obj l),
      fixHead (A ⋙ tensorRight S) φ ((a, s) : (A.obj Y).obj l × S.obj l) =
        (fixHead A φ a, s) := fun {Y e} φ {l} a s ↦ by
    by_cases h : IsConstHead φ
    · exact (fixHead_of_isConstHead h _).trans (by rw [fixHead_of_isConstHead h]; rfl)
    · exact (fixHead_of_not h _).trans (by rw [fixHead_of_not h])
  NatIso.ofComponents (fun X ↦
    { hom :=
        { app := fun l ↦ ↾fun p : HeadPair (A ⋙ tensorRight S) X l ↦
            ((⟨(p.1.1, p.1.2.1), congrArg Prod.fst
              ((key p.1.1 p.1.2.1 p.1.2.2).symm.trans p.2)⟩ : HeadPair A X l), p.1.2.2)
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun l ↦ ↾fun q : HeadPair A X l × S.obj l ↦
            (⟨(q.1.1.1, (q.1.1.2, q.2)), (key q.1.1.1 q.1.1.2 q.2).trans (by rw [q.1.2])⟩ :
              HeadPair (A ⋙ tensorRight S) X l)
          naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    fun {X X'} f ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun p : HeadPair (A ⋙ tensorRight S) X l ↦ by
      refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
      · exact (congrArg Prod.fst (key (f.2.unop 0 ≫ p.1.1)
          ((A.map ((tailIndex d).map f)).app l p.1.2.1) p.1.2.2) :)
      · exact (congrArg Prod.snd (key (f.2.unop 0 ≫ p.1.1)
          ((A.map ((tailIndex d).map f)).app l p.1.2.1) p.1.2.2) :)

/-- The suspension keeps monomorphisms. -/
theorem mono_arrowSusp_map (α : A ⟶ A') [Mono α] : Mono ((arrowSusp d).map α) := by
  have : ∀ X, Mono (((arrowSusp d).map α).app X) := fun X ↦ by
    have : ∀ l, Mono ((((arrowSusp d).map α).app X).app l) := fun l ↦
      (mono_iff_injective _).2 fun (p q : HeadPair A X l) e ↦ Subtype.ext (Prod.ext
        (congrArg (fun t : HeadPair A' X l ↦ t.1.1) e)
        ((mono_iff_injective _).1 (inferInstanceAs (Mono ((α.app _).app l)))
          (congrArg (fun t : HeadPair A' X l ↦ t.1.2) e)))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The suspension keeps levelwise weak equivalences: level by level it is a retract of the
product with the heads. -/
theorem isWeakEquivalence_arrowSusp_map_app (α : A ⟶ A')
    (hα : ∀ Y, Canon.IsWeakEquivalence (α.app Y)) (X : Local.Index (d + 1)) :
    Canon.IsWeakEquivalence (((arrowSusp d).map α).app X) := by
  let H : SSet.{0} := (SimplicialObject.const (Type 0)).obj (X.2.unop 0 ⟶ ⦋1⦌)
  let i : ∀ B : Local.Diagram d, headPairs B X ⟶ B.obj ((tailIndex d).obj X) ⊗ H := fun B ↦
    { app := fun l ↦ ↾fun p : HeadPair B X l ↦ (p.1.2, p.1.1)
      naturality := fun _ _ _ ↦ rfl }
  let r : ∀ B : Local.Diagram d, B.obj ((tailIndex d).obj X) ⊗ H ⟶ headPairs B X := fun B ↦
    { app := fun l ↦ ↾fun q : (B.obj _).obj l × (X.2.unop 0 ⟶ ⦋1⦌) ↦
        (⟨(q.2, fixHead B q.2 q.1), fixHead_fixHead _ _⟩ : HeadPair B X l)
      naturality := fun l l' w ↦ ConcreteCategory.hom_ext _ _
        fun q : (B.obj _).obj l × (X.2.unop 0 ⟶ ⦋1⦌) ↦ by
          exact Subtype.ext (Prod.ext rfl (fixHead_map q.2 w q.1)) }
  have hir : ∀ B, i B ≫ r B = 𝟙 _ := fun B ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun p : HeadPair B X l ↦ by exact Subtype.ext (Prod.ext rfl p.2)
  refine .of_retract (g' := α.app ((tailIndex d).obj X) ⊗ₘ 𝟙 H)
    { i := Arrow.homMk (i A) (i A') rfl
      r := Arrow.homMk (r A) (r A') (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
        fun q : (A.obj _).obj l × (X.2.unop 0 ⟶ ⦋1⦌) ↦ by
          refine Subtype.ext (Prod.ext rfl ?_)
          exact app_fixHead α q.2 q.1)
      retract := Arrow.hom_ext _ _ (hir A) (hir A') } ((hα _).tensorHom (.of_isIso _))

end CobordismSingularities.Looping

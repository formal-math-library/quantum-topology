/-
Direct images of families over the elements of functors on a discrete category.
-/
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Projection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Families over sets

For functors on a discrete category, the elements form a discrete category. The direct images of
families over the elements are then functorial for maps over a base, and for finite fibres the direct
sum over the fibres is right adjoint to the inverse image as well.
-/

universe w v₁ u₁ v u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

variable {I : Type u₁} {V : Type u} [Category.{v} V] {X Y : Discrete I ⥤ Type w}

/-- The elements of a functor on a discrete category form a discrete category. -/
theorem Elements.hom_cases {y y' : Y.Elements} (φ : y ⟶ y') :
    ∃ h : y = y', φ = eqToHom h := by
  obtain ⟨⟨i⟩, a⟩ := y
  obtain ⟨⟨i'⟩, a'⟩ := y'
  obtain ⟨⟨⟨h⟩⟩, e⟩ := φ
  dsimp only at h
  subst h
  have e' : a = a' := (Y.map_id_apply _ a).symm.trans e
  subst e'
  exact ⟨rfl, rfl⟩

/-- Parallel maps of elements are equal. -/
instance (y y' : Y.Elements) : Subsingleton (y ⟶ y') :=
  ⟨fun φ ψ => by
    obtain ⟨_, rfl⟩ := Elements.hom_cases φ
    obtain ⟨_, rfl⟩ := Elements.hom_cases ψ
    rfl⟩

theorem map_endo (N : Y.Elements ⥤ V) {y : Y.Elements} (φ : y ⟶ y) : N.map φ = 𝟙 _ := by
  rw [Subsingleton.elim φ (𝟙 y), N.map_id]

/-- Maps of families over the elements are given by their components. -/
def natTransOfApp {F G : Y.Elements ⥤ V} (α : ∀ y, F.obj y ⟶ G.obj y) : F ⟶ G where
  app := α
  naturality y y' φ := by
    obtain ⟨rfl, rfl⟩ := Elements.hom_cases φ
    simp

section Over

variable [HasCoproducts.{w} V] {A B B' Z : Discrete I ⥤ Type w}

/-- The fibres over `Z` of a map of functors over `Z`. -/
def Fiber.over {f : A ⟶ Z} {g : B ⟶ Z} (i : A ⟶ B) (h : i ≫ g = f) {z : Z.Elements}
    (x : Fiber f z) : Fiber g z :=
  ⟨i.app z.1 x.1, (types_congr_hom (NatTrans.congr_app h z.1) x.1).trans x.2⟩

/-- The map `f_! f^* → g_! g^*` of a map of functors over `Z`, on each summand. -/
def overMapApp {f : A ⟶ Z} {g : B ⟶ Z} (i : A ⟶ B) (h : i ≫ g = f) (M : Z.Elements ⥤ V)
    (z : Z.Elements) (x : Fiber f z) : onFiber f (CategoryOfElements.map f ⋙ M) z x ⟶
      (pushObj g (CategoryOfElements.map g ⋙ M)).obj z :=
  M.map ((toBaseIso f x).hom ≫ (toBaseIso g (x.over i h)).inv) ≫
    incl g (CategoryOfElements.map g ⋙ M) z (x.over i h)

/-- The map `f_! f^* → g_! g^*` of a map of functors over `Z`. -/
def overMap {f : A ⟶ Z} {g : B ⟶ Z} (i : A ⟶ B) (h : i ≫ g = f) :
    pull V f ⋙ push V f ⟶ pull V g ⋙ push V g where
  app M := natTransOfApp fun z => desc (overMapApp i h M z)
  naturality M N α := by
    ext z
    refine hom_ext fun x => ?_
    refine (incl_pushMap_assoc f (Functor.whiskerLeft (CategoryOfElements.map f) α) z x _).trans
      ((congrArg _ (incl_desc (overMapApp i h N z) x)).trans ?_)
    refine Eq.trans ?_ (incl_desc_assoc (overMapApp i h M z) x _).symm
    refine Eq.trans ?_ ((congrArg _ (incl_pushMap g
      (Functor.whiskerLeft (CategoryOfElements.map g) α) z (x.over i h))).symm.trans
        (Category.assoc _ _ _).symm)
    exact (α.naturality_assoc _ _).symm

theorem incl_overMap {f : A ⟶ Z} {g : B ⟶ Z} (i : A ⟶ B) (h : i ≫ g = f) (M : Z.Elements ⥤ V)
    (z : Z.Elements) (x : Fiber f z) : incl f (CategoryOfElements.map f ⋙ M) z x ≫
      ((overMap i h).app M).app z = overMapApp i h M z x :=
  incl_desc _ _

theorem overMap_counit {f : A ⟶ Z} {g : B ⟶ Z} (i : A ⟶ B) (h : i ≫ g = f) :
    overMap i h ≫ (pushAdj V g).counit = (pushAdj V f).counit := by
  ext M z
  refine hom_ext fun x => ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (incl_overMap i h M z x)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg _ (incl_counitApp g M z _)).trans ?_)
  exact (M.map_comp _ _).symm.trans ((congrArg M.map (Subsingleton.elim _ _)).trans
    (incl_counitApp f M z x).symm)

theorem overMap_id (f : A ⟶ Z) (i : A ⟶ A) (hi : i = 𝟙 A) (h : i ≫ f = f) :
    overMap (V := V) i h = 𝟙 _ := by
  subst hi
  ext M z
  refine hom_ext fun x => (incl_overMap _ h M z x).trans ?_
  exact (congrArg (· ≫ _) (map_endo M _)).trans ((Category.id_comp _).trans
    (Category.comp_id _).symm)

theorem overMap_comp {f : A ⟶ Z} {g : B ⟶ Z} {g' : B' ⟶ Z} (i : A ⟶ B) (h : i ≫ g = f)
    (i' : B ⟶ B') (h' : i' ≫ g' = g) (k : A ⟶ B') (hk : i ≫ i' = k) (h'' : k ≫ g' = f) :
    overMap (V := V) k h'' = overMap i h ≫ overMap i' h' := by
  subst hk
  ext M z
  refine hom_ext fun x => (incl_overMap _ h'' M z x).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (incl_overMap i h M z x)).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ ((congrArg _ (incl_overMap i' h' M z _)).symm.trans (Category.assoc _ _ _).symm)
  exact (congrArg (· ≫ _) ((congrArg M.map (Subsingleton.elim _ _)).trans (M.map_comp _ _))).trans
    (Category.assoc _ _ _)

end Over

variable [Preadditive V]

open Classical in
/-- The matrix entry at `(x', x)`: the identity for `x' = x`, zero otherwise. -/
def entry (M : X.Elements ⥤ V) (x' x : X.Elements) : M.obj x' ⟶ M.obj x :=
  if h : x' = x then M.map (eqToHom h) else 0

theorem entry_self (M : X.Elements ⥤ V) (x : X.Elements) : entry M x x = 𝟙 _ := by
  rw [entry, dif_pos rfl, eqToHom_refl, M.map_id]

theorem entry_of_ne (M : X.Elements ⥤ V) {x' x : X.Elements} (h : x' ≠ x) : entry M x' x = 0 :=
  dif_neg h

theorem map_entry (M : X.Elements ⥤ V) {x'' x' : X.Elements} (φ : x'' ⟶ x') (x : X.Elements) :
    M.map φ ≫ entry M x' x = entry M x'' x := by
  obtain ⟨rfl, rfl⟩ := Elements.hom_cases φ
  rw [eqToHom_refl, M.map_id, Category.id_comp]

theorem entry_map (M : X.Elements ⥤ V) (x' : X.Elements) {x x₁ : X.Elements} (φ : x ⟶ x₁) :
    entry M x' x ≫ M.map φ = entry M x' x₁ := by
  obtain ⟨rfl, rfl⟩ := Elements.hom_cases φ
  rw [eqToHom_refl, M.map_id, Category.comp_id]

theorem naturality_entry {M N : X.Elements ⥤ V} (α : M ⟶ N) (x' x : X.Elements) :
    entry M x' x ≫ α.app x = α.app x' ≫ entry N x' x := by
  by_cases h : x' = x
  · subst h
    rw [entry_self, entry_self, Category.id_comp, Category.comp_id]
  · rw [entry_of_ne M h, entry_of_ne N h, zero_comp, comp_zero]

variable [HasCoproducts.{w} V] (f : X ⟶ Y)

/-- The projection of the sum over a fibre to one summand. -/
def finCounitApp (M : X.Elements ⥤ V) : CategoryOfElements.map f ⋙ pushObj f M ⟶ M :=
  natTransOfApp fun x => desc fun x' => entry M (X.elementsMk _ x'.1) x

@[reassoc]
theorem incl_finCounitApp (M : X.Elements ⥤ V) (x : X.Elements)
    (x' : Fiber f ((CategoryOfElements.map f).obj x)) :
    incl f M _ x' ≫ (finCounitApp f M).app x = entry M (X.elementsMk x.1 x'.1) x :=
  incl_desc _ _

variable [∀ y, Fintype (Fiber f y)]

/-- The diagonal map into the sum over a finite fibre. -/
def finUnitApp (N : Y.Elements ⥤ V) : N ⟶ pushObj f (CategoryOfElements.map f ⋙ N) :=
  natTransOfApp fun y =>
    ∑ x : Fiber f y, N.map (toBaseIso f x).inv ≫ incl f (CategoryOfElements.map f ⋙ N) y x

/-- For finite fibres the direct image is also right adjoint to the inverse image. -/
def finAdj : pull V f ⊣ push V f where
  unit :=
    { app N := finUnitApp f N
      naturality N N' α := by
        ext y
        refine (Preadditive.comp_sum _ _ _).trans ((Finset.sum_congr rfl fun x _ => ?_).trans
          (Preadditive.sum_comp _ _ _).symm)
        refine (α.naturality_assoc _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg _ (incl_pushMap f (Functor.whiskerLeft (CategoryOfElements.map f) α) y x).symm }
  counit :=
    { app M := finCounitApp f M
      naturality M M' α := by
        ext x
        refine hom_ext fun x' => ?_
        refine (incl_pushMap_assoc f α _ x' _).trans ((congrArg _ (incl_finCounitApp f M' x x')).trans
          ((naturality_entry α _ _).symm.trans ?_))
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (incl_finCounitApp f M x x'))).symm }
  left_triangle_components N := by
    ext x
    refine (Preadditive.sum_comp _ _ _).trans ?_
    refine (Finset.sum_eq_single (⟨x.2, rfl⟩ : Fiber f ((CategoryOfElements.map f).obj x))
      (fun x' _ h => ?_) fun h => (h (Finset.mem_univ _)).elim).trans ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg _ (incl_finCounitApp f (CategoryOfElements.map f ⋙ N) x x')).trans ?_)
      refine (congrArg _ (entry_of_ne _ fun e => h (Subtype.ext ?_))).trans comp_zero
      exact eq_of_heq (Sigma.mk.inj_iff.1 e).2
    · refine (Category.assoc _ _ _).trans
        ((congrArg _ (incl_finCounitApp f (CategoryOfElements.map f ⋙ N) x ⟨x.2, rfl⟩)).trans ?_)
      exact (congrArg₂ (· ≫ ·) (map_endo N _) (entry_self _ x)).trans (Category.id_comp _)
  right_triangle_components M := by
    ext y
    refine hom_ext fun x => ?_
    refine (congrArg _ (Preadditive.sum_comp _ _ _)).trans ((Preadditive.comp_sum _ _ _).trans ?_)
    have key (x' : Fiber f y) : incl f M y x ≫ ((pushObj f M).map (toBaseIso f x').inv ≫
        incl f (CategoryOfElements.map f ⋙ pushObj f M) y x') ≫
          (pushMap f (finCounitApp f M)).app y =
        entry M (X.elementsMk y.1 x.1) (X.elementsMk y.1 x'.1) ≫ incl f M y x' := by
      refine (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (incl_pushMap f (finCounitApp f M) y x')))).trans ?_
      refine (incl_pushObj_map_assoc f M (toBaseIso f x').inv x _).trans ((congrArg _
        (incl_finCounitApp_assoc f M (X.elementsMk y.1 x'.1) _ (incl f M y x'))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_entry M _ _))
    refine (Finset.sum_congr rfl fun x' _ => key x').trans ((Finset.sum_eq_single x
      (fun x' _ h => ?_) fun h => (h (Finset.mem_univ _)).elim).trans ?_)
    · refine (congrArg (· ≫ _) (entry_of_ne _ fun e => h (Subtype.ext ?_))).trans zero_comp
      exact (eq_of_heq (Sigma.mk.inj_iff.1 e).2).symm
    · exact (congrArg (· ≫ _) (entry_self _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)

end ComplementaryLemmas.FunctorSheaves

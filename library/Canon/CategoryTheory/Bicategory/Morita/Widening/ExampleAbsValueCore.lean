import Canon.CategoryTheory.Bicategory.Morita
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.CategoryTheory.Category.Preorder
import Canon.Lemmas.Bicategory.HasAllAdjointsChain


namespace MoritaCoreExample

open CategoryTheory Bicategory

@[ext]
structure AbsRat where
  val : ℚ

instance : Preorder AbsRat where
  le x y := |x.val| ≤ |y.val|
  le_refl x := le_refl |x.val|
  le_trans _ _ _ h h' := le_trans h h'

abbrev AbsObj := LocallyDiscrete AbsRat

abbrev obj (q : ℚ) : AbsObj := ⟨⟨q⟩⟩

def absCell {a b : AbsObj} (h : |a.as.val| ≤ |b.as.val|) : a ⟶ b :=
  Discrete.mk (homOfLE h)

theorem le_of_cell {a b : AbsObj} (f : a ⟶ b) : |a.as.val| ≤ |b.as.val| :=
  leOfHom f.as

theorem absCell_eq {a b : AbsObj} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim _ _)

theorem absObj_ext {a b : AbsObj} (h : a.as.val = b.as.val) : a = b :=
  LocallyDiscrete.ext (AbsRat.ext h)

theorem abs_heq_of_hom {x y x' y' x'' y'' : AbsObj} (hx : x' = x'') (hy : y' = y'')
    (F : (x ⟶ y) ⥤ (x' ⟶ y')) (G : (x ⟶ y) ⥤ (x'' ⟶ y'')) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun _ => absCell_eq _ _)
    (fun _ _ _ => Subsingleton.elim _ _))

theorem abs_heq_of_twoCell {x y x' y' : AbsObj} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (φ : f ⟶ g) (ψ : f' ⟶ g') : HEq φ ψ := by
  subst hx hy
  obtain rfl := absCell_eq f f'
  obtain rfl := absCell_eq g g'
  exact heq_of_eq (Subsingleton.elim _ _)

theorem abs_mul_le_left (c : ℚ) {p q : ℚ} (h : |p| ≤ |q|) : |c * p| ≤ |c * q| := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

theorem abs_mul_le_right (c : ℚ) {p q : ℚ} (h : |p| ≤ |q|) : |p * c| ≤ |q * c| := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg c)

def absTensor {x y : AbsObj} (t : ℚ → ℚ) (ht : ∀ {p q : ℚ}, |p| ≤ |q| → |t p| ≤ |t q|) :
    (x ⟶ y) ⥤ (obj (t x.as.val) ⟶ obj (t y.as.val)) where
  obj f := absCell (ht (le_of_cell f))
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

def absGray : GrayMonoid AbsObj where
  tensorObj a b := obj (a.as.val * b.as.val)
  tensorUnit := obj 1
  tensorObj_assoc _ _ _ := absObj_ext (mul_assoc _ _ _)
  tensorObj_unit_left _ := absObj_ext (one_mul _)
  tensorObj_unit_right _ := absObj_ext (mul_one _)
  leftTensor a _ _ := absTensor (a.as.val * ·) (abs_mul_le_left _)
  rightTensor b _ _ := absTensor (· * b.as.val) (abs_mul_le_right _)
  leftTensor_id _ _ := absCell_eq _ _
  leftTensor_comp _ _ _ _ _ _ := absCell_eq _ _
  rightTensor_id _ _ := absCell_eq _ _
  rightTensor_comp _ _ _ _ _ _ := absCell_eq _ _
  leftTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  leftTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  leftTensor_unit _ _ :=
    abs_heq_of_hom (absObj_ext (one_mul _)) (absObj_ext (one_mul _)) _ _
  rightTensor_unit _ _ :=
    abs_heq_of_hom (absObj_ext (mul_one _)) (absObj_ext (mul_one _)) _ _
  leftTensor_tensor _ _ _ _ := abs_heq_of_hom (absObj_ext (mul_assoc _ _ _).symm)
    (absObj_ext (mul_assoc _ _ _).symm) _ _
  rightTensor_tensor _ _ _ _ := abs_heq_of_hom (absObj_ext (mul_assoc _ _ _))
    (absObj_ext (mul_assoc _ _ _)) _ _
  leftTensor_rightTensor _ _ _ _ := abs_heq_of_hom (absObj_ext (mul_assoc _ _ _).symm)
    (absObj_ext (mul_assoc _ _ _).symm) _ _
  interchange _ _ := eqToIso (absCell_eq _ _)
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  leftTensor_interchange _ _ _ _ _ _ _ := abs_heq_of_twoCell
    (absObj_ext (mul_assoc _ _ _).symm) (absObj_ext (mul_assoc _ _ _).symm) _ _
  rightTensor_interchange _ _ _ _ _ _ _ := abs_heq_of_twoCell (absObj_ext (mul_assoc _ _ _))
    (absObj_ext (mul_assoc _ _ _)) _ _
  interchange_middle _ _ _ _ _ _ _ := abs_heq_of_twoCell (absObj_ext (mul_assoc _ _ _))
    (absObj_ext (mul_assoc _ _ _)) _ _

def absAdj {a b : AbsObj} (f : a ⟶ b) (g : b ⟶ a) : f ⊣ g where
  unit := eqToHom (absCell_eq _ _)
  counit := eqToHom (absCell_eq _ _)
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

theorem absChain {a b : AbsObj} (f : a ⟶ b) (g : b ⟶ a) : HasAllAdjoints f :=
  HasAllAdjoints.of_chain (fun _ => f) (fun _ => g) (fun _ => absAdj _ _) (fun _ => absAdj _ _) 0

def duality (q : ℚ) (hq : q ≠ 0) : absGray.DualityData (obj q) (obj q⁻¹) where
  coev := absCell (by
    show |(1 : ℚ)| ≤ |q * q⁻¹|
    simp [hq])
  ev := absCell (by
    show |q⁻¹ * q| ≤ |(1 : ℚ)|
    simp [hq])
  zigzagLeft := eqToIso (absCell_eq _ _)
  zigzagRight := eqToIso (absCell_eq _ _)

theorem isFullyDualizable_of_ne_zero {q : ℚ} (hq : q ≠ 0) : absGray.IsFullyDualizable (obj q) :=
  ⟨obj q⁻¹, duality q hq,
    absChain _ (absCell (by
      show |q * q⁻¹| ≤ |(1 : ℚ)|
      simp [hq])),
    absChain _ (absCell (by
      show |(1 : ℚ)| ≤ |q⁻¹ * q|
      simp [hq]))⟩

theorem val_ne_zero_of_isFullyDualizable {x : AbsObj} (h : absGray.IsFullyDualizable x) :
    x.as.val ≠ 0 := by
  obtain ⟨y, d, -, -⟩ := h
  have h1 := le_of_cell d.coev
  change |(1 : ℚ)| ≤ |x.as.val * y.as.val| at h1
  intro h0
  rw [h0, zero_mul, abs_zero, abs_one] at h1
  exact absurd h1 (by norm_num)

theorem isFullyDualizable_iff (x : AbsObj) : absGray.IsFullyDualizable x ↔ x.as.val ≠ 0 :=
  ⟨val_ne_zero_of_isFullyDualizable, fun h => isFullyDualizable_of_ne_zero h⟩

theorem not_isFullyDualizable_zero : ¬ absGray.IsFullyDualizable (obj 0) :=
  fun h => val_ne_zero_of_isFullyDualizable h rfl

def coreObj (q : ℚ) (hq : q ≠ 0) : absGray.FullyDualizableCore :=
  ⟨⟨(⟨obj q, isFullyDualizable_of_ne_zero hq⟩ : {x : AbsObj // absGray.IsFullyDualizable x})⟩⟩

def coreVal (x : absGray.FullyDualizableCore) : ℚ :=
  (x.as.as : {y : AbsObj // absGray.IsFullyDualizable y}).1.as.val

theorem range_coreVal : Set.range coreVal = {q : ℚ | q ≠ 0} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact val_ne_zero_of_isFullyDualizable (x.as.as : {y : AbsObj // _}).2
  · intro hq
    exact ⟨coreObj q hq, rfl⟩

def coreCell (p q : ℚ) (hp : p ≠ 0) (hq : q ≠ 0) (h : |p| = |q|) :
    coreObj p hp ⟶ coreObj q hq :=
  ⟨⟨InducedBicategory.mkHom (absCell h.le), InducedBicategory.mkHom (absCell h.ge),
    ⟨InducedBicategory.isoMk (eqToIso (absCell_eq _ _))⟩,
    ⟨InducedBicategory.isoMk (eqToIso (absCell_eq _ _))⟩⟩⟩

theorem core_one_ne_negOne :
    coreObj 1 one_ne_zero ≠ coreObj (-1) (neg_ne_zero.mpr one_ne_zero) ∧
      Nonempty (coreObj 1 one_ne_zero ⟶ coreObj (-1) (neg_ne_zero.mpr one_ne_zero)) := by
  refine ⟨fun h => ?_, ⟨coreCell 1 (-1) _ _ (by norm_num)⟩⟩
  have h' : coreVal (coreObj 1 one_ne_zero) =
      coreVal (coreObj (-1) (neg_ne_zero.mpr one_ne_zero)) := congrArg coreVal h
  change (1 : ℚ) = -1 at h'
  norm_num at h'

theorem nonempty_cell_one_two : Nonempty (obj 1 ⟶ obj 2) :=
  ⟨absCell (by
    show |(1 : ℚ)| ≤ |(2 : ℚ)|
    norm_num)⟩

theorem not_equivalence_one_two (f : obj 1 ⟶ obj 2) : ¬ (equivalenceClass AbsObj).mem f := by
  rintro ⟨g, -, -⟩
  have h : |(2 : ℚ)| ≤ |(1 : ℚ)| := le_of_cell g
  norm_num at h

theorem isEmpty_core_one_two : IsEmpty (coreObj 1 one_ne_zero ⟶ coreObj 2 two_ne_zero) := by
  constructor
  rintro ⟨⟨f, g, -, -⟩⟩
  have h : |(2 : ℚ)| ≤ |(1 : ℚ)| := le_of_cell g.hom
  norm_num at h


@[ext]
structure GObj where
  val : ℚ

structure GCell (x y : GObj) where
  le : |x.val| ≤ |y.val|
  deg : ℤ

theorem GCell.ext' {x y : GObj} {f g : GCell x y} (h : f.deg = g.deg) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance (x y : GObj) : Preorder (GCell x y) where
  le f g := f.deg ≤ g.deg
  le_refl f := le_refl f.deg
  le_trans _ _ _ h h' := le_trans h h'

def gTwo {x y : GObj} {f g : GCell x y} (h : f.deg ≤ g.deg) : ULift (PLift (f ≤ g)) :=
  ⟨⟨h⟩⟩

theorem gLe {x y : GObj} {f g : GCell x y} (η : ULift (PLift (f ≤ g))) : f.deg ≤ g.deg :=
  η.down.down

theorem gle_ext {x y : GObj} {f g : GCell x y} (θ ψ : ULift (PLift (f ≤ g))) : θ = ψ := by
  obtain ⟨⟨_⟩⟩ := θ
  obtain ⟨⟨_⟩⟩ := ψ
  rfl

instance : Bicategory GObj where
  Hom x y := GCell x y
  id x := GCell.mk (le_refl _) 0
  comp f g := GCell.mk ((GCell.le f).trans (GCell.le g)) (GCell.deg f + GCell.deg g)
  homCategory x y := Preorder.smallCategory (GCell x y)
  whiskerLeft f _ _ η := gTwo (Int.add_le_add_left (gLe η) (GCell.deg f))
  whiskerRight η h := gTwo (Int.add_le_add_right (gLe η) (GCell.deg h))
  associator _ _ _ := eqToIso (GCell.ext' (Int.add_assoc _ _ _))
  leftUnitor _ := eqToIso (GCell.ext' (Int.zero_add _))
  rightUnitor _ := eqToIso (GCell.ext' (Int.add_zero _))
  whiskerLeft_id := by intros; apply gle_ext
  whiskerLeft_comp := by intros; apply gle_ext
  id_whiskerLeft := by intros; apply gle_ext
  comp_whiskerLeft := by intros; apply gle_ext
  id_whiskerRight := by intros; apply gle_ext
  comp_whiskerRight := by intros; apply gle_ext
  whiskerRight_id := by intros; apply gle_ext
  whiskerRight_comp := by intros; apply gle_ext
  whisker_assoc := by intros; apply gle_ext
  whisker_exchange := by intros; apply gle_ext
  pentagon := by intros; apply gle_ext
  triangle := by intros; apply gle_ext

instance : Bicategory.Strict GObj where
  id_comp _ := GCell.ext' (Int.zero_add _)
  comp_id _ := GCell.ext' (Int.add_zero _)
  assoc _ _ _ := GCell.ext' (Int.add_assoc _ _ _)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

abbrev gobj (q : ℚ) : GObj := ⟨q⟩

def gCell {a b : GObj} (h : |a.val| ≤ |b.val|) (n : ℤ) : a ⟶ b :=
  GCell.mk h n

@[simp]
theorem deg_comp {a b c : GObj} (f : a ⟶ b) (g : b ⟶ c) :
    GCell.deg (f ≫ g) = GCell.deg f + GCell.deg g :=
  rfl

@[simp]
theorem deg_id (a : GObj) : GCell.deg (𝟙 a) = 0 :=
  rfl

@[simp]
theorem deg_eqToHom {a b : GObj} (p : a = b) : GCell.deg (eqToHom p) = 0 := by
  subst p
  rfl

theorem gObj_ext {a b : GObj} (h : a.val = b.val) : a = b :=
  GObj.ext h

theorem g_heq_of_hom {x y x' y' x'' y'' : GObj} (hx : x' = x'') (hy : y' = y'')
    (F : (x ⟶ y) ⥤ (x' ⟶ y')) (G : (x ⟶ y) ⥤ (x'' ⟶ y''))
    (h : ∀ f, GCell.deg (F.obj f) = GCell.deg (G.obj f)) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun f => GCell.ext' (h f))
    (fun _ _ _ => gle_ext _ _))

theorem g_heq_of_twoCell {x y x' y' : GObj} (hx : x = x') (hy : y = y') {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (hf : GCell.deg f = GCell.deg f') (hg : GCell.deg g = GCell.deg g')
    (φ : f ⟶ g) (ψ : f' ⟶ g') : HEq φ ψ := by
  subst hx hy
  obtain rfl := GCell.ext' hf
  obtain rfl := GCell.ext' hg
  exact heq_of_eq (gle_ext _ _)

def gTensor {x y : GObj} (t : ℚ → ℚ) (ht : ∀ {p q : ℚ}, |p| ≤ |q| → |t p| ≤ |t q|) :
    (x ⟶ y) ⥤ (gobj (t x.val) ⟶ gobj (t y.val)) where
  obj f := GCell.mk (ht (GCell.le f)) (GCell.deg f)
  map η := gTwo (gLe η)
  map_id _ := gle_ext _ _
  map_comp _ _ := gle_ext _ _

def gGray : GrayMonoid GObj where
  tensorObj a b := gobj (a.val * b.val)
  tensorUnit := gobj 1
  tensorObj_assoc _ _ _ := gObj_ext (mul_assoc _ _ _)
  tensorObj_unit_left _ := gObj_ext (one_mul _)
  tensorObj_unit_right _ := gObj_ext (mul_one _)
  leftTensor a _ _ := gTensor (a.val * ·) (abs_mul_le_left _)
  rightTensor b _ _ := gTensor (· * b.val) (abs_mul_le_right _)
  leftTensor_id _ _ := GCell.ext' rfl
  leftTensor_comp _ _ _ _ _ _ := GCell.ext' rfl
  rightTensor_id _ _ := GCell.ext' rfl
  rightTensor_comp _ _ _ _ _ _ := GCell.ext' rfl
  leftTensor_whiskerLeft := by intros; apply gle_ext
  leftTensor_whiskerRight := by intros; apply gle_ext
  rightTensor_whiskerLeft := by intros; apply gle_ext
  rightTensor_whiskerRight := by intros; apply gle_ext
  leftTensor_unit _ _ :=
    g_heq_of_hom (gObj_ext (one_mul _)) (gObj_ext (one_mul _)) _ _ (fun _ => rfl)
  rightTensor_unit _ _ :=
    g_heq_of_hom (gObj_ext (mul_one _)) (gObj_ext (mul_one _)) _ _ (fun _ => rfl)
  leftTensor_tensor _ _ _ _ := g_heq_of_hom (gObj_ext (mul_assoc _ _ _).symm)
    (gObj_ext (mul_assoc _ _ _).symm) _ _ (fun _ => rfl)
  rightTensor_tensor _ _ _ _ := g_heq_of_hom (gObj_ext (mul_assoc _ _ _))
    (gObj_ext (mul_assoc _ _ _)) _ _ (fun _ => rfl)
  leftTensor_rightTensor _ _ _ _ := g_heq_of_hom (gObj_ext (mul_assoc _ _ _).symm)
    (gObj_ext (mul_assoc _ _ _).symm) _ _ (fun _ => rfl)
  interchange _ _ := eqToIso (GCell.ext' (Int.add_comm _ _))
  interchange_naturality_left := by intros; apply gle_ext
  interchange_naturality_right := by intros; apply gle_ext
  interchange_comp_left := by intros; apply gle_ext
  interchange_comp_right := by intros; apply gle_ext
  leftTensor_interchange _ _ _ _ _ _ _ := g_heq_of_twoCell
    (gObj_ext (mul_assoc _ _ _).symm) (gObj_ext (mul_assoc _ _ _).symm) rfl rfl _ _
  rightTensor_interchange _ _ _ _ _ _ _ := g_heq_of_twoCell (gObj_ext (mul_assoc _ _ _))
    (gObj_ext (mul_assoc _ _ _)) rfl rfl _ _
  interchange_middle _ _ _ _ _ _ _ := g_heq_of_twoCell (gObj_ext (mul_assoc _ _ _))
    (gObj_ext (mul_assoc _ _ _)) rfl rfl _ _

def gAdj {a b : GObj} (f : a ⟶ b) (g : b ⟶ a) (hf : GCell.deg f = 0) (hg : GCell.deg g = 0) :
    f ⊣ g where
  unit := gTwo (by
    change (0 : ℤ) ≤ GCell.deg f + GCell.deg g
    omega)
  counit := gTwo (by
    change GCell.deg g + GCell.deg f ≤ 0
    omega)
  left_triangle := gle_ext _ _
  right_triangle := gle_ext _ _

theorem gChain {a b : GObj} (f : a ⟶ b) (g : b ⟶ a) (hf : GCell.deg f = 0)
    (hg : GCell.deg g = 0) : HasAllAdjoints f :=
  HasAllAdjoints.of_chain (fun _ => f) (fun _ => g) (fun _ => gAdj _ _ hf hg) (fun _ => gAdj _ _ hg hf) 0

def gDuality (q : ℚ) (hq : q ≠ 0) : gGray.DualityData (gobj q) (gobj q⁻¹) where
  coev := gCell (by
    show |(1 : ℚ)| ≤ |q * q⁻¹|
    simp [hq]) 0
  ev := gCell (by
    show |q⁻¹ * q| ≤ |(1 : ℚ)|
    simp [hq]) 0
  zigzagLeft := eqToIso (GCell.ext' (by
    simp only [deg_comp, deg_eqToHom, deg_id]
    rfl))
  zigzagRight := eqToIso (GCell.ext' (by
    simp only [deg_comp, deg_eqToHom, deg_id]
    rfl))

theorem g_isFullyDualizable_of_ne_zero {q : ℚ} (hq : q ≠ 0) :
    gGray.IsFullyDualizable (gobj q) :=
  ⟨gobj q⁻¹, gDuality q hq,
    gChain _ (gCell (by
      show |q * q⁻¹| ≤ |(1 : ℚ)|
      simp [hq]) 0) rfl rfl,
    gChain _ (gCell (by
      show |(1 : ℚ)| ≤ |q⁻¹ * q|
      simp [hq]) 0) rfl rfl⟩

theorem g_val_ne_zero_of_isFullyDualizable {x : GObj} (h : gGray.IsFullyDualizable x) :
    x.val ≠ 0 := by
  obtain ⟨y, d, -, -⟩ := h
  have h1 := GCell.le d.coev
  change |(1 : ℚ)| ≤ |x.val * y.val| at h1
  intro h0
  rw [h0, zero_mul, abs_zero, abs_one] at h1
  exact absurd h1 (by norm_num)

theorem g_isFullyDualizable_iff (x : GObj) : gGray.IsFullyDualizable x ↔ x.val ≠ 0 :=
  ⟨g_val_ne_zero_of_isFullyDualizable, fun h => g_isFullyDualizable_of_ne_zero h⟩

def gCoreObj (q : ℚ) (hq : q ≠ 0) : gGray.FullyDualizableCore :=
  ⟨⟨(⟨gobj q, g_isFullyDualizable_of_ne_zero hq⟩ : {x : GObj // gGray.IsFullyDualizable x})⟩⟩

def gCoreCell (p q : ℚ) (hp : p ≠ 0) (hq : q ≠ 0) (h : |p| = |q|) (n : ℤ) :
    gCoreObj p hp ⟶ gCoreObj q hq :=
  ⟨⟨InducedBicategory.mkHom (gCell h.le n), InducedBicategory.mkHom (gCell h.ge (-n)),
    ⟨InducedBicategory.isoMk (eqToIso (GCell.ext' (Int.add_right_neg n).symm))⟩,
    ⟨InducedBicategory.isoMk (eqToIso (GCell.ext' (Int.add_left_neg n)))⟩⟩⟩

theorem g_twoCell_not_isIso :
    ∃ θ : 𝟙 (gobj 1) ⟶ gCell (le_refl _) 1, ¬ IsIso θ := by
  refine ⟨gTwo (by
    change (0 : ℤ) ≤ 1
    omega), fun hθ => ?_⟩
  obtain ⟨k, -, -⟩ := hθ.out
  have h := gLe k
  change (1 : ℤ) ≤ 0 at h
  omega

theorem g_core_isEmpty_twoCell :
    IsEmpty (𝟙 (gCoreObj 1 one_ne_zero) ⟶
      gCoreCell 1 1 one_ne_zero one_ne_zero rfl 1) := by
  constructor
  intro e
  have h := gLe (InducedBicategory.Hom₂.hom e.iso.inv)
  change (1 : ℤ) ≤ 0 at h
  omega

theorem g_core_isEmpty_one_two :
    IsEmpty (gCoreObj 1 one_ne_zero ⟶ gCoreObj 2 two_ne_zero) ∧
      ¬ gGray.IsFullyDualizable (gobj 0) := by
  refine ⟨⟨?_⟩, fun h => g_val_ne_zero_of_isFullyDualizable h rfl⟩
  rintro ⟨⟨f, g, -, -⟩⟩
  have h := GCell.le g.hom
  change |(2 : ℚ)| ≤ |(1 : ℚ)| at h
  norm_num at h

end MoritaCoreExample

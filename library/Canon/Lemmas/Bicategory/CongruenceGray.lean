import Canon.CategoryTheory.Bicategory.Semistrict.Fold
import Mathlib.GroupTheory.Congruence.Basic

/-!
# The semistrict monoidal 2-category of a congruence

Let `Q` be a monoid with a congruence `r`, and let `K` be a commutative monoid. There is a strict
2-category whose objects are the elements of `Q`. There is one 1-morphism between congruent
elements, and none between others. The 2-morphisms between two 1-morphisms are the elements of `K`.
The multiplication of `Q` is a tensor product with identity interchange 2-isomorphisms. The only
1-morphism in the other direction is the chosen adjoint of a 1-morphism.

## Main definitions

* `FurtherNotions.CongruenceGray.monoidal r K`: the semistrict monoidal 2-category.
* `FurtherNotions.CongruenceGray.planarPivotal r K`: the monoidal planar pivotal structure.
-/

open CategoryTheory Bicategory

namespace FurtherNotions.CongruenceGray

variable {Q : Type} [Monoid Q] {r : Con Q} {K : Type}

/-- An object: an element of `Q`. -/
@[ext]
structure Obj (r : Con Q) (K : Type) : Type where
  /-- The element of `Q`. -/
  as : Q

/-- A 1-morphism between congruent objects. -/
structure Hom (x y : Obj r K) : Type where
  rel : r x.as y.as

instance (x y : Obj r K) : Subsingleton (Hom x y) where
  allEq | ⟨_⟩, ⟨_⟩ => rfl

/-- A 2-morphism between two 1-morphisms: an element of `K`. -/
@[ext]
structure Hom₂ {x y : Obj r K} (f g : Hom x y) : Type where
  /-- The element of `K`. -/
  val : K

variable [CommMonoid K]

/-- The category of the 1-morphisms between two objects: 2-morphisms compose by multiplication. -/
instance (x y : Obj r K) : Category (Hom x y) where
  Hom f g := Hom₂ f g
  id _ := ⟨1⟩
  comp η θ := ⟨η.val * θ.val⟩
  id_comp _ := Hom₂.ext (one_mul _)
  comp_id _ := Hom₂.ext (mul_one _)
  assoc _ _ _ := Hom₂.ext (mul_assoc _ _ _)

@[simp]
theorem id_val {x y : Obj r K} (f : Hom x y) : (𝟙 f : f ⟶ f).val = 1 :=
  rfl

@[simp]
theorem comp_val {x y : Obj r K} {f g h : Hom x y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = η.val * θ.val :=
  rfl

@[simp]
theorem eqToHom_val {x y : Obj r K} {f g : Hom x y} (h : f = g) :
    (eqToHom h : f ⟶ g).val = 1 := by
  subst h
  rfl

/-- The composite of two 1-morphisms. -/
def Hom.comp {x y z : Obj r K} (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨r.trans f.rel g.rel⟩

/-- Whiskering on the left keeps the element of `K`. -/
def whiskerL {x y z : Obj r K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) : f.comp g ⟶ f.comp h :=
  Hom₂.mk η.val

/-- Whiskering on the right keeps the element of `K`. -/
def whiskerR {x y z : Obj r K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) : f.comp h ⟶ g.comp h :=
  Hom₂.mk η.val

@[simp]
theorem whiskerL_val {x y z : Obj r K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) :
    (whiskerL f η).val = η.val :=
  rfl

@[simp]
theorem whiskerR_val {x y z : Obj r K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) :
    (whiskerR η h).val = η.val :=
  rfl

/-- The 2-category: 2-morphisms compose by multiplication in both directions. -/
instance : Bicategory (Obj r K) where
  Hom := Hom
  id x := ⟨r.refl x.as⟩
  comp := Hom.comp
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator _ _ _ := eqToIso (Subsingleton.elim _ _)
  leftUnitor _ := eqToIso (Subsingleton.elim _ _)
  rightUnitor _ := eqToIso (Subsingleton.elim _ _)
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact Hom₂.ext (by simp)
  comp_whiskerLeft := by intros; exact Hom₂.ext (by simp)
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact Hom₂.ext (by simp)
  whiskerRight_comp := by intros; exact Hom₂.ext (by simp)
  whisker_assoc := by intros; exact Hom₂.ext (by simp)
  whisker_exchange := by intros; exact Hom₂.ext (mul_comm _ _)
  pentagon := by intros; exact Hom₂.ext (by simp)
  triangle := by intros; exact Hom₂.ext (by simp)

instance (x y : Obj r K) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (Hom x y))

instance : Bicategory.Strict (Obj r K) where
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The element of `K` of a 2-morphism. -/
def elt {x y : Obj r K} {f g : x ⟶ y} (η : f ⟶ g) : K :=
  Hom₂.val η

/-- The 2-morphism of an element of `K` between two 1-morphisms. -/
def cell {x y : Obj r K} (f g : x ⟶ y) (k : K) : f ⟶ g :=
  Hom₂.mk k

theorem elt_injective {x y : Obj r K} {f g : x ⟶ y} {η θ : f ⟶ g} (h : elt η = elt θ) : η = θ :=
  Hom₂.ext h

theorem heq_of_elt_eq {x y x' y' : Obj r K} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') {η : f ⟶ g} {θ : f' ⟶ g'} (h : elt η = elt θ) : HEq η θ := by
  subst hx hy
  obtain rfl : f = f' := Subsingleton.elim _ _
  obtain rfl : g = g' := Subsingleton.elim _ _
  exact heq_of_eq (elt_injective h)

@[simp]
theorem elt_cell {x y : Obj r K} (f g : x ⟶ y) (k : K) : elt (cell f g k) = k :=
  rfl

@[simp]
theorem elt_id {x y : Obj r K} (f : x ⟶ y) : elt (𝟙 f) = 1 :=
  rfl

@[simp]
theorem elt_comp {x y : Obj r K} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    elt (η ≫ θ) = elt η * elt θ :=
  rfl

@[simp]
theorem elt_eqToHom {x y : Obj r K} {f g : x ⟶ y} (h : f = g) : elt (eqToHom h) = 1 :=
  eqToHom_val h

@[simp]
theorem elt_whiskerLeft {x y z : Obj r K} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    elt (f ◁ η) = elt η :=
  rfl

@[simp]
theorem elt_whiskerRight {x y z : Obj r K} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    elt (η ▷ h) = elt η :=
  rfl

@[simp]
theorem elt_associator_hom {w x y z : Obj r K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    elt (α_ f g h).hom = 1 :=
  eqToHom_val _

@[simp]
theorem elt_associator_inv {w x y z : Obj r K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    elt (α_ f g h).inv = 1 :=
  eqToHom_val _

@[simp]
theorem elt_leftUnitor_hom {x y : Obj r K} (f : x ⟶ y) : elt (λ_ f).hom = 1 :=
  eqToHom_val _

@[simp]
theorem elt_leftUnitor_inv {x y : Obj r K} (f : x ⟶ y) : elt (λ_ f).inv = 1 :=
  eqToHom_val _

@[simp]
theorem elt_rightUnitor_hom {x y : Obj r K} (f : x ⟶ y) : elt (ρ_ f).hom = 1 :=
  eqToHom_val _

@[simp]
theorem elt_rightUnitor_inv {x y : Obj r K} (f : x ⟶ y) : elt (ρ_ f).inv = 1 :=
  eqToHom_val _

/-- The invertible 2-morphism of a unit of `K` between two 1-morphisms. -/
def isoOfUnit {x y : Obj r K} (f g : x ⟶ y) (k : Kˣ) : f ≅ g where
  hom := cell f g k
  inv := cell g f (k⁻¹ : Kˣ)
  hom_inv_id := elt_injective (by simp)
  inv_hom_id := elt_injective (by simp)

@[simp]
theorem elt_isoOfUnit_hom {x y : Obj r K} (f g : x ⟶ y) (k : Kˣ) :
    elt (isoOfUnit f g k).hom = k :=
  rfl

@[simp]
theorem elt_isoOfUnit_inv {x y : Obj r K} (f g : x ⟶ y) (k : Kˣ) :
    elt (isoOfUnit f g k).inv = (k⁻¹ : Kˣ) :=
  rfl

/-- The functor between two categories of 1-morphisms that keeps the elements of the 2-morphisms. -/
def keep {x y x' y' : Obj r K} (h : r x.as y.as → r x'.as y'.as) : (x ⟶ y) ⥤ (x' ⟶ y') where
  obj f := Hom.mk (h (Hom.rel f))
  map η := Hom₂.mk (elt η)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem elt_keep_map {x y x' y' : Obj r K} (h : r x.as y.as → r x'.as y'.as) {f g : x ⟶ y}
    (η : f ⟶ g) : elt ((keep h).map η) = elt η :=
  rfl

theorem functor_heq {C : Type*} [Category C] {x y x' y' : Obj r K} (hx : x = x') (hy : y = y')
    (F : C ⥤ (x ⟶ y)) (G : C ⥤ (x' ⟶ y'))
    (h : ∀ {c c' : C} (α : c ⟶ c'), elt (F.map α) = elt (G.map α)) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun c ↦ Subsingleton.elim _ _)
    (fun c c' α ↦ elt_injective (by simp [h α])))

variable (r K) in
/-- The semistrict monoidal 2-category: the tensor product of objects is the multiplication of
`Q`, and the interchange 2-isomorphisms have the element `1`. -/
def monoidal : SemistrictMonoidal (Obj r K) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft x _ _ := keep fun h ↦ r.mul (r.refl x.as) h
  tensorRight x _ _ := keep fun h ↦ r.mul h (r.refl x.as)
  tensorLeft_id _ _ := Subsingleton.elim _ _
  tensorLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  tensorLeft_whiskerLeft := by intros; exact elt_injective (by simp)
  tensorLeft_whiskerRight := by intros; exact elt_injective (by simp)
  tensorRight_id _ _ := Subsingleton.elim _ _
  tensorRight_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  tensorRight_whiskerLeft := by intros; exact elt_injective (by simp)
  tensorRight_whiskerRight := by intros; exact elt_injective (by simp)
  tensorObj_unit_left _ := Obj.ext (one_mul _)
  tensorObj_unit_right _ := Obj.ext (mul_one _)
  tensorObj_assoc _ _ _ := Obj.ext (mul_assoc _ _ _)
  tensorLeft_unit _ _ := functor_heq (Obj.ext (one_mul _)) (Obj.ext (one_mul _)) _ _
    (fun _ ↦ by simp)
  tensorRight_unit _ _ := functor_heq (Obj.ext (mul_one _)) (Obj.ext (mul_one _)) _ _
    (fun _ ↦ by simp)
  tensorLeft_tensorLeft _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ ↦ by simp)
  tensorRight_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) _ _ (fun _ ↦ by simp)
  tensorLeft_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ ↦ by simp)
  interchange _ _ := isoOfUnit _ _ 1
  interchange_id_left _ _ _ _ := elt_injective (by simp)
  interchange_id_right _ _ := elt_injective (by simp)
  interchange_comp_left _ _ _ := elt_injective (by simp)
  interchange_comp_right _ _ _ := elt_injective (by simp)
  interchange_naturality_left _ _ := elt_injective (by simp)
  interchange_naturality_right {_ _ _ _} _ {_ _} _ := elt_injective (by simp)
  interchange_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp)
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp)
  interchange_tensorRight _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) (by simp)

@[simp]
theorem monoidal_tensorObj_as (x y : Obj r K) : ((monoidal r K).tensorObj x y).as = x.as * y.as :=
  rfl

@[simp]
theorem monoidal_tensorUnit_as : ((monoidal r K).tensorUnit : Obj r K).as = 1 :=
  rfl

@[simp]
theorem elt_monoidal_tensorLeft_map (x : Obj r K) {y z : Obj r K} {f g : y ⟶ z} (η : f ⟶ g) :
    elt (((monoidal r K).tensorLeft x).map η) = elt η :=
  rfl

@[simp]
theorem elt_monoidal_tensorRight_map (y : Obj r K) {x z : Obj r K} {f g : x ⟶ z} (η : f ⟶ g) :
    elt (((monoidal r K).tensorRight y).map η) = elt η :=
  rfl

@[simp]
theorem elt_monoidal_interchange_hom {x x' y y' : Obj r K} (f : x ⟶ x') (g : y ⟶ y') :
    elt ((monoidal r K).interchange f g).hom = 1 :=
  rfl

@[simp]
theorem elt_monoidal_interchange_inv {x x' y y' : Obj r K} (f : x ⟶ x') (g : y ⟶ y') :
    elt ((monoidal r K).interchange f g).inv = 1 :=
  congrArg Units.val (inv_one : (1 : Kˣ)⁻¹ = 1)

@[simp]
theorem elt_conjugateEquiv {x y : Obj r K} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    elt (conjugateEquiv adj₁ adj₂ α) = elt adj₂.unit * elt α * elt adj₁.counit := by
  rw [conjugateEquiv_apply']
  simp [mul_assoc]

/-- The adjunction of two opposite 1-morphisms with the unit `1` and the counit `1`. -/
def adjOne {x y : Obj r K} (f : x ⟶ y) (g : y ⟶ x) : f ⊣ g where
  unit := cell _ _ 1
  counit := cell _ _ 1
  left_triangle := elt_injective (by simp [leftZigzag, bicategoricalComp])
  right_triangle := elt_injective (by simp [rightZigzag, bicategoricalComp])

@[simp]
theorem elt_adjOne_unit {x y : Obj r K} (f : x ⟶ y) (g : y ⟶ x) : elt (adjOne f g).unit = 1 :=
  rfl

@[simp]
theorem elt_adjOne_counit {x y : Obj r K} (f : x ⟶ y) (g : y ⟶ x) : elt (adjOne f g).counit = 1 :=
  rfl

/-- The 1-morphism in the other direction. -/
def rev {x y : Obj r K} (f : x ⟶ y) : y ⟶ x :=
  Hom.mk (r.symm (Hom.rel f))

variable (r K) in
/-- The monoidal planar pivotal structure, with the unit `1` and the counit `1`. -/
def planarPivotal : (monoidal r K).PlanarPivotal where
  dual f := rev f
  adj f := adjOne f (rev f)
  dual_id _ := Subsingleton.elim _ _
  dual_comp _ _ := Subsingleton.elim _ _
  unit_id _ := elt_injective (by simp [Bicategory.Adjunction.id])
  counit_id _ := elt_injective (by simp [Bicategory.Adjunction.id])
  unit_comp _ _ := elt_injective (by simp [Bicategory.Adjunction.comp, bicategoricalComp])
  counit_comp _ _ := elt_injective (by simp [Bicategory.Adjunction.comp, bicategoricalComp])
  dual_dual _ := Subsingleton.elim _ _
  mate_eq α := by
    rw [Equiv.eq_symm_apply]
    exact elt_injective (by simp)
  dual_tensorLeft _ _ _ _ := Subsingleton.elim _ _
  dual_tensorRight _ _ _ _ := Subsingleton.elim _ _
  unit_tensorLeft _ _ _ _ := elt_injective (by simp)
  counit_tensorLeft _ _ _ _ := elt_injective (by simp)
  unit_tensorRight _ _ _ _ := elt_injective (by simp)
  counit_tensorRight _ _ _ _ := elt_injective (by simp)

@[simp]
theorem elt_planarPivotal_adj_unit {x y : Obj r K} (f : x ⟶ y) :
    elt ((planarPivotal r K).adj f).unit = 1 :=
  rfl

@[simp]
theorem elt_planarPivotal_adj_counit {x y : Obj r K} (f : x ⟶ y) :
    elt ((planarPivotal r K).adj f).counit = 1 :=
  rfl

@[simp]
theorem elt_rightMateMap (d : Obj r K → Obj r K)
    (i : ∀ x : Obj r K, (monoidal r K).tensorUnit ⟶ (monoidal r K).tensorObj (d x) x)
    (e : ∀ x : Obj r K, (monoidal r K).tensorObj x (d x) ⟶ (monoidal r K).tensorUnit)
    {x y : Obj r K} {g h : x ⟶ y} (α : g ⟶ h) :
    elt (SemistrictMonoidal.rightMateMap (monoidal r K) d i e α) = elt α :=
  rfl

end FurtherNotions.CongruenceGray

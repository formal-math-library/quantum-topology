/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.SignDeloop

/-!
# The sign 2-category as a semistrict monoidal pivotal 2-category

The 2-category `SignDeloop.Obj` of the sign action of `ℤ/2` on `ℤ/3` carries the pivotal
structure `SignDeloop.pivotal` on the Gray monoid `SignDeloop.monoidal`. This file puts on the
same 2-category a semistrict monoidal structure, a monoidal planar pivotal structure and a
pivotal structure in the sense of `SemistrictMonoidal.Pivotal`, with the same ingredients: the
left and right tensor products by an object are those of `SignDeloop.tensor`, the chosen
adjunctions are those of `SignDeloop.planarPivotal`, and the dual objects and the folds are those
of `SignDeloop.pair`.

## Main definitions

* `CategoryTheory.Bicategory.SignDeloop.semistrict`: the semistrict monoidal structure.
* `CategoryTheory.Bicategory.SignDeloop.semistrictPlanar`: its monoidal planar pivotal structure.
* `CategoryTheory.Bicategory.SignDeloop.semistrictPivotal`: its pivotal structure.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SignDeloop

open DiscDeloop SemistrictMonoidal

/-- Functors into categories of 1-morphisms between equal objects, with the same values on
2-morphisms, are equal. -/
theorem functor_heq {C : Type*} [Category C] {x y x' y' : Obj} (hx : x = x') (hy : y = y')
    (F : C ⥤ (x ⟶ y)) (G : C ⥤ (x' ⟶ y'))
    (hmap : ∀ {c c' : C} (α : c ⟶ c'), val (ZMod 3) (F.map α) = val (ZMod 3) (G.map α)) :
    HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun c => cell_eq _ _)
    (fun c c' α => val_injective (by simp [hmap α])))

/-- 2-morphisms with the same value, between 1-morphisms between equal objects, are equal. -/
theorem heq_of_val_eq {x y x' y' : Obj} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') {η : f ⟶ g} {θ : f' ⟶ g'} (h : val (ZMod 3) η = val (ZMod 3) θ) : HEq η θ := by
  subst hx hy
  obtain rfl := cell_eq f f'
  obtain rfl := cell_eq g g'
  exact heq_of_eq (val_injective h)

/-- The tensor product of two objects is their sum. -/
@[simp]
theorem tensor_obj_pt (p : Obj × Obj) : (tensor.obj p).pt = p.1.pt + p.2.pt :=
  rfl

/-- The left tensor product by an object `A`: the tensor product `SignDeloop.tensor` with the
identities of `A` in the first argument. -/
def tensorL (A : Obj) {X Y : Obj} : (X ⟶ Y) ⥤ (tensor.obj (A, X) ⟶ tensor.obj (A, Y)) where
  obj f := tensor.map (𝟙 A ×ₘ f)
  map {f g} η := tensor.map₂ (f := 𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ g) (𝟙 (𝟙 A) ×ₘ η)
  map_id _ := val_injective (by simp)
  map_comp _ _ := val_injective (by simp)

/-- The right tensor product by an object `A`: the tensor product `SignDeloop.tensor` with the
identities of `A` in the second argument. -/
def tensorR (A : Obj) {X Y : Obj} : (X ⟶ Y) ⥤ (tensor.obj (X, A) ⟶ tensor.obj (Y, A)) where
  obj f := tensor.map (f ×ₘ 𝟙 A)
  map {f g} η := tensor.map₂ (f := f ×ₘ 𝟙 A) (g := g ×ₘ 𝟙 A) (η ×ₘ 𝟙 (𝟙 A))
  map_id _ := val_injective (by simp)
  map_comp _ _ := val_injective (by simp [act_add])

/-- The left tensor product by an object keeps the value of a 2-morphism. -/
@[simp]
theorem val_tensorL_map (A : Obj) {X Y : Obj} {f g : X ⟶ Y} (η : f ⟶ g) :
    val (ZMod 3) ((tensorL A).map η) = val (ZMod 3) η := by
  show act X.pt 0 + val (ZMod 3) η = _
  rw [act_zero_right, zero_add]

/-- The right tensor product by an object `A` lets `A` act on the value of a 2-morphism. -/
@[simp]
theorem val_tensorR_map (A : Obj) {X Y : Obj} {f g : X ⟶ Y} (η : f ⟶ g) :
    val (ZMod 3) ((tensorR A).map η) = act A.pt (val (ZMod 3) η) := by
  show act A.pt (val (ZMod 3) η) + 0 = _
  rw [add_zero]

/-- The semistrict monoidal structure on the sign 2-category: the tensor product of objects is
the sum of `ℤ/2`, the left and right tensor products by an object are those of
`SignDeloop.tensor`, and the interchange 2-isomorphisms are `0`. -/
def semistrict : SemistrictMonoidal Obj where
  tensorObj A X := tensor.obj (A, X)
  tensorUnit := ⟨0⟩
  tensorLeft A _ _ := tensorL A
  tensorRight A _ _ := tensorR A
  tensorLeft_id _ _ := cell_eq _ _
  tensorLeft_comp _ _ _ _ _ _ := cell_eq _ _
  tensorLeft_whiskerLeft := by intros; exact val_injective (by simp)
  tensorLeft_whiskerRight := by intros; exact val_injective (by simp)
  tensorRight_id _ _ := cell_eq _ _
  tensorRight_comp _ _ _ _ _ _ := cell_eq _ _
  tensorRight_whiskerLeft := by intros; exact val_injective (by simp)
  tensorRight_whiskerRight := by intros; exact val_injective (by simp)
  tensorObj_unit_left _ := DiscDeloop.ext (zero_add _)
  tensorObj_unit_right _ := DiscDeloop.ext (add_zero _)
  tensorObj_assoc _ _ _ := DiscDeloop.ext (add_assoc _ _ _)
  tensorLeft_unit _ _ := functor_heq (DiscDeloop.ext (zero_add _)) (DiscDeloop.ext (zero_add _))
    _ _ (fun _ => by simp)
  tensorRight_unit _ _ := functor_heq (DiscDeloop.ext (add_zero _)) (DiscDeloop.ext (add_zero _))
    _ _ (fun _ => by simp [act_zero_left])
  tensorLeft_tensorLeft _ _ _ _ := functor_heq (DiscDeloop.ext (add_assoc _ _ _).symm)
    (DiscDeloop.ext (add_assoc _ _ _).symm) _ _ (fun _ => by simp)
  tensorRight_tensorRight _ _ _ _ := functor_heq (DiscDeloop.ext (add_assoc _ _ _))
    (DiscDeloop.ext (add_assoc _ _ _)) _ _ (fun _ => by simp [act_act])
  tensorLeft_tensorRight _ _ _ _ := functor_heq (DiscDeloop.ext (add_assoc _ _ _).symm)
    (DiscDeloop.ext (add_assoc _ _ _).symm) _ _ (fun _ => by simp)
  interchange _ _ := isoOf 0
  interchange_id_left _ _ _ _ := val_injective (by simp)
  interchange_id_right _ _ := val_injective (by simp)
  interchange_comp_left _ _ _ := val_injective (by simp)
  interchange_comp_right _ _ _ := val_injective (by simp)
  interchange_naturality_left {_ _ X X' _ _} α g := val_injective (by
    simp [show X = X' from g.eq])
  interchange_naturality_right := by intros; exact val_injective (by simp)
  interchange_tensorLeft _ _ _ _ _ _ _ := heq_of_val_eq (DiscDeloop.ext (add_assoc _ _ _))
    (DiscDeloop.ext (add_assoc _ _ _)) (by simp)
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := heq_of_val_eq
    (DiscDeloop.ext (add_assoc _ _ _)) (DiscDeloop.ext (add_assoc _ _ _)) (by simp)
  interchange_tensorRight _ _ _ _ _ _ _ := heq_of_val_eq (DiscDeloop.ext (add_assoc _ _ _).symm)
    (DiscDeloop.ext (add_assoc _ _ _).symm) (by simp)

/-- The left tensor product of `semistrict` keeps the value of a 2-morphism. -/
@[simp]
theorem val_semistrict_tensorLeft_map (A : Obj) {X Y : Obj} {f g : X ⟶ Y} (η : f ⟶ g) :
    val (ZMod 3) ((semistrict.tensorLeft A).map η) = val (ZMod 3) η :=
  val_tensorL_map A η

/-- The right tensor product of `semistrict` by an object `A` lets `A` act on the value of a
2-morphism. -/
@[simp]
theorem val_semistrict_tensorRight_map (A : Obj) {X Y : Obj} {f g : X ⟶ Y} (η : f ⟶ g) :
    val (ZMod 3) ((semistrict.tensorRight A).map η) = act A.pt (val (ZMod 3) η) :=
  val_tensorR_map A η

/-- The interchange 2-isomorphisms of `semistrict` have the value `0`. -/
@[simp]
theorem val_semistrict_interchange_hom {A A' X X' : Obj} (f : A ⟶ A') (g : X ⟶ X') :
    val (ZMod 3) (semistrict.interchange f g).hom = 0 :=
  rfl

/-- The units of the chosen adjunctions have the value `0`. -/
@[simp]
theorem val_planarPivotal_unit {a b : Obj} (f : a ⟶ b) :
    val (ZMod 3) (planarPivotal.adj f).unit = 0 :=
  rfl

/-- The counits of the chosen adjunctions have the value `0`. -/
@[simp]
theorem val_planarPivotal_counit {a b : Obj} (f : a ⟶ b) :
    val (ZMod 3) (planarPivotal.adj f).counit = 0 :=
  rfl

/-- The mate of a 2-morphism under the chosen adjunctions has the same value. -/
@[simp]
theorem val_conjugateEquiv {a b : Obj} {f g : a ⟶ b} (α : g ⟶ f) :
    val (ZMod 3) (conjugateEquiv (planarPivotal.adj f) (planarPivotal.adj g) α) =
      val (ZMod 3) α := by
  rw [conjugateEquiv_apply']
  simp

/-- The monoidal planar pivotal structure on `semistrict`: the chosen adjunctions are those of
`SignDeloop.planarPivotal`. -/
def semistrictPlanar : semistrict.PlanarPivotal where
  toPlanarPivotal := planarPivotal
  dual_tensorLeft _ _ _ _ := cell_eq _ _
  dual_tensorRight _ _ _ _ := cell_eq _ _
  unit_tensorLeft _ _ _ _ := val_injective (by simp)
  counit_tensorLeft _ _ _ _ := val_injective (by simp)
  unit_tensorRight _ _ _ _ := val_injective (by simp)
  counit_tensorRight _ _ _ _ := val_injective (by simp)

/-- The chosen adjunctions of `semistrictPlanar` are those of `SignDeloop.planarPivotal`. -/
theorem semistrictPlanar_toPlanarPivotal : semistrictPlanar.toPlanarPivotal = planarPivotal :=
  rfl

/-- The units of the chosen adjunctions of `semistrictPlanar` have the value `0`. -/
@[simp]
theorem val_semistrictPlanar_unit {a b : Obj} (f : a ⟶ b) :
    val (ZMod 3) (semistrictPlanar.adj f).unit = 0 :=
  rfl

/-- The counits of the chosen adjunctions of `semistrictPlanar` have the value `0`. -/
@[simp]
theorem val_semistrictPlanar_counit {a b : Obj} (f : a ⟶ b) :
    val (ZMod 3) (semistrictPlanar.adj f).counit = 0 :=
  rfl

/-- The mate of a 2-morphism under the chosen adjunctions of `semistrictPlanar` has the same
value. -/
@[simp]
theorem val_semistrictPlanar_conjugateEquiv {a b : Obj} {f g : a ⟶ b} (α : g ⟶ f) :
    val (ZMod 3) (conjugateEquiv (semistrictPlanar.adj f) (semistrictPlanar.adj g) α) =
      val (ZMod 3) α :=
  val_conjugateEquiv α

/-- The dual object of `A`: its negative, the right object of the dual pair
`SignDeloop.pair A`. -/
def dualS (A : Obj) : Obj :=
  (pair A).right

/-- The fold `i_A` from the unit object to `A# ⊠ A`: the coevaluation of the dual pair
`SignDeloop.pair A`. -/
def coevS (A : Obj) : semistrict.tensorUnit ⟶ semistrict.tensorObj (dualS A) A :=
  (pair A).coev

/-- The fold `e_A` from `A ⊠ A#` to the unit object: the evaluation of the dual pair
`SignDeloop.pair A`. -/
def evS (A : Obj) : semistrict.tensorObj A (dualS A) ⟶ semistrict.tensorUnit :=
  (pair A).ev

/-- The dual object of `A` is `-A`. -/
@[simp]
theorem dualS_pt (A : Obj) : (dualS A).pt = -A.pt :=
  rfl

/-- The pivotal structure on `semistrictPlanar`: the dual objects and the folds are those of the
dual pairs `SignDeloop.pair`, and the cusps are `0`. -/
def semistrictPivotal : Pivotal semistrictPlanar where
  dualObj := dualS
  coev := coevS
  ev := evS
  cuspC _ := isoOf 0
  cuspD _ := isoOf 0
  swallowtail_ev _ := ⟨cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, val_injective (by simp)⟩
  swallowtail_coev _ :=
    ⟨cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, val_injective (by simp)⟩
  dualObj_unit := DiscDeloop.ext neg_zero
  dualObj_tensorObj _ _ := DiscDeloop.ext (neg_add_rev _ _)
  coev_unit := cell_eq _ _
  ev_unit := cell_eq _ _
  coev_tensorObj _ _ := cell_eq _ _
  ev_tensorObj _ _ := cell_eq _ _
  cuspC_unit := ⟨cell_eq _ _, val_injective (by simp)⟩
  cuspD_unit := ⟨cell_eq _ _, val_injective (by simp)⟩
  cuspC_tensorObj _ _ := ⟨cell_eq _ _, cell_eq _ _, cell_eq _ _, val_injective (by simp)⟩
  cuspD_tensorObj _ _ := ⟨cell_eq _ _, cell_eq _ _, cell_eq _ _, val_injective (by simp)⟩
  dualObj_dualObj _ := DiscDeloop.ext (neg_neg _)
  dual_ev _ := cell_eq _ _
  mate_cuspD _ := ⟨cell_eq _ _, cell_eq _ _, val_injective (by simp)⟩
  twist_eq _ :=
    ⟨cell 0, cell 0, cell_eq _ _, cell_eq _ _,
      ⟨cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _,
        val_injective (by simp [rightMateMap])⟩,
      ⟨cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _, cell_eq _ _,
        val_injective (by simp [rightMateMap])⟩,
      val_injective (by simp)⟩

end CategoryTheory.Bicategory.SignDeloop

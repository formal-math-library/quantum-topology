import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.ActionDeloop
import Canon.Lemmas.Bicategory.BandedDeloop
import Canon.Lemmas.Bicategory.GrayInterchange
import Canon.Lemmas.Bicategory.OrderedMonoidGray
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for semistrict monoidal 2-categories

The examples are Gray monoids of four kinds.

* The delooping of a braided category of lines: the banded delooping has one object, the
  elements of a commutative monoid `A` as 1-morphisms and scalars as 2-morphisms, and a
  bicharacter `c` of `A` is the interchange 2-isomorphism.  For `c (m, n) = 2 ^ (m * n)` on the
  integers the interchange 2-isomorphism `φ_{1,1}` is `2`; it is not an identity.
* The same 2-category with 2-morphisms between different 1-morphisms, on which the laws of
  naturality of the interchange 2-isomorphisms have content.
* A strict monoidal category as a 2-category with identity 2-morphisms only: the monotone maps
  of the natural numbers under composition and the pointwise order, whose tensor product of
  objects is not commutative.
* The ranks: the objects are the natural numbers, multiplied as tensor product, the 1-morphisms
  are degrees and the 2-morphisms scalars.  As with determinants of tensor products of vector
  spaces, an object multiplies degrees by its rank and raises scalars to this power.

The general tests say that the structure has the same content as the structure
`CategoryTheory.Bicategory.GrayMonoid`, whose interchange 2-isomorphisms go the other way: every
Gray monoid of that form gives a semistrict monoidal 2-category, every semistrict monoidal
2-category arises so from exactly one, and the law C3 on identity 1-morphisms follows there from
the laws of composition.  It follows that the 1-endomorphisms of the identity object commute up
to a 2-isomorphism; the locally discrete 2-category of a group that is not commutative has no
semistrict monoidal structure.

The laws are tested in value form on the banded delooping: for every semistrict monoidal
structure on it the tensor products keep the elements of 1- and 2-morphisms, and the elements
of the interchange 2-isomorphisms are multiplicative in each argument, are `1` at an identity
1-morphism, and depend only on the bands of their arguments.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidalSanity

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The semistrict monoidal 2-category of a Gray monoid in the form of
`CategoryTheory.Bicategory.GrayMonoid`: it has the same tensor products, and its interchange
2-isomorphisms are the inverses of those of the Gray monoid. -/
def ofGrayMonoid (G : GrayMonoid B) : SemistrictMonoidal B where
  tensorObj := G.tensorObj
  tensorUnit := G.tensorUnit
  tensorLeft A := G.leftTensor A
  tensorRight A := G.rightTensor A
  tensorLeft_id := G.leftTensor_id
  tensorLeft_comp := G.leftTensor_comp
  tensorLeft_whiskerLeft := G.leftTensor_whiskerLeft
  tensorLeft_whiskerRight := G.leftTensor_whiskerRight
  tensorRight_id := G.rightTensor_id
  tensorRight_comp := G.rightTensor_comp
  tensorRight_whiskerLeft := G.rightTensor_whiskerLeft
  tensorRight_whiskerRight := G.rightTensor_whiskerRight
  tensorObj_unit_left := G.tensorObj_unit_left
  tensorObj_unit_right := G.tensorObj_unit_right
  tensorObj_assoc := G.tensorObj_assoc
  tensorLeft_unit := G.leftTensor_unit
  tensorRight_unit := G.rightTensor_unit
  tensorLeft_tensorLeft := G.leftTensor_tensor
  tensorRight_tensorRight := G.rightTensor_tensor
  tensorLeft_tensorRight := G.leftTensor_rightTensor
  interchange f g := (G.interchange f g).symm
  interchange_id_left A _ _ g := G.interchange_id_left_inv A g
  interchange_id_right f X := G.interchange_id_right_inv f X
  interchange_comp_left := G.interchange_inv_comp_left
  interchange_comp_right := G.interchange_inv_comp_right
  interchange_naturality_left := G.interchange_inv_naturality_left
  interchange_naturality_right := G.interchange_inv_naturality_right
  interchange_tensorLeft A _ _ _ _ g h := (G.leftTensor_interchange_inv A g h).symm
  interchange_tensorRight_tensorLeft X _ _ _ _ f h := G.interchange_middle_inv X f h
  interchange_tensorRight C _ _ _ _ f g := (G.rightTensor_interchange_inv C f g).symm

/-- The semistrict monoidal 2-categories on `B` are the Gray monoids on `B` in the form of
`CategoryTheory.Bicategory.GrayMonoid`: every semistrict monoidal 2-category comes from exactly
one Gray monoid with the same tensor products and the inverse interchange 2-isomorphisms. -/
theorem ofGrayMonoid_bijective :
    Function.Bijective (ofGrayMonoid : GrayMonoid B → SemistrictMonoidal B) := by
  let toGray : SemistrictMonoidal B → GrayMonoid B := fun M =>
    { tensorObj := M.tensorObj
      tensorUnit := M.tensorUnit
      tensorObj_assoc := M.tensorObj_assoc
      tensorObj_unit_left := M.tensorObj_unit_left
      tensorObj_unit_right := M.tensorObj_unit_right
      leftTensor := fun A => M.tensorLeft A
      rightTensor := fun A => M.tensorRight A
      leftTensor_id := M.tensorLeft_id
      leftTensor_comp := M.tensorLeft_comp
      rightTensor_id := M.tensorRight_id
      rightTensor_comp := M.tensorRight_comp
      leftTensor_whiskerLeft := M.tensorLeft_whiskerLeft
      leftTensor_whiskerRight := M.tensorLeft_whiskerRight
      rightTensor_whiskerLeft := M.tensorRight_whiskerLeft
      rightTensor_whiskerRight := M.tensorRight_whiskerRight
      leftTensor_unit := M.tensorLeft_unit
      rightTensor_unit := M.tensorRight_unit
      leftTensor_tensor := M.tensorLeft_tensorLeft
      rightTensor_tensor := M.tensorRight_tensorRight
      leftTensor_rightTensor := M.tensorLeft_tensorRight
      interchange := fun f g => (M.interchange f g).symm
      interchange_naturality_left := fun α g => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (M.interchange_naturality_left α g).symm
      interchange_naturality_right := fun f _ _ β => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (M.interchange_naturality_right f β).symm
      interchange_comp_left := fun f f' g => by
        rw [Iso.symm_hom, ← cancel_epi (M.interchange (f ≫ f') g).hom, Iso.hom_inv_id,
          M.interchange_comp_left]
        simp
      interchange_comp_right := fun f g g' => by
        rw [Iso.symm_hom, ← cancel_epi (M.interchange f (g ≫ g')).hom, Iso.hom_inv_id,
          M.interchange_comp_right]
        simp
      leftTensor_interchange := fun c {a a' b b'} f g => by
        have hL := fun (A A' : B) {X Y : B} (k : X ⟶ Y) =>
          obj_heq_of_heq (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm
            (M.tensorLeft_tensorLeft A A' X Y) k
        have hLR := fun (A A' : B) {X Y : B} (k : X ⟶ Y) =>
          obj_heq_of_heq (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm
            (M.tensorLeft_tensorRight A A' X Y) k
        refine (inv_heq_of_hom_heq (M.tensorObj_assoc c a b) (M.tensorObj_assoc c a' b') ?_ ?_
          (M.interchange ((M.tensorLeft c).obj f) g) ((M.tensorLeft c).mapIso (M.interchange f g))
          (M.interchange_tensorLeft c f g)).symm
        · rw [M.tensorLeft_comp]
          exact comp_heq_comp (M.tensorObj_assoc c a b) (M.tensorObj_assoc c a b')
            (M.tensorObj_assoc c a' b') (hL c a g).symm (hLR c b' f).symm
        · rw [M.tensorLeft_comp]
          exact comp_heq_comp (M.tensorObj_assoc c a b) (M.tensorObj_assoc c a' b)
            (M.tensorObj_assoc c a' b') (hLR c b f).symm (hL c a' g).symm
      rightTensor_interchange := fun c {a a' b b'} f g => by
        have hR := fun (A A' : B) {X Y : B} (k : X ⟶ Y) =>
          obj_heq_of_heq (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')
            (M.tensorRight_tensorRight A A' X Y) k
        have hLR := fun (A A' : B) {X Y : B} (k : X ⟶ Y) =>
          obj_heq_of_heq (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm
            (M.tensorLeft_tensorRight A A' X Y) k
        refine (inv_heq_of_hom_heq (M.tensorObj_assoc a b c).symm (M.tensorObj_assoc a' b' c).symm
          ?_ ?_ (M.interchange f ((M.tensorRight c).obj g))
          ((M.tensorRight c).mapIso (M.interchange f g)) (M.interchange_tensorRight c f g)).symm
        · rw [M.tensorRight_comp]
          exact comp_heq_comp (M.tensorObj_assoc a b c).symm (M.tensorObj_assoc a b' c).symm
            (M.tensorObj_assoc a' b' c).symm (hLR a c g) (hR b' c f).symm
        · rw [M.tensorRight_comp]
          exact comp_heq_comp (M.tensorObj_assoc a b c).symm (M.tensorObj_assoc a' b c).symm
            (M.tensorObj_assoc a' b' c).symm (hR b c f).symm (hLR a' c g)
      interchange_middle := fun c {a a' b b'} f g => by
        have hL := fun (A A' : B) {X Y : B} (k : X ⟶ Y) =>
          obj_heq_of_heq (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm
            (M.tensorLeft_tensorLeft A A' X Y) k
        have hR := fun (A A' : B) {X Y : B} (k : X ⟶ Y) =>
          obj_heq_of_heq (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')
            (M.tensorRight_tensorRight A A' X Y) k
        refine inv_heq_of_hom_heq (M.tensorObj_assoc a c b) (M.tensorObj_assoc a' c b') ?_ ?_
          (M.interchange ((M.tensorRight c).obj f) g) (M.interchange f ((M.tensorLeft c).obj g))
          (M.interchange_tensorRight_tensorLeft c f g)
        · exact comp_heq_comp (M.tensorObj_assoc a c b) (M.tensorObj_assoc a c b')
            (M.tensorObj_assoc a' c b') (hL a c g).symm (hR c b' f)
        · exact comp_heq_comp (M.tensorObj_assoc a c b) (M.tensorObj_assoc a' c b)
            (M.tensorObj_assoc a' c b') (hR c b f) (hL a' c g).symm }
  exact ⟨Function.LeftInverse.injective (g := toGray) fun _ => rfl,
    Function.RightInverse.surjective (g := toGray) fun _ => rfl⟩

/-- Law C6 for the inverse interchange 2-isomorphisms: tensoring with a further object `A` on the
left, in the middle and on the right changes them as it should. -/
theorem interchange_inv_tensor (M : SemistrictMonoidal B) (A : B) {X X' Y Y' : B} (g : X ⟶ X')
    (h : Y ⟶ Y') :
    HEq (M.interchange ((M.tensorLeft A).obj g) h).inv
        ((M.tensorLeft A).map (M.interchange g h).inv) ∧
      HEq (M.interchange ((M.tensorRight A).obj g) h).inv
        (M.interchange g ((M.tensorLeft A).obj h)).inv ∧
      HEq (M.interchange g ((M.tensorRight A).obj h)).inv
        ((M.tensorRight A).map (M.interchange g h).inv) := by
  obtain ⟨G, rfl⟩ := ofGrayMonoid_bijective.2 M
  exact ⟨(G.leftTensor_interchange A g h).symm, G.interchange_middle A g h,
    (G.rightTensor_interchange A g h).symm⟩

/-- The interchange 2-isomorphisms of equal 1-morphisms are equal. -/
theorem interchange_heq_interchange (M : SemistrictMonoidal B) {A A' X X' C C' Y Y' : B}
    {f : A ⟶ A'} {g : X ⟶ X'} {h : C ⟶ C'} {k : Y ⟶ Y'} (hA : A = C) (hA' : A' = C') (hX : X = Y)
    (hX' : X' = Y') (hf : HEq f h) (hg : HEq g k) :
    HEq (M.interchange f g).hom (M.interchange h k).hom := by
  subst hA hA' hX hX'
  rw [eq_of_heq hf, eq_of_heq hg]

/-- An object `C` that commutes with all objects and with two 1-morphisms `f` and `g` commutes with
their interchange 2-isomorphism: `C ⊗ φ_{f, g} = φ_{f, g} ⊗ C`. -/
theorem tensorLeft_interchange_heq_tensorRight (M : SemistrictMonoidal B) (C : B)
    (hC : ∀ A, M.tensorObj C A = M.tensorObj A C) {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X')
    (hf : HEq ((M.tensorLeft C).obj f) ((M.tensorRight C).obj f))
    (hg : HEq ((M.tensorLeft C).obj g) ((M.tensorRight C).obj g)) :
    HEq ((M.tensorLeft C).map (M.interchange f g).hom)
      ((M.tensorRight C).map (M.interchange f g).hom) :=
  (M.interchange_tensorLeft C f g).symm.trans <|
    (interchange_heq_interchange M (hC A) (hC A') rfl rfl hf HEq.rfl).trans <|
    (M.interchange_tensorRight_tensorLeft C f g).trans <|
    (interchange_heq_interchange M rfl rfl (hC X) (hC X') HEq.rfl hg).trans <|
    M.interchange_tensorRight C f g

/-- In a semistrict monoidal 2-category two 1-endomorphisms of the identity object commute up to
a 2-isomorphism. -/
theorem nonempty_comp_iso_comp (M : SemistrictMonoidal B) (f g : M.tensorUnit ⟶ M.tensorUnit) :
    Nonempty (f ≫ g ≅ g ≫ f) := by
  obtain ⟨G, rfl⟩ := ofGrayMonoid_bijective.2 M
  exact ⟨G.endUnitBraiding f g⟩

end General

section Banded

open BandedDeloop

/-- Law C2 on the banded delooping: for every semistrict monoidal structure the left tensor
product by the object keeps the element of a 1-morphism. -/
theorem tensorLeft_obj_elt {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K]
    (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) (x : Obj p K) {y z : Obj p K} (f : y ⟶ z) :
    Hom.elt ((M.tensorLeft x).obj f) = Hom.elt f :=
  elt₁_eq_of_heq (obj_heq_of_heq rfl rfl (M.tensorLeft_unit y z) f)

/-- Law C2 on the banded delooping: for every semistrict monoidal structure the right tensor
product by the object keeps the element of a 1-morphism. -/
theorem tensorRight_obj_elt {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K]
    (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) (x : Obj p K) {y z : Obj p K} (f : y ⟶ z) :
    Hom.elt ((M.tensorRight x).obj f) = Hom.elt f :=
  elt₁_eq_of_heq (obj_heq_of_heq rfl rfl (M.tensorRight_unit y z) f)

/-- Law C2 on the banded delooping: for every semistrict monoidal structure the left tensor
product by the object keeps the element of a 2-morphism. -/
theorem tensorLeft_map_elt {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K]
    (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) (x : Obj p K) {y z : Obj p K} {f g : y ⟶ z}
    (η : f ⟶ g) : Hom₂.elt ((M.tensorLeft x).map η) = Hom₂.elt η :=
  elt_eq_of_heq (tensorLeft_obj_elt p M x f) (tensorLeft_obj_elt p M x g)
    (map_heq_of_heq rfl rfl (M.tensorLeft_unit y z) η)

/-- Law C2 on the banded delooping: for every semistrict monoidal structure the right tensor
product by the object keeps the element of a 2-morphism. -/
theorem tensorRight_map_elt {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K]
    (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) (x : Obj p K) {y z : Obj p K} {f g : y ⟶ z}
    (η : f ⟶ g) : Hom₂.elt ((M.tensorRight x).map η) = Hom₂.elt η :=
  elt_eq_of_heq (tensorRight_obj_elt p M x f) (tensorRight_obj_elt p M x g)
    (map_heq_of_heq rfl rfl (M.tensorRight_unit y z) η)

/-- Law C3 on the banded delooping: the interchange 2-isomorphism of an identity 1-morphism
with a 1-morphism has the element `1`. -/
theorem interchange_elt_id_left {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K]
    (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) (x : Obj p K) {y y' : Obj p K} (g : y ⟶ y') :
    Hom₂.elt (M.interchange (𝟙 x) g).hom = 1 := by
  rw [M.interchange_id_left, eqToHom_elt]

/-- Law C3 on the banded delooping: the interchange 2-isomorphism of a 1-morphism with an
identity 1-morphism has the element `1`. -/
theorem interchange_elt_id_right {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K]
    (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) {x x' : Obj p K} (f : x ⟶ x') (y : Obj p K) :
    Hom₂.elt (M.interchange f (𝟙 y)).hom = 1 := by
  rw [M.interchange_id_right, eqToHom_elt]

/-- Law C4 on the banded delooping: the element of the interchange 2-isomorphism of a composite
`f ≫ f'` with `g` is the product of the elements of those of `f` and of `f'` with `g`. -/
theorem interchange_elt_comp_left {A G K : Type} [AddCommMonoid A] [AddCommMonoid G]
    [CommMonoid K] (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) {x x' x'' y y' : Obj p K}
    (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y') :
    Hom₂.elt (M.interchange (f ≫ f') g).hom =
      Hom₂.elt (M.interchange f g).hom * Hom₂.elt (M.interchange f' g).hom := by
  have h := congrArg (fun η => Hom₂.elt η) (M.interchange_comp_left f f' g)
  simpa using h

/-- Law C4 on the banded delooping: the element of the interchange 2-isomorphism of `f` with a
composite `g ≫ g'` is the product of the elements of those of `f` with `g` and with `g'`. -/
theorem interchange_elt_comp_right {A G K : Type} [AddCommMonoid A] [AddCommMonoid G]
    [CommMonoid K] (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) {x x' y y' y'' : Obj p K}
    (f : x ⟶ x') (g : y ⟶ y') (g' : y' ⟶ y'') :
    Hom₂.elt (M.interchange f (g ≫ g')).hom =
      Hom₂.elt (M.interchange f g).hom * Hom₂.elt (M.interchange f g').hom := by
  have h := congrArg (fun η => Hom₂.elt η) (M.interchange_comp_right f g g')
  simpa [mul_comm] using h

/-- Law C5 on the banded delooping: the element of the interchange 2-isomorphism of `f` with
`g` depends only on the band of `f`. -/
theorem interchange_elt_congr_left {A G K : Type} [AddCommMonoid A] [AddCommMonoid G]
    [CommMonoid K] (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) {x x' y y' : Obj p K}
    {f f' : x ⟶ x'} (h : p (Hom.elt f) = p (Hom.elt f')) (g : y ⟶ y') :
    Hom₂.elt (M.interchange f g).hom = Hom₂.elt (M.interchange f' g).hom := by
  have e := congrArg (fun η => Hom₂.elt η) (M.interchange_naturality_left (cell 1 h) g)
  simpa [tensorRight_map_elt] using e.symm

/-- Law C5 on the banded delooping: the element of the interchange 2-isomorphism of `f` with
`g` depends only on the band of `g`. -/
theorem interchange_elt_congr_right {A G K : Type} [AddCommMonoid A] [AddCommMonoid G]
    [CommMonoid K] (p : A →+ G) (M : SemistrictMonoidal (Obj p K)) {x x' y y' : Obj p K}
    (f : x ⟶ x') {g g' : y ⟶ y'} (h : p (Hom.elt g) = p (Hom.elt g')) :
    Hom₂.elt (M.interchange f g).hom = Hom₂.elt (M.interchange f g').hom := by
  have e := congrArg (fun η => Hom₂.elt η) (M.interchange_naturality_right f (cell 1 h))
  simpa [tensorLeft_map_elt] using e.symm

/-- On the banded delooping of the zero map every two 1-morphisms lie in the same band, and the
interchange 2-isomorphisms of every semistrict monoidal structure have the element `1`: no
semistrict monoidal structure there has the interchange 2-isomorphisms `2 ^ (m * n)`. -/
theorem interchange_elt_eq_one_of_zero (M : SemistrictMonoidal (Obj (0 : ℤ →+ ℤ) ℚ))
    {x x' y y' : Obj (0 : ℤ →+ ℤ) ℚ} (f : x ⟶ x') (g : y ⟶ y') :
    Hom₂.elt (M.interchange f g).hom = 1 :=
  (interchange_elt_congr_left 0 M (f := f) (f' := 𝟙 x) rfl g).trans
    (interchange_elt_id_left 0 M x g)

end Banded

section Examples

open BandedDeloop

/-- The delooping of the lines graded by the integers with the braiding `2 ^ (m * n)`: the
semistrict monoidal 2-category on the banded delooping of the identity of `ℤ` whose interchange
2-isomorphism of `m` and `n` is the rational number `2 ^ (m * n)`. -/
def powMonoidal : SemistrictMonoidal (Obj (AddMonoidHom.id ℤ) ℚ) :=
  ofGrayMonoid (gray (fun a b => (pow a b)⁻¹)
    (fun a a' b => by rw [pow_add_left, mul_inv]) (fun a b b' => by rw [pow_add_right, mul_inv])
    (fun a a' b h => by rw [show a = a' from h]) (fun a b b' h => by rw [show b = b' from h]))
-- inhabitant: SemistrictMonoidal powMonoidal

/-- The interchange 2-isomorphism of `m` and `n` in `powMonoidal` is `2 ^ (m * n)`. -/
theorem powMonoidal_interchange_elt (m n : ℤ) :
    Hom₂.elt (powMonoidal.interchange (hom (AddMonoidHom.id ℤ) ℚ m)
      (hom (AddMonoidHom.id ℤ) ℚ n)).hom = 2 ^ (m * n) := by
  change (((pow m n)⁻¹)⁻¹ : ℚˣ) = (2 : ℚ) ^ (m * n)
  simp [pow]

/-- The interchange 2-isomorphism `φ_{1,1}` of `powMonoidal` is `2`: it is not an identity. -/
theorem powMonoidal_interchange_one_one :
    Hom₂.elt (powMonoidal.interchange (hom (AddMonoidHom.id ℤ) ℚ 1)
      (hom (AddMonoidHom.id ℤ) ℚ 1)).hom = 2 := by
  rw [powMonoidal_interchange_elt]
  norm_num

/-- The same delooping with 2-morphisms between different 1-morphisms: on the banded delooping
of the first projection of `ℤ × ℤ` the interchange 2-isomorphism of `(m, m')` and `(n, n')` is
`2 ^ (m * n)`. -/
def powFstMonoidal : SemistrictMonoidal (Obj (AddMonoidHom.fst ℤ ℤ) ℚ) :=
  ofGrayMonoid (gray (fun a b => (powFst a b)⁻¹)
    (fun a a' b => by rw [powFst_add_left, mul_inv])
    (fun a b b' => by rw [powFst_add_right, mul_inv])
    (fun a a' b h => by rw [powFst_congr_left a a' b h])
    (fun a b b' h => by rw [powFst_congr_right a b b' h]))

/-- The interchange 2-isomorphism of `(1, 0)` and `(1, 5)` in `powFstMonoidal` is `2`. -/
theorem powFstMonoidal_interchange_elt :
    Hom₂.elt (powFstMonoidal.interchange (hom (AddMonoidHom.fst ℤ ℤ) ℚ (1, 0))
      (hom (AddMonoidHom.fst ℤ ℤ) ℚ (1, 5))).hom = 2 := by
  change (((powFst (1, 0) (1, 5))⁻¹)⁻¹ : ℚˣ) = (2 : ℚ)
  simp [powFst, pow]

/-- The monotone maps of the natural numbers, under composition and the pointwise order, as a
semistrict monoidal 2-category with identity 2-morphisms only. -/
def orderMonoidal : SemistrictMonoidal (LocallyDiscrete (ℕ →o ℕ)) :=
  ofGrayMonoid (OrderedMonoidGray.gray (ℕ →o ℕ))

/-- The tensor product of objects of a semistrict monoidal 2-category need not be commutative:
in `orderMonoidal` the tensor product of doubling and halving is not that of halving and
doubling. -/
theorem orderMonoidal_tensorObj_ne :
    orderMonoidal.tensorObj ⟨OrderedMonoidGray.double⟩ ⟨OrderedMonoidGray.half⟩ ≠
      orderMonoidal.tensorObj ⟨OrderedMonoidGray.half⟩ ⟨OrderedMonoidGray.double⟩ := by
  intro h
  have h' : OrderedMonoidGray.double * OrderedMonoidGray.half =
      OrderedMonoidGray.half * OrderedMonoidGray.double := congrArg LocallyDiscrete.as h
  have := congrArg (fun f : ℕ →o ℕ => f 1) h'
  revert this
  decide

/-- The locally discrete 2-category of the group of permutations of three letters, with one
object, has no semistrict monoidal structure: its 1-morphisms do not commute. -/
theorem isEmpty_semistrictMonoidal_perm :
    IsEmpty (SemistrictMonoidal (LocallyDiscrete (SingleObj (Equiv.Perm (Fin 3))))) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨e⟩ := nonempty_comp_iso_comp M
    (Discrete.mk (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)))
    (Discrete.mk (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)))
  have h : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := Discrete.eq_of_hom e.hom
  have h' := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert h'
  decide

end Examples

section Ranks

open ActionDeloop

/-- The tensor product with an object of rank `n` on one side: it multiplies the degree of a
1-morphism by `n` and raises the scalar of a 2-morphism to the power `n`. -/
def scale (n : ℕ) {x y x' y' : Obj ℕ ℤ ℚ} (h : x = y → x' = y') : (x ⟶ y) ⥤ (x' ⟶ y') where
  obj f := Hom.mk (n * Hom.elt f) (congrArg Obj.as (h (eq_of_hom f)))
  map η := Hom₂.mk (Hom₂.elt η ^ n) (congrArg ((n : ℤ) * ·) (elt₁_eq_of_hom₂ η) :)
  map_id _ := Hom₂.ext (one_pow n)
  map_comp _ _ := Hom₂.ext (mul_pow _ _ n)

/-- The degree of the tensor product of a 1-morphism with an object of rank `n`. -/
@[simp]
theorem scale_obj_elt (n : ℕ) {x y x' y' : Obj ℕ ℤ ℚ} (h : x = y → x' = y') (f : x ⟶ y) :
    Hom.elt ((scale n h).obj f) = n * Hom.elt f :=
  rfl

/-- The scalar of the tensor product of a 2-morphism with an object of rank `n`. -/
@[simp]
theorem scale_map_elt (n : ℕ) {x y x' y' : Obj ℕ ℤ ℚ} (h : x = y → x' = y') {f g : x ⟶ y}
    (η : f ⟶ g) : Hom₂.elt ((scale n h).map η) = Hom₂.elt η ^ n :=
  rfl

/-- The powers of two turn multiples in the first argument into powers. -/
theorem pow_natCast_mul_left (n : ℕ) (a b : ℤ) :
    BandedDeloop.pow (n * a) b = BandedDeloop.pow a b ^ n := by
  rw [BandedDeloop.pow, BandedDeloop.pow, mul_assoc, mul_comm, zpow_mul, zpow_natCast]

/-- The powers of two turn multiples in the second argument into powers. -/
theorem pow_natCast_mul_right (n : ℕ) (a b : ℤ) :
    BandedDeloop.pow a (n * b) = BandedDeloop.pow a b ^ n := by
  rw [BandedDeloop.pow, BandedDeloop.pow, mul_left_comm, mul_comm, zpow_mul, zpow_natCast]

/-- The ranks: objects are natural numbers with multiplication as tensor product, 1-morphisms from
an object to itself are integral degrees, 2-morphisms from a 1-morphism to itself are rational
scalars, and the interchange 2-isomorphism of 1-morphisms of degrees `a` and `b` is `2 ^ (a * b)`.
An object multiplies degrees by its rank and raises scalars to this power, on both sides. -/
def rankMonoidal : SemistrictMonoidal (Obj ℕ ℤ ℚ) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft x _ _ := scale x.as fun h => by rw [h]
  tensorRight y _ _ := scale y.as fun h => by rw [h]
  tensorLeft_id _ _ := hom_ext (by simp)
  tensorLeft_comp _ _ _ _ _ _ := hom_ext (by simp [mul_add])
  tensorLeft_whiskerLeft := by intros; exact elt_injective (by simp)
  tensorLeft_whiskerRight := by intros; exact elt_injective (by simp)
  tensorRight_id _ _ := hom_ext (by simp)
  tensorRight_comp _ _ _ _ _ _ := hom_ext (by simp [mul_add])
  tensorRight_whiskerLeft := by intros; exact elt_injective (by simp)
  tensorRight_whiskerRight := by intros; exact elt_injective (by simp)
  tensorObj_unit_left _ := Obj.ext (one_mul _)
  tensorObj_unit_right _ := Obj.ext (mul_one _)
  tensorObj_assoc _ _ _ := Obj.ext (mul_assoc _ _ _)
  tensorLeft_unit _ _ := functor_heq (Obj.ext (one_mul _)) (Obj.ext (one_mul _)) _ _
    (fun _ => by simp) (fun _ => by simp)
  tensorRight_unit _ _ := functor_heq (Obj.ext (mul_one _)) (Obj.ext (mul_one _)) _ _
    (fun _ => by simp) (fun _ => by simp)
  tensorLeft_tensorLeft _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => by simp [mul_assoc])
    (fun _ => by simp [pow_mul, pow_right_comm])
  tensorRight_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) _ _ (fun _ => by simp [mul_left_comm, mul_assoc])
    (fun _ => by simp [pow_mul])
  tensorLeft_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => by simp [mul_left_comm])
    (fun _ => by simp [pow_right_comm])
  interchange {x x' y y'} f g := isoOfUnit (BandedDeloop.pow (Hom.elt f) (Hom.elt g)) (by
    simp [show x.as = x'.as from Hom.eq f, show y.as = y'.as from Hom.eq g, add_comm])
  interchange_id_left _ _ _ g := elt_injective (by simp [BandedDeloop.pow])
  interchange_id_right f _ := elt_injective (by simp [BandedDeloop.pow])
  interchange_comp_left f f' g := elt_injective (by simp [BandedDeloop.pow_add_left])
  interchange_comp_right f g g' := elt_injective (by simp [BandedDeloop.pow_add_right, mul_comm])
  interchange_naturality_left {_ _ y y' f f'} η g := elt_injective (by
    simp [show Hom.elt f = Hom.elt f' from elt₁_eq_of_hom₂ η, show y.as = y'.as from Hom.eq g,
      mul_comm])
  interchange_naturality_right {x x' _ _} f {g g'} θ := elt_injective (by
    simp [show Hom.elt g = Hom.elt g' from elt₁_eq_of_hom₂ θ, show x.as = x'.as from Hom.eq f,
      mul_comm])
  interchange_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp; ring) (by simp; ring) (by simp [pow_natCast_mul_left])
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp; ring) (by simp; ring)
    (by simp [pow_natCast_mul_left, pow_natCast_mul_right])
  interchange_tensorRight _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) (by simp; ring) (by simp; ring)
    (by simp [pow_natCast_mul_right])

/-- The interchange 2-isomorphism of 1-morphisms of degrees `a` and `b` in the ranks is
`2 ^ (a * b)`, and its tensor product with an object of rank `n` is `2 ^ (n * a * b)`. -/
theorem rankMonoidal_interchange_elt (n x y : ℕ) (a b : ℤ) :
    Hom₂.elt (rankMonoidal.interchange (hom ⟨x⟩ a) (hom ⟨y⟩ b)).hom = (2 : ℚ) ^ (a * b) ∧
      Hom₂.elt ((rankMonoidal.tensorLeft ⟨n⟩).map
        (rankMonoidal.interchange (hom ⟨x⟩ a) (hom ⟨y⟩ b)).hom) = (2 : ℚ) ^ (n * a * b) := by
  have h : Hom₂.elt (rankMonoidal.interchange (hom ⟨x⟩ a) (hom ⟨y⟩ b)).hom =
      (BandedDeloop.pow a b : ℚ) := rfl
  refine ⟨h.trans (by simp [BandedDeloop.pow]), ?_⟩
  change Hom₂.elt (rankMonoidal.interchange (hom ⟨x⟩ a) (hom ⟨y⟩ b)).hom ^ n = _
  rw [h, ← Units.val_pow_eq_pow_val, ← pow_natCast_mul_left]
  simp [BandedDeloop.pow]

end Ranks

end CategoryTheory.Bicategory.SemistrictMonoidalSanity

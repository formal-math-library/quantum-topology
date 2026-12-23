import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal.Sanity
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.FiniteSemisimple
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.Monoidal.DualPairAdjoints
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory.Sanity
import Canon.Lemmas.Checks.HigherFusion.MonoidGraded
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.DeligneMonoidal.LinearScalars
import Canon.Lemmas.DeligneMonoidal.Structure
import Canon.Lemmas.TensorCat.PairVec
import Canon.Lemmas.TensorCat.Suspension.Duals
import Canon.Lemmas.TensorCat.Suspension.ModFiniteSemisimple
import Canon.Lemmas.TensorCat.Suspension.PairingExists
import Canon.Lemmas.TensorCat.Suspension.TensorData
import Canon.Lemmas.TensorCat.Suspension.UnitSimple
import Canon.Models.FurtherNotions.IdempotentObject.FiniteSemisimple
import Canon.Models.FurtherNotions.IdempotentObject.Monoidal
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Skeletal
import Canon.Lemmas.Bicategory.CrossedScalars
import Canon.TensorCat.DeligneIdempotent.Sanity

/-!
# Tests for fusion 2-categories

* **Example.** Over an algebraically closed field the finite semisimple categories with the
  Deligne product are a fusion 2-category: the tensor product is linear, every category is
  self-dual, through the functors that pair its simple objects, and the category of the finite
  sums of one line is a simple unit.
* **Example of the source.** The finite semisimple module categories of a braided fusion
  category, with the relative Deligne product, are a fusion 2-category.
* **Non-example.** The zero 2-category has everything but a simple unit: it is finite
  semisimple, its tensor product is linear and its one object is its own dual.
* **Non-example without direct sums.** One object with one 1-morphism, and the complex numbers as
  2-morphisms, has everything but direct sums: a fusion 2-category has a zero object.
* **Non-example with a non-zero unit.** The module categories over the pairs of complex vector
  spaces have everything but a simple unit, and the identity of their unit is not zero.
* **Non-example without duals.** The finite semisimple complex categories with an idempotent
  endomorphism of the identity functor have everything but duals: in a fusion 2-category every
  object that is not zero pairs with some object, and the unit with idempotent zero does not.
* **Linearity.** The tensor product is linear exactly when tensoring with an identity on either
  side is linear, the form of the source. For complex scalars that act through complex
  conjugation on the functors out of skeletal categories, the Deligne product is not linear.
  For a monoid of objects that acts on the scalars, the product of a 2-cell `r` over the object
  `a` with a 2-cell `s` is `r * (a • s)`, and it is linear exactly when the action is trivial. With
  scalars that act over `a` through `a` it is linear in `s`, and not in `r`.
* Over the rational numbers the complex example is not linear: its spaces of 2-morphisms are too
  large.
* A fusion 2-category has a zero object, which is not its unit, and its tensor product kills
  zero 2-morphisms.
* Right duals are enough, for the adjoints of the duality 1-morphisms make them left duals.
* The unit of a monoidal 2-category satisfies all four unit equations, of which
  `MonoidalBicategory` lists two as fields.
-/

namespace CategoryTheory.Bicategory.FusionTwoCategorySanity

open Limits ZeroObject TensorCat CategoryTheory.Semisimple FinSemisimpleLinCat
  FinSemisimpleLinCat.Deligne
open scoped CategoryTheory.Prod

universe w w' v u

section General

variable {B : Type u} [Bicategory.{w', v} B] {k : Type w} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {M : MonoidalBicategory B}

/-- The identity of the unit of a fusion 2-category is not zero. -/
theorem not_isZero_unit (h : IsFusionTwoCategory k M) : ¬ IsZero (𝟙 M.tensorUnit.unit) :=
  have := h.simple_unit
  Simple.not_isZero _

/-- A monoidal 2-category with zero unit is not fusion. -/
theorem not_isFusionTwoCategory_of_isZero (hz : IsZero (𝟙 M.tensorUnit.unit)) :
    ¬ IsFusionTwoCategory k M :=
  fun h => not_isZero_unit h hz

/-- A fusion 2-category has an object different from its unit. -/
theorem exists_ne_unit (h : IsFusionTwoCategory k M) : ∃ Z : B, Z ≠ M.tensorUnit.unit := by
  have := h.isLinear.toLocallyLinear
  obtain ⟨Z, hZ⟩ := h.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums.exists_isZero
  exact ⟨Z, fun e => not_isZero_unit h (e ▸ hZ)⟩

/-- A linear tensor product of a 2-morphism with a zero 2-morphism is zero. -/
theorem tensorHom₂_zero (h : M.IsLinear k) {a b a' b' : B} {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (η : f ⟶ g) : M.tensorHom₂ η (0 : f' ⟶ g') = 0 := by
  have h₁ := h.map₂_add_smul_right η (0 : f' ⟶ g') 0 1
  simpa using h₁

/-- A linear tensor product of a zero 2-morphism with a 2-morphism is zero. -/
theorem zero_tensorHom₂ (h : M.IsLinear k) {a b a' b' : B} {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (θ : f' ⟶ g') : M.tensorHom₂ (0 : f ⟶ g) θ = 0 := by
  have h₁ := h.map₂_add_smul_left (0 : f ⟶ g) 0 θ 1
  simpa using h₁

/-- The tensor product of a fusion 2-category kills zero 2-morphisms. -/
theorem fusion_tensorHom₂_zero (h : IsFusionTwoCategory k M) {a b a' b' : B} {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (η : f ⟶ g) : M.tensorHom₂ η (0 : f' ⟶ g') = 0 :=
  tensorHom₂_zero h.isLinear η

/-- The form of the source: a monoidal 2-category is linear exactly when the 2-category is linear
and tensoring with the identity of a 1-morphism is linear on either side. -/
theorem isLinear_iff_id : M.IsLinear k ↔ LocallyLinear k B ∧
    (∀ {a b a' b' : B} (f : a ⟶ b) {f' g' : a' ⟶ b'} (θ θ' : f' ⟶ g') (c : k),
      M.tensorHom₂ (𝟙 f) (θ + c • θ') = M.tensorHom₂ (𝟙 f) θ + c • M.tensorHom₂ (𝟙 f) θ') ∧
    (∀ {a b a' b' : B} {f g : a ⟶ b} (f' : a' ⟶ b') (η η' : f ⟶ g) (c : k),
      M.tensorHom₂ (η + c • η') (𝟙 f') = M.tensorHom₂ η (𝟙 f') + c • M.tensorHom₂ η' (𝟙 f')) := by
  refine ⟨fun h => ⟨h.toLocallyLinear, fun f _ _ => h.map₂_add_smul_right (𝟙 f),
    fun f' η η' c => h.map₂_add_smul_left η η' (𝟙 f') c⟩, fun ⟨h₀, hr, hl⟩ =>
    { toLocallyLinear := h₀, map₂_add_smul_right := ?_, map₂_add_smul_left := ?_ }⟩
  · intro a b a' b' f g f' g' η θ θ' c
    have key : ∀ t : f' ⟶ g',
        M.tensorHom₂ η t = M.tensorHom₂ η (𝟙 f') ≫ M.tensorHom₂ (𝟙 g) t := fun t => by
      refine Eq.trans ?_ (M.tensor.map₂_comp _ _)
      exact congrArg M.tensor.map₂ (Prod.ext (Category.comp_id η).symm (Category.id_comp t).symm)
    rw [key, key θ, key θ', hr, Preadditive.comp_add, Linear.comp_smul]
  · intro a b a' b' f g f' g' η η' θ c
    have key : ∀ t : f ⟶ g,
        M.tensorHom₂ t θ = M.tensorHom₂ t (𝟙 f') ≫ M.tensorHom₂ (𝟙 g) θ := fun t => by
      refine Eq.trans ?_ (M.tensor.map₂_comp _ _)
      exact congrArg M.tensor.map₂ (Prod.ext (Category.comp_id t).symm (Category.id_comp θ).symm)
    rw [key, key η, key η', hl, Preadditive.add_comp, Linear.smul_comp]

/-- An object with a zero evaluation is zero. -/
theorem isZero_left_of_isZero_ev (h : M.IsLinear k) (P : M.DualPair) (hP : IsZero P.ev) :
    IsZero (𝟙 P.left) := by
  have := h.toLocallyLinear
  have h₁ : 𝟙 (M.tensorHom P.ev (𝟙 P.left)) = 0 := by
    refine (M.tensor.map₂_id (P.ev ×ₘ 𝟙 P.left)).symm.trans (Eq.trans ?_
      (zero_tensorHom₂ h (f := P.ev) (g := P.ev) (𝟙 (𝟙 P.left))))
    exact congrArg M.tensor.map₂ (Prod.ext ((IsZero.iff_id_eq_zero _).1 hP) rfl)
  have h₂ {a b c : B} {f : a ⟶ b} (g : b ⟶ c) (hf : 𝟙 f = 0) : 𝟙 (f ≫ g) = 0 := by
    rw [← id_whiskerRight, hf, LocallyLinear.zero_whiskerRight k]
  have h₃ {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : 𝟙 g = 0) : 𝟙 (f ≫ g) = 0 := by
    rw [← whiskerLeft_id, hg, LocallyLinear.whiskerLeft_zero k]
  exact ((IsZero.iff_id_eq_zero _).2 (h₃ _ (h₃ _ (h₃ _ (h₂ _ h₁))))).of_iso P.cuspLeft.symm

/-- In a fusion 2-category every object that is not zero has a 1-morphism that is not zero from its
tensor product with some object to the unit. -/
theorem exists_not_isZero_pairing (h : IsFusionTwoCategory k M) {A : B} (hA : ¬ IsZero (𝟙 A)) :
    ∃ (X : B) (f : M.tensorObj A X ⟶ M.tensorUnit.unit), ¬ IsZero f := by
  obtain ⟨P, rfl⟩ := h.exists_rightDual A
  exact ⟨P.right, P.ev, fun hP => hA (isZero_left_of_isZero_ev h.isLinear P hP)⟩

/-- Right duals are enough: the adjoints of the duality 1-morphisms make them left duals. -/
theorem isFusionTwoCategory_iff_rightDual : IsFusionTwoCategory k M ↔
    M.IsLinear k ∧ (∀ [LocallyLinear k B], IsFiniteSemisimpleTwoCategory B k) ∧
      (∀ A, ∃ P : M.DualPair, P.left = A) ∧ Simple (𝟙 M.tensorUnit.unit) := by
  refine ⟨fun h => ⟨h.isLinear, h.isFiniteSemisimpleTwoCategory, h.exists_rightDual,
    h.simple_unit⟩, fun ⟨h, hf, hd, hs⟩ => ⟨h, hf, hd, fun A => ?_, hs⟩⟩
  have := h.toLocallyLinear
  obtain ⟨P, rfl⟩ := hd A
  obtain ⟨Q, -, hQ⟩ := P.exists_reverse_of_hasAdjoints hf.hasAdjoints
  exact ⟨Q, hQ⟩

end General

section Graded

/-- The 2-vector spaces graded by a finite monoid, with the convolution product, are a fusion
2-category exactly when the monoid is a group. -/
theorem isFusionTwoCategory_convolution_iff (k : Type w) [Field k] [IsAlgClosed k] (G : Type v)
    [Monoid G] [Finite G] :
    IsFusionTwoCategory k (Checks.MonoidGraded.convolution k G) ↔
      ∀ g : G, IsUnit g :=
  Checks.MonoidGraded.isFusionTwoCategory_iff

/-- Non-example without duals: some linear monoidal 2-category with simple unit, over a finite
semisimple 2-category, is not fusion. The 2-vector spaces graded by the monoid `{0, 1}` are one. -/
theorem exists_not_isFusionTwoCategory_of_simple_unit :
    ∃ (B : Type 1) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (_ : ∀ a b : B, Linear ℂ (a ⟶ b)) (M : MonoidalBicategory B),
      M.IsLinear ℂ ∧ (∀ [LocallyLinear ℂ B], IsFiniteSemisimpleTwoCategory B ℂ) ∧
        Simple (𝟙 M.tensorUnit.unit) ∧ ¬ IsFusionTwoCategory ℂ M := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    Checks.MonoidGraded.not_isFusionTwoCategory_zmod_two ℂ
  exact ⟨_, _, _, _, _, h₁, h₂, h₃, h₄⟩

end Graded

/-- The Deligne product makes the finite semisimple categories a linear monoidal 2-category. -/
theorem isLinear_of_deligneBox {k : Type v} [Field k] [IsAlgClosed k]
    (M : MonoidalBicategory (FinSemisimpleLinCat.{v, v, u} k))
    (B : DeligneBox M.toTensorAssociator) : M.IsLinear k := by
  refine
    { toLocallyLinear := FinSemisimpleLinCat.locallyLinear.{v, v, u} k
      map₂_add_smul_right := ?_, map₂_add_smul_left := ?_ }
  · intro a b a' b' f g f' g' η θ θ' c
    refine B.hom₂_ext_pure fun x y => ?_
    rw [← cancel_mono ((B.boxMap g g').hom.app (x, y))]
    refine (B.boxMap_map₂ η (θ + c • θ') x y).trans ?_
    change _ = (NatTrans.app (M.tensorHom₂ η θ) (B.pure x y) +
      c • NatTrans.app (M.tensorHom₂ η θ') (B.pure x y)) ≫ _
    rw [Preadditive.add_comp, Linear.smul_comp]
    erw [B.boxMap_map₂ η θ x y, B.boxMap_map₂ η θ' x y]
    rw [← Linear.comp_smul, ← Preadditive.comp_add]
    refine congrArg (_ ≫ ·) ?_
    exact (B.pureHom_additive_right _ _ _).trans (congrArg (_ + ·)
      ((B.isDeligneProduct b b').map_smul_right c _ _))
  · intro a b a' b' f g f' g' η η' θ c
    refine B.hom₂_ext_pure fun x y => ?_
    rw [← cancel_mono ((B.boxMap g g').hom.app (x, y))]
    refine (B.boxMap_map₂ (η + c • η') θ x y).trans ?_
    change _ = (NatTrans.app (M.tensorHom₂ η θ) (B.pure x y) +
      c • NatTrans.app (M.tensorHom₂ η' θ) (B.pure x y)) ≫ _
    rw [Preadditive.add_comp, Linear.smul_comp]
    erw [B.boxMap_map₂ η θ x y, B.boxMap_map₂ η' θ x y]
    rw [← Linear.comp_smul, ← Preadditive.comp_add]
    refine congrArg (_ ≫ ·) ?_
    exact ((B.isDeligneProduct b b').map_add_left _ _ _).trans (congrArg (_ + ·)
      (B.pureHom_smul_left c _ _))

section Vect

variable {k : Type v} [Field k] [IsAlgClosed k]

/-- The unit category of the Deligne product is a simple object. -/
theorem simple_id_unitCat : Simple (𝟙 (unitCat.{v, u} k)) := by
  refine simple_id_of_generator (C := unitCat.{v, u} k) (one k) (fun h => ?_)
    (one_hom_eq_smul k) fun M => ?_
  · exact one_ne_zero ((smul_id_one_bijective.{v, u} k).1
      (show (1 : k) • 𝟙 (one.{v, u} k) = (0 : k) • 𝟙 _ by rw [h, smul_zero, smul_zero]))
  · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := exists_biproduct_one k M
    exact ⟨{ n := n, idx := fun _ => PUnit.unit, ι := fun j => b.ι j ≫ e.hom
             π := fun j => e.inv ≫ b.π j
             ι_π := fun j => by simp
             ι_π_ne := fun i j h => by simp [b.ι_π, h]
             total := by
               have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
               simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h }⟩

variable {C D : FinSemisimpleLinCat.{v, v, u} k}

omit [IsAlgClosed k] in
/-- Linear functors with isomorphic values at the simple objects are isomorphic. -/
theorem nonempty_iso_of_forall {I : Type*} {X : I → C} (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hd : ∀ Z : C, Nonempty (Decomposition X Z)) {F G : C ⟶ D}
    (h : ∀ i, Nonempty (F.functor.obj (X i) ≅ G.functor.obj (X i))) : Nonempty (F ≅ G) := by
  obtain ⟨τ, -⟩ := exists_natIso_of_additive hd F.functor G.functor (fun i => (h i).some)
    (fun u => natural_of_scalar o hs F G (fun i => (h i).some.hom) u)
  exact ⟨Hom.isoMk τ⟩

/-- A biproduct with all summands but one zero is that summand. -/
noncomputable def biproductIsoOfIsZero {A : Type*} [Category A] [Preadditive A] {n : ℕ}
    [HasFiniteBiproducts A] (f : Fin n → A) (a : Fin n) (h : ∀ j, j ≠ a → IsZero (f j)) :
    (⨁ f) ≅ f a where
  hom := biproduct.π f a
  inv := biproduct.ι f a
  hom_inv_id := by
    rw [← biproduct.total (f := f)]
    refine ((Finset.sum_eq_single (f := fun j => biproduct.π f j ≫ biproduct.ι f j) a
      (fun j _ hj => ?_) (fun ha => absurd (Finset.mem_univ a) ha))).symm
    change biproduct.π f j ≫ biproduct.ι f j = 0
    rw [(h j hj).eq_of_tgt (biproduct.π f j) 0, zero_comp]
  inv_hom_id := biproduct.ι_π_self f a

theorem boxObj_eq (F : C ⟶ D) {C' D' : FinSemisimpleLinCat.{v, v, u} k} (G : C' ⟶ D')
    (x : C) (y : C') :
    (Deligne.tensorHom F G).functor.obj ((DeligneSum.box k C.carrier C'.carrier).obj (x, y)) =
      (DeligneSum.box k D.carrier D'.carrier).obj (F.functor.obj x, G.functor.obj y) :=
  MapsTo.obj_eq (F := Deligne.tensorHom F G) (P := pure₂ C C') (x, y)

/-- The functor `x ⊠ -`. -/
noncomputable abbrev boxLeft (x : C) : D.carrier ⥤ (prodObj C D).carrier :=
  (DeligneSum.boxCurried k C.carrier D.carrier).obj x

/-- The functor `- ⊠ y`. -/
noncomputable abbrev boxRight (y : D) : C.carrier ⥤ (prodObj C D).carrier :=
  (DeligneSum.boxCurried k C.carrier D.carrier).flip.obj y

instance boxLeft_additive (x : C) : (boxLeft (D := D) x).Additive :=
  IsBilinearCurried.additive_obj (k := k) _ _

instance boxRight_additive (y : D) : (boxRight (C := C) y).Additive :=
  IsBilinearCurried.additive_obj (k := k) _ _

/-- Every finite semisimple category is self-dual for the Deligne product. -/
theorem exists_dualPair (C : FinSemisimpleLinCat.{v, v, u} k) :
    ∃ P : (monoidalBicategory.{v, u} k).DualPair, P.left = C ∧ P.right = C := by
  classical
  obtain ⟨I, _, X, o, h0, hs, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have : Limits.HasZeroObject (unitCat.{v, u} k).carrier := hasZeroObject_of_hasFiniteBiproducts _
  have hp : CategoryStruct.id (one.{v, u} k) ≠ 0 := fun h =>
    one_ne_zero ((smul_id_one_bijective.{v, u} k).1
    (show (1 : k) • 𝟙 (one.{v, u} k) = (0 : k) • 𝟙 _ by rw [h, smul_zero, smul_zero]))
  have hpd : ∀ Z : (unitCat.{v, u} k).carrier, Nonempty
      (Decomposition (fun _ : PUnit.{1} => (one.{v, u} k)) Z) := fun M => by
    obtain ⟨m, b, ⟨hb⟩, ⟨e⟩⟩ := exists_biproduct_one k M
    exact ⟨{ n := m, idx := fun _ => PUnit.unit, ι := fun j => b.ι j ≫ e.hom
             π := fun j => e.inv ≫ b.π j
             ι_π := fun j => by simp
             ι_π_ne := fun i j h => by simp [b.ι_π, h]
             total := by
               have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
               simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h }⟩
  have op : HomOrthogonal (fun _ : PUnit.{1} => (one.{v, u} k)) :=
    fun x y hxy => absurd (Subsingleton.elim x y) hxy
  choose Φ hΦa hΦl hΦ using fun j : Fin n =>
    exists_linearFunctor_of_family (k := k) o h0 hs hd
      (fun i => if i = e.symm j then (one.{v, u} k) else (0 : (unitCat.{v, u} k).carrier))
  choose Ψ hΨa hΨl hΨ using fun j : Fin n =>
    exists_linearFunctor_of_family (k := k) op (fun _ => hp) (fun _ => one_hom_eq_smul k) hpd
      (fun _ => X (e.symm j))
  let φ : Fin n → (C ⟶ (unitCat.{v, u} k)) := fun j =>
    { functor := Φ j, additive := hΦa j, linear := hΦl j }
  let ψ : Fin n → ((unitCat.{v, u} k) ⟶ C) := fun j =>
    { functor := Ψ j, additive := hΨa j, linear := hΨl j }
  let evj : Fin n → (prodObj C C ⟶ (unitCat.{v, u} k)) := fun j =>
    Deligne.tensorHom (φ j) (φ j) ≫ leftHom (unitCat.{v, u} k)
  let coevj : Fin n → ((unitCat.{v, u} k) ⟶ prodObj C C) := fun j =>
    leftInvHom (unitCat.{v, u} k) ≫ Deligne.tensorHom (ψ j) (ψ j)
  let ev : prodObj C C ⟶ (unitCat.{v, u} k) := sumHom evj
  let coev : (unitCat.{v, u} k) ⟶ prodObj C C := sumHom coevj
  let cc := DeligneSum.box k C.carrier C.carrier
  have : (leftHom (unitCat.{v, u} k)).functor.Additive :=
    (leftHom (unitCat.{v, u} k)).additive
  have : ev.functor.Additive := ev.additive
  -- values of the evaluation
  have hev : ∀ a b : Fin n,
      (a = b → Nonempty (ev.functor.obj (cc.obj (X (e.symm a), X (e.symm b))) ≅ (one.{v, u} k))) ∧
      (a ≠ b → IsZero (ev.functor.obj (cc.obj (X (e.symm a), X (e.symm b))))) := by
    intro a b
    have val : ∀ j, (evj j).functor.obj (cc.obj (X (e.symm a), X (e.symm b))) =
        (leftHom (unitCat.{v, u} k)).functor.obj ((DeligneSum.box k
          (unitCat.{v, u} k).carrier (unitCat.{v, u} k).carrier).obj
          ((Φ j).obj (X (e.symm a)), (Φ j).obj (X (e.symm b)))) := fun j =>
      congrArg (leftHom (unitCat.{v, u} k)).functor.obj (boxObj_eq (φ j) (φ j) _ _)
    have zero : ∀ j, j ≠ a ∨ j ≠ b →
        IsZero ((evj j).functor.obj (cc.obj (X (e.symm a), X (e.symm b)))) := by
      intro j hj
      rw [val]
      refine Functor.map_isZero (leftHom (unitCat.{v, u} k)).functor (X := _) ?_
      rcases hj with hj | hj
      · have := boxRight_additive (C := unitCat.{v, u} k) (D := unitCat.{v, u} k)
          ((Φ j).obj (X (e.symm b)))
        refine (Functor.map_isZero
          (boxRight (C := (unitCat.{v, u} k))
          (D := (unitCat.{v, u} k)) ((Φ j).obj (X (e.symm b))))
          ((isZero_zero _).of_iso ((hΦ j (e.symm a)).some ≪≫ eqToIso (if_neg ?_))))
        exact fun h => hj (e.symm.injective h).symm
      · have := boxLeft_additive (C := unitCat.{v, u} k) (D := unitCat.{v, u} k)
          ((Φ j).obj (X (e.symm a)))
        refine (Functor.map_isZero
          (boxLeft (C := (unitCat.{v, u} k))
          (D := (unitCat.{v, u} k)) ((Φ j).obj (X (e.symm a))))
          ((isZero_zero _).of_iso ((hΦ j (e.symm b)).some ≪≫ eqToIso (if_neg ?_))))
        exact fun h => hj (e.symm.injective h).symm
    refine ⟨fun hab => ?_, fun hab => ?_⟩
    · subst hab
      let i₁ : (Φ a).obj (X (e.symm a)) ≅ (one.{v, u} k) := (hΦ a _).some ≪≫ eqToIso (if_pos rfl)
      refine ⟨biproductIsoOfIsZero _ a (fun j hj => zero j (Or.inl hj)) ≪≫ eqToIso (val a) ≪≫
        (leftHom (unitCat.{v, u} k)).functor.mapIso ((DeligneSum.box k
          (unitCat.{v, u} k).carrier (unitCat.{v, u} k).carrier).mapIso
          (Iso.prod i₁ i₁)) ≪≫ eqToIso ?_⟩
      exact MapsTo.obj_eq (F := leftHom (unitCat.{v, u} k))
        (P := tens ((Functor.const (unitCat.{v, u} k).carrier).obj (one k))
          (𝟭 (unitCat.{v, u} k).carrier)) (one.{v, u} k)
    · refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => ?_)
      refine (zero j ?_).eq_of_tgt _ _
      by_contra h
      push Not at h
      exact hab (h.1.symm.trans h.2)
  -- values of the coevaluation
  have hcoev : Nonempty (coev.functor.obj (one.{v, u} k) ≅ ⨁ fun j : Fin n =>
      cc.obj (X (e.symm j), X (e.symm j))) := by
    refine ⟨biproduct.mapIso fun j => eqToIso (boxObj_eq (ψ j) (ψ j) (one.{v, u} k)
      (one.{v, u} k)) ≪≫
      cc.mapIso (Iso.prod (hΨ j PUnit.unit).some (hΨ j PUnit.unit).some)⟩
  obtain ⟨c⟩ := hcoev
  have left : ∀ i : I, Nonempty
      (((monoidalBicategory.{v, u} k).leftCuspPath (L := C) (R := C) ev coev).functor.obj (X i) ≅
        X i) := by
    intro i
    let a := e i
    let H : (prodObj C C).carrier ⥤ C.carrier :=
      boxLeft (C := C) (D := prodObj C C) (X i) ⋙ (assocInvHom C C C).functor ⋙
        (Deligne.tensorHom ev (𝟙 C)).functor ⋙ (leftHom C).functor
    have : H.Additive := by
      have := boxLeft_additive (C := C) (D := prodObj C C) (X i)
      have := (assocInvHom C C C).additive
      have := (Deligne.tensorHom ev (𝟙 C)).additive
      have := (leftHom C).additive
      exact Functor.instAdditiveComp _ _
    have h1 : ((monoidalBicategory.{v, u} k).leftCuspPath (L := C) (R := C) ev coev).functor.obj
        (X i) = H.obj (coev.functor.obj (one.{v, u} k)) :=
      congrArg (fun t => ((assocInvHom C C C).functor ⋙ (Deligne.tensorHom ev (𝟙 C)).functor ⋙
        (leftHom C).functor).obj t) (boxObj_eq (𝟙 C) coev (X i) (one.{v, u} k))
    have h2 : ∀ j, H.obj (cc.obj (X (e.symm j), X (e.symm j))) =
        (leftHom C).functor.obj ((DeligneSum.box k (unitCat.{v, u} k).carrier C.carrier).obj
          (ev.functor.obj (cc.obj (X i, X (e.symm j))), X (e.symm j))) := fun j =>
      congrArg (leftHom C).functor.obj ((congrArg (Deligne.tensorHom ev (𝟙 C)).functor.obj
        (MapsTo.obj_eq (F := assocInvHom C C C)
          (P := tens ((Functor.const C.carrier).obj (X i)) (tens (𝟭 C.carrier) (𝟭 C.carrier)))
          (X (e.symm j)))).trans (boxObj_eq ev (𝟙 C) _ _))
    have hi : X i = X (e.symm a) := by rw [Equiv.symm_apply_apply]
    refine ⟨eqToIso h1 ≪≫ H.mapIso c ≪≫ H.mapBiproduct _ ≪≫
      biproductIsoOfIsZero _ a (fun j hj => ?_) ≪≫ eqToIso (h2 a) ≪≫
      (leftHom C).functor.mapIso ((DeligneSum.box k (unitCat.{v, u} k).carrier C.carrier).mapIso
        (Iso.prod ((eqToIso (by rw [hi])) ≪≫ ((hev a a).1 rfl).some) (eqToIso hi.symm))) ≪≫
      eqToIso ?_⟩
    · simp only [Function.comp_apply]
      rw [h2 j, hi]
      have := boxRight_additive (C := unitCat.{v, u} k) (D := C) (X (e.symm j))
      exact Functor.map_isZero (leftHom C).functor (Functor.map_isZero
        (boxRight (C := (unitCat.{v, u} k)) (D := C) (X (e.symm j))) ((hev a j).2 (Ne.symm hj)))
    · exact MapsTo.obj_eq (F := leftHom C)
        (P := tens ((Functor.const C.carrier).obj (one k)) (𝟭 C.carrier)) (X i)
  have right : ∀ i : I, Nonempty
      (((monoidalBicategory.{v, u} k).rightCuspPath (L := C) (R := C) ev coev).functor.obj (X i) ≅
        X i) := by
    intro i
    let a := e i
    let H : (prodObj C C).carrier ⥤ C.carrier :=
      boxRight (C := prodObj C C) (D := C) (X i) ⋙ (assocHom C C C).functor ⋙
        (Deligne.tensorHom (𝟙 C) ev).functor ⋙ (rightHom C).functor
    have : H.Additive := by
      have := boxRight_additive (C := prodObj C C) (D := C) (X i)
      have := (assocHom C C C).additive
      have := (Deligne.tensorHom (𝟙 C) ev).additive
      have := (rightHom C).additive
      exact Functor.instAdditiveComp _ _
    have h1 : ((monoidalBicategory.{v, u} k).rightCuspPath (L := C) (R := C) ev coev).functor.obj
        (X i) = H.obj (coev.functor.obj (one.{v, u} k)) :=
      congrArg (fun t => ((assocHom C C C).functor ⋙ (Deligne.tensorHom (𝟙 C) ev).functor ⋙
        (rightHom C).functor).obj t) (boxObj_eq coev (𝟙 C) (one.{v, u} k) (X i))
    have h2 : ∀ j, H.obj (cc.obj (X (e.symm j), X (e.symm j))) =
        (rightHom C).functor.obj ((DeligneSum.box k C.carrier (unitCat.{v, u} k).carrier).obj
          (X (e.symm j), ev.functor.obj (cc.obj (X (e.symm j), X i)))) := fun j =>
      congrArg (rightHom C).functor.obj ((congrArg (Deligne.tensorHom (𝟙 C) ev).functor.obj
        (MapsTo.obj_eq (F := assocHom C C C)
          (P := tens (tens (𝟭 C.carrier) (𝟭 C.carrier)) ((Functor.const C.carrier).obj (X i)))
          (X (e.symm j)))).trans (boxObj_eq (𝟙 C) ev _ _))
    have hi : X i = X (e.symm a) := by rw [Equiv.symm_apply_apply]
    refine ⟨eqToIso h1 ≪≫ H.mapIso c ≪≫ H.mapBiproduct _ ≪≫
      biproductIsoOfIsZero _ a (fun j hj => ?_) ≪≫ eqToIso (h2 a) ≪≫
      (rightHom C).functor.mapIso ((DeligneSum.box k C.carrier (unitCat.{v, u} k).carrier).mapIso
        (Iso.prod (eqToIso hi.symm) ((eqToIso (by rw [hi])) ≪≫ ((hev a a).1 rfl).some))) ≪≫
      eqToIso ?_⟩
    · simp only [Function.comp_apply]
      rw [h2 j, hi]
      have := boxLeft_additive (C := C) (D := unitCat.{v, u} k) (X (e.symm j))
      exact Functor.map_isZero (rightHom C).functor (Functor.map_isZero
        (boxLeft (C := C) (D := (unitCat.{v, u} k)) (X (e.symm j))) ((hev j a).2 hj))
    · exact MapsTo.obj_eq (F := rightHom C)
        (P := tens (𝟭 C.carrier) ((Functor.const C.carrier).obj (one k))) (X i)
  exact ⟨{ left := C, right := C, ev := ev, coev := coev
           cuspLeft := (nonempty_iso_of_forall o hs hd left).some
           cuspRight := (nonempty_iso_of_forall o hs hd right).some }, rfl, rfl⟩

end Vect

/-- Real example: the finite semisimple categories with the Deligne product. -/
theorem isFusionTwoCategory_finSemisimpleLinCat (k : Type v) [Field k] [IsAlgClosed k] :
    IsFusionTwoCategory k (monoidalBicategory.{v, max u v} k) := by
  exact
    { isLinear := isLinear_of_deligneBox _ (tensorBox k)
      isFiniteSemisimpleTwoCategory :=
        FinSemisimpleLinCat.isFiniteSemisimpleTwoCategory.{v, u} k
      exists_rightDual := fun A => (exists_dualPair A).imp fun _ h => h.1
      exists_leftDual := fun A => (exists_dualPair A).imp fun _ h => h.2
      simple_unit := simple_id_unitCat }


/-- Real example over the complex numbers: finite semisimple categories with the Deligne
product. -/
theorem isFusionTwoCategory_complex :
    IsFusionTwoCategory ℂ (monoidalBicategory.{0, 0} ℂ) :=
  isFusionTwoCategory_finSemisimpleLinCat.{0, 0} ℂ

section Zero

open CategoryTheory.LocallyDiscrete

attribute [local instance] unique2Hom preadditiveHomPUnit linearHomPUnit

/-- Non-example: the zero 2-category satisfies every clause but the simplicity of the unit, and
is not fusion. -/
theorem not_isFusionTwoCategory_punit (k : Type w) [Field k] :
    haveI := locallyLinear_punit k
    IsFiniteSemisimpleTwoCategory (LocallyDiscrete (Discrete PUnit.{1})) k ∧
      (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})).IsLinear k ∧
      (∀ A, ∃ P : (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})).DualPair,
        P.left = A ∧ P.right = A) ∧
      ¬ IsFusionTwoCategory k (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) := by
  have hom : ∀ a b : LocallyDiscrete (Discrete PUnit.{1}), a ⟶ b := fun a b =>
    ⟨eqToHom (Subsingleton.elim _ _)⟩
  refine ⟨FiniteSemisimpleTwoCategorySanity.isFiniteSemisimpleTwoCategory_punit k,
    { toLocallyLinear := locallyLinear_punit k
      map₂_add_smul_right := fun _ _ _ _ => Subsingleton.elim _ _
      map₂_add_smul_left := fun _ _ _ _ => Subsingleton.elim _ _ }, fun A => ?_,
    fun h => ?_⟩
  · exact ⟨{ left := A, right := A, ev := hom _ _, coev := hom _ _
             cuspLeft := (isZero_hom _).iso (isZero_hom _)
             cuspRight := (isZero_hom _).iso (isZero_hom _) }, rfl, rfl⟩
  · exact not_isZero_unit h (isZero_hom _)

end Zero

section Twisted

variable {k : Type v} [Field k]

/-- The unit category is skeletal: a list is fixed by its length, the dimension of the space of
morphisms into it. -/
theorem skeletal_unitCat : Skeletal (unitCat.{v, u} k).carrier := by
  have hlen : ∀ M : FinSum (Line.{v, u} k),
      Module.finrank k (one.{v, u} k ⟶ M) = M.length := fun M => by
    change Module.finrank k (Fin 1 → Fin M.length → k) = M.length
    simp [Module.finrank_pi_fintype]
  rintro ⟨m, A⟩ ⟨n, B⟩ ⟨e⟩
  obtain rfl : m = n := by
    have h := (Linear.homCongr k (Iso.refl (one.{v, u} k)) e).finrank_eq
    rwa [hlen, hlen] at h
  exact congrArg (FinSum.mk m) (funext fun i => by cases A i; cases B i; rfl)

variable [IsAlgClosed k]

/-- The square of the unit category is not skeletal: `(1 ⊕ 1) ⊠ 1` is isomorphic to the list
`[1 ⊠ 1, 1 ⊠ 1]`, which is another object. -/
theorem not_skeletal_prodObj_unitCat :
    ¬ Skeletal (prodObj (unitCat.{v, u} k) (unitCat.{v, u} k)).carrier := by
  intro h
  let M : FinSum (Line.{v, u} k) := ⟨2, fun _ => Line.pt⟩
  let N : (prodObj (unitCat.{v, u} k) (unitCat.{v, u} k)).carrier :=
    ⟨2, fun _ => ⟨one k, one k⟩⟩
  obtain ⟨b, ⟨hb⟩, ⟨e⟩⟩ := FinSum.exists_bicone_single M
  obtain ⟨c, ⟨hc⟩, ⟨d⟩⟩ := FinSum.exists_bicone_single N
  have := boxRight_additive (C := unitCat.{v, u} k) (D := unitCat.{v, u} k) (one k)
  let G := boxRight (C := unitCat.{v, u} k) (D := unitCat.{v, u} k) (one k)
  have := HasBiproduct.mk ⟨b, hb⟩
  have := HasBiproduct.mk ⟨c, hc⟩
  have i : G.obj M ≅ N :=
    G.mapIso (e.symm ≪≫ biproduct.uniqueUpToIso _ hb) ≪≫ G.mapBiproduct _ ≪≫
      (biproduct.uniqueUpToIso _ hc).symm ≪≫ d
  have hl : (1 : ℕ) = 2 := congrArg FinSum.length (h ⟨i⟩)
  exact absurd hl (by decide)

/-- Non-example: when the complex scalars act on the functors out of skeletal categories through
complex conjugation, the Deligne product is not linear. -/
theorem not_isLinear_conjugate :
    ¬ @MonoidalBicategory.IsLinear (FinSemisimpleLinCat.{0, 0, u} ℂ) _ ℂ _ _
      (twistedLinear (starRingEnd ℂ)) (monoidalBicategory.{0, u} ℂ) := by
  intro h
  let U := unitCat.{0, u} ℂ
  have hσ : twistedLinear (starRingEnd ℂ) U U = linearComp (starRingEnd ℂ) (U ⟶ U) :=
    if_pos skeletal_unitCat
  have hτ : twistedLinear (starRingEnd ℂ) (prodObj U U) (prodObj U U) =
      (inferInstance : Linear ℂ (prodObj U U ⟶ prodObj U U)) :=
    if_neg not_skeletal_prodObj_unitCat
  have hsU : ∀ (c : ℂ) (x : (𝟙 U : U ⟶ U) ⟶ 𝟙 U),
      (letI := twistedLinear (starRingEnd ℂ) U U; c • x) = starRingEnd ℂ c • x := fun c x => by
    rw [hσ]
    rfl
  have hsV : ∀ (c : ℂ) {F G : prodObj U U ⟶ prodObj U U} (x : F ⟶ G),
      (letI := twistedLinear (starRingEnd ℂ) (prodObj U U) (prodObj U U); c • x) = c • x :=
    fun c {F G} x => by rw [hτ]
  have h₁ := @MonoidalBicategory.IsLinear.map₂_add_smul_left
    (FinSemisimpleLinCat.{0, 0, u} ℂ) _ ℂ _ _ (twistedLinear (starRingEnd ℂ)) _ h
    U U U U (𝟙 U) (𝟙 U) (𝟙 U) (𝟙 U) 0 (𝟙 _) (𝟙 _) Complex.I
  erw [hsU, hsV] at h₁
  have hlin := isLinear_of_deligneBox (monoidalBicategory.{0, u} ℂ) (tensorBox.{0, 0, u} ℂ)
  have h₂ := hlin.map₂_add_smul_left (f := 𝟙 U) (g := 𝟙 U) (f' := 𝟙 U) (g' := 𝟙 U)
    0 (𝟙 _) (𝟙 _) (starRingEnd ℂ Complex.I)
  have h₃ := (add_right_inj _).1 (h₁.symm.trans h₂)
  have h₄ := congrArg (fun t => NatTrans.app t
    ((DeligneSum.box ℂ U.carrier U.carrier).obj (one ℂ, one ℂ))) h₃
  have h₅ := TensorCat.smul_id_injective (C := (prodObj U U).carrier) ℂ ?_ (show
    Complex.I • 𝟙 ((DeligneSum.box ℂ U.carrier U.carrier).obj (one ℂ, one ℂ)) =
      (starRingEnd ℂ Complex.I) • 𝟙 _ from ?_)
  · simp [Complex.ext_iff] at h₅
    linarith
  · intro h0
    have hz := ((tensorBox.{0, 0, u} ℂ).isZero_pure_iff (C := U) (D := U) (one ℂ) (one ℂ)).1
      ((IsZero.iff_id_eq_zero _).2 h0)
    have : (1 : ℂ) = 0 := (smul_id_one_bijective.{0, u} ℂ).1
      (((IsZero.iff_id_eq_zero _).1 (hz.elim id id)) ▸ by simp)
    exact one_ne_zero this
  · have hm : ∀ c : ℂ, c • 𝟙 ((DeligneSum.box ℂ U.carrier U.carrier).obj (one ℂ, one ℂ)) =
        c • NatTrans.app (tensorHom₂ (𝟙 (𝟙 U)) (𝟙 (𝟙 U)))
          ((DeligneSum.box ℂ U.carrier U.carrier).obj (one ℂ, one ℂ)) := fun c => by
      rw [tensorHom₂_app]
      exact congrArg (c • ·) ((DeligneSum.box ℂ U.carrier U.carrier).map_id _).symm
    rw [hm, hm]
    exact h₄

/-- Non-example: over the rational numbers the Deligne product of finite semisimple complex
categories is not a linear monoidal 2-category, though all its operations are rational-linear,
for the spaces of 2-morphisms are not finite-dimensional. -/
theorem not_isLinear_rat :
    ¬ @MonoidalBicategory.IsLinear (FinSemisimpleLinCat.{0, 0, u} ℂ) _ ℚ _ _
      (fun a b => linearComp (algebraMap ℚ ℂ) (a ⟶ b)) (monoidalBicategory.{0, u} ℂ) := by
  intro h
  let U := unitCat.{0, u} ℂ
  let _ := linearComp (algebraMap ℚ ℂ) (U ⟶ U)
  have : Module.Finite ℚ ((𝟙 U : U ⟶ U) ⟶ 𝟙 U) :=
    (h.homFinite U U).finiteDimensional_hom (𝟙 U) (𝟙 U)
  have hsimple : Simple (𝟙 U) := simple_id_unitCat
  have hne : 𝟙 (𝟙 U) ≠ 0 := fun e => Simple.not_isZero (𝟙 U) ((IsZero.iff_id_eq_zero _).2 e)
  let φ : ℂ →ₗ[ℚ] ((𝟙 U : U ⟶ U) ⟶ 𝟙 U) :=
    { toFun := fun c => c • 𝟙 _
      map_add' := fun c d => add_smul c d _
      map_smul' := fun q c => by
        change (q • c) • 𝟙 (𝟙 U) = algebraMap ℚ ℂ q • c • 𝟙 (𝟙 U)
        rw [smul_smul, Algebra.smul_def] }
  have hinj : Function.Injective φ := TensorCat.smul_id_injective (C := U ⟶ U) ℂ hne
  have := Module.Finite.of_injective φ hinj
  have : Countable ℂ := Countable.of_equiv _ (Module.finBasis ℚ ℂ).equivFun.symm.toEquiv
  exact not_countable_complex Set.countable_univ

/-- Non-example: the finite semisimple complex categories are a fusion 2-category, and with the
scalars twisted by complex conjugation they are none. -/
theorem not_isFusionTwoCategory_conjugate :
    IsFusionTwoCategory ℂ (monoidalBicategory.{0, 0} ℂ) ∧
      ¬ @IsFusionTwoCategory (FinSemisimpleLinCat.{0, 0, 0} ℂ) _ ℂ _ _
        (twistedLinear (starRingEnd ℂ)) (monoidalBicategory.{0, 0} ℂ) :=
  ⟨isFusionTwoCategory_complex, fun h => not_isLinear_conjugate
    (@IsFusionTwoCategory.isLinear _ _ ℂ _ _ (twistedLinear (starRingEnd ℂ)) _ h)⟩

/-- The complex example is linear over the complex and not over the rational numbers. -/
theorem isLinear_complex_not_rat :
    (monoidalBicategory.{0, 0} ℂ).IsLinear ℂ ∧
      ¬ @MonoidalBicategory.IsLinear (FinSemisimpleLinCat.{0, 0, 0} ℂ) _ ℚ _ _
        (fun a b => linearComp (algebraMap ℚ ℂ) (a ⟶ b)) (monoidalBicategory.{0, 0} ℂ) :=
  ⟨isFusionTwoCategory_complex.isLinear, not_isLinear_rat⟩

end Twisted

section Crossed

open CrossedScalars

/-- For a monoid of objects that acts on the scalars, `r ⊗ s = r * (a • s)` for `r` over the object
`a`, the tensor product is linear exactly when the action is trivial. -/
theorem isLinear_crossedScalars_iff (G : Type u) (k : Type v) [Monoid G] [Field k]
    [MulSemiringAction G k] :
    (CrossedScalars.monoidalBicategory G k).IsLinear k ↔ ∀ (a : G) (c : k), a • c = c := by
  refine ⟨fun h a c => ?_, fun h =>
    { toLocallyLinear := CrossedScalars.locallyLinear G k
      map₂_add_smul_right := fun {a _ _ _ _ _ _ _} η θ θ' c => ?_
      map₂_add_smul_left := fun {a _ _ _ _ _ _ _} η η' θ c => ?_ }⟩
  · have h₁ := h.map₂_add_smul_right (a := ⟨a⟩) (b := ⟨a⟩) (a' := ⟨1⟩) (b' := ⟨1⟩)
      (f := 𝟙 _) (g := 𝟙 _) (f' := 𝟙 _) (g' := 𝟙 _) (𝟙 _) 0 (𝟙 _) c
    replace h₁ : 1 * a • ((0 : k) + c * 1) = 1 * a • (0 : k) + c * (1 * a • (1 : k)) := h₁
    simpa using h₁
  · show (η : k) * a.pt • ((θ : k) + c * θ') = (η : k) * a.pt • (θ : k) + c * (η * a.pt • (θ' : k))
    rw [h, h, h]
    ring
  · show ((η : k) + c * η') * a.pt • (θ : k) = (η : k) * a.pt • (θ : k) + c * (η' * a.pt • (θ : k))
    ring

/-- Non-example: with the automorphisms of the complex numbers over the real numbers as objects the
2-category is linear, and its tensor product is not. -/
theorem not_isLinear_crossedScalars :
    LocallyLinear ℂ (CrossedScalars (ℂ ≃ₐ[ℝ] ℂ) ℂ) ∧
      ¬ (CrossedScalars.monoidalBicategory (ℂ ≃ₐ[ℝ] ℂ) ℂ).IsLinear ℂ := by
  refine ⟨CrossedScalars.locallyLinear _ _, fun h => ?_⟩
  have h₁ := (isLinear_crossedScalars_iff _ ℂ).1 h Complex.conjAe Complex.I
  simp [Complex.ext_iff] at h₁
  linarith

/-- Non-example: the automorphisms `a` of the complex numbers over the real numbers as objects, the
complex numbers as 2-cells over each, on which a scalar `c` acts as multiplication by `a c`. Then
`r ⊗ s = r * a s` is linear in `s`, and not in `r`. -/
theorem not_isLinear_crossedScalars_left :
    @LocallyLinear ℂ _ (CrossedScalars (ℂ ≃ₐ[ℝ] ℂ) ℂ) _ _
        (fun a b => linearComp (a.pt : ℂ →+* ℂ) (a ⟶ b)) ∧
      ¬ @MonoidalBicategory.IsLinear (CrossedScalars (ℂ ≃ₐ[ℝ] ℂ) ℂ) _ ℂ _ _
        (fun a b => linearComp (a.pt : ℂ →+* ℂ) (a ⟶ b))
        (CrossedScalars.monoidalBicategory (ℂ ≃ₐ[ℝ] ℂ) ℂ) := by
  refine ⟨?_, fun h => ?_⟩
  · have h := CrossedScalars.locallyLinear (ℂ ≃ₐ[ℝ] ℂ) ℂ
    exact @LocallyLinear.mk ℂ _ (CrossedScalars (ℂ ≃ₐ[ℝ] ℂ) ℂ) _ _
      (fun a b => linearComp (a.pt : ℂ →+* ℂ) (a ⟶ b))
      (fun a b => homFinite_linearComp a.pt.surjective _ (h.homFinite a b))
      h.whiskerLeft_add (fun {a _ _} f => by obtain ⟨rfl⟩ := f; exact fun _ _ => rfl)
      h.add_whiskerRight fun _ _ _ => rfl
  · have h₁ := @MonoidalBicategory.IsLinear.map₂_add_smul_left _ _ ℂ _ _
      (fun a b : CrossedScalars (ℂ ≃ₐ[ℝ] ℂ) ℂ => linearComp (a.pt : ℂ →+* ℂ) (a ⟶ b)) _ h
      ⟨1⟩ ⟨1⟩ ⟨Complex.conjAe⟩ ⟨Complex.conjAe⟩ (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) 0 (𝟙 _) (𝟙 _) Complex.I
    replace h₁ : (0 + Complex.I * 1) * (1 : ℂ) = 0 * 1 + Complex.conjAe Complex.I * (1 * 1) := h₁
    simp [Complex.ext_iff] at h₁
    linarith

/-- Non-example without direct sums: one object with one 1-morphism, and the complex numbers as
2-morphisms. It is linear, its object is its own dual and its unit is simple. -/
theorem not_isFusionTwoCategory_scalars :
    (CrossedScalars.monoidalBicategory (ℂ ≃ₐ[ℂ] ℂ) ℂ).IsLinear ℂ ∧
      (∀ A, ∃ P : (CrossedScalars.monoidalBicategory (ℂ ≃ₐ[ℂ] ℂ) ℂ).DualPair,
        P.left = A ∧ P.right = A) ∧
      Simple (𝟙 (CrossedScalars.monoidalBicategory (ℂ ≃ₐ[ℂ] ℂ) ℂ).tensorUnit.unit) ∧
      ¬ IsFusionTwoCategory ℂ (CrossedScalars.monoidalBicategory (ℂ ≃ₐ[ℂ] ℂ) ℂ) := by
  have hs : ∀ a b : CrossedScalars (ℂ ≃ₐ[ℂ] ℂ) ℂ, a = b := fun a b =>
    CrossedScalars.ext (Subsingleton.elim _ _)
  refine ⟨(isLinear_crossedScalars_iff _ ℂ).2 fun a c => a.commutes c, fun A => ?_, ⟨?_⟩,
    fun h => ?_⟩
  · exact ⟨{ left := A, right := A, ev := ⟨hs _ _⟩, coev := ⟨hs _ _⟩
             cuspLeft := isoOne, cuspRight := isoOne }, rfl, rfl⟩
  · intro Y f _
    refine ⟨fun ⟨g, hg, _⟩ hf => ?_, fun hf => ⟨cell (val ℂ f)⁻¹, ?_, ?_⟩⟩
    · subst hf
      exact zero_ne_one (α := ℂ) ((zero_mul (val ℂ g)).symm.trans hg)
    · exact mul_inv_cancel₀ (G₀ := ℂ) hf
    · exact inv_mul_cancel₀ (G₀ := ℂ) hf
  · obtain ⟨Z, hZ⟩ := exists_ne_unit h
    exact hZ (hs _ _)

end Crossed

section Multifusion

open MonoidalCategory MonoidalOpposite TensorCat.Suspension

universe w₁ v₁ u₁

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

/-- Example of the source: the finite semisimple module categories of a braided fusion category,
with the relative Deligne product and with the category itself as unit, are a fusion
2-category. -/
theorem exists_isFusionTwoCategory_modules (k : Type w₁) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type (max u₁ v₁)) [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A] [TensorCat.IsFusion k A] :
    ∃ (_ : LocallyLinear k (SemisimpleModuleCat.{v₁, max u₁ v₁} k Aᴹᵒᵖ))
      (M : MonoidalBicategory (SemisimpleModuleCat.{v₁, max u₁ v₁} k Aᴹᵒᵖ)),
      IsFusionTwoCategory k M := by
  have : (unmopFunctor A).Additive := ⟨rfl⟩
  have : (unmopFunctor A).Linear k := ⟨fun _ _ => rfl⟩
  have : TensorCat.IsMultifusion k Aᴹᵒᵖ := TensorCat.IsMultifusion.mop k
  obtain ⟨P⟩ := nonempty_products.{w₁, v₁, u₁} k A
  have hl : LocallyLinear k (SemisimpleModuleCat.{v₁, max u₁ v₁} k Aᴹᵒᵖ) :=
    SemisimpleModuleCat.locallyLinear
  have hf := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w₁, v₁, u₁} (k := k)
    (A := Aᴹᵒᵖ)
  exact ⟨hl, P.monoidalBicategory,
    { isLinear := P.isLinear
      isFiniteSemisimpleTwoCategory := hf
      exists_rightDual := fun X => P.exists_rightDual.{w₁, v₁, u₁} hf X
      exists_leftDual := fun X => P.exists_leftDual.{w₁, v₁, u₁} hf X
      simple_unit := simple_id_regular_mop k A }⟩

/-- Non-example with a non-zero unit: the finite semisimple module categories over the pairs of
complex vector spaces, a braided multifusion category, satisfy every clause but the simplicity of
the unit, whose identity is not zero, and are not a fusion 2-category. -/
theorem exists_not_isFusionTwoCategory_pair :
    letI := TensorCat.functorCategory_monoidalPreadditive (C := FGModuleCat.{0} ℂ)
      (Discrete WalkingPair)
    haveI := TensorCat.functorCategory_monoidalLinear (C := FGModuleCat.{0} ℂ) ℂ
      (Discrete WalkingPair)
    letI : Preadditive (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)ᴹᵒᵖ :=
      Preadditive.monoidalOpposite
    letI : Linear ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)ᴹᵒᵖ :=
      Linear.monoidalOpposite ℂ
    haveI : MonoidalPreadditive (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)ᴹᵒᵖ :=
      MonoidalPreadditive.monoidalOpposite
    haveI : MonoidalLinear ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)ᴹᵒᵖ :=
      MonoidalLinear.monoidalOpposite ℂ
    ∃ (_ : LocallyLinear ℂ
          (SemisimpleModuleCat.{0, 1} ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)ᴹᵒᵖ))
      (M : MonoidalBicategory
          (SemisimpleModuleCat.{0, 1} ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)ᴹᵒᵖ)),
      M.IsLinear ℂ ∧
      IsFiniteSemisimpleTwoCategory
          (SemisimpleModuleCat.{0, 1} ℂ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ)ᴹᵒᵖ) ℂ ∧
      (∀ A, (∃ P : M.DualPair, P.left = A) ∧ ∃ P : M.DualPair, P.right = A) ∧
      ¬ IsZero (𝟙 M.tensorUnit.unit) ∧ ¬ IsFusionTwoCategory ℂ M := by
  let B := Discrete WalkingPair ⥤ FGModuleCat.{0} ℂ
  let _ := TensorCat.functorCategory_monoidalPreadditive (C := FGModuleCat.{0} ℂ)
      (Discrete WalkingPair)
  have := TensorCat.functorCategory_monoidalLinear (C := FGModuleCat.{0} ℂ) ℂ
      (Discrete WalkingPair)
  have : IsMultifusion ℂ B :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := pairFGModuleCat_finite_hom
      hasFiniteLength :=
        pairFGModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step
      rigid := pairFGModuleCat_nonempty_rigidCategory
      monoidalPreadditiveB := functorCategory_monoidalPreadditive _
      monoidalLinear := functorCategory_monoidalLinear ℂ _
      enoughProjectives := pairFGModuleCat_enoughProjectives
      finite_simples := pairFGModuleCat_finite_simples
      isSemisimpleObject := fun X => .of_bicone (pairFGModuleCat_exists_bicone_simple X) }
  have : (unmopFunctor B).Additive := ⟨rfl⟩
  have : (unmopFunctor B).Linear ℂ := ⟨fun _ _ => rfl⟩
  have : TensorCat.IsMultifusion ℂ Bᴹᵒᵖ := TensorCat.IsMultifusion.mop ℂ
  obtain ⟨P⟩ := nonempty_products.{0, 0, 1} ℂ B
  have hl : LocallyLinear ℂ (SemisimpleModuleCat.{0, 1} ℂ Bᴹᵒᵖ) :=
    SemisimpleModuleCat.locallyLinear
  have hf := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{0, 0, 1} (k := ℂ)
    (A := Bᴹᵒᵖ)
  have hs : IsSemisimple Bᴹᵒᵖ := IsMultifusion.toIsSemisimple (k := ℂ)
  have := isEquivalence_evalOne (regular ℂ Bᴹᵒᵖ)
  have : (unmopFunctor B).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv B).isEquivalence_functor
  have : (unmopFunctor B).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let V := evalOne (regular ℂ Bᴹᵒᵖ) ⋙ unmopFunctor B
  refine ⟨hl, P.monoidalBicategory, P.isLinear, hf,
    fun X => ⟨P.exists_rightDual.{0, 0, 1} hf X, P.exists_leftDual.{0, 0, 1} hf X⟩, ?_, ?_⟩
  · intro h
    have hz : IsZero (𝟙_ B) := V.map_isZero h
    exact one_ne_zero (α := ℂ)
      (pairFGModuleCat_unit_end_injective (k := ℂ) (hz.eq_of_src _ _))
  · intro h
    have : Simple (𝟙 (regular ℂ Bᴹᵒᵖ) : regular ℂ Bᴹᵒᵖ ⟶ regular ℂ Bᴹᵒᵖ) := h.simple_unit
    exact pairFGModuleCat_not_simple_unit (k := ℂ) (simple_obj V (𝟙 (regular ℂ Bᴹᵒᵖ)))

end Multifusion

section Duals

variable {B : Type u} [Bicategory.{w', v} B] {k : Type w} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {M : MonoidalBicategory B}

/-- The tensor product of the objects with idempotents is linear. -/
theorem isLinear_idempotentObject (h : M.IsLinear k) :
    (IdempotentObject.monoidalBicategory M).IsLinear k where
  toLocallyLinear := have := h.toLocallyLinear; IdempotentObject.locallyLinear
  map₂_add_smul_right {_ _ _ _ f g f' g'} η θ θ' c :=
    h.map₂_add_smul_right (f := f.1) (g := g.1) (f' := f'.1) (g' := g'.1) η θ θ' c
  map₂_add_smul_left {_ _ _ _ f g f' g'} η η' θ c :=
    h.map₂_add_smul_left (f := f.1) (g := g.1) (f' := f'.1) (g' := g'.1) η η' θ c

/-- The objects with idempotents of a fusion 2-category are not one: the unit with idempotent zero
pairs with no object. -/
theorem not_isFusionTwoCategory_idempotentObject (h : IsFusionTwoCategory k M) :
    ¬ IsFusionTwoCategory k (IdempotentObject.monoidalBicategory M) := by
  intro h'
  have := h.isLinear.toLocallyLinear
  let A : IdempotentObject B := ⟨M.tensorUnit.unit, 0, comp_zero⟩
  obtain ⟨X, f, hf⟩ := exists_not_isZero_pairing h' (A := A) fun hz => not_isZero_unit h
    ((IsZero.iff_id_eq_zero (𝟙 M.tensorUnit.unit)).2 ((IsZero.iff_id_eq_zero (𝟙 A)).1 hz))
  refine hf (IdempotentObject.isZero_hom ((IsZero.iff_id_eq_zero f.1).2 ?_))
  have e : ((IdempotentObject.monoidalBicategory M).tensorObj A X).idem = 0 := by
    change (M.tensor.mapId _).inv ≫ M.tensorHom₂ (0 : 𝟙 M.tensorUnit.unit ⟶ _) X.idem ≫ _ = 0
    rw [zero_tensorHom₂ h.isLinear, zero_comp, comp_zero]
  exact (IdempotentObject.actRight_one f.1).symm.trans (f.2.symm.trans
    ((congrArg (IdempotentObject.actLeft · f.1) e).trans (IdempotentObject.zero_actLeft k f.1)))

/-- Non-example without duals: a linear monoidal 2-category that is finite semisimple with simple
unit and is not fusion. -/
theorem exists_not_isFusionTwoCategory_duals :
    ∃ (B : Type 1) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (_ : ∀ a b : B, Linear ℂ (a ⟶ b)) (_ : LocallyLinear ℂ B) (M : MonoidalBicategory B),
      M.IsLinear ℂ ∧ IsFiniteSemisimpleTwoCategory B ℂ ∧ Simple (𝟙 M.tensorUnit.unit) ∧
        ¬ IsFusionTwoCategory ℂ M := by
  have h := isFusionTwoCategory_complex
  have := h.isLinear.toLocallyLinear
  have hf := h.isFiniteSemisimpleTwoCategory
  let I := IdempotentObject.whole (monoidalBicategory.{0, 0} ℂ).tensorUnit.unit
  have : IsSemisimpleCategory (I.obj ⟶ I.obj) := (hf.isFiniteSemisimple I.obj I.obj).1
  exact ⟨_, _, _, _, inferInstance, _, isLinear_idempotentObject h.isLinear,
    IdempotentObject.isFiniteSemisimpleTwoCategory ℂ hf,
    (IdempotentObject.simple_id_iff I).2 h.simple_unit,
    not_isFusionTwoCategory_idempotentObject h⟩

end Duals

end CategoryTheory.Bicategory.FusionTwoCategorySanity

namespace Supplements.FusionTwoCategorySanity

open CategoryTheory Bicategory

universe w v u

/-- The unit of a monoidal 2-category, which a fusion 2-category asks to be simple, satisfies the
four equations of a monoidal unit, one for each place of the unit among four objects. Two of them
are fields of `MonoidalBicategory`; those for the first and for the last place follow from these
and the associahedron equation. -/
theorem unitPrisms {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B) :
    M.twoUnitors.UnitPrism₁ M.pentagonator ∧ M.twoUnitors.UnitPrism₂ M.pentagonator ∧
      M.twoUnitors.UnitPrism₃ M.pentagonator ∧ M.twoUnitors.UnitPrism₄ M.pentagonator :=
  ⟨Checks.MonoidalBicategory.unitPrism₁ M.associahedron M.unitPrism₂, M.unitPrism₂, M.unitPrism₃,
    Checks.MonoidalBicategory.unitPrism₄ M.associahedron M.unitPrism₃⟩

end Supplements.FusionTwoCategorySanity

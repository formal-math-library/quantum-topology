/-
Tests for the notions of `Canon.CategoryTheory.Monoidal.Fusion.TensorFunctor`.
-/
import Canon.CategoryTheory.Monoidal.Fusion.TensorFunctor.Widening.Agreement
import Canon.Lemmas.BraidRep.Transfer
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for trivial fusion categories

`CategoryTheory.IsTrivialFusionCategory C` says that the unit object is simple and that every
simple object is isomorphic to it.

* Examples: finite-dimensional vector spaces over any field form a trivial category; the
  category of vector spaces graded by a group `G`, with any associator, is trivial exactly when
  `G` is the trivial group, so the category of `ℤ/2`-graded complex vector spaces is not; a
  category whose unit object is zero is not, such as the modules over the zero ring, which have
  no simple object at all.
* The source's form: the classes of simple objects have exactly one member, and it is the class
  of the unit object; for a fusion category this says that the number of classes is `1`.
* The property that the source states: a trivial fusion category over `k` is tensor equivalent
  to the category of finite-dimensional vector spaces over `k`, and conversely; triviality
  passes along tensor equivalences.

The last section tests gradings of fusion categories: the degree grading of `Vec_G^ω`, the unit
of degree `1`, and two functions that are no gradings.
-/

namespace CategoryTheory

namespace TensorFunctorSanity

open MonoidalCategory Limits

universe w v u v₁ u₁

/-! ### Examples -/

section Examples

/-- The category of finite-dimensional vector spaces over a field is trivial. -/
theorem isTrivialFusionCategory_fgModuleCat (k : Type u) [Field k] :
    IsTrivialFusionCategory (FGModuleCat.{u} k) :=
  ⟨TensorCat.fgModuleCat_simple_unit k, fun X _ => TensorCat.fgModuleCat_simple_iso_unit k X⟩

/-- The category of vector spaces graded by a group `G`, with the associator of any 3-cocycle,
is trivial exactly when `G` is the trivial group. -/
theorem isTrivialFusionCategory_vecG_iff (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsTrivialFusionCategory (TensorCat.VecG k ω) ↔ Subsingleton G := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun g g' => ?_⟩
    obtain ⟨e⟩ := h (TensorCat.VecG.single k ω g) inferInstance
    obtain ⟨e'⟩ := h (TensorCat.VecG.single k ω g') inferInstance
    exact TensorCat.VecG.single_iso_iff.mp ⟨e ≪≫ e'.symm⟩
  · intro hG
    obtain ⟨e₁⟩ := TensorCat.VecG.nonempty_unit_iso_single (k := k) (ω := ω)
    refine ⟨Simple.of_iso e₁, fun X hX => ?_⟩
    obtain ⟨i, hi⟩ := TensorCat.VecG.exists_iso_single_of_simple X
    have h1 : X.deg i = 1 := Subsingleton.elim _ _
    exact ⟨(asIso (TensorCat.VecG.incl X i)).symm ≪≫ eqToIso (by rw [h1]) ≪≫ e₁.symm⟩

/-- The category of `ℤ/2`-graded complex vector spaces is not trivial: the line of odd degree
is a simple object that is not isomorphic to the unit object. -/
theorem not_isTrivialFusionCategory_vecG_zmod_two :
    ¬ IsTrivialFusionCategory
      (TensorCat.VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) := by
  rw [isTrivialFusionCategory_vecG_iff]
  intro h
  exact absurd (Subsingleton.elim (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd 1))
    (by decide)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A category whose unit object is a zero object is not trivial. -/
theorem not_isTrivialFusionCategory_of_isZero_unit (h : IsZero (𝟙_ C)) :
    ¬ IsTrivialFusionCategory C :=
  fun h1 =>
    haveI := h1.1
    Simple.not_isZero (𝟙_ C) h

/-- The category of modules over the zero ring, in which every object is zero and no object is
simple, is not trivial. -/
theorem not_isTrivialFusionCategory_moduleCat_punit :
    ¬ IsTrivialFusionCategory (ModuleCat.{u} PUnit.{u + 1}) :=
  haveI : Subsingleton (𝟙_ (ModuleCat.{u} PUnit.{u + 1}) : ModuleCat.{u} PUnit.{u + 1}) :=
    Module.subsingleton PUnit.{u + 1} _
  not_isTrivialFusionCategory_of_isZero_unit
    (ModuleCat.isZero_of_subsingleton (𝟙_ (ModuleCat.{u} PUnit.{u + 1})))

end Examples

/-! ### The source's form: exactly one class of simple objects -/

section Classes

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A category is trivial exactly when its classes of simple objects have exactly one member
and this member is the class of the unit object. -/
theorem isTrivialFusionCategory_iff_exists_simpleClass :
    IsTrivialFusionCategory C ↔
      ∃ U : SimpleClass C, Nonempty (U.1.out ≅ 𝟙_ C) ∧ ∀ Z : SimpleClass C, Z = U :=
  isTrivialFusionCategory_iff_printed

/-- In a trivial category every simple object is isomorphic to every other. -/
theorem nonempty_iso_of_isTrivialFusionCategory (h : IsTrivialFusionCategory C) (X Y : C)
    [Simple X] [Simple Y] : Nonempty (X ≅ Y) := by
  obtain ⟨e⟩ := h.2 X inferInstance
  obtain ⟨e'⟩ := h.2 Y inferInstance
  exact ⟨e ≪≫ e'.symm⟩

/-- **The source's form.** A fusion category is trivial exactly when it has exactly one class
of simple objects. -/
theorem isTrivialFusionCategory_iff_natCard_simpleClass (k : Type w) [Field k] [Linear k C]
    [TensorCat.IsFusion k C] :
    IsTrivialFusionCategory C ↔ Nat.card (TensorCat.SimpleClass C) = 1 := by
  have hu : Simple (𝟙_ C) := TensorCat.IsFusion.simple_unit k C
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    refine ⟨⟨fun a b => ?_⟩, ⟨TensorCat.SimpleClass.mk (𝟙_ C)⟩⟩
    rw [← TensorCat.SimpleClass.mk_out a, ← TensorCat.SimpleClass.mk_out b,
      TensorCat.SimpleClass.mk_eq_mk_iff]
    exact nonempty_iso_of_isTrivialFusionCategory h _ _
  · rintro ⟨hs, -⟩
    exact ⟨hu, fun X hX => (TensorCat.SimpleClass.mk_eq_mk_iff X (𝟙_ C)).1 (Subsingleton.elim _ _)⟩

end Classes

/-! ### Tensor equivalences, and the equivalence with vector spaces -/

section Equivalence

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- A category that is tensor equivalent to a trivial one is trivial. -/
theorem isTrivialFusionCategory_of_isTensorEquivalent (h : TensorCat.IsTensorEquivalent k C D)
    (hC : IsTrivialFusionCategory C) : IsTrivialFusionCategory D := by
  obtain ⟨F, _, hF, _⟩ := h
  have := hF.1
  have hFu : Simple (F.obj (𝟙_ C)) := (BraidRep.simple_map_iff F (𝟙_ C)).2 hC.1
  have hu : Simple (𝟙_ D) := Simple.of_iso (Functor.Monoidal.εIso F)
  refine ⟨hu, fun Y hY => ?_⟩
  have hX : Simple (F.objPreimage Y) :=
    (BraidRep.simple_map_iff F _).1 (Simple.of_iso (F.objObjPreimageIso Y))
  obtain ⟨e⟩ := hC.2 _ hX
  exact ⟨(F.objObjPreimageIso Y).symm ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩

/-- In a trivial fusion category the identity of every object is a finite sum of morphisms
through the unit object: every object is a finite direct sum of copies of the unit object. -/
theorem exists_sum_comp_eq_id_of_isTrivialFusionCategory [TensorCat.IsFusion k C]
    (h : IsTrivialFusionCategory C) (X : C) :
    ∃ (n : ℕ) (i : Fin n → (𝟙_ C ⟶ X)) (p : Fin n → (X ⟶ 𝟙_ C)), ∑ j, p j ≫ i j = 𝟙 X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := TensorCat.exists_bicone_simple k X
  have e : ∀ j, S j ≅ 𝟙_ C := fun j => (h.2 (S j) (hS j)).some
  refine ⟨n, fun j => (e j).inv ≫ b.ι j ≫ φ.inv, fun j => φ.hom ≫ b.π j ≫ (e j).hom, ?_⟩
  calc ∑ j, (φ.hom ≫ b.π j ≫ (e j).hom) ≫ (e j).inv ≫ b.ι j ≫ φ.inv
      = ∑ j, φ.hom ≫ (b.π j ≫ b.ι j) ≫ φ.inv := by simp
    _ = φ.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ φ.inv := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by
        rw [IsBilimit.total hb]
        simp

/-- **A trivial fusion category is the category of vector spaces**, and conversely: a fusion
category over `k` is trivial exactly when it is tensor equivalent to the category of
finite-dimensional vector spaces over `k`. -/
theorem isTrivialFusionCategory_iff_isTensorEquivalent_fgModuleCat [TensorCat.IsFusion k C] :
    IsTrivialFusionCategory C ↔ TensorCat.IsTensorEquivalent k C (FGModuleCat.{w} k) :=
  ⟨fun h => TensorCat.isTensorEquivalent_fgModuleCat_of_sum_comp_eq_id
      (exists_sum_comp_eq_id_of_isTrivialFusionCategory k h),
    fun h => isTrivialFusionCategory_of_isTensorEquivalent k h.symm
      (isTrivialFusionCategory_fgModuleCat k)⟩

end Equivalence

/-! ### Gradings -/

section Grading

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The degree of the class of the unit object is `1`. -/
theorem fusionGrading_deg_eq_one {G : Type w} [Group G]
    (γ : MonoidalCategory.FusionGrading G C) (U : SimpleClass C) (e : U.1.out ≅ 𝟙_ C) :
    γ.deg U = 1 := by
  have h := γ.deg_mul U U U ⟨Retract.ofIso (e ≪≫ (λ_ (𝟙_ C)).symm ≪≫ tensorIso e.symm e.symm)⟩
  simpa using h

/-- A constant function with a value other than `1` is no grading once the unit is simple. -/
theorem fusionGrading_not_const {G : Type w} [Group G] [Simple (𝟙_ C)]
    (γ : MonoidalCategory.FusionGrading G C) {g : G} (hg : g ≠ 1) : ¬ ∀ Z, γ.deg Z = g := fun h =>
  hg ((h ⟨_root_.Quotient.mk (isIsomorphicSetoid C) (𝟙_ C),
      Simple.of_iso (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)).some⟩).symm.trans
    (fusionGrading_deg_eq_one γ _
      (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)).some))

/-- A simple object that pairs with a simple `X` to contain the unit, as the dual of `X` does,
has the inverse degree. -/
theorem fusionGrading_deg_eq_inv {G : Type w} [Group G]
    (γ : MonoidalCategory.FusionGrading G C) (X Y U : SimpleClass C) (e : U.1.out ≅ 𝟙_ C)
    (r : Retract U.1.out (X.1.out ⊗ Y.1.out)) : γ.deg Y = (γ.deg X)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((γ.deg_mul X Y U ⟨r⟩).symm.trans (fusionGrading_deg_eq_one γ U e))

/-- The simple objects of degree `1` are closed under the simple summands of their products: the
trivial component is closed under the tensor product. -/
theorem fusionGrading_deg_one_mul {G : Type w} [Group G]
    (γ : MonoidalCategory.FusionGrading G C) (X Y Z : SimpleClass C) (hX : γ.deg X = 1)
    (hY : γ.deg Y = 1) (r : Retract Z.1.out (X.1.out ⊗ Y.1.out)) : γ.deg Z = 1 := by
  rw [γ.deg_mul X Y Z ⟨r⟩, hX, hY, mul_one]

variable (k : Type u) [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- `Vec_G^ω` is graded by `G`: the line of degree `g` has degree `g`. -/
theorem exists_fusionGrading_vecG :
    ∃ γ : MonoidalCategory.FusionGrading G (TensorCat.VecG k ω),
      ∀ (Z : SimpleClass (TensorCat.VecG k ω)) (g : G),
        Nonempty (Z.1.out ≅ TensorCat.VecG.single k ω g) → γ.deg Z = g := by
  classical
  have hex : ∀ Z : SimpleClass (TensorCat.VecG k ω),
      ∃ g, Nonempty (Z.1.out ≅ TensorCat.VecG.single k ω g) := fun Z => by
    have := Z.2
    obtain ⟨i, hi⟩ := TensorCat.VecG.exists_iso_single_of_simple Z.1.out
    exact ⟨_, ⟨(asIso (TensorCat.VecG.incl Z.1.out i)).symm⟩⟩
  choose d hd using hex
  refine ⟨⟨d, fun X Y Z ⟨r⟩ => ?_⟩,
    fun Z g ⟨e⟩ => TensorCat.VecG.single_iso_iff.1 ⟨(hd Z).some.symm ≪≫ e⟩⟩
  obtain ⟨e⟩ := TensorCat.VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) (d X) (d Y)
  have r' : Retract (TensorCat.VecG.single k ω (d Z)) (TensorCat.VecG.single k ω (d X * d Y)) :=
    (Retract.ofIso (hd Z).some.symm).trans
      (r.trans (Retract.ofIso (tensorIso (hd X).some (hd Y).some ≪≫ e)))
  by_contra hne
  have h0 : r'.i = 0 := TensorCat.VecG.single_hom_eq_zero hne _
  refine id_nonzero (TensorCat.VecG.single k ω (d Z)) ?_
  rw [← r'.retract, h0, zero_comp]

/-- `Vec` graded by the permutations of three letters is graded by them, in this order of the
factors. -/
theorem exists_fusionGrading_vecG_perm :
    ∃ γ : MonoidalCategory.FusionGrading (Equiv.Perm (Fin 3))
        (TensorCat.VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)),
      ∀ (Z : SimpleClass (TensorCat.VecG ℚ
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))) (x : Equiv.Perm (Fin 3)),
        Nonempty (Z.1.out ≅ TensorCat.VecG.single ℚ
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) x) → γ.deg Z = x :=
  exists_fusionGrading_vecG ℚ _

/-- For a group that is not commutative, inverting all degrees gives no grading of `Vec_G^ω`. -/
theorem fusionGrading_not_inv {g h : G} (hgh : g * h ≠ h * g)
    (γ : MonoidalCategory.FusionGrading G (TensorCat.VecG k ω)) :
    ¬ ∀ (Z : SimpleClass (TensorCat.VecG k ω)) (x : G),
      Nonempty (Z.1.out ≅ TensorCat.VecG.single k ω x) → γ.deg Z = x⁻¹ := fun hγ => by
  let c : G → SimpleClass (TensorCat.VecG k ω) := fun x =>
    ⟨_root_.Quotient.mk (isIsomorphicSetoid _) (TensorCat.VecG.single k ω x),
      Simple.of_iso (_root_.Quotient.mk_out (s := isIsomorphicSetoid _)
        (TensorCat.VecG.single k ω x)).some⟩
  have hc : ∀ x, Nonempty ((c x).1.out ≅ TensorCat.VecG.single k ω x) := fun x =>
    _root_.Quotient.mk_out (s := isIsomorphicSetoid _) (TensorCat.VecG.single k ω x)
  obtain ⟨e⟩ := TensorCat.VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) g h
  have h1 := γ.deg_mul (c g) (c h) (c (g * h))
    ⟨Retract.ofIso ((hc (g * h)).some ≪≫ e.symm ≪≫ tensorIso (hc g).some.symm (hc h).some.symm)⟩
  rw [hγ _ _ (hc g), hγ _ _ (hc h), hγ _ _ (hc (g * h)), mul_inv_rev] at h1
  exact hgh (inv_injective (by rw [mul_inv_rev, mul_inv_rev, h1]))

end Grading

end TensorFunctorSanity

end CategoryTheory

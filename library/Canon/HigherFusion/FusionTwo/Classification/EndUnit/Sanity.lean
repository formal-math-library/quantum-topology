import Canon.HigherFusion.FusionTwo.Classification.EndUnit
import Canon.HigherFusion.FusionTwo.Classification.GrayCat.Sanity
import Canon.Lemmas.HigherFusion.FusionTwo.SuperDelooping
import Canon.Lemmas.Supplements.EndUnit.SourceOrder
import Canon.Lemmas.FurtherNotions.FusionTwo.EndUnit
import Canon.Lemmas.FurtherNotions.FusionTwo.GradedUnit

/-!
# Tests for the endomorphisms of a unit

* Tensor product is composition, and the braiding is the inverse interchange in the opposite order.
* Composition in the order of functions, braided by the interchange, gives the same braided
  category; with the reverse braiding this is false.
* For a fusion 2-category they form a fusion category.  That of 2-vector spaces graded by a finite
  group has the unit as its only simple object, and that of the delooping of a braided fusion
  category is the category itself.
* Lines graded by the natural numbers give an example with a braiding that is not symmetric, with
  trivial Müger centre, in which only the identity is invertible.
* Lines graded by pairs, braided by a bicharacter that is not symmetric, tell the two orders of the
  arguments of the braiding apart.
-/

namespace HigherFusion.UnitSanity

open CategoryTheory Bicategory MonoidalCategory

universe w u

variable {k : Type w} [Field k] {ι : Type}

/-- The tensor product is composition. -/
theorem tensorObj_eq (D : LinearGrayCat.{w, u} k ι) (i : ι) (z z' : D.EndUnit i) :
    z ⊗ z' = z ≫ z' := rfl

/-- The unit is the identity. -/
theorem tensorUnit_eq (D : LinearGrayCat.{w, u} k ι) (i : ι) :
    𝟙_ (D.EndUnit i) = 𝟙 (D.unit i) := rfl

/-- The braiding is the inverse of the interchange in the opposite order. -/
theorem braiding_hom_heq (D : LinearGrayCat.{w, u} k ι) (i : ι) (z z' : D.EndUnit i) :
    HEq (β_ z z').hom (D.interchange z' z).inv :=
  (D.grayMonoid i).endUnitBraiding_inv z' z

/-- An isomorphism transported to the endomorphisms of one object is the identity coercion exactly
when its inverse is. -/
theorem exists_eqToHom_iff {B : Type*} [Bicategory B] {u X : B} (hX : X = u)
    (R L : (u ⟶ u) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (u ⟶ u))) (hL : HEq L (𝟭 (u ⟶ u))) (f g : u ⟶ u)
    (e : R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f) (b : g ≫ f ⟶ f ≫ g) (hb : HEq b e.inv) :
    (∃ h, b = eqToHom h) ↔ ∃ h, e.hom = eqToHom h := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hb
  refine ⟨fun ⟨h, he⟩ => ⟨h.symm, ?_⟩, fun ⟨h, he⟩ => ⟨h.symm, ?_⟩⟩
  · exact congrArg Iso.hom (Iso.ext_inv (α := e) (β := eqToIso h.symm) he)
  · exact congrArg Iso.inv (Iso.ext (α := e) (β := eqToIso h) he)

/-- The braiding of two endomorphisms of a unit is the identity exactly when their interchange in
the opposite order is: the braiding is trivial where the interchange is strict, and only there. -/
theorem braiding_eq_eqToHom_iff (D : LinearGrayCat.{w, u} k ι) (i : ι) (z z' : D.EndUnit i) :
    (∃ h, (β_ z z').hom = eqToHom h) ↔ ∃ h, (D.interchange z' z).hom = eqToHom h :=
  exists_eqToHom_iff (D.unit_tensor (D.unit i)) _ _ (D.right_unit (D.unit i) (D.unit i))
    (D.left_unit (D.unit i) (D.unit i)) z' z (D.interchange z' z) (β_ z z').hom
    (braiding_hom_heq D i z z')

open MonoidalOpposite in
/-- The braiding is that of the endomorphisms of the unit of the Gray monoid on `i`, read with
composition in diagrammatic order. -/
theorem braiding_eq_grayMonoid_endUnitBraided (D : LinearGrayCat.{w, u} k ι) (i : ι)
    (z z' : D.EndUnit i) :
    (β_ z z').hom =
      ((D.grayMonoid i).endUnitBraided.braiding (mop (z' : D.unit i ⟶ D.unit i))
        (mop (z : D.unit i ⟶ D.unit i))).hom.unmop := rfl

open DouglasReutter in
/-- Looping undoes delooping: for every braided fusion category the endomorphisms of the unit of
its delooping are that category, as a braided linear category. -/
theorem exists_braided_equivalence_delooping (k : Type w) [Field k] (C : Type u)
    [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [TensorCat.IsFusion k C] [BraidedCategory C] :
    ∃ (F : C ⥤ (Delooping.grayCat k C).EndUnit 0) (_ : F.Braided),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence :=
  letI : (SignedWord.forget C).asEquivalence.functor.Braided :=
    inferInstanceAs (SignedWord.forget C).Braided
  letI : (SignedWord.forget C).asEquivalence.inverse.Braided :=
    TensorCat.inverseBraided (SignedWord.forget C).asEquivalence
  letI : (SignedWord.forget C).asEquivalence.functor.Additive :=
    inferInstanceAs (SignedWord.forget C).Additive
  letI : (SignedWord.forget C).asEquivalence.functor.Linear k :=
    inferInstanceAs ((SignedWord.forget C).Linear k)
  ⟨(SignedWord.forget C).asEquivalence.inverse ⋙ Delooping.toEndUnit k C 0, inferInstance,
    inferInstanceAs ((SignedWord.forget C).asEquivalence.inverse ⋙ 𝟭 _).Additive,
    inferInstanceAs (((SignedWord.forget C).asEquivalence.inverse ⋙ 𝟭 _).Linear k),
    inferInstanceAs ((SignedWord.forget C).asEquivalence.inverse ⋙ 𝟭 _).IsEquivalence⟩

/-- For the delooping of super vector spaces the endomorphisms of the unit are super vector
spaces, as a braided linear category. -/
theorem exists_braided_equivalence (k : Type 1) [Field k] :
    ∃ (F : (TensorCat.SuperVec k).1 ⥤
        (Delooping.grayCat k (TensorCat.SuperVec k).1).EndUnit 0) (_ : F.Braided),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence :=
  ⟨Delooping.superWord k ⋙ Delooping.toEndUnit k (TensorCat.SuperVec k).1 0, inferInstance,
    inferInstanceAs (Delooping.superWord k ⋙ 𝟭 _).Additive,
    inferInstanceAs ((Delooping.superWord k ⋙ 𝟭 _).Linear k),
    inferInstanceAs (Delooping.superWord k ⋙ 𝟭 _).IsEquivalence⟩

/-! ### Fusion 2-categories -/

/-- The endomorphisms of the unit of a fusion 2-category form a braided fusion category: for a
multifusion 2-category they are fusion exactly when the unit is simple. -/
theorem isFusion_endUnit_iff [IsAlgClosed k] {D : LinearGrayCat.{w, u} k (Fin 1)}
    (hD : D.IsMultifusion) : TensorCat.IsFusion k (D.EndUnit 0) ↔ Simple (𝟙 (D.unit 0)) :=
  FurtherNotions.FusionTwo.isFusion_endUnit_iff hD

/-- For the 2-vector spaces graded by a finite group the endomorphisms of the unit are the vector
spaces: a fusion category whose only simple object is the unit. -/
theorem isFusion_endUnit_graded (L G : Type) [Field L] [IsAlgClosed L] [Group G] [Finite G] :
    TensorCat.IsFusion L ((ShortProofs.GradedPaths.gray L G).EndUnit 0) ∧
      ∀ z : (ShortProofs.GradedPaths.gray L G).EndUnit 0, Simple z → Nonempty (z ≅ 𝟙_ _) :=
  ⟨FurtherNotions.FusionTwo.isFusion_unitEnd L G,
    fun z _ => FurtherNotions.FusionTwo.nonempty_iso_tensorUnit z⟩

section Scalar

universe v

variable (K : Type v) [Field K] (M A : Type v) [Monoid M] [AddCommMonoid A]
  (c : A → A → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
  (hr : ∀ a b b', c a (b + b') = c a b * c a b')

/-- The Gray monoid underlying a scalar model has the same interchange. -/
theorem grayMonoid_interchange {a a' b b' : (ScalarTwoCat.gray K M A c hl hr).hom 0 0} (f : a ⟶ a')
    (g : b ⟶ b') :
    (((ScalarTwoCat.gray K M A c hl hr).grayMonoid 0).interchange f g).hom.val = c f.val g.val :=
  rfl

end Scalar

section Lines

/-- The bicharacter `2 ^ (m * n)`. -/
def twoPow (m n : ℕ) : ℚˣ := Units.mk0 2 two_ne_zero ^ (m * n)

/-- Lines graded by the natural numbers with interchange `2 ^ (m * n)`. -/
noncomputable def powLines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit ℕ twoPow (fun a a' b => by simp [twoPow, add_mul, pow_add])
    fun a b b' => by simp [twoPow, mul_add, pow_add]

/-- The generator braids with itself by `1/2`, the inverse of its interchange, so the braiding is
not symmetric. -/
theorem exists_braiding_generator :
    ∃ z : powLines.EndUnit 0, ScalarTwoCat.Cell.val (β_ z z).hom = (1 / 2 : ℚ) ∧
      (β_ z z).hom ≫ (β_ z z).hom ≠ 𝟙 (z ⊗ z) := by
  let z : powLines.EndUnit 0 :=
    (⟨1, rfl⟩ : ScalarTwoCat.Arrow (k := ℚ) (A := ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩)
  have e : ∀ {p q p' q' : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩}
      {η : p ⟶ q} {θ : p' ⟶ q'}, p = p' → q = q' → HEq η θ → η.val = θ.val := by
    intro p q p' q' η θ hp hq hh
    subst hp hq
    rw [eq_of_heq hh]
  have hb : ScalarTwoCat.Cell.val (β_ z z).hom = ((twoPow 1 1)⁻¹ : ℚˣ) :=
    e (p := z ≫ z) (q := z ≫ z) rfl rfl (braiding_hom_heq powLines 0 z z)
  refine ⟨z, hb.trans (by simp [twoPow]), fun h => ?_⟩
  have h' : ((twoPow 1 1)⁻¹ : ℚˣ).val * ((twoPow 1 1)⁻¹ : ℚˣ).val = (1 : ℚ) := by
    rw [← hb]
    exact congrArg ScalarTwoCat.Cell.val h
  norm_num [twoPow] at h'

/-- Endomorphisms of a unit need not be invertible: they can be several where only the identity
has an inverse up to isomorphism. -/
theorem exists_endUnit_ne_of_iso :
    ∃ D : LinearGrayCat.{0, 0} ℚ (Fin 1),
      (∀ f g : D.unit 0 ⟶ D.unit 0, Nonempty (f ≫ g ≅ 𝟙 _) → f = 𝟙 _) ∧
        ∃ z w : D.EndUnit 0, z ≠ w := by
  refine ⟨powLines, fun f g ⟨e⟩ => ScalarTwoCat.Arrow.ext ?_,
    (⟨1, rfl⟩ : ScalarTwoCat.Arrow (k := ℚ) (A := ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩),
    𝟙 (powLines.unit 0), fun h => one_ne_zero (congrArg (fun q => q.val) h : (1 : ℕ) = 0)⟩
  have h : f ≫ g = 𝟙 _ := by
    by_contra h
    have h1 : ScalarTwoCat.Cell.val e.hom * ScalarTwoCat.Cell.val e.inv = 1 :=
      congrArg ScalarTwoCat.Cell.val e.hom_inv_id
    rw [ScalarTwoCat.Cell.eq_zero e.hom h, zero_mul] at h1
    exact zero_ne_one h1
  have e : f.val + g.val = 0 := congrArg (fun q => q.val) h
  exact Nat.eq_zero_of_add_eq_zero_right e

/-- Endomorphisms of a unit need not be invertible: they can be several where only the identity
has an inverse. -/
theorem exists_endUnit_ne :
    ∃ D : LinearGrayCat.{0, 0} ℚ (Fin 1),
      (∀ f g : D.unit 0 ⟶ D.unit 0, f ≫ g = 𝟙 _ → f = 𝟙 _) ∧ ∃ z w : D.EndUnit 0, z ≠ w :=
  let ⟨D, h, z⟩ := exists_endUnit_ne_of_iso
  ⟨D, fun f g e => h f g ⟨eqToIso e⟩, z⟩

/-- The morphisms are the 2-morphisms: the tensor unit of the lines graded by the natural numbers
has the rational numbers as endomorphisms. -/
theorem exists_end_tensorUnit :
    ∃ D : LinearGrayCat.{0, 0} ℚ (Fin 1), Nonempty (End (𝟙_ (D.EndUnit 0)) ≃* ℚ) :=
  let z : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩ := 𝟙 _
  ⟨powLines, ⟨{
    toFun := fun a : z ⟶ z => a.val
    invFun := fun c => (⟨c, fun h => absurd rfl h⟩ : ScalarTwoCat.Cell z z)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun a b => mul_comm (ScalarTwoCat.Cell.val b) (ScalarTwoCat.Cell.val a) }⟩⟩

/-- The bicharacter `2 ^ (a₁ * b₂)` of pairs of natural numbers, which is not symmetric. -/
def pairPow (a b : ℕ × ℕ) : ℚˣ := Units.mk0 2 two_ne_zero ^ (a.1 * b.2)

/-- Lines graded by pairs of natural numbers with interchange `2 ^ (a₁ * b₂)`. -/
noncomputable def pairLines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit (ℕ × ℕ) pairPow
    (fun a a' b => by simp [pairPow, add_mul, pow_add])
    fun a b b' => by simp [pairPow, mul_add, pow_add]

/-- The lines of the degree `a`. -/
def pairLine (a : ℕ × ℕ) : pairLines.EndUnit 0 :=
  (⟨a, rfl⟩ : ScalarTwoCat.Arrow (k := ℚ) (A := ℕ × ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩)

/-- The braiding of lines is the inverse of the bicharacter with the arguments swapped. -/
theorem braiding_pairLine (a b : ℕ × ℕ) :
    ScalarTwoCat.Cell.val (β_ (pairLine a) (pairLine b)).hom = (((pairPow b a)⁻¹ : ℚˣ) : ℚ) := by
  have e : ∀ {p q p' q' : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} (ℕ × ℕ)) ⟶ ⟨1⟩}
      {η : p ⟶ q} {θ : p' ⟶ q'}, p = p' → q = q' → HEq η θ → η.val = θ.val := by
    intro p q p' q' η θ hp hq hh
    subst hp hq
    rw [eq_of_heq hh]
  exact e (p := pairLine a ≫ pairLine b) (q := pairLine b ≫ pairLine a) rfl rfl
    (braiding_hom_heq pairLines 0 (pairLine a) (pairLine b))

/-- The braiding of `(1, 0)` with `(0, 1)` is trivial and the one in the other order is `1/2`, so
the two orders differ. -/
theorem braiding_pairLine_values :
    ScalarTwoCat.Cell.val (β_ (pairLine (1, 0)) (pairLine (0, 1))).hom = (1 : ℚ) ∧
      ScalarTwoCat.Cell.val (β_ (pairLine (0, 1)) (pairLine (1, 0))).hom = (1 / 2 : ℚ) := by
  rw [braiding_pairLine, braiding_pairLine]
  norm_num [pairPow]

/-- Only the unit of the lines graded by the natural numbers braids trivially with everything. -/
theorem transparent_powLines_iff (z : powLines.EndUnit 0) :
    (∀ w : powLines.EndUnit 0, (β_ z w).hom ≫ (β_ w z).hom = 𝟙 (z ⊗ w)) ↔
      z = 𝟙_ (powLines.EndUnit 0) := by
  have e : ∀ {p q p' q' : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩}
      {η : p ⟶ q} {θ : p' ⟶ q'}, p = p' → q = q' → HEq η θ → η.val = θ.val := by
    intro p q p' q' η θ hp hq hh
    subst hp hq
    rw [eq_of_heq hh]
  let z₀ : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩ := z
  have key : ∀ w : powLines.EndUnit 0,
      ScalarTwoCat.Cell.val ((β_ z w).hom ≫ (β_ w z).hom) =
        ((twoPow w.val z₀.val)⁻¹ * (twoPow z₀.val w.val)⁻¹ : ℚˣ) := fun w => by
    let w₀ : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩ := w
    erw [ScalarTwoCat.comp_val]
    rw [Units.val_mul]
    exact congrArg₂ (· * ·)
      (e (p := z₀ ≫ w₀) (q := w₀ ≫ z₀) rfl rfl (braiding_hom_heq powLines 0 z w))
      (e (p := w₀ ≫ z₀) (q := z₀ ≫ w₀) rfl rfl (braiding_hom_heq powLines 0 w z))
  constructor
  · intro h
    let w₁ : powLines.EndUnit 0 :=
      (⟨1, rfl⟩ : ScalarTwoCat.Arrow (k := ℚ) (A := ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩)
    have h₁ := (key w₁).symm.trans (congrArg ScalarTwoCat.Cell.val (h w₁))
    erw [ScalarTwoCat.id_val] at h₁
    have h₂ : twoPow z₀.val 1 * twoPow 1 z₀.val = 1 := by
      apply inv_injective
      rw [mul_inv_rev, inv_one]
      exact Units.ext h₁
    have h₃ : (2 : ℚ) ^ (z₀.val + z₀.val) = 2 ^ 0 := by
      have := congrArg Units.val h₂
      simpa [twoPow, pow_add] using this
    have := pow_right_injective₀ (two_pos : (0 : ℚ) < 2) (by norm_num) h₃
    exact ScalarTwoCat.Arrow.ext (show z₀.val = 0 by omega)
  · rintro rfl w
    refine ScalarTwoCat.cell_ext ((key w).trans ?_)
    have h0 : z₀.val = 0 := rfl
    erw [ScalarTwoCat.id_val]
    simp [twoPow, h0]

end Lines

end HigherFusion.UnitSanity

namespace Supplements.EndUnitSanity

open CategoryTheory Bicategory MonoidalCategory MonoidalOpposite HigherFusion

universe w u

/-- Composition in the order of functions gives the same braided category: with `f` after `g` as
the tensor product of `f` and `g` and the interchange from `(f ⊗ 1) ∘ (1 ⊗ g)` to
`(1 ⊗ g) ∘ (f ⊗ 1)` as their braiding, the endomorphisms of the unit are braided equivalent to
`D.EndUnit i`, by the identity on objects and on morphisms. -/
theorem exists_braided_equivalence_comp {k : Type w} [Field k] {ι : Type}
    (D : LinearGrayCat.{w, u} k ι) (i : ι) :
    letI := (D.grayMonoid i).endUnitBraided
    ∃ (F : D.EndUnit i ⥤ (EndMonoidal (D.grayMonoid i).tensorUnit)ᴹᵒᵖ) (_ : F.Braided),
      F.IsEquivalence ∧ F ⋙ unmopFunctor _ = 𝟭 (D.EndUnit i) :=
  EndUnit.exists_braided_equivalence D i

/-- The reverse braiding is a different one: for lines graded by the natural numbers no braided
functor that preserves sums goes from the mirror image of `D.EndUnit 0` to the endomorphisms of
the unit with composition in the order of functions. -/
theorem exists_not_braided_reverse :
    ∃ D : LinearGrayCat.{0, 0} ℚ (Fin 1),
      letI := (D.grayMonoid 0).endUnitBraided
      ¬ ∃ (F : D.EndUnit 0 ⥤ (EndMonoidal (D.grayMonoid 0).tensorUnit)ᴹᵒᵖ)
        (_ : @Functor.Braided _ _ _ (reverseBraiding (D.EndUnit 0)) _ _ _ _ F),
        (F ⋙ unmopFunctor (D.EndUnit 0)).Additive :=
  ⟨EndUnit.lines, EndUnit.not_exists_braided_reverse⟩

end Supplements.EndUnitSanity

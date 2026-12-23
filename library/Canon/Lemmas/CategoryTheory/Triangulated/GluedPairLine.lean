import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairTwist
import Canon.Lemmas.DerivedGeometry.IndProper.LineGeneration
import Canon.Lemmas.DerivedGeometry.IndProper.LineSections
import Mathlib.Algebra.Group.Units.Hom

/-!
# Glued pairs shaped like a projective line

Let a functor `F` into a glued category have values on the two parts that are polynomial, in `t`
resp. `s`, on the morphisms out of an object `U`, and let the restrictions to the intersection
localise at `t` resp. `s`, which become inverse there.  Then the values of `F` on the intersection
are Laurent polynomials, and the twists by `t⁻¹` and by `1` behave like `O(-1)` and `O` on a
projective line: the first sees nothing of the image of `F`, the second sees the morphisms out
of `U`, and together they detect the classes on the parts.

## Main definitions and results

* `CategoryTheory.Functor.PolynomialAt`: polynomial morphisms out of an image.
* `CategoryTheory.Triangulated.GluedPair.bijective_laurentHom`: Laurent polynomials.
* `CategoryTheory.Triangulated.GluedPair.IsTwist.isUniversalArrowTo_of_classes`: the left adjoint
  of `F` at the structure sheaf, and `eq_zero_of_lineTwist_zero` at its first negative twist.
* `CategoryTheory.Triangulated.GluedPair.eq_zero_of_lineTwists`: detection.
-/

namespace CategoryTheory

open Category Limits

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E] (G : D ⥤ E)
  [G.Additive] {U : D}

/-- Evaluation of polynomials with coefficients morphisms out of `U` at an endomorphism `t` of the
image of `U`. -/
noncomputable def Functor.polynomialHom (t : End (G.obj U)) (W : D) :
    (ℕ →₀ (U ⟶ W)) →+ (G.obj U ⟶ G.obj W) :=
  Finsupp.liftAddHom fun n => (Preadditive.leftComp _ (t ^ n : End (G.obj U))).comp G.mapAddHom

theorem Functor.polynomialHom_single (t : End (G.obj U)) {W : D} (n : ℕ) (f : U ⟶ W) :
    G.polynomialHom t W (Finsupp.single n f) = (t ^ n : End (G.obj U)) ≫ G.map f :=
  Finsupp.liftAddHom_apply_single _ n f

/-- Evaluation turns a shift of the exponents into a composition with a power. -/
theorem Functor.polynomialHom_mapDomain_add (t : End (G.obj U)) {W : D} (m : ℕ)
    (a : ℕ →₀ (U ⟶ W)) :
    G.polynomialHom t W (a.mapDomain (· + m)) =
      (t ^ m : End (G.obj U)) ≫ G.polynomialHom t W a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, _root_.map_add, _root_.map_add, ha, hb, Preadditive.comp_add]
  | single n f =>
    rw [Finsupp.mapDomain_single, G.polynomialHom_single, G.polynomialHom_single, pow_add,
      End.mul_def, assoc]

/-- The morphisms out of the image of `U` are the polynomials in `t` over those out of `U`. -/
structure Functor.PolynomialAt (t : End (G.obj U)) : Prop where
  /-- Evaluation is bijective. -/
  bijective : ∀ W, Function.Bijective (G.polynomialHom t W)

namespace Triangulated.GluedPair

open Pretriangulated DerivedGeometry

universe v₀ v₁ v₂ v₃ w₀ w₁ w₂ u₀ u₁ u₂ u₃ z₀ z₁ z₂

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C]
  {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁]
  {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {E₀ : Type z₀} [Category.{w₀} E₀] [Preadditive E₀] {E₁ : Type z₁} [Category.{w₁} E₁]
  [Preadditive E₁] {E₀₁ : Type z₂} [Category.{w₂} E₀₁] [Preadditive E₀₁]
  {Q₀ : C₀ ⥤ E₀} {Q₁ : C₁ ⥤ E₁} {Q₀₁ : C₀₁ ⥤ E₀₁} {B₀ : E₀ ⥤ E₀₁} {B₁ : E₁ ⥤ E₀₁}
  (P : GluedPair R₀ R₁ S₀ S₁) (ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀) (ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁)
  [B₀.Additive] [B₁.Additive] [R₀.Additive] [R₁.Additive] [Q₀.Additive] [Q₁.Additive]
  {D : Type*} [Category* D] [Preadditive D] (F : D ⥤ C) [F.Additive] {U : D}
  {t : End ((F ⋙ R₀ ⋙ Q₀).obj U)} {s : End ((F ⋙ R₁ ⋙ Q₁).obj U)}
  [IsIso (B₀.map t)]

variable (t) in
/-- The coordinate as a unit on the intersection. -/
noncomputable def coordinateUnit : (End (B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U)))ˣ where
  val := B₀.map t
  inv := inv (B₀.map t)
  val_inv := IsIso.inv_hom_id _
  inv_val := IsIso.hom_inv_id _

variable (t) in
/-- The twist `j - 1`: the identification on the intersection after that power of `t`. -/
noncomputable def lineTwist (j : ℕ) :
    B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) ⟶ B₁.obj ((F ⋙ R₁ ⋙ Q₁).obj U) :=
  (coordinateUnit (B₀ := B₀) F t ^ ((j : ℤ) - 1)).val ≫ (P.chartIso ν₀ ν₁ (F.obj U)).hom

instance (j : ℕ) : IsIso (P.lineTwist ν₀ ν₁ F t j) := by
  have : IsIso ((coordinateUnit (B₀ := B₀) F t ^ ((j : ℤ) - 1)).val) :=
    ⟨((coordinateUnit (B₀ := B₀) F t ^ ((j : ℤ) - 1))⁻¹).val,
      (coordinateUnit (B₀ := B₀) F t ^ ((j : ℤ) - 1)).inv_val,
      (coordinateUnit (B₀ := B₀) F t ^ ((j : ℤ) - 1)).val_inv⟩
  exact IsIso.comp_isIso

variable (t) in
/-- Evaluation of Laurent polynomials on the intersection. -/
noncomputable def laurentHom (W : D) :
    (ℤ →₀ (U ⟶ W)) →+ (B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) ⟶ B₁.obj ((F ⋙ R₁ ⋙ Q₁).obj W)) :=
  Finsupp.liftAddHom fun n => (Preadditive.leftComp _ (coordinateUnit (B₀ := B₀) F t ^ n).val).comp
    (AddMonoidHom.mk' (fun f => B₀.map ((F ⋙ R₀ ⋙ Q₀).map f) ≫
      (P.chartIso ν₀ ν₁ (F.obj W)).hom) fun f g => by
        rw [Functor.map_add, Functor.map_add, Preadditive.add_comp])

omit [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₁] [B₁.Additive] [R₁.Additive]
  [Q₁.Additive] in
theorem laurentHom_single {W : D} (n : ℤ) (f : U ⟶ W) :
    P.laurentHom ν₀ ν₁ F t W (Finsupp.single n f) = (coordinateUnit (B₀ := B₀) F t ^ n).val ≫
      B₀.map ((F ⋙ R₀ ⋙ Q₀).map f) ≫ (P.chartIso ν₀ ν₁ (F.obj W)).hom :=
  Finsupp.liftAddHom_apply_single _ n f

omit [Preadditive C] [Preadditive C₀] [Preadditive E₀] [Preadditive E₀₁] [Preadditive D]
  [B₁.Additive] [R₁.Additive] [Q₁.Additive] [F.Additive] [B₀.Additive] [R₀.Additive]
  [Q₀.Additive] in
/-- Powers of the coordinate compose by adding exponents. -/
theorem coordinateUnit_zpow_comp (m n : ℤ) {Y : E₀₁}
    (y : B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) ⟶ Y) :
    (coordinateUnit (B₀ := B₀) F t ^ m).val ≫ (coordinateUnit (B₀ := B₀) F t ^ n).val ≫ y =
      (coordinateUnit (B₀ := B₀) F t ^ (n + m)).val ≫ y := by
  rw [zpow_add, Units.val_mul, End.mul_def, assoc]

omit [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₁] [B₁.Additive] [R₁.Additive]
  [Q₁.Additive] in
/-- Evaluation turns a shift of the exponents into a composition with a power. -/
theorem laurentHom_mapDomain_add {W : D} (m : ℤ) (a : ℤ →₀ (U ⟶ W)) :
    P.laurentHom ν₀ ν₁ F t W (a.mapDomain (· + m)) =
      (coordinateUnit (B₀ := B₀) F t ^ m).val ≫ P.laurentHom ν₀ ν₁ F t W a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb, Preadditive.comp_add]
  | single n f =>
    rw [Finsupp.mapDomain_single, laurentHom_single, laurentHom_single, coordinateUnit_zpow_comp]

omit [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₁] [B₁.Additive] [R₁.Additive]
  [Q₁.Additive] in
/-- Polynomials on the first part are Laurent polynomials on the intersection. -/
theorem laurentHom_mapDomain_natCast {W : D} (a : ℕ →₀ (U ⟶ W)) :
    P.laurentHom ν₀ ν₁ F t W (a.mapDomain ((↑) : ℕ → ℤ)) =
      B₀.map ((F ⋙ R₀ ⋙ Q₀).polynomialHom t W a) ≫ (P.chartIso ν₀ ν₁ (F.obj W)).hom := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb, Functor.map_add, Preadditive.add_comp]
  | single n f =>
    rw [Finsupp.mapDomain_single, laurentHom_single, Functor.polynomialHom_single, B₀.map_comp,
      B₀.map_end_pow, zpow_natCast, Units.val_pow_eq_pow_val, assoc]
    rfl

omit [Preadditive C] [R₀.Additive] [R₁.Additive] [Q₀.Additive] [Q₁.Additive] [Preadditive D]
  [F.Additive] in
/-- The structure sheaf maps to the image of `U` with the identity classes. -/
theorem exists_arrow_classes [S₀.Additive] [S₁.Additive] [Q₀₁.Additive] {G : C} {g₀ g₁}
    (hG : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 1) G g₀ g₁) :
    ∃ η : G ⟶ F.obj U, g₀ ≫ Q₀.map (R₀.map η) = 𝟙 _ ∧ g₁ ≫ Q₁.map (R₁.map η) = 𝟙 _ := by
  refine hG.exists_of_chartDifference_eq_zero _ _ ?_
  rw [chartDifference_apply, B₀.map_id, B₁.map_id, id_comp, comp_id, lineTwist,
    Nat.cast_one, sub_self, zpow_zero, Units.val_one, End.one_def, id_comp, sub_self]

variable (hts : B₀.map t ≫ (P.chartIso ν₀ ν₁ (F.obj U)).hom ≫ B₁.map s =
  (P.chartIso ν₀ ν₁ (F.obj U)).hom)

include hts

omit [Preadditive C] [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₀]
  [Preadditive E₁] [Preadditive E₀₁] [Preadditive D] [B₀.Additive] [B₁.Additive] [R₀.Additive]
  [R₁.Additive] [Q₀.Additive] [Q₁.Additive] [F.Additive] in
/-- Powers of `s` are negative powers of the coordinate. -/
theorem chartIso_comp_map_pow (n : ℕ) :
    (P.chartIso ν₀ ν₁ (F.obj U)).hom ≫ B₁.map (s ^ n : End ((F ⋙ R₁ ⋙ Q₁).obj U)) =
      (coordinateUnit (B₀ := B₀) F t ^ (-(n : ℤ))).val ≫ (P.chartIso ν₀ ν₁ (F.obj U)).hom := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, pow_zero, End.one_def, End.one_def,
      id_comp]
    exact (congrArg (_ ≫ ·) (B₁.map_id _)).trans (comp_id _)
  | succ n ih =>
    have h₁ : (P.chartIso ν₀ ν₁ (F.obj U)).hom ≫ B₁.map s =
        (coordinateUnit (B₀ := B₀) F t ^ (-1 : ℤ)).val ≫ (P.chartIso ν₀ ν₁ (F.obj U)).hom := by
      rw [zpow_neg_one, ← cancel_epi (B₀.map t), hts]
      exact ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsIso.hom_inv_id (B₀.map t))).trans
        (id_comp _))).symm
    rw [pow_succ', End.mul_def, B₁.map_comp]
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ B₁.map s) ih).trans ?_)
    rw [assoc, h₁, coordinateUnit_zpow_comp, show -1 + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) by omega]

omit [Preadditive C₀₁] in
/-- Polynomials on the second part are twisted Laurent polynomials on the intersection. -/
theorem laurentHom_mapDomain_reindex (j : ℕ) {W : D} (a : ℕ →₀ (U ⟶ W)) :
    P.laurentHom ν₀ ν₁ F t W (a.mapDomain (LineSections.reindex j)) =
      P.lineTwist ν₀ ν₁ F t j ≫ B₁.map ((F ⋙ R₁ ⋙ Q₁).polynomialHom s W a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb, Functor.map_add, Preadditive.comp_add]
  | single n f =>
    rw [Finsupp.mapDomain_single, laurentHom_single, Functor.polynomialHom_single, B₁.map_comp,
      lineTwist, assoc, reassoc_of% chartIso_comp_map_pow P ν₀ ν₁ F hts n,
      coordinateUnit_zpow_comp, LineSections.reindex,
      show -(n : ℤ) + ((j : ℤ) - 1) = (j : ℤ) - 1 - n by omega]
    exact congrArg (_ ≫ ·) (P.chartIso_natural ν₀ ν₁ (F.map f))

omit [Preadditive C₀₁] in
/-- The difference of polynomial classes is the Čech difference of the line. -/
theorem chartDifference_polynomialHom (j : ℕ) {W : D} (x : LineSections.Charts (U ⟶ W)) :
    P.chartDifference ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t j) (F.obj W)
        ((F ⋙ R₀ ⋙ Q₀).polynomialHom t W x.1, (F ⋙ R₁ ⋙ Q₁).polynomialHom s W x.2) =
      P.laurentHom ν₀ ν₁ F t W (LineSections.difference ℤ j x) := by
  rw [LineSections.difference_apply, map_sub, laurentHom_mapDomain_natCast,
    laurentHom_mapDomain_reindex P ν₀ ν₁ F hts]
  rfl

variable (h₀ : (F ⋙ R₀ ⋙ Q₀).PolynomialAt t) (hB₀ : B₀.LocalizesAt t)

include h₀ hB₀

omit hts [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₁] [B₁.Additive] [R₁.Additive]
  [Q₁.Additive] in
/-- **The values on the intersection are the Laurent polynomials.** -/
theorem bijective_laurentHom (W : D) : Function.Bijective (P.laurentHom ν₀ ν₁ F t W) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun y => ?_⟩
  · obtain ⟨N, a', rfl⟩ : ∃ (N : ℕ) (a' : ℕ →₀ (U ⟶ W)),
        a = (a'.mapDomain ((↑) : ℕ → ℤ)).mapDomain (· + (-(N : ℤ))) := by
      classical
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ a.support, -(N : ℤ) ≤ i :=
        ⟨a.support.sup fun i => (-i).toNat, fun i hi => by
          have := Finset.le_sup (f := fun i : ℤ => (-i).toNat) hi
          omega⟩
      refine ⟨N, (a.mapDomain (· + (N : ℤ))).comapDomain _ Nat.cast_injective.injOn, ?_⟩
      rw [Finsupp.mapDomain_comapDomain _ Nat.cast_injective, ← Finsupp.mapDomain_comp]
      · simp only [Function.comp_def, add_neg_cancel_right]
        exact Finsupp.mapDomain_id.symm
      · intro i hi
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hi)
        exact ⟨(i' + N).toNat, by have := hN i' hi'; simp; omega⟩
    rw [laurentHom_mapDomain_add, laurentHom_mapDomain_natCast] at ha
    have hu : IsIso ((coordinateUnit (B₀ := B₀) F t ^ (-(N : ℤ))).val) :=
      ⟨((coordinateUnit (B₀ := B₀) F t ^ (-(N : ℤ)))⁻¹).val,
        (coordinateUnit (B₀ := B₀) F t ^ (-(N : ℤ))).inv_val,
        (coordinateUnit (B₀ := B₀) F t ^ (-(N : ℤ))).val_inv⟩
    rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at ha
    obtain ⟨M, hM⟩ := hB₀.exists_pow_comp_eq_zero _ ha
    rw [← Functor.polynomialHom_mapDomain_add] at hM
    have := (h₀.bijective W).1 (hM.trans (map_zero _).symm)
    rw [Finsupp.mapDomain_injective (add_left_injective M)
      (this.trans Finsupp.mapDomain_zero.symm)]
    simp
  · obtain ⟨N, ψ, hψ⟩ := hB₀.exists_map_eq
      (Y := (F ⋙ R₀ ⋙ Q₀).obj W) (y ≫ (P.chartIso ν₀ ν₁ (F.obj W)).inv)
    obtain ⟨a, rfl⟩ := (h₀.bijective W).2 ψ
    refine ⟨(a.mapDomain ((↑) : ℕ → ℤ)).mapDomain (· + (-(N : ℤ))), ?_⟩
    rw [laurentHom_mapDomain_add, laurentHom_mapDomain_natCast, ← hψ, B₀.map_end_pow]
    simp only [assoc, Iso.inv_hom_id, comp_id]
    rw [show (@HPow.hPow (End (B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U))) ℕ _ _ (B₀.map t) N) =
      (coordinateUnit (B₀ := B₀) F t ^ (N : ℤ)).val by
        rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl]
    rw [coordinateUnit_zpow_comp, add_neg_cancel, zpow_zero, Units.val_one, End.one_def]
    exact id_comp y

variable (h₁ : (F ⋙ R₁ ⋙ Q₁).PolynomialAt s)

omit [Preadditive C₀₁] in
/-- **Every class of a twist is a difference.** -/
theorem surjective_chartDifference_lineTwist (j : ℕ) (W : D) :
    Function.Surjective (P.chartDifference ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t j) (F.obj W)) := by
  intro y
  obtain ⟨c, rfl⟩ := (P.bijective_laurentHom ν₀ ν₁ F h₀ hB₀ W).2 y
  obtain ⟨x, rfl⟩ := (LineSections.exact_inclusion_difference (R := ℤ) (j := j)).2.2 c
  exact ⟨_, chartDifference_polynomialHom P ν₀ ν₁ F hts j x⟩

include h₁

omit [Preadditive C₀₁] in
/-- The classes without difference are the sections of the twist. -/
theorem exists_inclusion_of_chartDifference_eq_zero {j : ℕ} {W : D}
    {x₀ : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ (F ⋙ R₀ ⋙ Q₀).obj W}
    {x₁ : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ (F ⋙ R₁ ⋙ Q₁).obj W}
    (h : P.chartDifference ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t j) (F.obj W) (x₀, x₁) = 0) :
    ∃ a : Fin j → (U ⟶ W),
      x₀ = (F ⋙ R₀ ⋙ Q₀).polynomialHom t W (LineSections.inclusion ℤ j a).1 ∧
        x₁ = (F ⋙ R₁ ⋙ Q₁).polynomialHom s W (LineSections.inclusion ℤ j a).2 := by
  obtain ⟨p, rfl⟩ := (h₀.bijective W).2 x₀
  obtain ⟨q, rfl⟩ := (h₁.bijective W).2 x₁
  rw [chartDifference_polynomialHom P ν₀ ν₁ F hts j (p, q)] at h
  obtain ⟨a, ha⟩ := ((LineSections.exact_inclusion_difference (R := ℤ) (j := j)).2.1 (p, q)).1
    ((P.bijective_laurentHom ν₀ ν₁ F h₀ hB₀ W).1 (h.trans (map_zero _).symm))
  exact ⟨a, by rw [ha], by rw [ha]⟩

omit h₁ [Preadditive C₀₁] in
/-- Differences are surjective at the previous translates of images. -/
theorem surjective_chartDifference_shift [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ]
    (j : ℕ) (W : D) :
    Function.Surjective
      (P.chartDifference ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t j) ((F.obj W)⟦(-1 : ℤ)⟧)) := by
  intro y
  let e := (F.commShiftIso (-1 : ℤ)).app W
  obtain ⟨⟨x₀, x₁⟩, hx⟩ := P.surjective_chartDifference_lineTwist ν₀ ν₁ F hts h₀ hB₀ j
    (W⟦(-1 : ℤ)⟧) (y ≫ B₁.map (Q₁.map (R₁.map e.inv)))
  refine ⟨(x₀ ≫ Q₀.map (R₀.map e.hom), x₁ ≫ Q₁.map (R₁.map e.hom)), ?_⟩
  refine (chartDifference_comp P ν₀ ν₁ _ x₀ x₁ e.hom).trans
    ((congrArg (· ≫ B₁.map (Q₁.map (R₁.map e.hom))) hx).trans ?_)
  simp [← Functor.map_comp]

section Twists

variable [S₀.Additive] [S₁.Additive] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₁.IsTriangulated] [Q₀₁.Additive] [HasShift D ℤ] [F.CommShift ℤ]

/-- **The negative twist sees no image of `F`.** -/
theorem eq_zero_of_lineTwist_zero {G : C} {g₀ g₁}
    (hG : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 0) G g₀ g₁) {W : D} (f : G ⟶ F.obj W) :
    f = 0 := by
  have h := P.exists_inclusion_of_chartDifference_eq_zero ν₀ ν₁ F hts h₀ hB₀ h₁ (j := 0)
    (x₀ := g₀ ≫ Q₀.map (R₀.map f)) (x₁ := g₁ ≫ Q₁.map (R₁.map f))
    ((chartDifference_comp P ν₀ ν₁ _ g₀ g₁ f).trans
      ((congrArg (· ≫ _) hG.agree).trans zero_comp))
  obtain ⟨a, e₀, e₁⟩ := h
  have : LineSections.inclusion ℤ 0 a = 0 := by
    rw [Subsingleton.elim a 0, map_zero]
  rw [this, Prod.fst_zero, map_zero] at e₀
  rw [this, Prod.snd_zero, map_zero] at e₁
  exact hG.eq_zero_of_classes f e₀ e₁ (P.surjective_chartDifference_shift ν₀ ν₁ F hts h₀ hB₀ 0 W)

/-- **The left adjoint of `F` at the structure sheaf is `U`.** -/
theorem isUniversalArrowTo_of_classes {G : C} {g₀ g₁}
    (hG : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 1) G g₀ g₁) {η : G ⟶ F.obj U}
    (e₀ : g₀ ≫ Q₀.map (R₀.map η) = 𝟙 _) (e₁ : g₁ ≫ Q₁.map (R₁.map η) = 𝟙 _) :
    F.IsUniversalArrowTo η := by
  intro W
  have hc₀ : ∀ φ : U ⟶ W,
      g₀ ≫ Q₀.map (R₀.map (η ≫ F.map φ)) = (F ⋙ R₀ ⋙ Q₀).map φ := fun φ => by
    rw [R₀.map_comp, Q₀.map_comp, reassoc_of% e₀]
    rfl
  have hc₁ : ∀ φ : U ⟶ W,
      g₁ ≫ Q₁.map (R₁.map (η ≫ F.map φ)) = (F ⋙ R₁ ⋙ Q₁).map φ := fun φ => by
    rw [R₁.map_comp, Q₁.map_comp, reassoc_of% e₁]
    rfl
  refine ⟨fun φ φ' h => ?_, fun f => ?_⟩
  · have h' := (hc₀ φ).symm.trans ((congrArg (fun e => g₀ ≫ Q₀.map (R₀.map e)) h).trans (hc₀ φ'))
    have hs := h₀.bijective W
    refine Finsupp.single_injective 0 (hs.1 ?_)
    rw [Functor.polynomialHom_single, Functor.polynomialHom_single, pow_zero, End.one_def,
      id_comp, id_comp]
    exact h'
  · obtain ⟨a, ha₀, ha₁⟩ := P.exists_inclusion_of_chartDifference_eq_zero ν₀ ν₁ F hts h₀ hB₀ h₁
      (j := 1) (x₀ := g₀ ≫ Q₀.map (R₀.map f)) (x₁ := g₁ ≫ Q₁.map (R₁.map f))
      ((chartDifference_comp P ν₀ ν₁ _ g₀ g₁ f).trans
        ((congrArg (· ≫ _) hG.agree).trans zero_comp))
    have hi : LineSections.inclusion ℤ 1 a = (Finsupp.single 0 (a 0), Finsupp.single 0 (a 0)) := by
      simp [LineSections.inclusion]
    rw [hi, Functor.polynomialHom_single, pow_zero, End.one_def, id_comp] at ha₀ ha₁
    refine ⟨a 0, (sub_eq_zero.1 (hG.eq_zero_of_classes _ ?_ ?_
      (P.surjective_chartDifference_shift ν₀ ν₁ F hts h₀ hB₀ 1 W))).symm⟩
    · rw [R₀.map_sub, Q₀.map_sub, Preadditive.comp_sub, hc₀, ha₀, sub_self]
    · rw [R₁.map_sub, Q₁.map_sub, Preadditive.comp_sub, hc₁, ha₁, sub_self]

omit h₀ h₁ [Preadditive D] [R₀.Additive] [R₁.Additive] [F.Additive] [HasShift D ℤ]
  [F.CommShift ℤ] in
/-- **The two twists detect**: an object that receives no morphisms from them, nor does its
translate, has no classes on the parts. -/
theorem eq_zero_of_lineTwists (hB₁ : B₁.LocalizesAt s) {G G' : C} {g₀ g₁ g₀' g₁'}
    (hG : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 0) G g₀ g₁)
    (hG' : P.IsTwist ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 1) G' g₀' g₁') {X : C}
    (hX : ∀ f : G ⟶ X, f = 0) (hX₁ : ∀ f : G ⟶ X⟦(1 : ℤ)⟧, f = 0)
    (hX' : ∀ f : G' ⟶ X, f = 0) (hX₁' : ∀ f : G' ⟶ X⟦(1 : ℤ)⟧, f = 0) :
    (∀ x : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj (R₀.obj X), x = 0) ∧
      ∀ x : (F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj (R₁.obj X), x = 0 := by
  let u := coordinateUnit (B₀ := B₀) F t
  let c := P.chartIso ν₀ ν₁ X
  let ω := P.chartIso ν₀ ν₁ (F.obj U)
  let T : (B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) ⟶ B₁.obj (Q₁.obj (R₁.obj X))) ≃+
      (B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) ⟶ B₁.obj (Q₁.obj (R₁.obj X))) :=
    { toFun := fun y => u.val ≫ y
      invFun := fun y => u⁻¹.val ≫ y
      left_inv := fun y => ((assoc _ _ _).symm.trans (congrArg (· ≫ y) u.val_inv)).trans (id_comp y)
      right_inv := fun y =>
        ((assoc _ _ _).symm.trans (congrArg (· ≫ y) u.inv_val)).trans (id_comp y)
      map_add' := fun y z => Preadditive.comp_add _ _ _ _ y z }
  let f : ((F ⋙ R₀ ⋙ Q₀).obj U ⟶ Q₀.obj (R₀.obj X)) →+ _ :=
    AddMonoidHom.mk' (fun x => B₀.map x ≫ c.hom) fun x y => by
      rw [Functor.map_add, Preadditive.add_comp]
  let g : ((F ⋙ R₁ ⋙ Q₁).obj U ⟶ Q₁.obj (R₁.obj X)) →+ _ :=
    AddMonoidHom.mk' (fun x => -(u⁻¹.val ≫ ω.hom ≫ B₁.map x)) fun x y => by
      rw [Functor.map_add, Preadditive.comp_add, Preadditive.comp_add, neg_add]
  have hcomm : ∀ (n : ℕ) (y : B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) ⟶ B₁.obj (Q₁.obj (R₁.obj X))),
      (coordinateUnit (B₀ := B₀) F t ^ (-(n : ℤ))).val ≫ y = T.symm^[n] y := fun n y => by
    induction n with
    | zero => simp [End.one_def]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      change _ = u⁻¹.val ≫ _
      rw [← zpow_neg_one, coordinateUnit_zpow_comp,
        show -(n : ℤ) + -1 = -((n + 1 : ℕ) : ℤ) by omega]
  have hg : ∀ q, T.symm (g q) = g (s ≫ q) := fun q => by
    have h := chartIso_comp_map_pow P ν₀ ν₁ F hts 1
    rw [pow_one, Nat.cast_one, zpow_neg_one] at h
    change u⁻¹.val ≫ (-(u⁻¹.val ≫ ω.hom ≫ B₁.map q)) = -(u⁻¹.val ≫ ω.hom ≫ B₁.map (s ≫ q))
    rw [Preadditive.comp_neg, B₁.map_comp, reassoc_of% h]
  have hd₀ : ∀ x, P.chartDifference ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 0) X x = f x.1 + g x.2 :=
    fun x => by
      rw [chartDifference_apply, lineTwist, Nat.cast_zero, zero_sub, zpow_neg_one, assoc,
        sub_eq_add_neg]
      rfl
  have hd₁ : ∀ x, P.chartDifference ν₀ ν₁ (P.lineTwist ν₀ ν₁ F t 1) X x = f x.1 + T (g x.2) :=
    fun x => by
      rw [chartDifference_apply, lineTwist, Nat.cast_one, sub_self, zpow_zero, Units.val_one,
        End.one_def, id_comp, sub_eq_add_neg]
      refine congrArg (_ + ·) ?_
      change _ = u.val ≫ (-(u⁻¹.val ≫ ω.hom ≫ B₁.map x.2))
      rw [Preadditive.comp_neg]
      exact congrArg Neg.neg (T.apply_symm_apply _).symm
  refine (fun h => ⟨h.1, h.2.1⟩) (eq_zero_of_bijective_twists f g T (fun q => ⟨_, hg q⟩)
    (fun y => ?_) (fun y => ?_) (funext hd₀ ▸ hG.bijective_chartDifference hX hX₁)
    (funext hd₁ ▸ hG'.bijective_chartDifference hX' hX₁'))
  · obtain ⟨N, ψ, hψ⟩ := hB₁.exists_map_eq (ω.inv ≫ u.val ≫ (-y))
    refine ⟨N, ψ, ?_⟩
    have hc := chartIso_comp_map_pow P ν₀ ν₁ F hts N
    change _ = -(u⁻¹.val ≫ ω.hom ≫ B₁.map ψ)
    rw [← hψ, reassoc_of% hc, Iso.hom_inv_id_assoc, hcomm N, Preadditive.comp_neg,
      iterate_map_neg T.symm, Preadditive.comp_neg, neg_neg]
    change _ = T.symm (T.symm^[N] (T y))
    rw [← Function.iterate_succ_apply' T.symm, Function.iterate_succ_apply, T.symm_apply_apply]
  · obtain ⟨N, ψ, hψ⟩ := hB₀.exists_map_eq (Y := Q₀.obj (R₀.obj X)) (y ≫ c.inv)
    refine ⟨N, ψ, ?_⟩
    change _ = B₀.map ψ ≫ c.hom
    rw [← hψ, B₀.map_end_pow, assoc, assoc, c.inv_hom_id, comp_id]
    clear hψ ψ
    induction N generalizing y with
    | zero => simp [End.one_def]
    | succ N ih =>
      rw [Function.iterate_succ_apply, ih, pow_succ', End.mul_def]
      exact (assoc _ _ _).symm

end Twists

end Triangulated.GluedPair

end CategoryTheory

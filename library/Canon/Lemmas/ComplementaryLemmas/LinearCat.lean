import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs

/-!
# The 2-category of `k`-linear categories

`CategoryTheory.LinearCat k` is the 2-category `Lin_k`: its objects are the `k`-linear categories,
of which neither a zero object nor direct sums are asked, its 1-morphisms the `k`-linear functors,
and its 2-morphisms the natural transformations.
-/

namespace ComplementaryLemmas.LinearCat

open CategoryTheory

universe w v u

/-- `ℤ`-modules as a `ℤ`-linear category. -/
def intMod : LinearCat.{0, 0, 1} ℤ := ⟨ModuleCat.{0} ℤ⟩

/-- `ℚ`-vector spaces as a `ℤ`-linear category. -/
def ratModOverInt : LinearCat.{0, 0, 1} ℤ := ⟨ModuleCat.{0} ℚ⟩

/-- Complex vector spaces as a `ℂ`-linear category. -/
def complexMod : LinearCat.{0, 0, 1} ℂ := ⟨ModuleCat.{0} ℂ⟩

/-- The category with one object whose morphisms are the rational numbers is `ℚ`-linear. -/
def singleObjRat : LinearCat.{0, 0, 0} ℚ where
  carrier := SingleObj ℚ
  linear :=
    { homModule := fun _ _ => inferInstanceAs (Module ℚ ℚ)
      smul_comp := fun _ _ _ r f g => mul_left_comm (G := ℚ) g r f
      comp_smul := fun _ _ _ f r g => mul_assoc (G := ℚ) r g f }

/-- Direct sums are not asked of the objects of `Lin_k`: the `ℚ`-linear category with one object
whose morphisms are the rational numbers has no zero object. -/
theorem not_hasZeroObject_singleObjRat : ¬ Limits.HasZeroObject singleObjRat := by
  rintro ⟨X, hX⟩
  exact one_ne_zero (α := ℚ) (hX.eq_of_src (𝟙 X) (0 : ℚ))

/-- In a `k`-linear category the sets of morphisms are `k`-modules and composition is
`k`-bilinear. -/
theorem comp_bilinear {k : Type w} [CommRing k] (A : LinearCat.{w, v, u} k)
    {X Y Z : A} (c : k) (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    (c • f + f') ≫ g = c • (f ≫ g) + f' ≫ g ∧ f ≫ (c • g + g') = c • (f ≫ g) + f ≫ g' := by
  simp [Linear.smul_comp, Linear.comp_smul]

/-- In a `ℚ`-linear category no nonzero morphism is killed by `2`. -/
theorem eq_zero_of_two_nsmul_eq_zero (A : LinearCat.{0, v, u} ℚ) {X Y : A}
    (f : X ⟶ Y) (h : 2 • f = 0) : f = 0 := by
  have h' : (2 : ℚ) • f = 0 := by rw [← h, two_nsmul, two_smul]
  simpa using congrArg (fun g => (2⁻¹ : ℚ) • g) h'

/-- Something that is not a `ℚ`-linear category: the preadditive category of `ℤ`-modules, in
which twice the identity of `ℤ/2` vanishes. -/
theorem isEmpty_linear_rat_intMod : IsEmpty (Linear ℚ (ModuleCat.{0} ℤ)) := by
  refine ⟨fun _ => ?_⟩
  let A : LinearCat.{0, 0, 1} ℚ := ⟨ModuleCat.{0} ℤ⟩
  have h2 : (2 • 𝟙 (ModuleCat.of ℤ (ZMod 2)) : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2)) =
      0 := by
    ext x
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id, nsmul_eq_mul, Nat.cast_ofNat,
      Module.End.mul_apply, LinearMap.id_coe, id_eq, Module.End.ofNat_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    change (2 : ZMod 2) * x = 0
    rw [show (2 : ZMod 2) = 0 from by decide, zero_mul]
  have h : (𝟙 (ModuleCat.of ℤ (ZMod 2)) : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2)) = 0 :=
    eq_zero_of_two_nsmul_eq_zero A (X := ModuleCat.of ℤ (ZMod 2)) (Y := ModuleCat.of ℤ (ZMod 2))
      (𝟙 _) h2
  have h1 := congrArg (fun φ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) =>
    φ.hom (1 : ZMod 2)) h
  exact absurd h1 (by decide)

/-- A functor underlies a 1-morphism of `Lin_k` exactly when its maps on sets of morphisms are
`k`-linear. -/
theorem exists_functor_eq_iff {k : Type w} [CommRing k] {A B : LinearCat.{w, v, u} k}
    (F : A ⥤ B) :
    (∃ f : A ⟶ B, f.functor = F) ↔
      ∀ (X Y : A) (c : k) (g h : X ⟶ Y), F.map (c • g + h) = c • F.map g + F.map h := by
  constructor
  · rintro ⟨f, rfl⟩ X Y c g h
    rw [Functor.map_add, Functor.map_smul]
  · intro H
    have hadd : F.Additive := ⟨fun {X Y g h} => by simpa using H X Y 1 g h⟩
    have hlin : F.Linear k := ⟨fun {X Y} g c => by simpa using H X Y c g 0⟩
    exact ⟨⟨F⟩, rfl⟩

/-- Restriction of scalars from `ℚ`-vector spaces to `ℤ`-modules is `ℤ`-linear. -/
noncomputable def restrictScalars : ratModOverInt ⟶ intMod where
  functor := ModuleCat.restrictScalars (algebraMap ℤ ℚ)
  additive := inferInstanceAs (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).Additive
  linear := inferInstanceAs ((ModuleCat.restrictScalars (Algebra.ofId ℤ ℚ).toRingHom).Linear ℤ)

/-- The functor on complex vector spaces that lets a scalar act through its conjugate. -/
noncomputable def conj : complexMod ⥤ complexMod :=
  ModuleCat.restrictScalars (starRingEnd ℂ)

/-- Conjugation is additive. -/
theorem additive_conj : conj.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars (starRingEnd ℂ)).Additive

/-- A functor between `ℂ`-linear categories that is additive but underlies no 1-morphism of
`Lin_ℂ`: conjugation sends `i • 𝟙` to `(-i) • 𝟙`. -/
theorem not_exists_functor_eq_conj : ¬ ∃ f : complexMod ⟶ complexMod, f.functor = conj := by
  rintro ⟨f, hf⟩
  have h : conj.Linear ℂ := hf ▸ f.linear
  have h1 : (ModuleCat.restrictScalars (starRingEnd ℂ)).map (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ)) =
      Complex.I • (ModuleCat.restrictScalars (starRingEnd ℂ)).map (𝟙 (ModuleCat.of ℂ ℂ)) :=
    h.map_smul (𝟙 (ModuleCat.of ℂ ℂ)) Complex.I
  let x : ↑((ModuleCat.restrictScalars (starRingEnd ℂ)).obj (ModuleCat.of ℂ ℂ)) := (1 : ℂ)
  have h2 := congrArg (fun φ : (ModuleCat.restrictScalars (starRingEnd ℂ)).obj (ModuleCat.of ℂ ℂ) ⟶
    (ModuleCat.restrictScalars (starRingEnd ℂ)).obj (ModuleCat.of ℂ ℂ) => φ.hom x) h1
  change Complex.I * 1 = (starRingEnd ℂ) Complex.I * 1 at h2
  have h3 := congrArg Complex.im h2
  norm_num at h3

/-- The 1-morphisms of `Lin_k` are the additive `k`-linear functors. -/
def homEquiv {k : Type w} [CommRing k] (A B : LinearCat.{w, v, u} k) :
    (A ⟶ B) ≃ {F : A ⥤ B // F.Additive ∧ F.Linear k} where
  toFun f := ⟨f.functor, f.additive, f.linear⟩
  invFun F := { functor := F.1, additive := F.2.1, linear := F.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 2-morphisms of `Lin_k` are the natural transformations. -/
def hom₂Equiv {k : Type w} [CommRing k] {A B : LinearCat.{w, v, u} k} (f g : A ⟶ B) :
    (f ⟶ g) ≃ (f.functor ⟶ g.functor) :=
  Equiv.refl _

/-- Composition of 1-morphisms of `Lin_k` is composition of functors, and the identity is the
identity functor. -/
theorem comp_functor {k : Type w} [CommRing k] {A B C : LinearCat.{w, v, u} k}
    (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).functor = f.functor ⋙ g.functor ∧ (𝟙 A : A ⟶ A).functor = 𝟭 A :=
  ⟨rfl, rfl⟩

end ComplementaryLemmas.LinearCat

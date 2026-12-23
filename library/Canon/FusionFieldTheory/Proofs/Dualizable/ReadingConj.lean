/-
Readings of bimodule categories carried along equivalences of their objects.
-/
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading

/-!
# Readings along equivalences of objects

Objects of a bicategory equivalent to those of a reading are the objects of a reading: the
1-morphisms and the 2-morphisms are conjugated by the equivalences.

## Main definitions and results

* `FusionFieldTheory.Dualizable.TCReading.conj`: the conjugated reading, with
  `nonempty_adjunction_conj` for adjunctions and `exists_conj_one_iso` for surjectivity on
  1-morphisms.
-/

namespace FusionFieldTheory.Dualizable.TCReading

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

universe w w₁ v₁ u₁

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : TCReading k B)
  {x : FinTensorCat.{w, w, w + 1} k → B}
  (e : ∀ C : FinTensorCat.{w, w, w + 1} k, Bicategory.Equivalence (R.pt C) (x C))

/-- Conjugation by the equivalences is an equivalence of the categories of 1-morphisms. -/
noncomputable def conjEquivalence (C D : FinTensorCat.{w, w, w + 1} k) :
    (R.pt C ⟶ R.pt D) ≌ (x C ⟶ x D) :=
  ((e D).postcompEquivalence (R.pt C)).trans ((e C).precompEquivalence (x D)).symm

/-- An equivalence followed by its inverse cancels in front of a 1-morphism. -/
def cancelIso {a b c : B} (E : Bicategory.Equivalence a b) (N : a ⟶ c) : E.hom ≫ E.inv ≫ N ≅ N :=
  (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso E.unit.symm _ ≪≫ λ_ _

/-- The cancellation is natural in the 1-morphism. -/
theorem cancelIso_natural {a b c : B} (E : Bicategory.Equivalence a b) {N N' : a ⟶ c}
    (g : N ⟶ N') : E.hom ◁ E.inv ◁ g ≫ (cancelIso E N').hom = (cancelIso E N).hom ≫ g := by
  simp only [cancelIso, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Category.assoc]
  rw [Bicategory.associator_inv_naturality_right_assoc, Bicategory.whisker_exchange_assoc,
    Bicategory.leftUnitor_naturality]

/-- The conjugates of two composable 1-morphisms compose to the conjugate of their composite. -/
def conjCompIso {C D E : FinTensorCat.{w, w, w + 1} k} (M : R.pt C ⟶ R.pt D)
    (N : R.pt D ⟶ R.pt E) :
    ((e C).inv ≫ M ≫ (e D).hom) ≫ (e D).inv ≫ N ≫ (e E).hom ≅
      (e C).inv ≫ (M ≫ N) ≫ (e E).hom :=
  α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso (e C).inv (α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso M (cancelIso (e D) _) ≪≫ (α_ _ _ _).symm)

/-- The composition of conjugates is natural in both 1-morphisms. -/
theorem conjCompIso_natural {C D E : FinTensorCat.{w, w, w + 1} k} {M M' : R.pt C ⟶ R.pt D}
    {N N' : R.pt D ⟶ R.pt E} (f : M ⟶ M') (g : N ⟶ N') :
    (((e C).inv ◁ (f ▷ (e D).hom)) ▷ ((e D).inv ≫ N ≫ (e E).hom) ≫
        ((e C).inv ≫ M' ≫ (e D).hom) ◁ ((e D).inv ◁ (g ▷ (e E).hom))) ≫
        (R.conjCompIso e M' N').hom =
      (R.conjCompIso e M N).hom ≫ (e C).inv ◁ ((f ▷ N ≫ M' ◁ g) ▷ (e E).hom) := by
  have h₁ : M' ◁ (e D).hom ◁ (e D).inv ◁ (g ▷ (e E).hom) ≫
      M' ◁ (cancelIso (e D) (N' ≫ (e E).hom)).hom =
      M' ◁ (cancelIso (e D) (N ≫ (e E).hom)).hom ≫ M' ◁ (g ▷ (e E).hom) := by
    rw [← Bicategory.whiskerLeft_comp, cancelIso_natural, Bicategory.whiskerLeft_comp]
  have h₂ : f ▷ ((e D).hom ≫ (e D).inv ≫ N ≫ (e E).hom) ≫
      M' ◁ (cancelIso (e D) (N ≫ (e E).hom)).hom =
      M ◁ (cancelIso (e D) (N ≫ (e E).hom)).hom ≫ f ▷ (N ≫ (e E).hom) :=
    (Bicategory.whisker_exchange _ _).symm
  calc
    _ = (α_ _ _ _).hom ≫ (e C).inv ◁ ((α_ _ _ _).hom ≫
        f ▷ ((e D).hom ≫ (e D).inv ≫ N ≫ (e E).hom) ≫
          (M' ◁ (e D).hom ◁ (e D).inv ◁ (g ▷ (e E).hom) ≫
            M' ◁ (cancelIso (e D) (N' ≫ (e E).hom)).hom) ≫ (α_ _ _ _).inv) := by
      simp only [conjCompIso, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
      bicategory
    _ = (α_ _ _ _).hom ≫ (e C).inv ◁ ((α_ _ _ _).hom ≫
        M ◁ (cancelIso (e D) (N ≫ (e E).hom)).hom ≫
          f ▷ (N ≫ (e E).hom) ≫ M' ◁ (g ▷ (e E).hom) ≫ (α_ _ _ _).inv) := by
      simp only [h₁, Category.assoc, reassoc_of% h₂]
    _ = _ := by
      simp only [conjCompIso, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
      bicategory

/-- **The reading conjugated along equivalences of its objects.** -/
noncomputable def conj : TCReading k B where
  pt := x
  one {C D} M := (e C).inv ≫ R.one M ≫ (e D).hom
  two {C D _ _} f := (e C).inv ◁ (R.two f ▷ (e D).hom)
  two_id M := by simp [R.two_id]
  two_comp f g := by simp [R.two_comp]
  two_eq_iff {C D _ _ _ _} :=
    (R.conjEquivalence e C D).functor.map_injective.eq_iff.trans R.two_eq_iff
  exists_two {C D _ _} φ := by
    obtain ⟨ψ, hψ⟩ := (R.conjEquivalence e C D).functor.map_surjective φ
    obtain ⟨f, rfl⟩ := R.exists_two ψ
    exact ⟨f, hψ⟩
  unit C := Bicategory.whiskerLeftIso (e C).inv
    (Bicategory.whiskerRightIso (R.unit C) _ ≪≫ λ_ _) ≪≫ (e C).counit
  comp {C D E M N P} c := R.conjCompIso e (R.one M) (R.one N) ≪≫
    Bicategory.whiskerLeftIso (e C).inv (Bicategory.whiskerRightIso (R.comp c) (e E).hom)
  comp_natural {C D E M M' N N' P P' c c' F G H} h := by
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Category.assoc]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, R.conjCompIso_natural e,
      Category.assoc, Category.assoc, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
      R.comp_natural h, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]

/-- The inverse of an equivalence is left adjoint to it. -/
def invAdjunction {a b : B} (E : Bicategory.Equivalence a b) : E.inv ⊣ E.hom where
  unit := E.counit.inv
  counit := E.unit.inv
  left_triangle := by
    rw [← Bicategory.rightZigzagIso_inv, Bicategory.Equivalence.right_triangle]
    rfl
  right_triangle := by
    rw [← Bicategory.leftZigzagIso_inv, E.left_triangle]
    rfl

/-- An adjunction between read 1-morphisms gives one between their conjugates. -/
theorem nonempty_adjunction_conj {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}
    {N : FinBimodCat k D C} (adj : R.one M ⊣ R.one N) :
    Nonempty ((R.conj e).one M ⊣ (R.conj e).one N) :=
  ⟨(((invAdjunction (e C)).comp adj).comp
    { unit := (e D).unit.hom
      counit := (e D).counit.hom
      left_triangle := (e D).left_triangle_hom
      right_triangle := (e D).right_triangle_hom }).ofIsoLeft (α_ _ _ _)⟩

/-- Every 1-morphism between the new objects is read when every one between the old ones is. -/
theorem exists_conj_one_iso {C D : FinTensorCat.{w, w, w + 1} k}
    (h : ∀ f : R.pt C ⟶ R.pt D, ∃ M, Nonempty (R.one M ≅ f)) (f : x C ⟶ x D) :
    ∃ M, Nonempty ((R.conj e).one M ≅ f) := by
  obtain ⟨M, ⟨i⟩⟩ := h ((R.conjEquivalence e C D).functor.objPreimage f)
  exact ⟨M, ⟨(R.conjEquivalence e C D).functor.mapIso i ≪≫
    (R.conjEquivalence e C D).functor.objObjPreimageIso f⟩⟩

end FusionFieldTheory.Dualizable.TCReading

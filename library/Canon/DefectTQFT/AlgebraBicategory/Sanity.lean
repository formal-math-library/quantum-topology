/-
Tests for the bicategory of algebras.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Canon.Lemmas.Checks.SemisimpleObject
import Canon.Lemmas.DefectTQFT.BimodStructure
import Canon.Lemmas.DefectTQFT.DualNumberNotSemisimple
import Canon.Lemmas.DefectTQFT.FieldAlgebra
import Canon.Lemmas.DefectTQFT.LineBimodules
import Canon.Lemmas.DefectTQFT.SymmetricFrobeniusPivotal
import Canon.Lemmas.TensorCat.SwappedPairs
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.Morita.ToBimod
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.OneSidedSemisimple
import Canon.Lemmas.TensorCat.RightModule.Separable
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.SymmetricFrobenius.Sanity
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.TensorCat.FRS.MoritaEquivalence.Sanity

/-!
# Tests for the bicategory of algebras

* The objects are the algebras, each once, and the bicategory is `Bimod.monBicategory` on the
  wrapped monoid objects.
* The composite of bimodules is the tensor product over the middle algebra, in the sense of
  `BimoduleStructure.IsTensorOver`, and the coherence morphisms are those of that quotient.
* Composition is in diagrammatic order: of the lines `(0, 1)` and `(1, 1)` between two copies of
  the pairs, given by the two coordinates, the composite in this order is nonzero, in the other
  zero.
* Algebras are equivalent in it exactly when they are Morita equivalent by bimodules, and so are
  Frobenius algebras: the field is equivalent to the matrices and not to the pairs.
* The field and the pairs are semisimple algebras and the dual numbers are none; the dual numbers
  are no object of either sub-bicategory. A zero algebra is an object of both.
* The unit algebra is semisimple exactly when the category is. So the ring of integers, a
  separable algebra of abelian groups, is no semisimple algebra.
* The field with two elements is a semisimple algebra among the abelian groups, which are not
  semisimple, and an inseparable field extension is one, which is not separable.
* An algebra with semisimple right modules is one even when its left modules are not semisimple.
* The field, the pairs, the zero algebra and, not commutative, the matrices with twice the trace
  are Δ-separable symmetric Frobenius algebras; the field with counit `2` and the matrices with a
  twisted trace are none.
* In every pivotal category such an algebra `A` has `η ≫ ε = dim A`, is its own dual by the
  pairing, and its right modules are comodules whose coaction splits the action; a haploid one in
  a semisimple category is special.
* The pivotal structure matters: in the representations of the group with two elements the
  exchanged pairs are one, of dimension `2`, for the trivial twist and none for the parity.
* Every bimodule, and every morphism of bimodules, is one of the full sub-bicategories.
* For modules over a commutative ring the bicategory is `Morita.Alg2.bicategory`.
-/

namespace DefectTQFT.AlgebraBicategorySanity

universe v u

open CategoryTheory Bicategory MonoidalCategory Limits MonObj ComonObj TensorCat
  SymmetricFrobeniusModels DomainWallModels Frobenius

/-- The objects are the algebras: every algebra is one, and only once. -/
theorem bijective_toMon (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Function.Bijective (AlgebraBicat.toMon : AlgebraBicat C → Mon C) :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg _ h, fun A => ⟨⟨A⟩, rfl⟩⟩

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A B D E : AlgebraBicat C}

/-- A composite is the tensor product over the middle algebra. -/
theorem comp_isTensorOver (M : A ⟶ B) (N : B ⟶ D) :
    (BimodStructure.of M).IsTensorOver (BimodStructure.of N) (BimodStructure.of (M ≫ N))
      (Bimod.tensorπ M N) :=
  BimodStructure.isTensorOver M N

/-- The bicategory of algebras is that of monoid objects and bimodules of Mathlib, read on the
wrapped monoid objects. -/
theorem bicategory_eq_monBicategory (M : A ⟶ B) (N : B ⟶ D) (L : D ⟶ E) {N' : B ⟶ D} (g : N ⟶ N') :
    letI := Bimod.monBicategory (C := C)
    (A ⟶ B) = (A.toMon ⟶ B.toMon) ∧
      (𝟙 A : A ⟶ A) = (𝟙 A.toMon : A.toMon ⟶ A.toMon) ∧
      M ≫ N = CategoryStruct.comp (obj := Mon C) M N ∧
      Bicategory.whiskerLeft M g = Bicategory.whiskerLeft (B := Mon C) M g ∧
      (Bicategory.associator M N L).hom = (Bicategory.associator (B := Mon C) M N L).hom ∧
      (Bicategory.leftUnitor M).hom = (Bicategory.leftUnitor (B := Mon C) M).hom ∧
      (Bicategory.rightUnitor M).hom = (Bicategory.rightUnitor (B := Mon C) M).hom := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The unit of an algebra is the algebra acting on itself by multiplication. -/
theorem unit_actions (A : AlgebraBicat C) :
    (𝟙 A : A ⟶ A).X = A.toMon.X ∧ (𝟙 A : A ⟶ A).actLeft = μ[A.toMon.X] ∧
      (𝟙 A : A ⟶ A).actRight = μ[A.toMon.X] :=
  ⟨rfl, rfl, rfl⟩

/-- The left unit law is the action. -/
theorem leftUnitor_value (M : A ⟶ B) :
    Bimod.tensorπ (Bimod.regular A.toMon) M ≫ (Bicategory.leftUnitor M).hom.hom = M.actLeft :=
  Bimod.tensorπ_leftUnitor_hom M

/-- The right unit law is the action. -/
theorem rightUnitor_value (M : A ⟶ B) :
    Bimod.tensorπ M (Bimod.regular B.toMon) ≫ (Bicategory.rightUnitor M).hom.hom = M.actRight :=
  Bimod.tensorπ_rightUnitor_hom M

/-- Whiskering is tensoring with the identity. -/
theorem whiskerLeft_value (M : A ⟶ B) {N N' : B ⟶ D} (g : N ⟶ N') :
    Bimod.tensorπ M N ≫ (Bicategory.whiskerLeft M g).hom = M.X ◁ g.hom ≫ Bimod.tensorπ M N' :=
  Bimod.tensorπ_whiskerLeft_hom M g

/-- An equivalence of algebras is a Morita equivalence by bimodules. -/
theorem equivalence_isBimoduleMoritaEquivalent (e : Bicategory.Equivalence A B) :
    IsBimoduleMoritaEquivalent A.toMon.X B.toMon.X :=
  ⟨_, _, BimodStructure.of e.hom, BimodStructure.of e.inv,
    ⟨_, BimodStructure.isTensorOver_self _ _ e.unit.symm⟩,
    ⟨_, BimodStructure.isTensorOver_self _ _ e.counit⟩⟩

/-- Algebras are equivalent exactly when they are Morita equivalent by bimodules. -/
theorem nonempty_equivalence_iff :
    Nonempty (Bicategory.Equivalence A B) ↔ IsBimoduleMoritaEquivalent A.toMon.X B.toMon.X := by
  refine ⟨fun ⟨e⟩ => equivalence_isBimoduleMoritaEquivalent e, fun h => ?_⟩
  obtain ⟨M, N, ⟨e⟩, ⟨f⟩⟩ := MoritaEquivalenceSanity.isBimoduleMoritaEquivalent_iff.1 h
  exact ⟨.mkOfAdjointifyCounit (a := A) (b := B) (f := M) (g := N) e.symm f⟩

end General

section Modules

open Morita

/-- For modules over a commutative ring `k` this is the bicategory `Morita.Alg2.bicategory` of
`k`-algebras: every algebra is that of a `k`-algebra, and identities, composites and 2-morphisms
correspond. -/
theorem modules_eq_alg2 (k : Type) [CommRing k] (A B D : Alg2 k) (M M' : A ⟶ B) (N : B ⟶ D) :
    let F (X : Alg2 k) : AlgebraBicat (ModuleCat k) := ⟨X.toMon⟩
    let G {X Y : Alg2 k} (L : X ⟶ Y) : F X ⟶ F Y := BimoduleCat.toBimod L
    (∀ R : AlgebraBicat (ModuleCat k), ∃ X : Alg2 k, Nonempty ((F X).toMon ≅ R.toMon)) ∧
      Nonempty (𝟙 (F A) ≅ G (𝟙 A)) ∧ Nonempty (G M ≫ G N ≅ G (M ≫ N)) ∧
      Function.Bijective (BimoduleCat.toBimodHom : (M ⟶ M') → (G M ⟶ G M')) :=
  ⟨fun R => ⟨⟨ModuleCat.monModuleEquivalenceAlgebra.functor.obj R.toMon⟩,
    ⟨(ModuleCat.monModuleEquivalenceAlgebra.unitIso.app R.toMon).symm⟩⟩,
    ⟨BimoduleCat.regularIso A⟩, ⟨BimoduleCat.tensorIso M N⟩,
    fun _ _ h => congrArg BimoduleCat.ofBimodHom h, fun g => ⟨BimoduleCat.ofBimodHom g, rfl⟩⟩

end Modules

section Forget

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- All bimodules between semisimple algebras are 1-morphisms, none twice. -/
theorem semisimple_all_bimodules [Preadditive C] [MonoidalPreadditive C]
    (A B : SemisimpleAlgebraBicat C) :
    Function.Bijective fun M : A ⟶ B => (InducedBicategory.forget
      (F := (SemisimpleAlgebra.toAlgebraBicat :
        SemisimpleAlgebra C → AlgebraBicat C))).toPseudofunctor.map M :=
  ⟨fun _ _ h => InducedBicategory.hom_ext h, fun M => ⟨InducedBicategory.mkHom M, rfl⟩⟩

/-- All bimodules between Frobenius algebras are 1-morphisms, none twice: nothing is asked of
their relation to the coproducts. -/
theorem frobenius_all_bimodules [RightRigidCategory C] [PivotalCategoryB C]
    (F G : FrobeniusAlgebraBicat C) :
    Function.Bijective fun M : F ⟶ G => (InducedBicategory.forget
      (F := (SymmetricFrobeniusAlgebra.toAlgebraBicat :
        SymmetricFrobeniusAlgebra C → AlgebraBicat C))).toPseudofunctor.map M :=
  ⟨fun _ _ h => InducedBicategory.hom_ext h, fun M => ⟨InducedBicategory.mkHom M, rfl⟩⟩

/-- Objects of a full sub-bicategory are equivalent in it when they are in the whole one. -/
theorem nonempty_equivalence_induced_iff {S T : Type*} [Bicategory T] {φ : S → T}
    (a b : InducedBicategory T φ) :
    Nonempty (Bicategory.Equivalence a b) ↔ Nonempty (Bicategory.Equivalence (φ a) (φ b)) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · exact ⟨.mkOfAdjointifyCounit (f := e.hom.hom) (g := e.inv.hom)
      ⟨e.unit.hom.hom, e.unit.inv.hom, congrArg InducedBicategory.Hom₂.hom e.unit.hom_inv_id,
        congrArg InducedBicategory.Hom₂.hom e.unit.inv_hom_id⟩
      ⟨e.counit.hom.hom, e.counit.inv.hom,
        congrArg InducedBicategory.Hom₂.hom e.counit.hom_inv_id,
        congrArg InducedBicategory.Hom₂.hom e.counit.inv_hom_id⟩⟩
  · exact ⟨.mkOfAdjointifyCounit (f := InducedBicategory.mkHom e.hom)
      (g := InducedBicategory.mkHom e.inv) (InducedBicategory.isoMk e.unit)
      (InducedBicategory.isoMk e.counit)⟩

/-- Frobenius algebras are equivalent exactly when they are Morita equivalent by bimodules: their
counits do not matter. -/
theorem frobenius_nonempty_equivalence_iff [RightRigidCategory C] [PivotalCategoryB C]
    (F G : SymmetricFrobeniusAlgebra C) :
    Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat C) F G) ↔
      IsBimoduleMoritaEquivalent F.obj G.obj :=
  (nonempty_equivalence_induced_iff (S := SymmetricFrobeniusAlgebra C) F G).trans
    nonempty_equivalence_iff

end Forget

section UnitAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The unit algebra is semisimple exactly when the category is: its right modules are the
objects. -/
theorem exists_semisimple_unit_iff :
    (∃ S : SemisimpleAlgebra C, S.toAlgebraBicat = AlgebraBicat.of (𝟙_ C)) ↔
      TensorCat.IsSemisimple C := by
  have hact (N : RightMod (𝟙_ C)) : N.act = (ρ_ N.X).hom := by simpa using N.act_one
  have : (RightMod.forget (𝟙_ C)).Full :=
    ⟨fun {N P} f => ⟨⟨f, by rw [hact, hact]; exact (rightUnitor_naturality f).symm⟩, rfl⟩⟩
  have : (RightMod.forget (𝟙_ C)).EssSurj :=
    ⟨fun X => ⟨⟨X, (ρ_ X).hom, by simp, by simp [MonoidalCategory.unitors_equal]⟩, ⟨Iso.refl X⟩⟩⟩
  have : (RightMod.forget (𝟙_ C)).IsEquivalence := { }
  rw [← isSemisimple_congr (RightMod.forget (𝟙_ C)).asEquivalence]
  exact ⟨fun ⟨⟨_, h⟩, e⟩ => by subst e; exact h, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- The ring of integers, the unit algebra of abelian groups, is separable and not semisimple. -/
theorem integers_not_semisimple :
    ¬ ∃ S : SemisimpleAlgebra (ModuleCat.{0} ℤ),
      S.toAlgebraBicat = AlgebraBicat.of (𝟙_ (ModuleCat.{0} ℤ)) := by
  rw [exists_semisimple_unit_iff]
  intro h
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2)
  have : Mono f := (ModuleCat.mono_iff_injective f).2 fun (a b : ℤ) hab =>
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) hab
  obtain ⟨r, hr⟩ :=
    (Checks.SemisimpleObject.isSplitMono (h.isSemisimpleObject _) f).exists_splitMono
  let g : ℤ →ₗ[ℤ] ℤ := r.hom
  have h1 : g ((2 : ℤ) • 1) = 1 := congrArg (fun t => t.hom (1 : ℤ)) hr
  rw [map_smul, smul_eq_mul] at h1
  omega

end UnitAlgebra

section Fields

open FieldAlgebra

/-- The category need not be semisimple: in the finitely generated abelian groups the field with two
elements is a semisimple algebra. -/
theorem exists_semisimple_zmod :
    ¬ TensorCat.IsSemisimple (FGModuleCat.{0} ℤ) ∧ ∃ S : SemisimpleAlgebra (FGModuleCat.{0} ℤ),
      S.toAlgebraBicat = @AlgebraBicat.of _ _ _ (FGModuleCat.of ℤ (ZMod 2)) (monObj ℤ (ZMod 2)) := by
  refine ⟨fun h => ?_, ⟨_, isSemisimple_rightMod⟩, rfl⟩
  let f : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ ℤ := FGModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2)
  have : Mono f := ⟨fun {Z} g g' hg => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun z => mul_left_cancel₀ (two_ne_zero (α := ℤ))
      (congrArg (fun t => t.hom.hom z) hg)))⟩
  obtain ⟨r, hr⟩ :=
    (Checks.SemisimpleObject.isSplitMono (h.isSemisimpleObject _) f).exists_splitMono
  let g : ℤ →ₗ[ℤ] ℤ := r.hom.hom
  have h1 : g ((2 : ℤ) • 1) = 1 := congrArg (fun t => t.hom.hom (1 : ℤ)) hr
  rw [map_smul, smul_eq_mul] at h1
  omega

/-- The algebra need not be separable: an inseparable field extension is a semisimple algebra. -/
theorem exists_semisimple_not_separable :
    ∃ (k : Type) (_ : Field k) (S : SemisimpleAlgebra (FGModuleCat.{0} k)),
      ¬ IsSeparableAlgebra S.toAlgebraBicat.toMon.X := by
  obtain ⟨k, L, _, _, _, _, h⟩ := exists_finite_not_isSeparable
  exact ⟨k, inferInstance,
    ⟨@AlgebraBicat.of _ _ _ (FGModuleCat.of k L) (monObj k L), isSemisimple_rightMod⟩,
    fun hs => h (isSeparable_of_isSeparableAlgebra hs)⟩

end Fields

section OneSided

open FurtherNotions.OneSidedSemisimple

/-- Right modules count, not left ones: the algebra `a` is semisimple, although its left modules
form no semisimple category, by `not_isSemisimple_leftMod`. -/
theorem exists_semisimple_oneSided :
    ∃ S : SemisimpleAlgebra Element, S.toAlgebraBicat = AlgebraBicat.of Element.a :=
  ⟨⟨_, isSemisimple_rightMod⟩, rfl⟩

end OneSided

section ZeroCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A zero algebra is an object of the bicategory of Frobenius algebras. -/
theorem nonempty_frobenius_of_isZero [RightRigidCategory C] [PivotalCategoryB C]
    (h : ∀ X : C, IsZero X) : Nonempty (FrobeniusAlgebraBicat C) :=
  let _ : FrobeniusObj (𝟙_ C) := FrobeniusObj.instTensorUnit
  ⟨({ obj := 𝟙_ C, isDeltaSeparableSymmetric := ⟨(h _).eq_of_src _ _, (h _).eq_of_src _ _⟩ } :
    SymmetricFrobeniusAlgebra C)⟩

/-- A zero algebra is an object of the bicategory of semisimple algebras. -/
theorem nonempty_semisimple_of_isZero [Preadditive C] [MonoidalPreadditive C]
    (h : ∀ X : C, IsZero X) : Nonempty (SemisimpleAlgebraBicat C) := by
  refine ⟨(⟨AlgebraBicat.of (𝟙_ C), ⟨fun M => ?_⟩⟩ : SemisimpleAlgebra C)⟩
  have hM : IsZero M := (IsZero.iff_id_eq_zero _).2 (RightMod.hom_ext ((h _).eq_of_src _ _))
  let b : Bicone (Fin.elim0 : Fin 0 → TensorCat.RightMod (𝟙_ C)) :=
    { pt := M, π := fun j => j.elim0, ι := fun j => j.elim0, ι_π := fun j => j.elim0 }
  exact ⟨0, _, b, fun j => j.elim0,
    ⟨⟨{ lift := fun s => 0
        fac := fun s j => j.as.elim0
        uniq := fun s m _ => hM.eq_of_tgt _ _ },
      { desc := fun s => 0
        fac := fun s j => j.as.elim0
        uniq := fun s m _ => hM.eq_of_src _ _ }⟩⟩, ⟨Iso.refl M⟩⟩

end ZeroCategory

section Properties

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (F : SymmetricFrobeniusAlgebra C)

/-- The counit takes the dimension on the unit. -/
theorem unit_counit_eq_dim : η[F.obj] ≫ ε[F.obj] = PivotalCategoryB.dim F.obj :=
  DefectTQFT.unit_counit_eq_dim F.isDeltaSeparableSymmetric

/-- Both maps that the pairing gives are one isomorphism with the dual. -/
theorem pairing_identifies_dual :
    IsIso (pairingMapRight F.obj ε[F.obj]) ∧ IsIso (pairingMapPivotal F.obj ε[F.obj]) :=
  ⟨isIso_pairingMapRight F.obj,
    F.isDeltaSeparableSymmetric.symmetric ▸ isIso_pairingMapRight F.obj⟩

/-- Every right module is a comodule, and the coaction splits the action. -/
theorem module_is_comodule (M : RightMod F.obj) :
    coaction M ≫ M.X ◁ ε[F.obj] = (ρ_ M.X).inv ∧
      coaction M ≫ M.X ◁ Δ[F.obj] =
          coaction M ≫ coaction M ▷ F.obj ≫ (MonoidalCategory.associator M.X F.obj F.obj).hom ∧
      coaction M ≫ M.act = 𝟙 M.X :=
  ⟨coaction_counit M, coaction_coassoc M,
    coaction_act M F.isDeltaSeparableSymmetric.comul_mul⟩

/-- A haploid one in a semisimple category is special: the dimension and `η ≫ ε` are not zero. -/
theorem special_of_haploid {k : Type} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]
    [TensorCat.IsSemisimple C] (h : Module.finrank k (𝟙_ C ⟶ F.obj) = 1) :
    η[F.obj] ≫ ε[F.obj] ≠ 0 ∧ PivotalCategoryB.dim F.obj ≠ 0 :=
  ⟨Walls.unit_counit_ne_zero h, unit_counit_eq_dim F ▸ Walls.unit_counit_ne_zero h⟩

end Properties

section SignLine

open SwappedPairs SignAlgebra

attribute [local instance] SwappedPairs.frobenius

/-- For the trivial twist the exchanged pairs are one, of dimension `2`. -/
theorem exists_frobenius_exchanged :
    letI := twistPivotal (Iso.refl (𝟭 SVec.Rep)) (isRibbon_refl_of_symmetric (C := SVec.Rep)).1
    ∃ F : SymmetricFrobeniusAlgebra SVec.Rep, F.obj = obj ∧
      (PivotalCategoryB.dim F.obj).hom.hom.hom (1 : ℂ) = (2 : ℂ) := by
  let _ := twistPivotal (Iso.refl (𝟭 SVec.Rep)) (isRibbon_refl_of_symmetric (C := SVec.Rep)).1
  let F : SymmetricFrobeniusAlgebra SVec.Rep :=
    { obj := obj
      isDeltaSeparableSymmetric :=
        (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
          isRibbon_refl_of_symmetric _).2 ⟨SwappedPairs.comul_mul, isSymmetric_refl⟩ }
  refine ⟨F, rfl, ?_⟩
  rw [← unit_counit_eq_dim F]
  change Frobenius.weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (1 : Fin 2 → ℂ) = 2
  simp [Frobenius.weightedForm_apply]

/-- For the parity, in which the sign line has dimension `-1`, they are none. -/
theorem exchanged_parity_not_frobenius :
    letI := twistPivotal parityTwist isRibbon_parityTwist.1
    ¬ ∃ F : SymmetricFrobeniusAlgebra SVec.Rep,
      F.obj = obj ∧ HEq F.frobenius SwappedPairs.frobenius := by
  let _ := twistPivotal parityTwist isRibbon_parityTwist.1
  rintro ⟨⟨_, h⟩, rfl, hF⟩
  subst hF
  have hs := ((SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
    isRibbon_parityTwist obj).1 h).2
  rw [isSymmetricAlgebra_iff_pairing] at hs
  have h0 := congrArg (fun t : obj ⟶ 𝟙_ SVec.Rep =>
      t.hom.hom.hom (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)) (SwappedPairs.form_eq_zero ε[obj] hs)
  change Frobenius.weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (Pi.single 0 1) = 0 at h0
  simp [Frobenius.weightedForm_apply] at h0

end SignLine

section Vec

/-- The field is not equivalent to the pairs. -/
theorem unit_not_equivalent_pairs
    [∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    ¬ Nonempty (Bicategory.Equivalence (AlgebraBicat.of (𝟙_ (FGModuleCat.{0} ℚ)))
      (@AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _ (FGModuleCat.of ℚ (Fin 2 → ℚ))
        pairs.toMonObj)) := by
  rintro ⟨e⟩
  let _ : MonObj (FGModuleCat.of ℚ (Fin 2 → ℚ)) := pairs.toMonObj
  let _ : MonObj (FGModuleCat.of ℚ (Fin 1 → ℚ)) := (line 1).toMonObj
  have hne : ¬ IsZero (FGModuleCat.of ℚ (Fin 1 → ℚ)) := fun hz =>
    one_ne_zero (α := ℚ)
      (congrArg (fun f => f.hom.hom (fun _ => (1 : ℚ)) 0) ((IsZero.iff_id_eq_zero _).1 hz))
  have := proj_isMonHom 0
  have := proj_isMonHom 1
  exact product_not_moritaEquivalent_unit (proj 0) (proj 1) pairsIsLimit hne hne
    (equivalence_isBimoduleMoritaEquivalent e)

/-- The tensor product of vector spaces preserves colimits. -/
theorem fg_preserves :
    (∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)) ∧
      ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  ⟨IsMultitensor.preservesColimits_tensorLeft ℚ, IsMultitensor.preservesColimits_tensorRight ℚ⟩

/-- The field is a semisimple algebra. -/
theorem exists_semisimple_unit :
    ∃ S : SemisimpleAlgebra (FGModuleCat.{0} ℚ),
      S.toAlgebraBicat = AlgebraBicat.of (𝟙_ (FGModuleCat.{0} ℚ)) :=
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  ⟨⟨_, RightMod.isSemisimple_of_isSeparableAlgebra ℚ (A := 𝟙_ (FGModuleCat.{0} ℚ))
    isSeparableAlgebra_trivial⟩, rfl⟩

/-- The dual numbers are no semisimple algebra. -/
theorem dualNumbers_not_semisimple :
    ¬ ∃ S : SemisimpleAlgebra (FGModuleCat.{0} ℚ),
      S.toAlgebraBicat = @AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _
        (FGModuleCat.of ℚ (DualNumber ℚ)) FGModuleCat.dualNumberFrobenius.toMonObj := by
  rintro ⟨⟨_, h⟩, rfl⟩
  exact DualNumbers.rightMod_not_isSemisimple h

/-- The field is a Δ-separable symmetric Frobenius algebra. -/
theorem exists_frobenius_line :
    letI := vecTwistPivotal
    ∃ F : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ),
      F.toAlgebraBicat = @AlgebraBicat.of _ _ _ (FGModuleCat.of ℚ (Fin 1 → ℚ)) (line 1).toMonObj :=
  let _ := vecTwistPivotal
  let _ := line 1
  ⟨{ obj := FGModuleCat.of ℚ (Fin 1 → ℚ)
     isDeltaSeparableSymmetric :=
       (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
         isRibbon_refl_of_symmetric _).2 line_one_comul_mul_symmetric }, rfl⟩

/-- The pairs are a Δ-separable symmetric Frobenius algebra. -/
theorem exists_frobenius_pairs :
    letI := vecTwistPivotal
    ∃ F : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ),
      F.toAlgebraBicat = @AlgebraBicat.of _ _ _ (FGModuleCat.of ℚ (Fin 2 → ℚ)) pairs.toMonObj :=
  let _ := vecTwistPivotal
  let _ := pairs
  ⟨{ obj := FGModuleCat.of ℚ (Fin 2 → ℚ)
     isDeltaSeparableSymmetric := SymmetricFrobeniusSanity.pairs_isDeltaSeparableSymmetric },
    rfl⟩

/-- With the counit `2` the field is none. -/
theorem line_two_not_frobenius :
    letI := vecTwistPivotal
    ¬ ∃ F : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ),
      F.obj = FGModuleCat.of ℚ (Fin 1 → ℚ) ∧
        HEq F.frobenius (line (Units.mk0 2 (by norm_num))) := by
  let _ := vecTwistPivotal
  rintro ⟨⟨_, h⟩, rfl, hF⟩
  subst hF
  let _ := line (Units.mk0 (2 : ℚ) (by norm_num))
  exact line_two_not_comul_mul h.comul_mul

/-- The matrices with a twisted trace, Δ-separable and not symmetric, are none. -/
theorem twistedMatrices_not_frobenius :
    letI := vecTwistPivotal
    ¬ ∃ F : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ),
      F.obj = FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧ HEq F.frobenius twistedMatrices := by
  let _ := vecTwistPivotal
  rintro ⟨⟨_, h⟩, rfl, hF⟩
  subst hF
  let _ := twistedMatrices
  exact twistedMatrices_not_symmetric
    ((SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
      isRibbon_refl_of_symmetric _).1 h).2

/-- The unit `2` of the matrices, whose inverse has trace one. -/
noncomputable def twiceUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := !![2, 0; 0, 2]
  inv := !![1 / 2, 0; 0, 1 / 2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices with twice the trace as counit. -/
noncomputable abbrev twiceTraceMatrices :
    FrobeniusObj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  letI := twistedMatrixCoalgebra ℚ (Fin 2) twiceUnit
  haveI : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  FGModuleCat.frobeniusObj ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The matrices with twice the trace, an algebra that is not commutative, are one. -/
theorem exists_frobenius_matrices :
    letI := vecTwistPivotal
    ∃ F : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ),
      (F.obj = FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧ HEq F.frobenius twiceTraceMatrices) ∧
      (Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ≠
        Matrix.single 1 0 1 * Matrix.single 0 1 1 := by
  let _ := vecTwistPivotal
  let _ := twistedMatrixCoalgebra ℚ (Fin 2) twiceUnit
  have : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  let _ := twiceTraceMatrices
  refine ⟨{ obj := FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)
            isDeltaSeparableSymmetric :=
              (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
                isRibbon_refl_of_symmetric _).2 ⟨?_, ?_⟩ }, ⟨rfl, HEq.rfl⟩, fun h => ?_⟩
  · refine (comul_mul_iff _).2 ?_
    change LinearMap.mul' ℚ (Matrix (Fin 2) (Fin 2) ℚ) (copairingComul ℚ _ _ _ 1) = _
    rw [mul'_copairingComul_one, Fintype.sum_prod_type]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twiceUnit, Fin.sum_univ_two] <;> norm_num
  · refine (symmetric_iff _).2 fun a b => ?_
    change Matrix.trace (a * b * !![2, 0; 0, 2]) = Matrix.trace (b * a * !![2, 0; 0, 2])
    rw [show (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℚ) = (2 : ℚ) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    simp [Matrix.trace_mul_comm a b]
  · have h1 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The zero algebra is one. -/
theorem exists_frobenius_zero :
    letI := vecTwistPivotal
    ∃ F : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ), IsZero F.obj := by
  let _ := vecTwistPivotal
  let _ := FGModuleCat.weightedFrobenius ℚ fun _ : Fin 0 => (1 : ℚˣ)
  exact ⟨{ obj := zeroSpace
           isDeltaSeparableSymmetric :=
             ⟨isZero_zeroSpace.eq_of_src _ _, isZero_zeroSpace.eq_of_src _ _⟩ }, isZero_zeroSpace⟩

/-- The pairs are a semisimple algebra. -/
theorem exists_semisimple_pairs :
    ∃ S : SemisimpleAlgebra (FGModuleCat.{0} ℚ),
      S.toAlgebraBicat = @AlgebraBicat.of _ _ _ (FGModuleCat.of ℚ (Fin 2 → ℚ)) pairs.toMonObj :=
  let _ := pairs
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  ⟨⟨_, RightMod.isSemisimple_of_isSeparableAlgebra ℚ (A := FGModuleCat.of ℚ (Fin 2 → ℚ))
    (Walls.isSeparableAlgebra_of_comul_mul pairs_comul_mul_symmetric.1)⟩, rfl⟩

/-- In vector spaces the bicategory exists and the field is not equivalent to the pairs in it. -/
theorem exists_unit_not_equivalent_pairs :
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
      ¬ Nonempty (Bicategory.Equivalence (AlgebraBicat.of (𝟙_ (FGModuleCat.{0} ℚ)))
        (@AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _ (FGModuleCat.of ℚ (Fin 2 → ℚ))
          pairs.toMonObj)) :=
  ⟨fg_preserves.1, fg_preserves.2, @unit_not_equivalent_pairs fg_preserves.1 fg_preserves.2⟩

/-- The dual numbers are no object of the bicategory of semisimple algebras. -/
theorem dualNumbers_not_semisimple_object :
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
      ¬ ∃ S : SemisimpleAlgebraBicat (FGModuleCat.{0} ℚ),
        InducedBicategory.forget.toPseudofunctor.obj S = @AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _
          (FGModuleCat.of ℚ (DualNumber ℚ)) FGModuleCat.dualNumberFrobenius.toMonObj :=
  ⟨fg_preserves.1, fg_preserves.2, fun ⟨S, h⟩ => dualNumbers_not_semisimple ⟨S, h⟩⟩

/-- The dual numbers are no object of the bicategory of Frobenius algebras, with any counit. -/
theorem dualNumbers_not_frobenius_object :
    letI := vecTwistPivotal
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
      ¬ ∃ F : FrobeniusAlgebraBicat (FGModuleCat.{0} ℚ),
        InducedBicategory.forget.toPseudofunctor.obj F = @AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _
          (FGModuleCat.of ℚ (DualNumber ℚ)) FGModuleCat.dualNumberFrobenius.toMonObj := by
  let _ := vecTwistPivotal
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  refine ⟨fg_preserves.1, fg_preserves.2, fun ⟨F, h⟩ => ?_⟩
  let G : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ) := F
  exact dualNumbers_not_semisimple
    ⟨⟨G.toAlgebraBicat, RightMod.isSemisimple_of_isSeparableAlgebra ℚ (A := G.obj)
      (Walls.isSeparableAlgebra_of_comul_mul G.isDeltaSeparableSymmetric.comul_mul)⟩, h⟩

/-- Among the Frobenius algebras the field is equivalent to the matrices and not to the pairs. -/
theorem exists_frobenius_equivalent_matrices :
    letI := vecTwistPivotal
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (E M P : FrobeniusAlgebraBicat (FGModuleCat.{0} ℚ)),
      InducedBicategory.forget.toPseudofunctor.obj E = AlgebraBicat.of (𝟙_ (FGModuleCat.{0} ℚ)) ∧
      InducedBicategory.forget.toPseudofunctor.obj M = @AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _
        (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) FGModuleCat.matrixFrobenius.toMonObj ∧
      InducedBicategory.forget.toPseudofunctor.obj P = @AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _
        (FGModuleCat.of ℚ (Fin 2 → ℚ)) pairs.toMonObj ∧
      Nonempty (Bicategory.Equivalence E M) ∧ ¬ Nonempty (Bicategory.Equivalence E P) := by
  let _ := vecTwistPivotal
  let h1 := fg_preserves.1
  let h2 := fg_preserves.2
  let _ : FrobeniusObj (𝟙_ (FGModuleCat.{0} ℚ)) := FrobeniusObj.instTensorUnit
  let E : SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ) :=
    ⟨𝟙_ _, RTDefect.isDeltaSeparableSymmetric_tensorUnit isTwist_refl⟩
  have key (X : FrobeniusAlgebraBicat (FGModuleCat.{0} ℚ)) :=
    nonempty_equivalence_induced_iff (S := SymmetricFrobeniusAlgebra (FGModuleCat.{0} ℚ)) E X
  obtain ⟨M, ⟨hM, hM'⟩, -⟩ := exists_frobenius_matrices
  obtain ⟨P, hP⟩ := exists_frobenius_pairs
  have hM : M.toAlgebraBicat = @AlgebraBicat.of (FGModuleCat.{0} ℚ) _ _
      (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) FGModuleCat.matrixFrobenius.toMonObj := by
    obtain ⟨_, _⟩ := M
    subst hM
    subst hM'
    rfl
  refine ⟨h1, h2, E, M, P, rfl, hM, hP, (key M).2 ?_, fun h => ?_⟩
  · let _ := FGModuleCat.matrixFrobenius
    change Nonempty (Bicategory.Equivalence E.toAlgebraBicat M.toAlgebraBicat)
    rw [hM, nonempty_equivalence_iff]
    exact MoritaEquivalenceSanity.isBimoduleMoritaEquivalent_symm
      MoritaEquivalenceSanity.matrix_isBimoduleMoritaEquivalent
  · exact unit_not_equivalent_pairs (hP ▸ (key P).1 h)

section Lines

attribute [local instance] AlgebraOverModels.pairsMon

open AlgebraOverModels in
/-- Composition is in diagrammatic order. -/
theorem lines_comp :
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
      ∀ M N : AlgebraBicat.of pairsObj ⟶ AlgebraBicat.of pairsObj,
        M = LineBimodules.line (coordinate 0) (coordinate 1) →
        N = LineBimodules.line (coordinate 1) (coordinate 1) →
          ¬ IsZero (M ≫ N).X ∧ IsZero (N ≫ M).X := by
  let h1 := fg_preserves.1
  let h2 := fg_preserves.2
  refine ⟨h1, h2, ?_⟩
  rintro _ _ rfl rfl
  refine ⟨LineBimodules.not_isZero_comp _ _ _ not_isZero_unit,
    LineBimodules.isZero_comp _ _ _ _
      (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (Pi.single 0 1))) ?_ ?_⟩
  · refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) 1 = 0
    simp
  · refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) 0 = 1
    simp

end Lines

end Vec

end DefectTQFT.AlgebraBicategorySanity

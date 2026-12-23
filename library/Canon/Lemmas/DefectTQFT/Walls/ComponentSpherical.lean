/-
The component of a simple summand of the unit of the bimodules is spherical.
-/
import Canon.Lemmas.DefectTQFT.Walls.FreeBimodule
import Canon.Lemmas.DefectTQFT.Walls.UnitEndomorphisms
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Ostrik.RigidAlgebra.EndProducts
import Canon.Lemmas.TensorCat.ComponentPivotalModels
import Canon.Lemmas.TensorCat.NegligibleQuotient

/-!
# Sphericity of a component of the bimodules over a pair

A counit `c` of the underlying object of the unit reads, after the product of the units, a
trace of bimodules as the trace of the underlying morphism; it does not vanish on the idempotent
of a simple summand of the unit.  So the two traces of a component agree when the ambient
category is spherical.

* `DefectTQFT.Walls.counit_idem_ne_zero`: the counit does not vanish on a non-zero idempotent
  of a simple summand.
* `DefectTQFT.Walls.isSpherical_component`: the component is spherical.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.PivotalCategoryB (pivotalIso leftTrace rightTrace)
open scoped MonObj ComonObj
open TensorCat
open TensorCat.ComponentPivotalModels (componentPivotal)

noncomputable section

namespace DefectTQFT.Walls

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear
attribute [local instance] componentRigidCategory componentPivotal
attribute [local instance high] RightRigidCategory.rightDual

section Traces

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}

variable [RightRigidCategory E] [RightRigidCategory (BimodulesOverPair hA hB)]
  (c : (under hA hB).obj (𝟙_ (BimodulesOverPair hA hB)) ⟶ 𝟙_ E)
  (e : ∀ X : BimodulesOverPair hA hB,
    (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≅ (((under hA hB).obj X)ᘁ : E))
  (hev : ∀ X : BimodulesOverPair hA hB,
    proj hA hB (Xᘁ : BimodulesOverPair hA hB) X ≫
        (under hA hB).map (ε_ X (Xᘁ : BimodulesOverPair hA hB)) ≫ c =
      (e X).hom ▷ (under hA hB).obj X ≫ ε_ ((under hA hB).obj X) (((under hA hB).obj X)ᘁ : E))

include hev in
/-- Every morphism of the underlying unit to the unit is the counit after an endomorphism of the
unit bimodule. -/
theorem exists_map_comp_counit (g : (under hA hB).obj (𝟙_ (BimodulesOverPair hA hB)) ⟶ 𝟙_ E) :
    ∃ y : 𝟙_ (BimodulesOverPair hA hB) ⟶ 𝟙_ (BimodulesOverPair hA hB),
      (under hA hB).map y ≫ c = g := by
  let M := BimodulesOverPair hA hB
  let V : E := (under hA hB).obj (𝟙_ M)
  let w : 𝟙_ E ⟶ (Vᘁ : E) := η_ V (Vᘁ : E) ≫ g ▷ _ ≫ (λ_ _).hom
  let h : 𝟙_ M ⟶ ((𝟙_ M)ᘁ : M) :=
    inv (Functor.OplaxMonoidal.η (freeFunctor hA hB)) ≫ extend (w ≫ (e (𝟙_ M)).inv)
  have hη : gen hA hB (𝟙_ E) ≫ (under hA hB).map (Functor.OplaxMonoidal.η (freeFunctor hA hB)) =
      Functor.LaxMonoidal.ε (under hA hB) := gen_homEquiv_symm hA hB _
  have hh : Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map h =
      w ≫ (e (𝟙_ M)).inv := by
    rw [← hη, Category.assoc, ← (under hA hB).map_comp, IsIso.hom_inv_id_assoc, gen_extend]
  refine ⟨(λ_ (𝟙_ M)).inv ≫ h ▷ 𝟙_ M ≫ ε_ (𝟙_ M) ((𝟙_ M)ᘁ : M), ?_⟩
  have hl : (under hA hB).map (λ_ (𝟙_ M)).inv = (λ_ V).inv ≫
      Functor.LaxMonoidal.ε (under hA hB) ▷ V ≫ proj hA hB (𝟙_ M) (𝟙_ M) :=
    (Functor.LaxMonoidal.left_unitality_inv (under hA hB) (𝟙_ M)).symm
  simp only [Functor.map_comp, Category.assoc]
  rw [hl, Category.assoc, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc (F := under hA hB) h (𝟙_ M), hev,
    ← comp_whiskerRight_assoc, hh, ← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  simp only [w, comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ η_ V (Vᘁ : E) ▷ V ⊗≫
          (g ▷ ((Vᘁ : E) ⊗ V) ≫ 𝟙_ E ◁ ε_ V (Vᘁ : E)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ V (Vᘁ : E) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : E)) ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable [Preadditive E] [MonoidalPreadditive E] (k : Type w) [Field k] [Linear k E]
  [MonoidalLinear k E]

include hev k in
/-- The counit does not vanish on the idempotent of a simple summand of the unit. -/
theorem counit_idem_ne_zero [IsFusion k E] [IsLocallyFinite k (BimodulesOverPair hA hB)]
    [IsAlgClosed k] {U : BimodulesOverPair hA hB}
    (R : Retract U (𝟙_ (BimodulesOverPair hA hB))) [Simple U] :
    Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map (R.r ≫ R.i) ≫ c ≠ 0 := by
  intro h0
  have hne : R.r ≫ R.i ≠ 0 := fun h => by
    have h' := congrArg (fun t => R.i ≫ t ≫ R.r) h
    simp only [Category.assoc, R.retract, Category.comp_id, zero_comp, comp_zero] at h'
    exact id_nonzero U h'
  have hx : Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map (R.r ≫ R.i) ≠ 0 :=
    fun h => hne <| unit_hom_ext
      (h.trans ((congrArg (_ ≫ ·) (show (under hA hB).map 0 = 0 from rfl)).trans comp_zero).symm)
  obtain ⟨g, hg⟩ := Ostrik.exists_retraction_of_ne_zero (k := k)
    (fun f => by
      obtain ⟨r, hr⟩ := (IsFusion.unit_end (k := k) (C := E)).2 f
      exact ⟨r, hr.symm.trans (Algebra.algebraMap_eq_smul_one r)⟩) _ hx
  obtain ⟨y, hy⟩ := exists_map_comp_counit c e hev g
  obtain ⟨l, hl⟩ := (IsLocallyFinite.bijective_algebraMap_end k U).2 (R.i ≫ y ≫ R.r)
  have hl' : R.i ≫ y ≫ R.r = l • 𝟙 U := hl.symm.trans (Algebra.algebraMap_eq_smul_one l)
  have hey : (R.r ≫ R.i) ≫ y = l • (R.r ≫ R.i) := by
    have h1 := congrArg (fun t => R.r ≫ t ≫ R.i) hl'
    simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h1
    rw [← h1, unit_end_comm y (R.r ≫ R.i)]
    simp
  have hid : 𝟙 (𝟙_ E) = 0 := by
    rw [← hg, ← hy, Category.assoc, ← (under hA hB).map_comp_assoc, hey]
    change Functor.LaxMonoidal.ε (under hA hB) ≫ (l • (under hA hB).map (R.r ≫ R.i)) ≫ c = 0
    rw [Linear.smul_comp, Linear.comp_smul, h0, smul_zero]
  have := IsFusion.simple_unit k E
  exact id_nonzero (𝟙_ E) hid

variable [PivotalCategoryB E] [PivotalCategoryB (BimodulesOverPair hA hB)]
  (hcoev : ∀ X : BimodulesOverPair hA hB,
    Functor.LaxMonoidal.ε (under hA hB) ≫
        (under hA hB).map (η_ X (Xᘁ : BimodulesOverPair hA hB)) =
      η_ ((under hA hB).obj X) (((under hA hB).obj X)ᘁ : E) ≫
        (under hA hB).obj X ◁ (e X).inv ≫ proj hA hB X (Xᘁ : BimodulesOverPair hA hB))
  (hpiv : ∀ X : BimodulesOverPair hA hB,
    (under hA hB).map (pivotalIso X).hom ▷ (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≫
        proj hA hB ((Xᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)
          (Xᘁ : BimodulesOverPair hA hB) ≫
        (under hA hB).map (ε_ (Xᘁ : BimodulesOverPair hA hB)
          ((Xᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)) ≫ c =
      (pivotalIso ((under hA hB).obj X)).hom ▷
          (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≫
        _ ◁ (e X).hom ≫
          ε_ (((under hA hB).obj X)ᘁ : E) ((((under hA hB).obj X)ᘁ : E)ᘁ : E))

omit [Preadditive E] [MonoidalPreadditive E] in
include hcoev hpiv in
/-- The counit reads the right trace of bimodules as that of the underlying morphism. -/
theorem counit_rightTrace {X : BimodulesOverPair hA hB} (f : X ⟶ X) :
    Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map (rightTrace f) ≫ c =
      rightTrace ((under hA hB).map f) := by
  simp only [rightTrace, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcoev X, ← Functor.LaxMonoidal.μ_natural_left_assoc (F := under hA hB),
    Functor.map_comp,
    comp_whiskerRight, comp_whiskerRight, Category.assoc, hpiv, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]

omit [Preadditive E] [MonoidalPreadditive E] in
include hev hcoev hpiv in
/-- The counit reads the left trace of bimodules as that of the underlying morphism. -/
theorem counit_leftTrace {X : BimodulesOverPair hA hB} (f : X ⟶ X) :
    Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map (leftTrace f) ≫ c =
      leftTrace ((under hA hB).map f) := by
  have hd : (under hA hB).map (fᘁ) ≫ (e X).hom = (e X).hom ≫ ((under hA hB).map f)ᘁ := by
    apply CategoryTheory.PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
      (B := (under hA hB).obj X) (B' := (((under hA hB).obj X)ᘁ : E))
    rw [comp_whiskerRight, Category.assoc, ← hev, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← (under hA hB).map_comp_assoc, rightAdjointMate_comp_evaluation,
          (under hA hB).map_comp_assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, hev, whisker_exchange_assoc,
      ← rightAdjointMate_comp_evaluation, comp_whiskerRight_assoc]
  rw [PivotalCategoryB.leftTrace_eq_rightTrace_rightAdjointMate, counit_rightTrace c e hcoev
    hpiv, PivotalCategoryB.leftTrace_eq_rightTrace_rightAdjointMate,
    ← Category.comp_id ((under hA hB).map (fᘁ)), ← (e X).hom_inv_id, reassoc_of% hd,
    PivotalCategoryB.rightTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [PivotalCategoryB E] [PivotalCategoryB (BimodulesOverPair hA hB)] [RightRigidCategory E]
  [RightRigidCategory (BimodulesOverPair hA hB)] in
/-- Endomorphisms of the unit that agree with a multiple of an idempotent are the same multiple,
after the counit. -/
theorem counit_smul {t : 𝟙_ (BimodulesOverPair hA hB) ⟶ 𝟙_ _}
    {p : 𝟙_ (BimodulesOverPair hA hB) ⟶ 𝟙_ _} {a : k} (h : t = a • p) :
    Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map t ≫ c =
      a • (Functor.LaxMonoidal.ε (under hA hB) ≫ (under hA hB).map p ≫ c) := by
  subst h
  change _ ≫ (a • (under hA hB).map p) ≫ c = _
  rw [Linear.smul_comp, Linear.comp_smul]

end Traces

open CategoryTheory.PivotalCategoryB (leftTrace rightTrace)
open TensorCat.ComponentPivotalModels (evaluation_comp_r_i)

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}
  [RightRigidCategory E] [PivotalCategoryB E] [Preadditive E] [MonoidalPreadditive E]
  [RigidCategory (BimodulesOverPair hA hB)] [PivotalCategoryB (BimodulesOverPair hA hB)]
  (c : (under hA hB).obj (𝟙_ (BimodulesOverPair hA hB)) ⟶ 𝟙_ E)
  (e : ∀ X : BimodulesOverPair hA hB,
    (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≅ (((under hA hB).obj X)ᘁ : E))
  (k : Type w) [Field k] [IsAlgClosed k] [Linear k E] [MonoidalLinear k E] [IsFusion k E]

include k in
/-- **The component of a simple summand of the unit is spherical.** -/
theorem isSpherical_component [IsSpherical E] [IsMultifusion k (BimodulesOverPair hA hB)]
    (hev : ∀ X : BimodulesOverPair hA hB,
      proj hA hB (Xᘁ : BimodulesOverPair hA hB) X ≫
          (under hA hB).map (ε_ X (Xᘁ : BimodulesOverPair hA hB)) ≫ c =
        (e X).hom ▷ (under hA hB).obj X ≫
          ε_ ((under hA hB).obj X) (((under hA hB).obj X)ᘁ : E))
    (hcoev : ∀ X : BimodulesOverPair hA hB,
      Functor.LaxMonoidal.ε (under hA hB) ≫
          (under hA hB).map (η_ X (Xᘁ : BimodulesOverPair hA hB)) =
        η_ ((under hA hB).obj X) (((under hA hB).obj X)ᘁ : E) ≫
          (under hA hB).obj X ◁ (e X).inv ≫ proj hA hB X (Xᘁ : BimodulesOverPair hA hB))
    (hpiv : ∀ X : BimodulesOverPair hA hB,
      (under hA hB).map (pivotalIso X).hom ▷ (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≫
          proj hA hB ((Xᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)
            (Xᘁ : BimodulesOverPair hA hB) ≫
          (under hA hB).map (ε_ (Xᘁ : BimodulesOverPair hA hB)
            ((Xᘁ : BimodulesOverPair hA hB)ᘁ : BimodulesOverPair hA hB)) ≫ c =
        (pivotalIso ((under hA hB).obj X)).hom ▷
            (under hA hB).obj (Xᘁ : BimodulesOverPair hA hB) ≫
          _ ◁ (e X).hom ≫
            ε_ (((under hA hB).obj X)ᘁ : E) ((((under hA hB).obj X)ᘁ : E)ᘁ : E))
    {U : BimodulesOverPair hA hB} (R : Retract U (𝟙_ (BimodulesOverPair hA hB))) [Simple U] :
    IsSpherical (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  leftTrace_eq_rightTrace {X} f := by
    apply ObjectProperty.hom_ext
    have hl : (leftTrace f).hom = R.i ≫ leftTrace f.hom ≫ R.r := by
      change (R.i ≫ η_ (X.objᘁ : BimodulesOverPair hA hB) _) ≫ _ ◁ ((pivotalIso X.obj).inv ≫
          f.hom) ≫
        ε_ X.obj (X.objᘁ : BimodulesOverPair hA hB) ≫ R.r = _
      simp only [leftTrace, Category.assoc]
    have hr : (rightTrace f).hom = R.i ≫ rightTrace f.hom ≫ R.r := by
      change (R.i ≫ η_ X.obj (X.objᘁ : BimodulesOverPair hA hB)) ≫
        (f.hom ≫ (pivotalIso X.obj).hom) ▷ _ ≫ ε_ (X.objᘁ : BimodulesOverPair hA hB) _ ≫ R.r = _
      simp only [rightTrace, Category.assoc]
    have hL : leftTrace f.hom = leftTrace f.hom ≫ R.r ≫ R.i := by
      simp only [leftTrace, Category.assoc, evaluation_comp_r_i R X]
    have hR : rightTrace f.hom = rightTrace f.hom ≫ R.r ≫ R.i := by
      simp only [rightTrace, Category.assoc]
      exact (congrArg (fun t => _ ≫ _ ≫ t) (evaluation_comp_r_i R (Xᘁ))).symm
    obtain ⟨a, ha⟩ := (IsLocallyFinite.bijective_algebraMap_end k U).2
      (R.i ≫ leftTrace f.hom ≫ R.r)
    obtain ⟨b, hb⟩ := (IsLocallyFinite.bijective_algebraMap_end k U).2
      (R.i ≫ rightTrace f.hom ≫ R.r)
    have ha' : R.i ≫ leftTrace f.hom ≫ R.r = a • 𝟙 U :=
      ha.symm.trans (Algebra.algebraMap_eq_smul_one a)
    have hb' : R.i ≫ rightTrace f.hom ≫ R.r = b • 𝟙 U :=
      hb.symm.trans (Algebra.algebraMap_eq_smul_one b)
    have back : ∀ (t : 𝟙_ (BimodulesOverPair hA hB) ⟶ 𝟙_ _) (l : k),
        t = t ≫ R.r ≫ R.i → R.i ≫ t ≫ R.r = l • 𝟙 U → t = l • (R.r ≫ R.i) := fun t l h h' => by
      have h1 := congrArg (fun s => R.r ≫ s ≫ R.i) h'
      simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h1
      rw [← h] at h1
      rw [← h1, ← Category.assoc, unit_end_comm (R.r ≫ R.i) t, ← h]
    have hsa := counit_smul c k (back _ a hL ha')
    have hsb := counit_smul c k (back _ b hR hb')
    rw [counit_leftTrace c e hev hcoev hpiv] at hsa
    rw [counit_rightTrace c e hcoev hpiv, ← IsSpherical.leftTrace_eq_rightTrace] at hsb
    rw [hl, hr, ha', hb']
    congr 1
    have h0 := counit_idem_ne_zero c e hev k R
    exact smul_left_injective k h0 (hsa.symm.trans hsb)

end DefectTQFT.Walls

end

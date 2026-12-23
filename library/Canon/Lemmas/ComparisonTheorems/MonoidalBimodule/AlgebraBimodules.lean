/-
The bimodules over two algebras of a finite monoidal category form a finite category.
-/
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.TensorCat.KongZheng.General.MonadicFinite
import Canon.TensorCat.LinearFunctor

/-!
# Bimodules in a finite monoidal category

Let `A` and `B` be algebras of a finite abelian monoidal category with a tensor product that is
right exact and linear in each variable. The bimodules over `A` and `B` then form a finite abelian
category, and so do the left and the right modules (Kong and Zheng, *The center functor is fully
faithful*, page 13). The cokernel of a map of bimodules is that of the underlying map, and free
bimodules are left adjoint to the forgetful functor.

* `ComparisonTheorems.MonoidalBimodule.isFiniteAbelian_bimod`.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory TensorCat

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

section Cokernel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C] [MonoidalCategory C]
  [MonoidalPreadditive C]

section Left

variable [∀ X : C, PreservesFiniteColimits (tensorLeft X)]

/-- A map out of the product of an object with a cokernel. -/
def leftDesc (X : C) {Y Z W : C} (g : Y ⟶ Z) (h : X ⊗ Z ⟶ W) (w : X ◁ g ≫ h = 0) :
    X ⊗ cokernel g ⟶ W :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorLeft X) g).desc (CokernelCofork.ofπ h w)

@[reassoc]
theorem π_leftDesc (X : C) {Y Z W : C} (g : Y ⟶ Z) (h : X ⊗ Z ⟶ W) (w : X ◁ g ≫ h = 0) :
    X ◁ cokernel.π g ≫ leftDesc X g h w = h :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorLeft X) g).fac _ WalkingParallelPair.one

omit [Preadditive C] [HasCokernels C] [MonoidalPreadditive C] in
theorem epi_whiskerLeft {Y Z : C} (X : C) (g : Y ⟶ Z) [Epi g] : Epi (X ◁ g) :=
  inferInstanceAs (Epi ((tensorLeft X).map g))

end Left

section Right

variable [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- A map out of the product of a cokernel with an object. -/
def rightDesc (X : C) {Y Z W : C} (g : Y ⟶ Z) (h : Z ⊗ X ⟶ W) (w : g ▷ X ≫ h = 0) :
    cokernel g ⊗ X ⟶ W :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorRight X) g).desc (CokernelCofork.ofπ h w)

@[reassoc]
theorem π_rightDesc (X : C) {Y Z W : C} (g : Y ⟶ Z) (h : Z ⊗ X ⟶ W) (w : g ▷ X ≫ h = 0) :
    cokernel.π g ▷ X ≫ rightDesc X g h w = h :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorRight X) g).fac _ WalkingParallelPair.one

omit [Preadditive C] [HasCokernels C] [MonoidalPreadditive C] in
theorem epi_whiskerRight {Y Z : C} (X : C) (g : Y ⟶ Z) [Epi g] : Epi (g ▷ X) :=
  inferInstanceAs (Epi ((tensorRight X).map g))

end Right

variable [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] {A B : Mon C} {M N : Bimod A B} (f : M ⟶ N)

attribute [local instance] epi_whiskerLeft epi_whiskerRight

/-- The cokernel of the underlying map of a map of bimodules, as a bimodule. -/
abbrev cokernelBimod : Bimod A B where
  X := cokernel f.hom
  actLeft := leftDesc A.X f.hom (N.actLeft ≫ cokernel.π f.hom) (by
    rw [← Category.assoc, ← f.left_act_hom, Category.assoc, cokernel.condition, comp_zero])
  actRight := rightDesc B.X f.hom (N.actRight ≫ cokernel.π f.hom) (by
    rw [← Category.assoc, ← f.right_act_hom, Category.assoc, cokernel.condition, comp_zero])
  one_actLeft := by
    rw [← cancel_epi (𝟙_ C ◁ cokernel.π f.hom), whisker_exchange_assoc, π_leftDesc,
      ← Category.assoc, N.one_actLeft, leftUnitor_naturality]
  left_assoc := by
    rw [← cancel_epi ((A.X ⊗ A.X) ◁ cokernel.π f.hom), whisker_exchange_assoc, π_leftDesc,
      ← Category.assoc, N.left_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      π_leftDesc, whiskerLeft_comp_assoc, π_leftDesc]
    simp only [Category.assoc]
  actRight_one := by
    rw [← cancel_epi (cokernel.π f.hom ▷ 𝟙_ C), ← whisker_exchange_assoc, π_rightDesc,
      ← Category.assoc, N.actRight_one, rightUnitor_naturality]
  right_assoc := by
    rw [← cancel_epi (cokernel.π f.hom ▷ (B.X ⊗ B.X)), ← whisker_exchange_assoc, π_rightDesc,
      ← Category.assoc, N.right_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, π_rightDesc, comp_whiskerRight_assoc, π_rightDesc]
    simp only [Category.assoc]
  middle_assoc := by
    have h : Epi ((A.X ◁ cokernel.π f.hom) ▷ B.X) := inferInstance
    rw [← cancel_epi ((A.X ◁ cokernel.π f.hom) ▷ B.X), ← comp_whiskerRight_assoc, π_leftDesc,
      comp_whiskerRight_assoc, π_rightDesc, ← Category.assoc, N.middle_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, π_rightDesc,
      whiskerLeft_comp_assoc, π_leftDesc]
    simp only [Category.assoc]

/-- The projection to the cokernel. -/
def toCokernel : N ⟶ cokernelBimod f where
  hom := cokernel.π f.hom
  left_act_hom := (π_leftDesc ..).symm
  right_act_hom := (π_rightDesc ..).symm

theorem comp_toCokernel : f ≫ toCokernel f = 0 :=
  Bimod.hom_ext _ _ (cokernel.condition f.hom)

omit [HasCokernels C] [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] in
variable {f} in
theorem hom_comp_eq_zero {K : Bimod A B} {g : N ⟶ K} (h : f ≫ g = 0) : f.hom ≫ g.hom = 0 :=
  congrArg Bimod.Hom.hom h

/-- The projection is a cokernel in the category of bimodules. -/
def isColimitCokernel : IsColimit (CokernelCofork.ofπ (toCokernel f) (comp_toCokernel f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {K} g h ↦
      { hom := cokernel.desc f.hom g.hom (hom_comp_eq_zero h)
        left_act_hom := (cancel_epi (A.X ◁ cokernel.π f.hom)).1 (by
          rw [← whiskerLeft_comp_assoc, cokernel.π_desc, ← g.left_act_hom]
          exact (π_leftDesc_assoc ..).trans ((Category.assoc ..).trans
            (congrArg _ (cokernel.π_desc ..))))
        right_act_hom := (cancel_epi (cokernel.π f.hom ▷ B.X)).1 (by
          rw [← comp_whiskerRight_assoc, cokernel.π_desc, ← g.right_act_hom]
          exact (π_rightDesc_assoc ..).trans ((Category.assoc ..).trans
            (congrArg _ (cokernel.π_desc ..)))) })
    (fun g h ↦ Bimod.hom_ext _ _ (cokernel.π_desc f.hom g.hom (hom_comp_eq_zero h)))
    fun g h m hm ↦ Bimod.hom_ext _ _ ((cancel_epi (cokernel.π f.hom)).1
      ((congrArg Bimod.Hom.hom hm).trans
        (cokernel.π_desc f.hom g.hom (hom_comp_eq_zero h)).symm))

end Cokernel

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The bimodules over two algebras of a finite monoidal category form a finite category. -/
theorem isFiniteAbelian_bimod [IsFiniteAbelian k C] (hC : IsRightExactBilinear k (curriedTensor C))
    (A B : Mon C) : IsFiniteAbelian k (Bimod A B) := by
  have (X : C) : PreservesFiniteColimits (tensorLeft X) := (hC.1 X).2.2
  have (X : C) : PreservesFiniteColimits (tensorRight X) := (hC.2 X).2.2
  have : HasCokernels C := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    infer_instance
  have : HasCokernels (Bimod A B) := ⟨fun f ↦ ⟨⟨_, isColimitCokernel f⟩⟩⟩
  let V : Bimod A B ⥤ C := Bimod.forget A
  have : V.IsRightAdjoint := (Adjunction.adjunctionOfEquivLeft (G := V) (Bimod.freeHomEquiv A B)
    fun _ _ _ _ _ ↦ (Category.assoc _ _ _).symm).isRightAdjoint
  have : V.ReflectsIsomorphisms := ⟨fun f h ↦
    (Bimod.isoOfIso (@asIso _ _ _ _ (V.map f) h) f.left_act_hom f.right_act_hom).isIso_hom⟩
  have {M N : Bimod A B} (f : M ⟶ N) : PreservesColimit (parallelPair f 0) V :=
    preservesColimit_of_preserves_colimit_cocone (isColimitCokernel f)
      ((isColimitMapCoconeCoforkEquiv' V (comp_toCokernel f)).symm (cokernelIsCokernel f.hom))
  exact IsFiniteAbelian.of_conservative k V

end ComparisonTheorems.MonoidalBimodule

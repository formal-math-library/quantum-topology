/-
The spherical structures of a fusion category.
-/
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Lemmas.TensorCat.TracePairing
import Canon.TensorCat.SphericalFusion

/-!
# Spherical structures as a torsor

Drinfeld, Gelaki, Nikshych and Ostrik (subsection 2.4.3) compare the pivotal structures of a fusion
category with one another.  A tensor automorphism of the identity functor changes one of them, `ψ`,
into another, every pivotal structure arises from `ψ` in exactly one way, and the spherical ones
arise from a spherical `ψ` through the automorphisms with square one.

* `existsUnique_twist_eq`: pivotal structures form a torsor under tensor automorphisms of the
  identity.
* `isSphericalFusion_twist_iff`: the spherical ones form a torsor under those with square one.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple TensorCat

namespace Checks.SphericalStructures

section Pivotal

variable {C : Type u} [Category.{v} C]

/-- The automorphism of the object `X` given by an automorphism of the identity functor. -/
def component (f : 𝟭 C ≅ 𝟭 C) (X : C) : X ≅ X := f.app X

/-- The automorphisms of the objects are natural. -/
theorem component_naturality (f : 𝟭 C ≅ 𝟭 C) {X Y : C} (g : X ⟶ Y) :
    g ≫ (component f Y).hom = (component f X).hom ≫ g :=
  f.hom.naturality g

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The pivotal structure obtained from `P` by composing with a tensor automorphism `f` of the
identity functor. -/
@[instance_reducible]
def twist (P : PivotalCategoryB C) (f : 𝟭 C ≅ 𝟭 C) (hf : NatTrans.IsMonoidal f.hom) :
    PivotalCategoryB C where
  pivotalIso X := component f X ≪≫ P.pivotalIso X
  pivotalIso_naturality {X Y} g := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, component_naturality, Category.assoc,
      P.pivotalIso_naturality, Category.assoc]
  pivotalIso_tensor X Y := by
    have h : (component f (X ⊗ Y)).hom = (component f X).hom ⊗ₘ (component f Y).hom :=
      (Category.id_comp _).symm.trans ((hf.tensor X Y).trans (Category.comp_id _))
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Category.assoc, P.pivotalIso_tensor, h,
      tensorHom_comp_tensorHom]

/-- **Pivotal structures form a torsor** under the tensor automorphisms of the identity functor. -/
theorem existsUnique_twist_eq (P P' : PivotalCategoryB C) :
    ∃! f : 𝟭 C ≅ 𝟭 C, ∃ hf : NatTrans.IsMonoidal f.hom, twist P f hf = P' := by
  let φ : ∀ X : C, X ≅ X := fun X => P'.pivotalIso X ≪≫ (P.pivotalIso X).symm
  have hφ : ∀ {X Y : C} (g : X ⟶ Y), g ≫ (φ Y).hom = (φ X).hom ≫ g := fun {X Y} g => by
    have h : (P.pivotalIso X).inv ≫ g = rightAdjointMate (rightAdjointMate g) ≫
        (P.pivotalIso Y).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, P.pivotalIso_naturality]
    simp only [φ, Iso.trans_hom, Iso.symm_hom, Category.assoc, h]
    rw [← Category.assoc, P'.pivotalIso_naturality, Category.assoc]
  have hφ' : ∀ X Y : C, (φ (X ⊗ Y)).hom = (φ X).hom ⊗ₘ (φ Y).hom := fun X Y => by
    have h : (P.pivotalIso (X ⊗ Y)).inv ≫ ((P.pivotalIso X).hom ⊗ₘ (P.pivotalIso Y).hom) =
        doubleDualTensorHom X Y := by
      rw [Iso.inv_comp_eq, P.pivotalIso_tensor]
    rw [← cancel_mono ((P.pivotalIso X).hom ⊗ₘ (P.pivotalIso Y).hom)]
    simp only [φ, Iso.trans_hom, Iso.symm_hom, Category.assoc, h, P'.pivotalIso_tensor,
      tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id]
  have hφ₁ : (φ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
    have h := hφ (λ_ (𝟙_ C)).hom
    rw [hφ', tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, cancel_mono,
      ← Category.id_comp (λ_ (𝟙_ C)).hom, ← Category.assoc, cancel_mono, Category.comp_id] at h
    rw [← whiskerRight_iff, ← h, id_whiskerRight]
  refine ⟨NatIso.ofComponents φ hφ, ⟨⟨?_, fun X Y => ?_⟩, pivotalCategory_ext fun X => ?_⟩, ?_⟩
  · exact (Category.id_comp _).trans hφ₁
  · exact (Category.id_comp _).trans ((hφ' X Y).trans (Category.comp_id _).symm)
  · ext
    change ((P'.pivotalIso X).hom ≫ (P.pivotalIso X).inv) ≫ (P.pivotalIso X).hom = _
    simp
  · rintro g ⟨hg, rfl⟩
    ext X
    change (component g X).hom = ((component g X).hom ≫ (P.pivotalIso X).hom) ≫ (P.pivotalIso X).inv
    simp

/-- The left trace of the changed pivotal structure. -/
theorem leftTrace_twist (P : PivotalCategoryB C) (f : 𝟭 C ≅ 𝟭 C) (hf : NatTrans.IsMonoidal f.hom)
    {X : C} (g : X ⟶ X) : @PivotalCategoryB.leftTrace C _ _ _ (twist P f hf) X g =
      PivotalCategoryB.leftTrace ((component f X).inv ≫ g) := by
  change _ ≫ _ ◁ (((P.pivotalIso X).inv ≫ (component f X).inv) ≫ g) ≫ _ = _
  rw [Category.assoc]
  rfl

/-- The right trace of the changed pivotal structure. -/
theorem rightTrace_twist (P : PivotalCategoryB C) (f : 𝟭 C ≅ 𝟭 C)
    (hf : NatTrans.IsMonoidal f.hom) {X : C} (g : X ⟶ X) :
    @PivotalCategoryB.rightTrace C _ _ _ (twist P f hf) X g =
      PivotalCategoryB.rightTrace (g ≫ (component f X).hom) := by
  change _ ≫ (g ≫ (component f X).hom ≫ (P.pivotalIso X).hom) ▷ _ ≫ _ = _
  rw [← Category.assoc g]
  rfl

end Pivotal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C]

/-- **Spherical structures form a torsor** under the tensor automorphisms of the identity functor
with square one: composing a spherical structure with a tensor automorphism `f` gives a spherical
structure if and only if `f` is its own inverse. -/
theorem isSphericalFusion_twist_iff (P : PivotalCategoryB C) [hP : IsSphericalFusion k C]
    (f : 𝟭 C ≅ 𝟭 C) (hf : NatTrans.IsMonoidal f.hom) :
    @IsSphericalFusion k _ C _ _ _ _ _ (twist P f hf) ↔ f ≪≫ f = Iso.refl (𝟭 C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hsph : ∀ {X : C} (g : X ⟶ X), PivotalCategoryB.leftTrace g = PivotalCategoryB.rightTrace g :=
    hP.toIsSpherical.leftTrace_eq_rightTrace
  constructor
  · intro h
    -- on a simple object the automorphism is a scalar with square one
    have hs : ∀ (X : C) [Simple X], (component f X).hom ≫ (component f X).hom = 𝟙 X := by
      intro X _
      obtain ⟨c, hc⟩ : ∃ c : k, c • 𝟙 X = (component f X).hom :=
        exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) _
      have hinv : c • (component f X).inv = 𝟙 X := by
        rw [← (component f X).hom_inv_id, ← hc, Linear.smul_comp, Category.id_comp]
      have h1 := h.toIsSpherical.leftTrace_eq_rightTrace (𝟙 X)
      rw [leftTrace_twist, rightTrace_twist, ← hsph, Category.comp_id, Category.id_comp, ← hc] at h1
      have h2 := congrArg (fun t => endScalar k (c • t)) h1
      simp only [← PivotalCategoryB.leftTrace_smul, hinv, smul_smul] at h2
      rw [PivotalCategoryB.leftTrace_smul, endScalar_smul hP.toIsFusion.unit_end] at h2
      have h3 : c * c = 1 :=
        mul_right_cancel₀ (scalarDim_ne_zero_of_simple k hP.toIsFusion X)
          (h2.symm.trans (one_mul _).symm)
      rw [← hc, Linear.smul_comp, Linear.comp_smul, smul_smul, h3, one_smul, Category.comp_id]
    ext X
    change (component f X).hom ≫ (component f X).hom = 𝟙 X
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    rw [← D.total_comp ((component f X).hom ≫ (component f X).hom), ← D.total]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    have hj := component_naturality f (D.ι j)
    rw [← Category.assoc, hj, Category.assoc, hj, ← Category.assoc, hs, Category.id_comp]
  · intro h
    have hf2 : ∀ X : C, (component f X).inv = (component f X).hom := fun X => by
      rw [← cancel_epi (component f X).hom, Iso.hom_inv_id]
      exact (congrArg (fun t : 𝟭 C ≅ 𝟭 C => t.hom.app X) h).symm
    refine @IsSphericalFusion.mk k _ C _ _ _ _ _ (twist P f hf) hP.toIsFusion
      (@IsSpherical.mk C _ _ _ (twist P f hf) fun {X} g => ?_)
    rw [leftTrace_twist, rightTrace_twist, hf2, hsph, component_naturality]

end Fusion

end Checks.SphericalStructures

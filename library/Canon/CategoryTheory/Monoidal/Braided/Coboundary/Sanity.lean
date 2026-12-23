import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Canon.Lie.InvariantTensor
import Canon.RingTheory.HopfAlgebra.QuasiHopf.Sanity
import Mathlib.Algebra.Lie.Classical
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped TensorProduct

namespace CoboundarySanity

abbrev S (n k m : ℕ) (h : k < m) (hm : m < n) : CactusGroup n :=
  PresentedGroup.of ⟨(⟨k, by omega⟩, ⟨m, hm⟩), h⟩

theorem cactus_toPerm_reverses : CactusGroup.toPerm 4 (S 4 0 3 (by decide) (by decide)) 1 = 2 := by
  simp only [CactusGroup.toPerm, PresentedGroup.toGroup.of]; decide

theorem cactus_generator_not_pure : S 2 0 1 (by decide) (by decide) ∉ PureCactusGroup 2 := by
  simp only [PureCactusGroup, MonoidHom.mem_ker, CactusGroup.toPerm, PresentedGroup.toGroup.of]
  decide

theorem cactus_overlapping_not_commute :
    S 3 0 1 (by decide) (by decide) * S 3 1 2 (by decide) (by decide) ≠
      S 3 1 2 (by decide) (by decide) * S 3 0 1 (by decide) (by decide) := fun h => by
  have := congrArg (CactusGroup.toPerm 3) h
  simp only [map_mul, CactusGroup.toPerm, PresentedGroup.toGroup.of] at this
  revert this; decide

theorem cactusGroup_one_subsingleton : Subsingleton (CactusGroup 1) := by
  have : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} :=
    ⟨fun p => (lt_irrefl p.1.1) (Subsingleton.elim p.1.1 p.1.2 ▸ p.2)⟩
  have h := PresentedGroup.closure_range_of (CactusGroup.rels 1)
  rw [Set.range_eq_empty, Subgroup.closure_empty] at h
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Subgroup (CactusGroup 1)) := h ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup (CactusGroup 1)) := h ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

section Coboundary

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem braiding_cactus [BraidedCategory C] (X Y Z : C) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom := by
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← yang_baxter, Iso.hom_inv_id_assoc]

theorem symmetric_isCoboundary [SymmetricCategory C] :
    ∃ h : CoboundaryCategory C, ∀ X Y : C, h.cobraiding X Y = (β_ X Y).hom :=
  ⟨{ cobraiding := fun X Y => (β_ X Y).hom
     cobraiding_naturality := fun f g => braiding_naturality f g
     cobraiding_involutive := fun X Y => SymmetricCategory.symmetry X Y
     cactus := braiding_cactus }, fun _ _ => rfl⟩

theorem neg_symmetric_isCoboundary [Preadditive C] [MonoidalPreadditive C] [SymmetricCategory C] :
    ∃ h : CoboundaryCategory C, ∀ X Y : C, h.cobraiding X Y = -(β_ X Y).hom :=
  ⟨{ cobraiding := fun X Y => -(β_ X Y).hom
     cobraiding_naturality := fun f g => by
       simp only [Preadditive.comp_neg, Preadditive.neg_comp, braiding_naturality]
     cobraiding_involutive := fun X Y => by
       simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, SymmetricCategory.symmetry]
     cactus := fun X Y Z => by
       have h1 : (-(β_ Y Z).hom) ▷ X = -((β_ Y Z).hom ▷ X) := (tensorRight X).map_neg
       have h2 : Z ◁ (-(β_ X Y).hom) = -(Z ◁ (β_ X Y).hom) := (tensorLeft Z).map_neg
       simp only [h1, h2, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
       exact braiding_cactus X Y Z }, fun _ _ => rfl⟩

theorem cobraiding_ne_zero [Preadditive C] [CoboundaryCategory C] (X Y : C)
    (h : 𝟙 (X ⊗ Y) ≠ 0) : CoboundaryCategory.cobraiding X Y ≠ 0 := fun h0 =>
  h (by rw [← CoboundaryCategory.cobraiding_involutive X Y, h0, Limits.zero_comp])

theorem whiskerLeft_cobraiding_comp [CoboundaryCategory C] (X Y Z : C) :
    Z ◁ CoboundaryCategory.cobraiding X Y ≫ CoboundaryCategory.cobraiding Z (Y ⊗ X) =
      CoboundaryCategory.cobraiding Z (X ⊗ Y) ≫ CoboundaryCategory.cobraiding X Y ▷ Z := by
  have h := CoboundaryCategory.cobraiding_naturality (𝟙 Z) (CoboundaryCategory.cobraiding X Y)
  rwa [id_tensorHom, tensorHom_id] at h

/-- In a coboundary category the reversal of three factors, from `X ⊗ (Y ⊗ Z)` to
`Z ⊗ (Y ⊗ X)`, followed by the reversal back, is the identity: the generator of the cactus
group that reverses three points is an involution. The proof needs the compatibility of the
structure morphisms with the tensor product, together with naturality and involutivity. -/
theorem cobraiding_reverse_comp_reverse [CoboundaryCategory C] (X Y Z : C) :
    CoboundaryCategory.cobraiding X (Y ⊗ Z) ≫ CoboundaryCategory.cobraiding Y Z ▷ X ≫
        (α_ Z Y X).hom ≫ CoboundaryCategory.cobraiding Z (Y ⊗ X) ≫
          CoboundaryCategory.cobraiding Y X ▷ Z ≫ (α_ X Y Z).hom = 𝟙 (X ⊗ (Y ⊗ Z)) := by
  have h1 : CoboundaryCategory.cobraiding X (Y ⊗ Z) ≫ CoboundaryCategory.cobraiding Y Z ▷ X ≫
      (α_ Z Y X).hom = (α_ X Y Z).inv ≫ CoboundaryCategory.cobraiding (X ⊗ Y) Z ≫
        Z ◁ CoboundaryCategory.cobraiding X Y := by
    rw [← CoboundaryCategory.cactus X Y Z, Iso.inv_hom_id_assoc]
  have h2 : CoboundaryCategory.cobraiding X Y ▷ Z ≫ CoboundaryCategory.cobraiding Y X ▷ Z =
      𝟙 ((X ⊗ Y) ⊗ Z) := by
    rw [← comp_whiskerRight, CoboundaryCategory.cobraiding_involutive, id_whiskerRight]
  calc CoboundaryCategory.cobraiding X (Y ⊗ Z) ≫ CoboundaryCategory.cobraiding Y Z ▷ X ≫
        (α_ Z Y X).hom ≫ CoboundaryCategory.cobraiding Z (Y ⊗ X) ≫
          CoboundaryCategory.cobraiding Y X ▷ Z ≫ (α_ X Y Z).hom
      = (CoboundaryCategory.cobraiding X (Y ⊗ Z) ≫ CoboundaryCategory.cobraiding Y Z ▷ X ≫
          (α_ Z Y X).hom) ≫ CoboundaryCategory.cobraiding Z (Y ⊗ X) ≫
            CoboundaryCategory.cobraiding Y X ▷ Z ≫ (α_ X Y Z).hom := by
        simp only [Category.assoc]
    _ = (α_ X Y Z).inv ≫ CoboundaryCategory.cobraiding (X ⊗ Y) Z ≫
          (Z ◁ CoboundaryCategory.cobraiding X Y ≫ CoboundaryCategory.cobraiding Z (Y ⊗ X)) ≫
            CoboundaryCategory.cobraiding Y X ▷ Z ≫ (α_ X Y Z).hom := by
        rw [h1]; simp only [Category.assoc]
    _ = (α_ X Y Z).inv ≫ (CoboundaryCategory.cobraiding (X ⊗ Y) Z ≫
          CoboundaryCategory.cobraiding Z (X ⊗ Y)) ≫ (CoboundaryCategory.cobraiding X Y ▷ Z ≫
            CoboundaryCategory.cobraiding Y X ▷ Z) ≫ (α_ X Y Z).hom := by
        rw [whiskerLeft_cobraiding_comp]; simp only [Category.assoc]
    _ = 𝟙 (X ⊗ (Y ⊗ Z)) := by
        rw [CoboundaryCategory.cobraiding_involutive, h2, Category.id_comp, Category.id_comp,
          Iso.inv_hom_id]

/-- The strict case.  When the tensor product is associative on the nose and the associators are
the identities, a family `b` is the structure of a coboundary category exactly when it is natural,
involutive and `(b_{Y,Z} ⊗ id_X) ∘ b_{X,Y⊗Z} = (id_Z ⊗ b_{X,Y}) ∘ b_{X⊗Y,Z}`; the two `eqToHom`
only transport along `(X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)` and `(Z ⊗ Y) ⊗ X = Z ⊗ (Y ⊗ X)`. -/
theorem exists_coboundaryCategory_iff_of_strict
    (assoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z))
    (hα : ∀ X Y Z : C, (α_ X Y Z).hom = eqToHom (assoc X Y Z))
    (b : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X) :
    (∃ h : CoboundaryCategory C, h.cobraiding = b) ↔
      (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'), (f ⊗ₘ g) ≫ b X' Y' = b X Y ≫ (g ⊗ₘ f)) ∧
      (∀ X Y : C, b X Y ≫ b Y X = 𝟙 (X ⊗ Y)) ∧
      ∀ X Y Z : C, eqToHom (assoc X Y Z) ≫ b X (Y ⊗ Z) ≫ b Y Z ▷ X ≫ eqToHom (assoc Z Y X) =
        b (X ⊗ Y) Z ≫ Z ◁ b X Y := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨fun f g => h.cobraiding_naturality f g, h.cobraiding_involutive,
      fun X Y Z => by rw [← hα, ← hα]; exact h.cactus X Y Z⟩
  · rintro ⟨hn, hi, hc⟩
    exact ⟨{ cobraiding := b
             cobraiding_naturality := fun f g => hn f g
             cobraiding_involutive := hi
             cactus := fun X Y Z => by rw [hα, hα]; exact hc X Y Z }, rfl⟩

end Coboundary

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem quasitriangular_zero (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g] :
    ∃ T : QuasitriangularLieQuasiBialgebra k g, T.t = 0 :=
  ⟨⟨0, map_zero _, zero_mem _⟩, rfl⟩

theorem quasitriangular_one_tmul_one :
    ∃ T : QuasitriangularLieQuasiBialgebra ℚ ℚ, T.t = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) :=
  ⟨⟨1 ⊗ₜ 1, by simp only [TensorProduct.comm_tmul], by
    rw [LieModule.mem_maxTrivSubmodule]; intro x
    simp only [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, mul_one, one_mul, sub_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]⟩, rfl⟩

theorem coboundaryLie_zero (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g] :
    ∃ T : CoboundaryLieQuasiBialgebra k g, T.φ = 0 :=
  ⟨⟨0, by simp only [map_zero, neg_zero], by simp only [map_zero, neg_zero], zero_mem _⟩, rfl⟩

theorem not_coboundaryLie_one_tmul :
    ¬ ∃ T : CoboundaryLieQuasiBialgebra ℚ ℚ, T.φ = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  rintro ⟨T, hT⟩
  have h := congrArg (fun x => TensorProduct.lid ℚ ℚ (TensorProduct.rid ℚ (ℚ ⊗[ℚ] ℚ) x)) T.swap₁₂
  norm_num [hT] at h

theorem comul_ι_cocomm (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g] (x : g) :
    TensorProduct.comm k _ _
        (UniversalEnvelopingAlgebra.comulAlgHom k g (UniversalEnvelopingAlgebra.ι k x)) =
      UniversalEnvelopingAlgebra.comulAlgHom k g (UniversalEnvelopingAlgebra.ι k x) := by
  simp only [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.primitiveLieHom, LieHom.coe_mk, map_add, TensorProduct.comm_tmul,
    add_comm]

variable {g : Type*} [LieRing g] [LieAlgebra ℚ g]

end Lie

section Inhabitants

@[instance_reducible]
def negBraidingCoboundary : CoboundaryCategory (ModuleCat.{0} ℚ) where
  cobraiding X Y := -(β_ X Y).hom
  cobraiding_naturality f g := by
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, BraidedCategory.braiding_naturality]
  cobraiding_involutive X Y := by
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, SymmetricCategory.symmetry]
  cactus X Y Z := by
    have h1 : (-(β_ Y Z).hom) ▷ X = -((β_ Y Z).hom ▷ X) := (tensorRight X).map_neg
    have h2 : Z ◁ (-(β_ X Y).hom) = -(Z ◁ (β_ X Y).hom) := (tensorLeft Z).map_neg
    simp only [h1, h2, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
    exact braiding_cactus X Y Z

abbrev So3 : Type := Fin 3 → ℚ

instance : LieRing So3 := Cross.lieRing (R := ℚ)
instance : LieAlgebra ℚ So3 where
  toModule := inferInstance
  lie_smul c u v := (crossProduct (R := ℚ) u).map_smul c v

namespace So3

theorem lie_def (u v : So3) : ⁅u, v⁆ = crossProduct (R := ℚ) u v := rfl

def e (i : Fin 3) : So3 := Pi.single (M := fun _ => ℚ) i 1

theorem eq_sum (x : So3) : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
  funext i; fin_cases i <;> simp [e]

theorem lie_e (i j k : Fin 3) (h : crossProduct (R := ℚ) (e i) (e j) = (e k : Fin 3 → ℚ)) :
    ⁅e i, e j⁆ = e k := h

theorem lie_e_neg (i j k : Fin 3) (h : crossProduct (R := ℚ) (e i) (e j) = -(e k : Fin 3 → ℚ)) :
    ⁅e i, e j⁆ = -e k := h

@[simp] theorem lie_e01 : ⁅e 0, e 1⁆ = e 2 := lie_e _ _ _ (by funext i; fin_cases i <;>
  simp [e, cross_apply])
@[simp] theorem lie_e12 : ⁅e 1, e 2⁆ = e 0 := lie_e _ _ _ (by funext i; fin_cases i <;>
  simp [e, cross_apply])
@[simp] theorem lie_e20 : ⁅e 2, e 0⁆ = e 1 := lie_e _ _ _ (by funext i; fin_cases i <;>
  simp [e, cross_apply])
@[simp] theorem lie_e10 : ⁅e 1, e 0⁆ = -e 2 := lie_e_neg _ _ _ (by funext i; fin_cases i <;>
  simp [e, cross_apply])
@[simp] theorem lie_e21 : ⁅e 2, e 1⁆ = -e 0 := lie_e_neg _ _ _ (by funext i; fin_cases i <;>
  simp [e, cross_apply])
@[simp] theorem lie_e02 : ⁅e 0, e 2⁆ = -e 1 := lie_e_neg _ _ _ (by funext i; fin_cases i <;>
  simp [e, cross_apply])

theorem lie_eq_zero_of_basis {M : Type*} [AddCommGroup M] [Module ℚ M] [LieRingModule So3 M]
    [LieModule ℚ So3 M] (m : M) (h0 : ⁅e 0, m⁆ = 0) (h1 : ⁅e 1, m⁆ = 0) (h2 : ⁅e 2, m⁆ = 0)
    (x : So3) : ⁅x, m⁆ = 0 := by
  rw [eq_sum x]; simp only [add_lie, smul_lie, h0, h1, h2, smul_zero, add_zero]

end So3

open So3 TensorProduct

def so3Casimir : QuasitriangularLieQuasiBialgebra ℚ So3 where
  t := e 0 ⊗ₜ e 0 + e 1 ⊗ₜ e 1 + e 2 ⊗ₜ e 2
  comm_t := by simp only [map_add, TensorProduct.comm_tmul]
  t_mem := by
    rw [LieModule.mem_maxTrivSubmodule]
    refine lie_eq_zero_of_basis _ ?_ ?_ ?_ <;>
    simp only [lie_add, LieModule.lie_tmul_right, lie_self, lie_e01, lie_e12, lie_e20, lie_e10,
      lie_e21, lie_e02, zero_tmul, tmul_zero, neg_tmul, tmul_neg] <;> abel

theorem quasitriangular_so3Casimir :
    ∃ T : QuasitriangularLieQuasiBialgebra ℚ So3, T.t = e 0 ⊗ₜ e 0 + e 1 ⊗ₜ e 1 + e 2 ⊗ₜ e 2 :=
  ⟨so3Casimir, rfl⟩

theorem not_quasitriangular_e0_tmul_e0 :
    ¬ ∃ T : QuasitriangularLieQuasiBialgebra ℚ So3, T.t = e 0 ⊗ₜ e 0 := by
  rintro ⟨T, hT⟩
  have h := T.t_mem
  rw [hT, LieModule.mem_maxTrivSubmodule] at h
  have h1 := h (e 1)
  simp only [LieModule.lie_tmul_right, lie_e10, neg_tmul, tmul_neg] at h1
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 2)
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0))) h1
  simp only [map_add, map_neg, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.coe_proj, Function.eval, e, map_zero] at h2
  norm_num [Pi.single_apply, show (0 : Fin 3) ≠ 2 by decide] at h2

def so3Volume : CoboundaryLieQuasiBialgebra ℚ So3 where
  φ := (e 0 ⊗ₜ e 1) ⊗ₜ e 2 - (e 1 ⊗ₜ e 0) ⊗ₜ e 2 + (e 1 ⊗ₜ e 2) ⊗ₜ e 0 -
    (e 2 ⊗ₜ e 1) ⊗ₜ e 0 + (e 2 ⊗ₜ e 0) ⊗ₜ e 1 - (e 0 ⊗ₜ e 2) ⊗ₜ e 1
  swap₁₂ := by
    simp only [map_add, map_sub, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, LinearMap.id_coe, id]; abel
  swap₂₃ := by
    simp only [map_add, map_sub, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.id_coe, id,
      TensorProduct.assoc_symm_tmul]; abel
  φ_mem := by
    rw [LieModule.mem_maxTrivSubmodule]
    refine lie_eq_zero_of_basis _ ?_ ?_ ?_ <;>
    simp only [lie_add, lie_sub, LieModule.lie_tmul_right, lie_self, lie_e01, lie_e12, lie_e20,
      lie_e10, lie_e21, lie_e02, zero_tmul, tmul_zero, neg_tmul, tmul_neg, add_tmul] <;> abel

section Semion

set_option maxSynthPendingDepth 3

abbrev SemionAlg : Type := MonoidAlgebra ℂ (Multiplicative (ZMod 2))

def sgen : SemionAlg := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

theorem sgen_mul_sgen : sgen * sgen = 1 := by
  rw [sgen, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def, one_mul]; rfl

def pMinus : SemionAlg := (2⁻¹ : ℂ) • (1 - sgen)

theorem pMinus_mul_pMinus : pMinus * pMinus = pMinus := by
  simp only [pMinus, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, sgen_mul_sgen]
  module

theorem counit_pMinus : Coalgebra.counit (R := ℂ) pMinus = 0 := by
  simp [pMinus, sgen]

abbrev H3 : Type := SemionAlg ⊗[ℂ] (SemionAlg ⊗[ℂ] SemionAlg)

def semionX : H3 := pMinus ⊗ₜ (pMinus ⊗ₜ pMinus)

theorem semionX_mul_self : semionX * semionX = semionX := by
  simp only [semionX, Algebra.TensorProduct.tmul_mul_tmul, pMinus_mul_pMinus]

theorem semion_sq : (1 + (-2 : ℂ) • semionX) * (1 + (-2 : ℂ) • semionX) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, semionX_mul_self]; module

def semionAssoc : H3ˣ := ⟨1 + (-2 : ℂ) • semionX, 1 + (-2 : ℂ) • semionX, semion_sq, semion_sq⟩

def semionQ : QuasiBialgebraStruct ℂ SemionAlg :=
  { Bialgebra.toQuasiBialgebraStruct ℂ SemionAlg with assoc := semionAssoc }

theorem semionAssoc_ne_one : semionQ.assoc ≠ 1 := fun h => by
  have h' := congrArg (fun x : H3 => Algebra.TensorProduct.lmul' ℂ (S := SemionAlg)
    (Algebra.TensorProduct.map (AlgHom.id ℂ SemionAlg) (Algebra.TensorProduct.lmul' ℂ) x))
    (congrArg Units.val h)
  simp only [semionQ, semionAssoc, semionX, map_add, map_one, map_smul, Units.val_one,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lmul'_apply_tmul,
    pMinus_mul_pMinus] at h'
  rw [add_eq_left, smul_eq_zero] at h'
  rcases h' with h' | h'
  · norm_num at h'
  rw [pMinus, smul_eq_zero, sub_eq_zero] at h'
  rcases h' with h' | h'
  · norm_num at h'
  rw [sgen, MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at h'
  exact absurd h' (by decide)

theorem semionR_mul :
    (1 + (-1 + Complex.I) • (pMinus ⊗ₜ[ℂ] pMinus)) * (1 + (-1 - Complex.I) • (pMinus ⊗ₜ pMinus)) =
      (1 : SemionAlg ⊗[ℂ] SemionAlg) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, pMinus_mul_pMinus, add_assoc, ← add_smul]
  rw [add_eq_left]
  convert zero_smul ℂ _ using 2
  linear_combination -Complex.I_sq

theorem semionR_mul' :
    (1 + (-1 - Complex.I) • (pMinus ⊗ₜ[ℂ] pMinus)) * (1 + (-1 + Complex.I) • (pMinus ⊗ₜ pMinus)) =
      (1 : SemionAlg ⊗[ℂ] SemionAlg) := by
  rw [mul_comm, semionR_mul]

def semionR : (SemionAlg ⊗[ℂ] SemionAlg)ˣ :=
  ⟨1 + (-1 + Complex.I) • (pMinus ⊗ₜ pMinus), 1 + (-1 - Complex.I) • (pMinus ⊗ₜ pMinus),
    semionR_mul, semionR_mul'⟩

end Semion

end Inhabitants

end CoboundarySanity

end

namespace NilpotentAssociator

section General

noncomputable def expS {R : Type*} [Ring R] [Algebra ℚ R] (A : R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • A ^ n

noncomputable def dbl {R : Type*} [Semiring R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if Even n then PowerSeries.coeff (n / 2) f else 0

lemma sum_range_even {M : Type*} [AddCommMonoid M] (F : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), (if Even i then F (i / 2) else 0)
      = ∑ a ∈ Finset.range (m + 1), F a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m + 1)]
    have h1 : ¬ Even (2 * m + 1) := by simp
    have h2 : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
    have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp [h1, h2, h3]

lemma dbl_mul {R : Type*} [Semiring R] (f g : PowerSeries R) : dbl (f * g) = dbl f * dbl g := by
  ext n
  simp only [dbl, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hn : Even n
  · obtain ⟨m, rfl⟩ := hn
    rw [if_pos ⟨m, rfl⟩, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hm : (m + m) / 2 = m := by omega
    rw [hm, show (m + m).succ = 2 * m + 1 by omega, show m.succ = m + 1 by rfl,
      ← sum_range_even (fun a => PowerSeries.coeff a f * PowerSeries.coeff (m - a) g) m]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hi2 : Even i
    · obtain ⟨a, rfl⟩ := hi2
      have e1 : Even (m + m - (a + a)) := ⟨m - a, by omega⟩
      have e2 : (m + m - (a + a)) / 2 = m - (a + a) / 2 := by omega
      simp only [if_pos (show Even (a + a) from ⟨a, rfl⟩), if_pos e1, e2]
    · simp [hi2]
  · rw [if_neg hn]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : Even i
    · have hj : ¬ Even j := fun hj => hn (hij ▸ hi.add hj)
      simp [hj]
    · simp [hi]

end General

open TensorProduct

@[ext] structure G : Type where
  v : Fin 3 → ℚ
  z : Fin 3 → ℚ

namespace G

def toProd : G ≃ (Fin 3 → ℚ) × (Fin 3 → ℚ) where
  toFun x := (x.v, x.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : AddCommGroup G := toProd.addCommGroup
noncomputable instance : Module ℚ G := toProd.module ℚ

@[simp] lemma zero_v : (0 : G).v = 0 := rfl
@[simp] lemma zero_z : (0 : G).z = 0 := rfl
@[simp] lemma add_v (x y : G) : (x + y).v = x.v + y.v := rfl
@[simp] lemma add_z (x y : G) : (x + y).z = x.z + y.z := rfl
@[simp] lemma neg_v (x : G) : (-x).v = -x.v := rfl
@[simp] lemma neg_z (x : G) : (-x).z = -x.z := rfl
@[simp] lemma sub_v (x y : G) : (x - y).v = x.v - y.v := rfl
@[simp] lemma sub_z (x y : G) : (x - y).z = x.z - y.z := rfl
@[simp] lemma smul_v (r : ℚ) (x : G) : (r • x).v = r • x.v := rfl
@[simp] lemma smul_z (r : ℚ) (x : G) : (r • x).z = r • x.z := rfl

instance : Bracket G G :=
  ⟨fun x y => ⟨0, fun i => x.v (i + 1) * y.v (i + 2) - x.v (i + 2) * y.v (i + 1)⟩⟩

@[simp] lemma lie_v (x y : G) : ⁅x, y⁆.v = 0 := rfl
@[simp] lemma lie_z (x y : G) (i : Fin 3) :
    ⁅x, y⁆.z i = x.v (i + 1) * y.v (i + 2) - x.v (i + 2) * y.v (i + 1) := rfl

noncomputable instance : LieRing G where
  add_lie x y z := by
    ext i
    · simp
    · simp; ring
  lie_add x y z := by
    ext i
    · simp
    · simp; ring
  lie_self x := by
    ext i
    · simp
    · simp; ring
  leibniz_lie x y z := by
    ext i
    · simp
    · simp

noncomputable instance : LieAlgebra ℚ G where
  lie_smul t x y := by
    ext i
    · simp
    · simp; ring

def V (i : Fin 3) : G := ⟨Pi.single i 1, 0⟩

def Z (i : Fin 3) : G := ⟨0, Pi.single i 1⟩

lemma lie_Z_right (x : G) (i : Fin 3) : ⁅x, Z i⁆ = 0 := by
  ext j
  · simp
  · simp [Z]

lemma lie_V_right (x : G) (j : Fin 3) :
    ⁅x, V j⁆ = x.v (j + 2) • Z (j + 1) - x.v (j + 1) • Z (j + 2) := by
  ext i
  · simp [Z]
  · fin_cases i <;> fin_cases j <;> simp [V, Z]

noncomputable def tt : G ⊗[ℚ] G := ∑ i : Fin 3, (V i ⊗ₜ[ℚ] Z i + Z i ⊗ₜ[ℚ] V i)

lemma comm_tt : TensorProduct.comm ℚ G G tt = tt := by
  simp [tt, add_comm]

lemma tt_mem : tt ∈ LieModule.maxTrivSubmodule ℚ G (G ⊗[ℚ] G) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  simp only [tt, lie_add, TensorProduct.LieModule.lie_tmul_right, lie_Z_right, lie_V_right,
    Fin.sum_univ_three]
  simp [sub_tmul, tmul_sub, smul_tmul]
  abel

noncomputable def T : QuasitriangularLieQuasiBialgebra ℚ G := ⟨tt, comm_tt, tt_mem⟩

end G

open G

abbrev U : Type := UniversalEnvelopingAlgebra ℚ G

section Env

attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra (ι comulAlgHom)

lemma ι_comm {z : G} (hz : ∀ x : G, ⁅z, x⁆ = 0) (x : G) :
    ι ℚ x * ι ℚ z = ι ℚ z * ι ℚ x := by
  have h := (ι ℚ).map_lie z x
  rw [hz, map_zero, LieRing.of_associative_ring_bracket] at h
  exact (sub_eq_zero.mp h.symm).symm

lemma ι_mem_center {z : G} (hz : ∀ x : G, ⁅z, x⁆ = 0) :
    ι ℚ z ∈ Subalgebra.center ℚ U := by
  rw [Subalgebra.mem_center_iff]
  intro u
  obtain ⟨a, rfl⟩ : ∃ a, UniversalEnvelopingAlgebra.mkAlgHom ℚ G a = u :=
    RingCon.mkₐ_surjective (α := ℚ) (UniversalEnvelopingAlgebra.ringCon ℚ G) u
  induction a using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _)
  | ι x => exact ι_comm hz x
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

lemma tmul_mem_center {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B] {a : A} {b : B}
    (ha : a ∈ Subalgebra.center ℚ A) (hb : b ∈ Subalgebra.center ℚ B) :
    a ⊗ₜ[ℚ] b ∈ Subalgebra.center ℚ (A ⊗[ℚ] B) := by
  rw [Subalgebra.mem_center_iff] at *
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ha x, hb y]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

lemma comul_ι (x : G) : comulAlgHom ℚ G (ι ℚ x) = ι ℚ x ⊗ₜ 1 + 1 ⊗ₜ ι ℚ x := by
  rw [comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

noncomputable def P (a b c : G) : U ⊗[ℚ] (U ⊗[ℚ] U) := ι ℚ a ⊗ₜ (ι ℚ b ⊗ₜ ι ℚ c)

open Algebra.TensorProduct (map assoc includeLeft includeRight)

noncomputable def f1 : U ⊗[ℚ] (U ⊗[ℚ] U) →ₐ[ℚ] U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U)) :=
  map (.id ℚ _) (map (.id ℚ _) (comulAlgHom ℚ G))

noncomputable def f2 : U ⊗[ℚ] (U ⊗[ℚ] U) →ₐ[ℚ] U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U)) :=
  (assoc ℚ ℚ ℚ _ _ _).toAlgHom.comp (map (comulAlgHom ℚ G) (.id ℚ _))

noncomputable def f3 : U ⊗[ℚ] (U ⊗[ℚ] U) →ₐ[ℚ] U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U)) :=
  includeRight (A := U)

noncomputable def f4 : U ⊗[ℚ] (U ⊗[ℚ] U) →ₐ[ℚ] U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U)) :=
  (map (.id ℚ _) (assoc ℚ ℚ ℚ _ _ _).toAlgHom).comp
    (map (.id ℚ _) (map (comulAlgHom ℚ G) (.id ℚ _)))

noncomputable def f5 : U ⊗[ℚ] (U ⊗[ℚ] U) →ₐ[ℚ] U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U)) :=
  (map (.id ℚ _) (assoc ℚ ℚ ℚ _ _ _).toAlgHom).comp
    ((assoc ℚ ℚ ℚ _ _ _).toAlgHom.comp includeLeft)

noncomputable def δ : U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U)) :=
  f1.toLinearMap + f2.toLinearMap - (f3.toLinearMap + f4.toLinearMap + f5.toLinearMap)

noncomputable def K : Submodule ℚ (U ⊗[ℚ] (U ⊗[ℚ] U)) :=
  Subalgebra.toSubmodule (Subalgebra.center ℚ (U ⊗[ℚ] (U ⊗[ℚ] U))) ⊓
  (Subalgebra.toSubmodule
    (Subalgebra.center ℚ (U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U))))).comap f1.toLinearMap ⊓
  (Subalgebra.toSubmodule
    (Subalgebra.center ℚ (U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U))))).comap f3.toLinearMap ⊓
  (Subalgebra.toSubmodule
    (Subalgebra.center ℚ (U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U))))).comap f5.toLinearMap ⊓
  LinearMap.ker δ

lemma tU_eq : T.tU = ∑ i : Fin 3, (ι ℚ (V i) ⊗ₜ[ℚ] ι ℚ (Z i) + ι ℚ (Z i) ⊗ₜ[ℚ] ι ℚ (V i)) := by
  simp only [QuasitriangularLieQuasiBialgebra.tU, T, tt, map_sum, map_add, TensorProduct.map_tmul,
    LieHom.coe_toLinearMap]

def cm {R : Type*} [Ring R] (a b : R) : R := a * b - b * a

lemma cm_add_left {R : Type*} [Ring R] (a b c : R) : cm (a + b) c = cm a c + cm b c := by
  simp only [cm, add_mul, mul_add]; abel

lemma cm_add_right {R : Type*} [Ring R] (a b c : R) : cm a (b + c) = cm a b + cm a c := by
  simp only [cm, add_mul, mul_add]; abel

lemma cm_tmul (a b c d : U) :
    cm (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (1 : U))) ((1 : U) ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d)) = a ⊗ₜ (cm b c ⊗ₜ d) := by
  simp only [cm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sub_tmul, tmul_sub]

lemma cm_ι (x y : G) : cm (ι ℚ x) (ι ℚ y) = ι ℚ ⁅x, y⁆ := by
  rw [(ι ℚ).map_lie x y, LieRing.of_associative_ring_bracket, cm]

noncomputable def X : U ⊗[ℚ] (U ⊗[ℚ] U) :=
  assoc ℚ ℚ ℚ _ _ _ (T.tU ⊗ₜ (1 : U)) * (1 ⊗ₜ T.tU) -
    (1 ⊗ₜ T.tU) * assoc ℚ ℚ ℚ _ _ _ (T.tU ⊗ₜ (1 : U))

lemma X_eq :
    X = ∑ i : Fin 3, (P (Z i) (Z (i + 2)) (Z (i + 1)) - P (Z i) (Z (i + 1)) (Z (i + 2))) := by
  have h12 : assoc ℚ ℚ ℚ _ _ _ (T.tU ⊗ₜ (1 : U)) = ∑ i : Fin 3,
      (ι ℚ (V i) ⊗ₜ (ι ℚ (Z i) ⊗ₜ 1) + ι ℚ (Z i) ⊗ₜ (ι ℚ (V i) ⊗ₜ 1)) := by
    rw [tU_eq]
    simp only [sum_tmul, add_tmul, map_sum, map_add, Algebra.TensorProduct.assoc_tmul]
  have h23 : (1 : U) ⊗ₜ[ℚ] T.tU = ∑ i : Fin 3,
      (1 ⊗ₜ (ι ℚ (V i) ⊗ₜ ι ℚ (Z i)) + 1 ⊗ₜ (ι ℚ (Z i) ⊗ₜ ι ℚ (V i))) := by
    rw [tU_eq]
    simp only [tmul_sum, tmul_add]
  change cm _ _ = _
  rw [h12, h23]
  simp only [Fin.sum_univ_three, cm_add_left, cm_add_right, cm_tmul, cm_ι, lie_Z_right,
    lie_V_right]
  have hV : ∀ i : Fin 3, (V i).v = Pi.single i 1 := fun _ => rfl
  have hZ : ∀ i : Fin 3, (Z i).v = 0 := fun _ => rfl
  simp [-UniversalEnvelopingAlgebra.ι_apply, P, hV, hZ, neg_tmul, tmul_neg]
  abel

noncomputable def heis (i : Fin 3) : G →ₗ⁅ℚ⁆ Matrix (Fin 3) (Fin 3) ℚ where
  toFun x := !![0, x.v (i + 1), x.z i; 0, 0, x.v (i + 2); 0, 0, 0]
  map_add' x y := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  map_smul' r x := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  map_lie' {x y} := by
    rw [LieRing.of_associative_ring_bracket]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
    ring

def corner : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] ℚ where
  toFun M := M 0 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def φ (i : Fin 3) : U →ₗ[ℚ] ℚ :=
  corner ∘ₗ (UniversalEnvelopingAlgebra.lift ℚ (heis i)).toLinearMap

noncomputable def Λ : U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ
    TensorProduct.map (φ 0) (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (φ 1) (φ 2))

noncomputable def Φ : PowerSeries (U ⊗[ℚ] (U ⊗[ℚ] U)) := dbl (expS ((24 : ℚ)⁻¹ • X))

end Env

end NilpotentAssociator

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped TensorProduct

noncomputable section

open scoped TensorProduct

namespace BraidedCoboundaryRouteModels
section ExpSeries

variable (k : Type*) {A : Type*} [Field k] [Semiring A] [Algebra k A]

def expSeries (a : A) : PowerSeries A := PowerSeries.mk fun n => ((n.factorial : k)⁻¹) • a ^ n

def sqExpSeries (a : A) : PowerSeries A :=
  PowerSeries.mk fun n => if 2 ∣ n then (((n / 2).factorial : k)⁻¹) • a ^ (n / 2) else 0

variable {k}

theorem expSeries_mul [CharZero k] {a b : A} (h : Commute a b) :
    expSeries k a * expSeries k b = expSeries k (a + b) := by
  ext n
  simp only [PowerSeries.coeff_mul, expSeries, PowerSeries.coeff_mk, h.add_pow',
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  subst hx
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  have h1 := Nat.add_choose_mul_factorial_mul_factorial x.1 x.2
  rw [Nat.choose_symm_add]
  have h2 : ((x.1 + x.2).factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (x.1.factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (x.2.factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  exact_mod_cast h1.symm.trans (by ring)

theorem map_sqExpSeries {B : Type*} [Semiring B] [Algebra k B] (f : A →ₐ[k] B) (a : A) :
    PowerSeries.map f.toRingHom (sqExpSeries k a) = sqExpSeries k (f a) := by
  ext n
  simp only [sqExpSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

def dbl (φ : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => if 2 ∣ n then PowerSeries.coeff (n / 2) φ else 0

def dblEmb : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun p => (2 * p.1, 2 * p.2), by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)⟩

theorem dblEmb_apply (p : ℕ × ℕ) : dblEmb p = (2 * p.1, 2 * p.2) := rfl

theorem dbl_mul (φ ψ : PowerSeries A) : dbl (φ * ψ) = dbl φ * dbl ψ := by
  ext n
  simp only [dbl, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ two_pos]
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal m).map dblEmb)
      (s₂ := Finset.antidiagonal (2 * m)) ?_ ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp [dblEmb_apply]
    · intro x hx
      simp only [Finset.mem_map, Finset.mem_antidiagonal, dblEmb_apply] at hx ⊢
      obtain ⟨p, hp, rfl⟩ := hx
      omega
    · intro x hx hx'
      simp only [Finset.mem_map, Finset.mem_antidiagonal, dblEmb_apply, not_exists,
        not_and] at hx hx'
      split_ifs with h1 h2 <;> try simp only [zero_mul, mul_zero]
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact absurd (Prod.ext (by simp; omega) (by simp; omega)) (hx' (a, b) (by omega))
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    split_ifs with h1 h2 <;> try simp only [zero_mul, mul_zero]
    exact absurd (hx ▸ dvd_add h1 h2) hn

theorem sqExpSeries_eq_dbl (a : A) : sqExpSeries k a = dbl (expSeries k a) := by
  ext n
  simp only [sqExpSeries, dbl, expSeries, PowerSeries.coeff_mk]

theorem sqExpSeries_mul [CharZero k] {a b : A} (hb : b ∈ Subalgebra.center k A) :
    sqExpSeries k a * sqExpSeries k b = sqExpSeries k (a + b) := by
  rw [sqExpSeries_eq_dbl, sqExpSeries_eq_dbl, sqExpSeries_eq_dbl, ← dbl_mul,
    expSeries_mul (Subalgebra.mem_center_iff.mp hb a)]

end ExpSeries

section TmulCenter

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

theorem tmul_mem_center {a : A} {b : B} (ha : a ∈ Subalgebra.center k A)
    (hb : b ∈ Subalgebra.center k B) : a ⊗ₜ[k] b ∈ Subalgebra.center k (A ⊗[k] B) := by
  rw [Subalgebra.mem_center_iff] at *
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp only [Algebra.TensorProduct.tmul_mul_tmul, ha, hb]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

end TmulCenter

def N (k : Type*) [Field k] : Type _ := (Fin 3 → k) × (Fin 3 → k)

namespace N

variable {k : Type*} [Field k]

scoped instance : AddCommGroup (N k) := inferInstanceAs (AddCommGroup ((Fin 3 → k) × (Fin 3 → k)))
scoped instance : Module k (N k) := inferInstanceAs (Module k ((Fin 3 → k) × (Fin 3 → k)))

def fst (x : N k) : Fin 3 → k := Prod.fst (α := Fin 3 → k) (β := Fin 3 → k) x

def mk (a b : Fin 3 → k) : N k := (a, b)

scoped instance : Bracket (N k) (N k) := ⟨fun x y => mk 0 (crossProduct x.fst y.fst)⟩

theorem lie_def (x y : N k) : ⁅x, y⁆ = mk 0 (crossProduct x.fst y.fst) := rfl

@[simp] theorem fst_mk (a b : Fin 3 → k) : (mk a b).fst = a := rfl
@[simp] theorem fst_add (x y : N k) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem fst_smul (c : k) (x : N k) : (c • x).fst = c • x.fst := rfl

def snd (x : N k) : Fin 3 → k := Prod.snd (α := Fin 3 → k) (β := Fin 3 → k) x

@[simp] theorem snd_mk (a b : Fin 3 → k) : (mk a b).snd = b := rfl
@[simp] theorem snd_add (x y : N k) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem snd_smul (c : k) (x : N k) : (c • x).snd = c • x.snd := rfl
@[simp] theorem mk_zero : (mk 0 0 : N k) = 0 := rfl
theorem mk_add (a b a' b' : Fin 3 → k) : mk a b + mk a' b' = mk (a + a') (b + b') := rfl
theorem smul_mk (c : k) (a b : Fin 3 → k) : c • mk a b = mk (c • a) (c • b) := rfl

scoped instance : LieRing (N k) where
  add_lie x y z := by simp only [lie_def, fst_add, map_add, LinearMap.add_apply, mk_add, add_zero]
  lie_add x y z := by simp only [lie_def, fst_add, map_add, mk_add, add_zero]
  lie_self x := by simp only [lie_def, cross_self, mk_zero]
  leibniz_lie x y z := by simp only [lie_def, fst_mk, map_zero, LinearMap.zero_apply, mk_zero,
    add_zero]

scoped instance : LieAlgebra k (N k) where
  lie_smul c x y := by simp only [lie_def, fst_smul, map_smul, smul_mk, smul_zero]

def e (i : Fin 3) : N k := mk (Pi.single i 1) 0

def f (i : Fin 3) : N k := mk 0 (Pi.single i 1)

@[simp] theorem fst_lie (x y : N k) : ⁅x, y⁆.fst = 0 := rfl

theorem lie_of_fst_eq_zero_left {z : N k} (hz : z.fst = 0) (x : N k) : ⁅z, x⁆ = 0 := by
  simp only [lie_def, hz, map_zero, LinearMap.zero_apply, mk_zero]

theorem lie_of_fst_eq_zero_right {z : N k} (hz : z.fst = 0) (x : N k) : ⁅x, z⁆ = 0 := by
  simp only [lie_def, hz, map_zero, mk_zero]

@[simp] theorem fst_f (i : Fin 3) : (f i : N k).fst = 0 := rfl

theorem mk_zero_eq (b : Fin 3 → k) : mk 0 b = b 0 • f 0 + b 1 • f 1 + b 2 • f 2 := by
  simp only [f, smul_mk, mk_add, smul_zero, add_zero]
  congr 1
  ext i
  fin_cases i <;> simp

def t : N k ⊗[k] N k := ∑ i, (e i ⊗ₜ f i + f i ⊗ₜ e i)

theorem comm_t : TensorProduct.comm k (N k) (N k) t = t := by
  simp only [t, map_sum, map_add, TensorProduct.comm_tmul, add_comm]

theorem t_mem : t ∈ LieModule.maxTrivSubmodule k (N k) (N k ⊗[k] N k) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  simp only [t, lie_add, TensorProduct.LieModule.lie_tmul_right,
    lie_of_fst_eq_zero_right (fst_f _), TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    add_zero, zero_add, Fin.sum_univ_three, lie_def, mk_zero_eq, e, fst_mk, cross_apply,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  simp
  simp only [TensorProduct.neg_tmul]
  module

end N

open N

variable {k : Type*} [Field k] [CharZero k]

def nilCasimir (k : Type*) [Field k] : QuasitriangularLieQuasiBialgebra k (N k) :=
  ⟨t, comm_t, t_mem⟩

section Associator

open UniversalEnvelopingAlgebra (ι comulAlgHom)
open Algebra.TensorProduct (map assoc includeLeft includeRight)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k) in
abbrev UN : Type _ := UniversalEnvelopingAlgebra k (N k)

omit [CharZero k] in
theorem ι_mem_center {z : N k} (hz : z.fst = 0) : ι k z ∈ Subalgebra.center k (UN k) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  obtain ⟨y, rfl⟩ : ∃ x, UniversalEnvelopingAlgebra.mkAlgHom k (N k) x = y :=
    RingCon.mkₐ_surjective (UniversalEnvelopingAlgebra.ringCon k (N k)) y
  induction y using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι x =>
    change ι k x * ι k z = ι k z * ι k x
    have := LieHom.map_lie (ι k) x z
    rw [lie_of_fst_eq_zero_right hz, map_zero, Ring.lie_def] at this
    exact sub_eq_zero.mp this.symm
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

omit [CharZero k] in
theorem ιf_mem_center (i : Fin 3) : ι k (f i : N k) ∈ Subalgebra.center k (UN k) :=
  ι_mem_center (fst_f i)

omit [CharZero k] in
theorem comul_ι (x : N k) : comulAlgHom k (N k) (ι k x) = ι k x ⊗ₜ 1 + 1 ⊗ₜ ι k x := by
  simp only [comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.primitiveLieHom, LieHom.coe_mk]

omit [CharZero k] in
theorem ι_commutator (u v : N k) : ι k u * ι k v - ι k v * ι k u = ι k ⁅u, v⁆ := by
  rw [LieHom.map_lie, Ring.lie_def]

omit [CharZero k] in
theorem tU_eq : (nilCasimir k).tU =
    ∑ i, (ι k (e i) ⊗ₜ[k] ι k (f i) + ι k (f i) ⊗ₜ[k] ι k (e i) : UN k ⊗[k] UN k) := by
  simp only [QuasitriangularLieQuasiBialgebra.tU, nilCasimir, t, map_sum, map_add,
    TensorProduct.map_tmul, LieHom.coe_toLinearMap]

theorem sum_commutator {R : Type*} [Ring R] (a b : Fin 3 → R) :
    (∑ i, a i) * (∑ j, b j) - (∑ j, b j) * (∑ i, a i) = ∑ i, ∑ j, (a i * b j - b j * a i) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i => b j * a i)]
  simp only [← Finset.sum_sub_distrib]

variable (k) in
def kappa : UN k ⊗[k] (UN k ⊗[k] UN k) :=
  assoc k k k _ _ _ ((nilCasimir k).tU ⊗ₜ (1 : UN k)) * (1 ⊗ₜ (nilCasimir k).tU) -
    (1 ⊗ₜ (nilCasimir k).tU) * assoc k k k _ _ _ ((nilCasimir k).tU ⊗ₜ (1 : UN k))

omit [CharZero k] in
theorem kappa_eq : kappa k =
    ∑ i, ∑ j, ι k (f i : N k) ⊗ₜ[k] (ι k ⁅(e i : N k), e j⁆ ⊗ₜ[k] ι k (f j : N k)) := by
  rw [kappa, tU_eq, TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, sum_commutator]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [TensorProduct.add_tmul, map_add, Algebra.TensorProduct.assoc_tmul,
    TensorProduct.tmul_add, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]
  rw [← Subalgebra.mem_center_iff.mp (ιf_mem_center i) (ι k (e j)),
    Subalgebra.mem_center_iff.mp (ιf_mem_center j) (ι k (f i)),
    Subalgebra.mem_center_iff.mp (ιf_mem_center j) (ι k (e i)), ← ι_commutator,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

variable (k) in
abbrev m₁ : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (UN k ⊗[k] (UN k ⊗[k] UN k)) :=
  map (.id k _) (map (.id k _) (comulAlgHom k (N k)))

variable (k) in
abbrev m₂ : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (UN k ⊗[k] (UN k ⊗[k] UN k)) :=
  (assoc k k k _ _ _).toAlgHom.comp (map (comulAlgHom k (N k)) (.id k _))

variable (k) in
abbrev m₃ : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (UN k ⊗[k] (UN k ⊗[k] UN k)) :=
  includeRight

variable (k) in
abbrev m₄ : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (UN k ⊗[k] (UN k ⊗[k] UN k)) :=
  (map (.id k _) (assoc k k k _ _ _).toAlgHom).comp
    (map (.id k _) (map (comulAlgHom k (N k)) (.id k _)))

variable (k) in
abbrev m₅ : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (UN k ⊗[k] (UN k ⊗[k] UN k)) :=
  (map (.id k _) (assoc k k k _ _ _).toAlgHom).comp ((assoc k k k _ _ _).toAlgHom.comp includeLeft)

omit [CharZero k] in
theorem pentagon_tmul (u v w : N k) :
    m₁ k (ι k u ⊗ₜ (ι k v ⊗ₜ ι k w)) + m₂ k (ι k u ⊗ₜ (ι k v ⊗ₜ ι k w)) =
      m₃ k (ι k u ⊗ₜ (ι k v ⊗ₜ ι k w)) + m₄ k (ι k u ⊗ₜ (ι k v ⊗ₜ ι k w)) +
        m₅ k (ι k u ⊗ₜ (ι k v ⊗ₜ ι k w)) := by
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comul_ι,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, map_add, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]
  abel

omit [CharZero k] in
theorem mem_center_tmul {u v w : N k} (hu : u.fst = 0) (hv : v.fst = 0) (hw : w.fst = 0)
    (m : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (UN k ⊗[k] (UN k ⊗[k] UN k)))
    (hm : m = m₁ k ∨ m = m₂ k ∨ m = m₃ k ∨ m = m₄ k ∨ m = m₅ k) :
    m (ι k u ⊗ₜ (ι k v ⊗ₜ ι k w)) ∈ Subalgebra.center k _ := by
  have hu := ι_mem_center hu
  have hv := ι_mem_center hv
  have hw := ι_mem_center hw
  have one {B : Type _} [Ring B] [Algebra k B] : (1 : B) ∈ Subalgebra.center k B := one_mem _
  have T := @tmul_mem_center k
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comul_ι,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, map_add, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]
  · exact add_mem (T hu (T hv (T hw one))) (T hu (T hv (T one hw)))
  · exact add_mem (T hu (T one (T hv hw))) (T one (T hu (T hv hw)))
  · exact T one (T hu (T hv hw))
  · exact add_mem (T hu (T hv (T one hw))) (T hu (T one (T hv hw)))
  · exact T hu (T hv (T hw one))

theorem kappa_mem_center
    (m : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (UN k ⊗[k] (UN k ⊗[k] UN k)))
    (hm : m = m₁ k ∨ m = m₂ k ∨ m = m₃ k ∨ m = m₄ k ∨ m = m₅ k) (c : k) :
    m (c • kappa k) ∈ Subalgebra.center k _ := by
  rw [kappa_eq, map_smul, map_sum]
  exact Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => by
    rw [map_sum]
    exact Subalgebra.sum_mem _ fun j _ => mem_center_tmul (fst_f i) (fst_lie _ _) (fst_f j) m hm) _

theorem pentagon_kappa (c : k) :
    m₁ k (c • kappa k) + m₂ k (c • kappa k) =
      m₃ k (c • kappa k) + m₄ k (c • kappa k) + m₅ k (c • kappa k) := by
  simp only [kappa_eq, map_smul, map_sum, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pentagon_tmul _ _ _

variable (k) in
def kzAssociator : PowerSeries (UN k ⊗[k] (UN k ⊗[k] UN k)) :=
  sqExpSeries k ((24 : k)⁻¹ • kappa k)

omit [CharZero k] in
theorem kz_coeff_zero : PowerSeries.coeff 0 (kzAssociator k) = 1 := by
  simp only [kzAssociator, sqExpSeries, PowerSeries.coeff_mk]; simp

omit [CharZero k] in
theorem kz_coeff_two : PowerSeries.coeff 2 (kzAssociator k) = (24 : k)⁻¹ • kappa k := by
  simp only [kzAssociator, sqExpSeries, PowerSeries.coeff_mk]; simp

theorem kz_pentagon :
    PowerSeries.map (m₁ k).toRingHom (kzAssociator k) *
        PowerSeries.map (m₂ k).toRingHom (kzAssociator k) =
      PowerSeries.map (m₃ k).toRingHom (kzAssociator k) *
        PowerSeries.map (m₄ k).toRingHom (kzAssociator k) *
        PowerSeries.map (m₅ k).toRingHom (kzAssociator k) := by
  have h := fun m hm => kappa_mem_center (k := k) m hm (24 : k)⁻¹
  unfold kzAssociator
  rw [map_sqExpSeries (m₁ k), map_sqExpSeries (m₂ k), map_sqExpSeries (m₃ k),
    map_sqExpSeries (m₄ k), map_sqExpSeries (m₅ k)]
  rw [    sqExpSeries_mul (h _ (Or.inr (Or.inl rfl))),
    sqExpSeries_mul (h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    sqExpSeries_mul (h _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), pentagon_kappa]

section NonDegenerate

def rho (a : Fin 3) : N k →ₗ⁅k⁆ Matrix (Fin 3) (Fin 3) k where
  toFun x := x.fst (a + 1) • Matrix.single 0 1 1 + x.fst (a + 2) • Matrix.single 1 2 1 +
    x.snd a • Matrix.single 0 2 1
  map_add' x y := by simp only [fst_add, snd_add, Pi.add_apply, add_smul]; abel
  map_smul' c x := by
    simp only [fst_smul, snd_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
      smul_add]
  map_lie' {x y} := by
    simp only [lie_def, fst_mk, snd_mk, Pi.zero_apply, zero_smul, zero_add, Ring.lie_def,
      add_mul, mul_add, smul_mul_smul_comm, Matrix.single_mul_single_same, mul_one]
    simp (disch := decide) only [Matrix.single_mul_single_of_ne, smul_zero, add_zero,
      zero_add]
    rw [← sub_smul, cross_apply]
    congr 1
    fin_cases a <;> simp <;> ring

def phi (a : Fin 3) : UN k →ₗ[k] k :=
  (Matrix.entryLinearMap k k (0 : Fin 3) (2 : Fin 3)).comp
    (UniversalEnvelopingAlgebra.lift k (rho a)).toLinearMap

omit [CharZero k] in
theorem phi_ι (a : Fin 3) (x : N k) : phi a (ι k x) = x.snd a := by
  simp only [phi, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, Matrix.entryLinearMap_apply]
  simp [rho]

def psi : UN k ⊗[k] (UN k ⊗[k] UN k) →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map (phi 0)
    ((TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map (phi 2) (phi 1))

theorem psi_kappa : psi (kappa k) = 1 := by
  rw [kappa_eq]
  simp only [psi, LinearMap.comp_apply, map_sum, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, phi_ι, smul_eq_mul]
  simp [f, e, lie_def, Fin.sum_univ_three, cross_apply]

theorem kappa_ne_zero : kappa k ≠ 0 := fun h => by
  have := psi_kappa (k := k)
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem kz_coeff_two_ne_zero : PowerSeries.coeff 2 (kzAssociator k) ≠ 0 := by
  rw [kz_coeff_two]
  exact smul_ne_zero (inv_ne_zero (by norm_num)) kappa_ne_zero

theorem kzAssociator_ne_one : kzAssociator k ≠ 1 := fun h =>
  kz_coeff_two_ne_zero (by rw [h, PowerSeries.coeff_one]; simp)

end NonDegenerate

end Associator

section FirstTheorem

open UniversalEnvelopingAlgebra (ι counitAlgHom)
open Algebra.TensorProduct (map)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k) in
abbrev midCounit : UN k ⊗[k] (UN k ⊗[k] UN k) →ₐ[k] UN k ⊗[k] (k ⊗[k] UN k) :=
  map (.id k _) (map (counitAlgHom k (N k)) (.id k _))

omit [CharZero k] in
theorem sqExpSeries_zero {A : Type*} [Semiring A] [Algebra k A] :
    sqExpSeries k (0 : A) = 1 := by
  ext n
  simp only [sqExpSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp
  · split_ifs <;> first | contradiction | omega | rfl |
      (rw [zero_pow (by omega), smul_zero])

theorem midCounit_kappa : midCounit k (kappa k) = 0 := by
  rw [kappa_eq]
  simp only [midCounit, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, counitAlgHom,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.zero_apply, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, Finset.sum_const_zero]

theorem midCounit_kzAssociator :
    PowerSeries.map (midCounit k).toRingHom (kzAssociator k) = 1 := by
  rw [kzAssociator, map_sqExpSeries, map_smul, midCounit_kappa, smul_zero, sqExpSeries_zero]

end FirstTheorem

theorem kz_constantCoeff :
    PowerSeries.constantCoeff (kzAssociator ℂ) = ((1 : (UN ℂ ⊗[ℂ] (UN ℂ ⊗[ℂ] UN ℂ))ˣ) : _) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, kz_coeff_zero, Units.val_one]

theorem kzDrinfeld_first_monoidal :
    IsUnit (kzAssociator ℂ) ∧
      PowerSeries.map (midCounit ℂ).toRingHom (kzAssociator ℂ) = 1 ∧
      PowerSeries.map (m₁ ℂ).toRingHom (kzAssociator ℂ) *
          PowerSeries.map (m₂ ℂ).toRingHom (kzAssociator ℂ) =
        PowerSeries.map (m₃ ℂ).toRingHom (kzAssociator ℂ) *
          PowerSeries.map (m₄ ℂ).toRingHom (kzAssociator ℂ) *
          PowerSeries.map (m₅ ℂ).toRingHom (kzAssociator ℂ) :=
  ⟨⟨⟨kzAssociator ℂ, PowerSeries.invOfUnit (kzAssociator ℂ) 1,
      PowerSeries.mul_invOfUnit _ _ kz_constantCoeff,
      PowerSeries.invOfUnit_mul _ _ kz_constantCoeff⟩, rfl⟩,
    midCounit_kzAssociator, kz_pentagon⟩

theorem kzDrinfeld_sep_bracket_ne_zero : kappa ℂ ≠ 0 := kappa_ne_zero

theorem kzDrinfeld_sep_coeff_two_ne_zero : PowerSeries.coeff 2 (kzAssociator ℂ) ≠ 0 :=
  kz_coeff_two_ne_zero

theorem kzDrinfeld_sep_ne_one : kzAssociator ℂ ≠ 1 := kzAssociator_ne_one

end BraidedCoboundaryRouteModels

noncomputable section

open scoped TensorProduct

namespace CoboundaryInhabitants

section Sl2

open LieAlgebra.SpecialLinear TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k : Type*) [Field k]

abbrev Sl2 : Type _ := sl (Fin 2) k

def slH : Sl2 k := singleSubSingle 0 1 1

def slE : Sl2 k := single 0 1 (by decide) 1

def slF : Sl2 k := single 1 0 (by decide) 1

def val : Sl2 k →ₗ[k] Matrix (Fin 2) (Fin 2) k where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entry (i j : Fin 2) : Sl2 k →ₗ[k] k where
  toFun x := x.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_apply (i j : Fin 2) (x : Sl2 k) : entry k i j x = x.1 i j := rfl

def pairing (i j i' j' : Fin 2) : Sl2 k ⊗[k] Sl2 k →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (entry k i j) (entry k i' j'))

def matMul : Sl2 k ⊗[k] Sl2 k →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
  TensorProduct.lift ((LinearMap.mul k _).compl₁₂ (val k) (val k))

variable {k}

theorem lie_slH_slE : ⁅slH k, slE k⁆ = (2 : k) • slE k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [slH, Fin.isValue, val_singleSubSingle, slE, val_single, Fin.zero_eta,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, true_and, one_ne_zero, false_and,
        sub_zero, and_false, mul_zero,
        Finset.sum_const_zero, and_true, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, sub_self, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Fin.mk_one,
        zero_ne_one, zero_sub, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
        ite_self, and_self, neg_zero]; norm_num

theorem lie_slH_slF : ⁅slH k, slF k⁆ = (-2 : k) • slF k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [slH, Fin.isValue, val_singleSubSingle, slF, val_single, Fin.zero_eta,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, true_and, one_ne_zero, false_and,
        sub_zero, and_true, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zero_ne_one, and_false,
        ite_self, Finset.sum_const_zero, sub_self, neg_smul, NegMemClass.coe_neg,
        SetLike.val_smul, Matrix.smul_single, smul_eq_mul, Matrix.neg_apply, neg_zero, Fin.mk_one,
        zero_sub, mul_neg, and_self, Finset.sum_neg_distrib]; norm_num

theorem lie_slE_slF : ⁅slE k, slF k⁆ = slH k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [slE, Fin.isValue, val_single, slF,
      Matrix.single_mul_single_same, mul_one, Fin.zero_eta, Matrix.sub_apply,
      Matrix.single_apply_same, one_ne_zero, and_self, not_false_eq_true,
      Matrix.single_apply_of_ne, sub_zero, slH, val_singleSubSingle, Fin.mk_one, zero_ne_one,
      and_false, and_true, sub_self, zero_sub]

theorem lie_slE_slH : ⁅slE k, slH k⁆ = (-2 : k) • slE k := by
  rw [← lie_skew, lie_slH_slE, neg_smul]

theorem lie_slF_slH : ⁅slF k, slH k⁆ = (2 : k) • slF k := by
  rw [← lie_skew, lie_slH_slF, neg_smul, neg_neg]

theorem lie_slF_slE : ⁅slF k, slE k⁆ = -slH k := by
  rw [← lie_skew, lie_slE_slF]

theorem sl2_eq_sum (x : Sl2 k) :
    x = x.1 0 0 • slH k + x.1 0 1 • slE k + x.1 1 0 • slF k := by
  have hx : x.1 1 1 = -x.1 0 0 := by
    have h : Matrix.trace x.1 = 0 := x.2
    rw [Matrix.trace_fin_two] at h; linear_combination h
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, slH, slE, slF,
      AddMemClass.coe_add, SetLike.val_smul, val_singleSubSingle, val_single, Matrix.smul_single,
      smul_eq_mul, mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply_same, one_ne_zero, and_self, not_false_eq_true,
      Matrix.single_apply_of_ne, sub_zero, and_false, add_zero, and_true, Fin.mk_one, zero_ne_one,
      sub_self, mul_zero, zero_add, hx, zero_sub, mul_neg]

variable (k) [CharZero k]

def casimirTensor : Sl2 k ⊗[k] Sl2 k :=
  (2⁻¹ : k) • slH k ⊗ₜ slH k + slE k ⊗ₜ slF k + slF k ⊗ₜ slE k

omit [CharZero k] in
theorem comm_casimirTensor : TensorProduct.comm k _ _ (casimirTensor k) = casimirTensor k := by
  simp only [casimirTensor, map_add, map_smul, comm_tmul]; abel

theorem casimirTensor_mem :
    casimirTensor k ∈ LieModule.maxTrivSubmodule k (Sl2 k) (Sl2 k ⊗[k] Sl2 k) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  rw [sl2_eq_sum x]
  simp only [add_lie, smul_lie]
  have h1 : ⁅slH k, casimirTensor k⁆ = 0 := by
    simp only [casimirTensor, lie_add, lie_smul, LieModule.lie_tmul_right, lie_self,
      lie_slH_slE, lie_slH_slF, zero_tmul, tmul_zero, ← smul_tmul', tmul_smul]
    module
  have h2 : ⁅slE k, casimirTensor k⁆ = 0 := by
    simp only [casimirTensor, lie_add, lie_smul, LieModule.lie_tmul_right, lie_self,
      lie_slE_slH, lie_slE_slF, zero_tmul, tmul_zero, ← smul_tmul', tmul_smul]
    module
  have h3 : ⁅slF k, casimirTensor k⁆ = 0 := by
    simp only [casimirTensor, lie_add, lie_smul, LieModule.lie_tmul_right, lie_self,
      lie_slF_slH, lie_slF_slE, zero_tmul, tmul_zero, ← smul_tmul', tmul_smul, neg_tmul,
      tmul_neg]
    module
  rw [h1, h2, h3]; simp only [smul_zero, add_zero]

def asymTensor : Sl2 k ⊗[k] Sl2 k :=
  (2⁻¹ : k) • slH k ⊗ₜ slH k + slE k ⊗ₜ slF k - slF k ⊗ₜ slE k

theorem comm_asymTensor_ne : TensorProduct.comm k _ _ (asymTensor k) ≠ asymTensor k := by
  intro h
  have := congrArg (pairing k 0 1 1 0) h
  simp only [pairing, Fin.isValue, asymTensor, map_sub, map_add, map_smul, comm_tmul, lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply, smul_eq_mul] at this
  simp only [Fin.isValue, slH, entry_apply, val_singleSubSingle, Matrix.sub_apply, zero_ne_one,
      and_false, not_false_eq_true, Matrix.single_apply_of_ne, one_ne_zero, and_true, sub_self,
      mul_zero, slF, val_single, and_self, slE, add_zero, Matrix.single_apply_same, mul_one,
      zero_sub, zero_add, sub_zero] at this
  norm_num at this

theorem asymTensor_not_mem :
    asymTensor k ∉ LieModule.maxTrivSubmodule k (Sl2 k) (Sl2 k ⊗[k] Sl2 k) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro h
  have := congrArg (pairing k 0 0 0 1) (h (slE k))
  simp only [pairing, Fin.isValue, asymTensor, lie_add, lie_sub, lie_smul,
      LieModule.lie_tmul_right, lie_slE_slH, neg_smul, lie_self, zero_tmul, lie_slE_slF,
      zero_add, tmul_zero, add_zero, map_add, map_sub, lift.tmul, map_neg, map_smul,
      LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply, smul_eq_mul,
      map_zero, smul_tmul', tmul_smul, tmul_neg, neg_tmul, smul_neg] at this
  simp only [Fin.isValue, slE, entry_apply, val_single, Matrix.single_apply_same, slH,
      val_singleSubSingle, Matrix.sub_apply, one_ne_zero, and_self, not_false_eq_true,
      Matrix.single_apply_of_ne, sub_zero, mul_one, zero_ne_one, and_false, and_true, sub_self,
      mul_zero, neg_zero, add_zero] at this
  norm_num at this

def symTensor : Sl2 k ⊗[k] Sl2 k :=
  slH k ⊗ₜ slH k + slE k ⊗ₜ slF k + slF k ⊗ₜ slE k

omit [CharZero k] in
theorem comm_symTensor : TensorProduct.comm k _ _ (symTensor k) = symTensor k := by
  simp only [symTensor, map_add, comm_tmul]; abel

theorem symTensor_not_mem :
    symTensor k ∉ LieModule.maxTrivSubmodule k (Sl2 k) (Sl2 k ⊗[k] Sl2 k) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro h
  have := congrArg (pairing k 0 1 0 0) (h (slE k))
  simp only [pairing, Fin.isValue, symTensor, lie_add, LieModule.lie_tmul_right, lie_slE_slH,
      neg_smul, lie_self, zero_tmul, lie_slE_slF, zero_add, tmul_zero, add_zero, map_add,
      lift.tmul, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply, smul_eq_mul, map_zero] at this
  simp only [Fin.isValue, slE, entry_apply, val_single, Matrix.single_apply_same, slH,
      val_singleSubSingle, Matrix.sub_apply, one_ne_zero, and_self, not_false_eq_true,
      Matrix.single_apply_of_ne, sub_zero, mul_one, zero_ne_one, and_false, and_true, sub_self,
      mul_zero, neg_zero, add_zero] at this
  norm_num at this

def trPair (x : Sl2 k) : Sl2 k →ₗ[k] k :=
  (Matrix.traceLinearMap (Fin 2) k k) ∘ₗ (LinearMap.mulLeft k x.1) ∘ₗ val k

def traceContract (x : Sl2 k) : Sl2 k ⊗[k] Sl2 k →ₗ[k] Sl2 k :=
  TensorProduct.lift ((LinearMap.lsmul k (Sl2 k)).compl₁₂ (trPair k x) LinearMap.id)

omit [CharZero k] in
theorem trPair_basis (x : Sl2 k) :
    trPair k x (slH k) = 2 * x.1 0 0 ∧ trPair k x (slE k) = x.1 1 0 ∧
      trPair k x (slF k) = x.1 0 1 := by
  have hx : x.1 1 1 = -x.1 0 0 := by
    have h : Matrix.trace x.1 = 0 := x.2
    rw [Matrix.trace_fin_two] at h; linear_combination h
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [trPair, val, slH, slE, slF, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, val_singleSubSingle, val_single,
      Matrix.sub_apply, Matrix.single_apply, Fin.isValue, and_true, one_ne_zero, zero_ne_one,
      and_false, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add, mul_neg, hx,
      ↓reduceIte]
  ring

theorem traceContract_casimirTensor (x : Sl2 k) : traceContract k x (casimirTensor k) = x := by
  obtain ⟨hH, hE, hF⟩ := trPair_basis k x
  simp only [traceContract, casimirTensor, map_add, map_smul, lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.lsmul_apply, LinearMap.id_coe, id_eq, hH, hE, hF]
  conv_rhs => rw [sl2_eq_sum x]
  module

def sl2Casimir : QuasitriangularLieQuasiBialgebra k (Sl2 k) where
  t := casimirTensor k
  comm_t := comm_casimirTensor k
  t_mem := casimirTensor_mem k

theorem matMul_sl2Casimir : matMul k (sl2Casimir k).t = (3 / 2 : k) • 1 := by
  simp only [matMul, val, sl2Casimir, casimirTensor, slH, Fin.isValue, slE, slF, map_add,
      map_smul, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      val_singleSubSingle, map_sub, LinearMap.sub_apply, LinearMap.mul_apply_apply, val_single,
      Matrix.single_mul_single_same, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, true_and,
      and_true, one_ne_zero, and_false, not_false_eq_true, sub_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, false_and,
      ite_self, Finset.sum_const_zero, smul_eq_mul, and_self, add_zero,
      Matrix.one_apply_eq, Fin.mk_one, zero_ne_one, zero_sub,
      sub_self, Nat.reduceAdd, ne_eq, Matrix.one_apply_ne, sub_neg_eq_add, zero_add]
  all_goals norm_num

theorem traceContract_sl2Casimir (x : Sl2 k) : traceContract k x (sl2Casimir k).t = x :=
  traceContract_casimirTensor k x

def sl2CasimirComplex : QuasitriangularLieQuasiBialgebra ℂ (Sl2 ℂ) := sl2Casimir ℂ

theorem sl2CasimirComplex_standard :
    matMul ℂ sl2CasimirComplex.t = (3 / 2 : ℂ) • 1 ∧
      ∀ x : Sl2 ℂ, traceContract ℂ x sl2CasimirComplex.t = x :=
  ⟨matMul_sl2Casimir ℂ, traceContract_sl2Casimir ℂ⟩

theorem sl2CasimirComplex_sep_comm :
    ¬ ∃ T : QuasitriangularLieQuasiBialgebra ℂ (Sl2 ℂ), T.t = asymTensor ℂ := by
  rintro ⟨T, hT⟩
  have h := T.comm_t
  rw [hT] at h
  exact comm_asymTensor_ne ℂ h

theorem sl2CasimirComplex_sep_mem :
    TensorProduct.comm ℂ _ _ (symTensor ℂ) = symTensor ℂ ∧
      ¬ ∃ T : QuasitriangularLieQuasiBialgebra ℂ (Sl2 ℂ), T.t = symTensor ℂ := by
  refine ⟨comm_symTensor ℂ, ?_⟩
  rintro ⟨T, hT⟩
  have h := T.t_mem
  rw [hT] at h
  exact symTensor_not_mem ℂ h

end Sl2

section Semion

open CoboundarySanity
open Algebra.TensorProduct (map assoc includeLeft includeRight)

def signHom : Multiplicative (ZMod 2) →* ℂ where
  toFun a := if a = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    have h : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp only [mul_one, ↓reduceIte, one_mul, ofAdd_eq_one, one_ne_zero, mul_neg, neg_neg,
        ite_eq_left_iff]
    all_goals decide

def sign : SemionAlg →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ (Multiplicative (ZMod 2)) signHom

theorem sign_sgen : sign sgen = -1 := by
  simp only [sign, signHom, sgen, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      ofAdd_eq_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_neg, mul_one]

theorem sign_pMinus : sign pMinus = 1 := by
  simp only [pMinus, map_smul, map_sub, map_one, sign_sgen, sub_neg_eq_add, smul_eq_mul]; norm_num

def sign₂ : SemionAlg ⊗[ℂ] SemionAlg →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lmul' ℂ).comp (map sign sign)

def counit₂ : SemionAlg ⊗[ℂ] SemionAlg →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lmul' ℂ).comp
    (map (Bialgebra.counitAlgHom ℂ _) (Bialgebra.counitAlgHom ℂ _))

theorem semionQuasitriangular_comul_op_any (R : (SemionAlg ⊗[ℂ] SemionAlg)ˣ) (h : SemionAlg) :
    TensorProduct.comm ℂ _ _ (semionQ.comul h) * R = R * semionQ.comul h := by
  show TensorProduct.comm ℂ _ _ (Bialgebra.comulAlgHom ℂ SemionAlg h) * _ = _
  rw [Bialgebra.comulAlgHom_apply, Coalgebra.comm_comul, mul_comm]; rfl

theorem semionQuasitriangular_standard :
    counit₂ semionR.val = 1 ∧ sign₂ semionR.val = Complex.I ∧
      ∀ B : ZMod 2 → ZMod 2 → ℂ, (∀ a b c, B (a + b) c = B a c * B b c) →
        B 1 1 ≠ sign₂ semionR.val := by
  have hR : sign₂ semionR.val = Complex.I := by
    simp only [sign₂, semionR, AlgHom.coe_comp, Function.comp_apply, map_add, map_one, map_smul,
        Algebra.TensorProduct.map_tmul, sign_pMinus, Algebra.TensorProduct.lmul'_apply_tmul,
        mul_one, smul_eq_mul, add_neg_cancel_left]
  refine ⟨by simp only [counit₂, semionR, AlgHom.coe_comp, Function.comp_apply, map_add, map_one,
      map_smul, Algebra.TensorProduct.map_tmul, Bialgebra.counitAlgHom_apply, counit_pMinus,
      TensorProduct.tmul_zero, map_zero, smul_zero,
      add_zero], hR, fun B hB h => ?_⟩
  rw [hR] at h
  have h0 := hB 0 0 1
  have h2 := hB 1 1 1
  rw [h, show (1 : ZMod 2) + 1 = 0 from rfl, Complex.I_mul_I] at h2
  rw [show (0 : ZMod 2) + 0 = 0 from rfl, h2] at h0
  norm_num at h0

end Semion

section NegBraiding

open CategoryTheory MonoidalCategory BraidedCategory CoboundarySanity

theorem neg_hom_ne_hom {X Y : ModuleCat.{0} ℚ} (e : X ≅ Y) (hX : ¬ Limits.IsZero X) :
    -e.hom ≠ e.hom := by
  intro h
  have h2 : e.hom = 0 := by
    have h3 : (2 : ℚ) • e.hom = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  exact hX ((Limits.IsZero.iff_id_eq_zero X).2 (by rw [← e.hom_inv_id, h2, Limits.zero_comp]))

theorem not_isZero_unit : ¬ Limits.IsZero (𝟙_ (ModuleCat.{0} ℚ)) := fun h => by
  exact (one_ne_zero : (1 : ℚ) ≠ 0) ((ModuleCat.isZero_iff_subsingleton.1 h).elim _ _)

theorem negBraidingCoboundary_not_hexagon :
    ¬ ∀ X Y Z : ModuleCat.{0} ℚ,
      (α_ X Y Z).hom ≫ negBraidingCoboundary.cobraiding X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
        (negBraidingCoboundary.cobraiding X Y ▷ Z) ≫ (α_ Y X Z).hom ≫
          (Y ◁ negBraidingCoboundary.cobraiding X Z) := by
  intro h
  have h1 := h (𝟙_ _) (𝟙_ _) (𝟙_ _)
  have hb : ∀ X Y : ModuleCat.{0} ℚ, negBraidingCoboundary.cobraiding X Y = -(β_ X Y).hom :=
    fun _ _ => rfl
  simp only [hb] at h1
  have e1 : (-(β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom) ▷ 𝟙_ _ =
      -((β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom ▷ 𝟙_ _) := (tensorRight _).map_neg
  have e2 : 𝟙_ _ ◁ (-(β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom) =
      -(𝟙_ _ ◁ (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom) := (tensorLeft _).map_neg
  rw [e1, e2] at h1
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg,
    ← BraidedCategory.hexagon_forward] at h1
  refine neg_hom_ne_hom ((α_ _ _ _) ≪≫ (β_ _ _) ≪≫ (α_ _ _ _)) (fun hz => not_isZero_unit
    (hz.of_iso (ρ_ (𝟙_ _ ⊗ 𝟙_ _) ≪≫ ρ_ (𝟙_ _)).symm)) h1

/-- Twice the symmetry of rational vector spaces is not involutive, so it is not the structure of
a coboundary category. -/
theorem not_exists_cobraiding_eq_two_smul_braiding :
    ¬ ∃ h : CoboundaryCategory (ModuleCat.{0} ℚ),
      ∀ X Y : ModuleCat.{0} ℚ, h.cobraiding X Y = (2 : ℚ) • (β_ X Y).hom := by
  rintro ⟨h, hb⟩
  have h1 := h.cobraiding_involutive (𝟙_ _) (𝟙_ _)
  rw [hb, Linear.comp_smul, Linear.smul_comp, SymmetricCategory.symmetry, smul_smul] at h1
  have h2 : (3 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    have h3 : (3 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) =
        ((2 : ℚ) * 2) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) -
          𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) := by
      rw [show ((2 : ℚ) * 2) = 3 + 1 by norm_num, add_smul, one_smul, add_sub_cancel_right]
    rw [h3, h1, sub_self]
  exact not_isZero_unit (((Limits.IsZero.iff_id_eq_zero _).2
    ((smul_eq_zero.1 h2).resolve_left (by norm_num))).of_iso (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).symm)

/-- Naturality and involutivity do not give the compatibility with the tensor product.  On rational
vector spaces carrying a sign (the product with the discrete monoidal category of the group `ℤˣ`),
the symmetry multiplied by the product of the two signs is natural and involutive; on
`X ⊗ Y ⊗ Z` the two composites of the compatibility carry the sign of `X` and the sign of `Z`, so
the family is no coboundary structure. -/
theorem exists_natural_involutive_not_cobraiding :
    ∃ b : ∀ X Y : ModuleCat.{0} ℚ × Discrete ℤˣ, X ⊗ Y ⟶ Y ⊗ X,
      (∀ {X X' Y Y' : ModuleCat.{0} ℚ × Discrete ℤˣ} (f : X ⟶ X') (g : Y ⟶ Y'),
        (f ⊗ₘ g) ≫ b X' Y' = b X Y ≫ (g ⊗ₘ f)) ∧
      (∀ X Y : ModuleCat.{0} ℚ × Discrete ℤˣ, b X Y ≫ b Y X = 𝟙 (X ⊗ Y)) ∧
      ¬ ∃ h : CoboundaryCategory (ModuleCat.{0} ℚ × Discrete ℤˣ), h.cobraiding = b := by
  refine ⟨fun X Y => (((X.2.as * Y.2.as : ℤˣ) : ℤ) • (β_ X.1 Y.1).hom,
    eqToHom (by ext; exact mul_comm _ _)), ?_, ?_, ?_⟩
  · intro X X' Y Y' f g
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    have hX : X.2.as = X'.2.as := Discrete.eq_of_hom f.2
    have hY : Y.2.as = Y'.2.as := Discrete.eq_of_hom g.2
    show (f.1 ⊗ₘ g.1) ≫ (((X'.2.as * Y'.2.as : ℤˣ) : ℤ) • (β_ X'.1 Y'.1).hom) =
      (((X.2.as * Y.2.as : ℤˣ) : ℤ) • (β_ X.1 Y.1).hom) ≫ (g.1 ⊗ₘ f.1)
    rw [← hX, ← hY, Preadditive.comp_zsmul, Preadditive.zsmul_comp, braiding_naturality]
  · intro X Y
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    show (((X.2.as * Y.2.as : ℤˣ) : ℤ) • (β_ X.1 Y.1).hom) ≫
      (((Y.2.as * X.2.as : ℤˣ) : ℤ) • (β_ Y.1 X.1).hom) = 𝟙 (X.1 ⊗ Y.1)
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, SymmetricCategory.symmetry, smul_smul,
      mul_comm Y.2.as, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  · rintro ⟨h, hb⟩
    have h1 : (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _)).hom ≫
        (((-1 * (1 * 1) : ℤˣ) : ℤ) • (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _ ⊗ 𝟙_ _)).hom) ≫
        (((1 * 1 : ℤˣ) : ℤ) • (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom) ▷ 𝟙_ _ ≫
        (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _)).hom =
        (((-1 * 1 * 1 : ℤˣ) : ℤ) • (β_ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ _) (𝟙_ _)).hom) ≫
          𝟙_ _ ◁ (((-1 * 1 : ℤˣ) : ℤ) • (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom) := by
      have := congrArg Prod.fst (h.cactus (𝟙_ _, ⟨-1⟩) (𝟙_ _, ⟨1⟩) (𝟙_ _, ⟨1⟩))
      rw [hb] at this
      exact this
    simp only [mul_one, Units.val_neg, Units.val_one, one_smul, neg_smul, Preadditive.comp_neg,
      Preadditive.neg_comp] at h1
    have e2 : 𝟙_ _ ◁ (-(β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom) =
        -(𝟙_ _ ◁ (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom) := (tensorLeft _).map_neg
    rw [e2, Preadditive.comp_neg, neg_neg, braiding_cactus] at h1
    exact neg_hom_ne_hom ((β_ _ _) ≪≫ whiskerLeftIso _ (β_ _ _))
      (fun hz => not_isZero_unit (hz.of_iso (ρ_ (𝟙_ _ ⊗ 𝟙_ _) ≪≫ ρ_ (𝟙_ _)).symm)) h1

end NegBraiding

end CoboundaryInhabitants

end

end

end

namespace CoboundaryKZParameter

theorem scale_one {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    (T : QuasitriangularLieQuasiBialgebra k g) : T.scale 1 = T := by
  cases T
  simp only [QuasitriangularLieQuasiBialgebra.scale, one_smul]

end CoboundaryKZParameter

namespace CoboundarySanity

section LieTwin

open scoped TensorProduct

/-- A tensor is the `t` of a quasitriangular Lie quasi-bialgebra exactly when it is a symmetric
invariant tensor in the sense of `LieAlgebra.IsSymmInvariantTensor`. -/
theorem quasitriangular_iff_isSymmInvariantTensor (k g : Type*) [CommRing k] [LieRing g]
    [LieAlgebra k g] (t : g ⊗[k] g) :
    (∃ T : QuasitriangularLieQuasiBialgebra k g, T.t = t) ↔
      LieAlgebra.IsSymmInvariantTensor k t := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.comm_t, fun x => (LieModule.mem_maxTrivSubmodule k g _ T.t).1 T.t_mem x⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨t, h1, (LieModule.mem_maxTrivSubmodule k g _ t).2 h2⟩, rfl⟩

/-- The defining tensor is determined by the structure: two quasitriangular structures with the
same `t` are equal. -/
theorem quasitriangular_ext {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    (T T' : QuasitriangularLieQuasiBialgebra k g) (h : T.t = T'.t) : T = T' := by
  cases T; cases T'; cases h; rfl

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- A symmetric tensor that is not invariant: on `gl₂(ℚ)` with the commutator bracket,
`E₀₀ ⊗ E₀₀` is symmetric, but `E₀₁` sends it to `-(E₀₁ ⊗ E₀₀ + E₀₀ ⊗ E₀₁) ≠ 0`. -/
theorem not_quasitriangular_single_tmul_single :
    ¬ ∃ T : QuasitriangularLieQuasiBialgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      T.t = Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ) := by
  rintro ⟨T, hT⟩
  have h := T.t_mem
  rw [hT, LieModule.mem_maxTrivSubmodule] at h
  have h1 := h (Matrix.single 0 1 (1 : ℚ))
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2))
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)))) h1
  simp [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def] at h2

end LieTwin

end CoboundarySanity

namespace CoboundarySanity

section EnvelopingTensor

open scoped TensorProduct
open UniversalEnvelopingAlgebra (ι comulAlgHom)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- The commutator of `ι x ⊗ 1 + 1 ⊗ ι x` with the image in `U(g) ⊗ U(g)` of a tensor `s` of
`g ⊗ g` is the image of `⁅x, s⁆`. -/
theorem commutator_map_ι (x : g) (s : g ⊗[k] g) :
    (ι k x ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g) +
          (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] ι k x) *
        TensorProduct.map (ι k).toLinearMap (ι k).toLinearMap s -
      TensorProduct.map (ι k).toLinearMap (ι k).toLinearMap s *
        (ι k x ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g) +
          (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] ι k x) =
      TensorProduct.map (ι k).toLinearMap (ι k).toLinearMap ⁅x, s⁆ := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul, sub_self, lie_zero]
  | tmul a b =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.map_tmul,
      LieHom.coe_toLinearMap, LieHom.map_lie, Ring.lie_def, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]
    abel
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, lie_add, map_add, ← h₁, ← h₂]
    simp only [mul_add, add_mul]
    abel

/-- `tU` commutes with the coproduct `Δ(ι x) = ι x ⊗ 1 + 1 ⊗ ι x` of every element of `g`. -/
theorem tU_commute_comul_ι (T : QuasitriangularLieQuasiBialgebra k g) (x : g) :
    Commute T.tU (comulAlgHom k g (ι k x)) := by
  have h := commutator_map_ι x T.t
  rw [(LieModule.mem_maxTrivSubmodule k g (g ⊗[k] g) T.t).1 T.t_mem x, map_zero, sub_eq_zero] at h
  have hΔ : comulAlgHom k g (ι k x) = ι k x ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g) +
      (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] ι k x := by
    simp only [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.primitiveLieHom, LieHom.coe_mk]
  rw [hΔ]
  exact h.symm

/-- `tU` is symmetric: the exchange of the two factors of `U(g) ⊗ U(g)` fixes it. -/
theorem comm_tU (T : QuasitriangularLieQuasiBialgebra k g) :
    TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) T.tU =
      T.tU := by
  unfold QuasitriangularLieQuasiBialgebra.tU
  rw [← TensorProduct.map_comm, T.comm_t]

/-- Rescaling `t` rescales `tU`. -/
theorem tU_scale (c : k) (T : QuasitriangularLieQuasiBialgebra k g) :
    (T.scale c).tU = c • T.tU := by
  simp only [QuasitriangularLieQuasiBialgebra.tU, QuasitriangularLieQuasiBialgebra.scale, map_smul]

/-- On the abelian Lie algebra `ℚ` with `t = 1 ⊗ 1`, the character of `U(ℚ)` that sends `ι x` to
`x` takes the value `1` on the product of the two legs of `tU`. -/
theorem lmul_map_tU_one_tmul_one (T : QuasitriangularLieQuasiBialgebra ℚ ℚ)
    (hT : T.t = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) :
    Algebra.TensorProduct.lmul' ℚ (Algebra.TensorProduct.map
      (UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ))
      (UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)) T.tU) = 1 := by
  simp only [QuasitriangularLieQuasiBialgebra.tU, hT, TensorProduct.map_tmul,
    LieHom.coe_toLinearMap, Algebra.TensorProduct.map_tmul,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.id_apply, Algebra.TensorProduct.lmul'_apply_tmul,
    mul_one]

/-- On the abelian Lie algebra `ℚ` with `t = 1 ⊗ 1`, rescaling `t` by `2` doubles the value of
that character on the product of the two legs of `tU`: it is `2`, not `1`. -/
theorem lmul_map_tU_scale_two (T : QuasitriangularLieQuasiBialgebra ℚ ℚ)
    (hT : T.t = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) :
    Algebra.TensorProduct.lmul' ℚ (Algebra.TensorProduct.map
      (UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ))
      (UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)) (T.scale 2).tU) = 2 := by
  rw [tU_scale, map_smul, map_smul, lmul_map_tU_one_tmul_one T hT, smul_eq_mul, mul_one]

end EnvelopingTensor

end CoboundarySanity

namespace CoboundaryInhabitants

section Sl2Enveloping

open LieAlgebra.SpecialLinear TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k : Type*) [Field k]

/-- The quadratic Casimir element of `U(sl₂)`, the product of the two legs of `tU` for the Casimir
tensor, acts on the two-dimensional representation as the scalar `3 / 2`. -/
theorem mul_map_tU_sl2Casimir [CharZero k] :
    LinearMap.mul' k (Matrix (Fin 2) (Fin 2) k)
      (TensorProduct.map (UniversalEnvelopingAlgebra.lift k (sl (Fin 2) k).incl).toLinearMap
        (UniversalEnvelopingAlgebra.lift k (sl (Fin 2) k).incl).toLinearMap (sl2Casimir k).tU) =
      (3 / 2 : k) • 1 := by
  have hval : (UniversalEnvelopingAlgebra.lift k (sl (Fin 2) k).incl).toLinearMap ∘ₗ
      (UniversalEnvelopingAlgebra.ι k).toLinearMap = val k := by
    ext x : 1
    simp only [LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap,
      AlgHom.toLinearMap_apply, UniversalEnvelopingAlgebra.lift_ι_apply, val]
    rfl
  have hmul : LinearMap.mul' k (Matrix (Fin 2) (Fin 2) k) ∘ₗ TensorProduct.map (val k) (val k) =
      matMul k := by
    ext a b
    simp only [matMul, AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
      LinearMap.coe_comp, Function.comp_apply, map_tmul, LinearMap.mul'_apply, lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply]
  rw [QuasitriangularLieQuasiBialgebra.tU, TensorProduct.map_map, hval]
  exact (LinearMap.congr_fun hmul _).trans (matMul_sl2Casimir k)

end Sl2Enveloping

end CoboundaryInhabitants

namespace CoboundarySanity

open scoped TensorProduct

section TensorLeg

open QuasitriangularLieQuasiBialgebra (tensorLeg)

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V]

/-- On a pure tensor, `tensorLeg` lets the first leg act on the `i`-th factor and the second leg on
the `j`-th factor, and leaves the other factors alone. -/
theorem tensorLeg_tmul_tprod {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : g) (v : Fin n → V) :
    tensorLeg V hij (a ⊗ₜ[ℂ] b) (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update (Function.update v i ⁅a, v i⁆) j ⁅b, v j⁆) := by
  simp only [tensorLeg, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    PiTensorProduct.mapMultilinear_apply, PiTensorProduct.map_tprod]
  congr 1
  funext l
  by_cases hj : l = j
  · subst hj
    simp only [Function.update_self, LieModule.toEnd_apply_apply]
  · by_cases hi : l = i
    · subst hi
      simp only [Function.update_of_ne hj, Function.update_self, LieModule.toEnd_apply_apply]
    · simp only [Function.update_of_ne hj, Function.update_of_ne hi, LinearMap.id_apply]

/-- Exchanging the two places and the two legs together changes nothing. -/
theorem tensorLeg_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : g) :
    tensorLeg V hij (a ⊗ₜ[ℂ] b) = tensorLeg V hij.symm (b ⊗ₜ[ℂ] a) := by
  simp only [tensorLeg, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Function.update_comm hij]

end TensorLeg

section TensorLegValues

open QuasitriangularLieQuasiBialgebra (tensorLeg)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- A value that tells the two legs apart: on `ℂ × ℂ`, with the two coordinate projections as
legs, the tensor `p₁ ⊗ p₂` at the places `0, 1` fixes `(1, 0) ⊗ (0, 1)`. -/
theorem tensorLeg_proj_tmul_proj :
    tensorLeg (g := Module.End ℂ (ℂ × ℂ)) (ℂ × ℂ) (show (0 : Fin 2) ≠ 1 by decide)
        (((LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)) ⊗ₜ[ℂ]
          ((LinearMap.inr ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ)))
        (PiTensorProduct.tprod ℂ ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))]) =
      PiTensorProduct.tprod ℂ ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] := by
  rw [tensorLeg_tmul_tprod]
  congr 1
  funext l
  fin_cases l <;> simp

/-- The same legs in the other order kill `(1, 0) ⊗ (0, 1)`: the tensor `p₂ ⊗ p₁` is not
`p₁ ⊗ p₂`, and `tensorLeg` sees the difference. -/
theorem tensorLeg_proj_tmul_proj_swap :
    tensorLeg (g := Module.End ℂ (ℂ × ℂ)) (ℂ × ℂ) (show (0 : Fin 2) ≠ 1 by decide)
        (((LinearMap.inr ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ)) ⊗ₜ[ℂ]
          ((LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)))
        (PiTensorProduct.tprod ℂ ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))]) = 0 := by
  rw [tensorLeg_tmul_tprod]
  refine (PiTensorProduct.tprod ℂ).map_coord_zero (1 : Fin 2) ?_
  simp

end TensorLegValues

end CoboundarySanity

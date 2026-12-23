import Canon.CategoryTheory.Monoidal.BPHopf
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantHopf
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleHopf
import Canon.Lemmas.CategoryTheory.BPHopf.NonUnimodular.Algebra
import Canon.Lemmas.CategoryTheory.BPHopf.RedundantAxioms
import Canon.Lemmas.CategoryTheory.BPHopf.TwoSidedIntegrals
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.BPHopf
import Canon.Lemmas.HandleCalculus.BPHopf.LastAxiom
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic

/-!
# Tests for BP Hopf algebras

The group algebra of a group of order two is one, with trivial ribbon morphism; the zero module
carries none.  Among equivariant relations a group with a central element of order at most two is
one, the translation being the ribbon morphism; a translation of order three is no ribbon morphism.
With trivial ribbon morphism the comultiplication is unchanged by the inverse braiding, and the
braiding is an involution.  Axioms `(i5)`, `(r4)`, `(r6)` and `(r9)` follow from the others.  The
two integrals absorb on both sides, so Sweedler's algebra, which is not unimodular, carries none.
-/

noncomputable section

namespace CategoryTheory.BPHopfSanity

open MonoidalCategory
open scoped TensorProduct MonObj ComonObj

/-- A group with two elements. -/
abbrev G : Type := Multiplicative (ZMod 2)

/-- The group is finite. -/
local instance instFintypeG : Fintype G :=
  inferInstanceAs (Fintype (ZMod 2))

/-- Its group algebra over `ℚ`. -/
abbrev A : ModuleCat.{0} ℚ := ModuleCat.of ℚ (MonoidAlgebra ℚ G)

/-- A group element in the group algebra. -/
abbrev sg (g : G) : MonoidAlgebra ℚ G := MonoidAlgebra.single g 1

/-- Group elements are grouplike. -/
theorem comul_single' (g : G) :
    Coalgebra.comul (R := ℚ) (sg g) = sg g ⊗ₜ[ℚ] sg g := by
  rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
  rfl

/-- The counit of a group element is one. -/
theorem counit_single' (g : G) : Coalgebra.counit (R := ℚ) (sg g) = (1 : ℚ) := by
  rw [MonoidAlgebra.counit_single, CommSemiring.counit_apply]

/-- The antipode inverts group elements. -/
theorem antipode_single' (g : G) : HopfAlgebra.antipode ℚ (sg g) = sg g⁻¹ := by
  rw [MonoidAlgebra.antipode_single]
  simp

/-- Group elements multiply as in the group. -/
theorem single_mul' (g h : G) : sg g * sg h = sg (g * h) := by
  simp [MonoidAlgebra.single_mul_single]

/-- The unit is the neutral element. -/
theorem algebraMap_one' : algebraMap ℚ (MonoidAlgebra ℚ G) 1 = sg 1 := by
  rw [map_one, MonoidAlgebra.one_def]

/-- Morphisms out of the group algebra agree when they agree on group elements. -/
theorem hom_ext_single {M : ModuleCat.{0} ℚ} {f f' : A ⟶ M}
    (h : ∀ g : G, f.hom (sg g) = f'.hom (sg g)) : f = f' :=
  ModuleCat.hom_ext ((MonoidAlgebra.basis G ℚ).ext fun g => by simpa using h g)

/-- Morphisms out of the tensor square agree when they agree on pairs of group elements. -/
theorem tensor_hom_ext_single {M : ModuleCat.{0} ℚ} {f f' : A ⊗ A ⟶ M}
    (h : ∀ g g' : G, f.hom (sg g ⊗ₜ[ℚ] sg g') = f'.hom (sg g ⊗ₜ[ℚ] sg g')) : f = f' :=
  ModuleCat.hom_ext (((MonoidAlgebra.basis G ℚ).tensorProduct
    (MonoidAlgebra.basis G ℚ)).ext fun p => by
      rw [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply]
      exact h p.1 p.2)

/-- The algebra. -/
abbrev monObjA : MonObj A where
  one := ModuleCat.ofHom (Algebra.linearMap ℚ (MonoidAlgebra ℚ G))
  mul := ModuleCat.ofHom (LinearMap.mul' ℚ (MonoidAlgebra ℚ G))
  one_mul := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro m n
    change algebraMap ℚ (MonoidAlgebra ℚ G) m * n = m • n
    exact (Algebra.smul_def m n).symm
  mul_one := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro n m
    change n * algebraMap ℚ (MonoidAlgebra ℚ G) m = m • n
    exact (Algebra.commutes m n).symm.trans (Algebra.smul_def m n).symm
  mul_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'; intro a b c
    change (a * b) * c = a * (b * c)
    exact mul_assoc a b c

/-- The coalgebra. -/
abbrev comonObjA : ComonObj A where
  counit := ModuleCat.ofHom Coalgebra.counit
  comul := ModuleCat.ofHom Coalgebra.comul
  counit_comul := ModuleCat.hom_ext Coalgebra.rTensor_counit_comp_comul
  comul_counit := ModuleCat.hom_ext Coalgebra.lTensor_counit_comp_comul
  comul_assoc := ModuleCat.hom_ext Coalgebra.coassoc.symm

/-- The bialgebra. -/
abbrev bimonObjA : BimonObj A :=
  { monObjA, comonObjA with
    mul_comul := by
      refine tensor_hom_ext_single fun g g' => ?_
      change Coalgebra.comul (R := ℚ) (sg g * sg g') =
        TensorProduct.map (LinearMap.mul' ℚ (MonoidAlgebra ℚ G))
          (LinearMap.mul' ℚ (MonoidAlgebra ℚ G)) ((ModuleCat.Hom.hom (tensorμ A A A A))
          (Coalgebra.comul (R := ℚ) (sg g) ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) (sg g')))
      rw [single_mul', comul_single', comul_single', comul_single']
      change _ = (sg g * sg g') ⊗ₜ[ℚ] (sg g * sg g')
      rw [single_mul']
    one_comul := by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change Coalgebra.comul (R := ℚ) (algebraMap ℚ (MonoidAlgebra ℚ G) 1) =
        algebraMap ℚ (MonoidAlgebra ℚ G) 1 ⊗ₜ[ℚ] algebraMap ℚ (MonoidAlgebra ℚ G) 1
      rw [algebraMap_one', comul_single']
    mul_counit := by
      refine tensor_hom_ext_single fun g g' => ?_
      change Coalgebra.counit (R := ℚ) (sg g * sg g') =
        Coalgebra.counit (R := ℚ) (sg g) • Coalgebra.counit (R := ℚ) (sg g')
      rw [single_mul', counit_single', counit_single', counit_single']
      simp
    one_counit := by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change Coalgebra.counit (R := ℚ) (algebraMap ℚ (MonoidAlgebra ℚ G) 1) = (1 : ℚ)
      rw [algebraMap_one', counit_single'] }

/-- The Hopf algebra. -/
abbrev hopfA : HopfObj A :=
  { bimonObjA with
    antipode := ModuleCat.ofHom (HopfAlgebra.antipode ℚ)
    antipode_left := ModuleCat.hom_ext (HopfAlgebra.mul_antipode_rTensor_comul)
    antipode_right := ModuleCat.hom_ext (HopfAlgebra.mul_antipode_lTensor_comul) }

attribute [local instance] hopfA

/-- The product of two group elements. -/
theorem mul_single (g g' : G) : (μ[A]).hom (sg g ⊗ₜ[ℚ] sg g') = sg (g * g') :=
  single_mul' g g'

/-- The coproduct of a group element. -/
theorem comul_sg (g : G) : (Δ[A]).hom (sg g) = sg g ⊗ₜ[ℚ] sg g :=
  comul_single' g

/-- The value of the unit. -/
theorem one_val : (η[A]).hom (1 : ℚ) = sg 1 :=
  algebraMap_one'

/-- The counit at a group element. -/
theorem counit_sg (g : G) : (ε[A]).hom (sg g) = (1 : ℚ) :=
  counit_single' g

/-- The antipode at a group element. -/
theorem antipode_sg (g : G) : (HopfObj.antipode (X := A)).hom (sg g) = sg g⁻¹ :=
  antipode_single' g

/-- The coefficient of the neutral element. -/
def atOne : A ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom ((Finsupp.lapply 1).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)

/-- The sum of the group elements. -/
def total : 𝟙_ (ModuleCat.{0} ℚ) ⟶ A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (MonoidAlgebra ℚ G) (∑ g : G, sg g))

/-- The tensor square of the neutral element. -/
def copair : 𝟙_ (ModuleCat.{0} ℚ) ⟶ A ⊗ A :=
  (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ (η[A] ⊗ₘ η[A])

/-- The value of the copairing. -/
theorem copair_one : copair.hom (1 : ℚ) = sg 1 ⊗ₜ[ℚ] sg 1 := by
  change algebraMap ℚ (MonoidAlgebra ℚ G) 1 ⊗ₜ[ℚ] algebraMap ℚ (MonoidAlgebra ℚ G) 1 = _
  rw [algebraMap_one']

/-- Each element is its own inverse. -/
theorem inv_eq_self (g : G) : g⁻¹ = g := by
  revert g
  exact fun g => (by decide : ∀ a : ZMod 2, -a = a) g.toAdd

/-- The integral form at a group element. -/
theorem atOne_sg (g : G) : atOne.hom (sg g) = if g = 1 then (1 : ℚ) else 0 := by
  change (Finsupp.single g (1 : ℚ)) 1 = _
  rw [Finsupp.single_apply]

/-- The monodromy of the trivial copairing is the identity. -/
theorem monodromy_sg (g g' : G) :
    (BPHopfObj.monodromy copair).hom (sg g ⊗ₜ[ℚ] sg g') = sg g ⊗ₜ[ℚ] sg g' := by
  change (sg g * algebraMap ℚ (MonoidAlgebra ℚ G) 1) ⊗ₜ[ℚ]
    (algebraMap ℚ (MonoidAlgebra ℚ G) 1 * sg g') = _
  rw [map_one, mul_one, one_mul]

/-- The antipode is an involution. -/
theorem antipode_twice (g : G) :
    (HopfObj.antipode (X := A)).hom ((HopfObj.antipode (X := A)).hom (sg g)) = sg g := by
  rw [antipode_sg, antipode_sg, inv_inv]

/-- The group algebra of a group of order two is a BP Hopf algebra with trivial ribbon morphism,
the coefficient of `1` as integral form and the sum of the elements as integral element. -/
def bp : BPHopfObj A where
  antipodeInv := HopfObj.antipode
  antipode_antipodeInv := hom_ext_single fun g => by
    change HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (sg g)) = sg g
    rw [antipode_single', antipode_single', inv_inv]
  antipodeInv_antipode := hom_ext_single fun g => by
    change HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (sg g)) = sg g
    rw [antipode_single', antipode_single', inv_inv]
  integral := atOne
  cointegral := total
  ribbon := Iso.refl A
  copairing := copair
  comul_integral := hom_ext_single fun g => by
    change (TensorProduct.rid ℚ (MonoidAlgebra ℚ G)) (LinearMap.lTensor (MonoidAlgebra ℚ G) atOne.hom
      (Coalgebra.comul (R := ℚ) (sg g))) = algebraMap ℚ (MonoidAlgebra ℚ G) (atOne.hom (sg g))
    rw [comul_single', LinearMap.lTensor_tmul, atOne_sg]
    by_cases h : g = 1
    · subst h
      simp
    · simp [h]
  cointegral_mul := hom_ext_single fun g => by
    change ((1 : ℚ) • ∑ a : G, sg a) * sg g =
      Coalgebra.counit (R := ℚ) (sg g) • ∑ a : G, sg a
    rw [counit_single', one_smul, Finset.sum_mul]
    simp only [single_mul']
    exact Equiv.sum_comp (Equiv.mulRight g) sg
  cointegral_integral := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change atOne.hom ((1 : ℚ) • ∑ a : G, sg a) = (1 : ℚ)
    rw [one_smul, map_sum]
    exact (Finset.sum_congr rfl fun a _ => atOne_sg a).trans (by simp)))
  cointegral_antipode := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change HopfAlgebra.antipode ℚ ((1 : ℚ) • ∑ a : G, sg a) = (1 : ℚ) • ∑ a : G, sg a
    rw [one_smul, map_sum]
    simp only [antipode_single', inv_eq_self]))
  antipode_integral := hom_ext_single fun g => by
    change atOne.hom (HopfAlgebra.antipode ℚ (sg g)) = atOne.hom (sg g)
    rw [antipode_single', inv_eq_self]
  ribbon_antipode := by simp
  ribbon_counit := by simp
  ribbon_mul := by simp
  copairing_eq := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change copair.hom (1 : ℚ) = TensorProduct.map LinearMap.id LinearMap.id
      (Coalgebra.comul (R := ℚ) (algebraMap ℚ (MonoidAlgebra ℚ G) 1))
    rw [copair_one, algebraMap_one', comul_single']
    rfl))
  copairing_comul := ModuleCat.hom_ext (LinearMap.ext_ring (by
    change algebraMap ℚ (MonoidAlgebra ℚ G) 1 ⊗ₜ[ℚ]
        Coalgebra.comul (R := ℚ) (algebraMap ℚ (MonoidAlgebra ℚ G) 1) =
      (algebraMap ℚ (MonoidAlgebra ℚ G) 1 * algebraMap ℚ (MonoidAlgebra ℚ G) 1) ⊗ₜ[ℚ]
        (algebraMap ℚ (MonoidAlgebra ℚ G) 1 ⊗ₜ[ℚ] algebraMap ℚ (MonoidAlgebra ℚ G) 1)
    rw [algebraMap_one', comul_single', single_mul', mul_one]))
  ribbonInv_comul := hom_ext_single fun g => by
    change Coalgebra.comul (R := ℚ) (sg g) =
      TensorProduct.map LinearMap.id LinearMap.id ((BPHopfObj.monodromy copair).hom
        ((β_ A A).inv.hom (Coalgebra.comul (R := ℚ) (sg g))))
    rw [comul_single']
    rw [TensorProduct.map_id]
    exact (monodromy_sg g g).symm
  braiding_eq := tensor_hom_ext_single fun g g' => by
    have h : (BPHopfObj.monodromy copair ≫ (β_ A A).inv ≫ BPHopfObj.monodromy copair).hom
        (sg g ⊗ₜ[ℚ] sg g') = sg g' ⊗ₜ[ℚ] sg g := by
      change (BPHopfObj.monodromy copair).hom ((β_ A A).inv.hom
        ((BPHopfObj.monodromy copair).hom (sg g ⊗ₜ[ℚ] sg g'))) = _
      rw [monodromy_sg]
      exact monodromy_sg g' g
    change TensorProduct.map (LinearMap.mul' ℚ (MonoidAlgebra ℚ G))
        (LinearMap.mul' ℚ (MonoidAlgebra ℚ G))
        ((α_ A A (A ⊗ A)).inv.hom ((A ◁ (α_ A A A).hom).hom
          (HopfAlgebra.antipode ℚ (algebraMap ℚ (MonoidAlgebra ℚ G) 1) ⊗ₜ[ℚ]
            ((BPHopfObj.monodromy copair ≫ (β_ A A).inv ≫ BPHopfObj.monodromy copair).hom
              ((algebraMap ℚ (MonoidAlgebra ℚ G) 1 * sg g) ⊗ₜ[ℚ]
                (sg g' * algebraMap ℚ (MonoidAlgebra ℚ G) 1)) ⊗ₜ[ℚ]
              HopfAlgebra.antipode ℚ (algebraMap ℚ (MonoidAlgebra ℚ G) 1))))) =
      sg g' ⊗ₜ[ℚ] sg g
    rw [algebraMap_one', single_mul', single_mul', one_mul, mul_one, h, antipode_single', inv_one]
    change (sg 1 * sg g') ⊗ₜ[ℚ] (sg g * sg 1) = _
    rw [single_mul', single_mul', one_mul, mul_one]

/-- The neutral element and the other one are different in the group algebra. -/
theorem sg_ne : sg (Multiplicative.ofAdd 1) ≠ sg 1 := fun e => by
  have h := congrArg (fun x : A => atOne.hom x) e
  rw [atOne_sg, atOne_sg, if_neg (by decide), if_pos rfl] at h
  exact absurd h (by norm_num)

/-- The integral form of the example takes the value `1` at the neutral element and `0` at the
other. -/
theorem bp_integral_values :
    bp.integral.hom (sg 1) = (1 : ℚ) ∧
      bp.integral.hom (sg (Multiplicative.ofAdd 1)) = (0 : ℚ) := by
  constructor
  · exact (atOne_sg 1).trans (if_pos rfl)
  · exact (atOne_sg _).trans (if_neg (by decide))

/-- The integral element of the example is the sum of both elements. -/
theorem bp_cointegral_value : bp.cointegral.hom (1 : ℚ) = ∑ g : G, sg g :=
  one_smul ℚ _

/-- The ribbon morphism fixes the copairing: here it is `1 ⊗ 1`. -/
theorem bp_copairing_value : bp.copairing.hom (1 : ℚ) = sg 1 ⊗ₜ[ℚ] sg 1 :=
  copair_one

/-- The normalisation of the integrals forces the integral form to be non-zero. -/
theorem integral_ne_zero (B : BPHopfObj (𝟙_ (ModuleCat.{0} ℚ))) : B.integral ≠ 0 := fun e => by
  have h := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ))
    B.cointegral_integral
  rw [e, Limits.comp_zero] at h
  exact absurd (show (0 : ℚ) = 1 from h) (by norm_num)

/-- The zero module carries no BP Hopf algebra. -/
theorem isEmpty_of_subsingleton (X : ModuleCat.{0} ℚ) [Subsingleton X] :
    IsEmpty (BPHopfObj X) :=
  ⟨fun B => by
    have h := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ))
      B.cointegral_integral
    change B.integral.hom (B.cointegral.hom (1 : ℚ)) = (1 : ℚ) at h
    rw [Subsingleton.elim (B.cointegral.hom (1 : ℚ)) 0, map_zero] at h
    exact absurd (show (0 : ℚ) = 1 from h) (by norm_num)⟩

/-- Applying the counit to either factor of a copairing gives the unit. -/
theorem copairing_counit {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (B : BPHopfObj X) :
    letI := B.hopf
    B.copairing ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X] ∧
      B.copairing ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X] := by
  letI := B.hopf
  constructor
  · rw [B.copairing_eq]
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, B.ribbon_counit,
      whisker_exchange_assoc, ComonObj.counit_comul_assoc]
    simp
  · rw [B.copairing_eq]
    simp only [tensorHom_def', Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, B.ribbon_counit,
      ← whisker_exchange_assoc, ComonObj.comul_counit_assoc]
    simp

end CategoryTheory.BPHopfSanity

end

namespace CategoryTheory.BPHopfObjTests

open MonoidalCategory EquivariantRel
open scoped MonObj ComonObj HopfObj

variable {G : Type} [Group G]

/-- Example: a group with a central element `z` of square one, the translation by `z` being the
ribbon morphism. -/
def groupBP (z : G) (hz : ∀ g : G, g * z = z * g) (h2 : z * z = 1) :
    BPHopfObj (conjugation G : EquivariantRel G) :=
  letI := groupHopf G
  { hopf := groupHopf G
    antipodeInv := groupInv
    antipode_antipodeInv := by ext (a : G) (b : G); simp [HopfObj.antipode, groupInv]
    antipodeInv_antipode := by ext (a : G) (b : G); simp [HopfObj.antipode, groupInv]
    integral := groupIntegral
    cointegral := groupWhole
    ribbon := translation z hz
    copairing := η[(conjugation G : EquivariantRel G)] ≫ (translation z hz).inv ≫
      Δ[(conjugation G : EquivariantRel G)] ≫
      ((translation z hz).hom ⊗ₘ (translation z hz).hom)
    comul_integral := by
      ext (a : G) (b : G)
      simp [groupDiag, groupIntegral, groupOne]
      aesop
    cointegral_mul := by
      ext (a : G) (b : G)
      simp [groupMul, groupWhole, groupTotal]
      exact ⟨b * a⁻¹, by group⟩
    cointegral_integral := by ext ⟨⟩ ⟨⟩; simp [groupWhole, groupIntegral]
    cointegral_antipode := by
      ext ⟨⟩ (a : G)
      simp [groupWhole, groupInv]
      exact ⟨a⁻¹, (inv_inv a).symm⟩
    antipode_integral := by ext (a : G) ⟨⟩; simp [groupInv, groupIntegral]
    ribbon_antipode := by
      ext (a : G) (b : G)
      simp [translation, groupInv]
      rw [(show z⁻¹ = z from inv_eq_of_mul_eq_one_left h2), hz a⁻¹]
    ribbon_counit := by ext (a : G) ⟨⟩; simp [translation, groupTotal]
    ribbon_mul := by ext ⟨(a : G), (b : G)⟩ (c : G); simp [translation, groupMul, mul_assoc]
    copairing_eq := rfl
    copairing_comul := by
      ext ⟨⟩ ⟨(a : G), (b : G), (c : G)⟩
      simp [translation, groupMul, groupDiag, groupOne, BPHopfObj.insertCopairing]
      aesop
    ribbonInv_comul := by
      ext (a : G) ⟨(b : G), (c : G)⟩
      simp [translation, groupMul, groupDiag, groupOne, BPHopfObj.monodromy,
        BPHopfObj.insertCopairing]
    braiding_eq := by
      ext ⟨(a : G), (b : G)⟩ ⟨(c : G), (d : G)⟩
      simp [translation, groupMul, groupDiag, groupOne, groupInv, BPHopfObj.monodromy,
        BPHopfObj.insertCopairing, BPHopfObj.braidingComposite, BPHopfObj.leftCoaction,
        BPHopfObj.rightCoaction]
      exact and_comm }

/-- The two elements of the group of order two. -/
def flip₂ : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

/-- Example: the group of order two has a BP Hopf algebra structure whose ribbon morphism is not
the identity and whose integral element is the whole group. -/
theorem exists_bpHopf :
    ∃ H : BPHopfObj (conjugation (Multiplicative (ZMod 2)) :
        EquivariantRel (Multiplicative (ZMod 2))),
      H.hopf = groupHopf _ ∧ H.cointegral = groupWhole ∧ H.integral = groupIntegral ∧
        H.ribbon.hom ≠ 𝟙 _ ∧
        ∀ a b : Multiplicative (ZMod 2),
          H.copairing.rel PUnit.unit (a, b) ↔ a = 1 ∧ b = 1 := by
  refine ⟨groupBP flip₂ (fun g => mul_comm g _) (by decide), rfl, rfl, rfl, fun h => ?_,
    fun a b => ?_⟩
  have e := congrArg
    (fun q : (conjugation (Multiplicative (ZMod 2)) : EquivariantRel (Multiplicative (ZMod 2))) ⟶
      conjugation (Multiplicative (ZMod 2)) =>
      q.rel (1 : Multiplicative (ZMod 2)) (flip₂ : Multiplicative (ZMod 2))) h
  · simp [groupBP, translation] at e
    exact absurd e (by decide)
  · simp [groupBP, translation, groupDiag, groupOne]
    revert a b
    decide

/-- The integral element is never the empty relation. -/
theorem cointegral_nonempty (H : BPHopfObj (conjugation G : EquivariantRel G)) :
    ∃ a : G, H.cointegral.rel PUnit.unit a := by
  have e := congrArg (fun q : 𝟙_ (EquivariantRel G) ⟶ 𝟙_ (EquivariantRel G) =>
    q.rel PUnit.unit PUnit.unit) H.cointegral_integral
  simp at e
  obtain ⟨a, ha, -⟩ := e
  exact ⟨a, ha⟩

/-- A translation of order three is no ribbon morphism: it does not commute with the antipode. -/
theorem not_ribbon_order_three
    (H : BPHopfObj (conjugation (Multiplicative (ZMod 3)) :
      EquivariantRel (Multiplicative (ZMod 3)))) (hH : H.hopf = groupHopf _) :
    H.ribbon.hom ≠ (translation (Multiplicative.ofAdd (1 : ZMod 3))
      (fun g => mul_comm g _)).hom := by
  intro hr
  have e := H.ribbon_antipode
  rw [hr] at e
  replace e : (translation (Multiplicative.ofAdd (1 : ZMod 3))
      (fun g => mul_comm g _)).hom ≫ (groupHopf (Multiplicative (ZMod 3))).antipode =
      (groupHopf (Multiplicative (ZMod 3))).antipode ≫ (translation
      (Multiplicative.ofAdd (1 : ZMod 3)) (fun g => mul_comm g _)).hom := hH ▸ e
  have e' := congrArg
    (fun q : (conjugation (Multiplicative (ZMod 3)) : EquivariantRel (Multiplicative (ZMod 3))) ⟶
      conjugation (Multiplicative (ZMod 3)) =>
      q.rel (1 : Multiplicative (ZMod 3))
        ((Multiplicative.ofAdd (1 : ZMod 3))⁻¹ : Multiplicative (ZMod 3))) e
  simp [translation, groupInv] at e'
  exact absurd e' (by decide)

/-- With the identity as ribbon morphism the copairing is `η ⊗ η` and its monodromy trivial. -/
theorem copairing_monodromy_of_ribbon {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {X : C} (B : BPHopfObj X) (hv : B.ribbon.hom = 𝟙 X) :
    letI := B.hopf
    B.copairing = η[X ⊗ X] ∧ BPHopfObj.monodromy B.copairing = 𝟙 (X ⊗ X) := by
  let := B.hopf
  have hv' : B.ribbon.inv = 𝟙 X := by
    have e := B.ribbon.hom_inv_id
    rwa [hv, Category.id_comp] at e
  have hw : B.copairing = η[X ⊗ X] := by
    rw [B.copairing_eq, hv, hv', id_tensorHom_id, Category.comp_id, Category.id_comp,
      BimonObj.one_comul]
  refine ⟨hw, ?_⟩
  rw [hw, MonObj.tensorObj.one_def]
  have h : BPHopfObj.insertCopairing ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) =
      ((ρ_ X).inv ≫ X ◁ η[X]) ⊗ₘ ((λ_ X).inv ≫ η[X] ▷ X) := by
    simp only [BPHopfObj.insertCopairing]
    monoidal
  rw [BPHopfObj.monodromy, h, tensorHom_comp_tensorHom]
  simp

/-- With the identity as ribbon morphism the comultiplication is unchanged by the inverse
braiding: the copairing is then `η ⊗ η`, so its monodromy is trivial. -/
theorem comul_braiding_inv {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (B : BPHopfObj X) (hv : B.ribbon.hom = 𝟙 X) :
    letI := B.hopf
    Δ[X] ≫ (β_ X X).inv = Δ[X] := by
  let := B.hopf
  have hv' : B.ribbon.inv = 𝟙 X := by
    have e := B.ribbon.hom_inv_id
    rwa [hv, Category.id_comp] at e
  have e := B.ribbonInv_comul
  rw [hv', (copairing_monodromy_of_ribbon B hv).2] at e
  simpa using e.symm

/-- With the identity as ribbon morphism the braiding of the algebra with itself is an involution.
-/
theorem braiding_sq {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (B : BPHopfObj X) (hv : B.ribbon.hom = 𝟙 X) :
    (β_ X X).hom ≫ (β_ X X).hom = 𝟙 (X ⊗ X) := by
  let := B.hopf
  obtain ⟨hw, hm⟩ := copairing_monodromy_of_ribbon B hv
  have e := HandleCalculus.BP.monodromy_braiding_monodromy B.antipode_antipodeInv
    B.antipodeInv_antipode B.ribbon_mul (HandleCalculus.BP.mul_ribbon' B) B.copairing_eq
    B.ribbonInv_comul
  rw [hm, hw, HandleCalculus.BP.mulLeft, HandleCalculus.BP.mulRight,
    HandleCalculus.BP.one_elemMul, HandleCalculus.BP.elemMul_one] at e
  simp only [Category.comp_id, Category.id_comp, Iso.inv_hom_id,
    HandleCalculus.BP.inr_elemMul_inl] at e
  nth_rw 1 [← e, Iso.inv_hom_id]

/-- **Axiom `(r9)` follows from the others**: for a Hopf algebra with invertible antipode, a ribbon
morphism and a copairing with `(r3)`–`(r8)`, the composite of `(r9)` is the braiding. -/
theorem braidingComposite_eq {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} [HopfObj X] (T : X ⟶ X) (hT : HopfObj.antipode ≫ T = 𝟙 X)
    (hT' : T ≫ HopfObj.antipode = 𝟙 X) (v : X ≅ X) (w : 𝟙_ C ⟶ X ⊗ X)
    (r3 : v.hom ≫ HopfObj.antipode = HopfObj.antipode ≫ v.hom) (r4 : v.hom ≫ ε[X] = ε[X])
    (r5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (r6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (r7 : w ≫ X ◁ Δ[X] = w ≫ BPHopfObj.insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
    (r8 : v.inv ≫ Δ[X] = Δ[X] ≫ (β_ X X).inv ≫ BPHopfObj.monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    BPHopfObj.braidingComposite HopfObj.antipode w = (β_ X X).hom :=
  HandleCalculus.BP.braidingComposite_eq_braiding hT hT' r3 r4 r5 r6 r7 r8

/-- **Axiom `(i5)` follows from the others**: the antipode fixes the integral form. -/
theorem antipode_integral_eq {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} [HopfObj X] (l : X ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ X) (v : X ≅ X) (w : 𝟙_ C ⟶ X ⊗ X)
    (i1 : Δ[X] ≫ X ◁ l ≫ (ρ_ X).hom = l ≫ η[X])
    (i2 : (λ_ X).inv ≫ L ▷ X ≫ μ[X] = ε[X] ≫ L) (i3 : L ≫ l = 𝟙 (𝟙_ C))
    (r3 : v.hom ≫ HopfObj.antipode = HopfObj.antipode ≫ v.hom) (r4 : v.hom ≫ ε[X] = ε[X])
    (r5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (r6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (r8 : v.inv ≫ Δ[X] = Δ[X] ≫ (β_ X X).inv ≫ BPHopfObj.monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    HopfObj.antipode ≫ l = l :=
  BPHopfObj.antipode_integral_of_axioms i1 i2 i3 r3 r4 r5 r6 r8

/-- **Axiom `(r4)` follows from `(r5)`, `(r6)` and `(r7)`**: the ribbon morphism preserves the
counit. -/
theorem ribbon_counit_eq {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} [HopfObj X] (v : X ≅ X) (w : 𝟙_ C ⟶ X ⊗ X) (r5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (r6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (r7 : w ≫ X ◁ Δ[X] = w ≫ BPHopfObj.insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) :
    v.hom ≫ ε[X] = ε[X] :=
  BPHopfObj.ribbon_counit_of_axioms r5 r6 r7

/-- **Axiom `(r6)` follows from `(r8)`**, which determines the copairing. -/
theorem copairing_eq_of_ribbonInv_comul {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {X : C} [HopfObj X] (v : X ≅ X) (w : 𝟙_ C ⟶ X ⊗ X)
    (r8 : v.inv ≫ Δ[X] = Δ[X] ≫ (β_ X X).inv ≫ BPHopfObj.monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom) :=
  BPHopfObj.copairing_eq_of_axioms r8

/-- Among equivariant relations, a BP Hopf algebra on the six-element group with trivial ribbon
morphism is cocommutative. -/
theorem comul_exchange_six
    (B : BPHopfObj (conjugation (Equiv.Perm (Fin 3)) : EquivariantRel (Equiv.Perm (Fin 3))))
    (hv : B.ribbon.hom = 𝟙 _) :
    letI := B.hopf
    Δ[(conjugation (Equiv.Perm (Fin 3)) : EquivariantRel (Equiv.Perm (Fin 3)))] ≫
        (β_ _ _).inv = Δ[(conjugation (Equiv.Perm (Fin 3)) : EquivariantRel (Equiv.Perm (Fin 3)))] :=
  comul_braiding_inv B hv

/-- On a group the integral form is supported at the neutral element. -/
theorem integral_support
    (H : BPHopfObj (conjugation (Multiplicative (ZMod 3)) :
      EquivariantRel (Multiplicative (ZMod 3)))) (hH : H.hopf = groupHopf _) :
    ∀ a : Multiplicative (ZMod 3), H.integral.rel a PUnit.unit → a = 1 := by
  intro a ha
  have e := H.comul_integral
  rw [hH] at e
  have e' := congrArg (fun q : (conjugation (Multiplicative (ZMod 3)) :
      EquivariantRel (Multiplicative (ZMod 3))) ⟶ conjugation (Multiplicative (ZMod 3)) =>
        q.rel a a) e
  simp [groupDiag, groupOne] at e'
  exact (e'.1 ⟨a.toAdd, a.toAdd, ⟨rfl, rfl⟩, rfl, ha⟩).2

/-- On a group the integral element is the whole group. -/
theorem cointegral_whole
    (H : BPHopfObj (conjugation (Multiplicative (ZMod 3)) :
      EquivariantRel (Multiplicative (ZMod 3)))) (hH : H.hopf = groupHopf _) :
    ∀ a : Multiplicative (ZMod 3), H.cointegral.rel PUnit.unit a := by
  intro a
  obtain ⟨l, hl⟩ := cointegral_nonempty H
  have e := H.cointegral_mul
  rw [hH] at e
  have e' := congrArg (fun q : (conjugation (Multiplicative (ZMod 3)) :
      EquivariantRel (Multiplicative (ZMod 3))) ⟶ conjugation (Multiplicative (ZMod 3)) =>
        q.rel (l⁻¹ * a : Multiplicative (ZMod 3)) a) e
  simp [groupMul, groupTotal] at e'
  exact e'.1 ⟨l.toAdd, (l⁻¹ * a).toAdd, ⟨hl, rfl⟩, (mul_inv_cancel_left l a).symm⟩

/-- The inversion of the group of order three is no ribbon morphism, as it is no module map. -/
theorem not_ribbon_inversion
    (H : BPHopfObj (conjugation (Multiplicative (ZMod 3)) :
      EquivariantRel (Multiplicative (ZMod 3)))) (hH : H.hopf = groupHopf _) :
    H.ribbon.hom ≠ groupInv := by
  intro hr
  have e := H.ribbon_mul
  rw [hH, hr] at e
  have e' := congrArg (fun q : (conjugation (Multiplicative (ZMod 3)) :
      EquivariantRel (Multiplicative (ZMod 3))) ⊗ conjugation (Multiplicative (ZMod 3)) ⟶
        conjugation (Multiplicative (ZMod 3)) =>
        q.rel ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd (1 : ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3))) e
  obtain ⟨(m : Multiplicative (ZMod 3)), hm, hm'⟩ := e'.mp
    ⟨((1 : Multiplicative (ZMod 3))⁻¹, Multiplicative.ofAdd (1 : ZMod 3)), ⟨rfl, rfl⟩,
      show Multiplicative.ofAdd (1 : ZMod 3) =
        (1 : Multiplicative (ZMod 3))⁻¹ * Multiplicative.ofAdd (1 : ZMod 3) by simp⟩
  change m = (1 : Multiplicative (ZMod 3)) * Multiplicative.ofAdd (1 : ZMod 3) at hm
  change Multiplicative.ofAdd (1 : ZMod 3) = m⁻¹ at hm'
  rw [hm] at hm'
  exact absurd hm' (by decide)

end CategoryTheory.BPHopfObjTests

namespace CategoryTheory.BPHopfBicharacter

open MonoidalCategory
open scoped TensorProduct MonObj ComonObj

/-- On the group algebra of order two the value of the copairing at a character squares to one: the
copairing is a bicharacter and the square of the character is the counit. -/
theorem copairing_character_sq
    (B : BPHopfObj (ModuleCat.of (ZMod 17) (MonoidAlgebra (ZMod 17) (Multiplicative (ZMod 2)))))
    (hB : B.hopf = moduleHopf (ZMod 17) (MonoidAlgebra (ZMod 17) (Multiplicative (ZMod 2))))
    (χ : MonoidAlgebra (ZMod 17) (Multiplicative (ZMod 2)) →ₐ[ZMod 17] ZMod 17) :
    (LinearMap.mul' (ZMod 17) (ZMod 17) ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap)
      (B.copairing.hom (1 : ZMod 17)) ^ 2 = 1 := by
  let A := MonoidAlgebra (ZMod 17) (Multiplicative (ZMod 2))
  let f : A ⊗[ZMod 17] A →ₗ[ZMod 17] ZMod 17 :=
    LinearMap.mul' (ZMod 17) (ZMod 17) ∘ₗ TensorProduct.map χ.toLinearMap χ.toLinearMap
  let F : A ⊗[ZMod 17] (A ⊗[ZMod 17] A) →ₗ[ZMod 17] ZMod 17 :=
    LinearMap.mul' (ZMod 17) (ZMod 17) ∘ₗ TensorProduct.map χ.toLinearMap f
  have hΔ : f ∘ₗ Coalgebra.comul = Coalgebra.counit (R := ZMod 17) (A := A) := by
    refine (MonoidAlgebra.basis (Multiplicative (ZMod 2)) (ZMod 17)).ext fun g => ?_
    simp [f, MonoidAlgebra.comul_single, ← map_mul, MonoidAlgebra.single_mul_single,
      (show g * g = 1 by revert g; decide), ← MonoidAlgebra.one_def]
    rw [MonoidAlgebra.single_mul_single, one_mul, show g * g = 1 by revert g; decide,
      ← MonoidAlgebra.one_def, map_one]
  have hu := (BPHopfSanity.copairing_counit B).2
  rw [hB] at hu
  have h7 := B.copairing_comul
  rw [hB] at h7
  replace hu := congrArg (fun q => q.hom (1 : ZMod 17)) hu
  replace h7 := congrArg (fun q => F (q.hom (1 : ZMod 17))) h7
  have hl : ∀ t : A ⊗[ZMod 17] A, F (LinearMap.lTensor A Coalgebra.comul t) =
      χ ((TensorProduct.rid (ZMod 17) A) (LinearMap.lTensor A Coalgebra.counit t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [F, ← LinearMap.comp_apply f, hΔ, mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hr : ∀ t : A ⊗[ZMod 17] A,
      F (LinearMap.rTensor (A ⊗[ZMod 17] A) (LinearMap.mul' (ZMod 17) A)
        ((BPHopfObj.insertCopairing B.copairing).hom t)) =
        f (B.copairing.hom (1 : ZMod 17)) * f t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
    | tmul a b =>
      change F (LinearMap.rTensor (A ⊗[ZMod 17] A) (LinearMap.mul' (ZMod 17) A)
        ((TensorProduct.assoc (ZMod 17) (A ⊗[ZMod 17] A) A A)
          ((TensorProduct.assoc (ZMod 17) A A A).symm (a ⊗ₜ B.copairing.hom (1 : ZMod 17)) ⊗ₜ b))) =
        _
      generalize B.copairing.hom (1 : ZMod 17) = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp [F, f]; ring
      | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul,
          hc, hd, add_mul]
  rw [sq]
  refine ((hr _).symm.trans (h7.symm.trans ((hl _).trans ((congrArg χ hu).trans ?_))))
  exact (congrArg χ (map_one (algebraMap (ZMod 17) A))).trans (map_one χ)

end CategoryTheory.BPHopfBicharacter

namespace CategoryTheory.BPHopfUnimodular

open MonoidalCategory
open scoped TensorProduct MonObj ComonObj

/-- The integrals absorb on both sides, `(i1')` and `(i2')`: this is what `(i4)` and `(i5)` add to
`(i1)` and `(i2)`. -/
theorem integrals_two_sided {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (B : BPHopfObj X) :
    letI := B.hopf
    Δ[X] ≫ B.integral ▷ X ≫ (λ_ X).hom = B.integral ≫ η[X] ∧
      (ρ_ X).inv ≫ X ◁ B.cointegral ≫ μ[X] = ε[X] ≫ B.cointegral :=
  ⟨B.comul_integral_left, B.mul_cointegral⟩

/-- In the group example the whole group absorbs on the right as well. -/
theorem groupBP_two_sided {G : Type} [Group G] (z : G) (hz : ∀ g : G, g * z = z * g)
    (h2 : z * z = 1) :
    letI := (BPHopfObjTests.groupBP z hz h2).hopf
    (ρ_ _).inv ≫ _ ◁ (BPHopfObjTests.groupBP z hz h2).cointegral ≫
        μ[(EquivariantRel.conjugation G : EquivariantRel G)] =
      ε[(EquivariantRel.conjugation G : EquivariantRel G)] ≫
        (BPHopfObjTests.groupBP z hz h2).cointegral :=
  (integrals_two_sided _).2

/-- Sweedler's four-dimensional algebra, whose left and right integrals differ, carries no BP Hopf
algebra structure. -/
theorem not_bpHopf_sweedler (B : BPHopfObj (ModuleCat.of ℚ (Hopf.Sweedler ℚ)))
    (hB : B.hopf = moduleHopf ℚ (Hopf.Sweedler ℚ)) : False := by
  have hl := B.cointegral_mul
  have hr := (integrals_two_sided B).2
  have hn := congrArg (fun q => q.hom (1 : ℚ)) B.cointegral_integral
  rw [hB] at hl hr
  obtain ⟨L, hL⟩ : ∃ L : Hopf.Sweedler ℚ, B.cointegral.hom (1 : ℚ) = L := ⟨_, rfl⟩
  have left : ∀ h : Hopf.Sweedler ℚ, L * h = Coalgebra.counit (R := ℚ) h • L := fun h => by
    have e := congrArg (fun q => q.hom h) hl
    change B.cointegral.hom (1 : ℚ) * h = B.cointegral.hom (Coalgebra.counit (R := ℚ) h) at e
    rw [← hL, e, ← map_smul]
    exact congrArg _ (mul_one _).symm
  have right : ∀ h : Hopf.Sweedler ℚ, h * L = Coalgebra.counit (R := ℚ) h • L := fun h => by
    have e := congrArg (fun q => q.hom h) hr
    change h * B.cointegral.hom (1 : ℚ) = B.cointegral.hom (Coalgebra.counit (R := ℚ) h) at e
    rw [← hL, e, ← map_smul]
    exact congrArg _ (mul_one _).symm
  have e₁ := left Hopf.Sweedler.g
  have e₂ := right Hopf.Sweedler.g
  have e₃ := left Hopf.Sweedler.x
  simp [Hopf.Sweedler.ext_iff] at e₁ e₂ e₃
  have hL0 : L = 0 := by
    ext <;> simp <;> linarith [e₁, e₂, e₃]
  change B.integral.hom (B.cointegral.hom (1 : ℚ)) = (1 : ℚ) at hn
  rw [hL, hL0, map_zero] at hn
  exact absurd (show (0 : ℚ) = 1 from hn) (by norm_num)

/-- The restricted enveloping algebra of the nonabelian Lie algebra of dimension two over the
field with two elements, with its element `p` absorbing from one side only, is no BP Hopf
algebra, though all axioms but `(i4)` can be met. -/
theorem not_bpHopf_nonUnimodular :
    ¬ ∃ B : BPHopfObj (ModuleCat.of BPHopfNonUnimodular.k BPHopfNonUnimodular.U),
      B.hopf = BPHopfNonUnimodular.hopf ∧ B.cointegral = BPHopfNonUnimodular.cointegral := by
  rintro ⟨B, hB, hc⟩
  have h := (integrals_two_sided B).2
  rw [hc, hB] at h
  exact BPHopfNonUnimodular.mul_cointegral_ne h

/-- A BP Hopf algebra in a category whose braiding is not symmetric: the pairs of elements of
the symmetric group on three letters, among relations between crossed sets.  It tells the
crossings of (r8) and (r9) from their inverses. -/
theorem exists_bpHopf_crossed :
    ∃ H : BPHopfObj (CrossedSetRel.pairs (Equiv.Perm (Fin 3))),
      H.hopf = CrossedSetRel.pairHopf ∧ H.ribbon = CrossedSetRel.pairRibbon ∧
        H.copairing = CrossedSetRel.pairCopairing :=
  ⟨CrossedSetRel.pairBP _, rfl, rfl, rfl⟩

end CategoryTheory.BPHopfUnimodular

import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Chiral.EdgeAndCondensation
import Canon.Lemmas.ComplementaryLemmas.BulkEdge.Anyons
import Canon.Lemmas.ComplementaryLemmas.BulkEdge.Boson
import Canon.Lemmas.Checks.TensorCat.LagrangianLocalModules
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Restrict
import Canon.Lemmas.ModularExtension.Sixteen.ProductLaws
import Canon.Lemmas.TensorCat.LocalModule.BosonFusion
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Canon.Lemmas.TensorCat.PointedRibbonCategory
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.UnitLocalModules
import Canon.Lemmas.TensorCat.VecG.Colimits
import Canon.TensorCat.CompletelyAnisotropic.Sanity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Complex Matrix HoneycombLattice Filter Topology CategoryTheory MonoidalCategory
open scoped Kronecker

noncomputable section

namespace ChiralSanity

open CFT

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The edge theory with the orientation reversed (left and right movers exchanged). -/
def swapRep (E : VirasoroPairRep H) : VirasoroPairRep H where
  ρ := E.ρ.comp (LieEquiv.prodComm ℂ VirasoroAlgebra VirasoroAlgebra).toLieHom
  c := E.cbar
  cbar := E.c
  exists_ne_zero := E.exists_ne_zero
  central_left := E.central_right
  central_right := E.central_left

/-- The trivial edge theory on `ℂ`, `ρ = 0` (`L_n = L̄_n = 0`), `c = c̄ = 0`. -/
def trivialRep : VirasoroPairRep ℂ where
  ρ := 0
  c := 0
  cbar := 0
  exists_ne_zero := ⟨1, one_ne_zero⟩
  central_left := by simp
  central_right := by simp

lemma smul_one_injective {c c' : ℂ} (hv : ∃ v : H, v ≠ 0)
    (h : c • (1 : Module.End ℂ H) = c' • 1) : c = c' := by
  obtain ⟨v, hv⟩ := hv
  have e := congrArg (fun f : Module.End ℂ H => f v) h
  simp only [LinearMap.smul_apply, Module.End.one_apply] at e
  exact smul_left_injective ℂ hv e

/-- Characterisation: `c₋` is determined by the Virasoro action. Catches a carrier on which the
central charges float free of the operators (the zero state space, or no central clause).
Catalogue: qt-def-chiral-central-charge. -/
theorem chiralCentralCharge_eq_of_eq (E E' : VirasoroPairRep H) (hρ : E.ρ = E'.ρ) :
    E.chiralCentralCharge = E'.chiralCentralCharge := by
  have h1 : E.c • (1 : Module.End ℂ H) = E'.c • 1 := by
    rw [← E.central_left, ← E'.central_left, hρ]
  have h2 : E.cbar • (1 : Module.End ℂ H) = E'.cbar • 1 := by
    rw [← E.central_right, ← E'.central_right, hρ]
  rw [VirasoroPairRep.chiralCentralCharge, VirasoroPairRep.chiralCentralCharge,
    smul_one_injective E.exists_ne_zero h1, smul_one_injective E.exists_ne_zero h2]

/-- Values. An edge with `c = 1/2` and `c̄ = 0`, as that of one real fermion, has `c₋ = 1/2`, and
one with `c = 0` and `c̄ = 1/2` has `c₋ = -1/2`. Catches the sign `c̄ - c`.
Catalogue: qt-def-chiral-central-charge. -/
theorem chiralCentralCharge_majorana (E : VirasoroPairRep H) :
    (E.c = 1 / 2 → E.cbar = 0 → E.chiralCentralCharge = 1 / 2) ∧
      (E.c = 0 → E.cbar = 1 / 2 → E.chiralCentralCharge = -1 / 2) := by
  refine ⟨fun hc hcb => ?_, fun hc hcb => ?_⟩ <;>
    rw [VirasoroPairRep.chiralCentralCharge, hc, hcb] <;> ring

/-- Characterisation: reversing the orientation of the edge negates `c₋`. Catches `c + c̄`.
Catalogue: qt-def-chiral-central-charge. -/
theorem chiralCentralCharge_swapRep (E : VirasoroPairRep H) :
    (swapRep E).chiralCentralCharge = -E.chiralCentralCharge := by
  show E.cbar - E.c = -(E.c - E.cbar)
  ring

lemma end_comm (f g : Module.End ℂ ℂ) : f * g = g * f := by
  have key : ∀ (k : Module.End ℂ ℂ) (x : ℂ), k x = x * k 1 := fun k x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  apply LinearMap.ext_ring
  show f (g 1) = g (f 1)
  rw [key f, key g (f 1), mul_comm]

lemma vir_mk_eq_zero {x : FreeLieAlgebra ℂ (Option ℤ)} (hx : x ∈ VirasoroAlgebra.relations) :
    VirasoroAlgebra.mk x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero' (N := LieSubmodule.lieSpan ℂ _ _)).mpr
    (LieSubmodule.subset_lieSpan hx)

lemma vir_lie_L_one_L_neg_one :
    ⁅VirasoroAlgebra.L 1, VirasoroAlgebra.L (-1)⁆ = (2 : ℂ) • VirasoroAlgebra.L 0 := by
  have h := vir_mk_eq_zero (Set.mem_union_left _ (Set.mem_range_self ((1 : ℤ), (-1 : ℤ))))
  simp only [map_sub, LieHom.map_lie, sub_sub, sub_eq_zero] at h
  norm_num at h
  simpa [VirasoroAlgebra.L, VirasoroAlgebra.C] using h

lemma vir_lie_L_two_L_neg_two : ⁅VirasoroAlgebra.L 2, VirasoroAlgebra.L (-2)⁆ =
    (4 : ℂ) • VirasoroAlgebra.L 0 + (1 / 2 : ℂ) • VirasoroAlgebra.C := by
  have h := vir_mk_eq_zero (Set.mem_union_left _ (Set.mem_range_self ((2 : ℤ), (-2 : ℤ))))
  simp only [map_sub, LieHom.map_lie, sub_sub, sub_eq_zero] at h
  norm_num at h
  simpa [VirasoroAlgebra.L, VirasoroAlgebra.C] using h

/-- On a one-dimensional space, a Virasoro action through `f` has `f C = 0`. -/
lemma map_C_eq_zero (f : VirasoroAlgebra →ₗ[ℂ] Module.End ℂ ℂ)
    (hf : ∀ x y : VirasoroAlgebra, f ⁅x, y⁆ = 0) : f VirasoroAlgebra.C = 0 := by
  have h1 := hf (VirasoroAlgebra.L 1) (VirasoroAlgebra.L (-1))
  have h2 := hf (VirasoroAlgebra.L 2) (VirasoroAlgebra.L (-2))
  rw [vir_lie_L_one_L_neg_one, map_smul] at h1
  rw [vir_lie_L_two_L_neg_two, map_add, map_smul, map_smul,
    (smul_eq_zero.mp h1).resolve_left two_ne_zero, smul_zero, zero_add] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Degenerate case: every edge theory on a one-dimensional state space has `c₋ = 0` (commutators
vanish there, forcing `L₀ = 0` and then `c = c̄ = 0`). Catches a Virasoro action without its
central clause, under which any `c` is allowed.
Catalogue: qt-def-chiral-central-charge. -/
theorem chiralCentralCharge_one_dim (E : VirasoroPairRep ℂ) : E.chiralCentralCharge = 0 := by
  have hlie : ∀ x y, E.ρ ⁅x, y⁆ = 0 := fun x y => by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, end_comm, sub_self]
  have hz : ∀ c : ℂ, c • (1 : Module.End ℂ ℂ) = 0 → c = 0 := fun c h =>
    (smul_eq_zero.mp h).resolve_right one_ne_zero
  have hl := map_C_eq_zero (E.ρ.toLinearMap.comp (LinearMap.inl ℂ _ _)) fun x y => by
    simpa using hlie (x, 0) (y, 0)
  have hr := map_C_eq_zero (E.ρ.toLinearMap.comp (LinearMap.inr ℂ _ _)) fun x y => by
    simpa using hlie (0, x) (0, y)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LieHom.coe_toLinearMap, E.central_left, E.central_right] at hl hr
  rw [VirasoroPairRep.chiralCentralCharge, hz _ hl, hz _ hr, sub_zero]

section BulkEdge

open RibbonCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [RibbonCategory C] [Preadditive C] [Linear ℂ C] [IsAbsolutelySimple ℂ (𝟙_ C)]
  {E : VirasoroPairRep H}

/-- Catches the opposite orientation `θ = e^{-2πih}`.
Catalogue: qt-con-bulk-boundary-correspondence-anyons-via-edge-cft-moore-seibe. -/
theorem twistScalar_of_weight_sixteenth (B : BulkEdgeCorrespondence C E) (a : SimpleClass C)
    (ha : B.weight a = 1 / 16) : twistScalar a.1.out = exp (Real.pi * I / 8) := by
  rw [B.twist_eq a, ha]
  congr 1
  push_cast
  ring

/-- Characterisation: an anyon whose edge field has integer weight (a local field) has trivial
twist. Catches the exchange phase `e^{πih}` in place of the spin `e^{2πih}`.
Catalogue: qt-con-bulk-boundary-correspondence-anyons-via-edge-cft-moore-seibe. -/
theorem twistScalar_of_weight_int (B : BulkEdgeCorrespondence C E) (a : SimpleClass C) (k : ℤ)
    (ha : B.weight a = k) : twistScalar a.1.out = 1 := by
  rw [B.twist_eq a, ha, show (2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * I)
    by push_cast; ring]
  exact exp_int_mul_two_pi_mul_I k

open Classical in
/-- Characterisation (braiding = monodromy): if `Hom(c, a ⊗ b) ≠ 0`, some mode of `φ_a` has a
nonzero `c`-component on the sector `b`, and the monodromy `e^{2πi(h_c - h_a - h_b)}` of that
channel is `θ_c / (θ_a θ_b)`, the double braiding `R^{ab}_c R^{ba}_c`. Catches a correspondence
without the fusion clause, under which a fusion channel of `C` need not occur on the edge.
Catalogue: qt-con-bulk-boundary-correspondence-anyons-via-edge-cft-moore-seibe. -/
theorem monodromy_of_hom_ne_zero (B : BulkEdgeCorrespondence C E) (a b c : SimpleClass C)
    (hf : ∃ f : c.1.out ⟶ a.1.out ⊗ b.1.out, f ≠ 0) :
    (∃ s : ℝ, ∃ v ∈ B.sector b,
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap B.sector) B.isInternal_sector).symm
          (B.field a s v) c ≠ 0) ∧
      exp (2 * Real.pi * I * (B.weight c - B.weight a - B.weight b)) =
        twistScalar c.1.out / (twistScalar a.1.out * twistScalar b.1.out) := by
  refine ⟨(B.fusion_iff a b c).2 hf, ?_⟩
  rw [B.twist_eq, B.twist_eq, B.twist_eq, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  ring

/-- Property. The anyons determine the chiral central charge of the edge modulo `8`: it is `t`
modulo `8` if `∑ d_a² θ_a = 𝒟 e^{2πi t / 8}`, with the positive root `𝒟` of `∑ d_a²`. -/
theorem exists_chiralCentralCharge_eq_of_gaussSum (B : BulkEdgeCorrespondence C E) {D : ℝ} {t : ℂ}
    (hD : 0 < D) (hD2 : (D : ℂ) ^ 2 = globalDim C)
    (ht : gaussSum C = D * exp (2 * Real.pi * I * t / 8)) :
    ∃ k : ℤ, E.chiralCentralCharge = t + 8 * k := by
  obtain ⟨D', hD', hD2', h⟩ := B.gaussSum_eq
  have hDD : D' = D := by
    have h2 : D' ^ 2 = D ^ 2 := by exact_mod_cast hD2'.trans hD2.symm
    exact (pow_left_inj₀ hD'.le hD.le two_ne_zero).1 h2
  rw [h, hDD, mul_right_inj' (by exact_mod_cast hD.ne'), exp_eq_exp_iff_exists_int] at ht
  obtain ⟨k, hk⟩ := ht
  refine ⟨k, ?_⟩
  have h0 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine mul_left_cancel₀ h0 ?_
  linear_combination 8 * hk

/-- Property. Two edges of one phase have chiral central charges that differ by a multiple of
`8`. -/
theorem exists_chiralCentralCharge_eq_add {H' : Type*} [AddCommGroup H'] [Module ℂ H']
    {E' : VirasoroPairRep H'} (B : BulkEdgeCorrespondence C E) (B' : BulkEdgeCorrespondence C E') :
    ∃ k : ℤ, E.chiralCentralCharge = E'.chiralCentralCharge + 8 * k := by
  obtain ⟨D, hD, hD2, h⟩ := B'.gaussSum_eq
  exact exists_chiralCentralCharge_eq_of_gaussSum B hD hD2 h

end BulkEdge

section Pointed

open TensorCat

attribute [local instance] Pointed.ribbonCategory

/-- Value. In the phase with the vacuum and three fermions `∑ d_a² θ_a = 1 - 3 = -2`, so its edge
has the chiral central charge `4` modulo `8`; in particular not `0`. -/
theorem exists_chiralCentralCharge_threeFermions {E : VirasoroPairRep H}
    (B : BulkEdgeCorrespondence (Pointed (Pointed.threeFermionBicharacter ℂ)) E) :
    ∃ k : ℤ, E.chiralCentralCharge = 4 + 8 * k := by
  refine exists_chiralCentralCharge_eq_of_gaussSum B two_pos ?_ ?_
  · rw [Pointed.globalDim_eq_card, Fintype.card_prod, ZMod.card]
    norm_num
  · rw [RibbonCategory.gaussSum, finsum_eq_sum_of_fintype, Pointed.sum_label,
      show (2 * Real.pi * I * 4 / 8 : ℂ) = Real.pi * I by ring, exp_pi_mul_I]
    simp only [Pointed.qdim_eq_one, Pointed.twistScalar_eq, Pointed.deg_out_label, one_pow,
      one_mul]
    rw [Pointed.sum_zmod_two_prod]
    norm_num [Pointed.threeFermionBicharacter, Bicharacter.ofSign, Pointed.threeFermionSign]

/-- Value. The phase whose only anyon is the vacuum has an edge with a chiral central charge that is
a multiple of `8`. So a chiral boson, of the central charge `1`, is no edge of it. -/
theorem exists_chiralCentralCharge_vacuum {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : VirasoroPairRep V} {b : Bicharacter (ZMod 1) ℂ}
    (B : BulkEdgeCorrespondence (Pointed b) E) : ∃ k : ℤ, E.chiralCentralCharge = 8 * k := by
  have hb (x : ZMod 1) : b.toFun x x = 1 := by
    rw [Subsingleton.elim x 0, Pointed.Bicharacter.zero_left]
  have h := exists_chiralCentralCharge_eq_of_gaussSum B (t := 0) one_pos ?_ ?_
  · simpa using h
  · rw [Pointed.globalDim_eq_card, ZMod.card]
    norm_num
  · rw [RibbonCategory.gaussSum, finsum_eq_sum_of_fintype, Pointed.sum_label,
      Fintype.sum_unique]
    simp [Pointed.qdim_eq_one, Pointed.twistScalar_eq, Pointed.deg_out_label, hb]

end Pointed

/-- The single object of `Vec` (the line `ℂ`), morphisms the scalars. -/
structure PtVec : Type where
  /-- The object. -/
  mk ::

instance : Subsingleton PtVec := ⟨fun ⟨⟩ ⟨⟩ => rfl⟩

/-- The product of scalars. -/
def cmul (a b : ℂ) : ℂ := a * b

/-- `Vec` as a category, composition the product of scalars. -/
instance : Category PtVec where
  Hom _ _ := ℂ
  id _ := (1 : ℂ)
  comp f g := cmul f g
  id_comp f := @one_mul ℂ _ f
  comp_id f := @mul_one ℂ _ f
  assoc f g h := @mul_assoc ℂ _ f g h

/-- The scalar of a morphism of `Vec`. -/
def sc {X Y : PtVec} (f : X ⟶ Y) : ℂ := f

/-- The morphism of scalar `1`. -/
def one (X Y : PtVec) : X ⟶ Y := (1 : ℂ)

theorem sc_ext {X Y : PtVec} {f g : X ⟶ Y} (h : sc f = sc g) : f = g := h

@[simp] theorem sc_id (X : PtVec) : sc (𝟙 X) = 1 := rfl
@[simp] theorem sc_one (X Y : PtVec) : sc (one X Y) = 1 := rfl
@[simp] theorem sc_comp {X Y Z : PtVec} (f : X ⟶ Y) (g : Y ⟶ Z) : sc (f ≫ g) = sc f * sc g := rfl

instance : Preadditive PtVec where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℂ)
  add_comp _ _ _ f f' g := add_mul (R := ℂ) f f' g
  comp_add _ _ _ f g g' := mul_add (R := ℂ) f g g'

instance : Linear ℂ PtVec where
  homModule _ _ := inferInstanceAs (Module ℂ ℂ)
  smul_comp _ _ _ c f g := @mul_assoc ℂ _ c f g
  comp_smul _ _ _ f c g := @mul_left_comm ℂ _ f c g

@[simp] theorem sc_zero (X Y : PtVec) : sc (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem sc_smul {X Y : PtVec} (c : ℂ) (f : X ⟶ Y) : sc (c • f) = c * sc f := rfl

/-- The isomorphism of scalar `1`. -/
def oneIso (X Y : PtVec) : X ≅ Y := ⟨one X Y, one Y X, mul_one (1 : ℂ), mul_one (1 : ℂ)⟩

@[simp] theorem sc_oneIso_hom (X Y : PtVec) : sc (oneIso X Y).hom = 1 := rfl

instance : MonoidalCategoryStruct PtVec where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := cmul f g
  tensorUnit := ⟨⟩
  associator _ _ _ := oneIso _ _
  leftUnitor _ := oneIso _ _
  rightUnitor _ := oneIso _ _

@[simp] theorem sc_whiskerLeft (X : PtVec) {Y Z : PtVec} (f : Y ⟶ Z) : sc (X ◁ f) = sc f := rfl
@[simp] theorem sc_whiskerRight {X Y : PtVec} (f : X ⟶ Y) (Z : PtVec) : sc (f ▷ Z) = sc f := rfl
@[simp] theorem sc_tensorHom {X₁ Y₁ X₂ Y₂ : PtVec} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    sc (f ⊗ₘ g) = sc f * sc g := rfl
@[simp] theorem sc_associator_hom (X Y Z : PtVec) : sc (α_ X Y Z).hom = 1 := rfl
@[simp] theorem sc_associator_inv (X Y Z : PtVec) : sc (α_ X Y Z).inv = 1 := rfl
@[simp] theorem sc_leftUnitor_hom (X : PtVec) : sc (λ_ X).hom = 1 := rfl
@[simp] theorem sc_leftUnitor_inv (X : PtVec) : sc (λ_ X).inv = 1 := rfl
@[simp] theorem sc_rightUnitor_hom (X : PtVec) : sc (ρ_ X).hom = 1 := rfl
@[simp] theorem sc_rightUnitor_inv (X : PtVec) : sc (ρ_ X).inv = 1 := rfl

instance : MonoidalCategory PtVec where
  tensorHom_def _ _ := sc_ext (by simp)
  id_tensorHom_id _ _ := sc_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := sc_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := sc_ext (by simp)
  id_whiskerRight _ _ := sc_ext (by simp)
  associator_naturality _ _ _ := sc_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := sc_ext (by simp)
  rightUnitor_naturality _ := sc_ext (by simp)
  pentagon _ _ _ _ := sc_ext (by simp)
  triangle _ _ := sc_ext (by simp)

instance : BraidedCategory PtVec where
  braiding _ _ := oneIso _ _
  braiding_naturality_right _ _ _ f := sc_ext (show sc f * 1 = 1 * sc f by ring)
  braiding_naturality_left f _ := sc_ext (show sc f * 1 = 1 * sc f by ring)
  hexagon_forward _ _ _ := sc_ext (by simp)
  hexagon_reverse _ _ _ := sc_ext (by simp)

@[simp] theorem sc_braiding_hom (X Y : PtVec) : sc (β_ X Y).hom = 1 := rfl

/-- The exact pairing of `Vec`, unit and counit of scalar `1`. -/
@[instance_reducible] def ptPair (X Y : PtVec) : ExactPairing X Y where
  coevaluation' := one _ _
  evaluation' := one _ _
  coevaluation_evaluation' := sc_ext (by simp)
  evaluation_coevaluation' := sc_ext (by simp)

instance : RightRigidCategory PtVec where
  rightDual X := { rightDual := ⟨⟩, exact := ptPair X ⟨⟩ }

/-- `Vec` with the trivial twist is a ribbon category. -/
instance : RibbonCategory PtVec where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := sc_ext (by simp)
  twist_rightDual X := by simp [rightAdjointMate_id]

instance : IsAbsolutelySimple ℂ (𝟙_ PtVec) where
  mono_isIso_iff_nonzero f _ := by
    constructor
    · intro _ h0
      have h1 : sc f * sc (inv f) = 1 := congrArg sc (IsIso.hom_inv_id f)
      rw [show sc f = 0 from congrArg sc h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro h0
      have hv : sc f ≠ 0 := fun h => h0 (sc_ext h)
      exact ⟨⟨((sc f)⁻¹ : ℂ), mul_inv_cancel₀ hv, inv_mul_cancel₀ hv⟩⟩
  surjective_algebraMap f :=
    ⟨sc f, sc_ext (by rw [Algebra.algebraMap_eq_smul_one, sc_smul, End.one_def, sc_id, mul_one])⟩

instance : Subsingleton (SimpleClass PtVec) :=
  ⟨fun a b => Subtype.ext (by
    rw [← Quotient.out_eq a.1, ← Quotient.out_eq b.1, Subsingleton.elim a.1.out b.1.out])⟩

theorem twistScalar_ptVec (X : PtVec) : RibbonCategory.twistScalar X = 1 := by
  have h := congrArg sc (Classical.epsilon_spec
    (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X)
    ⟨1, sc_ext (show (1 : ℂ) = 1 * 1 by ring)⟩)
  simp only [sc_smul, sc_id, mul_one] at h
  exact h.symm

/-- The quantum dimension of the object of `Vec` is `1`. -/
theorem qdim_ptVec (X : PtVec) : RibbonCategory.qdim ℂ X = 1 := by
  have h := congrArg sc (Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ)
    (X := 𝟙_ PtVec) (RibbonCategory.dim X)))
  have hη : ∀ Y : PtVec, sc (η_ Y Yᘁ) = 1 := fun _ => rfl
  have hε : ∀ Y : PtVec, sc (ε_ Y Yᘁ) = 1 := fun _ => rfl
  have hθ : sc (BalancedCategory.twist X).hom = 1 := rfl
  rw [Algebra.algebraMap_eq_smul_one, sc_smul, End.one_def, sc_id, mul_one] at h
  refine h.trans ?_
  simp [RibbonCategory.dim, RibbonCategory.canonicalPivotal, hη, hε, hθ]

/-- The single sector `ℂ` of the trivial anyon theory spans the edge space. -/
lemma isInternal_top_ptVec [DecidableEq (SimpleClass PtVec)] :
    DirectSum.IsInternal fun _ : SimpleClass PtVec => (⊤ : Submodule ℂ ℂ) := by
  have : Nonempty (SimpleClass PtVec) := ⟨SimpleClass.unit⟩
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_subsingleton _, iSup_const⟩

/-- The vector `1` has a nonzero component on the single sector. -/
lemma component_ne_zero_ptVec [DecidableEq (SimpleClass PtVec)]
    (e : ℂ ≃ₗ[ℂ] DirectSum (SimpleClass PtVec) fun _ => (⊤ : Submodule ℂ ℂ))
    (c : SimpleClass PtVec) : e 1 c ≠ 0 := fun h0 => by
  have hz : e 1 = 0 := DFinsupp.ext fun i => by rw [Subsingleton.elim i c]; exact h0
  exact one_ne_zero (e.injective (hz.trans (map_zero e).symm))

/-- Degenerate case: the trivial anyon theory `Vec` (one anyon, `θ = 1`) on the trivial edge, its
anyon carried by the identity field of weight `0` (the mode `s = 0` alone) on the single sector
`H = ℂ`, which fuses as `1 ⊗ 1 = 1`. The vector `1` is the vacuum. Catches a correspondence whose
laws exclude the vacuum sector.
Catalogue: qt-con-bulk-boundary-correspondence-anyons-via-edge-cft-moore-seibe. -/
def trivialBulkEdge : BulkEdgeCorrespondence PtVec trivialRep where
  field _ s := if s = 0 then 1 else 0
  weight _ := 0
  sector _ := ⊤
  vacuum := 1
  isInternal_sector := @isInternal_top_ptVec fun a b => Classical.propDecidable (a = b)
  apply_mem_sector _ _ _ _ := Submodule.mem_top
  iSup_eigenspace_energy := eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0
    (Module.End.mem_eigenspace_iff.2 (by simp [trivialRep]))
  vacuum_ne_zero := one_ne_zero
  vacuum_mem_sector := Submodule.mem_top
  apply_vacuum _ _ := ⟨rfl, rfl⟩
  eigenvalue_sector _ v _ hv μ h := ⟨0, by
    have h0 : μ • v = 0 := h.symm
    rw [(smul_eq_zero.mp h0).resolve_right hv]
    simp⟩
  fusion_iff a b c := iff_of_true
    ⟨0, 1, Submodule.mem_top, by rw [if_pos rfl]; exact @component_ne_zero_ptVec _ _ c⟩
    ⟨one _ _, fun h => one_ne_zero (congrArg sc h)⟩
  field_ne_zero _ h := by
    have h0 := congrFun h 0
    simp at h0
  field_injective _ _ _ := Subsingleton.elim _ _
  isPrimary _ m s := by
    show (0 : Module.End ℂ ℂ) * _ - _ * 0 = _
    rw [zero_mul, mul_zero, sub_zero]
    split_ifs with h
    · rw [h]; simp
    · rw [smul_zero]
  holomorphic _ _ _ := Commute.zero_left _
  twist_eq _ := by rw [twistScalar_ptVec]; simp
  gaussSum_eq := by
    have : Unique (SimpleClass PtVec) := uniqueOfSubsingleton SimpleClass.unit
    refine ⟨1, one_pos, ?_, ?_⟩
    · rw [RibbonCategory.globalDim, finsum_unique, qdim_ptVec, ofReal_one]
    · rw [RibbonCategory.gaussSum, finsum_unique, qdim_ptVec, twistScalar_ptVec]
      simp [VirasoroPairRep.chiralCentralCharge, trivialRep]

/-- Non-instance: over the trivial anyon theory (`θ = 1`) every edge field has integer weight, so
no correspondence gives its anyon a field of weight `1/2` (the fermion `ψ`) or `1/16` (the vortex
`σ`). Catches a correspondence whose twist clause does not constrain the weights.
Catalogue: qt-con-bulk-boundary-correspondence-anyons-via-edge-cft-moore-seibe. -/
theorem exists_int_weight_ptVec (B : BulkEdgeCorrespondence PtVec trivialRep)
    (a : SimpleClass PtVec) : ∃ k : ℤ, B.weight a = k := by
  have h := B.twist_eq a
  rw [twistScalar_ptVec, eq_comm, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h3 : ((B.weight a : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hk, mul_comm]
  exact_mod_cast h3

section FourAnyons

open ComplementaryLemmas.BulkEdge

/-- The states of a chiral boson with half-integral momenta, as the space of states of an
edge with the central charges `1` and `0`. -/
def bosonRep : VirasoroPairRep States where
  ρ := virasoro.comp (LieHom.fst ℂ VirasoroAlgebra VirasoroAlgebra)
  c := 1
  cbar := 0
  exists_ne_zero := ⟨Finsupp.single 0 1, by simp⟩
  central_left := virasoro_C.trans (one_smul ℂ _).symm
  central_right := (map_zero virasoro).trans (zero_smul ℂ _).symm

open Classical in
/-- Real example: the phase with `ν = 2`. Its anyons are `1`, `a`, `ε` and `ā`, where `a ⊗ a = ε` is
a fermion, and its edge is a chiral boson with half-integral momenta. The fields of the anyons are
vertex operators of the weights `0`, `1 / 8`, `1 / 2` and `1 / 8`, and the chiral central charge is
`1`. -/
def fourAnyonsEdge : BulkEdgeCorrespondence Anyons bosonRep where
  field a := vertex (labelEquiv.symm a).valMinAbs
  weight a := ((labelEquiv.symm a).valMinAbs : ℝ) ^ 2 / 8
  sector a := sector (labelEquiv.symm a)
  vacuum := Finsupp.single 0 1
  isInternal_sector := isInternal_sector labelEquiv.symm
  apply_mem_sector b x v hv := virasoro_mem_sector _ hv
  eigenvalue_sector b v hv h0 μ h := exists_int_of_apply_eq hv h0 h
  iSup_eigenspace_energy := iSup_eigenspace_eq_top
  vacuum_ne_zero := by simp
  vacuum_mem_sector := by
    rw [labelEquiv_symm_unit, ← Int.cast_zero]
    exact single_mem_sector 0 1
  apply_vacuum n hn := ⟨virasoro_vacuum hn, LinearMap.congr_fun (map_zero virasoro) _⟩
  field_ne_zero a := vertex_ne_zero _
  field_injective := vertex_injective.comp (ZMod.injective_valMinAbs.comp labelEquiv.symm.injective)
  isPrimary a m s := isPrimary_vertex _ m s
  holomorphic a m s := (map_zero virasoro).symm ▸ Commute.zero_left _
  fusion_iff a b c := (exists_component_ne_zero_iff labelEquiv.symm _ a b c).trans
    (exists_hom_ne_zero_iff a b c).symm
  twist_eq := twistScalar_eq
  gaussSum_eq := ⟨2, two_pos, by rw [globalDim_eq]; norm_num, by
    rw [gaussSum_eq]
    simp [VirasoroPairRep.chiralCentralCharge, bosonRep]⟩

/-- Value. Every edge of the phase with `ν = 2` has the chiral central charge `1` modulo `8`. -/
theorem exists_chiralCentralCharge_fourAnyons {E : VirasoroPairRep H}
    (B : BulkEdgeCorrespondence Anyons E) : ∃ k : ℤ, E.chiralCentralCharge = 1 + 8 * k := by
  obtain ⟨k, hk⟩ := exists_chiralCentralCharge_eq_add B fourAnyonsEdge
  exact ⟨k, by rw [hk, VirasoroPairRep.chiralCentralCharge, bosonRep, sub_zero]⟩

end FourAnyons

section Condensation

open Limits MonObj
open scoped Obj

/-- A morphism that respects left actions of `B` respects the right actions of `A` that
they give along `A ⟶ B` and the braiding. -/
theorem act_comp_of_smul {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {A B X Y : C} (e : A ⟶ B) {aX : X ⊗ A ⟶ X} {aY : Y ⊗ A ⟶ Y}
    {sX : B ⊗ X ⟶ X} {sY : B ⊗ Y ⟶ Y} (hX : e ▷ X ≫ sX = (β_ A X).hom ≫ aX)
    (hY : e ▷ Y ≫ sY = (β_ A Y).hom ≫ aY) {u : X ⟶ Y} (hu : sX ≫ u = B ◁ u ≫ sY) :
    aX ≫ u = u ▷ A ≫ aY := by
  rw [← cancel_epi (β_ A X).hom, ← Category.assoc, ← hX, Category.assoc, hu,
    ← whisker_exchange_assoc, hY, BraidedCategory.braiding_naturality_right_assoc]

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D]

/-- Property. The lax tensor functor of a condensation sends the vacuum of the new theory to the
condensate. -/
theorem nonempty_functor_unit_iso (F : AnyonCondensation C D) :
    Nonempty (F.functor.obj (𝟙_ D) ≅ F.condensate.X) :=
  ⟨(TensorCat.LocalMod.forget F.condensate.X).mapIso (Functor.Monoidal.εIso F.toLocalMod).symm⟩

/-- Property. The lax tensor functor of a condensation is compatible with the braidings. -/
theorem functor_braiding (F : AnyonCondensation C D) (X Y : D) :
    Functor.LaxMonoidal.μ F.functor X Y ≫ F.functor.map (β_ X Y).hom =
      (β_ (F.functor.obj X) (F.functor.obj Y)).hom ≫ Functor.LaxMonoidal.μ F.functor Y X := by
  let H := F.toLocalMod
  change (TensorCat.LocalMod.tensorπ (H.obj X) (H.obj Y) ≫ (Functor.LaxMonoidal.μ H X Y).1) ≫
      (H.map (β_ X Y).hom).1 = (β_ (H.obj X).X (H.obj Y).X).hom ≫
        TensorCat.LocalMod.tensorπ (H.obj Y) (H.obj X) ≫ (Functor.LaxMonoidal.μ H Y X).1
  have h := congrArg Subtype.val (Functor.LaxBraided.braided (F := H) X Y)
  change (Functor.LaxMonoidal.μ H X Y).1 ≫ (H.map (β_ X Y).hom).1 =
    (β_ (H.obj X) (H.obj Y)).hom.1 ≫ (Functor.LaxMonoidal.μ H Y X).1 at h
  rw [Category.assoc, h, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (TensorCat.LocalMod.tensorπ_braiding (H.obj X) (H.obj Y))

/-- Property. The new phase has a single vacuum: the endomorphisms of the unit object of the new
theory are the scalars. -/
theorem finrank_end_vacuum (F : AnyonCondensation C D) : Module.finrank ℂ (𝟙_ D ⟶ 𝟙_ D) = 1 := by
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := F.isBraidedEquivalence
  have h := TensorCat.LocalMod.bijective_algebraMap_end_unit ℂ F.isCondensable.2.2
  let e := Functor.Monoidal.εIso F.toLocalMod
  let φ : (𝟙_ D ⟶ 𝟙_ D) →ₗ[ℂ] End (𝟙_ (TensorCat.LocalMod F.condensate.X)) :=
    { toFun := fun f => e.hom ≫ F.toLocalMod.map f ≫ e.inv
      map_add' := fun f g => by
        rw [F.toLocalMod.map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c f => by
        rw [F.toLocalMod.map_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
  have hφ : Function.Bijective φ := by
    refine ⟨fun f g hfg => F.toLocalMod.map_injective ?_, fun g => ?_⟩
    · exact (cancel_mono e.inv).1 ((cancel_epi e.hom).1 hfg)
    · obtain ⟨f, hf⟩ := F.toLocalMod.map_surjective (e.inv ≫ g ≫ e.hom)
      refine ⟨f, ?_⟩
      change e.hom ≫ F.toLocalMod.map f ≫ e.inv = g
      rw [hf]
      simp
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, ← Module.finrank_self ℂ]
  exact (LinearEquiv.ofBijective (Algebra.linearMap ℂ _) h).finrank_eq.symm

/-- The condensate acts on an anyon of the new theory in the same way through the lax tensor
functor and through the local module. -/
theorem unit_action (F : AnyonCondensation C D) (X : D) :
    (Functor.LaxMonoidal.ε F.toLocalMod).1 ▷ (F.toLocalMod.obj X).X ≫
        Functor.LaxMonoidal.μ F.functor (𝟙_ D) X ≫ F.functor.map (λ_ X).hom =
      (β_ F.condensate.X (F.toLocalMod.obj X).X).hom ≫ (F.toLocalMod.obj X).act := by
  let H := F.toLocalMod
  have h := congrArg Subtype.val (Functor.LaxMonoidal.left_unitality H X)
  change _ = (Functor.LaxMonoidal.ε H ▷ H.obj X).1 ≫ (Functor.LaxMonoidal.μ H (𝟙_ D) X).1 ≫
    (H.map (λ_ X).hom).1 at h
  rw [← TensorCat.LocalMod.tensorπ_leftUnitor, h]
  change _ ≫ (TensorCat.LocalMod.tensorπ (H.obj (𝟙_ D)) (H.obj X) ≫
    (Functor.LaxMonoidal.μ H (𝟙_ D) X).1) ≫ (H.map (λ_ X).hom).1 = _
  have h2 := TensorCat.LocalMod.tensorπ_whiskerRight (Functor.LaxMonoidal.ε H) (H.obj X)
  rw [Category.assoc, ← Category.assoc]
  exact (congrArg (· ≫ _) h2.symm).trans (Category.assoc _ _ _)

/-- Property. An anyon of the new theory is an object of the old one together with the action of the
condensate `F(𝟙)` that the lax tensor functor `F` gives: the morphisms between two anyons are those
of the underlying objects that respect this action. -/
theorem full_mapModUnit (F : AnyonCondensation C D) : F.functor.mapModUnit.Full := by
  refine ⟨fun {X Y} g => ?_⟩
  obtain ⟨_, _⟩ := F.isBraidedEquivalence
  obtain ⟨f, hf⟩ := F.toLocalMod.map_surjective ⟨g.hom, act_comp_of_smul _ (unit_action F X)
    (unit_action F Y) g.isModHom.smul_hom⟩
  exact ⟨f, by ext; exact congrArg Subtype.val hf⟩

/-- Degenerate case. Nothing condenses: the condensate is the unit object, and every anyon stays
what it was. The theory has to have a single vacuum. -/
def idCondensation (h : Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) = 1) : AnyonCondensation C C where
  condensate := { X := 𝟙_ C }
  isCondensable := TensorCat.CondensableSanity.isCondensable_unit h
  toLocalMod := TensorCat.UnitLocalModules.functor C
  isBraidedEquivalence := ⟨⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance, inferInstance, inferInstance⟩,
    inferInstance⟩

/-- Property. If nothing condenses, that is if the unit of the condensate is an isomorphism, then
the new theory is the old one, with the same fusion and the same braiding: bosons do not become
fermions. -/
theorem isBraidedEquivalent_of_isIso_one (F : AnyonCondensation C D) (h : IsIso η[F.condensate.X]) :
    TensorCat.IsBraidedEquivalent ℂ D C := by
  set A := F.condensate.X
  have hη : IsMonHom η[A] :=
    { one_hom := by simp
      mul_hom := by
        rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality,
          MonObj.mul_def] }
  let R := FurtherTheorems.RelativeProduct.restrictScalars η[A]
  let _ : R.Braided := FurtherTheorems.RelativeProduct.restrictScalarsBraided η[A]
  obtain ⟨hF, _⟩ := F.isBraidedEquivalence
  have h1 : TensorCat.IsBraidedEquivalent ℂ D (TensorCat.LocalMod (𝟙_ C)) :=
    ⟨F.toLocalMod ⋙ R, inferInstance,
      hF.comp ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  exact h1.trans (TensorCat.IsBraidedEquivalent.symm ⟨TensorCat.UnitLocalModules.functor C,
    inferInstance, ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance, inferInstance, inferInstance⟩,
    inferInstance⟩)

/-- Property. A theory without bosons has no condensation but the trivial one. -/
theorem isBraidedEquivalent_of_isCompletelyAnisotropic
    (hC : TensorCat.IsCompletelyAnisotropic ℂ C) (F : AnyonCondensation C D) :
    TensorCat.IsBraidedEquivalent ℂ D C :=
  isBraidedEquivalent_of_isIso_one F
    (TensorCat.CompletelyAnisotropicSanity.isCompletelyAnisotropic_iff_isIso_one.1 hC _
      F.isCondensable)

section Pointed

open groupCohomology mulAbelianCocycles₃ TensorCat.VecG

attribute [local instance] hasCoequalizers preservesColimits_tensorLeft
  preservesColimits_tensorRight

/-- Real example. In the toric code the charge `e` is a boson. It condenses, and the phase that
results has no anyons but the vacuum: the condensate is `𝟙 ⊕ e`, with two summands, and the new
theory is that of the finite-dimensional vector spaces. -/
theorem exists_condensation_toricCode :
    ∃ F : AnyonCondensation (TensorCat.VecG ℂ (toCocycle (toricCocycle ℂ))) (FGModuleCat.{0} ℂ),
      TensorCat.FPdim F.condensate.X = 2 := by
  have : TensorCat.IsFusion ℂ (TensorCat.VecG ℂ (toCocycle (toricCocycle ℂ))) := isFusion
  obtain ⟨A, _, hA, h2⟩ :=
    TensorCat.LagrangianAlgebraSanity.exists_isLagrangianAlgebra_toric (k := ℂ)
  have : IsCommMonObj A := hA.1.1
  obtain ⟨H, _, hH, hH'⟩ := ((Checks.isLagrangianAlgebra_iff_isBraidedEquivalent ℂ
    (TensorCat.LagrangianAlgebraSanity.toric_values (k := ℂ)).1 hA.1).1 hA).symm
  exact ⟨⟨{ X := A }, hA.1, H, ⟨hH, hH'⟩⟩, h2⟩

/-- Non-example. Fermions do not condense: no condensation leads from the theory with the vacuum and
one fermion to the theory of the vacuum alone. -/
theorem isEmpty_condensation_fermion :
    IsEmpty (AnyonCondensation (TensorCat.VecG ℂ (toCocycle fermion)) (FGModuleCat.{0} ℂ)) := by
  refine ⟨fun F => ?_⟩
  have h := isBraidedEquivalent_of_isCompletelyAnisotropic
    TensorCat.CompletelyAnisotropicSanity.isCompletelyAnisotropic_fermion F
  have : TensorCat.IsFusion ℂ (TensorCat.VecG ℂ (toCocycle fermion)) := isFusion
  have h1 := (Checks.isBraidedEquivalent_fgModuleCat_iff_FPdimCat_eq_one ℂ).1 h.symm
  rw [FPdimCat_eq, Nat.card_eq_fintype_card] at h1
  norm_num [Fintype.card_multiplicative, ZMod.card] at h1

/-- Non-example. Fermions do not become bosons: no condensation leads from the theory with the
vacuum and one fermion to the theory with the vacuum and one boson, which has the same fusion
rules. -/
theorem isEmpty_condensation_fermion_boson :
    IsEmpty (AnyonCondensation (TensorCat.VecG ℂ (toCocycle fermion)) (TensorCat.VecG ℂ
      (toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨H, _, hH⟩ := isBraidedEquivalent_of_isCompletelyAnisotropic
    TensorCat.CompletelyAnisotropicSanity.isCompletelyAnisotropic_fermion F
  obtain ⟨e, -, he⟩ := TensorCat.IsBraidedEquivalence.exists_mulEquiv_braiding_self (F := H) hH
    (isGroupOfSimples_single ℂ _) (isGroupOfSimples_single ℂ _) (braiding_single_self 1)
    (braiding_single_self fermion)
  have h := congrArg Units.val (he (e.symm genTwo))
  rw [e.apply_symm_apply, fermion_braid, if_pos ⟨rfl, rfl⟩] at h
  norm_num at h

end Pointed

/-- Real example, the one of the source. Let `ξ = e^{iπν/8}` be the spin of the vortex of the phase
with spectral Chern number `ν`. In two layers of the phases `ν₁` and `ν₂` the pairs `εε` of a
fermion from each layer condense, and the result is the phase `ν₁ + ν₂`. -/
theorem exists_condensation_layers (ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}) (hξ : ξ₃.1 = ξ₁.1 * ξ₂.1) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : MonoidalPreadditive P)
      (_ : MonoidalLinear ℂ P) (_ : HasCoequalizers P)
      (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (T : (TensorCat.Sixteen.std ξ₁).carrier × (TensorCat.Sixteen.std ξ₂).carrier ⥤ P)
      (_ : T.Monoidal),
      TensorCat.IsDeligneProduct ℂ T ∧ TensorCat.IsProdBraided T ∧
        ∃ (F : AnyonCondensation P (TensorCat.Sixteen.std ξ₃).carrier)
          (b : BinaryBicone (𝟙_ P) (T.obj ((TensorCat.Sixteen.std ξ₁).ι.obj TensorCat.SVec.fermion,
            (TensorCat.Sixteen.std ξ₂).ι.obj TensorCat.SVec.fermion))),
          Nonempty b.IsBilimit ∧ Nonempty (F.condensate.X ≅ b.pt) := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA, ⟨b, e, hb, -⟩, H, _, hH⟩ :=
    TensorCat.isProductOverSVec_iff_isDiagonalCondensation_fermion.1
      ((TensorCat.Sixteen.isProductOverSVec_std_iff ξ₁ ξ₂ ξ₃).2 hξ)
  obtain ⟨_, _, _, -⟩ := hH
  exact ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT',
    { condensate := { X := A }
      isCondensable := hA
      toLocalMod := H
      isBraidedEquivalence :=
        ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
          inferInstance⟩ }, b, hb, ⟨e⟩⟩

end Condensation

end ChiralSanity

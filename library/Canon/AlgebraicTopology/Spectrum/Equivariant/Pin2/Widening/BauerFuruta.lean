import Canon.AlgebraicTopology.Spectrum.Equivariant.Pin2
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Quaternion

noncomputable section

namespace Pin2Widening.BauerFuruta

open CategoryTheory MonoidalCategory Metric Quaternion

def leftMulIso (g : pin2) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun x := ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  invFun x := star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  map_add' := mul_add _
  map_smul' c x := mul_smul_comm c _ x
  left_inv x := by
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem (g : unitary ℍ[ℝ]).2, one_mul]
  right_inv x := by
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem (g : unitary ℍ[ℝ]).2, one_mul]
  norm_map' x := by simp [norm_mul]

def leftMulAct : pin2 →* (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  toFun := leftMulIso
  map_one' := LinearIsometryEquiv.ext fun x => by simp [leftMulIso]
  map_mul' g h := LinearIsometryEquiv.ext fun x => by simp [leftMulIso, mul_assoc]

theorem continuous_leftMulAct (v : ℍ[ℝ]) : Continuous fun g => leftMulAct g v := by
  have hc : Continuous fun g : pin2 => ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact hc.mul continuous_const

def cubicSW : SeibergWittenMap ℍ[ℝ] ℍ[ℝ] where
  act₁ := leftMulAct
  act₂ := leftMulAct
  continuous_act₁ := continuous_leftMulAct
  continuous_act₂ := continuous_leftMulAct
  linearPart := ContinuousLinearMap.id ℝ ℍ[ℝ]
  isFredholm :=
    { isStrictMap := by exact Topology.IsStrictMap.id
      isClosed_range := Submodule.closed_of_finiteDimensional _
      finite_ker := inferInstance
      finite_coker := Submodule.CoFG.of_finite
      closedComplemented_ker :=
        (ContinuousLinearMap.id ℝ ℍ[ℝ]).ker_closedComplemented_of_finiteDimensional_range }
  compactPart x := (‖x‖ ^ 2) • x
  continuous_compactPart := by fun_prop
  isCompact_closure_image s hs := by
    obtain ⟨r, hr⟩ := hs.subset_closedBall 0
    refine (isCompact_closedBall (0 : ℍ[ℝ]) (|r| ^ 2 * |r|)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_closedBall)
    rintro _ ⟨x, hx, rfl⟩
    have h := mem_closedBall_zero_iff.1 (hr hx)
    have h' : ‖x‖ ≤ |r| := h.trans (le_abs_self r)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) h' 2) h' (norm_nonneg x) (by positivity)
  R₀ := 1
  ε := 1
  ε_pos := one_pos
  norm_map_zero_le := by simp
  norm_le_of_norm_map_le x hx := by
    have h : (1 + ‖x‖ ^ 2) * ‖x‖ ≤ 1 := by
      have e : (ContinuousLinearMap.id ℝ ℍ[ℝ]) x + (‖x‖ ^ 2) • x = (1 + ‖x‖ ^ 2) • x := by
        rw [add_smul, one_smul]; rfl
      rwa [e, norm_smul, Real.norm_of_nonneg (by positivity)] at hx
    nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  linearPart_equivariant _ _ := rfl
  map_equivariant g x := by
    have hg : ‖((g : unitary ℍ[ℝ]) : ℍ[ℝ])‖ = 1 :=
      CStarRing.norm_of_mem_unitary (g : unitary ℍ[ℝ]).2
    simp only [leftMulAct, leftMulIso, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.id_apply, norm_mul, hg, one_mul, mul_add, mul_smul_comm]

def cubicApprox : cubicSW.Approximation where
  V₂ := ⊤
  invariant _ _ _ := Submodule.mem_top
  sup_range_eq_top := top_sup_eq _
  lt_norm_approx x hx := by
    have hx2 : ‖(x : ℍ[ℝ])‖ = 2 := by rw [hx]; norm_num [cubicSW]
    have hp : (((⊤ : Submodule ℝ ℍ[ℝ]).orthogonalProjectionOnto
        (cubicSW.compactPart x) : ℍ[ℝ])) = cubicSW.compactPart x :=
      congrArg Subtype.val ((⊤ : Submodule ℝ ℍ[ℝ]).orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨cubicSW.compactPart x, Submodule.mem_top⟩)
    have e : ((cubicSW.approx ⊤ x : (⊤ : Submodule ℝ ℍ[ℝ])) : ℍ[ℝ]) =
        (1 + ‖(x : ℍ[ℝ])‖ ^ 2) • (x : ℍ[ℝ]) := by
      change (x : ℍ[ℝ]) + (((⊤ : Submodule ℝ ℍ[ℝ]).orthogonalProjectionOnto
        (cubicSW.compactPart x) : ℍ[ℝ])) = _
      rw [hp, add_smul, one_smul]; rfl
    change _ < ‖((cubicSW.approx ⊤ x : (⊤ : Submodule ℝ ℍ[ℝ])) : ℍ[ℝ])‖
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), hx2]
    norm_num [cubicSW]

def fdRepHom {A B : Type} [AddCommGroup A] [Module ℝ A] [Module.Finite ℝ A] [AddCommGroup B]
    [Module ℝ B] [Module.Finite ℝ B] {ρA : Representation ℝ pin2 A}
    {ρB : Representation ℝ pin2 B} (f : A →ₗ[ℝ] B) (hf : ∀ g x, f (ρA g x) = ρB g (f x)) :
    FDRep.of ρA ⟶ FDRep.of ρB where
  hom := FGModuleCat.ofHom f
  comm g := by
    ext x
    exact hf g x

theorem cls_prod (V U : Pin2Rep) : (V.prod U).cls = V.cls + U.cls := by
  let b : Limits.BinaryBicone (FDRep.of V.ρ) (FDRep.of U.ρ) :=
    { pt := FDRep.of (V.ρ.prod U.ρ)
      fst := fdRepHom (LinearMap.fst ℝ V.carrier U.carrier) fun _ _ => rfl
      snd := fdRepHom (LinearMap.snd ℝ V.carrier U.carrier) fun _ _ => rfl
      inl := fdRepHom (LinearMap.inl ℝ V.carrier U.carrier) fun g _ =>
        Prod.ext rfl (map_zero (U.ρ g)).symm
      inr := fdRepHom (LinearMap.inr ℝ V.carrier U.carrier) fun g _ =>
        Prod.ext (map_zero (V.ρ g)).symm rfl
      inl_fst := by ext x; rfl
      inl_snd := by ext x; rfl
      inr_fst := by ext x; rfl
      inr_snd := by ext x; rfl }
  have hb : b.IsBilimit := Limits.isBinaryBilimitOfTotal b (by
    ext x
    all_goals first | exact add_zero _ | exact zero_add _)
  apply Subtype.ext
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
  rw [← map_add, Ideal.Quotient.eq, ← sub_sub]
  exact Ideal.subset_span ⟨_, _, b, ⟨hb⟩, rfl⟩

abbrev unitShift (D : Type*) [Category D] : HasShift D (FDRep.realRepresentationRing pin2) :=
  hasShiftMk _ _
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => by simp
      zero_add_hom_app := fun _ _ => by simp
      add_zero_hom_app := fun _ _ => by simp }

abbrev Q := ModuleCat.{0} ℚ

attribute [local instance] unitShift

def toEnd (x : Pin2Stem Q) : 𝟙_ Q ⟶ 𝟙_ Q := x.2

theorem toEnd_mul (x y : Pin2Stem Q) : toEnd (x * y) = toEnd x ≫ toEnd y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  change ShiftedHom.comp x y (neg_add_rev a b).symm = (x ≫ y : 𝟙_ Q ⟶ 𝟙_ Q)
  simp [ShiftedHom.comp, shiftFunctorAdd']
  rfl

theorem toEnd_one : toEnd 1 = 𝟙 _ := by
  change ShiftedHom.mk₀ (-0 : FDRep.realRepresentationRing pin2) neg_zero (𝟙 (𝟙_ Q)) = 𝟙 _
  simp [ShiftedHom.mk₀, shiftFunctorZero']
  rfl

theorem ext' {x y : Pin2Stem Q} (h1 : x.1 = y.1) (h2 : toEnd x = toEnd y) : x = y := by
  obtain ⟨a, x⟩ := x
  obtain ⟨b, y⟩ := y
  cases h1
  exact congrArg (Sigma.mk a) h2

def unitS : Pin2SuspensionSpectrum Q where
  sigmaInfty _ := (𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)
  sigmaInfty_homotopic _ _ _ _ := rfl
  sigmaInfty_id {V _} _ := ext' (sub_self V.cls) toEnd_one.symm
  sigmaInfty_comp {U V W _ _ _} _ _ _ _ _ _ _ :=
    ext' (sub_add_sub_cancel U.cls V.cls W.cls).symm
      (by rw [toEnd_mul]; exact (Category.comp_id _).symm)
  sigmaInfty_smash {V W} U {_ _} _ _ _ _ _ _ :=
    ext' ((congrArg₂ (· - ·) (cls_prod V U) (cls_prod W U)).trans
        (add_sub_add_right_eq_sub V.cls W.cls U.cls)) rfl

theorem toEnd_bauerFuruta_cubic :
    toEnd (GradedMonoid.mk _ (cubicSW.bauerFuruta unitS cubicApprox)) = 𝟙 (𝟙_ Q) :=
  rfl

theorem cubicSW_domain_finrank :
    FiniteDimensional ℝ ℍ[ℝ] ∧ Module.finrank ℝ ℍ[ℝ] = 4 :=
  ⟨inferInstance, Quaternion.finrank_eq_four⟩

abbrev gammaOne : Pin2Stem Q :=
  ⟨Pin2Rep.quaternion.cls - Pin2Rep.zero.cls, (𝟙 (𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q)⟩

theorem eulerH_mul_gammaOne :
    (GradedMonoid.mk _ (unitS.eulerClass Pin2Rep.quaternion) : Pin2Stem Q) * gammaOne = 1 := by
  refine ext' ((sub_add_sub_cancel _ _ _).trans (sub_self _))
    ((toEnd_mul _ _).trans (Eq.trans ?_ toEnd_one.symm))
  exact Category.id_comp _

theorem not_furuta_bound_unitS :
    ¬ ∀ (p q : ℕ) (γ : Pin2Stem Q), IsFurutaMahowaldClassOf unitS p q γ → 2 * p + 1 ≤ q :=
  fun h => absurd (h 1 0 gammaOne ⟨le_rfl, (congrArg (· * gammaOne) (pow_one _)).trans
    (eulerH_mul_gammaOne.trans (pow_zero _).symm)⟩) (by norm_num)

end Pin2Widening.BauerFuruta

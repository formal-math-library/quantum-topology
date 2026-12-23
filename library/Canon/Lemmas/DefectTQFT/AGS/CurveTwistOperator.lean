import Canon.Lemmas.DefectTQFT.AGS.FramingValues
import Canon.Lemmas.DefectTQFT.AGS.ModuliRepresentation
import Canon.Lemmas.DefectTQFT.AGS.RibbonElementOperator
import Canon.Lemmas.DefectTQFT.AGS.SeparatingImplementation
import Canon.Lemmas.DefectTQFT.AGS.TwistGroup
import Canon.Lemmas.DefectTQFT.AGS.TwistReversal

/-!
# The element of the twist about a transported curve

Every element of the group of the handle twists is implemented.  When an implemented automorphism
carries a standard curve to `w` or to its inverse, the element of the Dehn twist of the monodromy
of `w` acts by a multiple of the conjugated inverse twist element of the standard curve, which
implements the conjugated inverse twist.

## Main results

* `DefectTQFT.exists_implements`: implementers.
* `DefectTQFT.exists_twistImplementer`: the twist about a transported standard curve.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat MonObj
  _root_.AGS

universe w v u v'

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {W : C}

/-- The closing of a conjugate family. -/
theorem strandTrace_conjFamily (K : W ≅ W) (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) (V : C) :
    strandTrace θ V (conjFamily K φ V) = K.inv ≫ strandTrace θ V (φ V) ≫ K.hom := by
  have h₂ : dualEval V (φ V ≫ V ◁ K.hom) = dualEval V (φ V) ≫ K.hom := by
    rw [dualEval_comp]
  have h₁ : ∀ G : V ⊗ W ⟶ V ⊗ W, dualEval V (V ◁ K.inv ≫ G) = (Vᘁ : C) ◁ V ◁ K.inv ≫
      dualEval V G := fun G => (whiskerLeft_dualEval V _ G).symm
  rw [conjFamily]
  simp only [strandTrace, Category.assoc, h₁, h₂]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

variable {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g : ℕ}
  {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Without handles every automorphism implements every automorphism. -/
theorem implements_of_zero (hg : g = 0) (ρ : MulAut (FreeGroup (Fin (2 * g)))) (K : Aut W) :
    Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ K := by
  subst hg
  intro w
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
  have h : ∀ z : FreeGroup (Fin (2 * 0)), z = 1 := fun z => Subsingleton.elim _ _
  rw [h (ρ w), h w]
  simp

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] (hθ : IsModular k θ)

omit [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The inverse twist element of a conjugate family. -/
theorem twistElementInv_conjFamily (K : W ≅ W) (χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) :
    twistElementInv k θ (conjFamily K χ) = K.inv ≫ twistElementInv k θ χ ≫ K.hom := by
  simp only [twistElementInv, strandTrace_conjFamily, Preadditive.comp_sum, Preadditive.sum_comp,
    Linear.comp_smul, Linear.smul_comp]

include hθ in
/-- **The elements of the group of the handle twists are implemented.** -/
theorem exists_implements {ρ : MulAut (FreeGroup (Fin (2 * g)))} (hρ : ρ ∈ twistGroup g) :
    ∃ K, Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ K := by
  refine (Subgroup.closure_le (implementedAut (handleLoopHom hφ) (strandTwist θ W)
    (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W)
    (commute_operatorLift_strandTwist θ))).2 ?_ hρ
  rintro ρ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, i', hne, he, rfl⟩)
  · exact ⟨_, implements_twistA hφ hθ i.pos i⟩
  · exact ⟨_, implements_twistB hφ hθ i.pos i⟩
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.castSucc := ⟨⟨(i : ℕ), by omega⟩, Fin.ext rfl⟩
    obtain rfl : i' = j.succ := Fin.ext he
    exact ⟨_, implements_twistChain hθ hφ j hne⟩

include hθ in
/-- The operators and the twist of a standard curve. -/
theorem exists_standardFamily {τ : MulAut (FreeGroup (Fin (2 * g)))}
    {w₀ : FreeGroup (Fin (2 * g))}
    (h : (∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ τ = (twistA i)⁻¹) ∨
      ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ τ = (twistSeparating h)⁻¹) :
    ∃ (χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) (hχ : IsActionFamily χ),
      familyAut hχ = strandTwist θ W ^
          (-AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w₀) *
        handleLoopHom hφ w₀ ∧
      Implements (handleLoopHom hφ) (strandTwist θ W)
        (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) τ
        (twistAut hθ F hχ)⁻¹ := by
  rcases h with ⟨i, -, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩
  · refine ⟨_, hφ.action (2 * i) (by omega), ?_,
      (implements_twistA hφ hθ i.pos i).inv (commute_operatorLift_strandTwist θ)⟩
    rw [handleA, framingExponent_of, neg_zero, zpow_zero, _root_.one_mul, handleLoopHom_of]
  · obtain ⟨χ, hχ, hop, henc, hap⟩ := exists_separatingFamily hφ hθ.1.2.1 hm
    refine ⟨χ, hχ, ?_, ?_⟩
    · rw [hop, framingExponent_initialBoundary, zpow_neg,
        show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    · rcases Nat.eq_zero_or_pos g with hg | hg
      · exact implements_of_zero hφ hg _ _
      · exact (implements_twistSeparating hφ hθ hg hm hχ hop henc hap).inv
          (commute_operatorLift_strandTwist θ)

variable {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍]
  {π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[k] Module.End k 𝕍}
  {act : (graphAlgebra F g).X ⊗ W ⟶ W} {ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍}
  (hψ : IsLoopCoordinates F g φ π act ψ)

include hθ hφ hψ in
/-- **The twist about a transported standard curve.**  The element of the Dehn twist of a curve
`w` is, on the moduli algebra, a multiple of an implementer of the twist. -/
theorem exists_twistImplementer {σ τ : MulAut (FreeGroup (Fin (2 * g)))}
    {w w₀ : FreeGroup (Fin (2 * g))} (hσ : σ ∈ twistGroup g)
    (h : (∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ τ = (twistA i)⁻¹) ∨
      ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ τ = (twistSeparating h)⁻¹)
    (hw : w = σ w₀ ∨ w = (σ w₀)⁻¹) :
    ∃ M, AGS.IsCurveMonodromy θ (GluingPattern.puncturedTorus.rep g) F w M ∧
      ∃ (K : Aut W) (c : k), c ≠ 0 ∧
        Implements (handleLoopHom hφ) (strandTwist θ W)
          (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W)
          (σ * τ * σ⁻¹) K ∧
        π (dehnTwistElement k θ M) = c • (coordinateAut ψ K).toLinearMap := by
  obtain ⟨χ, hχ, hop, hτ⟩ := exists_standardFamily hφ hθ h
  obtain ⟨Kσ, hKσ⟩ := exists_implements hφ hθ hσ
  obtain ⟨M, hM⟩ :=
    exists_curveMonodromy hφ hψ.mul hψ.one hψ.faithful hψ.gen (θ := θ) w
  refine ⟨M, hM, Kσ * (twistAut hθ F hχ)⁻¹ * Kσ⁻¹,
    (premodularDim k θ)⁻¹ * gaussSum k θ 1 * premodularDim k θ, ?_, ?_, ?_⟩
  · classical
    exact mul_ne_zero (inv_premodularDim_mul_gaussSum_ne_zero hθ)
      (hθ.isUnit_premodularDim k).ne_zero
  · exact (hKσ.mul hτ (commute_operatorLift_strandTwist θ)).mul
      (hKσ.inv (commute_operatorLift_strandTwist θ)) (commute_operatorLift_strandTwist θ)
  -- the operators of `σ w₀` are the conjugated family
  have hc := isActionFamily_conjFamily hχ (show W ≅ W from Kσ)
  have hconj : familyAut hc =
      operatorLift W Kσ * familyAut hχ * (operatorLift W Kσ)⁻¹ :=
    funext fun V => Iso.ext rfl
  have hσw : familyAut hc = strandTwist θ W ^
      (-AGS.framingExponent (GluingPattern.puncturedTorus.rep g) (σ w₀)) *
        handleLoopHom hφ (σ w₀) := by
    rw [hconj, hop, ← _root_.mul_assoc (operatorLift W Kσ),
      ((commute_operatorLift_strandTwist θ Kσ).zpow_right _).eq, _root_.mul_assoc,
      _root_.mul_assoc, ← _root_.mul_assoc (operatorLift W Kσ), hKσ w₀, ← _root_.mul_assoc,
      ← zpow_add]
    congr 2
    ring
  -- either orientation has the same twist element
  have hinv : twistElementInv k θ (fun V => matrixOperator act (M V)) =
      twistElementInv k θ (conjFamily (show W ≅ W from Kσ) χ) := by
    have hcm : Commute (strandTwist θ W) (handleLoopHom hφ (σ w₀)) :=
      commute_strandTwist_loopHom θ _ _
    have hMV := matrixOperator_curveMonodromy hφ hψ.mul hψ.one hψ.faithful hψ.gen hM
    rcases hw with rfl | rfl
    · congr 1
      funext V
      rw [hMV, ← hσw, familyAut_hom]
    · rw [← twistElementInv_reversed hθ.1.2 hc]
      congr 1
      funext V
      rw [hMV, show ((familyAut hc) V).inv = ((familyAut hc)⁻¹ V).hom from rfl, hσw,
        framingExponent_inv, _root_.map_inv, mul_inv_rev, neg_neg,
        zpow_neg (strandTwist θ W), inv_inv,
        ((hcm.inv_right).zpow_left _).eq]
  -- the element in coordinates
  refine LinearMap.ext fun u => ?_
  obtain ⟨v, rfl⟩ := ψ.surjective u
  rw [hψ.coordinates, invariantOperator_dehnTwistElement (fun V => rfl) hθ, hinv,
    LinearMap.smul_apply, LinearEquiv.coe_coe, coordinateAut_apply, ← map_smul]
  congr 1
  rw [twistElementInv_conjFamily, show (Kσ * (twistAut hθ F hχ)⁻¹ * Kσ⁻¹).hom =
      Kσ.inv ≫ ((premodularDim k θ)⁻¹ • twistElementInv k θ χ) ≫ Kσ.hom from rfl]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  classical
  rw [_root_.mul_assoc _ (premodularDim k θ), mul_inv_cancel₀ (hθ.isUnit_premodularDim k).ne_zero,
    _root_.mul_one]

end DefectTQFT

import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic
import Canon.AlgebraicTopology.TQFT.SymmetryType.Pin
import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Covering.Basic


open CliffordAlgebra Bundle MulOpposite CategoryTheory

noncomputable section

universe u

namespace CliffordAlgebra

def pinCover (n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) →ₜ*
      Matrix.orthogonalGroup (Fin n) ℝ :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε
  let p : CliffordAlgebra Q →ₗ[ℝ] Fin n → ℝ :=
    ExteriorAlgebra.ιInv ∘ₗ (equivExterior Q).toLinearMap
  have hp (w : Fin n → ℝ) : p (ι Q w) = w := by
    show ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι Q w)) = w
    rw [changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w
  have hinv (x : (CliffordAlgebra Q)ˣ) (v₀ : Fin n → ℝ) (hx : (x : CliffordAlgebra Q) = ι Q v₀)
      (h₀ : Q v₀ = 1 ∨ Q v₀ = -1) :
      ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (Q v₀ • v₀) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hx, map_smul, mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul]
      rcases h₀ with h | h <;> rw [h] <;> norm_num)
  have hgen (x : (CliffordAlgebra Q)ˣ) (v₀ : Fin n → ℝ) (hx : (x : CliffordAlgebra Q) = ι Q v₀)
      (h₀ : Q v₀ = 1 ∨ Q v₀ = -1) (v : Fin n → ℝ) :
      ∃ w, involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ = ι Q w :=
    ⟨Q v₀ • -(QuadraticMap.polar Q v₀ v • v₀ - Q v₀ • v), by
      rw [hinv x v₀ hx h₀, hx, involute_ι, map_smul, map_smul, map_neg, ← ι_mul_ι_mul_ι,
        mul_smul_comm, neg_mul, neg_mul]⟩
  have key (x : (CliffordAlgebra Q)ˣ) (hx : x ∈ pinGroupOfUnitVectors Q) (v : Fin n → ℝ) :
      ∃ w, involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ = ι Q w := by
    refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra Q)ˣ) _ => ∀ v, ∃ w,
      involute (x : CliffordAlgebra Q) * ι Q v *
          ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q w) ?_ ?_ ?_ ?_ hx v
    · rintro x (rfl | ⟨v₀, hv, h₀⟩) v
      · exact ⟨v, by
        simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul,
          inv_neg, inv_one, mul_neg, mul_one, neg_neg]⟩
      · exact hgen x v₀ hv h₀ v
    · rintro x (rfl | ⟨v₀, hv, h₀⟩) v
      · exact ⟨v, by
        simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul,
          inv_neg, inv_one, mul_neg, mul_one, neg_neg]⟩
      · refine hgen x⁻¹ (Q v₀ • v₀) (hinv x v₀ hv h₀) ?_ v
        rw [QuadraticMap.map_smul]
        rcases h₀ with h | h <;> rw [h] <;> norm_num
    · exact fun v => ⟨v, by simp only [Units.val_one, map_one, one_mul, inv_one, mul_one]⟩
    · intro x y _ _ hx hy v
      obtain ⟨w₁, h₁⟩ := hy v
      obtain ⟨w₂, h₂⟩ := hx w₁
      exact ⟨w₂, by
        rw [← h₂, ← h₁, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, map_mul]
        simp only [mul_assoc]⟩
  have hkey (x : (CliffordAlgebra Q)ˣ) (hx : x ∈ pinGroupOfUnitVectors Q) (v : Fin n → ℝ) :
      ι Q (p (involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹)) =
        involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ := by
    obtain ⟨w, hw⟩ := key x hx v; rw [hw, hp]
  have hsign (x : (CliffordAlgebra Q)ˣ) (hx : x ∈ pinGroupOfUnitVectors Q) :
      involute (x : CliffordAlgebra Q) = x ∨ involute (x : CliffordAlgebra Q) = -x :=
    (Subgroup.closure_le (signedUnits Q)).mpr (by
      rintro u (rfl | ⟨v, hv, -⟩)
      · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
      · exact Or.inr (by rw [hv, involute_ι])) hx
  let T : pinGroupOfUnitVectors Q → Module.End ℝ (Fin n → ℝ) := fun u =>
    p ∘ₗ LinearMap.mulRight ℝ (↑(u : (CliffordAlgebra Q)ˣ)⁻¹ : CliffordAlgebra Q) ∘ₗ
      LinearMap.mulLeft ℝ (involute ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∘ₗ ι Q
  have hT (u : pinGroupOfUnitVectors Q) (v : Fin n → ℝ) : T u v = p (involute
      ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v * ↑(u : (CliffordAlgebra Q)ˣ)⁻¹) :=
    rfl
  have hQ (u : pinGroupOfUnitVectors Q) (v : Fin n → ℝ) : Q (T u v) = Q v := by
    refine (algebraMap ℝ (CliffordAlgebra Q)).injective ?_
    rw [← ι_sq_scalar, hT, hkey _ u.2 v]
    rcases hsign _ u.2 with h | h <;>
      simp only [h, neg_mul, mul_neg, neg_neg, mul_assoc, Units.inv_mul_cancel_left] <;>
      rw [← mul_assoc (ι Q v), ι_sq_scalar, Algebra.left_comm, Units.mul_inv, mul_one]
  have hε₀ : (2 * ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hdot (x y : Fin n → ℝ) : QuadraticMap.polar Q x y = 2 * ε * (x ⬝ᵥ y) := by
    simp only [QuadraticMap.polar, Q, QuadraticMap.weightedSumSquares_apply, Pi.add_apply,
      smul_eq_mul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have horth (u : pinGroupOfUnitVectors Q) :
      LinearMap.toMatrix' (T u) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have h := hdot (T u (Pi.single i 1)) (T u (Pi.single j 1))
    rw [QuadraticMap.polar, ← map_add, hQ, hQ, hQ, ← QuadraticMap.polar, hdot, dotProduct_single,
      mul_one] at h
    have h2 := (mul_left_cancel₀ hε₀ h).symm
    rw [dotProduct, Pi.single_apply] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    rw [h2]; exact if_congr eq_comm rfl rfl
  { toFun := fun u => ⟨LinearMap.toMatrix' (T u), horth u⟩
    map_one' := Subtype.ext (by
      show LinearMap.toMatrix' (T 1) = 1
      rw [← LinearMap.toMatrix'_id]; congr 1
      exact LinearMap.ext fun v => by
        simp only [hT, OneMemClass.coe_one, Units.val_one, map_one, one_mul, inv_one, mul_one, hp,
          LinearMap.id_coe, id_eq])
    map_mul' := fun a b => Subtype.ext (by
      show LinearMap.toMatrix' (T (a * b)) = LinearMap.toMatrix' (T a) * LinearMap.toMatrix' (T b)
      rw [← LinearMap.toMatrix'_mul]; congr 1
      refine LinearMap.ext fun v => ?_
      rw [Module.End.mul_apply, hT, hT, hT, hkey _ b.2 v, Subgroup.coe_mul, _root_.mul_inv_rev,
        Units.val_mul, Units.val_mul,
        map_mul (involute : CliffordAlgebra Q →ₐ[ℝ] CliffordAlgebra Q)]
      simp only [mul_assoc])
    continuous_toFun := by
      have hc : Continuous p := IsModuleTopology.continuous_of_linearMap p
      have hα : Continuous (involute : CliffordAlgebra Q →ₐ[ℝ] CliffordAlgebra Q) :=
        IsModuleTopology.continuous_of_linearMap
          (involute : CliffordAlgebra Q →ₐ[ℝ] CliffordAlgebra Q).toLinearMap
      have hu : Continuous fun u : pinGroupOfUnitVectors Q =>
          ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
        Units.continuous_val.comp continuous_subtype_val
      have hu' : Continuous fun u : pinGroupOfUnitVectors Q =>
          (↑(u : (CliffordAlgebra Q)ˣ)⁻¹ : CliffordAlgebra Q) :=
        Units.continuous_coe_inv.comp continuous_subtype_val
      refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
      simp only [LinearMap.toMatrix'_apply, hT]
      exact (continuous_apply i).comp (hc.comp (((hα.comp hu).mul continuous_const).mul hu')) }

def pinNegOne {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    pinGroupOfUnitVectors Q :=
  ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

def pinInvolute {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) :
    pinGroupOfUnitVectors Q ≃ₜ* pinGroupOfUnitVectors Q :=
  have hg : Continuous (pinHatAutomorphism Q) := Continuous.subtype_mk ((Continuous.units_map _
    (IsModuleTopology.continuous_of_linearMap
      (involute : CliffordAlgebra Q →ₐ[ℝ] CliffordAlgebra Q).toLinearMap)).comp
        continuous_subtype_val) _
  { pinHatAutomorphism Q with
    continuous_toFun := hg
    continuous_invFun := hg }

end CliffordAlgebra

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (X : Type*) [TopologicalSpace X]
  [ChartedSpace H X]

structure OrientationDoubleCover where
  proj : X
  orientation : Orientation ℝ (TangentSpace I proj) (Fin n)

variable [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]

instance : TopologicalSpace (OrientationDoubleCover I X) :=
  .coinduced (fun b : OrthonormalFrameBundle I X ↦ ⟨b.proj, b.frame.toBasis.orientation⟩)
    inferInstance

abbrev PinStructure (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :=
  HnStructure.{u} I X (pinCover n ε hε)

namespace PinStructure

variable {I X} {ε : ℝ} {hε : ε = 1 ∨ ε = -1}

structure DoubleCoverTwist {Q : Type*} [TopologicalSpace Q] (q : Q → X) (τ : Q → Q)
    (ξ ξ' : PinStructure I X ε hε) where
  isCoveringMap_q : IsCoveringMap q
  q_τ : ∀ a, q (τ a) = q a
  involutive_τ : Function.Involutive τ
  τ_ne : ∀ a, τ a ≠ a
  Φ : {a : Q × ξ.bundle.E // q a.1 = ξ.bundle.proj a.2} → ξ'.bundle.E
  isQuotientMap_Φ : Topology.IsQuotientMap Φ
  Φ_eq_iff : ∀ a b, Φ a = Φ b ↔ b.1 = a.1 ∨
    b.1 = (τ a.1.1, op (pinNegOne (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)) • a.1.2)
  proj_Φ : ∀ a, ξ'.bundle.proj (Φ a) = q a.1.1
  Φ_smul : ∀ a (g : pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)),
    Φ ⟨(a.1.1, op g • a.1.2), a.2.trans (ξ.bundle.proj_smul _ _).symm⟩ = op g • Φ a
  θ_Φ : ∀ b a (k : Matrix.orthogonalGroup (Fin n) ℝ),
    ξ.θ b = PrincipalBundle.extendGroup.mk _ (a.1.2, k) →
      ξ'.θ b = PrincipalBundle.extendGroup.mk _ (Φ a, k)

abbrev W1Transform (ξ ξ' : PinStructure I X ε hε) :=
  DoubleCoverTwist (OrientationDoubleCover.proj (I := I)) (fun q ↦ ⟨q.proj, -q.orientation⟩) ξ ξ'

end PinStructure

namespace HnStructure

variable {I X} {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}

def twist (ξ : HnStructure.{u} I X ρ) (φ : G ≃ₜ* G) (hφ : ∀ g, ρ (φ g) = ρ g) :
    HnStructure.{u} I X ρ :=
  have h₁ : ∀ x y, PrincipalBundle.MixingRel ρ ξ.bundle x y →
      PrincipalBundle.MixingRel ρ (ξ.bundle.twist φ) x y := by
    rintro ⟨x₁, x₂⟩ _ ⟨h, rfl⟩
    refine ⟨φ.symm h, Prod.ext ?_ ?_⟩
    · show op h⁻¹ • x₁ = op (φ (φ.symm h)⁻¹) • x₁
      rw [map_inv, ContinuousMulEquiv.apply_symm_apply]
    · show ρ h * x₂ = ρ (φ.symm h) * x₂
      rw [← hφ (φ.symm h), ContinuousMulEquiv.apply_symm_apply]
  have h₂ : ∀ x y, PrincipalBundle.MixingRel ρ (ξ.bundle.twist φ) x y →
      PrincipalBundle.MixingRel ρ ξ.bundle x y := by
    rintro ⟨x₁, x₂⟩ _ ⟨h, rfl⟩
    refine ⟨φ h, Prod.ext ?_ ?_⟩
    · let x : ξ.bundle.E := x₁
      show op (φ h⁻¹) • x = op (φ h)⁻¹ • x
      rw [map_inv]
    · show ρ h * x₂ = ρ (φ h) * x₂
      rw [hφ]
  let e : ξ.bundle.extendGroup ρ ≃ₜ (ξ.bundle.twist φ).extendGroup ρ :=
    { toFun := Quot.map id h₁
      invFun := Quot.map id h₂
      left_inv := by rintro ⟨x⟩; rfl
      right_inv := by rintro ⟨x⟩; rfl
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }
  { bundle := ξ.bundle.twist φ
    θ := ξ.θ.trans e
    proj_θ := fun b ↦ (Quot.ind (β := fun z : ξ.bundle.extendGroup ρ ↦
      PrincipalBundle.extendGroup.proj (e z) = PrincipalBundle.extendGroup.proj z)
        (fun _ ↦ rfl) (ξ.θ b)).trans (ξ.proj_θ b)
    θ_smul := fun b A ↦ (congrArg e (ξ.θ_smul b A)).trans
      (Quot.ind (β := fun z : ξ.bundle.extendGroup ρ ↦ e (z.smul A) = (e z).smul A)
        (fun _ ↦ rfl) (ξ.θ b)) }

def spinFlip (ξ : HnStructure.{u} I X ρ) (k₀ : G) (hk₀ : k₀ ∈ Subgroup.center G)
    (hρ : ρ k₀ = 1) :
    {f : ξ.bundle.E ≃ₜ ξ.bundle.E // (∀ (g : G) p, f (op g • p) = op g • f p) ∧
      (∀ p, ξ.bundle.proj (f p) = ξ.bundle.proj p) ∧
      ∀ p k, PrincipalBundle.extendGroup.mk ρ (f p, k) = PrincipalBundle.extendGroup.mk ρ (p, k)} :=
  ⟨Homeomorph.smul (op k₀), fun g p ↦ by
    change op k₀ • op g • p = op g • op k₀ • p
    rw [smul_smul, smul_smul, ← op_mul, ← op_mul, Subgroup.mem_center_iff.mp hk₀ g],
    fun p ↦ ξ.bundle.proj_smul _ p,
    fun p k ↦ (Quot.sound ⟨k₀⁻¹, Prod.ext (congrArg (fun x ↦ op x • p) (inv_inv k₀).symm)
      (by rw [map_inv, hρ, inv_one, one_mul])⟩).symm⟩

def spinFlipOfSpinLift (ξ : HnStructure.{u} I X ρ) (s : SymmetryType.SpinLift ρ.toMonoidHom)
    (hc : SymmetryType.canonicalCentralElement _ s ∈ Subgroup.center G) :=
  ξ.spinFlip (SymmetryType.canonicalCentralElement _ s) hc
    ((s.ρ_toHom (spinNegOne n)).trans (MonoidHom.mem_ker.mp (pinPlusNegOne n).2))

end HnStructure

namespace PinStructure

variable {I X} {ε : ℝ} {hε : ε = 1 ∨ ε = -1}

def spinFlip (ξ : PinStructure.{u} I X ε hε) :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε
  HnStructure.spinFlip ξ (pinNegOne Q)
    (Subgroup.mem_center_iff.mpr fun g ↦ Subtype.ext (Units.ext (by
      change ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * -1 =
        -1 * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
      rw [mul_neg_one, neg_one_mul])))
    (Subtype.ext (Matrix.ext fun i j ↦ by
      change (ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ) (equivExterior _
        (involute (-1 : CliffordAlgebra Q) * ι _ (Pi.single j 1) * -1))) i = _
      rw [map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
      change ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ)
        (changeForm changeForm.associated_neg_proof (ι _ (Pi.single j 1))) i = _
      rw [changeForm_ι, ExteriorAlgebra.ι_leftInverse, Pi.single_apply, OneMemClass.coe_one,
        Matrix.one_apply]))

end PinStructure

namespace CategoryTheory

def Functor.SatisfiesSpinStatistics {C : Type*} [Category C]
    (F : C ⥤ SuperVect ℂ) (spinFlip : ∀ Y : C, Y ⟶ Y) : Prop :=
  ∀ Y i, (F.map (spinFlip Y) : (F.obj Y : GradedObject (ZMod 2) (ModuleCat ℂ)) ⟶ F.obj Y) i =
    if i = 0 then 𝟙 ((F.obj Y : GradedObject (ZMod 2) (ModuleCat ℂ)) i)
    else -𝟙 ((F.obj Y : GradedObject (ZMod 2) (ModuleCat ℂ)) i)

end CategoryTheory

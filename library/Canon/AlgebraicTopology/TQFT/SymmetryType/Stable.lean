import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic
import Canon.Topology.VectorBundle.StringStructure


open CliffordAlgebra Matrix Bundle

noncomputable section

namespace CliffordAlgebra

abbrev pinPlus (n : ℕ) :=
  pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))

def spinOfPinPlus (n : ℕ) : Subgroup (pinPlus n) :=
  MonoidHom.eqLocus ((Units.map (involute : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
    fun _ : Fin n => (1 : ℝ)) →ₐ[ℝ] _).toMonoidHom).comp (pinPlus n).subtype) (pinPlus n).subtype

def pinPlusCover (n : ℕ) : pinPlus n →* orthogonalGroup (Fin n) ℝ :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)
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
  have key (x : (CliffordAlgebra Q)ˣ) (hx : x ∈ pinPlus n) (v : Fin n → ℝ) :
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
  have hkey (x : (CliffordAlgebra Q)ˣ) (hx : x ∈ pinPlus n) (v : Fin n → ℝ) :
      ι Q (p (involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹)) =
        involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ := by
    obtain ⟨w, hw⟩ := key x hx v; rw [hw, hp]
  have hsign (x : (CliffordAlgebra Q)ˣ) (hx : x ∈ pinPlus n) :
      involute (x : CliffordAlgebra Q) = x ∨ involute (x : CliffordAlgebra Q) = -x :=
    (Subgroup.closure_le (signedUnits Q)).mpr (by
      rintro u (rfl | ⟨v, hv, -⟩)
      · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
      · exact Or.inr (by rw [hv, involute_ι])) hx
  let T : pinPlus n → Module.End ℝ (Fin n → ℝ) := fun u =>
    p ∘ₗ LinearMap.mulRight ℝ (↑(u : (CliffordAlgebra Q)ˣ)⁻¹ : CliffordAlgebra Q) ∘ₗ
      LinearMap.mulLeft ℝ (involute ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∘ₗ ι Q
  have hT (u : pinPlus n) (v : Fin n → ℝ) : T u v = p (involute
      ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v * ↑(u : (CliffordAlgebra Q)ˣ)⁻¹) :=
    rfl
  have hQ (u : pinPlus n) (v : Fin n → ℝ) : Q (T u v) = Q v := by
    refine (algebraMap ℝ (CliffordAlgebra Q)).injective ?_
    rw [← ι_sq_scalar, hT, hkey _ u.2 v]
    rcases hsign _ u.2 with h | h <;>
      simp only [h, neg_mul, mul_neg, neg_neg, mul_assoc, Units.inv_mul_cancel_left] <;>
      rw [← mul_assoc (ι Q v), ι_sq_scalar, Algebra.left_comm, Units.mul_inv, mul_one]
  have hdot (x y : Fin n → ℝ) : QuadraticMap.polar Q x y = 2 * (x ⬝ᵥ y) := by
    simp only [QuadraticMap.polar, Q, QuadraticMap.weightedSumSquares_apply, Pi.add_apply,
      one_smul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have horth (u : pinPlus n) : LinearMap.toMatrix' (T u) ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    have h := hdot (T u (Pi.single i 1)) (T u (Pi.single j 1))
    rw [QuadraticMap.polar, ← map_add, hQ, hQ, hQ, ← QuadraticMap.polar, hdot, dotProduct_single,
      mul_one] at h
    have h2 := (mul_left_cancel₀ two_ne_zero h).symm
    rw [dotProduct, Pi.single_apply] at h2
    rw [mul_apply, one_apply]
    simp only [transpose_apply, LinearMap.toMatrix'_apply]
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
      simp only [mul_assoc]) }

end CliffordAlgebra

def EuclideanGroup.orthogonalAction (n : ℕ) :
    orthogonalGroup (Fin n) ℝ →* MulAut (Multiplicative (Fin n → ℝ)) where
  toFun A :=
    { toFun := fun v => .ofAdd ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.toAdd)
      invFun := fun v => .ofAdd (((A⁻¹ : orthogonalGroup (Fin n) ℝ) : Matrix _ _ ℝ) *ᵥ v.toAdd)
      left_inv := fun v => by
        simp only [toAdd_ofAdd, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
          Submonoid.coe_one, one_mulVec, ofAdd_toAdd]
      right_inv := fun v => by
        simp only [toAdd_ofAdd, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
          Submonoid.coe_one, one_mulVec, ofAdd_toAdd]
      map_mul' := fun v w => by simp only [toAdd_mul, mulVec_add, ofAdd_add] }
  map_one' := by
    ext v
    simp only [Submonoid.coe_one, one_mulVec, ofAdd_toAdd, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      MulAut.one_apply]
  map_mul' A B := by
    ext v
    simp only [Submonoid.coe_mul, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, MulAut.mul_apply,
      mulVec_mulVec]

abbrev EuclideanGroup (n : ℕ) :=
  Multiplicative (Fin n → ℝ) ⋊[EuclideanGroup.orthogonalAction n] orthogonalGroup (Fin n) ℝ

namespace SymmetryType

local notation "Cl⁺[" n "]" =>
  CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))

variable {n : ℕ} {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ)

def pinPullback : Subgroup (H × pinPlus n) :=
  MonoidHom.eqLocus (ρ.comp (MonoidHom.fst H (pinPlus n)))
    ((pinPlusCover n).comp (MonoidHom.snd H (pinPlus n)))

def spinPullback : Subgroup (H × pinPlus n) :=
  pinPullback ρ ⊓ (spinOfPinPlus n).comap (MonoidHom.snd H (pinPlus n))

def specialSubgroup : Subgroup H :=
  (detMonoidHom.comp ((orthogonalGroup (Fin n) ℝ).subtype.comp ρ)).ker

def specialSpinCover : Subgroup (specialSubgroup ρ × spinOfPinPlus n) :=
  MonoidHom.eqLocus (ρ.comp ((specialSubgroup ρ).subtype.comp (MonoidHom.fst _ _)))
    ((pinPlusCover n).comp ((spinOfPinPlus n).subtype.comp (MonoidHom.snd _ _)))

structure ExtendedSymmetryGroup [TopologicalSpace H] (Ĥ : Type*) [Group Ĥ] [TopologicalSpace Ĥ]
    where
  isTopologicalGroup : IsTopologicalGroup Ĥ
  j : H →* Ĥ
  isEmbedding_j : Topology.IsEmbedding j
  ρhat : Ĥ →* ℤˣ × orthogonalGroup (Fin n) ℝ
  continuous_ρhat : Continuous ρhat
  ρhat_j : ∀ h, ρhat (j h) = (1, ρ h)
  mem_range_j_iff : ∀ x, x ∈ Set.range j ↔ (ρhat x).1 = 1
  γ : Ĥ
  γ_mul_self : γ * γ = 1
  ρhat_γ : ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ (ρhat γ).1 = -1 ∧
    ((ρhat γ).2 : Matrix (Fin n) (Fin n) ℝ) = 1 - (2 : ℝ) • vecMulVec v v
  conj_ker : ∀ k, ρ k = 1 → γ * j k * γ⁻¹ = j k
  spinLift : spinOfPinPlus n →* H
  ρ_spinLift : ∀ z, ρ (spinLift z) = pinPlusCover n z
  conj_pinPullback : ∀ ξ : pinPlus n, pinPlusCover n ξ = (ρhat γ).2 → ∀ (h : H) (x : pinPlus n),
    ρ h = pinPlusCover n x → ∃ z : spinOfPinPlus n,
      (((z : pinPlus n) : Cl⁺[n]ˣ) : Cl⁺[n]) =
        ((ξ : Cl⁺[n]ˣ) : Cl⁺[n]) * involute ((x : Cl⁺[n]ˣ) : Cl⁺[n]) *
          (((ξ⁻¹ : pinPlus n) : Cl⁺[n]ˣ) : Cl⁺[n]) * (((x⁻¹ : pinPlus n) : Cl⁺[n]ˣ) : Cl⁺[n]) ∧
      γ * j h * γ⁻¹ = j (spinLift z * h)

abbrev EuclideanExtension :=
  Multiplicative (Fin n → ℝ) ⋊[(EuclideanGroup.orthogonalAction n).comp ρ] H

def toEuclideanGroup : EuclideanExtension ρ →* EuclideanGroup n :=
  SemidirectProduct.map (MonoidHom.id _) ρ fun _ => MonoidHom.ext fun _ => rfl

def euclideanSmul (g : EuclideanExtension ρ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ((ρ g.right : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + g.left.toAdd

structure PointObservableBundle [TopologicalSpace H] where
  F : Type
  [normedAddCommGroup : NormedAddCommGroup F]
  [normedSpace : NormedSpace ℂ F]
  O : (Fin n → ℝ) → Type
  [addCommGroup : ∀ x, AddCommGroup (O x)]
  [module : ∀ x, Module ℂ (O x)]
  [topologicalSpace : ∀ x, TopologicalSpace (O x)]
  [totalSpaceTopology : TopologicalSpace (TotalSpace F O)]
  [fiberBundle : FiberBundle F O]
  [vectorBundle : VectorBundle ℂ F O]
  [mulAction : MulAction (EuclideanExtension ρ) (TotalSpace F O)]
  continuous_smul : Continuous fun p : (Fin n → ℝ) × H × TotalSpace F O =>
    (⟨Multiplicative.ofAdd p.1, p.2.1⟩ : EuclideanExtension ρ) • p.2.2
  proj_smul : ∀ g (e : TotalSpace F O), (g • e).proj = euclideanSmul ρ g e.proj
  linear_smul : ∀ g x, ∃ L : O x →ₗ[ℂ] O (euclideanSmul ρ g x),
    ∀ v, g • (⟨x, v⟩ : TotalSpace F O) = ⟨_, L v⟩

end SymmetryType

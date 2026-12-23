import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary
import Canon.Lemmas.FurtherTheorems.QuantumDouble.MutationRelations

/-!
# The canonical representation of the double in the coordinates of its quantum torus

The generators of the quantum torus of the double of a feed are indexed by `I ⊕ I`.  For the
exponents in the lattice of the torus, and their real combinations, the operators of the canonical
representation multiply by the form of the torus.

## Main definitions

* `Cluster.IsQuantumDouble.torusSystem`: the operators.

## Main results

* `Cluster.IsQuantumDouble.torusSystem_mul`: their products.
* `Cluster.IsQuantumDouble.doubleMap_intCast`: the monomial part of a mutation, on exponents.
-/

open Complex QuantumTeichmuller
open scoped BoundedContinuousFunction Real

noncomputable section

namespace Cluster.IsQuantumDouble

open Feed.QuantumTorus

/-- The two families of coordinates of a vector of the double, first those of the generators `x` and
then those of the generators `b`. -/
def coordPair (I : Type*) : (I ⊕ I → ℝ) ≃ₗ[ℝ] (I → ℝ) × (I → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow I I ℝ ℝ).trans (LinearEquiv.prodComm ℝ _ _)

variable {I : Type*} [Fintype I]

/-- The operators of the canonical representation of the double of a feed, for the vectors of the
lattice of its quantum torus and their real combinations. -/
def torusSystem (f : Feed I) (ħ : ℝ) (v : I ⊕ I → ℝ) : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  f.toRationalFeed.doubleSystem ħ (coordPair I v)

variable [DecidableEq I]

omit [Fintype I] in
/-- The coordinates of the vector of a generator `b`. -/
theorem coordPair_inl (p : I) : coordPair I (Pi.single (Sum.inl p) 1) = doubleB p := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    simp [coordPair, doubleB, xFrame, Pi.single_apply]

omit [Fintype I] in
/-- The coordinates of the vector of a generator `x`. -/
theorem coordPair_inr (p : I) : coordPair I (Pi.single (Sum.inr p) 1) = doubleX p := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    simp [coordPair, doubleX, xFrame, Pi.single_apply]

/-- The form of the double in the coordinates of the quantum torus. -/
theorem doubleForm_coordPair (f : Feed I) (ħ : ℝ) (u v : I ⊕ I → ℝ) :
    doubleForm ħ f.toRationalFeed.ε (fun q => (f.toRationalFeed.d q : ℝ)) (coordPair I u)
        (coordPair I v) =
      2 * (π * (ħ / lcmD f) * ∑ a, ∑ b, u a * v b * scaledSkew (doubleFeed f) a b) := by
  have hN : I → (lcmD f : ℝ) ≠ 0 := fun p h => FurtherTheorems.QuantumDouble.scale_ne_zero f p (by
    rw [Nat.cast_eq_zero.1 h, Nat.zero_div, Nat.cast_zero])
  have hd : ∀ p, ((f.d p : ℕ) : ℝ) ≠ 0 := fun p => by exact_mod_cast (f.d_pos p).ne'
  have hNd : ∀ p, ((lcmD f / f.d p : ℕ) : ℝ) = lcmD f / f.d p := fun p =>
    Nat.cast_div (d_dvd_lcmD f p) (hd p)
  have key : (doubleForm ħ f.toRationalFeed.ε fun q => (f.toRationalFeed.d q : ℝ)).compl₁₂
      (coordPair I).toLinearMap (coordPair I).toLinearMap =
        Matrix.toBilin' (Matrix.of fun a b : I ⊕ I =>
          2 * (π * (ħ / lcmD f)) * (scaledSkew (doubleFeed f) a b : ℝ)) := by
    refine (Pi.basisFun ℝ (I ⊕ I)).ext fun a => (Pi.basisFun ℝ (I ⊕ I)).ext fun b => ?_
    simp only [Pi.basisFun_apply, LinearMap.compl₁₂_apply, Matrix.toBilin'_single, Matrix.of_apply,
      LinearEquiv.coe_coe]
    have hbx : ∀ p q, doubleForm ħ f.toRationalFeed.ε (fun q => (f.toRationalFeed.d q : ℝ))
        (doubleB p) (doubleX q) = -(if p = q then 2 * π * ħ / f.d p else 0) := fun p q => by
      simp [doubleForm, doubleX, doubleB, doublePairing_xFrame_right, Feed.toRationalFeed]
      rcases eq_or_ne p q with rfl | h
      · simp [xFrame]
      · simp [xFrame, h, Ne.symm h]
    rcases a with p | p <;> rcases b with q | q <;> have := hN p
    · rw [coordPair_inl, coordPair_inl, scaledSkew_inl_inl]
      simp [doubleForm, doubleB]
    · rw [coordPair_inl, coordPair_inr, hbx, scaledSkew_inl_inr]
      split_ifs with h
      · subst h
        rw [Int.cast_neg, Int.cast_natCast, hNd]
        field_simp
      · simp
    · rw [coordPair_inr, coordPair_inl, doubleForm_x_b, scaledSkew_inr_inl]
      split_ifs with h
      · subst h
        rw [Int.cast_natCast, hNd]
        simp only [Feed.toRationalFeed, Rat.cast_natCast]
        field_simp
      · simp
    · rw [coordPair_inr, coordPair_inr, doubleForm_x_x, scaledSkew_inr_inr, scaledSkew]
      rw [Int.cast_mul, Int.cast_natCast, hNd]
      simp only [Feed.toRationalFeed, Rat.cast_natCast]
      field_simp
  have h := LinearMap.congr_fun₂ key u v
  rw [LinearMap.compl₁₂_apply, Matrix.toBilin'_apply, LinearEquiv.coe_coe] at h
  rw [h]
  simp only [Finset.mul_sum, Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The operators multiply by the rule of the quantum torus of the double. -/
theorem torusSystem_mul (f : Feed I) (ħ : ℝ) (u v : I ⊕ I → ℝ) :
    torusSystem f ħ u * torusSystem f ħ v =
      cexp ((-(π * (ħ / lcmD f) * ∑ a, ∑ b, u a * v b * scaledSkew (doubleFeed f) a b) : ℝ) *
        Complex.I) •
        torusSystem f ħ (u + v) := by
  rw [torusSystem, torusSystem, (f.toRationalFeed.weylSystem_doubleSystem ħ).map_mul,
    doubleForm_coordPair, torusSystem, map_add]
  congr 4
  ring

/-- The monomial part of a mutation on the integer vectors. -/
theorem doubleMap_intCast (f : Feed I) (k : I) (m : I ⊕ I → ℤ) :
    doubleMap f.ε k (coordPair I fun a => m a) = coordPair I fun a => latticeMap f.ε k m a := by
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · change Fintype.linearCombination ℝ (frameMutation f.ε k xFrame)
      (fun i => (m (Sum.inr i) : ℝ)) r = ((latticeMap f.ε k m (Sum.inr r) : ℤ) : ℝ)
    have h : ∀ i, frameMutation f.ε k xFrame i r =
        (Pi.single i 1 : I → ℝ) r + coeffX f.ε k i * if r = k then 1 else 0 := fun i => by
      rcases eq_or_ne i k with rfl | hi
      · rw [frameMutation_self, coeffX_self]
        simp [xFrame, Pi.single_apply]
        split_ifs <;> norm_num
      · rw [frameMutation_of_ne _ hi, coeffX_of_ne _ hi]
        simp [xFrame, Pi.single_apply]
    rw [Fintype.linearCombination_apply, Finset.sum_apply, latticeMap_apply_inr]
    simp only [Pi.smul_apply, h, smul_eq_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> simp [mul_comm]
  · change Fintype.linearCombination ℝ (dualFrameMutation f.ε k)
      (fun i => (m (Sum.inl i) : ℝ)) r = ((latticeMap f.ε k m (Sum.inl r) : ℤ) : ℝ)
    rw [linearCombination_dualFrameMutation, latticeMap_apply_inl, coeffB]
    rcases eq_or_ne r k with rfl | h
    · simp [ε_self]
      ring
    · simp [h]

/-- The monomial part of a mutation is an involution. -/
theorem doubleMap_doubleMap (f : Feed I) (k : I) (v : (I → ℝ) × (I → ℝ)) :
    doubleMap f.ε k (doubleMap f.ε k v) = v := by
  obtain ⟨w, rfl⟩ := (coordPair I).surjective v
  refine LinearMap.congr_fun (f := doubleMap f.ε k ∘ₗ doubleMap f.ε k ∘ₗ (coordPair I).toLinearMap)
    (g := (coordPair I).toLinearMap) ((Pi.basisFun ℝ (I ⊕ I)).ext fun a => ?_) w
  have h : (Pi.single a 1 : I ⊕ I → ℝ) = fun b => ((Pi.single a 1 : I ⊕ I → ℤ) b : ℝ) :=
    funext fun b => by rcases eq_or_ne b a with rfl | h <;> simp [*]
  rw [Pi.basisFun_apply, h]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, doubleMap_intCast]
  rw [show latticeMap f.ε k (latticeMap f.ε k (Pi.single a 1)) = Pi.single a 1 from
    latticeFun_latticeFun ..]

/-- The scaled groups of the canonical representation. -/
theorem unitaryGroup_torusSystem (f : Feed I) (ħ : ℝ) (v : I ⊕ I → ℝ) (s : ℝ) :
    UnitaryGroup fun τ : ℝ => torusSystem f ħ (s • τ • v) := by
  simp only [torusSystem, smul_comm s, map_smul]
  exact (f.toRationalFeed.weylSystem_doubleSystem ħ).group (s • coordPair I v)

/-- The functional calculus of the scaled groups. -/
theorem calculus_unitaryGroup_torusSystem (f : Feed I) (ħ : ℝ) (v : I ⊕ I → ℝ) (s : ℝ)
    (φ : ℝ →ᵇ ℂ) : (unitaryGroup_torusSystem f ħ v s).calculus φ =
      ((f.toRationalFeed.weylSystem_doubleSystem ħ).group (coordPair I v)).calculus
        (φ.compContinuous ⟨fun y => s * y, by fun_prop⟩) := by
  refine Eq.trans ?_ ((f.toRationalFeed.weylSystem_doubleSystem ħ).calculus_smul_vector s _ φ)
  refine ContinuousLinearMap.ext fun x => ?_
  simpa using (unitaryGroup_torusSystem f ħ v s).intertwine_calculus
    ((f.toRationalFeed.weylSystem_doubleSystem ħ).group (s • coordPair I v)) 1
    (fun τ y => by simp only [torusSystem, smul_comm s, map_smul, one_apply_eq_self]) φ x

omit [DecidableEq I] in
/-- The form of the double of a feed. -/
theorem torusForm_apply (f : Feed I) (a b : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm a b = ∑ p, ∑ q, scaledSkew (doubleFeed f) p q * (a p * b q) := by
  have h : (doubleFeed f).torusForm a b =
      @TorusModel.form _ inferInstance (Matrix.of (scaledSkew (doubleFeed f))) a b := by
    unfold Feed.torusForm
    congr!
  rw [h, TorusModel.form_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

end Cluster.IsQuantumDouble

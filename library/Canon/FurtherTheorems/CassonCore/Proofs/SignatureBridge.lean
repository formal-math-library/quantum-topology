/-
Meyer's signature of a closed surface in the word model.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedSignature
import Canon.Lemmas.Surface.CoreCocycleBasis
import Canon.FurtherTheorems.CassonCore.Proofs.CrossedTwist

/-!
# Meyer's signature in a marking of a closed surface

A marking of a closed surface identifies the classes of the words with the first homology,
equivariantly.  The intersection form of a symplectic basis pulls back to an invariant form, a
multiple of the standard one by a unit.  So Meyer's signature of two mapping classes is that of
their automorphisms, up to a sign that does not depend on them.

## Main results

* `FurtherTheorems.CassonCore.exists_classEquiv`: the first homology in coordinates.
* `FurtherTheorems.CassonCore.exists_homologySignature_eq`: the signature.
-/

open Matrix Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.MoritaCore

variable {g : ℕ} {S : Type} [TopologicalSpace S] {x₀ : S}
  {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x₀}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- **The classes of the words are coordinates of the first homology**, if it has the rank of a
surface of genus `g`. -/
theorem exists_classEquiv [PathConnectedSpace S] (hsurj : Surjective η)
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :
    ∃ e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) ≃ₗ[ℤ] Vec g,
      ∀ z, e (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
        (Additive.ofMul (η z))) = cl z := by
  let L : FreeGroup (Fin g ⊕ Fin g) → Vec g := fun z => b.equivFun
    (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul (η z)))
  let F : Vec g →ₗ[ℤ] Vec g := Fintype.linearCombination ℤ fun a => L (FreeGroup.of a)
  have hF : ∀ z, F (cl z) = L z := fun z => (eq_sum_of_additive L
    (fun y z => by simp only [L]; rw [map_mul, ofMul_mul, map_add, map_add]) z).symm
  have hF' : Surjective F := fun v => by
    obtain ⟨y, hy⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
      (b.equivFun.symm v)
    obtain ⟨z, hz⟩ := hsurj y.toMul
    refine ⟨cl z, (hF z).trans ((LinearEquiv.eq_symm_apply _).1 (Eq.trans ?_ hy))⟩
    exact congrArg (fun y => Hurewicz.loopClass _ x₀ (Additive.ofMul y)) hz
  refine ⟨b.equivFun.trans (LinearEquiv.ofBijective F
    ⟨OrzechProperty.injective_of_surjective_endomorphism F hF', hF'⟩).symm, fun z => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  exact (hF z).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S)}

/-- **Meyer's signature in the word model**: in a symplectic basis it is that of the automorphisms,
up to a sign, which is that of the intersection form in the marking. -/
theorem exists_homologySignature_eq [PathConnectedSpace S] (hg : 1 ≤ g) (hsurj : Surjective η)
    (hind : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
      Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g))
    (hb : Surface.IsSymplecticBasis o b) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ (∀ α β, Surface.HomeoMod.homologySignature o b
      (Surface.Mod.toHomeoMod o ∅ (Φ α), Surface.Mod.toHomeoMod o ∅ (Φ β)) = c * sigma α β) ∧
      ∀ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q → ∀ y z,
        Q (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul (η y)))
          (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul (η z))) =
        c * omega (cl y) (cl z) := by
  classical
  have hsymp := fun φ => Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb
    (P := (∅ : Set S)) φ
  obtain ⟨e, he⟩ := exists_classEquiv hsurj b
  let f : Vec g ≃ₗ[ℤ] Vec g := e.symm.trans b.equivFun
  let P := LinearMap.toMatrix' f.toLinearMap
  let P' := LinearMap.toMatrix' f.symm.toLinearMap
  have hP' : P * P' = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have hP : ∀ z, P *ᵥ cl z = b.equivFun (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ))
      x₀ (Additive.ofMul (η z))) := fun z => by
    rw [LinearMap.toMatrix'_mulVec, ← he, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  let N : wordStabilizer g → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun α =>
    LinearMap.toMatrix b b (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ (Φ α)))
  have hN : ∀ α, N α * P = P * classMatrix (α : Aut g) := fun α => by
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← cl_of, hP, ← cl_apply, hP]
    exact (LinearMap.toMatrix_mulVec_repr b b _ _).trans
      (congrArg b.equivFun (homologyAction_loopClass hind α (FreeGroup.of a)))
  -- the pulled back form is invariant, so a multiple of the standard one
  let K := Pᵀ * Matrix.J (Fin g) ℤ * P
  obtain ⟨c, hc⟩ := eq_smul_J_of_invariant hg (K := K)
    (by simp [K, Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_assoc]) fun α => by
      calc (classMatrix (α : Aut g))ᵀ * K * classMatrix (α : Aut g)
          = (P * classMatrix (α : Aut g))ᵀ * Matrix.J (Fin g) ℤ *
              (P * classMatrix (α : Aut g)) := by
            simp only [K, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Pᵀ * ((N α)ᵀ * Matrix.J (Fin g) ℤ * N α) * P := by
            simp only [← hN, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = K := by rw [SymplecticGroup.mem_iff'.1 (hsymp _)]
  have hcu : IsUnit c := by
    have h : c • (P'ᵀ * Matrix.J (Fin g) ℤ * P') = Matrix.J (Fin g) ℤ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hc]
      simp only [K, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hP']
      rw [Matrix.mul_assoc _ P P', hP', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have h' := congrFun (congrFun h (.inl ⟨0, by omega⟩)) (.inr ⟨0, by omega⟩)
    exact isUnit_of_mul_isUnit_left (y := (P'ᵀ * Matrix.J (Fin g) ℤ * P') (.inl ⟨0, by omega⟩)
      (.inr ⟨0, by omega⟩)) (by rw [← smul_eq_mul, ← Matrix.smul_apply, h]; simp [Matrix.J])
  obtain ⟨u, hu⟩ : IsUnit (P.map (Int.castRingHom ℝ)) :=
    (IsUnit.of_mul_eq_one _ hP').map (Int.castRingHom ℝ).mapMatrix
  refine ⟨c, Int.isUnit_iff.1 hcu, fun α β => ?_, fun Q hQ y z => ?_⟩
  rotate_left
  · obtain ⟨Q', hQ', hQb⟩ := hb
    obtain rfl := Surface.isHomologyIntersectionForm_eq hQ hQ'
    have hJ : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ :=
      Matrix.ext fun i j => (LinearMap.BilinForm.toMatrix_apply _ _ _ _).trans (hQb i j)
    rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b, hJ, ← b.equivFun_apply,
      ← b.equivFun_apply, ← hP, ← hP, omega_eq_dotProduct, omegaMatrix, Matrix.mulVec_mulVec,
      ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.neg_mul,
      Matrix.mul_neg, ← Matrix.mul_assoc, show Pᵀ * Matrix.J (Fin g) ℤ * P = _ from hc, ← smul_neg,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Surface.meyerSignature_eq_meyerFormSig hsymp]
  refine meyerFormSig_transport (Matrix.linearEquivHom _ u) (Int.isUnit_iff.1 hcu) (fun v w => ?_)
    (fun v => ?_) fun v => ?_
  · have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
    simp only [Matrix.linearEquivHom_apply, hu, Matrix.meyerSymplecticForm,
      Matrix.toBilin'_apply', dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_mulVec]
    rw [← hJ, ← Matrix.transpose_map, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.mul_assoc, show Pᵀ * Matrix.J (Fin g) ℤ * P = _ from hc,
      Matrix.map_smul' _ c _ (map_mul (Int.castRingHom ℝ)), ← smul_neg, Matrix.vecMul_smul,
      smul_dotProduct]
    simp
  all_goals
    show ((N _).map (Int.castRingHom ℝ)) *ᵥ ((u : Matrix _ _ ℝ) *ᵥ v) =
      (u : Matrix _ _ ℝ) *ᵥ ((classMatrix _).map (Int.castRingHom ℝ) *ᵥ v)
    rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hN]
    rfl

end FurtherTheorems.CassonCore

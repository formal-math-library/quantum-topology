import Canon.Lemmas.QuantumAffine.Borel.PrefundamentalTwist
import Canon.Lemmas.QuantumAffine.Borel.TensorModule
import Canon.Lemmas.QuantumAffine.CategoryO.Coproduct
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Twists and tensor products of modules over the Borel algebra

Frenkel and Hernandez twist a module by pulling it back along the automorphism `τ_a`, and form
tensor products by the coproduct of the Borel algebra. The library describes both by the action of
the generators.

## Main results

* `Checks.QuantumAffine.Borel.isGradingTwist_iff`: the twist is the pullback along `τ_a`.
* `Checks.QuantumAffine.Borel.exists_coproduct`: tensor products are formed by a coproduct.
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.CategoryO TensorProduct
open scoped ModuleCat

namespace Checks.QuantumAffine.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A subalgebra with the generators is the Borel algebra. -/
theorem eq_top_of_generators_mem {S : Subalgebra ℂ (borel C q)} (hk : ∀ s i, Borel.k C q s i ∈ S)
    (he : ∀ i, Borel.e C q i ∈ S)
    (h0 : ∀ l j (h : IsHighestRootPath C l j), eZeroBorel (q := q) h ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 fun b _ => ?_
  have hle : borel C q ≤ S.map (borel C q).val := Algebra.adjoin_le <| by
    rintro _ (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hlj, rfl⟩)
    exacts [⟨_, hk s i, rfl⟩, ⟨_, he i, rfl⟩, ⟨_, h0 l j hlj, rfl⟩]
  obtain ⟨c, hc, h⟩ := hle b.2
  exact Subtype.val_injective h ▸ hc

/-- The condition on the generators is one on all elements of the Borel algebra. -/
theorem isGradingTwist_iff_forall (a : ℂˣ) (M N : ModuleCat.{0} (borel C q)) :
    Borel.IsGradingTwist C q a M N ↔
      ∃ φ : M ≃ₗ[ℂ] N, ∀ (b : borel C q) (v : M), φ (gradingTwist C q a b • v) = b • φ v := by
  have h0 : ∀ l j (h : IsHighestRootPath C l j),
      gradingTwist C q a (eZeroBorel h) = (a : ℂ) • eZeroBorel h := fun l j h =>
    Subtype.ext (scale_toLoop_eZero a l j)
  refine exists_congr fun φ => ⟨fun hφ b v => ?_, fun hφ v => ⟨fun s i => ?_, fun i => ?_, ?_⟩⟩
  · let S : Subalgebra ℂ (borel C q) := AlgHom.equalizer
      ((φ.conjAlgEquiv ℂ).toAlgHom.comp ((Algebra.lsmul ℂ ℂ M).comp (gradingTwist C q a)))
      (Algebra.lsmul ℂ ℂ N)
    have hS : ∀ {b}, b ∈ S ↔ ∀ v, φ (gradingTwist C q a b • v) = b • φ v := fun {b} => by
      refine LinearMap.ext_iff.trans (φ.surjective.forall.trans (forall_congr' fun v => ?_))
      simp
    refine hS.1 ?_ v
    rw [eq_top_of_generators_mem (S := S) (fun s i => hS.2 fun v => ?_) (fun i => hS.2 fun v => ?_)
      fun l j h => hS.2 fun v => ?_]
    · trivial
    · rw [gradingTwist_k, (hφ v).1]
    · rw [gradingTwist_e, (hφ v).2.1]
    · rw [h0, smul_assoc, map_smul]
      exact (hφ v).2.2 l j h
  · rw [← hφ, gradingTwist_k]
  · rw [← hφ, gradingTwist_e]
  · intro l j h
    have h' := hφ (eZeroBorel h) v
    rw [h0, smul_assoc, map_smul] at h'
    exact h'

/-- **The twist `M(a)`** is the pullback of `M` along `τ_a`, which multiplies `x^±_{i,r}` by
`a ^ r`. -/
theorem isGradingTwist_iff (a : ℂˣ) (M N : ModuleCat.{0} (borel C q)) :
    Borel.IsGradingTwist C q a M N ↔
      Nonempty ((ModuleCat.restrictScalars (gradingTwist C q a).toRingHom).obj M ≅ N) := by
  rw [isGradingTwist_iff_forall]
  constructor
  · rintro ⟨φ, hφ⟩
    let e : (ModuleCat.restrictScalars (gradingTwist C q a).toRingHom).obj M ≃ₗ[borel C q] N :=
      { toFun := fun v => φ v
        invFun := fun w => φ.symm w
        map_add' := fun v w => φ.map_add v w
        map_smul' := fun b v => hφ b v
        left_inv := φ.left_inv
        right_inv := φ.right_inv }
    exact ⟨e.toModuleIso⟩
  · rintro ⟨i⟩
    let e := i.toLinearEquiv
    have hc : ∀ (c : ℂ) (v : M), e (c • v) = c • e v := fun c v => by
      have h : e (gradingTwist C q a (algebraMap ℂ (borel C q) c) • v) =
        algebraMap ℂ (borel C q) c • e v := e.map_smul (algebraMap ℂ (borel C q) c) v
      rwa [AlgHom.commutes, algebraMap_smul, algebraMap_smul] at h
    exact ⟨{ toFun := fun v => e v
             invFun := fun w => e.symm w
             map_add' := fun v w => e.map_add v w
             map_smul' := hc
             left_inv := e.left_inv
             right_inv := e.right_inv }, fun b v => e.map_smul b v⟩

/-- Algebra morphisms out of the Borel algebra are equal if they agree on the generators. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A] {f g : borel C q →ₐ[ℂ] A}
    (hk : ∀ s i, f (Borel.k C q s i) = g (Borel.k C q s i))
    (he : ∀ i, f (Borel.e C q i) = g (Borel.e C q i))
    (h0 : ∀ l j (h : IsHighestRootPath C l j), f (eZeroBorel h) = g (eZeroBorel h)) : f = g :=
  AlgHom.ext fun b => (eq_top_of_generators_mem (S := AlgHom.equalizer f g) hk he h0).ge
    (Algebra.mem_top (x := b))

/-- **Tensor products** of two modules are formed by the coproduct of the Borel algebra. -/
theorem exists_coproduct (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) : ∃ Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q,
      (∀ s i, Δ (Borel.k C q s i) = Borel.k C q s i ⊗ₜ Borel.k C q s i) ∧
      (∀ i, Δ (Borel.e C q i) = Borel.e C q i ⊗ₜ 1 + Borel.k C q 1 i ⊗ₜ Borel.e C q i) ∧
      (∀ l j (h : IsHighestRootPath C l j), Δ (eZeroBorel h) =
        eZeroBorel h ⊗ₜ 1 + Borel.kZero C q 1 ⊗ₜ eZeroBorel h) ∧
      ∀ (M : Fin 2 → ModuleCat.{0} (borel C q)) (T : ModuleCat.{0} (borel C q)),
        Borel.IsTensorProduct C q M T ↔ ∃ φ : M 0 ⊗[ℂ] M 1 ≃ₗ[ℂ] T,
          ∀ b x, b • φ x = φ (Hopf.extTensorRep (Algebra.lsmul ℂ ℂ (M 0)) (Algebra.lsmul ℂ ℂ (M 1))
            (Δ b) x) := by
  obtain ⟨Δ, hk, he, h0⟩ := Loop.exists_comulBorel hC hind hq
  refine ⟨Δ, hk, he, h0, fun M T => ?_⟩
  let ψ : M 0 ⊗[ℂ] M 1 ≃ₗ[ℂ] ⨂[ℂ] r, M r :=
    (TensorProduct.congr (LinearEquiv.refl ℂ (M 0)) (PiTensorProduct.subsingletonEquiv
      (s := fun r : Fin 1 => (M r.succ : Type)) 0).symm).trans (Loop.piConsEquiv fun r => M r)
  let ρ : borel C q ⊗[ℂ] borel C q →ₐ[ℂ] Module.End ℂ (M 0 ⊗[ℂ] M 1) :=
    Hopf.extTensorRep (Algebra.lsmul ℂ ℂ (M 0)) (Algebra.lsmul ℂ ℂ (M 1))
  have hρ : ∀ (a b : borel C q) (x : M 0) (y : M 1), ρ (a ⊗ₜ b) (x ⊗ₜ y) = (a • x) ⊗ₜ (b • y) :=
    fun _ _ _ _ => rfl
  have hψ : ∀ v : (r : Fin 2) → M r, PiTensorProduct.tprod ℂ v = ψ (v 0 ⊗ₜ v 1) := fun v =>
    ψ.symm_apply_eq.1 (by simp [ψ, Loop.piConsEquiv_symm_tprod])
  have hsum : ∀ (φ : (⨂[ℂ] r, M r) ≃ₗ[ℂ] T) (a k : borel C q) (v : (r : Fin 2) → M r),
      (∑ r, φ (PiTensorProduct.tprod ℂ fun t =>
        if t < r then k • v t else if t = r then a • v t else v t)) =
      φ (ψ (ρ (a ⊗ₜ 1 + k ⊗ₜ a) (v 0 ⊗ₜ v 1))) := fun φ a k v => by
    simp [hψ, hρ, Fin.sum_univ_two]
  constructor
  · rintro ⟨φ, hφ⟩
    let φ' := ψ.trans φ
    have hfg : (φ'.symm.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lsmul ℂ ℂ T) = ρ.comp Δ := by
      refine algHom_ext (fun s i => ?_) (fun i => ?_) fun l j h => ?_
      all_goals
        refine TensorProduct.ext' fun x y => φ'.symm_apply_eq.2 ?_
        have hv := hφ (Fin.cons x (Fin.cons y finZeroElim))
        simp only [hsum] at hv
        simp only [hψ] at hv
      · exact (hv.1 s i).trans (by simp [φ', hk, hρ])
      · exact (hv.2.1 i).trans (by simp [φ', he])
      · exact (hv.2.2 l j h).trans (congrArg (fun d => φ' (ρ d (x ⊗ₜ y))) (h0 l j h).symm)
    refine ⟨φ', fun b x => ?_⟩
    have h := LinearMap.congr_fun (DFunLike.congr_fun hfg b) x
    exact φ'.symm_apply_eq.1 h
  · rintro ⟨φ, hφ : ∀ b x, b • φ x = φ (ρ (Δ b) x)⟩
    refine ⟨ψ.symm.trans φ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
    · rw [hψ, hψ, ← hρ, ← hk]
      simp [hφ]
    · rw [hsum, hψ, ← he]
      simp [hφ]
    · rw [hsum, hψ, ← h0 l j h]
      simp [hφ]

end Checks.QuantumAffine.Borel

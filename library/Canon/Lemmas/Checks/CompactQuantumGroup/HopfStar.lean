import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.QuantumGroup.Woronowicz
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Hopf `*`-subalgebras of a compact quantum group

A Hopf `*`-algebra is a Hopf algebra over `ℂ` with the involution of a `*`-algebra such that the
comultiplication is a `*`-homomorphism. Bichon, De Rijdt and Vaes use the notion for the
coefficients of a compact quantum group `(A, Δ)`, with the restriction of `Δ`.

* `Checks.CompactQuantumGroup.isHopfStarSubalgebra_iff`: a `*`-subalgebra of `A` satisfies
  `CompactMatrixQuantumGroup.IsHopfStarSubalgebra` exactly when it is a Hopf `*`-algebra, in
  Mathlib's sense of a Hopf algebra, for the restriction of `Δ`.
* `Checks.CompactQuantumGroup.counit_star`: the counit is then a `*`-homomorphism.
* `Checks.CompactQuantumGroup.antipode_star_antipode_star`: `S (S (x*)*) = x` for the antipode `S`.
-/

noncomputable section

open CStarMinTensor CompactMatrixQuantumGroup Coalgebra HopfAlgebra WithConv
open scoped TensorProduct

universe u

namespace Checks.CompactQuantumGroup

section HopfStar

variable {H : Type*} [Ring H] [StarRing H] [HopfAlgebra ℂ H] [StarModule ℂ H]
  (hstar : ∀ x : H, comul (R := ℂ) (star x) = star (comul (R := ℂ) x))
include hstar

/-- The adjoints of the summands of a comultiplication are those of the adjoint. -/
theorem comul_star_eq_sum {ι : Type*} {x : H} {s : Finset ι} {f g : ι → H}
    (h : ∑ i ∈ s, f i ⊗ₜ[ℂ] g i = comul (R := ℂ) x) :
    ∑ i ∈ s, star (f i) ⊗ₜ[ℂ] star (g i) = comul (R := ℂ) (star x) := by
  rw [hstar, ← h, star_sum]
  rfl

/-- The counit of a Hopf `*`-algebra commutes with the involution. -/
theorem counit_star (x : H) : counit (R := ℂ) (star x) = star (counit (R := ℂ) x) := by
  let r := ℛ ℂ x
  have h : ∑ i ∈ r.index, counit (R := ℂ) (r.right i) • r.left i = x := by
    have h := congrArg (TensorProduct.rid ℂ H) (sum_tmul_counit_eq r)
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h
  have h1 := congrArg (fun y ↦ counit (R := ℂ) (star y)) h
  have h2 := congrArg (fun y ↦ star (counit (R := ℂ) (star y)))
    (sum_counit_smul (R := ℂ) ⟨r.index, _, _, comul_star_eq_sum hstar r.eq⟩)
  simp only [star_sum, star_smul, star_star, map_sum, map_smul, smul_eq_mul, star_mul'] at h1 h2
  rw [← h1, ← h2]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The antipode of a Hopf `*`-algebra, composed with the involution, is an involution. -/
theorem antipode_star_antipode_star (x : H) :
    antipode ℂ (star (antipode ℂ (star x))) = x := by
  let T : H →ₗ[ℂ] H :=
    { toFun x := star (antipode ℂ (star x))
      map_add' := by simp
      map_smul' := by simp }
  have h1 : toConv (antipode ℂ ∘ₗ T) * toConv (antipode ℂ (A := H)) = 1 := by
    ext x
    let r := ℛ ℂ x
    have h := congrArg star (sum_antipode_mul_eq_algebraMap_counit (R := ℂ)
      ⟨r.index, _, _, comul_star_eq_sum hstar r.eq⟩)
    rw [r.convMul_apply]
    simp only [star_sum, star_mul, star_star, ← algebraMap_star_comm, counit_star hstar] at h
    have h2 := congrArg (antipode ℂ) h
    simp only [map_sum, antipode_mul_antidistrib] at h2
    simpa [T, Algebra.algebraMap_eq_smul_one] using h2
  have h2 := left_inv_eq_right_inv h1 (LinearMap.antipode_mul_id (R := ℂ) (C := H))
  exact LinearMap.congr_fun (congrArg ofConv h2) x

end HopfStar

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- A `*`-subalgebra is a Hopf `*`-subalgebra exactly when it is the image of a Hopf `*`-algebra
under an injective `*`-homomorphism that takes the comultiplication to `Δ`. -/
theorem isHopfStarSubalgebra_iff (S : StarSubalgebra ℂ A) :
    IsHopfStarSubalgebra Δ S ↔ ∃ (H : Type u) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H)
      (_ : StarModule ℂ H) (ι : H →⋆ₐ[ℂ] A), Function.Injective ι ∧ Set.range ι = S ∧
      (∀ x : H, (comul : H →ₗ[ℂ] H ⊗[ℂ] H) (star x) = star ((comul : H →ₗ[ℂ] H ⊗[ℂ] H) x)) ∧
      ∀ x : H, ofAlgTensor A A (TensorProduct.map ι.toAlgHom.toLinearMap ι.toAlgHom.toLinearMap
        ((comul : H →ₗ[ℂ] H ⊗[ℂ] H) x)) = Δ (ι x) := by
  constructor
  · rintro ⟨-, δ, ε, σ, h1, h2, h3, h4, h5, h6⟩
    let hopf : HopfAlgebra ℂ S :=
      { comul := δ.toAlgHom.toLinearMap
        counit := ε.toLinearMap
        coassoc := h2
        rTensor_counit_comp_comul := h3
        lTensor_counit_comp_comul := h4
        counit_one := map_one ε
        mul_compr₂_counit := by ext; exact map_mul ε _ _
        comul_one := map_one δ
        mul_compr₂_comul := by ext; exact map_mul δ _ _
        antipode := σ
        mul_antipode_rTensor_comul := h5
        mul_antipode_lTensor_comul := h6 }
    exact ⟨S, inferInstance, inferInstance, hopf, inferInstance, S.subtype, Subtype.val_injective,
      Subtype.range_coe, map_star δ, h1⟩
  · rintro ⟨H, _, _, _, _, ι, hι, hS, hstar, hΔ⟩
    have hmem (x : H) : ι x ∈ S := hS.subset (Set.mem_range_self x)
    let e : H ≃⋆ₐ[ℂ] S := StarAlgEquiv.ofBijective (ι.codRestrict S hmem)
      ⟨fun x y h ↦ hι (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ : y ∈ Set.range ι := hS ▸ hy
        exact ⟨x, rfl⟩⟩
    let L : H →ₐ[ℂ] S := (e : H →⋆ₐ[ℂ] S).toAlgHom
    let M : S →ₐ[ℂ] H := (e.symm : S →⋆ₐ[ℂ] H).toAlgHom
    have hML (x : H) : M (L x) = x := e.symm_apply_apply x
    have hL : Function.Surjective L := e.surjective
    let δ : S →⋆ₐ[ℂ] S ⊗[ℂ] S :=
      { __ := (Algebra.TensorProduct.map L L).comp ((Bialgebra.comulAlgHom ℂ H).comp M)
        map_star' x := by
          change Algebra.TensorProduct.map L L (comul (R := ℂ) (e.symm (star x))) = _
          rw [map_star, hstar]
          change _ = star (Algebra.TensorProduct.map L L (comul (R := ℂ) (e.symm x)))
          induction comul (R := ℂ) (e.symm x) using TensorProduct.induction_on with
          | zero => simp
          | tmul y z => exact congrArg₂ (· ⊗ₜ[ℂ] ·) (map_star e y) (map_star e z)
          | add y z hy hz => simp only [star_add, map_add, hy, hz] }
    have hδ (x : H) : δ (L x) = Algebra.TensorProduct.map L L (comul (R := ℂ) x) :=
      congrArg (fun y ↦ Algebra.TensorProduct.map L L (comul (R := ℂ) y)) (hML x)
    have hε : ((Bialgebra.counitAlgHom ℂ H).comp M).toLinearMap ∘ₗ L.toLinearMap = counit :=
      LinearMap.ext fun x ↦ congrArg (counit (R := ℂ)) (hML x)
    have hσ : (L.toLinearMap ∘ₗ antipode ℂ ∘ₗ M.toLinearMap) ∘ₗ L.toLinearMap =
        L.toLinearMap ∘ₗ antipode ℂ := LinearMap.ext fun x ↦ congrArg (L ∘ antipode ℂ) (hML x)
    have hmul (z : H ⊗[ℂ] H) :
        LinearMap.mul' ℂ S (TensorProduct.map L.toLinearMap L.toLinearMap z) =
          L (LinearMap.mul' ℂ H z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul y z => exact (map_mul L y z).symm
      | add y z hy hz => simp only [map_add, hy, hz]
    refine ⟨ofAlgTensor_injective.comp
      (TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective),
      δ, (Bialgebra.counitAlgHom ℂ H).comp M,
      L.toLinearMap ∘ₗ antipode ℂ ∘ₗ M.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨x, rfl⟩ := hL x
      rw [hδ]
      refine Eq.trans ?_ (hΔ x)
      congr 1
      exact LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _).symm (comul (R := ℂ) x)
    all_goals
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := hL x
      simp only [LinearMap.comp_apply]
      rw [show δ.toAlgHom.toLinearMap (L x) =
        TensorProduct.map L.toLinearMap L.toLinearMap (comul (R := ℂ) x) from hδ x]
    · have hc : δ.toAlgHom.toLinearMap ∘ₗ L.toLinearMap =
          TensorProduct.map L.toLinearMap L.toLinearMap ∘ₗ comul := LinearMap.ext fun x ↦ hδ x
      rw [LinearMap.rTensor_map, LinearMap.lTensor_map, hc, ← LinearMap.map_rTensor,
        ← LinearMap.map_lTensor, LinearEquiv.coe_coe, ← TensorProduct.map_map_assoc,
        coassoc_apply]
    · rw [LinearMap.rTensor_map, hε, ← LinearMap.id_comp counit, ← LinearMap.map_rTensor,
        rTensor_counit_comul]
      rfl
    · rw [LinearMap.lTensor_map, hε, ← LinearMap.id_comp counit, ← LinearMap.map_lTensor,
        lTensor_counit_comul]
      rfl
    · rw [LinearMap.rTensor_map, hσ, ← LinearMap.map_rTensor, hmul,
        mul_antipode_rTensor_comul_apply]
      exact (L.commutes _).trans (congrArg (algebraMap ℂ S) (LinearMap.congr_fun hε x).symm)
    · rw [LinearMap.lTensor_map, hσ, ← LinearMap.map_lTensor, hmul,
        mul_antipode_lTensor_comul_apply]
      exact (L.commutes _).trans (congrArg (algebraMap ℂ S) (LinearMap.congr_fun hε x).symm)

end Checks.CompactQuantumGroup

end

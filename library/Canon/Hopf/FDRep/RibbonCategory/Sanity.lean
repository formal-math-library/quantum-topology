import Canon.Hopf.FDRep.RibbonCategory
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.TwistReconstruction
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the ribbon category of a ribbon Hopf algebra

The braiding of the ribbon category of `(A, R, v)` is computed on pure tensors from a
decomposition `R = ∑ αᵢ ⊗ βᵢ`; it is a morphism for the action through the coproduct, on the
regular representation it gives `R` back, and the double braiding is the action of the
monodromy `R₂₁ R`.  The twist acts on every representation as `v⁻¹`: on the regular
representation it sends `1` to `v⁻¹`, on the unit object it is the identity, on a dual it is the
transpose, and on a tensor product it is `(v⁻¹ ⊗ v⁻¹) R₂₁ R`, the balancing axiom.  The duals
are read with the twist: the twist of the dual sends `a • φ` to `φ ∘ (S a) v⁻¹`, the action
being through the antipode; the evaluation `φ ⊗ m ↦ φ m` sends `θ φ ⊗ m` to `φ (v⁻¹ m)`; and
the coevaluation `1 ↦ ∑ bᵢ ⊗ bᵢ*`, followed by the twist, gives `∑ v⁻¹ bᵢ ⊗ bᵢ*`.  The trace and
the dimension of this ribbon category are the quantum trace and the quantum dimension at the
balancing element `u v⁻¹`.  The braiding is that of `Hopf.FDRep.braidedCategory` and the twist
that of `Hopf.FDRep.ribbonTwist`.  For `R = 1 ⊗ 1` and `v = 1` the braiding is the flip and the
twist the identity.

For a finite-dimensional Hopf algebra with universal R-matrix `R` every ribbon structure on the
representations braided by `R` is that of the ribbon category of exactly one ribbon element.

The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for a root `ζ` of
`X² + X + 1`, and its Drinfeld element as ribbon element: the twist multiplies an eigenvector of
`g` of eigenvalue `ζ` by `ζ`; the braiding is not symmetric, and the inverse of the twist is not
a twist for it.  Over the field with seven elements, with `ζ = 2`, the twist is computed on an
explicit eigenvector of the regular representation.  The double of the algebra of a finite group
is a further example.
-/

namespace Hopf

namespace FDRep

namespace RibbonCategorySanity

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

section Braiding

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The braiding `M ⊗ N ≅ N ⊗ M` of a braided structure `B` on the representations, the
structure being named: the tests below are about the braiding of the ribbon category, which is
not an instance. -/
def braidingOf (B : BraidedCategory (FDRep k A)) (M N : FDRep k A) : M ⊗ N ≅ N ⊗ M :=
  B.braiding M N

/-- Value. For `R = ∑ αᵢ ⊗ βᵢ` the braiding sends `m ⊗ n` to `∑ βᵢ n ⊗ αᵢ m`: the action of
`R` followed by the flip. -/
theorem braiding_hom_tmul {ι : Type*} (s : Finset ι) (α β : ι → A)
    (hv : IsRibbonElement k (∑ i ∈ s, α i ⊗ₜ[k] β i) v) (M N : FDRep k A) (m : M.V) (n : N.V) :
    (braidingOf (ribbonCategory hv).1.1 M N).hom.1 (m ⊗ₜ[k] n) =
      ∑ i ∈ s, N.ρ (β i) n ⊗ₜ[k] M.ρ (α i) m := by
  change (TensorProduct.comm k M.V N.V).toLinearMap
    (tensorAction M N (∑ i ∈ s, α i ⊗ₜ[k] β i) (m ⊗ₜ[k] n)) = _
  rw [map_sum, LinearMap.sum_apply, map_sum]
  rfl

/-- Property. The braiding is a morphism of representations, the algebra acting on both
tensor products through the coproduct. -/
theorem braiding_hom_comm (hv : IsRibbonElement k R v) (M N : FDRep k A) (a : A) :
    (braidingOf (ribbonCategory hv).1.1 M N).hom.1 ∘ₗ tensorRep M.ρ N.ρ a =
      tensorRep N.ρ M.ρ a ∘ₗ (braidingOf (ribbonCategory hv).1.1 M N).hom.1 :=
  (braidingOf (ribbonCategory hv).1.1 M N).hom.2 a

/-- The action of a two-tensor on `1 ⊗ 1` in two copies of the regular representation. -/
theorem tensorAction_regular_one [Module.Finite k A] (X : A ⊗[k] A) :
    tensorAction (regular k A) (regular k A) X (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) =
      TensorProduct.map (regularEquiv k A).toLinearMap (regularEquiv k A).toLinearMap X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change (regular k A).ρ a (regularEquiv k A 1) ⊗ₜ[k] (regular k A).ρ b (regularEquiv k A 1) =
      regularEquiv k A a ⊗ₜ[k] regularEquiv k A b
    rw [regular_ρ_apply, regular_ρ_apply, mul_one, mul_one]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]

/-- Value. On the regular representation the braiding gives the R-matrix back: it sends
`1 ⊗ 1` to the flip of `R`. -/
theorem braiding_regular [Module.Finite k A] (hv : IsRibbonElement k R v) :
    (braidingOf (ribbonCategory hv).1.1 (regular k A) (regular k A)).hom.1
        (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) =
      TensorProduct.comm k _ _
        (TensorProduct.map (regularEquiv k A).toLinearMap (regularEquiv k A).toLinearMap R) := by
  change (TensorProduct.comm k _ _).toLinearMap (tensorAction (regular k A) (regular k A) R
    (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1)) = _
  rw [tensorAction_regular_one]
  rfl

/-- Value. The composite of the braidings `c_{M,N}` and `c_{N,M}` is the action of the
monodromy `R₂₁ R` on `M ⊗ N`. -/
theorem braiding_comp_braiding_val (hv : IsRibbonElement k R v) (M N : FDRep k A) :
    ((braidingOf (ribbonCategory hv).1.1 M N).hom ≫
        (braidingOf (ribbonCategory hv).1.1 N M).hom).1 =
      tensorAction M N (TensorProduct.comm k A A R * R) :=
  braidMap_comp_braidMap R R M.ρ N.ρ

end Braiding

section Twist

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- Value. The twist of a representation is the action of the inverse of the ribbon
element. -/
theorem twist_hom_app_apply (hv : IsRibbonElement k R v) (M : FDRep k A) (m : M.V) :
    ((ribbonCategory hv).1.2.hom.app M).1 m = M.ρ (Ring.inverse v) m :=
  rfl

/-- Value. The inverse of the twist of a representation is the action of the ribbon element
itself. -/
theorem twist_inv_app_apply (hv : IsRibbonElement k R v) (M : FDRep k A) (m : M.V) :
    ((ribbonCategory hv).1.2.inv.app M).1 m = M.ρ v m :=
  rfl

/-- Value. On the regular representation the twist sends `1` to `v⁻¹`. -/
theorem twist_regular [Module.Finite k A] (hv : IsRibbonElement k R v) :
    ((ribbonCategory hv).1.2.hom.app (regular k A)).1 (regularEquiv k A 1) =
      regularEquiv k A (Ring.inverse v) := by
  rw [twist_hom_app_apply, regular_ρ_apply, mul_one]

/-- Value. The twist of the unit object, the ground field with the action through the counit,
is the identity. -/
theorem twist_unit (hv : IsRibbonElement k R v) :
    (ribbonCategory hv).1.2.hom.app (𝟙_ (FDRep k A)) = 𝟙 (𝟙_ (FDRep k A)) :=
  @TensorCat.IsTwist.app_unit (FDRep k A) _ _ (ribbonCategory hv).1.1 _
    (ribbonCategory hv).2.1

/-- Value. The balancing axiom on pure tensors, in terms of the R-matrix: for
`R = ∑ αᵢ ⊗ βᵢ` the twist of `M ⊗ N` sends `m ⊗ n` to `∑ v⁻¹ βⱼ αᵢ m ⊗ v⁻¹ αⱼ βᵢ n`, that
is, `v⁻¹` acts on `M ⊗ N` as `(v⁻¹ ⊗ v⁻¹) R₂₁ R`. -/
theorem twist_hom_app_tensor_tmul {ι : Type*} (s : Finset ι) (α β : ι → A)
    (hv : IsRibbonElement k (∑ i ∈ s, α i ⊗ₜ[k] β i) v) (M N : FDRep k A) (m : M.V)
    (n : N.V) :
    ((ribbonCategory hv).1.2.hom.app (M ⊗ N)).1 (m ⊗ₜ[k] n) =
      ∑ i ∈ s, ∑ j ∈ s, M.ρ (Ring.inverse v) (M.ρ (β j) (M.ρ (α i) m)) ⊗ₜ[k]
        N.ρ (Ring.inverse v) (N.ρ (α j) (N.ρ (β i) n)) := by
  have h := congrArg (fun f : M ⊗ N ⟶ M ⊗ N => f.1 (m ⊗ₜ[k] n))
    ((ribbonCategory hv).2.1 M N)
  refine h.trans ?_
  change TensorProduct.map (M.ρ (Ring.inverse v)) (N.ρ (Ring.inverse v))
    ((braidingOf (ribbonCategory hv).1.1 N M).hom.1
      ((braidingOf (ribbonCategory hv).1.1 M N).hom.1 (m ⊗ₜ[k] n))) = _
  rw [braiding_hom_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [braiding_hom_tmul, map_sum]
  rfl

/-- Value. The twist of the dual of `M`, the dual space with the action through the antipode,
is the transpose of the twist of `M`: it sends a linear form `φ` to `φ ∘ v⁻¹`. -/
theorem twist_hom_app_dual_apply (hv : IsRibbonElement k R v) (M : FDRep k A)
    (φ : Module.Dual k M.V) :
    ((ribbonCategory hv).1.2.hom.app (dual M)).1 φ = φ ∘ₗ M.ρ (Ring.inverse v) := by
  have h := congrArg (fun f : dual M ⟶ dual M => f.1 φ) ((ribbonCategory hv).2.2 M)
  refine h.symm.trans ?_
  change (rightAdjointMate ((ribbonCategory hv).1.2.hom.app M)).1 φ = _
  rw [rightAdjointMate_val]
  rfl

/-- Value. The dual of `M` is the dual space with the action through the antipode,
`(a • φ) m = φ (S a • m)`: the twist of the dual sends `a • φ` to `φ ∘ (S a) v⁻¹`. -/
theorem twist_hom_app_dual_smul (hv : IsRibbonElement k R v) (M : FDRep k A) (a : A)
    (φ : Module.Dual k M.V) :
    ((ribbonCategory hv).1.2.hom.app (dual M)).1 ((dual M).ρ a φ) =
      φ ∘ₗ M.ρ (antipode k a * Ring.inverse v) := by
  rw [twist_hom_app_dual_apply, map_mul]
  rfl

/-- Value. The evaluation of the dual is `φ ⊗ m ↦ φ m` on `M* ⊗ M`: after the twist of the dual
it sends `φ ⊗ m` to `φ (v⁻¹ m)`. -/
theorem evaluation_twist_dual_tmul (hv : IsRibbonElement k R v) (M : FDRep k A)
    (φ : Module.Dual k M.V) (m : M.V) :
    (ε_ M (dual M)).1 (((ribbonCategory hv).1.2.hom.app (dual M)).1 φ ⊗ₜ[k] m) =
      φ (M.ρ (Ring.inverse v) m) := by
  rw [twist_hom_app_dual_apply]
  rfl

/-- Value. The coevaluation of the dual sends `1` to `∑ bᵢ ⊗ bᵢ*` in `M ⊗ M*`, for every basis
`b` of `M` with dual basis `b*`: followed by the twist of `M` on the first factor it sends `1`
to `∑ v⁻¹ bᵢ ⊗ bᵢ*`. -/
theorem twist_whiskerRight_coevaluation (hv : IsRibbonElement k R v) (M : FDRep k A)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M.V) :
    ((ribbonCategory hv).1.2.hom.app M ▷ dual M).1 ((η_ M (dual M)).1 1) =
      ∑ i, M.ρ (Ring.inverse v) (b i) ⊗ₜ[k] b.coord i := by
  have h : (η_ M (dual M)).1 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
    apply LinearMap.tensorDualToEnd_injective (k := k) (V := M.V)
    refine (LinearMap.tensorDualToEnd_coevaluation (k := k) (V := M.V)).trans ?_
    refine LinearMap.ext fun w => ?_
    rw [map_sum, LinearMap.sum_apply]
    simp only [LinearMap.tensorDualToEnd_tmul, LinearMap.id_apply, Module.Basis.coord_apply]
    exact (b.sum_repr w).symm
  rw [h]
  exact map_sum (TensorProduct.map (M.ρ (Ring.inverse v)) LinearMap.id) _ _

/-- Value. The trace of an endomorphism `f` of `M` in the ribbon category of `(A, R, v)` is the
quantum trace of `f` at the balancing element `u v⁻¹`, the trace of `u v⁻¹ ∘ f`. -/
theorem ribbonTrace_ribbonCategory (hv : IsRibbonElement k R v) (M : FDRep k A) (f : M ⟶ M) :
    @TensorCat.ribbonTrace (FDRep k A) _ _ (ribbonCategory hv).1.1 _
        (ribbonCategory hv).1.2 M f =
      quantumTraceB M.ρ (balancingElement k R v) f.1 • 𝟙 (𝟙_ (FDRep k A)) :=
  @ribbonTrace_eq_quantumTrace_of_braiding k A _ _ _ (ribbonCategory hv).1.1 R M rfl
    (ribbonCategory hv).1.2 (Ring.inverse v) rfl f

/-- Value. The dimension of `M` in the ribbon category of `(A, R, v)` is its quantum dimension
at the balancing element, the trace of the action of `u v⁻¹`. -/
theorem ribbonDim_ribbonCategory (hv : IsRibbonElement k R v) (M : FDRep k A) :
    @TensorCat.ribbonDim (FDRep k A) _ _ (ribbonCategory hv).1.1 _
        (ribbonCategory hv).1.2 M =
      quantumDim M.ρ (balancingElement k R v) • 𝟙 (𝟙_ (FDRep k A)) :=
  @ribbonDim_eq_quantumDim_of_braiding k A _ _ _ (ribbonCategory hv).1.1 R M rfl
    (ribbonCategory hv).1.2 (Ring.inverse v) rfl

/-- The two components of the ribbon category are the braiding of the quasitriangular Hopf
algebra `(A, R)`, `Hopf.FDRep.braidedCategory`, and the ribbon structure of `(A, R, v)`,
`Hopf.FDRep.ribbonTwist`. -/
theorem ribbonCategory_fst (hv : IsRibbonElement k R v) :
    (ribbonCategory hv).1 = (braidedCategory hv.toIsUniversalRMatrix, (ribbonTwist hv).1) :=
  rfl

/-- Value. The ribbon category of the trivial structure `R = 1 ⊗ 1`, `v = 1`: the braiding is
the flip `m ⊗ n ↦ n ⊗ m` and the twist is the identity. -/
theorem ribbonCategory_one (h1 : IsRibbonElement k (1 : A ⊗[k] A) (1 : A)) (M N : FDRep k A)
    (m : M.V) (n : N.V) :
    (braidingOf (ribbonCategory h1).1.1 M N).hom.1 (m ⊗ₜ[k] n) = n ⊗ₜ[k] m ∧
      (ribbonCategory h1).1.2.hom.app M = 𝟙 M := by
  refine ⟨?_, hom_ext (LinearMap.ext fun x => ?_)⟩
  · change (TensorProduct.comm k M.V N.V).toLinearMap (tensorAction M N 1 (m ⊗ₜ[k] n)) = _
    rw [map_one]
    rfl
  · rw [twist_hom_app_apply, Ring.inverse_one, map_one]
    rfl

/-- Property. A ribbon element is determined by its ribbon category: two ribbon elements for
the same R-matrix of a finite-dimensional Hopf algebra with the same twist are equal. -/
theorem eq_of_twist_eq [Module.Finite k A] {v' : A} (hv : IsRibbonElement k R v)
    (hv' : IsRibbonElement k R v')
    (h : (ribbonCategory hv).1.2 = (ribbonCategory hv').1.2) : v = v' := by
  have h1 := twist_regular hv
  rw [h, twist_regular hv'] at h1
  have h2 : Ring.inverse v' = Ring.inverse v := (regularEquiv k A).injective h1
  calc v = v * (Ring.inverse v' * v') := by
        rw [Ring.inverse_mul_cancel v' hv'.isUnit_ribbon, mul_one]
    _ = v' := by
        rw [h2, ← mul_assoc, Ring.mul_inverse_cancel v hv.isUnit_ribbon, one_mul]

/-- Property. The correspondence between ribbon elements and ribbon structures: for a
finite-dimensional Hopf algebra with universal R-matrix `R`, every ribbon structure `θ` on the
representations braided by `R` is the twist of the ribbon category of exactly one ribbon
element for `R`. -/
theorem existsUnique_isRibbonElement_twist_eq [Module.Finite k A]
    (hR : IsUniversalRMatrix k R) (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A))
    (hθ : @TensorCat.IsRibbon (FDRep k A) _ _ (braidedCategory hR) _ θ) :
    ∃! v : A, ∃ hv : IsRibbonElement k R v, (ribbonCategory hv).1.2 = θ := by
  have hz := isUnit_natElem_hom θ
  have h1 : (θ.hom.app (regular k A ⊗ regular k A)).1 =
      TensorProduct.map (θ.hom.app (regular k A)).1 (θ.hom.app (regular k A)).1 ∘ₗ
        braidMap R (regular k A).ρ (regular k A).ρ ∘ₗ
          braidMap R (regular k A).ρ (regular k A).ρ :=
    congrArg Subtype.val (hθ.1 (regular k A) (regular k A))
  have h2 : Module.Dual.transpose (R := k) (θ.hom.app (regular k A)).1 =
      (θ.hom.app (regular k A)ᘁ).1 :=
    (rightAdjointMate_val _).symm.trans (congrArg Subtype.val (hθ.2 (regular k A)))
  rw [app_val, app_val] at h1
  rw [app_val, app_val] at h2
  have hv := hR.isRibbonElement_inverse_of_regular hz (natElem_central θ.hom) h1 h2.symm
  have h : (ribbonCategory hv).1.2 = θ := by
    ext M : 3
    apply hom_ext
    refine LinearMap.ext fun m => ?_
    rw [twist_hom_app_apply, app_val_apply]
    obtain ⟨w, hw⟩ := hz
    rw [← hw, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  refine ⟨Ring.inverse (natElem θ.hom), ⟨hv, h⟩, ?_⟩
  rintro v' ⟨hv', h'⟩
  exact eq_of_twist_eq hv' hv (h'.trans h.symm)

end Twist

section CyclicThreeValues

variable {k : Type u} {A : Type v} [Field k] [Invertible (3 : k)] [CommRing A] [HopfAlgebra k A]
  [Coalgebra.IsCocomm k A] {ζ : k} {g : A}

/-- Value. For the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a group-like element `g` of order
three, `ζ` a root of `X² + X + 1`, whose Drinfeld element is a ribbon element, the twist of the
ribbon category multiplies an eigenvector of `g` of eigenvalue `ζ` by `ζ`, while the ribbon
element multiplies it by `ζ² = ζ⁻¹`. -/
theorem twist_cyclicThree_eigen (hζ : ζ ^ 2 + ζ + 1 = 0) (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) (M : FDRep k A) (m : M.V) (hm : M.ρ g m = ζ • m) :
    ((ribbonCategory
        ((CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3).isRibbonElement_drinfeldElement
          (fun _ => mul_comm _ _)
          (CyclicThree.antipode_drinfeldElement_rMatrix ζ hg hg3))).1.2.hom.app M).1 m =
        ζ • m ∧
      M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m = ζ ^ 2 • m := by
  have hv := (CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3).isRibbonElement_drinfeldElement
    (fun _ => mul_comm _ _) (CyclicThree.antipode_drinfeldElement_rMatrix ζ hg hg3)
  have h1 : M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m = ζ ^ 2 • m := by
    have h3 : (⅟3 : k) * (1 + 2 * ζ ^ 2 + (2 + ζ) * (ζ + ζ * ζ)) = ζ ^ 2 := by
      have h : (1 : k) + 2 * ζ ^ 2 + (2 + ζ) * (ζ + ζ * ζ) = 3 * ζ ^ 2 := by
        linear_combination (ζ + 1) * hζ
      rw [h, ← mul_assoc, invOf_mul_self, one_mul]
    have hg2m : M.ρ (g ^ 2) m = (ζ * ζ) • m := by
      rw [pow_two, map_mul, Module.End.mul_apply, hm, map_smul, hm, smul_smul]
    calc M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m
        = ((⅟3 : k) * (1 + 2 * ζ ^ 2 + (2 + ζ) * (ζ + ζ * ζ))) • m := by
          rw [CyclicThree.drinfeldElement_rMatrix ζ hg hg3, map_smul, map_add, map_smul,
            map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply, hm, hg2m,
            Module.End.one_apply]
          module
      _ = ζ ^ 2 • m := by rw [h3]
  refine ⟨?_, h1⟩
  have h2 : M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g)))
      (M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, Ring.inverse_mul_cancel _ hv.isUnit_ribbon, map_one]
    rfl
  rw [h1, map_smul] at h2
  have hζ3 : ζ * ζ ^ 2 = 1 := by linear_combination (ζ - 1) * hζ
  rw [twist_hom_app_apply]
  calc M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g))) m
      = (ζ * ζ ^ 2) • M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g))) m := by
        rw [hζ3, one_smul]
    _ = ζ • m := by rw [mul_smul, h2]

end CyclicThreeValues

section CyclicThree

variable {k : Type u} [Field k] [Invertible (3 : k)] {ζ : k}

/-- Counterexample. The ribbon category of the group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, `ζ` a root of `X² + X + 1`, and its Drinfeld element as ribbon
element: the braiding is not symmetric, since the double braiding of the regular representation
with itself is not the identity. -/
theorem braiding_comp_braiding_cyclicThree_ne (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (braidingOf (ribbonCategory (CyclicThree.isRibbonElement_drinfeldElement k hζ)).1.1
        (regular k _) (regular k _)).hom ≫
      (braidingOf (ribbonCategory (CyclicThree.isRibbonElement_drinfeldElement k hζ)).1.1
        (regular k _) (regular k _)).hom ≠ 𝟙 (regular k _ ⊗ regular k _) := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [braiding_comp_braiding_val] at h1
  have h2 : TensorProduct.comm k _ _ (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) *
      CyclicThree.rMatrix k ζ (CyclicThree.gen k) = 1 :=
    extTensorRep_regular_injective (h1.trans (map_one _).symm)
  refine CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ ?_
  rw [h2, mul_one]

/-- Counterexample. In the same ribbon category the action of the ribbon element itself, the
inverse of the twist, does not satisfy the balancing axiom for the braiding: the sign of the
exponent in the twist cannot be changed. -/
theorem not_isTwist_twist_symm_cyclicThree (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ¬ @TensorCat.IsTwist (FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) _ _
      (ribbonCategory (CyclicThree.isRibbonElement_drinfeldElement k hζ)).1.1
      (ribbonCategory (CyclicThree.isRibbonElement_drinfeldElement k hζ)).1.2.symm := by
  intro h
  have hv := CyclicThree.isRibbonElement_drinfeldElement k hζ
  have h1 := congrArg Subtype.val (h (regular k _) (regular k _))
  have h2 : extTensorRep (regular k _).ρ (regular k _).ρ (Coalgebra.comul (R := k)
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)))) =
      extTensorRep (regular k _).ρ (regular k _).ρ
        ((drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) ⊗ₜ[k]
          drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) *
          (TensorProduct.comm k _ _ (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) *
            CyclicThree.rMatrix k ζ (CyclicThree.gen k))) := by
    rw [map_mul, ← braidMap_comp_braidMap]
    exact h1
  exact CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ
    (hv.monodromy_mul_self_of_comul_eq (extTensorRep_regular_injective h2))

end CyclicThree

section ZModSeven

/-- `2` is a root of `X² + X + 1` in the field with seven elements. -/
theorem two_sq_add_two_add_one : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by decide

local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance invertibleThree : Invertible (3 : ZMod 7) := ⟨5, by decide, by decide⟩

/-- In the group algebra of `ℤ/3` over the field with seven elements, `1 + 4 g + 2 g²` is an
eigenvector of the multiplication by `g`, of eigenvalue `2`. -/
theorem gen_mul_eigenvector :
    CyclicThree.gen (ZMod 7) * (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) =
      (2 : ZMod 7) • (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) := by
  have h3 : CyclicThree.gen (ZMod 7) * CyclicThree.gen (ZMod 7) ^ 2 = 1 := by
    rw [← pow_succ']
    exact CyclicThree.gen_pow_three (ZMod 7)
  rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← pow_two, h3, smul_add,
    smul_add, smul_smul, smul_smul, show (2 : ZMod 7) * 4 = 1 from by decide,
    show (2 : ZMod 7) * 2 = 4 from by decide, one_smul]
  abel

/-- Value. The ribbon category of the group algebra of `ℤ/3` over the field with seven
elements, with the R-matrix `⅓ ∑ 2^(-a b) g^a ⊗ g^b` and its Drinfeld element as ribbon
element: the twist multiplies the eigenvector `1 + 4 g + 2 g²` of `g` in the regular
representation by `2`. -/
theorem twist_zmodSeven_eigen :
    ((ribbonCategory (CyclicThree.isRibbonElement_drinfeldElement (ZMod 7)
        two_sq_add_two_add_one)).1.2.hom.app (regular (ZMod 7) _)).1
      (regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2)) =
      (2 : ZMod 7) • regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) := by
  have hm : (regular (ZMod 7) _).ρ (CyclicThree.gen (ZMod 7))
      (regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2)) =
      (2 : ZMod 7) • regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) := by
    rw [regular_ρ_apply, gen_mul_eigenvector, map_smul]
  exact (twist_cyclicThree_eigen two_sq_add_two_add_one
    (CyclicThree.isGroupLikeElem_gen _) (CyclicThree.gen_pow_three _) _ _ hm).1

end ZModSeven

section Double

/-- Example. The ribbon category of the double of the algebra of a finite group, with its
canonical R-matrix and its Drinfeld element `u` as ribbon element: on the regular
representation the twist sends `1` to `u⁻¹`. -/
theorem twist_groupDouble_regular (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]
    [DecidableEq G] :
    ((ribbonCategory (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k
        G)).1.2.hom.app (regular k (DrinfeldDouble k (MonoidAlgebra k G)))).1
      (regularEquiv k _ 1) =
      regularEquiv k _ (Ring.inverse
        (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)))) :=
  twist_regular _

end Double

end RibbonCategorySanity

end FDRep

end Hopf

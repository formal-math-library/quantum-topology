import Canon.Hopf.FDRep.RibbonTwist
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.TwistReconstruction
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the ribbon twist of a ribbon Hopf algebra

The twist of a ribbon element `v` acts on every representation as `v⁻¹` and its inverse as `v`;
on the regular representation it sends `1` to `v⁻¹`.  It is natural, it satisfies the balancing
axiom for the braiding of `R`, which on pure tensors reads `v⁻¹ ↦ (v⁻¹ ⊗ v⁻¹) R₂₁ R`, and the
twist of a dual is the transpose of the twist, so it is a ribbon structure.  The trace and the
dimension that this ribbon structure gives are the quantum trace and the quantum dimension at
the balancing element `u v⁻¹`.  With the reverse braiding, the inverse twist, the action of `v`
itself, is a ribbon structure too: the mirror one.  For `v = 1` the twist is the identity.

For a finite-dimensional Hopf algebra the twists of the ribbon elements for `R` are all the
ribbon structures for the braiding of `R`, each for exactly one ribbon element: a ribbon
structure acts on the regular representation as a central element, whose inverse is that ribbon
element.

The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for a root `ζ` of
`X² + X + 1`, and its Drinfeld element as ribbon element: the twist multiplies an eigenvector
of `g` of eigenvalue `ζ` by `ζ`, while the ribbon element multiplies it by `ζ²`, and the action
of the ribbon element itself is not balanced for the braiding of `R`; over the field with seven
elements, with `ζ = 2`, the twist is computed on an explicit eigenvector of the regular
representation.  The double of the algebra of a finite group, with its Drinfeld element, is a
further example.
-/

namespace Hopf

namespace FDRep

namespace RibbonTwistSanity

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

section Twist

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- Value. The twist of a representation is the action of the inverse of the ribbon
element. -/
theorem ribbonTwist_hom_app_apply (hv : IsRibbonElement k R v) (M : FDRep k A) (m : M.V) :
    ((ribbonTwist hv).1.hom.app M).1 m = M.ρ (Ring.inverse v) m :=
  rfl

/-- Value. The inverse of the twist of a representation is the action of the ribbon element
itself. -/
theorem ribbonTwist_inv_app_apply (hv : IsRibbonElement k R v) (M : FDRep k A) (m : M.V) :
    ((ribbonTwist hv).1.inv.app M).1 m = M.ρ v m :=
  rfl

/-- Property. The twist is natural: it commutes with every morphism of representations. -/
theorem ribbonTwist_naturality (hv : IsRibbonElement k R v) {M N : FDRep k A} (f : M ⟶ N) :
    f ≫ (ribbonTwist hv).1.hom.app N = (ribbonTwist hv).1.hom.app M ≫ f :=
  (ribbonTwist hv).1.hom.naturality f

/-- Value. On the regular representation the twist sends `1` to `v⁻¹`. -/
theorem ribbonTwist_regular [Module.Finite k A] (hv : IsRibbonElement k R v) :
    ((ribbonTwist hv).1.hom.app (regular k A)).1 (regularEquiv k A 1) =
      regularEquiv k A (Ring.inverse v) := by
  rw [ribbonTwist_hom_app_apply, regular_ρ_apply, mul_one]

/-- Property. The balancing axiom: the twist of a tensor product is the double braiding
followed by the twists of the factors, `θ_{M ⊗ N} = (θ_M ⊗ θ_N) ∘ c_{N,M} ∘ c_{M,N}`, for the
braiding of the R-matrix. -/
theorem isTwist_ribbonTwist (hv : IsRibbonElement k R v) :
    @TensorCat.IsTwist (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix)
      (ribbonTwist hv).1 :=
  (ribbonTwist hv).2.1

/-- Property. The twist of a ribbon element is a ribbon structure: it satisfies the balancing
axiom and the twist of a dual is the dual of the twist. -/
theorem isRibbon_ribbonTwist (hv : IsRibbonElement k R v) :
    @TensorCat.IsRibbon (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix) _
      (ribbonTwist hv).1 :=
  (ribbonTwist hv).2

/-- Value. The balancing axiom on pure tensors, in terms of the R-matrix: for
`R = ∑ αᵢ ⊗ βᵢ` the twist of `M ⊗ N` sends `m ⊗ n` to `∑ v⁻¹ βⱼ αᵢ m ⊗ v⁻¹ αⱼ βᵢ n`, that
is, `v⁻¹` acts on `M ⊗ N` as `(v⁻¹ ⊗ v⁻¹) R₂₁ R`. -/
theorem ribbonTwist_hom_app_tensor_tmul {ι : Type*} (s : Finset ι) (α β : ι → A)
    (hv : IsRibbonElement k (∑ i ∈ s, α i ⊗ₜ[k] β i) v) (M N : FDRep k A) (m : M.V)
    (n : N.V) :
    ((ribbonTwist hv).1.hom.app (M ⊗ N)).1 (m ⊗ₜ[k] n) =
      ∑ i ∈ s, ∑ j ∈ s, M.ρ (Ring.inverse v) (M.ρ (β j) (M.ρ (α i) m)) ⊗ₜ[k]
        N.ρ (Ring.inverse v) (N.ρ (α j) (N.ρ (β i) n)) := by
  have hβ : ∀ (X Y : FDRep k A) (x : X.V) (y : Y.V),
      ((braidedCategory hv.toIsUniversalRMatrix).braiding X Y).hom.1 (x ⊗ₜ[k] y) =
        ∑ i ∈ s, Y.ρ (β i) y ⊗ₜ[k] X.ρ (α i) x := by
    intro X Y x y
    change (TensorProduct.comm k X.V Y.V).toLinearMap
      (tensorAction X Y (∑ i ∈ s, α i ⊗ₜ[k] β i) (x ⊗ₜ[k] y)) = _
    rw [map_sum, LinearMap.sum_apply, map_sum]
    rfl
  have h := congrArg (fun f : M ⊗ N ⟶ M ⊗ N => f.1 (m ⊗ₜ[k] n)) (isTwist_ribbonTwist hv M N)
  refine h.trans ?_
  change TensorProduct.map (M.ρ (Ring.inverse v)) (N.ρ (Ring.inverse v))
    (((braidedCategory hv.toIsUniversalRMatrix).braiding N M).hom.1
      (((braidedCategory hv.toIsUniversalRMatrix).braiding M N).hom.1 (m ⊗ₜ[k] n))) = _
  rw [hβ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hβ, map_sum]
  rfl

/-- Value. The twist of the dual of `M` is the transpose of the twist of `M`: it sends a
linear form `φ` to `φ ∘ v⁻¹`. -/
theorem ribbonTwist_hom_app_dual_apply (hv : IsRibbonElement k R v) (M : FDRep k A)
    (φ : Module.Dual k M.V) :
    ((ribbonTwist hv).1.hom.app (dual M)).1 φ = φ ∘ₗ M.ρ (Ring.inverse v) := by
  have h := congrArg (fun f : dual M ⟶ dual M => f.1 φ) ((isRibbon_ribbonTwist hv).2 M)
  refine h.symm.trans ?_
  change (rightAdjointMate ((ribbonTwist hv).1.hom.app M)).1 φ = _
  rw [rightAdjointMate_val]
  rfl

/-- Value. The trace of an endomorphism `f` of `M` in the ribbon category given by `R` and
`v` is the quantum trace of `f` at the balancing element `u v⁻¹`, the trace of
`u v⁻¹ ∘ f`. -/
theorem ribbonTrace_ribbonTwist (hv : IsRibbonElement k R v) (M : FDRep k A) (f : M ⟶ M) :
    @TensorCat.ribbonTrace (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix) _
        (ribbonTwist hv).1 M f =
      quantumTraceB M.ρ (balancingElement k R v) f.1 • 𝟙 (𝟙_ (FDRep k A)) :=
  @ribbonTrace_eq_quantumTrace_of_braiding k A _ _ _
    (braidedCategory hv.toIsUniversalRMatrix) R M rfl (ribbonTwist hv).1 (Ring.inverse v) rfl f

/-- Value. The dimension of `M` in this ribbon category is its quantum dimension at the
balancing element, the trace of the action of `u v⁻¹`. -/
theorem ribbonDim_ribbonTwist (hv : IsRibbonElement k R v) (M : FDRep k A) :
    @TensorCat.ribbonDim (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix) _
        (ribbonTwist hv).1 M =
      quantumDim M.ρ (balancingElement k R v) • 𝟙 (𝟙_ (FDRep k A)) :=
  @ribbonDim_eq_quantumDim_of_braiding k A _ _ _
    (braidedCategory hv.toIsUniversalRMatrix) R M rfl (ribbonTwist hv).1 (Ring.inverse v) rfl

/-- Property. The mirror ribbon structure: for the reverse braiding `(c_{N,M})⁻¹` the inverse
twist, the action of the ribbon element `v` itself, satisfies the balancing axiom and is
compatible with duals. -/
theorem isRibbon_ribbonTwist_symm_reverseBraiding (hv : IsRibbonElement k R v) :
    @TensorCat.IsRibbon (FDRep k A) _ _
      (@reverseBraiding (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix)) _
      (ribbonTwist hv).1.symm := by
  let _ := braidedCategory hv.toIsUniversalRMatrix
  refine ⟨fun M N => ?_, fun M => ?_⟩
  · change (ribbonTwist hv).1.inv.app (M ⊗ N) =
      (β_ N M).inv ≫ (β_ M N).inv ≫
        ((ribbonTwist hv).1.inv.app M ⊗ₘ (ribbonTwist hv).1.inv.app N)
    have h := isTwist_ribbonTwist hv M N
    have key : ((β_ N M).inv ≫ (β_ M N).inv) ≫ (ribbonTwist hv).1.hom.app (M ⊗ N) =
        ((ribbonTwist hv).1.hom.app M ⊗ₘ (ribbonTwist hv).1.hom.app N) := by
      rw [h, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    have hn : ((β_ N M).inv ≫ (β_ M N).inv) ≫ (ribbonTwist hv).1.hom.app (M ⊗ N) =
        (ribbonTwist hv).1.hom.app (M ⊗ N) ≫ (β_ N M).inv ≫ (β_ M N).inv :=
      (ribbonTwist hv).1.hom.naturality ((β_ N M).inv ≫ (β_ M N).inv)
    rw [← cancel_epi ((ribbonTwist hv).1.hom.app (M ⊗ N)), Iso.hom_inv_id_app,
      ← Category.assoc, ← Category.assoc, Category.assoc ((ribbonTwist hv).1.hom.app (M ⊗ N)),
      ← hn, key, tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    exact (id_tensorHom_id M N).symm
  · change rightAdjointMate ((ribbonTwist hv).1.inv.app M) = (ribbonTwist hv).1.inv.app Mᘁ
    have h : rightAdjointMate ((ribbonTwist hv).1.hom.app M) = (ribbonTwist hv).1.hom.app Mᘁ :=
      (isRibbon_ribbonTwist hv).2 M
    rw [← cancel_epi ((ribbonTwist hv).1.hom.app Mᘁ), Iso.hom_inv_id_app, ← h,
      ← comp_rightAdjointMate, Iso.inv_hom_id_app]
    exact rightAdjointMate_id

/-- Property. A ribbon element is determined by its twist: two ribbon elements for the same
R-matrix of a finite-dimensional Hopf algebra with the same twist are equal. -/
theorem eq_of_ribbonTwist_eq [Module.Finite k A] {v' : A} (hv : IsRibbonElement k R v)
    (hv' : IsRibbonElement k R v') (h : (ribbonTwist hv).1 = (ribbonTwist hv').1) : v = v' := by
  have h1 := ribbonTwist_regular hv
  rw [h, ribbonTwist_regular hv'] at h1
  have h2 : Ring.inverse v' = Ring.inverse v := (regularEquiv k A).injective h1
  calc v = v * (Ring.inverse v' * v') := by
        rw [Ring.inverse_mul_cancel v' hv'.isUnit_ribbon, mul_one]
    _ = v' := by
        rw [h2, ← mul_assoc, Ring.mul_inverse_cancel v hv.isUnit_ribbon, one_mul]

/-- Property. The correspondence between ribbon elements and ribbon structures: for a
finite-dimensional Hopf algebra with universal R-matrix `R`, every ribbon structure `θ` on the
representations, for the braiding of `R`, is the twist of exactly one ribbon element for `R`,
the inverse of the element by which `θ` acts on the regular representation. -/
theorem existsUnique_isRibbonElement_ribbonTwist_eq [Module.Finite k A]
    (hR : IsUniversalRMatrix k R) (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A))
    (hθ : @TensorCat.IsRibbon (FDRep k A) _ _ (braidedCategory hR) _ θ) :
    ∃! v : A, ∃ hv : IsRibbonElement k R v, (ribbonTwist hv).1 = θ := by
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
  have h : (ribbonTwist hv).1 = θ := by
    ext M : 3
    apply hom_ext
    refine LinearMap.ext fun m => ?_
    rw [ribbonTwist_hom_app_apply, app_val_apply]
    obtain ⟨w, hw⟩ := hz
    rw [← hw, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  refine ⟨Ring.inverse (natElem θ.hom), ⟨hv, h⟩, ?_⟩
  rintro v' ⟨hv', h'⟩
  exact eq_of_ribbonTwist_eq hv' hv (h'.trans h.symm)

/-- Value. For a triangular structure and the ribbon element `1` the twist is the identity. -/
theorem ribbonTwist_one_app (h1 : IsRibbonElement k R (1 : A)) (M : FDRep k A) :
    (ribbonTwist h1).1.hom.app M = 𝟙 M := by
  apply hom_ext
  refine LinearMap.ext fun m => ?_
  rw [ribbonTwist_hom_app_apply, Ring.inverse_one, map_one]
  rfl

/-- Link. The natural automorphism under the ribbon structure is `Hopf.FDRep.twist`, the
action of `v⁻¹` without its laws. -/
theorem ribbonTwist_val (hv : IsRibbonElement k R v) : (ribbonTwist hv).1 = twist hv :=
  rfl

end Twist

section CyclicThreeValues

variable {k : Type u} {A : Type v} [Field k] [Invertible (3 : k)] [CommRing A] [HopfAlgebra k A]
  [Coalgebra.IsCocomm k A] {ζ : k} {g : A}

/-- Value. For the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a group-like element `g` of order
three, `ζ` a root of `X² + X + 1`, whose Drinfeld element is a ribbon element, the twist
multiplies an eigenvector of `g` of eigenvalue `ζ` by `ζ`, while the ribbon element multiplies
it by `ζ² = ζ⁻¹`. -/
theorem ribbonTwist_cyclicThree_eigen (hζ : ζ ^ 2 + ζ + 1 = 0) (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) (M : FDRep k A) (m : M.V) (hm : M.ρ g m = ζ • m) :
    ((ribbonTwist
        ((CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3).isRibbonElement_drinfeldElement
          (fun _ => mul_comm _ _)
          (CyclicThree.antipode_drinfeldElement_rMatrix ζ hg hg3))).1.hom.app M).1 m = ζ • m ∧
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
  rw [ribbonTwist_hom_app_apply]
  calc M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g))) m
      = (ζ * ζ ^ 2) • M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g))) m := by
        rw [hζ3, one_smul]
    _ = ζ • m := by rw [mul_smul, h2]

end CyclicThreeValues

section CyclicThree

variable {k : Type u} [Field k] [Invertible (3 : k)] {ζ : k}

/-- Counterexample. For the group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, `ζ` a root of `X² + X + 1`, and its Drinfeld element as ribbon
element, the action of the ribbon element itself, the inverse of the twist, does not satisfy
the balancing axiom for the braiding of `R`: the sign of the exponent in the twist cannot be
changed. -/
theorem not_isTwist_ribbonTwist_symm_cyclicThree (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ¬ @TensorCat.IsTwist (FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) _ _
      (braidedCategory (CyclicThree.isRibbonElement_drinfeldElement k hζ).toIsUniversalRMatrix)
      (ribbonTwist (CyclicThree.isRibbonElement_drinfeldElement k hζ)).1.symm := by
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

/-- Value. The group algebra of `ℤ/3` over the field with seven elements, with the R-matrix
`⅓ ∑ 2^(-a b) g^a ⊗ g^b` and its Drinfeld element as ribbon element: the twist multiplies the
eigenvector `x = 1 + 4 g + 2 g²` of `g` in the regular representation by `2`. -/
theorem ribbonTwist_zmodSeven_eigen :
    ((ribbonTwist (CyclicThree.isRibbonElement_drinfeldElement (ZMod 7)
        two_sq_add_two_add_one)).1.hom.app (regular (ZMod 7) _)).1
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
  exact (ribbonTwist_cyclicThree_eigen two_sq_add_two_add_one
    (CyclicThree.isGroupLikeElem_gen _) (CyclicThree.gen_pow_three _) _ _ hm).1

end ZModSeven

section Double

/-- Example. The double of the algebra of a finite group, with its Drinfeld element `u` as
ribbon element: the twist, the action of `u⁻¹`, is a ribbon structure for the braiding of the
canonical R-matrix of the double. -/
theorem isRibbon_ribbonTwist_groupDouble (k : Type u) (G : Type v) [Field k] [Group G]
    [Fintype G] [DecidableEq G] :
    @TensorCat.IsRibbon (FDRep k (DrinfeldDouble k (MonoidAlgebra k G))) _ _
      (braidedCategory
        (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G).toIsUniversalRMatrix)
      _ (ribbonTwist (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G)).1 :=
  isRibbon_ribbonTwist _

end Double

end RibbonTwistSanity

end FDRep

end Hopf

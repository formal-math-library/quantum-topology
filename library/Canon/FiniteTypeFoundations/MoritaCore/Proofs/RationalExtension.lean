import Canon.Casson.Morita.Proofs.Core.BorderedHalf
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.SecondTrace
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TensorWedge
import Canon.Lemmas.LinearAlgebra.ExteriorContraction

/-!
# The extension of the Johnson homomorphism to the mapping class group

In a boundary word frame the triple tensor of an automorphism of the free group that fixes the
surface word, read in the third exterior power of the homology, is a crossed homomorphism of the
mapping classes which is twelve times the Johnson homomorphism on the Torelli group, up to the
sign of the form in the frame.  So the Johnson homomorphism extends rationally.

## Main results

* `FiniteTypeFoundations.MoritaCore.tensorWedge_tensor_torelli`: the value on the Torelli group;
* `FiniteTypeFoundations.exists_isExtendedJohnsonHomomorphism`: the extension.
-/

open CategoryTheory AlgebraicTopology Matrix Function
open scoped Manifold ContDiff TensorProduct commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

/-- The second order function of a commutator product after a word of the third term. -/
theorem secondFun_third_mul_prod {c : FreeGroup (Fin g ⊕ Fin g)}
    (hc : c ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) {n : ℕ}
    (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)) (a : Fin g ⊕ Fin g) :
    secondFun (c * (List.ofFn fun i => ⁅y i, z i⁆).prod * FreeGroup.of a) =
      (2 : ℤ) • ∑ i, wedgeTensor (cl (y i)) (cl (z i)) := by
  obtain ⟨hcl, hs, -⟩ := thirdLift_of_mem_two hc
  have hP : cl (List.ofFn fun i => ⁅y i, z i⁆).prod = 0 := by
    simp [cl, freeClass, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement,
      fun u v : Multiplicative (Vec g) => commutatorElement_eq_one_iff_commute.2 (Commute.all u v)]
  have hc0 : secondFun c = 0 := by rw [← thirdLift_second, hs]; simp
  have hsP : secondFun (List.ofFn fun i => ⁅y i, z i⁆).prod =
      (2 : ℤ) • ∑ i, wedgeTensor (cl (y i)) (cl (z i)) := by
    simp only [secondFun, quadraticLift_prod_commutator, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext p q
    simp [cl]
    ring
  simp [secondFun_mul, hcl, hP, hc0, hsP,
    show secondFun (FreeGroup.of a) = 0 from quadraticLift_of _ _ a]

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- The image of an antisymmetrised tensor in the exterior algebra. -/
theorem sum_wedgeTensor_smul_ι_mul_ι (F : Vec g →ₗ[ℤ] A) (u v : Vec g) :
    ∑ p, ∑ q, wedgeTensor u v p q •
        (ExteriorAlgebra.ι ℤ (F (Pi.single p 1)) * ExteriorAlgebra.ι ℤ (F (Pi.single q 1))) =
      (2 : ℤ) • (ExteriorAlgebra.ι ℤ (F u) * ExteriorAlgebra.ι ℤ (F v)) := by
  have hsum : ∀ w, ∑ p, w p • ExteriorAlgebra.ι ℤ (F (Pi.single p 1)) =
      ExteriorAlgebra.ι ℤ (F w) := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_zsmul]
  have h : ∀ u v : Vec g, ∑ p, ∑ q, (u p * v q) •
      (ExteriorAlgebra.ι ℤ (F (Pi.single p 1)) * ExteriorAlgebra.ι ℤ (F (Pi.single q 1))) =
      ExteriorAlgebra.ι ℤ (F u) * ExteriorAlgebra.ι ℤ (F v) := fun u v => by
    rw [← hsum u, ← hsum v, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      (smul_mul_smul_comm ..).symm
  simp only [wedgeTensor_apply, sub_zsmul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    h]
  rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (F v) (F u)), two_zsmul]
  abel

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
  [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {k₀ : ℤ} (hk₀ : k₀ * k₀ = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = k₀ * omega u v)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [PathConnectedSpace S] in
/-- The vector of a generator. -/
theorem frameVec_single (a : Fin g ⊕ Fin g) :
    frameVec E (Pi.single a 1) = frameClass E (FreeGroup.of a) := by
  rw [← cl_of, frameVec_cl]

include hk₀ hQv in
/-- **The tensor of a class of the Torelli group is twelve times Johnson's homomorphism**, up to
the sign of the form in the frame. -/
theorem tensorWedge_tensor_torelli
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    (φ : Surface.torelliGroup o) :
    tensorWedge (fun a => frameClass E (FreeGroup.of a))
        (tensor (frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) : Aut g)) =
      (12 * k₀) • Multiplicative.toAdd (τ φ) := by
  classical
  obtain ⟨Q', hQ', h⟩ := hτ
  rw [huniq Q' hQ'] at h
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  set α := frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) with hα
  set t := Multiplicative.toAdd (τ φ)
  have hM : classMatrix (α : Aut g) = 1 :=
    (mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv _).1 φ.2
  set b := fun a => frameClass E (FreeGroup.of a) with hb
  let W : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ → ExteriorAlgebra ℤ _ := fun M =>
    ∑ p, ∑ q, M p q • (ExteriorAlgebra.ι ℤ (b p) * ExteriorAlgebra.ι ℤ (b q))
  -- the contraction of the tensor at a generator
  have hW : ∀ a, W (pairing (tensor (α : Aut g)) (Pi.single a 1)) =
      (4 : ℤ) • CliffordAlgebra.contractLeft (Q.flip (b a)) (t : ExteriorAlgebra ℤ _) := by
    intro a
    obtain ⟨n, y, z, hy, hsum⟩ := h φ f hf (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹)
    let e : (FundamentalGroup S x₀)ᵐᵒᵖ ≃* FreeGroup (Fin g ⊕ Fin g) :=
      (MulEquiv.inv' (FundamentalGroup S x₀)).symm.trans E
    have he : ∀ u, Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
        (Additive.ofMul u.unop) = -frameClass E (e u) := fun u => by
      simp [e, frameClass]
    have hmem := Subgroup.map_mem_lowerCentralSeries e.toMonoidHom le_top hy
    rw [map_mul, map_mul, map_inv, map_inv, map_list_prod, List.map_ofFn] at hmem
    have hθ : e (MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
        (f.2.1.2 x₀ hx₀) (E.symm (FreeGroup.of a))⁻¹)) = (α : Aut g) (FreeGroup.of a) := by
      rw [hα, ← hf, frameHom_mk]
      simp [e]
    simp only [Function.comp_def, MulEquiv.coe_toMonoidHom, map_commutatorElement,
      MulOpposite.unop_op] at hmem
    rw [hθ, show e (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹) = FreeGroup.of a by simp [e]]
      at hmem
    have hs := secondFun_third_mul_prod hmem (fun i => e (y i)) (fun i => e (z i)) a
    rw [show (α : Aut g) (FreeGroup.of a) * (FreeGroup.of a)⁻¹ *
        ((List.ofFn fun i => ⁅e (y i), e (z i)⁆).prod)⁻¹ *
        (List.ofFn fun i => ⁅e (y i), e (z i)⁆).prod * FreeGroup.of a =
      (α : Aut g) (FreeGroup.of a) by group] at hs
    have hp := pairing_tensor (α : Aut g) ((α : Aut g) (FreeGroup.of a))
    rw [cl_apply, hM, Matrix.one_mulVec, cl_of, displacement, hM, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one,
      MulAut.inv_apply_self, show secondFun (FreeGroup.of a) = 0 from quadraticLift_of _ _ a, hs]
      at hp
    have hw : ∀ u v, W (wedgeTensor u v) = (2 : ℤ) • (ExteriorAlgebra.ι ℤ (frameVec E u) *
        ExteriorAlgebra.ι ℤ (frameVec E v)) := fun u v => by
      simp only [W, hb, ← frameVec_single]
      exact sum_wedgeTensor_smul_ι_mul_ι (frameVec E) u v
    have hWneg : ∀ M, W (-((2 : ℤ) • M)) = -((2 : ℤ) • W M) := fun M => by
      simp only [W, Matrix.neg_apply, Matrix.smul_apply, neg_zsmul, smul_eq_mul, mul_zsmul,
        Finset.sum_neg_distrib, Finset.smul_sum]
    have hWsum : ∀ m : Fin n → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
        W (∑ i, m i) = ∑ i, W (m i) := fun m => by
      simp only [W, Matrix.sum_apply, Finset.sum_smul]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hp, zero_sub, hWneg, hWsum]
    simp only [hw, frameVec_cl, ← Finset.smul_sum, smul_smul]
    simp only [he, map_neg, neg_mul_neg] at hsum
    rw [hsum, show e (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹) = FreeGroup.of a by simp [e]]
    simp [hb, t]
  -- the coordinates
  let B := (Pi.basisFun ℤ (Fin g ⊕ Fin g)).map
    (LinearEquiv.ofBijective (frameVec E) ⟨frameVec_injective E hk₀ hQv, frameVec_surjective E⟩)
  have hB : ∀ r, B r = b r := fun r => by
    simp [B, hb, ← frameVec_single]
    rfl
  have hcoord : ∀ r u, B.coord r (frameVec E u) = u r := fun r u => by
    simp [B, Module.Basis.coord_apply]
    exact congrFun (LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective (frameVec E) _) u) r
  refine Subtype.ext ?_
  rw [coe_tensorWedge]
  have hT : ∀ r, W (tensor (α : Aut g) r) = (4 * k₀) •
      CliffordAlgebra.contractLeft (B.coord r) (t : ExteriorAlgebra ℤ _) := by
    intro r
    have hpair : ∀ i, pairing (tensor (α : Aut g)) (Pi.single (.inr i) 1) =
        tensor (α : Aut g) (.inl i) ∧ pairing (tensor (α : Aut g)) (Pi.single (.inl i) 1) =
        -tensor (α : Aut g) (.inr i) := fun i =>
      ⟨pairing_single_inr _ i, pairing_single_inl _ i⟩
    rcases r with i | i
    · have hd : Q.flip (b (.inr i)) = k₀ • B.coord (.inl i) := LinearMap.ext fun x => by
        obtain ⟨u, rfl⟩ := frameVec_surjective E x
        simp [hb, ← frameVec_single, hQv, hcoord]
      have h4 := hW (.inr i)
      rw [(hpair i).1, hd, map_zsmul, LinearMap.smul_apply, smul_smul] at h4
      exact h4
    · have hd : Q.flip (b (.inl i)) = (-k₀) • B.coord (.inr i) := LinearMap.ext fun x => by
        obtain ⟨u, rfl⟩ := frameVec_surjective E x
        simp [hb, ← frameVec_single, hQv, hcoord]
      have h4 := hW (.inl i)
      have hWneg : ∀ M, W (-M) = -W M := fun M => by
        simp only [W, Matrix.neg_apply, neg_zsmul, Finset.sum_neg_distrib]
      rw [(hpair i).2, hd, map_zsmul, LinearMap.smul_apply, smul_smul, hWneg, neg_eq_iff_eq_neg,
        mul_neg, neg_zsmul, neg_neg] at h4
      exact h4
  have hE3 := ExteriorAlgebra.sum_ι_mul_contractLeft B t.2
  simp only [hB] at hE3
  show ∑ r, ExteriorAlgebra.ι ℤ (b r) * W (tensor (α : Aut g) r) = _
  simp only [hT, mul_smul_comm, ← Finset.smul_sum, hE3]
  rw [AddSubgroupClass.coe_zsmul, ← natCast_zsmul, smul_smul]
  congr 1
  ring

include γ hγ hE hk₀ hQv in
/-- The tensor of the frame, read in the rational exterior power, extends Johnson's
homomorphism. -/
theorem exists_cocycle_extends
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q) :
    ∃ k, IsExtendedJohnsonHomomorphism o x₀ hx₀ k := by
  set α := frameHom o hx₀ E γ hγ hE with hα
  set b := fun a => frameClass E (FreeGroup.of a) with hb
  refine ⟨⟨fun φ => ((k₀ : ℚ) / 12) • toRationalExterior 3 _
    (tensorWedge b (tensor (α φ : Aut g))), ?_⟩, τ, hτ, fun φ => ?_⟩
  · rw [groupCohomology.mem_cocycles₁_iff]
    intro φ ψ
    have hact : ∀ s, Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) (b s) =
        ∑ r, classMatrix (α φ : Aut g) r s • b r := fun s => by
      simp only [hb, ← frameVec_single]
      rw [homologyAction_frameVec hx₀ E γ hγ hE, ← hα, Matrix.mulVec_single_one,
        pi_eq_sum_univ' ((classMatrix (α φ : Aut g)).col s), map_sum]
      simp only [map_zsmul]
      rfl
    change _ = exteriorPower.map 3
      ((Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ) _ + _
    rw [map_smul, ← toRationalExterior_map, ← tensorWedge_act b _ hact, map_mul, tensor_mul,
      tensorWedge_add, map_add, smul_add, add_comm]
  · change ((k₀ : ℚ) / 12) • toRationalExterior 3 _ (tensorWedge b (tensor
      (α (φ : Surface.Mod o (∅ : Set S)) : Aut g))) = _
    refine (congrArg (((k₀ : ℚ) / 12) • ·) ((congrArg (toRationalExterior 3 _)
      (tensorWedge_tensor_torelli hx₀ E γ hγ hE hk₀ hQv hτ huniq φ)).trans
        (toRationalExterior_zsmul (A := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) (12 * k₀) _))).trans ?_
    have h : (k₀ : ℚ) / 12 * ((12 * k₀ : ℤ) : ℚ) = 1 := by
      push_cast
      field_simp
      exact_mod_cast (by linear_combination hk₀ : k₀ ^ 2 = 1)
    simp only [smul_smul, h, one_smul]

end FiniteTypeFoundations.MoritaCore

namespace FiniteTypeFoundations

open MoritaCore

/-- **Johnson's homomorphism extends to the mapping class group over the rationals.** -/
theorem exists_isExtendedJohnsonHomomorphism {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ k, IsExtendedJohnsonHomomorphism o x₀ hx₀ k := by
  have := hS.pathConnectedSpace
  obtain ⟨E, γ, hγ, hE, Q, k₀, -, -, huniq, hk₀, hQv⟩ := exists_frameData (o := o) hS hg hx₀
  obtain ⟨τ, hτ, -⟩ :=
    JohnsonKernel.existsUnique_isJohnsonHomomorphism (o := o) hS (by omega) hx₀
  exact exists_cocycle_extends hx₀ E γ hγ hE hk₀ hQv hτ huniq

end FiniteTypeFoundations

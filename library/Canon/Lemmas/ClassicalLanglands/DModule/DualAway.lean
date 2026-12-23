/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DualGenerated
import Canon.Lemmas.ClassicalLanglands.DModule.IsoAway
import Canon.Lemmas.RingTheory.Filtered.DualExtTransport

/-!
# Duality commutes with the direct image along an immersion, in adapted coordinates

Let `f : Z → X` be a morphism of smooth schemes and `L`, `L'` modules on `Z` such that in every
chart the sections of `L` are the extensions of those of `L'` by the operators. If `M` is
generated along `Z` by `L'` in adapted coordinates and the sections of `A` in every chart are the
extensions of those of `M`, then `A` is generated there by `L`: `D f_* L' = f_* D L'`.

## Main definitions

* `ClassicalLanglands.IsChartDual`

## Main results

* `DifferentialFrame.transposeEquiv_map`
* `DerivedGeometry.CoordinateSystem.exists_algEquiv_deriv`
* `ClassicalLanglands.exists_coordinateSystem_preimage`
* `ClassicalLanglands.exists_dualExt_kernel_addEquiv`
* `ClassicalLanglands.isGeneratedAlong_dual_of_chartDual`
-/

universe u

noncomputable section

namespace DifferentialFrame

variable {R D R' D' : Type*} [CommRing R] [Ring D] [CommRing R'] [Ring D'] {n : ℕ}
  {Φ : DifferentialFrame R D n} {Φ' : DifferentialFrame R' D' n}

/-- A ring map respecting functions and operators commutes with the transpositions. -/
theorem transposeEquiv_map (g : D →+* D') (h : R → R')
    (hc : ∀ f, g (Φ.coeff f) = Φ'.coeff (h f)) (ho : ∀ i, g (Φ.op i) = Φ'.op i) (P : D) :
    Φ'.transposeEquiv (g P) = MulOpposite.op (g (Φ.transposeEquiv P).unop) := by
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  induction s using MvPolynomial.induction_on with
  | C a =>
    rw [nf_C, hc, transposeEquiv_coeff, transposeEquiv_coeff, MulOpposite.unop_op, hc]
  | add s t hs ht =>
    simp only [map_add, hs, ht, MulOpposite.unop_add, MulOpposite.op_add]
  | mul_X s i hs =>
    simp only [nf_mul_X, map_mul, MulOpposite.unop_mul, MulOpposite.op_mul, hs, ho,
      transposeEquiv_op, MulOpposite.unop_op, map_neg]

end DifferentialFrame

namespace DerivedGeometry.CoordinateSystem

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- An isomorphism of algebras carries coordinates and their derivations over. -/
theorem exists_algEquiv_deriv (c : CoordinateSystem k A ι) (e : A ≃ₐ[k] B) :
    ∃ c' : CoordinateSystem k B ι, ∀ i a, c'.deriv i (e a) = e (c.deriv i a) :=
  letI : Algebra A B := e.toAlgHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun a => (e.commutes a).symm
  haveI : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  haveI : IsLocalization (⊥ : Submonoid A) B :=
    IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid A)
      ({ e with commutes' := fun _ => rfl } : A ≃ₐ[A] B)
  ⟨c.localization ⊥ B, fun i a => c.deriv_localization ⊥ B i a⟩

end DerivedGeometry.CoordinateSystem

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite FilteredAlgebra

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}

theorem operatorsOnEquiv_symm_apply {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (Q : differentialOperatorsOn X U) :
    (operatorsOnEquiv hU c).symm Q = evalOperators X hU.isCompact Q :=
  rfl

theorem coe_differentialFrame_op_apply {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    (c : CoordinateSystem k A (Fin n)) (i : Fin n) (a : A) :
    (c.differentialFrame.op i).1 a = c.deriv i a :=
  rfl

/-- The sections of `A` in every chart are the extensions of degree `dim` of those of `M` by the
operators, operators acting through the transposition, as for `A` the dual of `M`. -/
def IsChartDual (A M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∀ (U : X.left.Opens) (hU : IsAffineOpen U) (n : ℕ) (c : CoordinateSystem k Γ(X.left, U) (Fin n)),
    letI := sectionsOperatorsModule hU c M
    ∃ e : sectionsModule X A U ≃+
        DualExt.{u} (ModuleCat.of (differentialOperators k Γ(X.left, U)) (dSections M U)) n,
      ∀ P x, e (operatorsOnEquiv hU c P • x) = c.differentialFrame.transposeEquiv P • e x

variable [Smooth X.hom] [Smooth Z.hom] {f : Z ⟶ X}
  {A M B : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {L L' : SheafOfModules.{u} (differentialOperatorSheaf Z)} {U : X.left.Opens} {hU : IsAffineOpen U}
  {hV : IsAffineOpen (f.left ⁻¹ᵁ U)} {r d : ℕ}
  {c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)}

omit [Smooth X.hom] [Smooth Z.hom] in
/-- Adapted coordinates give coordinates of the preimage whose frame is the quotient frame. -/
theorem exists_coordinateSystem_preimage (hπ : Function.Surjective (preimageSections f U))
    (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal)
    (σ : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal) ≃+*
      differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (hσ : ∀ a, σ (c.quotient.differentialFrame.coeff (Ideal.Quotient.mk _ a)) =
      mulOn Z (f.left ⁻¹ᵁ U) (preimageSections f U a))
    (hσop : ∀ i a, (evalOperators Z hV.isCompact (σ (c.quotient.differentialFrame.op i))).1
      (preimageSections f U a) = preimageSections f U (c.deriv (.inl i) a)) :
    ∃ (cV : CoordinateSystem k Γ(Z.left, f.left ⁻¹ᵁ U) (Fin r))
      (e : Γ(X.left, U) ⧸ c.subspaceIdeal → Γ(Z.left, f.left ⁻¹ᵁ U))
      (e' : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal) ≃+*
        differentialOperators k Γ(Z.left, f.left ⁻¹ᵁ U)),
      (∀ Q, operatorsOnEquiv hV cV (e' Q) = σ Q) ∧
      (∀ a, e' (c.quotient.differentialFrame.coeff a) = cV.differentialFrame.coeff (e a)) ∧
      ∀ i, e' (c.quotient.differentialFrame.op i) = cV.differentialFrame.op i := by
  have he' := exists_algEquiv_quotient_subspaceIdeal c (preimageSections f U) hπ hker
  obtain ⟨e, he, -⟩ := he'
  have hc' := c.quotient.exists_algEquiv_deriv e
  obtain ⟨cV, hcV⟩ := hc'
  let e' := σ.trans (operatorsOnEquiv hV cV).symm
  have hω : ∀ Q, operatorsOnEquiv hV cV (e' Q) = σ Q := fun Q =>
    (operatorsOnEquiv hV cV).apply_symm_apply _
  have hc : ∀ a, e' (c.quotient.differentialFrame.coeff a) = cV.differentialFrame.coeff (e a) := by
    intro a
    have ha := Ideal.Quotient.mk_surjective a
    obtain ⟨a, rfl⟩ := ha
    refine (operatorsOnEquiv hV cV).injective ((hω _).trans ((hσ a).trans ?_))
    rw [← he]
    exact (coe_differentialFrameOn_coeff Z hV cV _).symm
  have ho : ∀ i, e' (c.quotient.differentialFrame.op i) = cV.differentialFrame.op i := fun i => by
    refine Subtype.ext (LinearMap.ext fun b => ?_)
    have hb := hπ b
    obtain ⟨a, rfl⟩ := hb
    rw [RingEquiv.trans_apply, operatorsOnEquiv_symm_apply, coe_differentialFrame_op_apply,
      hσop i a, ← he, ← he, hcV, CoordinateSystem.deriv_quotient_mk]
  exact ⟨cV, e, e', hω, hc, ho⟩

omit [Smooth X.hom] [Smooth Z.hom] in
/-- The extensions of the sections of `L'` are those of the kernel of a module it generates. -/
theorem exists_dualExt_kernel_addEquiv (hgen : IsGeneratedAlong f M L' hU hV c)
    (σ : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal) ≃+*
      differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (hσ : ∀ a, σ (c.quotient.differentialFrame.coeff (Ideal.Quotient.mk _ a)) =
      mulOn Z (f.left ⁻¹ᵁ U) (preimageSections f U a))
    (hσop : ∀ i a, (evalOperators Z hV.isCompact (σ (c.quotient.differentialFrame.op i))).1
      (preimageSections f U a) = preimageSections f U (c.deriv (.inl i) a))
    (cV : CoordinateSystem k Γ(Z.left, f.left ⁻¹ᵁ U) (Fin r))
    (e' : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal) ≃+*
      differentialOperators k Γ(Z.left, f.left ⁻¹ᵁ U))
    (hω : ∀ Q, operatorsOnEquiv hV cV (e' Q) = σ Q) (q : ℕ) :
    letI := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) M
    letI := sectionsOperatorsModule hV cV L'
    c.slice.IsTorsion (dSections M U) ∧
    ∃ T : DualExt.{u} (ModuleCat.of (differentialOperators k Γ(Z.left, f.left ⁻¹ᵁ U))
        (dSections L' (f.left ⁻¹ᵁ U))) q ≃+
      DualExt.{u} (ModuleCat.of (differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal))
        (c.slice.kernel (dSections M U))) q,
      ∀ (a : (differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal))ᵐᵒᵖ) x,
        T (MulOpposite.op (e' a.unop) • x) = a • T x := by
  let := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) M
  let := sectionsOperatorsModule hV cV L'
  let := Module.compHom (sectionsModule Z L' (f.left ⁻¹ᵁ U)) σ.toRingHom
  have h := exists_kernel_linearEquiv_of_isGeneratedAlong hgen σ hσ hσop
  obtain ⟨htor, ⟨η⟩⟩ := h
  let ε : c.slice.kernel (dSections M U) ≃+ dSections L' (f.left ⁻¹ᵁ U) := η.symm.toAddEquiv
  have hε : ∀ Q x, ε (Q • x) = e' Q • ε x := fun Q x =>
    (η.symm.map_smul Q x).trans (congrArg (· • η.symm x) (hω Q).symm)
  have hT := exists_dualExt_addEquiv_of_ringEquiv
    (D := differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal))
    (D' := differentialOperators k Γ(Z.left, f.left ⁻¹ᵁ U))
    (M := c.slice.kernel (dSections M U)) (M' := dSections L' (f.left ⁻¹ᵁ U)) e' ε hε q
  obtain ⟨T, hT⟩ := hT
  exact ⟨htor, T, hT⟩

omit [Smooth Z.hom] in
/-- In adapted coordinates the dual of a module generated by `L'` is generated by its dual `L`. -/
theorem isGeneratedAlong_dual_of_chartDual (hπ : Function.Surjective (preimageSections f U))
    (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal) (hM : IsCoherentDModule M)
    (hgen : IsGeneratedAlong f M L' hU hV c) (hA : IsChartDual A M) (hL : IsChartDual L L') :
    IsGeneratedAlong f A L hU hV c := by
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  obtain ⟨σ, hσ, hσop⟩ := exists_quotientOperators_ringEquiv hV c (preimageSections f U) hπ hker
  obtain ⟨cV, e, e', hω, hc, ho⟩ := exists_coordinateSystem_preimage hπ hker σ hσ hσop
  have hT' := exists_dualExt_kernel_addEquiv hgen σ hσ hσop cV e' hω r
  obtain ⟨htor, T, hT⟩ := hT'
  obtain ⟨eA, heA⟩ := hA U hU (r + d) (c.reindex finSumFinEquiv)
  obtain ⟨eZ, heZ⟩ := hL _ hV r cV
  let := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) M
  let := sectionsOperatorsModule hV cV L'
  refine isGeneratedAlong_of_dualExt hπ σ hσ hσop (add_comm d r) ⟨?_, htor⟩ eA heA
    (eZ.trans T) fun Q l => ?_
  · have := hM.finite hU
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := differentialOperatorsOn X U)
      (M := sectionsModule X M U)
    refine ⟨⟨G, eq_top_iff.2 fun x hx' => ?_⟩⟩
    clear hx'
    have hx : x ∈ Submodule.span (differentialOperatorsOn X U) (G : Set (sectionsModule X M U)) :=
      hG.ge trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul P y _ hy =>
      obtain ⟨P, rfl⟩ := (operatorsOnEquiv hU (c.reindex finSumFinEquiv)).surjective P
      exact Submodule.smul_mem _ P hy
  · have h1 := heZ (e' Q) l
    have h3 : eZ (operatorsOnEquiv hV cV (e' Q) • l) = eZ (σ Q • l) :=
      congrArg (fun R : differentialOperatorsOn Z (f.left ⁻¹ᵁ U) => eZ (R • l)) (hω Q)
    have h2 := DifferentialFrame.transposeEquiv_map (Φ := c.quotient.differentialFrame)
      (Φ' := cV.differentialFrame) e'.toRingHom e hc ho Q
    refine (congrArg T (h3.symm.trans h1)).trans (Eq.trans ?_ (hT _ (eZ l)))
    exact congrArg T (congrArg (· • eZ l) h2)

end ClassicalLanglands

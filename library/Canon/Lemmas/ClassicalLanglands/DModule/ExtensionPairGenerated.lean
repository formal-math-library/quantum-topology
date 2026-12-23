/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageConnectionHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageGenerated
import Canon.Lemmas.ClassicalLanglands.DModule.IntermediatePair
import Canon.Lemmas.ClassicalLanglands.DModule.IsoAway
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleOnCover

/-!
# Modules generated along a subscheme in the classification

Let `B` be a quasi-coherent D-module generated along an immersion `f : Z → X` by a connection `L`
in adapted coordinates, as `f_* L` is. Then `B` has non-zero sections on the affine opens off the
boundary that meet `Z`, and for the closed subscheme of an affine open cut out by coordinates its
sections on the open have the global sections of `L` as kernel of the coordinates.

## Main results

* `ClassicalLanglands.bijective_restriction_pushforward`
* `ClassicalLanglands.nontrivial_sectionsModule_of_isGeneratedAlong`
* `ClassicalLanglands.preimageSections_quotientImmersion`
* `ClassicalLanglands.exists_kernelEquiv_quotientImmersion`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The sections of a direct image depend only on the trace of the open on the source. -/
theorem bijective_restriction_pushforward {Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
    {S : Sheaf (Opens.grothendieckTopology Z.left) RingCat.{u}}
    (φ : differentialOperatorSheaf X ⟶
      ((Opens.map f.left.base).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology X.left) (Opens.grothendieckTopology Z.left)).obj S)
    (N : SheafOfModules.{u} S) {V V' : X.left.Opens} (h : V' ≤ V)
    (hV : (V : Set X.left) ∩ Set.range f.left ⊆ V') :
    Function.Bijective
      (((SheafOfModules.pushforward.{u} φ).obj N).val.map (homOfLE h).op) := by
  have e : f.left ⁻¹ᵁ V' = f.left ⁻¹ᵁ V :=
    le_antisymm (f.left.preimage_mono h) fun z hz => hV ⟨hz, z, rfl⟩
  have : IsIso (N.val.presheaf.map ((Opens.map f.left.base).map (homOfLE h)).op) := by
    rw [Subsingleton.elim ((Opens.map f.left.base).map (homOfLE h)) (eqToHom e)]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso
    (N.val.presheaf.map ((Opens.map f.left.base).map (homOfLE h)).op)

section Nontrivial

variable {Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}
  {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}

variable [IsAlgClosed k] [Smooth X.hom] [Smooth Z.hom] [IsImmersion f.left]
  [IrreducibleSpace Z.left]

omit [IsAlgClosed k] in
/-- **Non-zero sections at the subscheme.** -/
theorem nontrivial_sectionsModule_of_isGeneratedAlong (hB : isQuasicoherentDModule X B)
    (hL : IsIntegrableConnection L) (hLs : IsSimpleDModule L)
    (hgen : ∀ U (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (r d : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)), U ≤ f.left.coborderRange →
      RingHom.ker (preimageSections f U) = c.subspaceIdeal → IsGeneratedAlong f B L hU hV c)
    (U : X.left.Opens) (hU : IsAffineOpen U) (hUW : U ≤ awayFromBoundary f)
    (hne : ((U : Set X.left) ∩ Set.range f.left).Nonempty) :
    Nontrivial (sectionsModule X B U) := by
  obtain ⟨x, hxU, z, hz⟩ := hne
  obtain ⟨U', hU', hxU', hle, h⟩ := exists_adapted_affineOpen f (W := U) hUW hxU
  have hz' : z ∈ f.left ⁻¹ᵁ U' := show f.left z ∈ U' from hz ▸ hxU'
  rcases h with hbot | ⟨hV, -, r, d, c, hc⟩
  · rw [hbot] at hz'
    exact hz'.elim
  · obtain ⟨j, hinj, -⟩ := hgen U' hU' hV r d c (hle.trans hUW) hc
    have := nontrivial_sectionsModule hLs hL hV ⟨z, hz'⟩
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have := subsingleton_sectionsModule_of_le hB hU hle
    exact not_subsingleton _ hinj.subsingleton

end Nontrivial

section Model

variable {U : X.left.Opens} (hU : IsAffineOpen U) (J : Ideal Γ(X.left, U))

omit [CharZero k] in
/-- The preimage of `U` in its closed subscheme is everything. -/
theorem preimage_quotientImmersion : (quotientImmersion X hU J).left ⁻¹ᵁ U = ⊤ :=
  eq_top_iff.2 fun z _ => ((range_quotientImmersion X hU J).subset ⟨z, rfl⟩).2

omit [CharZero k] in
/-- Functions on `U` pull back to their classes. -/
theorem preimageSections_quotientImmersion (a : Γ(X.left, U)) :
    restrictSections (quotientScheme X J) (preimage_quotientImmersion hU J).ge
        (preimageSections (quotientImmersion X hU J) U a) =
      quotientSectionsEquiv X J (Ideal.Quotient.mk J a) := by
  have h : (quotientImmersion X hU J).left.appLE U ⊤ (preimage_quotientImmersion hU J).ge =
      CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ (Scheme.ΓSpecIso _).inv := by
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ hU.fromSpec).appLE U ⊤ _ = _
    have h1 : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
        (Scheme.ΓSpecIso Γ(X.left, U)).inv := by
      rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
        Subsingleton.elim (_ ≫ _) (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ hU.fromSpec_preimage_self.ge le_top, h1,
      Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  exact ConcreteCategory.congr_hom ((Scheme.Hom.appLE_map _ le_rfl
    (homOfLE (preimage_quotientImmersion hU J).ge).op).trans h) a

/-- The operators of the closed subscheme of `U` evaluated on its global functions. -/
theorem evalOperators_quotientOperatorsEquiv {r : ℕ}
    (c : CoordinateSystem k (Γ(X.left, U) ⧸ J) (Fin r))
    (P : differentialOperators k (Γ(X.left, U) ⧸ J)) (x : Γ((quotientScheme X J).left, ⊤)) :
    (evalOperators (quotientScheme X J) (isAffineOpen_top_quotientScheme X J).isCompact
      (quotientOperatorsEquiv X J c P)).1 x =
      quotientSectionsEquiv X J (P.1 ((quotientSectionsEquiv X J).symm x)) := by
  have h : evalOperators (quotientScheme X J) (isAffineOpen_top_quotientScheme X J).isCompact
      (quotientOperatorsEquiv X J c P) =
        differentialOperatorsEquiv (quotientSectionsEquiv X J) P :=
    (AlgEquiv.ofBijective _ (evalOperators_bijective _ (isAffineOpen_top_quotientScheme X J)
      (CoordinateSystem.nonempty_of_algEquiv (quotientSectionsEquiv X J) c).some)).apply_symm_apply
        _
  rw [h]
  rfl

end Model

section Kernel

variable {Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}
  {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- Generated sections are supported on the coordinate subspace, the kernel of the coordinates
being the generating copy, linearly over any description of the operators of the subscheme. -/
theorem exists_kernelEquiv_of_isGeneratedAlong {U : X.left.Opens} (hU : IsAffineOpen U)
    {hV : IsAffineOpen (f.left ⁻¹ᵁ U)} {r d : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
    (hgen : IsGeneratedAlong f B L hU hV c) {V : Z.left.Opens} (e : f.left ⁻¹ᵁ U = V)
    (hV' : IsAffineOpen V)
    (σ : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal) ≃ₐ[k]
      differentialOperatorsOn Z V)
    (hcoeff : ∀ a, σ (c.quotient.differentialFrame.coeff (Ideal.Quotient.mk _ a)) =
      mulOn Z V (restrictSections Z e.ge (preimageSections f U a)))
    (hop : ∀ i a, (evalOperators Z hV'.isCompact (σ (c.quotient.differentialFrame.op i))).1
        (restrictSections Z e.ge (preimageSections f U a)) =
      restrictSections Z e.ge (preimageSections f U (c.deriv (.inl i) a))) :
    letI := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) B
    c.slice.IsTorsion (dSections B U) ∧
      ∃ ε : c.slice.kernel (dSections B U) ≃+ dSections L V,
        ∀ (P : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal)) (x),
          ε (P • x) = σ P • ε x := by
  subst e
  simp only [restrictSections_self] at hcoeff hop
  have h := exists_kernel_linearEquiv_of_isGeneratedAlong hgen σ.toRingEquiv hcoeff hop
  obtain ⟨htor, ⟨η⟩⟩ := h
  let := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) B
  let := Module.compHom (sectionsModule Z L (f.left ⁻¹ᵁ U)) σ.toRingEquiv.toRingHom
  exact ⟨htor, η.symm.toAddEquiv, fun P x => η.symm.map_smul P x⟩

end Kernel

/-- **The model on a coordinate subspace.** A module generated along the closed subscheme of an
affine open cut out by coordinates is supported on it, with the global sections of the generating
module as kernel of the coordinates. -/
theorem exists_kernelEquiv_quotientImmersion {U : X.left.Opens} (hU : IsAffineOpen U) {r d : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
    {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf (quotientScheme X c.subspaceIdeal))}
    (hgen : ∀ U' (hU' : IsAffineOpen U')
      (hV : IsAffineOpen ((quotientImmersion X hU c.subspaceIdeal).left ⁻¹ᵁ U')) (r d : ℕ)
      (c' : CoordinateSystem k Γ(X.left, U') (Fin r ⊕ Fin d)),
      U' ≤ (quotientImmersion X hU c.subspaceIdeal).left.coborderRange →
      RingHom.ker (preimageSections (quotientImmersion X hU c.subspaceIdeal) U') =
        c'.subspaceIdeal →
      IsGeneratedAlong (quotientImmersion X hU c.subspaceIdeal) B L hU' hV c') :
    letI := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) B
    c.slice.IsTorsion (dSections B U) ∧
      ∃ ε : c.slice.kernel (dSections B U) ≃+ dSections L ⊤,
        ∀ (P : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal)) (x),
          ε (P • x) = quotientOperatorsEquiv X c.subspaceIdeal c.quotient P • ε x := by
  let f := quotientImmersion X hU c.subspaceIdeal
  have e : f.left ⁻¹ᵁ U = ⊤ := preimage_quotientImmersion hU _
  have hT := isAffineOpen_top_quotientScheme X c.subspaceIdeal
  have hinj : Function.Injective (restrictSections (quotientScheme X c.subspaceIdeal) e.ge) :=
    Function.LeftInverse.injective (g := restrictSections (quotientScheme X c.subspaceIdeal) e.le)
      fun x => (restrictSections_restrictSections _ e.ge e.le x).trans (restrictSections_self _ _ x)
  have hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal := Ideal.ext fun a => by
    rw [RingHom.mem_ker, ← map_eq_zero_iff _ hinj, preimageSections_quotientImmersion,
      map_eq_zero_iff _ (quotientSectionsEquiv X c.subspaceIdeal).injective,
      Ideal.Quotient.eq_zero_iff_mem]
  refine exists_kernelEquiv_of_isGeneratedAlong hU c (hgen U hU (e ▸ hT) r d c
    (le_awayFromBoundary (disjoint_boundary_quotientImmersion X hU c.subspaceIdeal)) hker) e hT
    (quotientOperatorsEquiv X c.subspaceIdeal c.quotient) (fun a => ?_) fun i a => ?_
  · exact (quotientOperatorsEquiv_coeff X c.subspaceIdeal c.quotient _).trans
      (congrArg _ (preimageSections_quotientImmersion hU _ a).symm)
  · refine (congrArg _ (preimageSections_quotientImmersion hU _ a)).trans ?_
    refine (evalOperators_quotientOperatorsEquiv c.subspaceIdeal c.quotient _ _).trans ?_
    refine Eq.trans ?_ (preimageSections_quotientImmersion hU _ _).symm
    rw [AlgEquiv.symm_apply_apply]
    exact congrArg _ (c.deriv_quotient_mk i a)

end ClassicalLanglands

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageConnectionHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleHolonomicExtension
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSupportedCover
import Canon.Lemmas.ClassicalLanglands.DModule.SupportEndomorphism

/-!
# Modules generated along an immersion by a simple connection agree off the boundary

Let `f : Z → X` be an immersion of smooth schemes over an algebraically closed field, `Z` connected,
and `L` a simple integrable connection on `Z`. Two quasi-coherent D-modules that vanish on opens
off the boundary missing `Z` and are generated along `Z` by a copy of `L` in adapted coordinates,
as `f_* L` is, are isomorphic off the boundary: locally by Kashiwara's equivalence, and the local
isomorphisms glue as `L` has only constant endomorphisms.

## Main results

* `ClassicalLanglands.exists_kernel_linearEquiv_of_isGeneratedAlong`
* `ClassicalLanglands.nonempty_iso_over_of_locally_iso`
* `ClassicalLanglands.nonempty_iso_over_of_isGeneratedAlong`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}
  [Smooth Z.hom] {A B : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)} {U : X.left.Opens} {hU : IsAffineOpen U}
  {hV : IsAffineOpen (f.left ⁻¹ᵁ U)} {r d : ℕ}
  {c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)}

omit [Smooth Z.hom] in
/-- A module generated along the subscheme by a copy of `L` is supported on it, and its kernel is
the copy: for the operators and the functions of the subspace it is the sections of `L`. -/
theorem exists_kernel_linearEquiv_of_isGeneratedAlong (h : IsGeneratedAlong f B L hU hV c)
    (σ : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal) ≃+*
      differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (hσ : ∀ a, σ (c.quotient.differentialFrame.coeff (Ideal.Quotient.mk _ a)) =
      mulOn Z (f.left ⁻¹ᵁ U) (preimageSections f U a))
    (hσop : ∀ i a, (evalOperators Z hV.isCompact (σ (c.quotient.differentialFrame.op i))).1
      (preimageSections f U a) = preimageSections f U (c.deriv (.inl i) a)) :
    letI := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) B
    letI := Module.compHom (sectionsModule Z L (f.left ⁻¹ᵁ U)) σ.toRingHom
    c.slice.IsTorsion (dSections B U) ∧ Nonempty (sectionsModule Z L (f.left ⁻¹ᵁ U)
      ≃ₗ[differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal)]
        c.slice.kernel (dSections B U)) := by
  obtain ⟨j, hinj, hcoeff, hop, hspan⟩ := h
  let := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) B
  let := Module.compHom (sectionsModule Z L (f.left ⁻¹ᵁ U)) σ.toRingHom
  let : Algebra ℚ Γ(X.left, U) := ((algebraMap k Γ(X.left, U)).comp (algebraMap ℚ k)).toAlgebra
  let : Module ℚ (sectionsModule X B U) := Module.compHom _
    ((c.reindex finSumFinEquiv).differentialFrame.coeff.comp (algebraMap ℚ Γ(X.left, U)))
  have hc : ∀ a u, (c.reindex finSumFinEquiv).differentialFrame.coeff a • j u =
      j (c.quotient.differentialFrame.coeff (c.slice.proj a) • u) := fun a u =>
    (congrArg (· • j u) (coe_differentialFrameOn_coeff X hU _ a)).trans
      ((hcoeff a u).trans (congrArg (fun P => j (P • u)) (hσ a).symm))
  have hgen := span_range_operators_eq_top hU c j hspan
  exact ⟨c.slice.isTorsion_of_generators j hc hgen, ⟨LinearEquiv.ofBijective _
    (c.slice.bijective_kernelEmbedding j hc (fun i u => hop i _ (hσop i) u) hgen hinj)⟩⟩

variable [IsImmersion f.left] [Smooth X.hom] [IsAlgClosed k] [ConnectedSpace Z.left]

/-- **Rigidity of modules generated along a subscheme.** A module that is, on the members of a
cover of an open off the boundary, isomorphic to one generated along `Z` by a simple connection is
isomorphic to it on the open. -/
theorem nonempty_iso_over_of_locally_iso (hL : IsIntegrableConnection L)
    (hLs : IsSimpleDModule L) (hB : isQuasicoherentDModule X B) {W : X.left.Opens}
    (hW : W ≤ f.left.coborderRange)
    (hzeroB : ∀ V, V ≤ W → f.left ⁻¹ᵁ V = ⊥ → Subsingleton (sectionsModule X B V))
    (hgenB : ∀ U (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (r d : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)), U ≤ W →
      RingHom.ker (preimageSections f U) = c.subspaceIdeal → IsGeneratedAlong f B L hU hV c)
    {ι : Type*} (U : ι → X.left.Opens) (hU : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i)
    (φ : ∀ i, A.over (U i) ≅ B.over (U i)) :
    Nonempty (A.over W ≅ B.over W) := by
  have := irreducibleSpace_of_smooth (X := Z)
  let S := closure (Set.range f.left)
  have hrange : S ∩ (W : Set X.left) = Set.range f.left ∩ W :=
    Set.ext fun x => ⟨fun hx => ⟨closure_inter_coborder.le ⟨hx.1, hW hx.2⟩, hx.2⟩,
      fun hx => ⟨subset_closure hx.1, hx.2⟩⟩
  have hS : IsPreirreducible (S ∩ (W : Set X.left)) := by
    rintro u v hu hv ⟨x, ⟨hxS, hxW⟩, hxu⟩ ⟨y, ⟨hyS, hyW⟩, hyv⟩
    obtain ⟨z, hz⟩ := (hrange.le ⟨hxS, hxW⟩).1
    obtain ⟨z', hz'⟩ := (hrange.le ⟨hyS, hyW⟩).1
    obtain ⟨w, ⟨hwu, hwW⟩, hwv⟩ := nonempty_preirreducible_inter
      ((hu.inter W.isOpen).preimage f.left.continuous) (hv.preimage f.left.continuous)
      ⟨z, show f.left z ∈ u ∩ W from hz.symm ▸ ⟨hxu, hxW⟩⟩
      ⟨z', show f.left z' ∈ v from hz'.symm ▸ hyv⟩
    exact ⟨f.left w, ⟨subset_closure ⟨w, rfl⟩, hwW⟩, hwu, hwv⟩
  have hpre : ∀ V : X.left.Opens, Disjoint (V : Set X.left) S → f.left ⁻¹ᵁ V = ⊥ := fun V hV =>
    eq_bot_iff.2 fun z hz => (Set.disjoint_left.1 hV hz (subset_closure ⟨z, rfl⟩)).elim
  refine nonempty_iso_over_of_constant_end hS isClosed_closure hB
    (fun V hV hd => hzeroB V hV (hpre V hd)) (fun V hV x hx => ?_) U hU hcov φ
  obtain ⟨z, rfl⟩ := (hrange.le ⟨hx.2, hV hx.1⟩).1
  obtain ⟨U', hU', hzU', hU'V, h'⟩ := exists_adapted_affineOpen f (hV.trans hW) hx.1
  rcases h' with hbot | ⟨hV', hπ, r, d, c, hc⟩
  · have hmem : z ∈ f.left ⁻¹ᵁ U' := hzU'
    rw [hbot] at hmem
    exact hmem.elim
  have hne : (f.left ⁻¹ᵁ U' : Set Z.left).Nonempty := ⟨z, hzU'⟩
  have hnt := nontrivial_sectionsModule hLs hL hV' hne
  obtain ⟨σ, hσ, hσop⟩ := exists_quotientOperators_ringEquiv hV' c _ hπ hc
  obtain ⟨ht, ⟨e⟩⟩ := exists_kernel_linearEquiv_of_isGeneratedAlong
    (hgenB _ hU' hV' r d c (hU'V.trans hV) hc) σ hσ hσop
  let := Module.compHom (sectionsModule Z L (f.left ⁻¹ᵁ U')) σ.toRingHom
  let := sectionsOperatorsModule hU' (c.reindex finSumFinEquiv) B
  refine ⟨U', hU', hzU', hU'V, (Subtype.val_injective.comp e.injective).nontrivial,
    exists_constantOperator_smul_eq_of_finite_kernel hU' c ⟨ht, ?_, ?_⟩⟩
  · let := CoordinateSystem.kernelModule c (dSections B U')
    let : Module (Γ(X.left, U') ⧸ c.subspaceIdeal) (sectionsModule Z L (f.left ⁻¹ᵁ U')) :=
      Module.compHom _ c.quotient.differentialFrame.coeff
    have hfin := (isIntegrableConnection_iff.1 hL).2 _ hV'
    obtain ⟨G, hG⟩ := exists_finset_eq_sum_mulOn_smul (L := L) (W := f.left ⁻¹ᵁ U')
    have : Module.Finite (Γ(X.left, U') ⧸ c.subspaceIdeal)
        (sectionsModule Z L (f.left ⁻¹ᵁ U')) := ⟨⟨G, eq_top_iff.2 fun l _ => by
      obtain ⟨g, hg⟩ := hG l
      rw [hg]
      refine Submodule.sum_mem _ fun t ht => ?_
      obtain ⟨a, ha⟩ := hπ (g t)
      rw [← ha, ← hσ a]
      exact Submodule.smul_mem _ (Ideal.Quotient.mk _ a) (Submodule.subset_span ht)⟩⟩
    exact Module.Finite.equiv
      { e with map_smul' := fun a l => e.map_smul (c.quotient.differentialFrame.coeff a) l }
  · have := hLs.isSimpleModule_sectionsModule hV' fun A hA => isCompact_inf_of_smooth hA _
    have : IsSimpleModule (differentialOperators k (Γ(X.left, U') ⧸ c.subspaceIdeal))
        (sectionsModule Z L (f.left ⁻¹ᵁ U')) :=
      isSimpleModule_of_addEquiv σ.symm (AddEquiv.refl (sectionsModule Z L (f.left ⁻¹ᵁ U')))
        fun Q x => congrArg (· • x) (σ.apply_symm_apply Q).symm
    exact IsSimpleModule.congr e.symm

/-- **Rigidity off the boundary.** Modules generated along `Z` by the same simple connection are
isomorphic off the boundary. -/
theorem nonempty_iso_over_of_isGeneratedAlong (hL : IsIntegrableConnection L)
    (hLs : IsSimpleDModule L) (hA : isQuasicoherentDModule X A)
    (hB : isQuasicoherentDModule X B) {W : X.left.Opens} (hW : W ≤ f.left.coborderRange)
    (hzeroA : ∀ V, V ≤ W → f.left ⁻¹ᵁ V = ⊥ → Subsingleton (sectionsModule X A V))
    (hzeroB : ∀ V, V ≤ W → f.left ⁻¹ᵁ V = ⊥ → Subsingleton (sectionsModule X B V))
    (hgenA : ∀ U (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (r d : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)), U ≤ W →
      RingHom.ker (preimageSections f U) = c.subspaceIdeal → IsGeneratedAlong f A L hU hV c)
    (hgenB : ∀ U (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (r d : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)), U ≤ W →
      RingHom.ker (preimageSections f U) = c.subspaceIdeal → IsGeneratedAlong f B L hU hV c) :
    Nonempty (A.over W ≅ B.over W) := by
  choose U hU hxU hUW h using fun x : W => exists_adapted_affineOpen f hW x.2
  have hiso : ∀ x, Nonempty (A.over (U x) ≅ B.over (U x)) := fun x => by
    rcases h x with hbot | ⟨hV, hπ, r, d, c, hc⟩
    · have hz : ∀ {M : SheafOfModules.{u} (differentialOperatorSheaf X)},
          (∀ V, V ≤ W → f.left ⁻¹ᵁ V = ⊥ → Subsingleton (sectionsModule X M V)) →
            Limits.IsZero (M.over (U x)) := fun {M} hM =>
        (SheafOfModules.isZero_over_iff M).2 fun V hV => hM V (hV.trans (hUW x))
          (eq_bot_iff.2 ((f.left.preimage_mono hV).trans hbot.le))
      exact ⟨(hz hzeroA).iso (hz hzeroB)⟩
    · obtain ⟨σ, hσ, hσop⟩ := exists_quotientOperators_ringEquiv hV c _ hπ hc
      obtain ⟨htA, ⟨eA⟩⟩ := exists_kernel_linearEquiv_of_isGeneratedAlong
        (hgenA _ (hU x) hV r d c (hUW x) hc) σ hσ hσop
      obtain ⟨htB, ⟨eB⟩⟩ := exists_kernel_linearEquiv_of_isGeneratedAlong
        (hgenB _ (hU x) hV r d c (hUW x) hc) σ hσ hσop
      let := Module.compHom (sectionsModule Z L (f.left ⁻¹ᵁ U x)) σ.toRingHom
      let := sectionsOperatorsModule (hU x) (c.reindex finSumFinEquiv) A
      let := sectionsOperatorsModule (hU x) (c.reindex finSumFinEquiv) B
      exact nonempty_iso_over_of_kernel hA hB (hU x) c htA htB (eA.symm.trans eB)
  exact nonempty_iso_over_of_locally_iso hL hLs hB hW hzeroB hgenB U hUW
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩) fun x => (hiso x).some

end ClassicalLanglands

/-
Resolutions in C↑ give resolutions over the quotient in its presentation by positions.
-/
import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.FoamCategories.Webster.Proofs.OneRed.LowFinite
import Canon.FoamCategories.Webster.Proofs.OneRed.QuotientResolutions
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Canon.Lemmas.FloerLinks.Webster.Proofs.ProjectiveSpan
import Canon.Lemmas.GradedModule.InduceFinite
import Canon.Lemmas.GradedModule.RestrictProjective

/-!
# From a block to its presentation by positions

The two presentations of a block of one red strand are isomorphic as graded algebras, so
resolutions in `C↑` of the modules of a block give resolutions of the same slope over the
presentation by positions.

## Main results

* `FloerLinks.Webster.OneRed.hasQuotientResolutions_of_hasUpperResolutions`
-/

noncomputable section

universe u v

open CategoryTheory Limits GradedModuleCatB

namespace FloerLinks.Webster.OneRed

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  (hQ : IsParameterPolynomials C Q) (lam : Fin 1 → I → ℕ) (μ : I →₀ ℕ)

/-- **Resolutions in `C↑` give resolutions over the presentation by positions.** -/
theorem hasQuotientResolutions_of_hasUpperResolutions
    (h : HasUpperResolutions C Q D lam (Finsupp.toMultiset μ)) :
    HasQuotientResolutions (isParameterPolynomials_scaledDatum (D := D) hQ).toOther lam μ D := by
  classical
  obtain ⟨c, hc⟩ := h
  let hQ' := isParameterPolynomials_scaledDatum (D := D) hQ
  let α := TensorProductAlgebra.otherEquiv hQ' lam (rfl : Finsupp.toMultiset μ = _)
  let ψ : Canon.TensorProductAlgebra hQ'.toOther lam μ →ₙ+*
      TensorProductAlgebra Q lam (Finsupp.toMultiset μ) :=
    α.symm.toAlgHom.toRingHom.toNonUnitalRingHom
  let φ : TensorProductAlgebra Q lam (Finsupp.toMultiset μ) →ₙ+*
      Canon.TensorProductAlgebra hQ'.toOther lam μ :=
    α.toAlgHom.toRingHom.toNonUnitalRingHom
  have hψ : ∀ n, ∀ a ∈ Canon.TensorProductAlgebra.degreePiece hQ'.toOther lam μ n,
      ψ a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam
        (Finsupp.toMultiset μ) n := fun n a ha => by
    show α.symm a ∈ _
    simpa only [scaledDatum_pairing, scaledDatum_d] using
      TensorProductAlgebra.otherEquiv_symm_mem_grading hQ'
        (rfl : Finsupp.toMultiset μ = _) ha
  have hφ : ∀ n, ∀ a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam
      (Finsupp.toMultiset μ) n,
      φ a ∈ Canon.TensorProductAlgebra.degreePiece hQ'.toOther lam μ n := fun n a ha =>
    TensorProductAlgebra.otherEquiv_mem_degreePiece hQ' (rfl : Finsupp.toMultiset μ = _)
      (by simpa only [scaledDatum_pairing, scaledDatum_d] using ha)
  have hone : ψ 1 = 1 := map_one α.symm
  have hφψ : ∀ a, φ (ψ a) = a := α.apply_symm_apply
  let G := restrict ψ hψ
  -- projective modules go to projective ones
  have hreg : isFGProjective (Canon.TensorProductAlgebra.degreePiece hQ'.toOther lam μ)
      (G.obj (regular (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam
        (Finsupp.toMultiset μ)))) := by
    let e : Canon.TensorProductAlgebra hQ'.toOther lam μ ≃ₗ[
        Canon.TensorProductAlgebra hQ'.toOther lam μ] (G.obj (regular (TensorProductAlgebra.grading
          (form C D) (symmetrizer C D) Q lam (Finsupp.toMultiset μ)))).carrier :=
      { toFun := fun a => ⟨ψ a, show ψ 1 * ψ a = ψ a by rw [← map_mul, one_mul]⟩
        map_add' := fun a b => Subtype.ext (map_add ψ a b)
        map_smul' := fun a b => Subtype.ext (map_mul ψ a b)
        invFun := fun y => φ y.1
        left_inv := hφψ
        right_inv := fun y => Subtype.ext (α.symm_apply_apply y.1) }
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  refine ⟨c, fun m X hX hm => ?_⟩
  let X₀ : Mod C Q D lam (Finsupp.toMultiset μ) :=
    ⟨(restrict φ hφ).obj X, isFiniteDimensional_restrict φ hφ (fun r a => map_smul α r a) X hX⟩
  obtain ⟨S, hS₀, hS⟩ := hc m X₀ fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
    Subtype.ext (by
      have hx' : x.1 ∈ X.deg j := hx
      rw [hm j hj, AddSubgroup.mem_bot] at hx'
      exact hx')
  refine ⟨fun n Y => ∃ V : Mod C Q D lam (Finsupp.toMultiset μ), S n V ∧
    Nonempty (G.obj V.obj ≅ Y), ⟨X₀, hS₀, ⟨?_⟩⟩, ?_⟩
  · exact
      { hom := ofLinearMap
          { toFun := fun x => x.1.1
            map_add' := fun _ _ => rfl
            map_smul' := fun a x => congrArg (· • x.1.1) (hφψ a) } fun _ _ hx => hx
        inv := ofLinearMap
          { toFun := fun x => ⟨⟨x, show φ 1 • x = x by rw [show φ 1 = 1 from map_one α, one_smul]⟩, Subtype.ext (by
              show φ (ψ 1) • x = x
              rw [hφψ, one_smul])⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun a x => Subtype.ext (Subtype.ext (congrArg (· • x) (hφψ a)).symm) }
          fun _ _ hx => hx
        hom_inv_id := hom_ext_apply fun _ => rfl
        inv_hom_id := hom_ext_apply fun _ => rfl }
  rintro n Y ⟨V, hV, ⟨e⟩⟩
  obtain ⟨P, π, hP, hlow, _, hker⟩ := hS n V hV
  have hfg : isFGProjective _ P.obj := ⟨(finiteModules_iff_finite C Q D lam _ _).1 P.2,
    (projective_mod_iff C Q D lam _ P).1 hP⟩
  have hGP := isFGProjective_restrict_obj ψ hψ hreg hfg
  let F := TensorProductAlgebra.finiteModules (form C D) (symmetrizer C D) Q lam
    (Finsupp.toMultiset μ)
  have := F.preservesKernels_ι π
  have := F.preservesCokernels_ι π
  have : Epi π.hom := by
    refine Abelian.epi_of_cokernel_π_eq_zero _ ?_
    have hz : F.ι.map (cokernel.π π) ≫ (PreservesCokernel.iso F.ι π).hom = cokernel.π π.hom :=
      PreservesCokernel.π_iso_hom F.ι π
    rw [← hz, cokernel.π_of_epi, Functor.map_zero, zero_comp]
  have : Epi (G.map π.hom) := by
    refine ⟨fun g g' hg => hom_ext_apply fun y => ?_⟩
    obtain ⟨x, hx⟩ := surjective_of_epi_hom π.hom y.1
    have hx' : ψ 1 • x = x := by rw [hone, one_smul]
    rw [show y = (G.map π.hom).1 ⟨x, hx'⟩ from Subtype.ext hx.symm]
    exact congrArg (fun t : G.obj P.obj ⟶ _ => t.1 ⟨x, hx'⟩) hg
  refine ⟨G.obj P.obj, G.map π.hom ≫ e.hom, projective_of_isFGProjective hGP,
    ⟨hGP.1, fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (by
      have hx' : x.1 ∈ P.obj.deg j := hx
      rw [hlow j hj, AddSubgroup.mem_bot] at hx'
      exact hx')⟩, inferInstance, kernel π, hker, ⟨?_⟩⟩
  let e₀ : (kernel π).obj ≅ kernelObj π.hom :=
    PreservesKernel.iso F.ι π ≪≫
      IsLimit.conePointUniqueUpToIso (kernelIsKernel π.hom) (kernelIsLimit π.hom)
  let e₁ : G.obj (kernelObj π.hom) ≅ kernelObj (G.map π.hom) :=
    { hom := ofLinearMap
        { toFun := fun x => ⟨⟨x.1.1, by show ψ 1 • x.1.1 = x.1.1; rw [hone, one_smul]⟩,
            Subtype.ext x.1.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } fun _ _ hx => hx
      inv := ofLinearMap
        { toFun := fun x => ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, Subtype.ext (by
              show ψ 1 • x.1.1 = x.1.1
              rw [hone, one_smul])⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } fun _ _ hx => hx
      hom_inv_id := hom_ext_apply fun _ => rfl
      inv_hom_id := hom_ext_apply fun _ => rfl }
  exact G.mapIso e₀ ≪≫ e₁ ≪≫
    IsLimit.conePointUniqueUpToIso (kernelIsLimit (G.map π.hom)) (kernelIsKernel _) ≪≫
    (kernelCompMono _ _).symm

end FloerLinks.Webster.OneRed

end

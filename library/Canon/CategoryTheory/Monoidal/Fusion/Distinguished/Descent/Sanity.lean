import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.Descent
import Canon.Models.EnvelopingVecQ
import Mathlib.CategoryTheory.Adjunction.Unique

namespace DescentSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction EnvelopingVecQ Limits
open scoped EnvelopingVecQ

/-- EGNO Theorem 7.10.1, proof, step (1), at `Vec_ℚ` acting on itself with `M = ℚ²`
(`A = End(ℚ²)`): `F` is bijective on maps `ℚ² ⊗ ℚ² ⟶ ℚ²`. -/
theorem map_bijective_of_free_qTwo :
    Function.Bijective (fun f : qTwo ⊙ₗ qTwo ⟶ qTwo => (internalHomModFunctor V qTwo).map f) :=
  internalHomModFunctor_map_bijective_of_free V qTwo qTwo qTwo

/-- EGNO Theorem 7.10.1, step (1), transported along `1 ⊗ ℚ² ≅ ℚ²`: `F` is bijective on the
endomorphisms of `ℚ²`, and it separates the identity from the coordinate swap `σ` (a reading of
`F` that forgot the map, or sent every map to the unit of `A`, fails here). -/
theorem map_id_ne_map_swap_qTwo :
    (internalHomModFunctor V qTwo).map (𝟙 qTwo) ≠ (internalHomModFunctor V qTwo).map qTwoSwap := by
  have hb := internalHomModFunctor_map_bijective_of_iso V (λₗ qTwo) qTwo
  intro h
  have h' := hb.1 h
  have hv := congr_arg (fun g : qTwo ⟶ qTwo => g.hom.hom (Pi.single (0 : Fin 2) (1 : ℚ)) 0) h'
  simp [qTwoSwap, LinearMap.funLeft] at hv

/-- EGNO Theorem 7.10.1, its fully faithful half, under the printed conditions, at `Vec_ℚ` over
itself with `M = ℚ²`: (ii) every `n` receives the split epimorphism `n ⊗ ℚ² ⟶ n`,
`x ⊗ v ↦ v₀ x`; (i) `Hom(ℚ², -) ≅ - ⊗ (ℚ²)*` preserves epimorphisms. Then `F` is full and
faithful, and the presentation step (2) applies directly at `n = ℚ²`. The last clause takes
condition (i) in its printed form, right exactness (`PreservesFiniteColimits`): `Hom(ℚ², -)` is
isomorphic to the left adjoint `- ⊗ (ℚ²)*`. -/
theorem full_faithful_qTwo :
    (internalHomModFunctor V qTwo).Full ∧ (internalHomModFunctor V qTwo).Faithful ∧
      Function.Bijective (fun f : qTwo ⟶ qTwo => (internalHomModFunctor V qTwo).map f) ∧
      ((internalHomModFunctor V qTwo).Full ∧ (internalHomModFunctor V qTwo).Faithful) := by
  have hgen : ∀ n : V, ∃ (X : V) (p : X ⊙ₗ qTwo ⟶ n), Epi p := by
    intro n
    have h2 : 0 < Module.finrank ℚ qTwo := by simp
    refine ⟨n, n ◁ bπ qTwo ⟨0, h2⟩ ≫ (ρ_ n).hom, ?_⟩
    have hs : ((ρ_ n).inv ≫ n ◁ bι qTwo ⟨0, h2⟩) ≫ (n ◁ bπ qTwo ⟨0, h2⟩ ≫ (ρ_ n).hom) =
        𝟙 n := by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, bι_bπ, if_pos rfl,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    have := IsSplitEpi.mk' ⟨_, hs⟩
    infer_instance
  let adj : actionRight V qTwo ⊣ tensorRight qTwoᘁ :=
    (tensorRightAdjunction qTwo qTwoᘁ).ofNatIsoLeft (Iso.refl _)
  have : (internalHomFunctor V qTwo).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso
      (Adjunction.rightAdjointUniq adj (internalHomAdjunction V qTwo))
  have hla : (internalHomFunctor V qTwo).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (Adjunction.rightAdjointUniq adj (internalHomAdjunction V qTwo))
  refine ⟨internalHomModFunctor_full V qTwo hgen, internalHomModFunctor_faithful V qTwo hgen,
    ?_, internalHomModFunctor_full_faithful V qTwo inferInstance hgen⟩
  obtain ⟨X, p, hp⟩ := hgen qTwo
  obtain ⟨Y, q, hq⟩ := hgen (kernel p)
  exact internalHomModFunctor_map_bijective_of_presentation V (q ≫ kernel.ι p) p _
    (isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p)) q rfl) qTwo

/-- DEGENERATE (the `Vec_ℚ` envelope, `A ≅ 1`). EGNO Proposition 7.18.5 (a), fully faithful half:
`Hom(1, -)` is bijective on the endomorphisms of `ℚ²`. -/
theorem envelope_map_bijective_qTwo :
    Function.Bijective
      (fun f : qTwo ⟶ qTwo => (internalHomModFunctor V (𝟙_ V)).map f) :=
  EnvelopingCategory.internalHomModFunctor_map_bijective (E := envelopingV) bimIso qTwo qTwo

/-- DEGENERATE (the `Vec_ℚ` envelope). The preimage, under the fully faithful `Hom(1, -)`, of
`Hom(1, σ)` for the coordinate swap `σ` of `ℚ²`, computed on a vector: it sends `e₀` to `e₁`
(a preimage read as the identity, or as zero, fails). -/
theorem envelope_preimage_swap_apply :
    ((EnvelopingCategory.internalHomModFunctorFullyFaithful (E := envelopingV) bimIso).preimage
      ((internalHomModFunctor V (𝟙_ V)).map qTwoSwap)).hom.hom (Pi.single (0 : Fin 2) (1 : ℚ)) =
      Pi.single (1 : Fin 2) (1 : ℚ) := by
  rw [Functor.FullyFaithful.preimage_map]
  ext i
  fin_cases i <;> simp [qTwoSwap, LinearMap.funLeft]

/-- DEGENERATE (the `Vec_ℚ` envelope). `(V ⊠ 1) ⊗ A ≅ Hom(1, V)` is natural for the coordinate
swap `σ` of `ℚ²`, an automorphism that is not a scalar. -/
theorem freeModuleIso_naturality_swap :
    (envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ≫
      (EnvelopingCategory.freeModuleIso bimIso qTwo).hom =
    (EnvelopingCategory.freeModuleIso bimIso qTwo).hom ≫
      (internalHomModFunctor V (𝟙_ V)).map qTwoSwap :=
  EnvelopingCategory.freeModuleIso_naturality bimIso qTwoSwap

/-- DEGENERATE (the `Vec_ℚ` envelope). Descent (EGNO Proposition 7.18.5 (a)) separates
`(σ ⊠ 1) ⊗ id_A` from `(id ⊠ 1) ⊗ id_A` for the coordinate swap `σ` of `ℚ²`. -/
theorem freeModuleMap_swap_ne_id :
    (envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ≠
      (envelopingV.tensor.map (𝟙 qTwo)).app (𝟙_ V) ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) := by
  intro h
  have h' := (EnvelopingCategory.freeModuleMap_bijective qTwo qTwo bimIso).1 h
  have hv := congr_arg (fun g : qTwo ⟶ qTwo => g.hom.hom (Pi.single (0 : Fin 2) (1 : ℚ)) 0) h'
  simp [qTwoSwap, LinearMap.funLeft] at hv

/-- DEGENERATE (the `Vec_ℚ` envelope). Descent of `(σ ⊠ 1) ⊗ id_A`, for the coordinate swap `σ`
of `ℚ²`, computed on a vector: it sends `e₀` to `e₁` (a descent read as the identity fails). -/
theorem descend_swap_apply :
    (EnvelopingCategory.descend (E := envelopingV) bimIso
      ((envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V))).hom.hom (Pi.single (0 : Fin 2) (1 : ℚ)) =
      Pi.single (1 : Fin 2) (1 : ℚ) := by
  rw [EnvelopingCategory.descend_map]
  ext i
  fin_cases i <;> simp [qTwoSwap, LinearMap.funLeft]

/-- DEGENERATE (the `Vec_ℚ` envelope). The isomorphism `(σ ⊠ 1) ⊗ id_A` of free right
`A`-modules (`σ` the coordinate swap of `ℚ²`, an involution) descends to an isomorphism of `ℚ²`
sending `e₀` to `e₁`: the form in which EGNO obtain `δ_V` from `δ̃_V`. -/
theorem descendIso_swap_apply :
    ∃ g : (envelopingV.tensor.obj qTwo).obj (𝟙_ V) ⊙ₗ (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ≅
        (envelopingV.tensor.obj qTwo).obj (𝟙_ V) ⊙ₗ (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V),
      g.hom = (envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ∧
      (EnvelopingCategory.descendIso bimIso g).hom.hom.hom (Pi.single (0 : Fin 2) (1 : ℚ)) =
        Pi.single (1 : Fin 2) (1 : ℚ) := by
  have hσ : qTwoSwap ≫ qTwoSwap = 𝟙 qTwo := by
    ext v i
    fin_cases i <;> simp [qTwoSwap, LinearMap.funLeft]
  have hinv : (envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
      (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ≫ (envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
      (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) = 𝟙 _ := by
    rw [← comp_actionHomLeft, ← NatTrans.comp_app, ← Functor.map_comp, hσ,
      CategoryTheory.Functor.map_id, NatTrans.id_app, id_actionHomLeft]
  refine ⟨⟨_, _, hinv, hinv⟩, rfl, ?_⟩
  change (EnvelopingCategory.descend bimIso
      ((envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V))).hom.hom (Pi.single (0 : Fin 2) (1 : ℚ)) = _
  exact descend_swap_apply

end DescentSanity

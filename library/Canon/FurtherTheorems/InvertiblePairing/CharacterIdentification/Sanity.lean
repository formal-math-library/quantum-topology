/-
Tests of the canonical identification of the tensor automorphisms of the identity functor with the
characters of a grading group.
-/
import Canon.Lemmas.TensorCat.UniversalGrading.IdentityAut
import Canon.FurtherTheorems.InvertiblePairing.CharacterIdentification
import Canon.TensorCat.UniversalGrading.Sanity

/-!
# The canonical identification: tests

* For the universal grading of a fusion category there is exactly one canonical identification.
* The character of `ψ` is the homomorphism that the universal grading gives for the grading by the
  scalars by which `ψ` acts.
* For the vector spaces graded by a finite group `G` the automorphism that acts on the vectors of
  degree `g` by `χ g` corresponds to the character `χ`, and not to the inverse character.
-/

namespace FurtherTheorems.InvertiblePairing

open CategoryTheory CategoryTheory.Limits TensorCat

universe w w₁ v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : Type w₁} [Group U] {γ : Grading U C}
  {e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ)}

/-- If `ψ` acts by the scalar `c` on a non-zero object of degree `u`, then `c` is the value of its
character at `u`. -/
theorem apply_eq_of_app_eq (he : IsCharacterIdentification γ e)
    (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) {u : U} {Y : C} (hY : γ.component u Y)
    (hY0 : ¬ IsZero Y) {c : kˣ} (hc : ψ.hom.hom.app Y = (c : k) • 𝟙 Y) : e ψ u = c :=
  Units.ext (smul_id_inj (fun h => hY0 ((IsZero.iff_id_eq_zero _).2 h))
    ((he ψ u Y hY).symm.trans hc))

/-- A faithful grading has at most one canonical identification. -/
theorem isCharacterIdentification_unique (hγ : γ.IsFaithful)
    {e' : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ)} (he : IsCharacterIdentification γ e)
    (he' : IsCharacterIdentification γ e') : e = e' :=
  MulEquiv.ext fun ψ => MonoidHom.ext fun u => by
    obtain ⟨Y, hY, hY0⟩ := hγ u
    exact apply_eq_of_app_eq he ψ hY hY0 (he' ψ u Y hY)

/-- The universal grading of a fusion category over an algebraically closed field has exactly one
canonical identification. -/
theorem existsUnique_isCharacterIdentification [IsAlgClosed k] [IsFusion k C] (hγ : γ.IsUniversal) :
    ∃! e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ), IsCharacterIdentification γ e := by
  obtain ⟨e, he⟩ := exists_mulEquiv_autIdentity_characters k γ hγ.1
    (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists)
  exact ⟨e, he, fun e' he' => isCharacterIdentification_unique hγ.1 he' he⟩

/-- The character of `ψ` is the homomorphism from the universal grading to the grading of `C` by the
scalars by which `ψ` acts. -/
theorem eq_apply_iff_of_scalars (he : IsCharacterIdentification γ e) (hγ : γ.IsFaithful)
    (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (δ : Grading kˣ C)
    (hδ : ∀ (c : kˣ) (Y : C), δ.component c Y ↔ ψ.hom.hom.app Y = (c : k) • 𝟙 Y) (f : U →* kˣ) :
    f = e ψ ↔ ∀ (u : U) (Y : C), γ.component u Y → δ.component (f u) Y := by
  refine ⟨?_, fun h => MonoidHom.ext fun u => ?_⟩
  · rintro rfl u Y hY
    exact (hδ _ Y).2 (he ψ u Y hY)
  · obtain ⟨Y, hY, hY0⟩ := hγ u
    exact (apply_eq_of_app_eq he ψ hY hY0 ((hδ _ Y).1 (h u Y hY))).symm

/-- The identification with the inverse characters is canonical only if all characters have order at
most two. -/
theorem isCharacterIdentification_inv_iff (he : IsCharacterIdentification γ e)
    (hγ : γ.IsFaithful) :
    IsCharacterIdentification γ (e.trans (MulEquiv.inv (U →* kˣ))) ↔
      ∀ χ : U →* kˣ, χ ^ 2 = 1 := by
  refine ⟨fun h χ => ?_, fun h ψ u Y hY => ?_⟩
  · have h1 := DFunLike.congr_fun (isCharacterIdentification_unique hγ h he) (e.symm χ)
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.inv_apply] at h1
    rw [sq, ← inv_eq_iff_mul_eq_one, h1]
  · have h1 : (e ψ)⁻¹ = e ψ := inv_eq_iff_mul_eq_one.2 ((sq (e ψ)).symm.trans (h (e ψ)))
    rw [MulEquiv.trans_apply, MulEquiv.inv_apply, h1]
    exact he ψ u Y hY

/-- The vector spaces graded by a finite group `G` have a canonical identification, for which the
automorphism that multiplies the vectors of each degree `g` by `χ g` corresponds to the character
`χ`. -/
theorem exists_isCharacterIdentification_vecG (k : Type) [Field k] [IsAlgClosed k] (G : Type)
    [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 (VecG k ω))) ≃* (G →* kˣ),
      IsCharacterIdentification (VecG.gradingOfHom (MonoidHom.id G)) e ∧
      ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 (VecG k ω)))) (χ : G →* kˣ),
        (∀ g : G, ψ.hom.hom.app (VecG.single k ω g) = ((χ g : kˣ) : k) • 𝟙 _) → e ψ = χ := by
  obtain ⟨e, he, -⟩ :=
    existsUnique_isCharacterIdentification (k := k) (UniversalGradingSanity.isUniversal_vecG k ω)
  exact ⟨e, he, fun ψ χ h => MonoidHom.ext fun g => apply_eq_of_app_eq he ψ
    (VecG.fibre_single (MonoidHom.id G) g) (VecG.not_isZero_single g) (h g)⟩

end FurtherTheorems.InvertiblePairing

/-
The horizontal fusions of two sectors are one sector up to unitary isomorphism.
-/
import Canon.Lemmas.ConformalNet.Dual.GluingUnique
import Canon.Lemmas.FurtherNotions.ConformalNets.HorizontalDetermined
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves

/-!
# The horizontal fusion of two sectors

## Main results

* `ConformalNet.Sector.exists_isHorizontalFusion_iff_unitary`: two sectors between defects have a
  horizontal fusion, and the other ones are the sectors that are unitarily isomorphic to it.
-/

open VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ : BicolouredNet A C} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L L' : Sector F₁ F₂}

/-- Two horizontal fusions of the same sectors are unitarily isomorphic. -/
theorem IsHorizontalFusion.exists_unitary_hom (h : IsHorizontalFusion φ ψ H K L)
    (h' : IsHorizontalFusion φ ψ H K L') :
    ∃ (f : Hom L L') (V : L.space ≃ₗᵢ[ℂ] L'.space), ∀ v, f.toCLM v = V v := by
  obtain ⟨G, U, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨G', U', k₁, k₂, k₃, k₄, k₅, k₆⟩ := h'
  obtain ⟨e, he₁, he₂⟩ := G'.exists_transport_both G (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
  obtain ⟨f, hf⟩ := FurtherNotions.ConformalNets.exists_horizontalComparison
    (⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ : IsHorizontalFusionUnitary φ ψ L G U)
    (⟨fun J hJ x => he₁ _ _ _ (fun _ => rfl) (k₁ J hJ x),
      fun J hJ y => he₂ _ _ _ (fun _ => rfl) (k₂ J hJ y),
      fun I hI x => he₁ _ _ _ (fun _ => rfl) (k₃ I hI x),
      fun I hI y => he₂ _ _ _ (fun _ => rfl) (k₄ I hI y),
      fun I hI x => he₁ _ _ _ (fun _ => rfl) (k₅ I hI x),
      fun I hI y => he₂ _ _ _ (fun _ => rfl) (k₆ I hI y)⟩ :
      IsHorizontalFusionUnitary φ ψ L' G (e.symm.trans U'))
  exact ⟨f, U.symm.trans (e.symm.trans U'), fun v =>
    (congrArg f.toCLM (U.apply_symm_apply v)).symm.trans (hf (U.symm v))⟩

/-- A sector that is unitarily isomorphic to a horizontal fusion is one. -/
theorem IsHorizontalFusion.of_unitary_hom (h : IsHorizontalFusion φ ψ H K L) (f : Hom L L')
    (V : L.space ≃ₗᵢ[ℂ] L'.space) (hV : ∀ v, f.toCLM v = V v) :
    IsHorizontalFusion φ ψ H K L' := by
  obtain ⟨G, U, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have key : ∀ {T : L.space →L[ℂ] L.space} {T' : L'.space →L[ℂ] L'.space},
      f.toCLM ∘L T = T' ∘L f.toCLM →
        U.symm.conjStarAlgEquiv T = (U.trans V).symm.conjStarAlgEquiv T' := fun {T T'} e => by
    ext v
    have hv : V (T (U v)) = T' (V (U v)) := by
      rw [← hV, ← hV]
      exact DFunLike.congr_fun e (U v)
    exact congrArg U.symm ((V.symm_apply_apply _).symm.trans (congrArg V.symm hv))
  exact ⟨G, U.trans V, fun J hJ x => key (f.comm_white J hJ x) ▸ h₁ J hJ x,
    fun J hJ y => key (f.comm_black J hJ y) ▸ h₂ J hJ y,
    fun I hI x => key (f.comm_upper I hI _) ▸ h₃ I hI x,
    fun I hI y => key (f.comm_upper I hI _) ▸ h₄ I hI y,
    fun I hI x => key (f.comm_lower I hI _) ▸ h₅ I hI x,
    fun I hI y => key (f.comm_lower I hI _) ▸ h₆ I hI y⟩

/-- For defects between conformal nets, horizontal fusion gives every two sectors `H` and `K` one
sector `L` up to unitary isomorphism. -/
theorem exists_isHorizontalFusion_iff_unitary (hA : A.IsConformal) (hB : B.IsConformal)
    (hC : C.IsConformal) (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (hD₁ : D₁.IsDefect) (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect)
    (hF₁ : F₁.IsDefect) (hF₂ : F₂.IsDefect) (H : Sector D₁ E₁) (K : Sector D₂ E₂) :
    ∃ L : Sector F₁ F₂, ∀ L', IsHorizontalFusion φ ψ H K L' ↔
      ∃ (f : Hom L L') (V : L.space ≃ₗᵢ[ℂ] L'.space), ∀ v, f.toCLM v = V v := by
  obtain ⟨L, hL⟩ := exists_horizontalFusion hA hB hC φ ψ hD₁ hD₂ hE₁ hE₂ hF₁ hF₂ H K
  exact ⟨L, fun L' => ⟨fun h => hL.exists_unitary_hom h, fun ⟨f, V, hV⟩ =>
    hL.of_unitary_hom f V hV⟩⟩

end ConformalNet.Sector

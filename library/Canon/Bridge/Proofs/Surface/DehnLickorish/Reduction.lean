/-
Humphries systems on a closed oriented surface and on a model surface of the other part of the library.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.Surface.CrossOnce
import Canon.Surface.HumphriesSystem

/-!
# Reduction of the theorems on Humphries' twists to a model surface

A Humphries system with Dehn twists gives positive bands on the model whose cores form a
Humphries system and whose twist classes correspond to the twists.

* `Surface.IsHumphriesSystem.image`: systems are carried by homeomorphisms;
* `Surface.DehnLickorish.exists_model_bands`: a system with twists read on the model;
* `Surface.DehnLickorish.exists_fin_twists`: generation by `2 g + 1` twists in the finite form.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- There are at most `2 g + 1` labels. -/
theorem card_humphriesIndices_le {g : ℕ} : (humphriesIndices g).card ≤ 2 * g + 1 := by
  unfold humphriesIndices
  split <;> simp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Non-separating curves are carried by homeomorphisms. -/
theorem IsNonseparatingCurve.image {C : Set X} (h : IsNonseparatingCurve C) (φ : X ≃ₜ Y) :
    IsNonseparatingCurve (φ '' C) := by
  obtain ⟨⟨γ, hγ, rfl⟩, hc⟩ := h
  refine ⟨⟨φ ∘ γ, φ.isEmbedding.comp hγ, range_comp φ γ⟩, ?_⟩
  rw [← φ.image_compl]
  exact hc.image φ φ.continuous.continuousOn

/-- Humphries systems are carried by homeomorphisms. -/
theorem IsHumphriesSystem.image {g : ℕ} {c : ℕ → Set X} (h : IsHumphriesSystem g c)
    (φ : X ≃ₜ Y) : IsHumphriesSystem g fun i => φ '' c i where
  isNonseparatingCurve i hi := (h.isNonseparatingCurve i hi).image φ
  crossOnce i hi j hj hij := (h.crossOnce i hi j hj hij).image φ.isOpenEmbedding
  disjoint i hi j hj hne hij :=
    disjoint_image_of_injective φ.injective (h.disjoint i hi j hj hne hij)

namespace DehnLickorish

open Canon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} {Sg : ClosedOriented S g}
  {T : Canon.ClosedOrientedManifold 2} {Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier}
  (hΦ : Sg.orientation.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)

include hΦ in
/-- A Humphries system with Dehn twists, read on the model: positive bands whose cores form a
system, with the twist classes as the images of the twists; so generation is read there. -/
theorem exists_model_bands {c : ℕ → Set S} {τ : ℕ → Mod Sg.orientation (∅ : Set S)}
    (hc : IsHumphriesSystem g c)
    (hτ : ∀ i ∈ humphriesIndices g, IsDehnTwist Sg.orientation ∅ (c i) (τ i)) :
    ∃ (e : humphriesIndices g → ℝ × ℝ → T.carrier) (he : ∀ i, Canon.IsAnnularBand (𝓡 2) (e i)),
      (∀ i, Canon.IsOrientationPreserving Skein.Torus.planeManifoldOrientation T.orientation
        (e i)) ∧
      (∀ i, range (fun x : ℝ => e i (x, 0)) = Φ '' c i) ∧
      IsHumphriesSystem g (fun i => Φ '' c i) ∧
      ((∀ H : Subgroup (MappingClassGroup T.orientation (∅ : Set T.carrier)),
          (∀ i, Band.twistClass T.orientation (he i) 1 ∈ H) → H = ⊤) →
        Subgroup.closure (τ '' (humphriesIndices g : Set ℕ)) = ⊤) := by
  choose e he hpos hcore hcls using fun i : humphriesIndices g =>
    exists_twistClass_of_isDehnTwist Φ hΦ (hτ i i.2)
  refine ⟨e, he, hpos, hcore, hc.image Φ.toHomeomorph, fun h => ?_⟩
  set Ψ := modEquivOtherOfDiffeomorph Φ hΦ
  have htop := h ((Subgroup.closure (τ '' (humphriesIndices g : Set ℕ))).map Ψ.toMonoidHom)
    fun i => ⟨τ i, Subgroup.subset_closure ⟨i, i.2, rfl⟩, hcls i⟩
  rwa [← Subgroup.map_top_of_surjective Ψ.toMonoidHom Ψ.surjective,
    (Subgroup.map_injective Ψ.injective).eq_iff] at htop

omit hΦ in
/-- Generation by the twists about the labelled curves, in the finite form. -/
theorem exists_fin_twists {c : ℕ → Set S} {τ : ℕ → Mod Sg.orientation (∅ : Set S)}
    (hc : IsHumphriesSystem g c)
    (hτ : ∀ i ∈ humphriesIndices g, IsDehnTwist Sg.orientation ∅ (c i) (τ i))
    (h : Subgroup.closure (τ '' (humphriesIndices g : Set ℕ)) = ⊤) :
    ∃ (n : ℕ) (d : Fin n → Set S) (T : Fin n → Mod Sg.orientation (∅ : Set S)),
      n ≤ 2 * g + 1 ∧
      (∀ i, IsNonseparatingCurve (d i) ∧ IsDehnTwist Sg.orientation ∅ (d i) (T i)) ∧
        Subgroup.closure (Set.range T) = ⊤ := by
  refine ⟨_, fun i => c ((humphriesIndices g).equivFin.symm i),
    fun i => τ ((humphriesIndices g).equivFin.symm i), card_humphriesIndices_le,
    fun i => ⟨hc.isNonseparatingCurve _ (Subtype.property _), hτ _ (Subtype.property _)⟩, ?_⟩
  rw [← h]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, Subtype.property _, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(humphriesIndices g).equivFin ⟨k, hk⟩, by simp⟩

end DehnLickorish

end Surface

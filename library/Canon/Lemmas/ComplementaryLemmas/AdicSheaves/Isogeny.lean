import Canon.AlgebraicGeometry.Perverse.Adic.Sheaf
import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Localization
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Morphisms up to isogeny

In a preadditive category localised at the `ℓ`-isogenies two morphisms become equal exactly if they
are equal after multiplication with a power of `ℓ`.

## Main results

* `ComplementaryLemmas.AdicSheaves.isogenies_map_eq_iff`
* `ComplementaryLemmas.AdicSheaves.exists_pow_nsmul_id_eq_zero`: objects that a power of `ℓ` kills are
  isomorphic up to isogeny only to such objects.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace ComplementaryLemmas.AdicSheaves

variable {C : Type u} [Category.{v} C] [Preadditive C] {ℓ : ℕ}

/-- Multiplication with a number that is invertible in the ring is an isomorphism. -/
theorem isIso_nsmul_id {A : Type*} [CommRing A] {n : ℕ} (h : IsUnit (n : A)) (M : ModuleCat.{v} A) :
    IsIso (n • 𝟙 M) := by
  obtain ⟨u, hu⟩ := h
  have h' : n • 𝟙 M = (u : A) • 𝟙 M := by rw [hu, Nat.cast_smul_eq_nsmul]
  rw [h']
  exact ⟨(↑u⁻¹ : A) • 𝟙 M, by simp [smul_smul], by simp [smul_smul]⟩

/-- Additive functors to modules over a ring in which `ℓ` is invertible invert `ℓ`-isogenies. -/
theorem isInvertedBy_isogenies {A : Type*} [CommRing A] (h : IsUnit (ℓ : A))
    (F : C ⥤ ModuleCat.{w} A) [F.Additive] : (MorphismProperty.isogenies C ℓ).IsInvertedBy F := by
  rintro X Y f ⟨g, k, h₁, h₂⟩
  have hk : IsUnit ((ℓ ^ k : ℕ) : A) := by
    rw [Nat.cast_pow]
    exact h.pow k
  have h₁' : IsIso (F.map f ≫ F.map g) := by
    rw [← F.map_comp, h₁, Functor.map_nsmul, F.map_id]
    exact isIso_nsmul_id hk _
  have h₂' : IsIso (F.map g ≫ F.map f) := by
    rw [← F.map_comp, h₂, Functor.map_nsmul, F.map_id]
    exact isIso_nsmul_id hk _
  have := mono_of_mono (F.map f) (F.map g)
  have := epi_of_epi (F.map g) (F.map f)
  exact isIso_of_mono_of_epi _

/-- Two morphisms become equal up to isogeny exactly if multiples of them by a power of `ℓ` are
equal. -/
theorem isogenies_map_eq_iff {X Y : C} (f g : X ⟶ Y) :
    (MorphismProperty.isogenies C ℓ).Q.map f = (MorphismProperty.isogenies C ℓ).Q.map g ↔
      ∃ k : ℕ, ℓ ^ k • f = ℓ ^ k • g := by
  constructor
  · intro h
    let S := Submonoid.powers (ℓ : ℤ)
    let F := (linearCoyoneda ℤ C).obj (op X) ⋙ ModuleCat.localizedModuleFunctor.{v} S
    have hF : (MorphismProperty.isogenies C ℓ).IsInvertedBy F :=
      isInvertedBy_isogenies (by
        simpa using IsLocalization.map_units (Localization S) (⟨ℓ, Submonoid.mem_powers _⟩ : S)) F
    have h1 : F.map f = F.map g := by
      rw [← Localization.Construction.fac F hF]
      simp only [Functor.comp_map, h]
    let M := ((linearCoyoneda ℤ C).obj (op X)).obj Y
    have h2 : ((linearCoyoneda ℤ C).obj (op X)).map f ≫ LocalCohomology.localizationUnit S M =
        ((linearCoyoneda ℤ C).obj (op X)).map g ≫ LocalCohomology.localizationUnit S M := by
      rw [LocalCohomology.localizationUnit_naturality, LocalCohomology.localizationUnit_naturality]
      exact congrArg (fun φ => LocalCohomology.localizationUnit S
        (((linearCoyoneda ℤ C).obj (op X)).obj X) ≫ (LocalCohomology.restriction.{v} S).map φ) h1
    have h3 : M.localizedModuleMkLinearMap S (𝟙 X ≫ f) =
        M.localizedModuleMkLinearMap S (𝟙 X ≫ g) := congrArg (fun φ => φ.hom (𝟙 X)) h2
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) h3
    have hc' : (ℓ : ℤ) ^ k • (𝟙 X ≫ f) = (ℓ : ℤ) ^ k • (𝟙 X ≫ g) := hc
    exact ⟨k, by simpa only [Category.id_comp, ← Nat.cast_pow, natCast_zsmul] using hc'⟩
  · rintro ⟨k, hk⟩
    have : IsIso ((MorphismProperty.isogenies C ℓ).Q.map (ℓ ^ k • 𝟙 Y)) :=
      Localization.inverts _ (MorphismProperty.isogenies C ℓ) _ ⟨𝟙 Y, k, by simp, by simp⟩
    rw [← cancel_mono ((MorphismProperty.isogenies C ℓ).Q.map (ℓ ^ k • 𝟙 Y)), ← Functor.map_comp,
      ← Functor.map_comp, Preadditive.comp_nsmul, Preadditive.comp_nsmul, Category.comp_id,
      Category.comp_id, hk]

/-- An object isomorphic up to isogeny to one that a power of `ℓ` kills is itself killed by a power
of `ℓ`. -/
theorem exists_pow_nsmul_id_eq_zero {X Y : C} (e : (MorphismProperty.isogenies C ℓ).Q.obj X ≅
    (MorphismProperty.isogenies C ℓ).Q.obj Y) {k : ℕ} (h : ℓ ^ k • 𝟙 Y = 0) :
    ∃ n : ℕ, ℓ ^ n • 𝟙 X = 0 := by
  let Q := (MorphismProperty.isogenies C ℓ).Q
  let z : Q ⋙ 𝟭 _ ⟶ Q ⋙ 𝟭 _ :=
    { app A := Q.map (0 : A ⟶ A)
      naturality A B f := by simp [← CategoryTheory.Functor.map_comp] }
  let t : 𝟭 _ ⟶ 𝟭 _ := Localization.Construction.natTransExtension z
  have ht (A : C) : t.app (Q.obj A) = Q.map 0 :=
    Localization.Construction.NatTransExtension.app_eq z A
  have hY : Q.map (0 : Y ⟶ Y) = 𝟙 _ :=
    ((isogenies_map_eq_iff _ _).2 ⟨k, by rw [h, smul_zero]⟩).trans (Q.map_id Y)
  have hX : Q.map (0 : X ⟶ X) = Q.map (𝟙 X) := by
    rw [← cancel_mono e.hom, Q.map_id, Category.id_comp, ← ht]
    exact (t.naturality e.hom).symm.trans (by rw [ht, hY]; exact Category.comp_id _)
  obtain ⟨n, hn⟩ := (isogenies_map_eq_iff _ _).1 hX
  exact ⟨n, by rw [← hn, smul_zero]⟩

end ComplementaryLemmas.AdicSheaves

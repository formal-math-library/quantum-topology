import Canon.Lemmas.AlgebraicGeometry.SpecAction

/-!
# Points with values in algebras

Morphisms between schemes over `k` can be compared on points with values in algebras over `k`, and
morphisms from the spectrum of an algebra can be compared and constructed locally.

## Main results

* `AlgebraicGeometry.SpecAction.specMap_bijective`: morphisms of spectra are maps of algebras.
* `AlgebraicGeometry.SpecAction.hom_ext_of_points`: the comparison on points.
* `AlgebraicGeometry.SpecAction.isOverCover_specMap`: the covers of a spectrum.
* `AlgebraicGeometry.SpecAction.exists_away_comp_eq`: the members of a cover near a point.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SpecAction

open ComplementaryLemmas ComplementaryLemmas.CameralPresentation

variable {k : Type u} [CommRing k] {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing C] [Algebra k C]

theorem specMap_comp (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) :
    specMap (ψ.comp φ) = specMap ψ ≫ specMap φ :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom φ.toRingHom)
    (CommRingCat.ofHom ψ.toRingHom))

/-- Morphisms of spectra over `k` are maps of algebras. -/
theorem specMap_bijective :
    Function.Bijective (specMap : (A →ₐ[k] B) → (specOver k B ⟶ specOver k A)) := by
  refine ⟨fun φ ψ h => AlgHom.ext fun a => ?_, fun f => ?_⟩
  · exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Spec.map_injective (congrArg CommaMorphism.left h))) a
  · have h : CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage f.left =
        CommRingCat.ofHom (algebraMap k B) :=
      Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage]; exact Over.w f)
    exact ⟨⟨(Spec.preimage f.left).hom, fun c => ConcreteCategory.congr_hom h c⟩,
      Over.OverMorphism.ext (Spec.map_preimage f.left)⟩

/-- Morphisms over `k` agree if they agree on the points with values in algebras. -/
theorem hom_ext_of_points {T Y : Over (Spec (.of k))} {f g : T ⟶ Y}
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : specOver k R ⟶ T), x ≫ f = x ≫ g) :
    f = g := by
  let U := T.left.affineOpenCover
  refine Over.OverMorphism.ext (U.openCover.hom_ext _ _ fun i => ?_)
  let φ : k →+* U.X i := (Spec.preimage (U.f i ≫ T.hom)).hom
  let algebra : Algebra k (U.X i) := φ.toAlgebra
  let x : specOver k (U.X i) ⟶ T := Over.homMk (U.f i) (Spec.map_preimage (U.f i ≫ T.hom)).symm
  exact congrArg CommaMorphism.left (h (U.X i) x)

/-- The open sets where the elements of `t` are invertible cover the spectrum if `t` generates the
unit ideal. -/
theorem isOverCover_specMap {t : Set A} (ht : Ideal.span t = ⊤) :
    IsOverCover fun a : t => specMap (IsScalarTower.toAlgHom k A (Localization.Away a.1)) where
  isOpenImmersion a := IsOpenImmersion.of_isLocalization (S := Localization.Away a.1) a.1
  exists_eq p := by
    obtain ⟨a, ha, hp⟩ : ∃ a ∈ t, a ∉ PrimeSpectrum.asIdeal p := by
      by_contra! h
      exact (PrimeSpectrum.isPrime p).ne_top (top_le_iff.1 (ht ▸ Ideal.span_le.2 h))
    obtain ⟨q, hq⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).ge hp
    exact ⟨⟨a, ha⟩, q, hq⟩

/-- Morphisms from a spectrum can be compared locally. -/
theorem hom_eq_iff_of_cover {t : Set A} (ht : Ideal.span t = ⊤) {X : Over (Spec (.of k))}
    {f f' : specOver k A ⟶ X} : f = f' ↔ ∀ a ∈ t,
      specMap (IsScalarTower.toAlgHom k A (Localization.Away a)) ≫ f =
        specMap (IsScalarTower.toAlgHom k A (Localization.Away a)) ≫ f' :=
  ⟨fun h _ _ => h ▸ rfl, fun h => (isOverCover_specMap ht).hom_ext fun a => h a.1 a.2⟩

/-- Near every point of a spectrum a morphism lands in a member of an open cover. -/
theorem exists_away_comp_eq {ι : Type*} {X : Over (Spec (.of k))} {U : ι → Over (Spec (.of k))}
    {j : ∀ i, U i ⟶ X} (h : IsOverCover j) (f : specOver k A ⟶ X) (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ i, ∃ c : specOver k (Localization.Away a) ⟶ U i,
      c ≫ j i = specMap (IsScalarTower.toAlgHom k A (Localization.Away a)) ≫ f := by
  obtain ⟨i, y, hy⟩ := h.exists_eq (f.left p)
  have := h.isOpenImmersion i
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (a := p)
      (u := f.left ⁻¹' Set.range (j i).left) ⟨y, hy⟩
      ((j i).left.opensRange.isOpen.preimage f.left.continuous)
  have hr : Set.range (specMap (IsScalarTower.toAlgHom k A (Localization.Away a)) ≫ f).left ⊆
      Set.range (j i).left := by
    rintro _ ⟨q, rfl⟩
    exact hU ((PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).le ⟨q, rfl⟩)
  refine ⟨a, ha, i, Over.homMk (IsOpenImmersion.lift (j i).left _ hr) ?_,
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  rw [← Over.w (j i), ← Category.assoc, IsOpenImmersion.lift_fac, Over.w]

end AlgebraicGeometry.SpecAction

end

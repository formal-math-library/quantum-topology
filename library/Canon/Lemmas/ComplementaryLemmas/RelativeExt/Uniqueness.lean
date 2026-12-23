import Canon.Lemmas.ComplementaryLemmas.RelativeExt.Existence

/-!
# Relative Ext groups are unique

## Main results

* `ComplementaryLemmas.RelativeExt.exists_relExt_iso`: any two systems of relative Ext groups are
  isomorphic.
-/

universe u

open CategoryTheory Limits ZeroObject

noncomputable section

namespace ComplementaryLemmas.RelativeExt

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [H.Normal] {M : Rep.{u} k G} (E E' : Rep.RelExt H M)

instance (r : ℕ) : (E.ext r).PreservesZeroMorphisms := by
  let Z : DiscreteRep k G := 0
  have hZ : IsZero Z.obj := (discrete k G).ι.map_isZero (isZero_zero _)
  let S : ShortComplex (Rep.{u} k G) := .mk (𝟙 Z.obj) (𝟙 Z.obj) (hZ.eq_of_src _ _)
  have hS : S.ShortExact := { exact := S.exact_of_isZero_X₂ hZ }
  have h (y : (E.ext r).obj Z) : ((E.ext r).map (𝟙 Z)).hom y = 0 ↔
      ∃ x, ((E.ext r).map (𝟙 Z)).hom x = y := E.exact₂ hS Z.property Z.property Z.property r y
  rw [CategoryTheory.Functor.map_id] at h
  exact Functor.preservesZeroMorphisms_of_map_zero_object
    ((Rep.isZero_iff _ _ _).2 (subsingleton_of_forall_eq 0 fun y ↦ (h y).2 ⟨y, rfl⟩)).isoZero

/-- Relative Ext groups form a cohomological functor. -/
def toCohomologicalFunctor : CohomologicalFunctor (DiscreteRep k G) (Rep.{u} k (G ⧸ H)) :=
  have h {S : ShortComplex (DiscreteRep k G)} (hS : S.ShortExact) :=
    hS.map_of_exact (discrete k G).ι
  { functor := E.ext
    δ {S} hS := E.δ (h hS) S.X₁.property S.X₂.property S.X₃.property
    δ_naturality hS hS' u := E.δ_naturality (h hS) (h hS')
      ((discrete k G).ι.mapShortComplex.map u) _ _ _ _ _ _
    map_δ {S} hS n := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
      (E.exact₃ (h hS) S.X₁.property S.X₂.property S.X₃.property n _).2 ⟨x, rfl⟩
    δ_map {S} hS n := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
      (E.exact₁ (h hS) S.X₁.property S.X₂.property S.X₃.property n _).2 ⟨x, rfl⟩
    mono_map {S} hS := (Rep.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 <|
      E.mono₀ (h hS) S.X₁.property S.X₂.property
    exact₂ {S} hS n := (exact_iff _).2 <|
      E.exact₂ (h hS) S.X₁.property S.X₂.property S.X₃.property n
    exact₃ {S} hS n := (exact_iff _).2 <|
      E.exact₃ (h hS) S.X₁.property S.X₂.property S.X₃.property n
    exact₁ {S} hS n := (exact_iff _).2 <|
      E.exact₁ (h hS) S.X₁.property S.X₂.property S.X₃.property n }

/-- Relative Ext groups are unique up to isomorphisms that commute with connecting morphisms. -/
theorem exists_relExt_iso : ∃ e : ∀ r, E.ext r ≅ E'.ext r, e 0 = E.iso₀ ≪≫ E'.iso₀.symm ∧
    ∀ {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) (h₁ : S.X₁.IsDiscrete)
      (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) (r : ℕ),
      E.δ hS h₁ h₂ h₃ r ≫ (e (r + 1)).hom.app ⟨S.X₁, h₁⟩ =
        (e r).hom.app ⟨S.X₃, h₃⟩ ≫ E'.δ hS h₁ h₂ h₃ r := by
  obtain ⟨e, he, hδ⟩ := CohomologicalFunctor.IsEffaceable.exists_iso
    (T := toCohomologicalFunctor E) (T' := toCohomologicalFunctor E') E.isZero_of_injective
    E'.isZero_of_injective (E.iso₀ ≪≫ E'.iso₀.symm)
  exact ⟨e, he, fun hS h₁ h₂ h₃ r ↦ hδ (shortExact_discreteShortComplex hS h₁ h₂ h₃) r⟩

end ComplementaryLemmas.RelativeExt

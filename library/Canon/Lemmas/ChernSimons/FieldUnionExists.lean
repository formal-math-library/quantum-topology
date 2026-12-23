/-
The disjoint union of two fields on surfaces.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedUnion
import Canon.Lemmas.FurtherTheory.ChernSimons.BundleSum

/-!
# The disjoint union of two fields on surfaces

Any two fields on closed surfaces have a disjoint union, and it is determined up to exactly one
isomorphism.

## Main result

* `ChernSimons.SurfaceField.exists_isUnion_iff`
-/

open Function MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- A map of fields on closed surfaces as a map of bordered fields. -/
def Hom.borderedHom {S' S : SurfaceField I G} (h : S'.Hom S) : S'.toBordered.Hom S.toBordered where
  base := h.base
  contMDiff_base := h.contMDiff_base
  injective_base := h.injective_base
  preserves := h.preserves
  map := h.map
  mem_connectionMaps := h.mem_connectionMaps
  proj_map := h.proj_map
  map_boundarySection x := isEmptyElim x

/-- Two disjoint unions of the same fields have exactly one isomorphism. -/
theorem IsUnion.existsUnique_iso {S₁ S₂ S T : SurfaceField I G} {h₁ : Hom S₁ S} {h₂ : Hom S₂ S}
    (h : IsUnion h₁ h₂) {k₁ : Hom S₁ T} {k₂ : Hom S₂ T} (k : IsUnion k₁ k₂) :
    ∃! φ : Iso S T, φ.map ∘ h₁.map = k₁.map ∧ φ.map ∘ h₂.map = k₂.map := by
  have u : ∀ {S : SurfaceField I G} {h₁ : Hom S₁ S} {h₂ : Hom S₂ S}, IsUnion h₁ h₂ →
      BorderedField.IsUnion h₁.borderedHom h₂.borderedHom :=
    fun h => BorderedField.isUnion_of_isCompl _ _ h
  obtain ⟨g, ⟨g₁, g₂⟩, hg⟩ :=
    (FurtherTheory.BorderedField.DisjointUnion.ofIsUnion (u h)).existsUnique_iso
      (.ofIsUnion (u k)) (Iso.refl S₁).toBordered (Iso.refl S₂).toBordered
  refine ⟨{ base := g.base
            preserves := g.preserves
            map := g.map
            mem_connectionMaps := g.mem_connectionMaps
            proj_map := g.proj_map }, ⟨g₁, g₂⟩, fun φ hφ => ?_⟩
  obtain rfl := hg φ.toBordered hφ
  rfl

/-- **The disjoint union of two fields.**  Any two fields `S₁` and `S₂` on closed surfaces have a
disjoint union `S`, and two maps from them to a field `T` make `T` their disjoint union exactly when
there is one isomorphism from `S` to `T`, and only one, that takes the maps to `S` to them. -/
theorem exists_isUnion_iff (S₁ S₂ : SurfaceField I G) :
    ∃ (S : SurfaceField I G) (h₁ : Hom S₁ S) (h₂ : Hom S₂ S), IsUnion h₁ h₂ ∧
      ∀ (T : SurfaceField I G) (k₁ : Hom S₁ T) (k₂ : Hom S₂ T), IsUnion k₁ k₂ ↔
        ∃! φ : Iso S T, φ.map ∘ h₁.map = k₁.map ∧ φ.map ∘ h₂.map = k₂.map := by
  obtain ⟨ct₁, hn₁, k₁, k₁'⟩ := FurtherTheory.exists_chartedSpace_total (J := 𝓡 2) S₁.isSmooth
    contMDiff_id contMDiff_id
  obtain ⟨ct₂, hn₂, k₂, k₂'⟩ := FurtherTheory.exists_chartedSpace_total (J := 𝓡 2) S₂.isSmooth
    contMDiff_id contMDiff_id
  let _ := ct₁
  let _ := ct₂
  have := hn₁
  have := hn₂
  obtain ⟨hS, Θ, hΘ, hl, hr⟩ := FurtherTheory.exists_sumConnection S₁.isSmooth S₂.isSmooth
    contMDiff_id contMDiff_id contMDiff_id contMDiff_id k₁ k₁' k₂ k₂' S₁.isConnection
    S₂.isConnection
  let S : SurfaceField I G :=
    { surface := ⟨S₁.surface.carrier ⊕ S₂.surface.carrier,
        S₁.surface.orientation.sum S₂.surface.orientation⟩
      EQ := EuclideanSpace ℝ (Fin 2) × E
      HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) H
      IQ := (𝓡 2).prod I
      bundle := FurtherTheory.sumBundle S₁.bundle S₂.bundle
      isSmooth := hS
      connection := Θ
      isConnection := hΘ }
  let h₁ : Hom S₁ S :=
    { base := Sum.inl
      contMDiff_base := .inl
      injective_base := Sum.inl_injective
      preserves := Manifold.Orientation.preserves_inl _ _
      map := Sum.inl
      mem_connectionMaps := hl
      proj_map := fun _ => rfl }
  let h₂ : Hom S₂ S :=
    { base := Sum.inr
      contMDiff_base := .inr
      injective_base := Sum.inr_injective
      preserves := Manifold.Orientation.preserves_inr _ _
      map := Sum.inr
      mem_connectionMaps := hr
      proj_map := fun _ => rfl }
  have h : IsUnion h₁ h₂ := isCompl_range_inl_range_inr
  refine ⟨S, h₁, h₂, h, fun T k₁ k₂ => ⟨h.existsUnique_iso, fun ⟨φ, ⟨e₁, e₂⟩, _⟩ => ?_⟩⟩
  have e : ∀ {S' : SurfaceField I G} (h : Hom S' S) (k : Hom S' T), φ.map ∘ h.map = k.map →
      k.base = φ.base ∘ h.base := fun {S'} h k hk => funext fun x => by
    obtain ⟨q, rfl⟩ := S'.bundle.surjective_proj x
    rw [← k.proj_map, ← hk, comp_apply, φ.proj_map, h.proj_map, comp_apply]
  rw [IsUnion, e h₁ k₁ e₁, e h₂ k₂ e₂, range_comp, range_comp, ← eq_compl_iff_isCompl]
  exact (congrArg (φ.base '' ·) h.eq_compl).trans (image_compl_eq φ.base.bijective)

end ChernSimons.SurfaceField

/-
Punctured surfaces as closed oriented surfaces with finitely many points removed.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.ClosedOriented
import Canon.Surface.Punctured

/-!
# Punctured surfaces and surfaces of finite type

A surface is of finite type when it is a closed oriented surface less a finite set of points.  The
predicate `Surface.IsPuncturedSurface` speaks of a map into a topological surface.  Here it is shown
to say the same: such a map is, up to a homeomorphism of the closed surface, the inclusion of the
complement of the points in a smooth closed oriented surface.

## Main results

* `Checks.isPuncturedSurface_iff`: the maps of `Surface.IsPuncturedSurface`.
* `Checks.exists_isPuncturedSurface_iff`: the spaces that have such a map.
-/

open scoped Manifold ContDiff
open Surface

namespace Checks

universe u

variable {S : Type*} [TopologicalSpace S]

/-- A map `ι` presents `S` as a punctured surface of genus `g` with `p` punctures exactly when it is
the inclusion of the complement of `p` points in a closed oriented surface of genus `g`, after a
homeomorphism of the two closed surfaces. -/
theorem isPuncturedSurface_iff {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g p : ℕ} :
    IsPuncturedSurface ι g p ↔
      ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
        (_ : IsManifold (𝓡 2) ∞ F) (_ : ClosedOriented F g) (V : Finset F) (e : Sbar ≃ₜ F)
        (h : S ≃ₜ {x : F // x ∉ V}), V.card = p ∧ ∀ x, e (ι x) = h x := by
  constructor
  · rintro ⟨hbar, hι, hfin, rfl⟩
    obtain ⟨D, P, -, -, -, hP, ⟨e₀⟩⟩ := hbar
    obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
    let e : Sbar ≃ₜ standard g :=
      e₀.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
    have hmem (y : standard g) : y ∈ Set.range (e ∘ ι) ↔ y ∉ (hfin.image e).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.image_compl_eq e.bijective, ← Set.range_comp,
        Set.mem_compl_iff, not_not]
    refine ⟨standard g, inferInstance, inferInstance, inferInstance,
      ⟨standardOrientation g, isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩,
      (hfin.image e).toFinset, e,
      (e.isOpenEmbedding.comp hι).toHomeomorph.trans (Homeomorph.setCongr (Set.ext hmem)), ?_,
      fun x => rfl⟩
    rw [← Set.ncard_eq_toFinset_card _ (hfin.image e), Set.ncard_image_of_injective _ e.injective]
  · rintro ⟨F, _, _, _, c, V, e, h, rfl, hh⟩
    have : T2Space F := c.isOfType.t2Space
    have hι : ι = e.symm ∘ Subtype.val ∘ h := funext fun x => by
      rw [Function.comp_apply, Function.comp_apply, ← hh, e.symm_apply_apply]
    have hr : (Set.range ι)ᶜ = e.symm '' V := by
      rw [hι, Set.range_comp, h.surjective.range_comp, ← Set.image_compl_eq e.symm.bijective,
        Subtype.range_coe_subtype]
      exact congrArg _ (Set.ext fun x => not_not)
    refine ⟨c.isOfType.of_homeomorph e.symm, ?_, ?_, ?_⟩
    · rw [hι]
      exact e.symm.isOpenEmbedding.comp
        (V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding)
    · rw [hr]
      exact V.finite_toSet.image _
    · rw [hr, Set.ncard_image_of_injective _ e.symm.injective, Set.ncard_coe_finset]

/-- A space is a punctured surface of genus `g` with `p` punctures exactly when it is a surface of
finite type: homeomorphic to a closed oriented surface of genus `g` less `p` points. -/
theorem exists_isPuncturedSurface_iff {g p : ℕ} :
    (∃ (Sbar : Type u) (_ : TopologicalSpace Sbar) (ι : S → Sbar), IsPuncturedSurface ι g p) ↔
      ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
        (_ : IsManifold (𝓡 2) ∞ F) (_ : ClosedOriented F g) (V : Finset F),
        V.card = p ∧ Nonempty (S ≃ₜ {x : F // x ∉ V}) := by
  constructor
  · rintro ⟨Sbar, _, ι, h⟩
    obtain ⟨F, t, m, s, c, V, -, h, hV, -⟩ := isPuncturedSurface_iff.1 h
    exact ⟨F, t, m, s, c, V, hV, ⟨h⟩⟩
  · rintro ⟨F, t, m, s, c, V, hV, ⟨h⟩⟩
    exact ⟨ULift.{u} F, inferInstance, fun x => ULift.up (h x),
      isPuncturedSurface_iff.2 ⟨F, t, m, s, c, V, Homeomorph.ulift, h, hV, fun x => rfl⟩⟩

end Checks

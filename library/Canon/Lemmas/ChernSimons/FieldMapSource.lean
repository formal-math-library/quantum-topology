/-
Maps of fields and bundle maps over orientation-preserving diffeomorphisms.
-/
import Canon.Lemmas.ChernSimons.FieldRestriction

/-!
# Maps of fields and bundle maps over diffeomorphisms

The morphisms of connections in the literature are the bundle maps over orientation-preserving
diffeomorphisms that pull the one connection back to the other.  They are the maps of fields that
are onto; on three-manifolds the map that belongs to them over the boundary is the induced one, and
there is no other.

## Main results

* `ChernSimons.SurfaceField.existsUnique_hom_iff`
* `ChernSimons.ThreeManifoldField.existsUnique_hom_iff`
-/

open Bundle MulOpposite Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace SurfaceField

variable {S' S : SurfaceField I G}

/-- A map of fields on surfaces is determined by its map of bundles. -/
theorem Hom.injective_mapOf : Injective (Hom.map : Hom S' S → _) := by
  rintro ⟨b, hb, hi, ho, m, hm, hp⟩ ⟨c, hc, hi', ho', n, hn, hq⟩ (rfl : m = n)
  obtain rfl : b = c := S'.bundle.surjective_proj.injective_comp_right
    (funext fun q => (hp q).symm.trans (hq q))
  rfl

/-- **Maps of fields onto a surface are the morphisms of the source.** A map `ψ : Q' → Q` of the
bundles belongs to a map of fields over a map onto `Y`, and then to one only, exactly if it is a
bundle map (smooth and equivariant) that covers an orientation-preserving diffeomorphism `Y' → Y`
and pulls the connection `η` back to `η'`. -/
theorem existsUnique_hom_iff (ψ : S'.bundle.E → S.bundle.E) :
    (∃! h : Hom S' S, Surjective h.base ∧ h.map = ψ) ↔
      ContMDiff S'.IQ S.IQ ∞ ψ ∧ (∀ (g : G) q, ψ (op g • q) = op g • ψ q) ∧
      (∃ f : S'.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
        S'.surface.orientation.Preserves S.surface.orientation f ∧
          ∀ q, S.bundle.proj (ψ q) = f (S'.bundle.proj q)) ∧
      ∀ q v, S'.connection q v = S.connection (ψ q) (mfderiv S'.IQ S.IQ ψ q v) := by
  constructor
  · rintro ⟨h, ⟨hs, rfl⟩, -⟩
    obtain ⟨k, hk, -⟩ := h.exists_iso_iff.2 hs
    refine ⟨h.mem_connectionMaps.1, h.mem_connectionMaps.2.1, ⟨k.base, k.preserves, ?_⟩,
      fun q v => ?_⟩
    · exact fun q => (h.proj_map q).trans (congrFun hk.symm _)
    · rw [← h.mem_connectionMaps.2.2 q]
      rfl
  · rintro ⟨hψ, hg, ⟨f, hf, hp⟩, hc⟩
    exact ⟨⟨f, f.contMDiff, f.injective, hf, ψ,
      ⟨hψ, hg, fun q => ContinuousLinearMap.ext fun v => (hc q v).symm⟩, hp⟩, ⟨f.surjective, rfl⟩,
      fun _ hl => Hom.injective_mapOf hl.2⟩

end SurfaceField

namespace ThreeManifoldField

variable {W' W : ThreeManifoldField I G}

/-- A map of fields on three-manifolds is determined by its map of bundles. -/
theorem Hom.injective_mapOf : Injective (Hom.map : Hom W' W → _) := by
  rintro ⟨b, hb, hi, ho, m, hm, hp, k, hk, hr⟩ ⟨c, hc, hi', ho', n, hn, hq, l, hl, hs⟩ (rfl : m = n)
  obtain rfl : b = c := W'.bundle.surjective_proj.injective_comp_right
    (funext fun q => (hp q).symm.trans (hq q))
  obtain rfl : k = l := SurfaceField.Hom.injective_mapOf
    (W.injective_restriction.comp_left (hr.trans hs.symm))
  rfl

/-- **Maps of fields onto a three-manifold are the morphisms of the source.** A map `φ : P' → P` of
the bundles belongs to a map of fields over a map onto `X`, and then to one only, exactly if it is a
bundle map (smooth and equivariant) that covers an orientation-preserving diffeomorphism `X' → X`
and pulls the connection `Θ` back to `Θ'`.  So the map `∂φ` over the boundary is no further datum:
it exists and is determined by `φ`. -/
theorem existsUnique_hom_iff (φ : W'.bundle.E → W.bundle.E) :
    (∃! h : Hom W' W, Surjective h.base ∧ h.map = φ) ↔
      ContMDiff W'.IP W.IP ∞ φ ∧ (∀ (g : G) p, φ (op g • p) = op g • φ p) ∧
      (∃ f : W'.carrier ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier,
        W'.orientation.Preserves W.orientation f ∧
          ∀ p, W.bundle.proj (φ p) = f (W'.bundle.proj p)) ∧
      ∀ p v, W'.connection p v = W.connection (φ p) (mfderiv W'.IP W.IP φ p v) := by
  constructor
  · rintro ⟨h, ⟨hs, rfl⟩, -⟩
    obtain ⟨k, hk, -⟩ := h.exists_iso_iff.2 hs
    refine ⟨h.mem_connectionMaps.1, h.mem_connectionMaps.2.1, ⟨k.base, k.preserves, ?_⟩,
      fun p v => ?_⟩
    · exact fun p => (h.proj_map p).trans (congrFun hk.symm _)
    · rw [← h.mem_connectionMaps.2.2 p]
      rfl
  · rintro ⟨hφ, hg, ⟨f, hf, hp⟩, hc⟩
    obtain ⟨k, ⟨-, rfl⟩, -⟩ := existsUnique_iso_of_map f hf
      ⟨hφ, hg, fun p => ContinuousLinearMap.ext fun v => (hc p v).symm⟩ hp
    exact ⟨k.toHom, ⟨k.base.surjective, rfl⟩, fun _ hl => Hom.injective_mapOf hl.2⟩

end ThreeManifoldField

end ChernSimons

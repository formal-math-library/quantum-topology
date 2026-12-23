import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreSetup
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ReversedPinned
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Zigzag

/-!
# Adjoints over a diagonal along isomorphisms

Adjoints for edges over a diagonal go along an isomorphism of maps with sections.

## Main results

* `HigherCat.Bridge.HasDiagonalAdjoints.of_iso`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {X Y X' Y' : SimplicialObject (SimplicialObject SSet.{u})} {s : Y ⟶ X} {Δ : X ⟶ Y}
  {s' : Y' ⟶ X'} {Δ' : X' ⟶ Y'}

/-- Images of a composite are images of images. -/
theorem mapPoint_comp (φ : Y ⟶ Y') (ψ : Y' ⟶ X) {a : ℕ} (x : levelPoint Y a) :
    mapPoint (φ ≫ ψ) x = mapPoint ψ (mapPoint φ x) :=
  rfl

/-- Edges over degenerate edges up to paths go to such edges. -/
theorem IsFreeDegenerate.map {f : levelPoint Y 1} (h : IsFreeDegenerate f) (φ : Y ⟶ Y') :
    IsFreeDegenerate (mapPoint φ f) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨mapPoint φ z, (π₀_mapPoint_eq φ hz).trans
    (congrArg SSet.π₀.mk (levelMap_mapPoint φ _ z).symm)⟩

/-- Adjoints for edges over a diagonal go along an isomorphism of maps with sections. -/
theorem HasDiagonalAdjoints.of_iso (eY : Y ≅ Y') (eX : X ≅ X') (hs : s ≫ eX.hom = eY.hom ≫ s')
    (hΔ : Δ ≫ eY.hom = eX.hom ≫ Δ') (hY' : IsPinned (pinned Y'))
    (H : HasDiagonalAdjoints s' Δ') : HasDiagonalAdjoints s Δ := by
  intro h q hq ho
  have hs' : s' ≫ eX.inv = eY.inv ≫ s := by
    rw [Iso.comp_inv_eq, Category.assoc, hs, Iso.inv_hom_id_assoc]
  have ι₁ : ∀ {a : ℕ} (x : levelPoint (pinned Y) a),
      mapPoint (pinnedι Y') (mapPoint (pinnedMap eY.hom) x) =
        mapPoint eY.hom (mapPoint (pinnedι Y) x) := fun x => by
    rw [← mapPoint_comp, ← mapPoint_comp, pinnedMap_comp_pinnedι]
  have back : ∀ {a : ℕ} (x : levelPoint (pinned Y) a),
      mapPoint (pinnedMap eY.inv) (mapPoint (pinnedMap eY.hom) x) = x := fun x => by
    rw [← mapPoint_comp, pinnedMap_comp, Iso.hom_inv_id, pinnedMap_id]
    rfl
  have free : IsFreeDegenerate (mapPoint s' (mapPoint (pinnedι Y')
      (mapPoint (pinnedMap eY.hom) q))) := by
    have e := hq.map eX.hom
    rwa [ι₁, ← mapPoint_comp, ← hs, mapPoint_comp]
  have free' : ∀ {f : levelPoint (pinned Y') 1},
      IsFreeDegenerate (mapPoint s' (mapPoint (pinnedι Y') f)) →
      IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) (mapPoint (pinnedMap eY.inv) f))) :=
    fun {f} hf => by
      have e := hf.map eX.inv
      rw [← mapPoint_comp, hs', mapPoint_comp, ← mapPoint_comp (pinnedι Y') eY.inv,
        ← pinnedMap_comp_pinnedι, mapPoint_comp] at e
      exact e
  obtain ⟨w, hw⟩ := ho
  obtain ⟨⟨ω, a, b, _, _, η, ε, hd, hω, hf⟩, ω', a', b', _, _, η', ε', hd', hω', hf'⟩ :=
    H hY' (mapPoint (pinnedMap eY.hom) q) free ⟨mapPoint eX.hom w, by
      rw [ι₁, levelMap_mapPoint, ← mapPoint_comp eX.hom, ← hΔ, mapPoint_comp]
      exact π₀_mapPoint_eq eY.hom hw⟩
  have : IsIso (hY'.mapEdge h (pinnedMap eY.inv) a) := hY'.isIso_mapCell h _ a
  have : IsIso (hY'.mapEdge h (pinnedMap eY.inv) b) := hY'.isIso_mapCell h _ b
  have : IsIso (hY'.mapEdge h (pinnedMap eY.inv) a') := hY'.isIso_mapCell h _ a'
  have : IsIso (hY'.mapEdge h (pinnedMap eY.inv) b') := hY'.isIso_mapCell h _ b'
  refine ⟨⟨mapPoint (pinnedMap eY.inv) ω, hY'.mapEdge h (pinnedMap eY.inv) a,
    hY'.mapEdge h (pinnedMap eY.inv) b, inferInstance, inferInstance,
    hY'.mapEdge h (pinnedMap eY.inv) η, hY'.mapEdge h (pinnedMap eY.inv) ε, ?_, ?_, ?_⟩,
    mapPoint (pinnedMap eY.inv) ω', hY'.mapEdge h (pinnedMap eY.inv) a',
    hY'.mapEdge h (pinnedMap eY.inv) b', inferInstance, inferInstance,
    hY'.mapEdge h (pinnedMap eY.inv) η', hY'.mapEdge h (pinnedMap eY.inv) ε', ?_, ?_, ?_⟩
  · exact IsPinned.IsTriangleData.map hY' h (pinnedMap eY.inv) hd
  · rw [← IsPinned.mapPoint_edgeOf, π₀_mapPoint_eq _ hω, back]
  · rw [← IsPinned.mapPoint_edgeOf]
    exact free' hf
  · exact IsPinned.IsTriangleData.map hY' h (pinnedMap eY.inv) hd'
  · rw [← IsPinned.mapPoint_edgeOf, π₀_mapPoint_eq _ hω', back]
  · rw [← IsPinned.mapPoint_edgeOf]
    exact free' hf'

end HigherCat.Bridge

import Canon.CobordismGeneral.Values.Proofs.CapShapes.ConstantTargets
import Canon.CobordismGeneral.Values.Proofs.CapShapes.Ends
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerFillers

/-!
# The sides of the corner times the cube

The boundary of the cap is local over its sides, and a complete target sees the left sides of a
cap only in the cube times the left sides of the corner: in two directions a constant target does
not distinguish the left sides from the corner, as the corner collapses onto them.

## Main results

* `CobordismGeneral.Values.isLocal_cubeSides_le`: the boundary of a cap is local over its sides.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_cubeSide_cornerLeft`: the ends of the left
  sides are free.
-/

open CategoryTheory Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismGeneral.Generation (cubeWith cubeWith_mono prefixIndex exists_le_len_prefixIndex
  isLocal_cubeWith)
open CobordismLow.Local (Face avoiding pairCorner pairIndex cornerBoundary cornerSides cornerLeft
  cornerLeft_le cornerSides_le cornerBoundary_le part part_mono)
open CobordismLow.DimensionTwo.DualPart (topVertices topVertices_mem_cornerBoundary le_topVertices)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- **A constant target does not see the corner over its left sides.** -/
theorem isWeakEquivalence_precomp_cornerLeft {Z : Local.Diagram 2}
    (hZ : Canon.IsInjectivelyFibrant Z) (hT : Local.IsTarget (Functor.curry.obj Z))
    (hconst : ∀ {k k' : Fin 2 → SimplexCategory} (g : k' ⟶ k),
      Canon.IsWeakEquivalence (Z.map (Local.vertexIndex 1 g))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE
      (part_mono (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) Z) := by
  let u : LowerSet (Face 1 pairIndex) :=
    pairCorner ⊓ avoiding (k := pairIndex) ({2, 3} : Finset (Fin 4)) ({1} : Finset (Fin 3))
  have hu : cornerLeft ≤ u :=
    le_inf (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) inf_le_right
  have hu' : u ≤ pairCorner := inf_le_left
  have lab : ∀ G : Face 1 pairIndex, (0 : Fin 1) ∈ G.2 → G.2 = Finset.univ := fun G h ↦
    Finset.eq_univ_of_forall fun β ↦ Subsingleton.elim 0 β ▸ h
  -- the triangle on the top edge without the right short edge
  have h₁ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE (part_mono hu)) Z) := by
    refine isWeakEquivalence_precomp_collapse hZ hT hconst (1 : Fin 2) (0 : Fin 3) hu
      fun G ⟨⟨⟨hA, hB⟩, hc⟩, hr⟩ hG hne ↦ ?_
    have hl : (0 : Fin 1) ∈ G.2 := by
      by_contra hl
      exact hG ⟨⟨⟨⟨⟨hA, hB⟩, hc⟩, fun h ↦ hl h.1⟩, fun h ↦ hl h.1⟩, hr⟩
    have hne' : G.1 0 = ({1, 3} : Finset (Fin 4)) ∧
        ({1} : Finset (Fin 3)) ⊆ G.1 1 := by
      refine (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), A ⊆ {1, 2, 3} →
        ¬({2, 3} ⊆ A ∧ {1} ⊆ B) →
        ¬(¬({1, 3} ⊆ A ∧ {0, 1} ⊆ B) ∧ ¬({1, 3} ⊆ A ∧ {1} ⊆ B)) → A = {1, 3} ∧ {1} ⊆ B)
        _ _ hA (fun h ↦ hr ⟨hl, h⟩) fun h ↦ hG ⟨⟨⟨⟨⟨hA, hB⟩, hc⟩, fun h' ↦ h.1 h'.2⟩,
          fun h' ↦ h.2 h'.2⟩, hr⟩
    obtain ⟨hA', hB'⟩ := hne'
    have e₀ : (addVertex (1 : Fin 2) (0 : Fin 3) G).1 0 = G.1 0 := rfl
    have e₁ : (addVertex (1 : Fin 2) (0 : Fin 3) G).1 1 = insert (0 : Fin 3) (G.1 1) := rfl
    have f₀ : (removeVertex (1 : Fin 2) (0 : Fin 3) G).1 0 = G.1 0 := rfl
    have f₁ : (removeVertex (1 : Fin 2) (0 : Fin 3) G).1 1 = (G.1 1).erase (0 : Fin 3) := rfl
    refine ⟨lab G hl, fun e ↦ ?_, ⟨⟨⟨e₀.subset.trans hA, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (by decide : ¬({1} : Finset (Fin 3)) ⊆ {0}) (hB'.trans e.subset)
    · exact e₁.subset.trans
        (Finset.insert_subset (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hB)
    · exact fun h ↦ (by decide : ¬({2} : Finset (Fin 4)) ⊆ {1, 3})
        (h.2.1.trans (e₀.trans hA').subset)
    · exact fun h ↦ (by decide : ¬({2, 3} : Finset (Fin 4)) ⊆ {1, 3})
        (h.2.1.trans (e₀.trans hA').subset)
    · intro h
      refine h.1.2 ⟨hl, (f₀.trans hA').symm.subset, Finset.Subset.trans ?_ f₁.symm.subset⟩
      exact Finset.singleton_subset_iff.2 (Finset.mem_erase.2
        ⟨(by decide : (1 : Fin 3) ≠ 0), Finset.singleton_subset_iff.1 hB'⟩)
  -- the right short edge
  have h₂ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE (part_mono hu')) Z) := by
    refine isWeakEquivalence_precomp_collapse hZ hT hconst (0 : Fin 2) (1 : Fin 4) hu'
      fun G hc hG hne ↦ ?_
    obtain ⟨⟨hA, hB⟩, hc₂⟩ := hc
    obtain ⟨hl, h23, h1⟩ := not_not.1 fun h ↦ hG ⟨⟨⟨hA, hB⟩, hc₂⟩, h⟩
    have e₀ : (addVertex (0 : Fin 2) (1 : Fin 4) G).1 0 = insert (1 : Fin 4) (G.1 0) := rfl
    have e₁ : (addVertex (0 : Fin 2) (1 : Fin 4) G).1 1 = G.1 1 := rfl
    have f₀ : (removeVertex (0 : Fin 2) (1 : Fin 4) G).1 0 = (G.1 0).erase (1 : Fin 4) := rfl
    have f₁ : (removeVertex (0 : Fin 2) (1 : Fin 4) G).1 1 = G.1 1 := rfl
    refine ⟨lab G hl, fun e ↦ ?_, ⟨⟨?_, e₁.subset.trans hB⟩, ?_⟩, ?_⟩
    · exact (by decide : ¬({2, 3} : Finset (Fin 4)) ⊆ {1}) (h23.trans e.subset)
    · exact e₀.subset.trans
        (Finset.insert_subset (by decide : (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4))) hA)
    · exact fun h ↦ hc₂ ⟨hl, (by decide : ({2} : Finset (Fin 4)) ⊆ {2, 3}).trans h23,
        h.2.2.trans e₁.subset⟩
    · intro h
      refine h.2 ⟨hl, Finset.Subset.trans ?_ f₀.symm.subset, h1.trans f₁.symm.subset⟩
      exact fun y hy ↦ Finset.mem_erase.2
        ⟨(by decide : ∀ y : Fin 4, y ∈ ({2, 3} : Finset (Fin 4)) → y ≠ 1) y hy, h23 hy⟩
  rw [← Local.Sub.homOfLE_comp (part_mono hu) (part_mono hu'), mapSpace.precomp_comp]
  exact h₂.comp h₁

/-- **The ends of the left sides are free**: a complete target sees the left sides with the ends
of the cube only in the cube times the left sides of the corner. -/
theorem isWeakEquivalence_precomp_cubeSide_cornerLeft {j : ℕ} {Z : Local.Diagram (j + 2)}
    (hZ : Canon.IsInjectivelyFibrant Z)
    (hc : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) j) Z) :=
  isWeakEquivalence_precomp_cubeSide _
    (fun _ hW hcW hconst ↦ isWeakEquivalence_precomp_cornerLeft hW
      (Local.isTarget_of_isSymmetricMonoidalComplete hcW) hconst) j hZ hc

/-- **The long edge is forced**: the boundary of a cap is local over its sides, in which the
triangle on the top of the corner is missing. -/
theorem isLocal_cubeSides_le (j : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE
      (part_mono (cubeWith_mono j (t := pairCorner) cornerSides_le))) := by
  refine isLocal_cubeWith topVertices (Function.Embedding.refl (Fin 1)) cornerBoundary_le
    topVertices_mem_cornerBoundary (SetLike.ext fun G ↦ ?_)
    (fun G hG ↦ Classical.byCases Or.inl fun h ↦
      Or.inr (le_topVertices hG fun h' ↦ h (cornerLeft_le h'))) cornerSides_le
    (Local.isLocal_hullBoundary fun _ ↦ exists_le_len_prefixIndex ⟨0, le_refl 2⟩ j)
  rw [Local.mem_pullFaces, Local.hullBoundary_eq_avoiding]
  exact Iff.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨cornerBoundary.lower (Local.embFace_mono _ _ (Local.le_topFace G))
      topVertices_mem_cornerBoundary, h⟩⟩
    (Local.embFace_mem_avoiding topVertices (G := G)
      (a := ({1, 3} : Finset (Fin 4))) (b := ({1} : Finset (Fin 3))) (by rfl) (by rfl))

end CobordismGeneral.Values

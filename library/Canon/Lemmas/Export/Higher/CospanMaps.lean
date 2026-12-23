import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# The map of homotopy fibre products induced by a map of cospans

The map is determined by its three components, and for cospans of Kan complexes it is a weak
homotopy equivalence when the three components of the map of cospans are ones.

## Main results

* `Export.CospanMaps.existsUnique_map`: existence and uniqueness.
* `Export.CospanMaps.isWeakEquivalence_of_components`: homotopy invariance.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory HigherCat

noncomputable section

namespace Export.CospanMaps

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}

/-- There is exactly one map of homotopy fibre products with given three components. -/
theorem existsUnique_map (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g') :
    ∃! φ : hoPullback f g ⟶ hoPullback f' g',
      φ ≫ hoPullback.fst f' g' = hoPullback.fst f g ≫ a ∧
        φ ≫ hoPullback.snd f' g' = hoPullback.snd f g ≫ b ∧
          φ ≫ hoPullback.path f' g' = hoPullback.path f g ≫ (ihom Δ[1]).map c :=
  ⟨hoPullback.map a b c hf hg,
    ⟨hoPullback.map_fst a b c hf hg, hoPullback.map_snd a b c hf hg,
      hoPullback.map_path a b c hf hg⟩,
    fun _ ⟨h₁, h₂, h₃⟩ => hoPullback.hom_ext (h₁.trans (hoPullback.map_fst a b c hf hg).symm)
      (h₂.trans (hoPullback.map_snd a b c hf hg).symm)
      (h₃.trans (hoPullback.map_path a b c hf hg).symm)⟩

/-- A map of homotopy fibre products of Kan complexes with weak homotopy equivalences as its
components is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_components [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y'] [SSet.KanComplex Z']
    (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g') (ha : IsWeakEquivalence a)
    (hb : IsWeakEquivalence b) (hc : IsWeakEquivalence c)
    {φ : hoPullback f g ⟶ hoPullback f' g'}
    (h₁ : φ ≫ hoPullback.fst f' g' = hoPullback.fst f g ≫ a)
    (h₂ : φ ≫ hoPullback.snd f' g' = hoPullback.snd f g ≫ b)
    (h₃ : φ ≫ hoPullback.path f' g' = hoPullback.path f g ≫ (ihom Δ[1]).map c) :
    IsWeakEquivalence φ := by
  rw [(existsUnique_map hf hg).unique ⟨h₁, h₂, h₃⟩ ⟨hoPullback.map_fst a b c hf hg,
    hoPullback.map_snd a b c hf hg, hoPullback.map_path a b c hf hg⟩]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ha hb hc hf hg

end Export.CospanMaps

import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Spaces of arrows of a multi-simplicial space with discrete levels

The space of arrows between two objects is a homotopy fibre. Over a simplicial set with constant
paths only it is a strict fibre, so discrete levels give discrete levels again.

## Main results

* `ComplementaryLemmas.NCategory.exists_iso_discrete_homSpace`: the levels of the space of arrows
  between two objects are discrete.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace ComplementaryLemmas.NCategory

/-- An isomorphism carries over that all paths are constant. -/
theorem hasConstantPaths_of_iso {K L : SSet.{u}} (e : K ≅ L) (hL : HasConstantPaths L) :
    HasConstantPaths K := by
  intro J Φ
  rw [← cancel_mono e.hom]
  simpa only [Category.assoc] using hL J (Φ ≫ e.hom)

/-- The homotopy fibre of a map out of a discrete simplicial set, over a vertex of a simplicial
set with constant paths only, is discrete. -/
theorem exists_iso_discrete_hoPullback {K Z : SSet.{u}}
    (hK : ∃ S : Type u, Nonempty (K ≅ discrete.obj S)) (hZ : HasConstantPaths Z) (f : K ⟶ Z)
    (g : Δ[0] ⟶ Z) : ∃ S : Type u, Nonempty (hoPullback f g ≅ discrete.obj S) := by
  obtain ⟨S, ⟨e⟩⟩ := hK
  have hf : f ≫ 𝟙 Z = e.hom ≫ e.inv ≫ f := by simp
  have hg : g ≫ 𝟙 Z = 𝟙 Δ[0] ≫ g := by simp
  have := hoPullback.isIso_map e.hom (𝟙 Δ[0]) (𝟙 Z) hf hg
  exact ⟨_, ⟨asIso (hoPullback.map e.hom (𝟙 Δ[0]) (𝟙 Z) hf hg) ≪≫
    discreteFibreIso hZ (e.inv ≫ f) g⟩⟩

/-- The levels of the space of arrows between two objects of a multi-simplicial space with
discrete levels are discrete. -/
theorem exists_iso_discrete_homSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hd : ∀ k, ∃ S : Type u, Nonempty (X.obj k ≅ discrete.obj S)) (x y : X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ S : Type u, Nonempty ((X.homSpace x y).obj k ≅ discrete.obj S) := by
  have hc (k) : HasConstantPaths (X.obj k) := by
    obtain ⟨S, ⟨e⟩⟩ := hd k
    exact hasConstantPaths_of_iso e (hasConstantPaths_discrete S)
  exact exists_iso_discrete_hoPullback (hd _) ((hc _).tensor (hc _)) _ _

end ComplementaryLemmas.NCategory

/-
The level classes of the reversed mirror image of a knot.
-/
import Canon.Knot.SphereMirror
import Canon.KnotFloer.Upsilon.Proofs.LevelClass
import Canon.Lemmas.Grid.LevelClassMirror
import Canon.Lemmas.Grid.LevelClassRelabel

/-!
# The reversed mirror image

If `s` is the least weight with a level class on a diagram of a knot, then `-s` is the least
weight on every diagram of the reversed mirror image: the reflection in a vertical line presents
the mirror image and negates the least weight, and the reflection in the diagonal reverses the
knot and keeps the level classes.

## Main results

* `Grid.hasLevelClass_sphereMirror_reverse_iff`: the classes of the reversed mirror image.
* `Grid.hasLevelClass_sphereMirror_reverse_neg`: the class at the negative of the least weight.
-/

open scoped Manifold

namespace Grid

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n n' : ℕ}
  {G : Diagram n} {G' : Diagram n'} {t : ℝ}

/-- **The classes of the reversed mirror image**: one at `-s` exactly if the knot has none below
`s`. -/
theorem hasLevelClass_sphereMirror_reverse_iff (hG : G.Presents K)
    (hG' : G'.Presents K.sphereMirror.reverse) (μ : Fin n) (μ' : Fin n') (ht : 0 < t)
    (ht2 : t ≤ 2) (s : ℝ) :
    G'.HasLevelClass μ' t (-s) ↔ ∀ s', s' < s → ¬ G.HasLevelClass μ t s' := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have hknot := hG.comp_eq
  have hH := GridConcordance.presents_reflectCols hG
  rw [hasLevelClass_iff_of_presents ht ht2 hG' (GridConcordance.presents_transpose hH) μ'
      ((GridConcordance.reflectCols G).O μ) (-s),
    Diagram.hasLevelClass_transpose_iff
      (fun i j => (GridConcordance.reflectCols_comp_eq_iff G).2 (hknot _ _)),
    G.hasLevelClass_reflectCols_iff hknot μ μ ⟨ht.le, ht2⟩ s]

/-- **The class of the reversed mirror image at the negative of the least weight.** -/
theorem hasLevelClass_sphereMirror_reverse_neg (hG : G.Presents K)
    (hG' : G'.Presents K.sphereMirror.reverse) (μ : Fin n) (μ' : Fin n') {s : ℝ} (ht : 0 < t)
    (ht2 : t ≤ 2) (hs : IsLeast {s | G.HasLevelClass μ t s} s) : G'.HasLevelClass μ' t (-s) :=
  (hasLevelClass_sphereMirror_reverse_iff hG hG' μ μ' ht ht2 s).2
    fun _ h h' => (hs.2 h').not_gt h

end Grid

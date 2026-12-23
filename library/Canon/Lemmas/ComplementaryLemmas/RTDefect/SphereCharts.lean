/-
Charts of the realisation of a decorated sphere.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Charts of decorated spheres

The realisation of a decorated sphere with punctures is a surface: every point has a neighbourhood
that is a plane.

## Main results

* `ComplementaryLemmas.RTDefect.exists_isOpenEmbedding`: the planes around the points.
-/

open CategoryTheory MonoidalCategory Set Topology TensorCat DefectTQFT.RTDefect

noncomputable section

universe v

namespace ComplementaryLemmas.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- Every point of the realisation of a decorated sphere is in an open plane. -/
theorem exists_isOpenEmbedding (d : SphereDrawing P E) (x : d.sphere.Space) :
    ∃ j : ℂ → d.sphere.Space, IsOpenEmbedding j ∧ x ∈ range j := by
  obtain ⟨T, name, hT, -⟩ := d.isPunctured
  let e := FieldTheoryResults.RTDefect.realise hT
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (e x)
  obtain ⟨r, hr, hc⟩ := Metric.isOpen_iff.1 c.open_target _
    (c.map_source (mem_chart_source _ (e x)))
  let b := OpenPartialHomeomorph.univBall (c (e x)) r
  let φ := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hb : (b.trans c.symm).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter]
    refine eq_univ_of_forall fun y => hc ?_
    rw [← OpenPartialHomeomorph.univBall_target (c (e x)) hr]
    exact b.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  refine ⟨e.symm ∘ b.trans c.symm ∘ φ, e.symm.isOpenEmbedding.comp
    (((b.trans c.symm).isOpenEmbedding hb).comp φ.isOpenEmbedding), φ.symm 0, ?_⟩
  simp [b, c, OpenPartialHomeomorph.univBall_apply_zero]

end ComplementaryLemmas.RTDefect

end

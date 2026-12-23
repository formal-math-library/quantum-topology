/-
The two ends of the system of a layer figure.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.EndGerms
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.TopMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.PartRegular.Part
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionCollar

/-!
# The ends of the layers

The collar of a region moves the lower end as its motion there and fixes the upper one.  At a
free face of a system whose chart is a sheared collar of the upper end, a move supported near the
centre makes it the collar.

## Main results

* `FieldTheoryResults.Orbifold.RegionCollar.map_inEnd`, `map_outEnd`: the collar on the ends.
* `FieldTheoryResults.Orbifold.exists_outEndMove`: the move at a free face.
-/

open Set Filter Function Topology DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace RegionCollar

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} {hδ : IsRegionPattern g δ} {hK : IsRegionChart h₀ δ K}
  (A : RegionCollar hδ hK)

/-- On the lower end the collar is its motion there. -/
theorem map_inEnd (y : (atomSurface g).surface.carrier) :
    A.map ((BordismB.cylinder (atomSurface g).surface).inEnd y) =
      (BordismB.cylinder (atomSurface g).surface).inEnd (A.motionEnd y) := by
  obtain ⟨f, q, rfl⟩ := (doublePattern hδ hK).flagComplex.surjective y
  rw [← cylinderLevel_zero, ← cylinderLevel_zero]
  have h₁ := ((doublePattern hδ hK).isBottom_straightCollar (doublePole g δ true)
    (doublePole g δ false)).cell_apply f q
  rw [← h₁]
  exact A.isBottom.cell_apply f q

/-- On the upper end the collar is the identity. -/
theorem map_outEnd (y : (atomSurface g).surface.carrier) :
    A.map ((BordismB.cylinder (atomSurface g).surface).outEnd y) =
      (BordismB.cylinder (atomSurface g).surface).outEnd y :=
  (A.motion.apply_one _).symm.trans (A.motion_outEnd 1 y)

end RegionCollar

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}

/-- **The move at a free face.**  A chart at the upper end that is the collar up to the depth and
a shear becomes the collar by a move supported in a given neighbourhood of the centre; the line
out of the boundary stays a graph over the depth. -/
theorem exists_outEndMove (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
    {a : Fin T.card × Fin 4} {g : ℝ × ℝ → Q.carrier}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0) (α β : ℝ)
    (hf : ∀ᶠ w in 𝓝 0, 0 ≤ w.2.2 → T.faceMap a w =
      collarChart V.outCollar g (w.1 + α * w.2.2, w.2.1 + β * w.2.2, w.2.2 / (8 - 2 * w.2.2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ U ∈ 𝓝 (T.faceMap a 0), ∃ (Θ : V.carrier ≃ₜ V.carrier) (C : Set V.carrier)
      (G : (ContinuousMap.id V.carrier).Homotopy (Θ : C(V.carrier, V.carrier)))
      (γ : ℝ → ℝ × ℝ × ℝ),
      IsCompact C ∧ C ⊆ U ∧
      (∀ t y, y ∉ C ∨ y ∈ (𝓡∂ (2 + 1)).boundary V.carrier → G (t, y) = y) ∧
      (∀ y, (y ∉ C ∨ ∃ t, y ∈ T.chart t '' DualModel.openTetrahedron) →
        IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Θ y) ∧
      (∀ᶠ w in 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0,
        Θ (T.faceMap a w) = collarChart V.outCollar g w) ∧
      ContinuousOn γ (Ico 0 r) ∧ γ 0 = 0 ∧
      (∀ t ∈ Ico 0 r, Θ (T.faceMap a (0, 0, t)) = collarChart V.outCollar g (γ t)) ∧
      ∀ t ∈ Ioo 0 r, ∃ q ∈ Icc 0 (1 + ε), ∃ d > 0, HasDerivAt γ (q * α, q * β, d) t := by
  obtain ⟨r, hr, hmove⟩ := exists_topMove V.isOpenEmbedding_outCollar
    V.isLocalDiffeomorph_outCollar outCollar_mem_boundary_iff hg α β hf hε
  refine ⟨r, hr, fun U hU => ?_⟩
  obtain ⟨Θ, C, G, γ, hC, hCU, hfix, hloc, hrest⟩ := hmove U hU
  refine ⟨Θ, C, G, γ, hC, hCU, hfix, fun y hy => hloc y (hy.imp_right ?_), hrest⟩
  rintro ⟨t, p, hp, rfl⟩ hB
  obtain ⟨j, hj, -⟩ := (T.chart_mem_iff (DualModel.openTetrahedron_subset_openStar hp)).1 hB
  exact (hp j).ne' hj

end FieldTheoryResults.Orbifold

end

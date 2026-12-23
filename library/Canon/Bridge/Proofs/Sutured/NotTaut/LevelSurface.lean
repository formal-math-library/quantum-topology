/-
The smooth structure and the orientation of a regular level in a three-manifold with boundary.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Model
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.RegularCut

/-!
# Regular levels as oriented surfaces

A function on a three-manifold with boundary that is regular at a zero, and along the boundary if
the zero lies there, is the last coordinate of a chart.  So the half-plane parametrises its zeros
near that point.  If all zeros are regular they form a smooth surface with boundary, which an
orientation of the manifold orients.

## Main results

* `Sutured.NotTaut.exists_levelPieceChart`: the parametrisation.
* `Sutured.NotTaut.exists_orientation_level`: the oriented surface.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.NotTaut

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {G : N → ℝ}

/-- Near a regular zero of a function the half-plane parametrises the zeros. -/
theorem exists_levelPieceChart (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G) {x : N}
    (hreg : ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary N → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ)) :
    ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡∂ 3) (G ⁻¹' {0}), x ∈ c.source := by
  obtain ⟨e, he, hxe, -, heG⟩ :=
    Canon.exists_levelChart isOpen_univ hG.contMDiffOn (mem_univ x) hreg
  -- the plane of the first two coordinates
  let i : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z 0, z 1, 0]
  let p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun y => !₂[y 0, y 1]
  have hi : ContDiff ℝ ∞ i := contDiff_piLp' 2 fun k => by
    fin_cases k
    exacts [contDiff_piLp_apply 2, contDiff_piLp_apply 2, contDiff_const]
  have hp : ContDiff ℝ ∞ p := contDiff_piLp' 2 fun k => by
    fin_cases k <;> exact contDiff_piLp_apply 2
  have hir : ∀ z ∈ range (𝓡∂ 2), ((𝓡∂ 3).symm (i z)).val = i z := fun z hz => by
    rw [range_modelWithCornersEuclideanHalfSpace] at hz
    exact (𝓡∂ 3).right_inv (by rwa [range_modelWithCornersEuclideanHalfSpace])
  have hip : ∀ y ∈ G ⁻¹' {0} ∩ e.source, (𝓡∂ 3).symm (i (p (e y).val)) = e y := fun y hy => by
    have h : (e y).val 2 = 0 := (heG y hy.2).trans hy.1
    rw [show i (p (e y).val) = (e y).val by ext k; fin_cases k <;> simp [i, p, h]]
    exact (𝓡∂ 3).left_inv (e y)
  exact ⟨{
    source := e.source
    domain := (fun z => (𝓡∂ 3).symm (i z)) ⁻¹' e.target
    coord := fun y => p (e y).val
    param := fun z => e.symm ((𝓡∂ 3).symm (i z))
    isOpen_source := e.open_source
    isOpen_domain := e.open_target.preimage ((𝓡∂ 3).continuous_symm.comp hi.continuous)
    contMDiffOn_coord := hp.contMDiff.comp_contMDiffOn
      ((𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he))
    contMDiffOn_param := (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((𝓡∂ 3).contMDiffOn_symm.comp hi.contMDiff.contMDiffOn fun z hz =>
        ⟨(𝓡∂ 3).symm (i z), hir z hz.2⟩) fun z hz => hz.1
    coord_mem := fun y hy => ⟨by
      rw [mem_preimage, hip y hy]
      exact e.map_source hy.2, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (e y).2⟩
    param_mem := fun z hz => ⟨by
      have h := heG _ (e.map_target hz.1)
      rw [e.right_inv hz.1, hir z hz.2] at h
      exact h.symm, e.map_target hz.1⟩
    param_coord := fun y hy => (congrArg e.symm (hip y hy)).trans (e.left_inv hy.2)
    coord_param := fun z hz => by
      rw [e.right_inv hz.1, hir z hz.2]
      ext k
      fin_cases k <;> simp [i, p] }, hxe⟩

/-- **A regular level in an oriented three-manifold with boundary is an oriented surface.** -/
theorem exists_orientation_level (o : Manifold.Orientation (𝓡∂ 3) N)
    (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G) (hreg : ∀ x, G x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      (x ∈ (𝓡∂ 3).boundary N → v 0 = 0) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ)) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) ↥(G ⁻¹' {0}))
      (_ : IsManifold (𝓡∂ 2) ∞ ↥(G ⁻¹' {0})),
      Nonempty (Manifold.Orientation (𝓡∂ 2) ↥(G ⁻¹' {0})) := by
  have h : ∀ x : ↥(G ⁻¹' {0}), ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡∂ 3) (G ⁻¹' {0}),
      (x : N) ∈ c.source := fun x => exists_levelPieceChart hG (hreg x x.2)
  let _ := Manifold.PieceChart.chartedSpace h
  have hm := Manifold.PieceChart.isManifold h
  obtain ⟨R, -⟩ := o.exists_coorientation (Module.finBasis ℝ ℝ).orientation
    ((Manifold.PieceChart.contMDiff_val h).of_le (by simp)) (hG.of_le (by simp)) (fun y => y.2)
    (Manifold.PieceChart.injective_mfderiv_val h) (fun y h0 => by
      obtain ⟨v, -, hv⟩ := hreg y y.2
      exact hv (DFunLike.congr_fun h0 v)) (by simp)
  exact ⟨_, hm, ⟨R⟩⟩

end Sutured.NotTaut

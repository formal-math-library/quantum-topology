/-
Diagrams moved by supported diffeomorphisms.
-/
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Moved diagrams

A diffeomorphism of space with compact support in the open cube that keeps the squares of a diagram
upward carries the diagram to a diagram.

## Main results

* `SkeinStructure.GraphBasis.exists_moved`, `SkeinStructure.GraphBasis.map_map_of_eqOn`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of an image, by a map known near the figure. -/
theorem map_map_of_eqOn {F : Figure C} {Ψ g f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hΨ : ∀ p ∈ U, DifferentiableAt ℝ Ψ p) (hg : Differentiable ℝ g)
    (h₁ : ∀ z ∈ F.1, z.1 ∈ U) (h₂ : ∀ w ∈ F.2, ∀ q, w.1 q ∈ U) (he : EqOn (g ∘ Ψ) f U) :
    (F.map Ψ).map g = F.map f := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hd : fderiv ℝ f z.1 = (fderiv ℝ g (Ψ z.1)).comp (fderiv ℝ Ψ z.1) := by
      rw [← fderiv_comp z.1 (hg _) (hΨ _ (h₁ z hz))]
      exact (Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hU.mem_nhds (h₁ z hz)) he : g ∘ Ψ =ᶠ[𝓝 z.1] f)).symm
    simp only [hd, ContinuousLinearMap.coe_comp, Function.comp_apply]
    exact Prod.ext (he (h₁ z hz)) rfl
  · show _ '' (_ '' F.2) = _ '' F.2
    rw [image_image]
    exact image_congr fun w hw => Prod.ext (funext fun q => he (h₂ w hw q)) rfl

variable {A B : Boundary C}

/-- **A diagram moved.** -/
theorem exists_moved (D : Diagram A B) {N O : Set (ℝ × ℝ × ℝ)} (hD : D.support ∩ openCube ⊆ N)
    {g : SpaceDiffeo} (hg : IsSupportedIn g O) (hON : O ⊆ N) (hOc : O ⊆ openCube)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => g (D.plaque c q)) q (0, 1)).2.2) :
    ∃ D' : Diagram A B, D'.support ∩ openCube ⊆ N ∧
      innerFigure D'.figure = (innerFigure D.figure).map g := by
  have hgd : Differentiable ℝ g := g.contMDiff.contDiff.differentiable (by simp)
  obtain ⟨K, hK, hKO, hfix⟩ := hg.2
  have hc : ∀ p, g p ∈ openCube ↔ p ∈ openCube := fun p => (hg.mono hOc).apply_mem_iff
  have hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), g q = q := fun top a _ =>
    (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h => by
      have := (hOc (hKO h)).2
      cases top <;> simp [level] at this) fun q hq => hfix q hq)
  have hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![fderiv ℝ g (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ g (D.strand r s) (D.framing r s)] := fun r s hs => by
    have h := LinearIndependent.pair_iff.1 (D.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun a b hab => h a b ?_
    refine injective_of_det3_pos _ (hg.1 (D.strand r s)) ?_
    rw [map_add, map_smul, map_smul, map_zero, hab]
  have hup' : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ g (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2 := fun c q hq => by
    have := hup c q hq
    rwa [fderiv_comp_space (hgd _) (((D.plaque_contDiff c).differentiable (by simp)) _)] at this
  set D' := D.mapSpace g.contMDiff.contDiff g.injective.injOn (fun p _ hp => (hc p).2 hp) hface
    hstrand (fun _ _ _ => hg.1 _) hup' with hD'
  have hfig : D'.figure = D.figure.map g := Diagram.figure_mapSpace ..
  have hN : ∀ p ∈ N, g p ∈ N := fun p hp => (hg.mono hON).apply_mem_iff.2 hp
  refine ⟨D', CobordismGraph.support_inter_subset D' ?_ ?_, ?_⟩
  · rw [hfig]
    rintro _ ⟨z, hz, rfl⟩ hzc
    exact hN _ (hD ⟨D.fst_mem_support_of_mem_figure hz, (hc _).1 hzc⟩)
  · rw [hfig]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ q
    exact hN _ (hD ⟨D.plaque_mem_support c q.2, D.plaque_mem_openCube c q q.2⟩)
  · rw [hfig]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨⟨w, hw, rfl⟩, hzc⟩
      exact ⟨w, ⟨hw, (hc _).1 hzc⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwc⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (hc _).2 hwc⟩

end SkeinStructure.GraphBasis

end

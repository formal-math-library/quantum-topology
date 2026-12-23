/-
Diagrams carried to other end points by maps of space.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Diagrams carried to other end points

A smooth map of space that is injective with positive frames on a diagram, keeps its coupons
upward and carries the vertical lines at its points on the faces to vertical lines at other
points carries the figure of the diagram to that of a diagram between these points.

## Main results

* `SkeinStructure.GraphBasis.exists_diagram_map`: the carried diagram.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- `Θ` carries the end at `a` on the face `top` to that at `b`: the point, its colour and
direction, the vertical line near it and, along this line, the framing. -/
def CarriesEnd (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (top : Bool)
    (a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : Prop :=
  b.2.2 = a.2.2 ∧ Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top) ∧
    ∀ᶠ z in 𝓝 (level top), (Θ (a.1.1, a.1.2, z)).1 = b.1.1 ∧ (Θ (a.1.1, a.1.2, z)).2.1 = b.1.2 ∧
      fderiv ℝ Θ (a.1.1, a.1.2, z) (a.2.1.1, a.2.1.2, 0) = (b.2.1.1, b.2.1.2, 0)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An end is carried alike by maps that agree near its point. -/
theorem CarriesEnd.congr {Θ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {top : Bool}
    {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : CarriesEnd Θ top a b)
    (e : Θ' =ᶠ[𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ)] Θ) : CarriesEnd Θ' top a b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, e.self_of_nhds.trans h2, ?_⟩
  have hev := ((show Continuous fun z : ℝ => ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ) by
    fun_prop).continuousAt (x := level top)).eventually e.eventuallyEq_nhds
  filter_upwards [hev, h3] with z hz h3
  rw [hz.self_of_nhds, hz.fderiv_eq]
  exact h3

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A vertical end is carried to a vertical end. -/
theorem CarriesEnd.isVerticalEnd {top e : Bool} {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : CarriesEnd Θ top a b) {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hv : IsVerticalEnd γ ν e top a.1 a.2.1) :
    IsVerticalEnd (fun s => Θ (γ s)) (fun s => fderiv ℝ Θ (γ s) (ν s)) e top b.1 b.2.1 := by
  obtain ⟨-, hp, hline⟩ := h
  obtain ⟨h1, h2, h3⟩ := hv
  have hd := hline.self_of_nhds.2.2
  refine ⟨show Θ (γ (level e)) = _ by rw [h1, hp],
    show fderiv ℝ Θ (γ (level e)) (ν (level e)) = _ by rw [h1, h2]; exact hd, ?_⟩
  have hlim : Tendsto (fun s => (γ s).2.2) (𝓝[Icc 0 1] (level e)) (𝓝 (level top)) := by
    have := (show Continuous fun s => (γ s).2.2 by fun_prop).continuousWithinAt
      (s := Icc (0 : ℝ) 1) (x := level e)
    simpa [ContinuousWithinAt, h1] using this
  filter_upwards [h3, hlim.eventually hline] with s hs hl
  have e' : γ s = (a.1.1, a.1.2, (γ s).2.2) := Prod.ext hs.1 (Prod.ext hs.2.1 rfl)
  refine ⟨?_, ?_, ?_⟩
  · show (Θ (γ s)).1 = _
    rw [e']; exact hl.1
  · show (Θ (γ s)).2.1 = _
    rw [e']; exact hl.2.1
  · show fderiv ℝ Θ (γ s) (ν s) = fderiv ℝ Θ (γ (level e)) (ν (level e))
    rw [hs.2.2, h1, h2, hd, e']
    exact hl.2.2

/-- **The carried diagram.** -/
theorem exists_diagram_map (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hcube : ∀ q ∈ D.support, q ∈ openCube → Θ q ∈ openCube)
    (hdet : ∀ p ∈ D.support, 0 < det3 (fderiv ℝ Θ p (1, 0, 0)) (fderiv ℝ Θ p (0, 1, 0))
      (fderiv ℝ Θ p (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Θ (D.plaque c q)) q (0, 1)).2.2)
    (hend : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∃ b ∈ (if top then B' else A').pts, CarriesEnd Θ top a b)
    (hcover : ∀ top, ∀ b ∈ (if top then B' else A').pts,
      ∃ a ∈ (if top then B else A).pts, Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top)) :
    ∃ E : Diagram A' B', E.figure = D.figure.map Θ := by
  have hΘd : ∀ p, DifferentiableAt ℝ Θ p := fun p => hΘ.differentiable (by simp) p
  have hγd : ∀ r, Differentiable ℝ (D.strand r) := fun r =>
    (D.strand_contDiff r).differentiable (by simp)
  have hκd : ∀ c, Differentiable ℝ (D.plaque c) := fun c =>
    (D.plaque_contDiff c).differentiable (by simp)
  have hi : ∀ p ∈ D.support, Function.Injective (fderiv ℝ Θ p) := fun p hp =>
    injective_of_det3_pos _ (hdet p hp)
  refine ⟨{
    graph := D.graph
    colouring := D.colouring
    strand := fun r s => Θ (D.strand r s)
    framing := fun r s => fderiv ℝ Θ (D.strand r s) (D.framing r s)
    plaque := fun c q => Θ (D.plaque c q)
    boundary_covered := fun top b hb => ?_
    plaque_upward := hup
    strand_contDiff := fun r => hΘ.comp (D.strand_contDiff r)
    framing_contDiff := fun r =>
      contDiff_fderiv_comp_apply hΘ (D.strand_contDiff r) (D.framing_contDiff r)
    plaque_contDiff := fun c => hΘ.comp (D.plaque_contDiff c)
    framing_independent := fun r s hs => ?_
    plaque_immersion := fun c q hq x y hxy => ?_
    annular_periodic := fun r hr => ⟨fun s => ?_, fun s => ?_⟩
    strand_injective := fun r r' s s' hs hs' h => D.strand_injective r r' s s' hs hs'
      (hinj (D.strand_mem_support r hs) (D.strand_mem_support r' hs') h)
    plaque_injective := fun c c' q q' hq hq' h => D.plaque_injective c c' q q' hq hq'
      (hinj (D.plaque_mem_support c hq) (D.plaque_mem_support c' hq') h)
    strand_plaque := fun r c s q hs hq h => D.strand_plaque r c s q hs hq
      (hinj (D.strand_mem_support r hs) (D.plaque_mem_support c hq) h)
    legs_attached := fun c top => ?_
    strand_mem_openCube := fun r s hs h =>
      hcube _ (D.strand_mem_support r hs) (D.strand_mem_openCube r s hs h)
    plaque_mem_openCube := fun c q hq =>
      hcube _ (D.plaque_mem_support c hq) (D.plaque_mem_openCube c q hq)
    free_end := fun b hb => ?_ }, ?_⟩
  · obtain ⟨a, ha, e⟩ := hcover top b hb
    obtain ⟨r, hr, hr'⟩ := D.boundary_covered top a ha
    exact ⟨r, hr, by rw [hr', e]⟩
  · rw [deriv_comp_space (hΘd _) (hγd r s)]
    have h := (D.framing_independent r s hs).map' (fderiv ℝ Θ (D.strand r s)).toLinearMap
      (LinearMap.ker_eq_bot.2 (hi _ (D.strand_mem_support r hs)))
    have e : ![fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ Θ (D.strand r s) (D.framing r s)] =
        ⇑(fderiv ℝ Θ (D.strand r s)) ∘ ![deriv (D.strand r) s, D.framing r s] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact h
  · rw [fderiv_comp_space (hΘd _) (hκd c q), fderiv_comp_space (hΘd _) (hκd c q)] at hxy
    exact D.plaque_immersion c q hq (hi _ (D.plaque_mem_support c hq) hxy)
  · simp only [(D.annular_periodic r hr).1 s]
  · simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hx := h2 x (List.of_mem_zip hbx).2
    exact (h3.2 hbx).mapSpace (hΘ.differentiable (by simp))
      (hdet _ (D.plaque_mem_support c ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩)) (hγd b.1) (hκd c)
  · obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    obtain ⟨a', ha', hc⟩ := hend top a ha
    exact ⟨top, a', ha', h1.trans (congrArg Prod.fst hc.1).symm,
      (congrArg Prod.snd hc.1).trans h2, hc.isVerticalEnd (D.strand_contDiff b.1).continuous h3⟩
  · refine Prod.ext (Set.ext fun z => ?_) ?_
    · constructor
      · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
        refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        simp only [map_add, map_smul, deriv_comp_space (hΘd _) (hγd r s)]
      · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
        refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
        simp only [map_add, map_smul, deriv_comp_space (hΘd _) (hγd r s)]
    · simp only [Diagram.figure, Figure.map, Diagram.couponFigure]
      rw [← range_comp]
      rfl

end SkeinStructure.GraphBasis

end

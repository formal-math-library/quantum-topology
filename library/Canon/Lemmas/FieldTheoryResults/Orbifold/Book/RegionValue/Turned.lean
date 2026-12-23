/-
Diagrams carried by maps of space that may turn their ends to the other face.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Diagrams with turned ends

A map of space that is injective with positive frames on a diagram, keeps its coupons upward and
carries each of its ends to a vertical end, on either face, carries the diagram to a diagram
between these points.  An end that changes face changes its direction.

## Main definitions

* `FieldTheoryResults.Orbifold.TurnsEnd`: an end carried to an end of either face.

## Main results

* `FieldTheoryResults.Orbifold.exists_diagram_turned_of_legs`: the carried diagram, with upward
  parametrisations of its coupons to which its ribbons are attached.
* `FieldTheoryResults.Orbifold.exists_diagram_turned`: the carried diagram.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- `Θ` carries the end at `a` on the face `top` to that at `b` on the face `top'`: the point, its
colour, the vertical line near it and, along this line, the framing; the direction is kept when
the face is. -/
def TurnsEnd (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (top top' : Bool)
    (a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : Prop :=
  b.2.2.1 = a.2.2.1 ∧ b.2.2.2 = (a.2.2.2 == (top == top')) ∧
    Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top') ∧
    ∀ᶠ z in 𝓝 (level top), (Θ (a.1.1, a.1.2, z)).1 = b.1.1 ∧ (Θ (a.1.1, a.1.2, z)).2.1 = b.1.2 ∧
      fderiv ℝ Θ (a.1.1, a.1.2, z) (a.2.1.1, a.2.1.2, 0) = (b.2.1.1, b.2.1.2, 0)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A vertical end is carried to a vertical end. -/
theorem TurnsEnd.isVerticalEnd {top top' e : Bool} {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : TurnsEnd Θ top top' a b) {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hv : IsVerticalEnd γ ν e top a.1 a.2.1) :
    IsVerticalEnd (fun s => Θ (γ s)) (fun s => fderiv ℝ Θ (γ s) (ν s)) e top' b.1 b.2.1 := by
  obtain ⟨-, -, hp, hline⟩ := h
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

/-- The carried ribbons are attached to the carried coupons. -/
theorem exists_carriedLegs (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ)
    (hdet : ∀ p ∈ D.support, 0 < det3 (fderiv ℝ Θ p (1, 0, 0)) (fderiv ℝ Θ p (0, 1, 0))
      (fderiv ℝ Θ p (0, 0, 1))) (c : Fin D.graph.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (fun s => Θ (D.strand b.1 s))
        (fun s => fderiv ℝ Θ (D.strand b.1 s) (D.framing b.1 s)) (fun q => Θ (D.plaque c q)) b.2
          top x) (D.graph.legs c top) xs := by
  obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
  refine ⟨xs, h1, h2, ?_⟩
  rw [List.forall₂_iff_zip] at h3 ⊢
  refine ⟨h3.1, fun {b x} hbx => ?_⟩
  have hx := h2 x (List.of_mem_zip hbx).2
  exact (h3.2 hbx).mapSpace (hΘ.differentiable (by simp))
    (hdet _ (D.plaque_mem_support c ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩))
    ((D.strand_contDiff b.1).differentiable (by simp))
    ((D.plaque_contDiff c).differentiable (by simp))

/-- **The carried diagram with new parameters on its coupons.**  The parameters are smooth upward
parametrisations of the carried coupons, to which the carried ribbons are attached. -/
theorem exists_diagram_turned_of_legs (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : InjOn Θ D.support)
    (hcube : ∀ q ∈ D.support, q ∈ openCube → Θ q ∈ openCube)
    (hdet : ∀ p ∈ D.support, 0 < det3 (fderiv ℝ Θ p (1, 0, 0)) (fderiv ℝ Θ p (0, 1, 0))
      (fderiv ℝ Θ p (0, 0, 1)))
    {κ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (hκd : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ c) q))
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (κ c) q (0, 1)).2.2)
    (hsame : ∀ c, IsSameCoupon (fun q => Θ (D.plaque c q)) (fun q => κ c q))
    (hlegs : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (fun s => Θ (D.strand b.1 s))
        (fun s => fderiv ℝ Θ (D.strand b.1 s) (D.framing b.1 s)) (κ c) b.2 top x)
        (D.graph.legs c top) xs)
    (hend : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∃ top', ∃ b ∈ (if top' then B' else A').pts, TurnsEnd Θ top top' a b)
    (hcover : ∀ top', ∀ b ∈ (if top' then B' else A').pts,
      ∃ top, ∃ a ∈ (if top then B else A).pts,
        Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top')) :
    ∃ E : Diagram A' B', E.figure = ((D.figure.map Θ).1,
      range fun c => (unitSquare.domRestrict (κ c), Arrow.mk (D.colouring.coupon c))) := by
  have hΘd : ∀ p, DifferentiableAt ℝ Θ p := fun p => hΘ.differentiable (by simp) p
  have hγd : ∀ r, Differentiable ℝ (D.strand r) := fun r =>
    (D.strand_contDiff r).differentiable (by simp)
  have hi : ∀ p ∈ D.support, Function.Injective (fderiv ℝ Θ p) := fun p hp =>
    injective_of_det3_pos _ (hdet p hp)
  choose σ hσ hσb _ using hsame
  have hκeq : ∀ c (q : unitSquare), κ c q = Θ (D.plaque c (σ c q)) := hσ
  refine ⟨{
    graph := D.graph
    colouring := D.colouring
    strand := fun r s => Θ (D.strand r s)
    framing := fun r s => fderiv ℝ Θ (D.strand r s) (D.framing r s)
    plaque := κ
    boundary_covered := fun top b hb => ?_
    plaque_upward := hup
    strand_contDiff := fun r => hΘ.comp (D.strand_contDiff r)
    framing_contDiff := fun r =>
      contDiff_fderiv_comp_apply hΘ (D.strand_contDiff r) (D.framing_contDiff r)
    plaque_contDiff := hκ
    framing_independent := fun r s hs => ?_
    plaque_immersion := hκd
    annular_periodic := fun r hr => ⟨fun s => ?_, fun s => ?_⟩
    strand_injective := fun r r' s s' hs hs' h => D.strand_injective r r' s s' hs hs'
      (hinj (D.strand_mem_support r hs) (D.strand_mem_support r' hs') h)
    plaque_injective := fun c c' q q' hq hq' h => ?_
    strand_plaque := fun r c s q hs hq h => ?_
    legs_attached := hlegs
    strand_mem_openCube := fun r s hs h =>
      hcube _ (D.strand_mem_support r hs) (D.strand_mem_openCube r s hs h)
    plaque_mem_openCube := fun c q hq => by
      rw [hκeq c ⟨q, hq⟩]
      exact hcube _ (D.plaque_mem_support c (σ c _).2) (D.plaque_mem_openCube c _ (σ c _).2)
    free_end := fun b hb => ?_ }, ?_⟩
  · obtain ⟨top₀, a, ha, e⟩ := hcover top b hb
    obtain ⟨r, hr, hr'⟩ := D.boundary_covered top₀ a ha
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
  · simp only [(D.annular_periodic r hr).1 s]
  · simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]
  · rw [hκeq c ⟨q, hq⟩, hκeq c' ⟨q', hq'⟩] at h
    obtain ⟨rfl, h2⟩ := D.plaque_injective c c' _ _ (σ c ⟨q, hq⟩).2 (σ c' ⟨q', hq'⟩).2
      (hinj (D.plaque_mem_support c (σ c _).2) (D.plaque_mem_support c' (σ c' _).2) h)
    exact ⟨rfl, congrArg Subtype.val ((σ c).injective (Subtype.ext h2))⟩
  · rw [hκeq c ⟨q, hq⟩] at h
    obtain ⟨e, top, hl, hse, hqt⟩ := D.strand_plaque r c s _ hs (σ c ⟨q, hq⟩).2
      (hinj (D.strand_mem_support r hs) (D.plaque_mem_support c (σ c _).2) h)
    refine ⟨e, top, hl, hse, ?_⟩
    cases top
    exacts [(hσb c ⟨q, hq⟩).1.1 hqt, (hσb c ⟨q, hq⟩).2.1 hqt]
  · obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    obtain ⟨top', a', ha', hc⟩ := hend top a ha
    refine ⟨top', a', ha', h1.trans hc.1.symm, ?_,
      hc.isVerticalEnd (D.strand_contDiff b.1).continuous h3⟩
    rw [hc.2.1, h2]
    unfold RibbonGraphB.upward
    cases top <;> cases top' <;> cases (b.2 == D.graph.dir b.1) <;> rfl
  · refine Prod.ext (Set.ext fun z => ?_) ?_
    · constructor
      · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
        refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        simp only [map_add, map_smul, deriv_comp_space (hΘd _) (hγd r s)]
      · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
        refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
        simp only [map_add, map_smul, deriv_comp_space (hΘd _) (hγd r s)]
    · rfl

/-- **The carried diagram.** -/
theorem exists_diagram_turned (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hcube : ∀ q ∈ D.support, q ∈ openCube → Θ q ∈ openCube)
    (hdet : ∀ p ∈ D.support, 0 < det3 (fderiv ℝ Θ p (1, 0, 0)) (fderiv ℝ Θ p (0, 1, 0))
      (fderiv ℝ Θ p (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Θ (D.plaque c q)) q (0, 1)).2.2)
    (hend : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∃ top', ∃ b ∈ (if top' then B' else A').pts, TurnsEnd Θ top top' a b)
    (hcover : ∀ top', ∀ b ∈ (if top' then B' else A').pts,
      ∃ top, ∃ a ∈ (if top then B else A).pts,
        Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top')) :
    ∃ E : Diagram A' B', E.figure = D.figure.map Θ := by
  obtain ⟨E, hE⟩ := exists_diagram_turned_of_legs D hΘ hinj hcube hdet
    (κ := fun c q => Θ (D.plaque c q)) (fun c => hΘ.comp (D.plaque_contDiff c))
    (fun c q hq x y hxy => by
      have hd := (D.plaque_contDiff c).differentiable (by simp) q
      rw [fderiv_comp_space (hΘ.differentiable (by simp) _) hd,
        fderiv_comp_space (hΘ.differentiable (by simp) _) hd] at hxy
      exact D.plaque_immersion c q hq
        (injective_of_det3_pos _ (hdet _ (D.plaque_mem_support c hq)) hxy))
    hup (fun c => IsSameCoupon.refl _) (exists_carriedLegs D hΘ hdet) hend hcover
  refine ⟨E, hE.trans (Prod.ext rfl ?_)⟩
  simp only [Diagram.figure, Figure.map, Diagram.couponFigure]
  rw [← range_comp]
  rfl

end FieldTheoryResults.Orbifold

end

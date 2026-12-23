/-
A graph of a filling with upright coupons read exactly as a figure of space.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Reading

/-!
# A graph with upright coupons read exactly

When each coupon of a graph of a filling has, in the embedding, a parametrisation that climbs,
the graph is drawn in space without being moved: it is itself the image of a diagram between the
assigned points of the two faces.

## Main results

* `FieldTheoryResults.Orbifold.exists_diagram_of_upright`: the diagram.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Gluing RibbonGraphB
  RibbonGraphB.Diagram Set Filter
open SkeinStructure.GraphBasis (innerFigure)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
  {β : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)}

/-- **The diagram of an upright graph.**  A graph inside the image of the embedding whose coupons
are images of upward immersed squares is the image of a diagram between the assigned points of
the faces, with these squares as coupons. -/
theorem exists_diagram_of_upright (hU : IsOpen U) (hUc : U ⊆ openCube)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β U) (hβi : InjOn β U)
    (hβo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation β p)
    {A' B' : Boundary C} (e : ↥S.marks → Bool × ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (he : ∀ i, (e i).2 ∈ (if (e i).1 then B' else A').pts)
    (hreach : ∀ i, ReachesMark β U (e i).1 (e i).2 i.1)
    (hcover : ∀ top, ∀ b ∈ (if top then B' else A').pts, ∃ i, e i = (top, b))
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W)
    (hT : ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, T.chart h x ∈ β '' U)
    (hup : ∀ w ∈ T.figure.2, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
      (∀ q ∈ unitSquare, f q ∈ U ∧ Function.Injective (fderiv ℝ f q) ∧
        0 < (fderiv ℝ f q (0, 1)).2.2) ∧ IsSameCoupon (fun q => β (f q)) w.1) :
    ∃ E : Diagram A' B', E.support ∩ openCube ⊆ U ∧
      T.figure = Figure.image (𝓡∂ (2 + 1)) β (innerFigure E.figure) := by
  by_cases h : T.nhd.Nonempty
  swap
  · obtain ⟨E, hEs, hfig⟩ := exists_diagram_of_isEmpty_nhd (β := β) e hcover T h
    exact ⟨E, by simp [hEs], hfig⟩
  obtain ⟨Θ, hΘ, hΘi, hin, hout, hdet, hend, hcov, hfig⟩ :=
    exists_spaceReading hU hUc hβ hβi hβo e he hreach hcover T h (hT h)
  set D := T.diagram
  -- each carried coupon has an upward parametrisation
  have hκ : ∀ c, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
      (∀ q ∈ unitSquare, f q ∈ U ∧ Function.Injective (fderiv ℝ f q) ∧
        0 < (fderiv ℝ f q (0, 1)).2.2) ∧
      IsSameCoupon (fun q => Θ (D.plaque c q)) (fun q => f q) := fun c => by
    obtain ⟨f, hf, hfq, hs⟩ := hup (fun q => β (Θ (D.plaque c q)), Arrow.mk (D.colouring.coupon c))
      (by
        rw [hfig]
        exact ⟨_, mem_image_of_mem _ (mem_range_self c), rfl, IsSameCoupon.refl _⟩)
    obtain ⟨σ, hσ, hb, hm⟩ := hs.symm
    exact ⟨f, hf, hfq, σ, fun q => hβi (hfq q q.2).1
      (hin _ (D.plaque_mem_support c (σ q).2) (D.plaque_mem_openCube c _ (σ q).2)) (hσ q), hb, hm⟩
  choose κ hκc hκq hsame using hκ
  obtain ⟨E, hE⟩ := exists_diagram_turned_squares (A' := A') (B' := B') D hΘ hΘi
    (fun q hq hc => hUc (hin q hq hc)) hdet hκc (fun c q hq => (hκq c q hq).2.1)
    (fun c q hq => (hκq c q hq).2.2) hsame hend hcov
  have hinner : (innerFigure E.figure).1 = ((innerFigure D.figure).map Θ).1 := by
    have hmap := innerFigure_map (F := D.figure) (Θ := Θ) fun z hz =>
      ⟨fun hc => by_contra fun hn => hout _ (D.fst_mem_support_of_mem_figure hz) hn hc,
        fun hc => hUc (hin _ (D.fst_mem_support_of_mem_figure hz) hc)⟩
    rw [← hmap, hE]
    rfl
  refine ⟨E, fun p hp => ?_, ?_⟩
  · rcases (E.mem_support_iff_figure).1 hp.1 with ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩
    · rw [hE] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      exact hin _ (D.fst_mem_support_of_mem_figure hz₀) (by_contra fun hn =>
        hout _ (D.fst_mem_support_of_mem_figure hz₀) hn hp.2)
    · rw [hE] at hw
      obtain ⟨c, rfl⟩ := hw
      exact (hκq c q q.2).1
  · rw [hfig]
    refine Prod.ext (congrArg (image _) hinner.symm) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hw, hs⟩
      refine ⟨(unitSquare.domRestrict (κ c), Arrow.mk (D.colouring.coupon c)), ?_, hw,
        ((hsame c).symm.comp_left β).trans hs⟩
      show _ ∈ E.figure.2
      rw [hE]
      exact mem_range_self c
    · rintro ⟨w₀, hw₀, hw, hs⟩
      rw [show (innerFigure E.figure).2 = E.figure.2 from rfl, hE] at hw₀
      obtain ⟨c, rfl⟩ := hw₀
      exact ⟨_, mem_image_of_mem _ (mem_range_self c), hw, ((hsame c).comp_left β).trans hs⟩

end FieldTheoryResults.Orbifold

end

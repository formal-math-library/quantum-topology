/-
Networks added to a graph along the dual of a triangulation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.ShowsLines
import Canon.Lemmas.DefectTQFT.Orbifold.Triangles

/-!
# Networks added to a graph along the dual of a triangulation

The networks on the discs of a foam can be added to any ribbon graph along the dual of a
triangulation.
-/

open scoped Manifold
open BordismB RibbonGraphB Set CategoryTheory MonoidalCategory DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace DefectTQFT.SphereDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

section AlongDual

variable {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {m : t.toTriangulation.Simplex 2 → D.LineLabel}
  {a : t.toTriangulation.Simplex 3 → Arrow C} {G₀ : DGGPR.CobordismGraph (S := R) (S' := R') W}
  {line : Fin G₀.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G₀.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **Any networks `N` on the discs can be added to any graph along the dual** of a triangulation,
in the part of space where it is drawn. -/
theorem exists_isRibbonisation_nhd_eq {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
    {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (γ e) (N e) 1) (hs : IsAlongDual t G₀ line point)
    (hm : ∀ ρ, G₀.diagram.colouring.ribbon ρ = (m (line ρ)).1)
    (ha : ∀ c, Arrow.mk (G₀.diagram.colouring.coupon c) = a (point c)) :
    ∃ G, G.nhd = G₀.nhd ∧ D.IsRibbonisation t m γ a G ∧
      ∃ f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2, (∀ e, e.1 ⊆ (f e).1) ∧
        ∀ F, ∃ β : ℝ × ℝ × ℝ → W.carrier, ManifoldFigure.part G.figure (β '' Icc 0 1) =
          Figure.image (𝓡∂ (2 + 1)) β (D.lineWithNetworks t f N (m F) F).figure := by
  choose f hf using exists_triangle t
  choose E hE using fun F => show ∃ E : RibbonDiagramB C _ _, D.lineWithNetworks t f N (m F) F =
    (RibbonDiagramB.id _).comp (E.comp (RibbonDiagramB.id _)) from ⟨_, rfl⟩
  obtain ⟨β, G, h0, h1, h2, h3, -⟩ := exists_showsIn_lines G₀ line hm E
  simp only [← hE] at h1
  exact ⟨G, h0, ⟨G₀, line, point, f, N, β, hs, hm, ha, fun e => ⟨hf e, hN e⟩, h1, h2, h3⟩, f, hf,
    fun F => ⟨β F, (h1 F).2.2.2⟩⟩

/-- The same without the part of space. -/
theorem exists_isRibbonisation_of_isNetwork {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
    {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (γ e) (N e) 1) (hs : IsAlongDual t G₀ line point)
    (hm : ∀ ρ, G₀.diagram.colouring.ribbon ρ = (m (line ρ)).1)
    (ha : ∀ c, Arrow.mk (G₀.diagram.colouring.coupon c) = a (point c)) :
    ∃ G, D.IsRibbonisation t m γ a G ∧
      ∃ f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2, (∀ e, e.1 ⊆ (f e).1) ∧
        ∀ F, ∃ β : ℝ × ℝ × ℝ → W.carrier, ManifoldFigure.part G.figure (β '' Icc 0 1) =
          Figure.image (𝓡∂ (2 + 1)) β (D.lineWithNetworks t f N (m F) F).figure :=
  (exists_isRibbonisation_nhd_eq D hN hs hm ha).imp fun _ h => h.2

/-- **Networks on the discs can be added to any graph along the dual** of a triangulation: for every
edge one that consists of a line with its point. -/
theorem exists_isRibbonisation_of_isAlongDual (γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A))
    (hs : IsAlongDual t G₀ line point)
    (hm : ∀ ρ, G₀.diagram.colouring.ribbon ρ = (m (line ρ)).1)
    (ha : ∀ c, Arrow.mk (G₀.diagram.colouring.coupon c) = a (point c)) :
    ∃ G, D.IsRibbonisation t m γ a G :=
  (exists_isRibbonisation_of_isNetwork D (N := fun e => RibbonDiagramB.coupon _ _ (γ e))
    (fun _ _ _ _ _ h _ _ => h) hs hm ha).imp fun _ h => h.1

end AlongDual

end DefectTQFT.SphereDual

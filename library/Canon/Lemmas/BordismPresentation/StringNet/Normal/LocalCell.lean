import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LocalityDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Recolour

/-!
# The normal form is local in the polygons

At small heights a parallelogram in an open polygon is inside the shrunk polygon and off all
other discs of the normal form, and there values are local.

## Main results

* `BordismPresentation.StringNets.eventually_isNormalAt_of_cell`: locality in a polygon.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}

/-- **Locality in a polygon**: graphs that agree outside a parallelogram of an open polygon and
have one value there have the same normal forms at small heights. -/
theorem eventually_isNormalAt_of_cell (hC : IsUnitCentral C)
    (G G' : ColouredGraph C σ (range Δ.point)ᶜ) {f : F} {A : ℂ →ᵃ[ℝ] ℂ}
    (hA : 0 < LinearMap.det A.linear) (hsub : A '' unitSquare ⊆ openUnitSquare)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData ((Δ.cell f ∘ A) '' unitSquare))
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hy : HasValue G.toGraphData (Δ.cell f ∘ A) unitSquare L y)
    (hy' : HasValue G'.toGraphData (Δ.cell f ∘ A) unitSquare L y) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, IsNormalAt k Δ o G.toGraphData η z →
      IsNormalAt k Δ o G'.toGraphData η z := by
  have hK : IsCompact (A '' unitSquare) :=
    isCompact_unitSquare.image A.continuous_of_finiteDimensional
  have hd : IsEmbeddedDisc σ univ (Δ.cell f ∘ A) :=
    ((isPlaneChart_cell Δ f).disc A hA hsub).mono (subset_univ _)
  have hclosed : IsClosed ((Δ.cell f ∘ A) '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  filter_upwards [eventually_inner Δ f hK hsub] with η ⟨hη, hin, hband, hface⟩ z hz
  rw [← image_comp] at hin
  simp only [← image_comp] at hband hface
  obtain ⟨T, B, c, φ, hb, hf, rfl⟩ := hz
  refine ⟨T, B, c, φ, fun d hd' => (hb d hd').imp fun L₁ x hx =>
    hasValue_of_agreeOutside hclosed ha hx isPiece_unitSquare (hband d), fun f' => ?_, rfl⟩
  refine (hf f').imp fun L₁ x hx => ?_
  rcases eq_or_ne f' f with rfl | hne
  · exact hasValue_of_agreeOutside_disc hC G G'
      ((isEmbeddedDisc_faceDisc Δ hη _).mono (subset_univ _)) hd
      (hin.trans (image_mono openUnitSquare_subset))
      ((image_mono openUnitSquare_subset).trans hin) ha hy hy' hx
  · exact hasValue_of_agreeOutside hclosed ha hx isPiece_unitSquare (hface f' hne)

end BordismPresentation.StringNets

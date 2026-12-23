/-
Flat discs from skyscraper trees on collared discs.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperInside

/-!
# Flat discs from skyscraper trees

Let discs in a 4-manifold be collared. For each let a skyscraper tree be given, and its lower
branch over the closed unit disc be placed in the interior, disjointly for different discs, so
that over the unit circle it continues the collar and meets the collars nowhere else. Then there
are disjoint flat discs which over the circles are the thickenings of the given discs, squeezed
in the fibres.

## Main results

* `DiscEmbedding.exists_flatDiscs_of_skyscraperTrees`: trees in the manifold give flat discs.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed disc. -/
private abbrev D₂ : Set P₂ := closedBall 0 1

/-- The circle. -/
private abbrev S₁ : Set P₂ := sphere 0 1

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : ι → P₂ → M} {F : ι → P₂ × P₂ → M} {δ : ℝ}

/-- **From skyscraper trees to flat discs.** -/
theorem exists_flatDiscs_of_skyscraperTrees [T2Space M]
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (h : IsCollared F δ)
    {T : ι → LevelTori ℂ (SolidTorus ℂ)}
    (hsub : ∀ i j, range ((T i).chart [] j) ⊆ {y | ‖(y.1 : ℂ)‖ < 1 / 2})
    (S : ∀ i, SkyscraperTree (T i)) {κ : ι → ℂ × ℂ → M}
    (hκc : ∀ i, ContinuousOn (κ i) ((S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1}))
    (hκi : ∀ i, InjOn (κ i) ((S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1}))
    (hκint : ∀ i, MapsTo (κ i) ((S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1}) ((𝓡∂ 4).interior M))
    (hκdisj : Pairwise fun i j => Disjoint (κ i '' ((S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1}))
      (κ j '' ((S j).lowerBranch ∩ {x | ‖x.1‖ ≤ 1})))
    (hκrim : ∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 3 / 8 →
      κ i (z, w) = shrunkDisc (F i) δ (z, (δ / 2 : ℝ) • w))
    (hκoff : ∀ i, ∀ x ∈ (S i).lowerBranch, ‖x.1‖ ≤ 1 → κ i x ∈ collarUnion F δ → ‖x.1‖ = 1) :
    ∃ e : ι → D₂ × P₂ → M, (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ i (s : S₁) (v : P₂), e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
        F i (s, (δ / 2 * (3 / 8)) • OpenPartialHomeomorph.univUnitBall v)) ∧
      ∀ i, range (e i) ⊆
        collarUnion F δ ∪ κ i '' ((S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1}) := by
  choose Φ hΦ using fun i => (S i).exists_designFilling_inside (hsub i)
  have hroot : ∀ i j, range ((T i).chart [] j) ⊆ torusInterior ℂ := fun i j y hy => by
    have h' : ‖(y.1 : ℂ)‖ < 1 / 2 := hsub i j hy
    show ‖(y.1 : ℂ)‖ < 1
    linarith
  have hsubset : ∀ i, (Φ i).inside ⊆ (S i).lowerBranch ∩ {x | ‖x.1‖ ≤ 1} := fun i x hx =>
    ⟨(hΦ i x hx).1, (hΦ i x hx).2.1⟩
  refine (exists_flatDiscs_of_fillings hF h Φ hroot (fun i => (hκc i).mono (hsubset i))
    (fun i => (hκi i).mono (hsubset i)) (fun i => (hκint i).mono_left (hsubset i))
    (fun i j hij => (hκdisj hij).mono (image_mono (hsubset i)) (image_mono (hsubset j)))
    (fun i x hx hxc => ?_) fun i x hx hc => ?_).imp fun e he => ⟨he.1, he.2.1, he.2.2.1,
      fun i => (he.2.2.2 i).trans (union_subset_union_right _ (image_mono (hsubset i)))⟩
  · exact hκrim i x.1 x.2 (le_antisymm (hΦ i x hx).2.1 hxc.1.1) hxc.2
  · obtain ⟨hA, h1, h2⟩ := hΦ i x hx
    have he := hκoff i x hA h1 hc
    exact mem_thinCollar_of_one_le he.ge (by linarith) (h2 he.ge)

end DiscEmbedding

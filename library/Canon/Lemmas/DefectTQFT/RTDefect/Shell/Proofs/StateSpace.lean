/-
The labels of a point are the state space of the sphere around it.
-/
import Canon.DefectTQFT.Bord.Points
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Proofs.Exists
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.CylinderImage

/-!
# The state space of a decorated sphere

A Reshetikhin–Turaev theory with defects assigns to a decorated sphere `S` the image of the map of
the ribbonised cylinder over it.  This is the space of labels of a point with the sphere `S` around
it.

## Main results

* `DefectTQFT.RTDefect.exists_drawing_and_bijOn`: the labels of a point are the state space.
-/

open ComplementaryLemmas.RTDefect CategoryTheory DGGPR DefectTQFT.StratifiedComplex FurtherTheory TensorCat

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- **The labels of a point are the state space of the sphere around it.**  Every decorated sphere
`S` has a drawing with an equator.  In every such drawing the cylinder over `S` has ribbonisations
`W`, and a Reshetikhin–Turaev theory `Z` assigns to `S` the image of `Z(W)`.  For every `Z` and `W`
each vector of this image is the state of exactly one label. -/
theorem exists_drawing_and_bijOn (S : PointSphere (RTDefect.higherData P E)) :
    (∃ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ),
      IsEquator d left right back ∧ Nonempty (S.1.complex.Iso d.sphere)) ∧
    ∀ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (h : IsEquator d left right back) (_ : S.1.complex.Iso d.sphere)
      [LeftRigidCategory (regionProduct E d.regions).carrier],
      (∃ W, IsPuncturedRibbonisation h (.refl _) W) ∧
      ∀ {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model) (W),
        IsPuncturedRibbonisation h (.refl _) W →
          Set.BijOn (fun x : PointLabel h => strandState Z M x.hom) Set.univ
            (LinearMap.range (Z.map W).hom) := by
  refine ⟨?_, fun d _ _ _ h _ _ => ⟨exists_isPuncturedRibbonisation_refl h, fun Z M W hW => ?_⟩⟩
  · obtain ⟨d, left, right, back, h, hd, -⟩ :=
      exists_hasLikeWalls (P := P) (E := E) ⟨_, rfl, S.2⟩
    exact ⟨d, left, right, back, h, class_mk_eq_mk_iff.1 hd.symm⟩
  · rw [← PointLabel.range_strandState Z M hW, ← Set.image_univ]
    refine Set.InjOn.bijOn_image fun ⟨x, _⟩ _ ⟨y, _⟩ _ hxy => ?_
    cases strandState_injective Z M hxy
    rfl

end DefectTQFT.RTDefect

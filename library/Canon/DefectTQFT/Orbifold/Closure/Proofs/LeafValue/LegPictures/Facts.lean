/-
What the picture of two layers uses of a separated position and its levels.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Sides
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayLines
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.LayerMembers

/-!
# The facts of a separated position

The picture of two layers is read from a separated upright position with a level of the band, a
frame of the plane, levels of times and a slower parameter of the legs towards the ends.  The
facts about these that the picture uses are collected in one property.

This file is a lemma library.

## Main definitions

* `FurtherProofs.Orbifold.LayerSeparation.LegFacts`: these facts.

## Main results

* `FurtherProofs.Orbifold.sheetTime_heightTime`: the time of a flat point.
* `FurtherProofs.Orbifold.LayerSeparation.legHeight_one_of_free`: a free end is at the end.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open Canon.HandlebodyProfile (edge)
open Canon.StandardSurface (sign)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀}

/-- A flat point of a height on a sheet is at the time of the height. -/
theorem sheetTime_heightTime (c : Bool) {T h : ℝ}
    (hT : T = 1 / 2 + sign c * √(edge - cl h) / (2 * √edge)) :
    sheetTime c T = heightTime cl h ∧ |T - 1 / 2| = heightTime cl h :=
  hT ▸ sheetTime_flat c h

/-- The direction of the strand along a leg of a layer. -/
theorem outgoing_layerTetrahedron (x : RegionIndex g) (c : Bool) (j : Fin 4) :
    (doubleCollar hδ hK).outgoing (layerTetrahedron hδ hK x c, j) =
      (layerPositive x c == DualModel.isUpper j) := by
  rw [TetraSystem.outgoing, positive_layerTetrahedron]

/-- The legs of a triangle to its sides are neither the old nor the fresh one. -/
theorem sideLeg_ne (x : RegionIndex g) (right : Bool) :
    sideLeg x right ≠ oldLeg x ∧ sideLeg x right ≠ freshLeg x ∧ oldLeg x ≠ freshLeg x := by
  simp only [oldLeg, freshLeg, sideLeg]
  cases regionAbove x <;> cases right <;> decide

namespace LayerSeparation

/-- **At a free face a leg is at one of the ends**, so above one half at the upper one. -/
theorem legHeight_one_of_free (S : LayerSeparation P d w₁ w₂ σ)
    {a : Fin (doubleCollar hδ hK).card × Fin 4} (ha : (doubleCollar hδ hK).mate a = none)
    (hlo : 1 / 2 ≤ S.legHeight a 1) : S.legHeight a 1 = 1 := by
  set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
  have hlev : S.move (P.legPlace a 1) =
      cylinderLevel (atomSurface g).surface (e (S.move (P.legPlace a 1))) :=
    e.injective (SurfacePattern.cylinderDiffeomorph_level (S := (atomSurface g).surface) _).symm
  have hm := S.legPlace_one_free ha
  rw [hlev] at hm
  rcases (cylinderLevel_mem_boundary_iff _ _).1 hm with h | h
  · exact absurd (hlo.trans_eq h) (by norm_num)
  · exact h

/-- **The facts of the legs of a separated position** in the ray frame of `R` at the level `cl`:
for the width `w` about the places, the levels of times `lev < p < q < fin`, the excess `η'` and
the slower parameter `φ` towards the ends. -/
structure LegFacts (S : LayerSeparation P d w₁ w₂ σ) (R : ℝ → ℝ × ℝ → ℝ × ℝ)
    (hc : IsBandLevel g μ cl) (w lev p q η' fin : ℝ) (φ : ℝ → ℝ) : Prop where
  planePath : IsPlanePath fanDomain R
  lev_gt : heightTime cl (1 / 2) < lev
  lev_lt : lev < p
  p_lt : p < q
  q_lt : q < fin
  fin_lt : fin < 1 / 2
  excess : 0 < η' ∧ η' ≤ cl (1 / 2) ∧ η' ≤ edge * (1 - 4 * p ^ 2)
  room : 0 < w ∧ w < rayGap g
  slow : ContDiff ℝ ∞ φ ∧ (∀ t ≤ (24 / 25 : ℝ), φ t = t) ∧ (∀ t, φ t ≤ t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧ φ 1 < 1
  time : ∀ c,
    let τ := layerTime (S.height (5 / 6 - d)) cl c
    (∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), ContDiffAt ℝ ∞ τ W ∧ outward c * deriv τ W < 0) ∧
      p < sheetTime c (τ (1 / 24)) ∧ sheetTime c (τ (-(1 / 24))) < q
  coupon : ∀ x c, ∀ a ∈ unitSquare,
    let Φ := fun p => screenPoint x (layerTime (S.height (5 / 6 - d)) cl c)
      (layerScreen (regionAbove x) (P.twist x p))
    let F := fun p => frameRead N (R 1) hc
      (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)))
    (∀ᶠ u in 𝓝 (DualModel.square a), F u = Φ u) ∧
      sheetTime c (Φ (DualModel.square a)).2.2 ∈ Ioo p q
  turned : ∀ x c j, ∀ t ∈ Ico (0 : ℝ) 1, j = oldLeg x ∨ t ≤ 19 / 20 →
    let Φ := fun p => screenPoint x (layerTime (S.height (5 / 6 - d)) cl c)
      (layerScreen (regionAbove x) (P.twist x p))
    let F := fun p => frameRead N (R 1) hc
      (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)))
    (∀ᶠ u in 𝓝 (DualModel.leg j t), F u = Φ u) ∧
      S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) =ᶠ[𝓝 t]
        fun s => Φ (DualModel.leg j s)
  screen : ∀ x c j, ∀ t ∈ Icc (0 : ℝ) 1, j = oldLeg x ∨ t ≤ 19 / 20 →
    let y := S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) t
    1 / 2 < S.legHeight (layerTetrahedron hδ hK x c, j) t ∧ sheetTime c y.2.2 ∈ Ioo p q ∧
      layerSide (layerOf x) * (1 / 2 - y.1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      ((j = oldLeg x ∨ j = freshLeg x) → |y.2.1 - rayPlace (.inl x)| < w)
  old_falls : ∀ x c, ∀ t ∈ Icc (19 / 20 : ℝ) 1, outward c *
    (deriv (S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x)) t).2.2 < 0
  side : ∀ x c right, ∀ t ∈ Icc (19 / 20 : ℝ) 1,
    let a := (layerTetrahedron hδ hK x c, sideLeg x right)
    let γ := S.legView (R 1) hc a
    let o := outward (right == x.isLeft)
    (1 / 2 < S.legHeight a t ∧ S.legHeight a t < 1) ∧
    layerSide (layerOf x) * (1 / 2 - (γ t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
    (∀ b, (doubleCollar hδ hK).mate a = some b →
      IsToViewer (deriv γ t) (S.sewFraming (R 1) hc a b t)) ∧
    2 * w < o * ((γ t).2.1 - rayPlace (.inl x)) ∧
    (∀ x', layerOf x' = layerOf x → x' ≠ x → 2 * w < |(γ t).2.1 - rayPlace (.inl x')| ∧
      ((γ t).2.1 < rayPlace (.inl x') ↔ rayPlace (.inl x) < rayPlace (.inl x'))) ∧
    ((regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome →
      0 < o * (deriv γ t).2.1 ∧ sheetTime c (γ t).2.2 ∈ Ioo p q) ∧
    (regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
      outward c * (deriv γ t).2.2 < 0 ∧
      (∀ s : RegionStrand g, |rayPlace s - 1 / 2| + rayGap g + straightScale (g + 2) / 15 <
        o * ((γ t).2.1 - 1 / 2)) ∧
      sheetTime c (γ t).2.2 ∈ Ico 0 q ∧ (γ 1).2.2 = 1 / 2 ∧
      HasExcess (R 1) g N (γ t) (· < η' / 2))
  stem : ∀ x c b, (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, oldLeg x) = some b →
    let a := (layerTetrahedron hδ hK x c, oldLeg x)
    let γ := S.legView (R 1) hc a
    ∃ u₁ ∈ Ioc (1 : ℝ) (11 / 10), (∀ u ∈ Icc u₁ 2, S.legHeight a u < 1 / 2) ∧
      ∀ u ∈ Icc 1 u₁,
        S.legHeight a u < 1 ∧
        (γ u).2.2 = 1 / 2 + sign c * √(edge - cl (S.legHeight a u)) / (2 * √edge) ∧
        outward c * (deriv γ u).2.2 < 0 ∧
        HasExcess (R 1) g N (γ u) (· = cl (S.legHeight a u)) ∧
        |(γ u).2.1 - (γ 1).2.1| < w ∧
        layerSide (layerOf x) * (1 / 2 - (γ u).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
        IsToViewer (deriv γ u) (S.sewFraming (R 1) hc a b u)
  old_place : ∀ x c, (S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x) 1).2.1 =
    rayPlace (.inl x)
  fresh : ∀ x c, ∀ t ∈ Ico (19 / 20 : ℝ) 1,
    let a := (layerTetrahedron hδ hK x c, freshLeg x)
    let γ := S.legView (R 1) hc a
    1 / 2 < S.legHeight a t ∧ S.legHeight a t < 1 ∧ p < sheetTime c (γ t).2.2 ∧
      (γ t).2.1 = rayPlace (.inl x) ∧ 0 < outward c * (deriv γ t).2.2 ∧
      layerSide (layerOf x) * (1 / 2 - (γ t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      IsToViewer (deriv γ t)
        (fderiv ℝ (fun u => frameRead N (R 1) hc
            (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) u))))
          (DualModel.leg (freshLeg x) t) (DualModel.legFraming (freshLeg x) t))
  fresh_end : ∀ x c,
    let a := (layerTetrahedron hδ hK x c, freshLeg x)
    Tendsto (fun t => (S.legView (R 1) hc a t).2.2) (𝓝[<] 1)
        (𝓝 (1 / 2 + outward c * (1 / 2))) ∧
      ∃ t₁ t₂ : ℝ, 24 / 25 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < φ 1 ∧
        sheetTime c (S.legView (R 1) hc a t₂).2.2 = fin ∧
        ∀ t ∈ Ioo t₁ 1,
          let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
          ((S.legView id hc a t).1, (S.legView id hc a t).2.1) = q ∧
          ∃ k > (0 : ℝ), ∃ m : ℝ,
            fderiv ℝ (fun u => frameRead N id hc
                (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) u))))
              (DualModel.leg (freshLeg x) t) (DualModel.legFraming (freshLeg x) t) -
              m • deriv (S.legView id hc a) t =
            k • (1, frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)), 0)

end LayerSeparation

end FurtherProofs.Orbifold

end

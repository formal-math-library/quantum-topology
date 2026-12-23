/-
The straightening of a corner on products with a manifold.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.PlaneProduct
import Canon.Lemmas.BordismPresentation.Signature.AngleMap

/-!
# The straightening of a corner in products

A point `(h, (a, y))` of `[0, ∞) × (ℝ × Y)` goes to the point `(σ, (τ, y))` of
`[0, ∞) × ([0, ∞) × Y)` with `(σ, τ) = cornerMap (a, h)`.  This is a homeomorphism, and a
diffeomorphism away from the crease `h = a = 0`.

## Main definitions

* `BordismPresentation.Signature.cornerHomeomorph Y`: the homeomorphism.

## Main results

* `cornerHomeomorph_of_le`, `cornerHomeomorph_of_le_neg`: its values in the two cones.
* `isLocalDiffeomorphAt_cornerHomeomorph`: it is a local diffeomorphism away from the crease.
-/

open Set Filter Topology
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable (Y : Type) [TopologicalSpace Y]

/-- The homeomorphism `(h, (a, y)) ↦ (σ, (τ, y))` with `(σ, τ) = cornerMap (a, h)`. -/
def cornerHomeomorph : EuclideanHalfSpace 1 × (ℝ × Y) ≃ₜ
    EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × Y) where
  toFun p := (halfLineMk (cornerMap (p.2.1, halfLineCoord p.1)).1,
    (halfLineMk (cornerMap (p.2.1, halfLineCoord p.1)).2, p.2.2))
  invFun q := (halfLineMk (cornerUnfold (halfLineCoord q.1, halfLineCoord q.2.1)).2,
    ((cornerUnfold (halfLineCoord q.1, halfLineCoord q.2.1)).1, q.2.2))
  left_inv p := by
    have h := cornerMap_nonneg (z := (p.2.1, halfLineCoord p.1))
      (Manifold.halfLineCoord_nonneg p.1)
    simp only [Manifold.halfLineCoord_mk_of_nonneg h.1, Manifold.halfLineCoord_mk_of_nonneg h.2,
      Prod.mk.eta]
    rw [cornerUnfold_cornerMap (Manifold.halfLineCoord_nonneg p.1), Manifold.halfLineMk_coord]
  right_inv q := by
    have h := cornerUnfold_snd_nonneg (w := (halfLineCoord q.1, halfLineCoord q.2.1))
      (Manifold.halfLineCoord_nonneg q.1) (Manifold.halfLineCoord_nonneg q.2.1)
    simp only [Manifold.halfLineCoord_mk_of_nonneg h, Prod.mk.eta]
    rw [cornerMap_cornerUnfold (Manifold.halfLineCoord_nonneg q.1)
      (Manifold.halfLineCoord_nonneg q.2.1), Manifold.halfLineMk_coord, Manifold.halfLineMk_coord]
  continuous_toFun := by
    have h : Continuous fun p : EuclideanHalfSpace 1 × (ℝ × Y) =>
        cornerMap (p.2.1, halfLineCoord p.1) :=
      continuousOn_cornerMap.comp_continuous ((continuous_fst.comp continuous_snd).prodMk
        (Manifold.continuous_halfLineCoord.comp continuous_fst))
        fun p => Manifold.halfLineCoord_nonneg p.1
    exact (Manifold.continuous_halfLineMk.comp h.fst).prodMk
      ((Manifold.continuous_halfLineMk.comp h.snd).prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun := by
    have h : Continuous fun q : EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × Y) =>
        cornerUnfold (halfLineCoord q.1, halfLineCoord q.2.1) :=
      continuousOn_cornerUnfold.comp_continuous
        ((Manifold.continuous_halfLineCoord.comp continuous_fst).prodMk
          (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd)))
        fun q => ⟨Manifold.halfLineCoord_nonneg q.1, Manifold.halfLineCoord_nonneg q.2.1⟩
    exact (Manifold.continuous_halfLineMk.comp h.snd).prodMk
      (h.fst.prodMk (continuous_snd.comp continuous_snd))

variable {Y}

theorem cornerHomeomorph_apply (h : EuclideanHalfSpace 1) (a : ℝ) (y : Y) :
    cornerHomeomorph Y (h, (a, y)) = (halfLineMk (cornerMap (a, halfLineCoord h)).1,
      (halfLineMk (cornerMap (a, halfLineCoord h)).2, y)) :=
  rfl

/-- In the cone around the positive axis the two coordinates are `a` and `h`. -/
theorem cornerHomeomorph_of_le {h : EuclideanHalfSpace 1} {a : ℝ}
    (ha : 4 * halfLineCoord h ≤ a) (y : Y) :
    cornerHomeomorph Y (h, (a, y)) = (halfLineMk a, (h, y)) := by
  rw [cornerHomeomorph_apply, cornerMap_of_le
    (by simpa [abs_of_nonneg (Manifold.halfLineCoord_nonneg h)] using ha)]
  simp [Manifold.halfLineMk_coord]

/-- In the cone around the negative axis the two coordinates are `h` and `-a`. -/
theorem cornerHomeomorph_of_le_neg {h : EuclideanHalfSpace 1} {a : ℝ}
    (ha : a ≤ -(4 * halfLineCoord h)) (y : Y) :
    cornerHomeomorph Y (h, (a, y)) = (h, (halfLineMk (-a), y)) := by
  rw [cornerHomeomorph_apply, cornerMap_of_le_neg
    (by simpa [abs_of_nonneg (Manifold.halfLineCoord_nonneg h)] using ha)]
  simp [Manifold.halfLineMk_coord]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H Y]

/-- Away from the crease the straightening of a corner is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cornerHomeomorph {p : EuclideanHalfSpace 1 × (ℝ × Y)}
    (hp : ¬(halfLineCoord p.1 = 0 ∧ p.2.1 = 0)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod J)) ((𝓡∂ 1).prod ((𝓡∂ 1).prod J)) ∞
      (cornerHomeomorph Y) p := by
  have hne : ((p.2.1, halfLineCoord p.1) : ℝ × ℝ) ≠ 0 := fun h =>
    hp ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
  refine Manifold.isRealCoord_halfLine.isLocalDiffeomorphAt_plane (I := J) (N := Y)
    Manifold.isRealCoord_real Manifold.isRealCoord_halfLine Manifold.isRealCoord_halfLine
    (isOpen_cornerMapDomain.preimage continuous_swap) isOpen_cornerUnfoldDomain
    (φ := cornerMap ∘ Prod.swap) (ψ := Prod.swap ∘ cornerUnfold)
    (contDiffOn_cornerMap.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun z hz => hz)
    ((contDiff_snd.prodMk contDiff_fst).comp_contDiffOn contDiffOn_cornerUnfold)
    ?_ ?_ ?_ ?_ (p := p) (mem_cornerMapDomain (Manifold.halfLineCoord_nonneg p.1) hne)
  · rintro ⟨h, a⟩ hz ⟨hh, -⟩
    have hnn := cornerMap_nonneg (z := (a, h)) hh
    refine ⟨mem_cornerUnfoldDomain hnn.1 hnn.2 (cornerMap_ne_zero fun h0 => ?_), hnn⟩
    have h1 : ((a, h) : ℝ × ℝ) ∈ cornerMapDomain := hz
    rw [show ((a, h) : ℝ × ℝ) = 0 from h0] at h1
    simp [cornerMapDomain] at h1
  · intro w hw hwJ
    have hnn := cornerUnfold_snd_nonneg hwJ.1 hwJ.2
    refine ⟨mem_cornerMapDomain hnn (cornerUnfold_ne_zero fun h0 => ?_), hnn, mem_univ _⟩
    rw [h0] at hw
    simp [cornerUnfoldDomain] at hw
  · intro z _ hzJ
    simp [cornerUnfold_cornerMap (z := z.swap) hzJ.1]
  · intro w _ hwJ
    simp [cornerMap_cornerUnfold hwJ.1 hwJ.2]

end BordismPresentation.Signature

end

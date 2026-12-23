/-
Displacements of the square.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Moves of the square

A move of the square fixes every point outside the open square and is on the square a selection
among affine maps of positive determinant.  A piecewise-linear displacement which vanishes on the
rim and contracts by a half gives such a move, and so does its inverse.

## Main definitions

* `BordismPresentation.StringNets.IsSquareMove g`: a move of the square.

## Main results

* `BordismPresentation.StringNets.exists_squareMove`: the move of a displacement.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open BordismPresentation.StringNet
open scoped Manifold

/-- The map `g` is a move of the square: it fixes the points outside the open square and near every
point of the square it is, on the square, a selection among affine maps of positive determinant. -/
def IsSquareMove (g : ℂ → ℂ) : Prop :=
  (∀ z ∉ openUnitSquare, g z = z) ∧ ∀ z ∈ unitSquare, ∃ r > (0 : ℝ), ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ),
    (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ w ∈ unitSquare ∩ Metric.ball z r, ∃ a ∈ A, g w = a w

/-- A move which is injective keeps the square and the open square. -/
theorem IsSquareMove.mapsTo {g : ℂ → ℂ} (hg : IsSquareMove g) (hinj : Function.Injective g) :
    MapsTo g openUnitSquare openUnitSquare ∧ MapsTo g unitSquare unitSquare := by
  have h : MapsTo g openUnitSquare openUnitSquare := fun z hz => by
    by_contra hn
    exact hn (by rwa [hinj (hg.1 _ hn)])
  refine ⟨h, fun z hz => ?_⟩
  by_cases ho : z ∈ openUnitSquare
  · exact interior_subset (interior_unitSquare.symm ▸ h ho)
  · rwa [hg.1 z ho]

/-- **The move of a displacement**: a piecewise-linear displacement of the square which vanishes
on the rim and contracts by a half is a homeomorphism which, like its inverse, is a move. -/
theorem exists_squareMove {d : ℂ → ℂ} (hPL : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict d))
    (h0 : ∀ z ∈ frontier unitSquare, d z = 0)
    (hlip : ∀ x ∈ unitSquare, ∀ y ∈ unitSquare, ‖d x - d y‖ ≤ 1 / 2 * ‖x - y‖) :
    ∃ g : ℂ ≃ₜ ℂ, IsSquareMove g ∧ IsSquareMove g.symm ∧ ∀ z ∈ unitSquare, g z = z + d z := by
  classical
  have hfr : ∀ {z}, z ∈ unitSquare → z ∉ openUnitSquare → d z = 0 := fun hz hn =>
    h0 _ ⟨subset_closure hz, fun h => hn (interior_unitSquare ▸ h)⟩
  let D : ℂ → ℂ := fun z => if z ∈ unitSquare then d z else 0
  have hcross : ∀ x ∈ unitSquare, ∀ y ∉ unitSquare, ‖D x - D y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x hx y hy
    obtain ⟨z, hzs, hz⟩ : (segment ℝ x y ∩ frontier unitSquare).Nonempty := by
      by_contra hne
      have hc : IsClosed unitSquare := isCompact_unitSquare.isClosed
      obtain ⟨z, -, hzi, hzn⟩ := (convex_segment x y).isPreconnected _ _
        isOpen_interior hc.isOpen_compl
        (fun z hz => by
          by_cases h : z ∈ unitSquare
          · by_contra hn
            exact hne ⟨z, hz, subset_closure h, fun h' => hn (Or.inl h')⟩
          · exact Or.inr h)
        ⟨x, left_mem_segment ℝ x y, by
          by_contra h
          exact hne ⟨x, left_mem_segment ℝ x y, subset_closure hx, h⟩⟩
        ⟨y, right_mem_segment ℝ x y, hy⟩
      exact hzn (interior_subset hzi)
    have hz' := isCompact_unitSquare.isClosed.frontier_subset hz
    have h1 : ‖x - z‖ ≤ ‖x - y‖ := by
      have := dist_add_dist_of_mem_segment hzs
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at this
      linarith [norm_nonneg (z - y)]
    simp only [D, if_pos hx, if_neg hy, sub_zero]
    calc ‖d x‖ = ‖d x - d z‖ := by rw [h0 z hz, sub_zero]
      _ ≤ 1 / 2 * ‖x - z‖ := hlip x hx z hz'
      _ ≤ 1 / 2 * ‖x - y‖ := by linarith
  have hD : ∀ x y, ‖D x - D y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y
    by_cases hx : x ∈ unitSquare <;> by_cases hy : y ∈ unitSquare
    · simpa [D, hx, hy] using hlip x hx y hy
    · exact hcross x hx y hy
    · rw [norm_sub_rev, norm_sub_rev x]; exact hcross y hy x hx
    · simp [D, hx, hy]
  have happrox : ApproximatesLinearOn (fun z => z + D z)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (1 / 2) := fun x _ y _ => by
    simpa [show x + D x - (y + D y) - (x - y) = D x - D y by ring] using hD x y
  let g := happrox.toHomeomorph (fun z => z + D z) (Or.inr (by norm_num))
  have hg : ∀ z, g z = z + D z := fun z => rfl
  have hout : ∀ z ∉ openUnitSquare, g z = z := by
    intro z hz
    rw [hg]
    by_cases h : z ∈ unitSquare
    · simp [D, h, hfr h hz]
    · simp [D, h]
  have hgd : ∀ z ∈ unitSquare, g z = z + d z := fun z hz => by simp [hg, D, hz]
  have hmove : IsSquareMove g := by
    refine ⟨hout, fun z hz => ?_⟩
    obtain ⟨u, hu, A₀, hA₀⟩ := hPL.2 (OpenPartialHomeomorph.refl ℂ)
      (StructureGroupoid.subset_maximalAtlas _ (by simp)) ⟨z, hz⟩ (mem_univ _)
    obtain ⟨v, hv, hvu⟩ := (mem_nhds_subtype _ _ _).1 hu
    obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 hv
    let A := A₀.image fun a => AffineMap.id ℝ ℂ + a
    have hsel : ∀ w ∈ unitSquare ∩ Metric.ball z r, ∃ a ∈ A, g w = a w := fun w hw => by
      obtain ⟨a, ha, e⟩ := hA₀ ⟨w, hw.1⟩ (hvu (hrv hw.2))
      refine ⟨AffineMap.id ℝ ℂ + a, Finset.mem_image_of_mem _ ha, ?_⟩
      rw [hgd w hw.1]
      simpa [Set.domRestrict] using e
    refine ⟨r, hr, A.filter fun a => 0 < LinearMap.det a.linear,
      fun a ha => (Finset.mem_filter.1 ha).2, fun w hw => ?_⟩
    obtain ⟨a, ha, e, V, hV, hVo, hVne, hVeq⟩ := exists_eq_of_selection A isPiece_unitSquare.convex
      ⟨⟨1 / 2, 1 / 2⟩, interior_unitSquare.symm ▸ ⟨⟨by norm_num, by norm_num⟩, by norm_num,
        by norm_num⟩⟩ Metric.isOpen_ball g.continuous.continuousOn hsel hw
    refine ⟨a, Finset.mem_filter.2 ⟨ha, ?_⟩, e⟩
    refine det_id_add_pos (c := 1 / 2) (by norm_num) (linear_sub_le hVo hVne fun x hx y hy => ?_)
    rw [← hVeq x hx, ← hVeq y hy, hg, hg]
    simpa using hD x y
  refine ⟨g, hmove, ⟨fun z hz => ?_, fun z hz => ?_⟩, hgd⟩
  · exact (g.symm_apply_eq).2 (hout z hz).symm
  · have hback : ∀ w ∈ unitSquare, g.symm w ∈ unitSquare := fun w hw => by
      by_contra hn
      have := hout _ fun h => hn (interior_subset (interior_unitSquare.symm ▸ h))
      rw [g.apply_symm_apply] at this
      exact hn (this ▸ hw)
    obtain ⟨r, hr, A, hdet, hA⟩ := hmove.2 _ (hback z hz)
    choose! b hb using fun a (ha : a ∈ A) => exists_affine_inverse (hdet a ha)
    obtain ⟨r', hr', hball⟩ := Metric.continuousAt_iff.1 (g.symm.continuous.continuousAt (x := z))
      r hr
    refine ⟨r', hr', A.image b, fun c hc => ?_, fun w hw => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      exact (hb a ha).2
    · obtain ⟨a, ha, e⟩ := hA _ ⟨hback w hw.1, hball hw.2⟩
      rw [g.apply_symm_apply] at e
      refine ⟨b a, Finset.mem_image_of_mem b ha, ?_⟩
      conv_rhs => rw [e]
      exact ((hb a ha).1 _).symm

end BordismPresentation.StringNets

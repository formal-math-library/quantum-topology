/-
A knot with a positive lens space surgery is fibred, of genus below half the slope.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceModTwo
import Canon.KnotFloer.Proofs.Fibred.SheetGenus
import Canon.Lemmas.Knot.Fibred
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.FibredDegree
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.GenusBound
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.Width
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.SpinSign
import Canon.Surgery.UnknotCharacterisation.Proofs.Endgame

/-!
# Knots with lens space surgeries are fibred

The hat groups modulo two of a knot with an L-space surgery have rank at most one in each
Alexander grading and the Euler characteristic of the Alexander polynomial, so the genus is the
degree of the polynomial and the top group has rank one.  So a least Seifert surface is a fibre,
and for a lens space surgery of slope `p ≥ 2` the genus has `2 g + 2 ≤ p`: the input of the narrow
frame.

## Main results

* `FarFloer.LensSpace.exists_fibreSurface_of_lensSpace_surgery`: the input of the narrow frame
-/

open Metric Module
open scoped Manifold ContDiff DirectSum LaurentPolynomial

noncomputable section

namespace FarFloer.LensSpace

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

variable {T : Knot.Tube K} {p : ℕ} {q : ℤ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}

/-- **Lens space surgery knots are fibred**: a least Seifert surface is a fibre, and `2 g + 2 ≤ p`
for the genus `g` and the slope `p ≥ 2`.

Route: rank at most one modulo two from the staircase; detection of the genus and of fibre
surfaces from rank one at the top; the bound is Greene's changemaker. -/
theorem exists_fibreSurface_of_lensSpace_surgery (hT : T.IsZeroFramed) (hp : 2 ≤ p)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    (hL : Manifold3.IsOrientedLensSpace p q oL) (h : M ≃ₜ L)
    (hh : oM.HomeomorphPreserves oL h) :
    2 * Knot.genus K + 2 ≤ p ∧ ∃ F, Knot.IsSeifertSurface K F ∧
      Surface.IsOfType F (Knot.genus K) 1 0 ∧ Knot.IsFibreSurface K F ∧ Knot.IsFibred K := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  obtain ⟨g, hgp, hgg⟩ := exists_degree_bound_of_lensSpace_surgery hT hp hM hL h hh hΔ
  -- the surgery is an L-space, so the groups have rank at most one
  obtain ⟨-, π, hπ, -⟩ := id hL
  obtain ⟨e, -⟩ := hπ.exists_homeomorph_lensSpace
  have := hπ.compactSpace
  have := hπ.connectedSpace
  have := hπ.t2Space (by omega)
  have := h.symm.compactSpace
  have := h.symm.t2Space
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  have hc : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x =>
    funext fun i => by fin_cases i; rfl
  rw [hc, hc] at hM
  obtain ⟨_, _, C, hC, -⟩ := exists_staircase_of_isLSpace hT (by omega) hM
    (Knot.isLSpace_lensSpace_of_homeomorph (by omega) (hπ.isCoprime (by omega))
      (e.trans h.symm))
  obtain ⟨⟨n, G, hG⟩, hrank⟩ := hC.finrank_gridHomology_le_one
  have hn : 0 < n := by
    obtain ⟨c⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card G.Component by
      rw [hG.card_eq]; exact one_pos)
    exact (Quotient.out c).pos
  set i : Fin n := ⟨0, hn⟩
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hdetect := FibredDetection.nontrivial_gridHomology_genus K n G hG i
  have hle : (Knot.genus K : ℤ) ≤ g := by
    by_contra hlt
    have := Knot.subsingleton_hatGridHomology_of_finrank_le_one hG i (Knot.genus K : ℤ)
      (hrank n G hG i _).2 hΔ (by
        by_contra hne
        exact hlt (hgg.2 hne))
    exact not_subsingleton_iff_nontrivial.2 hdetect this
  have hge : (g : ℤ) ≤ Knot.genus K := by
    by_contra hlt
    refine hgg.1 (FibredDetection.coeff_eq_zero_of_subsingleton (S := fun _ => 1) hG i hΔ (ZMod 2)
      (Or.inl (by decide)) fun d => ?_)
    have := subsingleton_gridHomology_zmod_of_genus_lt (m := 2) hG S i (s := (g : ℤ)) (by omega) d
    rwa [G.gridHomology_eq_of_two_eq_zero h2 (fun _ => 1) S.sign]
  refine ⟨by omega, ?_⟩
  have hone : finrank (ZMod 2)
      (⨁ d : ℤ, G.gridHomology (ZMod 2) S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) = 1 := by
    have hr := hrank n G hG i (Knot.genus K : ℤ)
    have := hr.1
    have hpos := Module.finrank_pos_iff (R := ZMod 2)
      (M := ⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => ((Knot.genus K : ℤ) : ℚ))
    have h1 : finrank (ZMod 2) (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d
        fun _ => ((Knot.genus K : ℤ) : ℚ)) = 1 :=
      le_antisymm hr.2 (hpos.2 hdetect)
    have he : (fun d : ℤ => G.gridHomology (ZMod 2) S.sign {i} d
          fun _ => ((Knot.genus K : ℕ) : ℚ)) = fun d : ℤ => G.gridHomology (ZMod 2) (fun _ => 1)
            {i} d fun _ => ((Knot.genus K : ℤ) : ℚ) := funext fun d =>
      (G.gridHomology_eq_of_two_eq_zero h2 S.sign (fun _ => 1) {i} d _).trans
        (by simp only [Int.cast_natCast])
    rw [← h1]
    exact congrArg (fun A : ℤ → ModuleCat (ZMod 2) => finrank (ZMod 2) (⨁ d : ℤ, A d)) he
  obtain ⟨F₀, hF₀⟩ := Knot.exists_isSeifertSurface_sphere K
  obtain ⟨F, hF, hg⟩ := Knot.exists_isSeifertSurface_genus hF₀
  have hfib := FibredDetection.isFibreSurface_of_finrank_top_eq_one G hG S i hone hF hg
  exact ⟨F, hF, hg, hfib, hfib.isFibred⟩

end FarFloer.LensSpace

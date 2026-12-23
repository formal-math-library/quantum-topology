/-
The top knot Floer group of a fibred knot of genus one, from diagrams with one top state.
-/
import Canon.KnotFloer.Proofs.GenusOne.TopStates
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Classification
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.FibreLongitude
import Canon.Lemmas.KnotFloer.GenusOneTop.SingleState
import Canon.Lemmas.TwistedAlexander.Detection.KnotFibre
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Fibred knots of genus one

A fibre surface of a fibred knot has the genus of the knot, so a fibred knot of genus one is a
trefoil or the figure-eight knot, each of which has a diagram with one top state.

## Main results

* `KnotFloer.GenusOne.isOfType_genus_of_isFibreSurface`: a fibre surface has the genus of the knot;
* `KnotFloer.GenusOne.top_addEquiv_int_of_isFibred`: the top group is infinite cyclic.
-/

open scoped DirectSum Manifold
open Metric

namespace KnotFloer.GenusOne

/-- The abelianisation of the commutator subgroup of a fibred knot's group is free of rank twice
the genus of the knot and also of any fibre, so the two genera agree. -/
theorem isOfType_genus_of_isFibreSurface
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : Knot.IsFibreSurface K F) :
    Surface.IsOfType F (Knot.genus K) 1 0 := by
  obtain ⟨g, hg⟩ := hF.isSeifertSurface.exists_isOfType
  obtain ⟨x, μ, ℓ, ι, -, hι, hrange, -⟩ :=
    Knot.GenusOneFibred.exists_isPeripheralPair_surfaceRelator hF hg
  obtain ⟨S, _, s, hS, ⟨e⟩⟩ := hF.isFibred.exists_isOfType_mulEquiv_commutator x
  obtain ⟨r, ⟨a⟩, hr, -⟩ := hS.exists_addEquiv_abelianization s
  have hrank := ((FreeAbelianGroup.equivFinsupp (Fin g ⊕ Fin g)).symm.trans
    ((MulEquiv.toAdditive (((MonoidHom.ofInjective hι).trans
      (MulEquiv.subgroupCongr hrange)).trans e.symm).abelianizationCongr).trans a :
        FreeAbelianGroup (Fin g ⊕ Fin g) ≃+ (Fin r → ℤ))).toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_finsupp, Module.finrank_self, mul_one, Fintype.card_sum,
    Fintype.card_fin, Module.finrank_pi] at hrank
  have := hr one_pos
  rwa [show Knot.genus K = g by omega]

/-- **The top group of a fibred knot of genus one** is infinite cyclic, on every diagram. -/
theorem top_addEquiv_int_of_isFibred
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFibred K) (hg : Knot.genus K = 1)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    Nonempty ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (1 : ℚ)) ≃+ ℤ) := by
  obtain ⟨F, hF⟩ := Knot.isFibred_iff_exists_isFibreSurface.1 hK
  rcases Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight hF
      (hg ▸ isOfType_genus_of_isFibreSurface hF) with h | h | h
  · obtain ⟨D, x₀, ⟨m, L, hL, hiso⟩, hd, hA₀, hA, h0⟩ := rightTrefoil_topState
    exact Grid.Diagram.nonempty_directSum_one_addEquiv_int_of_single
      ⟨m, L, hL, hiso.trans h.symm⟩ hd hA₀ hA h0 G hG S i
  · obtain ⟨D, x₀, ⟨m, L, hL, hiso⟩, hd, hA₀, hA, h0⟩ := leftTrefoil_topState
    exact Grid.Diagram.nonempty_directSum_one_addEquiv_int_of_single
      ⟨m, L, hL, hiso.trans h.symm⟩ hd hA₀ hA h0 G hG S i
  · obtain ⟨D, x₀, ⟨m, L, hL, hiso⟩, hd, hA₀, hA, h0⟩ := figureEight_topState
    exact Grid.Diagram.nonempty_directSum_one_addEquiv_int_of_single
      ⟨m, L, hL, hiso.trans h.symm⟩ hd hA₀ hA h0 G hG S i

end KnotFloer.GenusOne

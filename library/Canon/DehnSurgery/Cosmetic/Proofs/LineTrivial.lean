/-
A knot complex whose hooks are lines and whose second moment vanishes belongs to the unknot.
-/
import Canon.Lemmas.KnotFloer.HatCone.HookRank
import Canon.Lemmas.KnotFloer.PlusCone.AlexanderMoments
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.FurtherProofs.RationalSurgery.GenusLevel.Proofs.AboveGenus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surgery.UnknotCharacterisation.Proofs.Endgame

/-!
# Hooks that are lines

When every hook has one-dimensional homology, the hat grid homology has rank at most one in each
Alexander grading and the Alexander polynomial alternates with top coefficient one.  If moreover
`Δ''(1) = 0`, the polynomial is one and the homology vanishes outside grading zero.  A knot of
positive genus has homology at a grading at least the genus, so the knot is the unknot.

## Main results

* `FarFloer.Cosmetic.isotopicB_unknot_of_finrank_hatSpace_eq_one`
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis
open scoped Manifold
open Metric (sphere)
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FloerAnalysis

namespace FarFloer.Cosmetic

/-- **Hooks that are lines and a vanishing second moment force the unknot.** -/
theorem isotopicB_unknot_of_finrank_hatSpace_eq_one
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {G : Type}
    {C : KnotComplex G} (hmodel : GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C))
    (h2 : PlusCone.eulerMoment C 2 = 0)
    (hline : ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1) :
    K.IsotopicB Knot.unknot.toSphere := by
  have := C.finite_generator
  have := Fintype.ofFinite G
  have h : Surgery.IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov :=
    { sq := C.infinityDifferential_sq
      fil := infinityDifferential_le C
      shift := infinityDifferential_translate C
      deg := infinityDifferential_grading C
      hook := fun s => (HatCone.regionRank_hook_eq_finrank s).trans (hline s)
      model := hmodel }
  have hΔ := h.isNormalizedAlexanderPolynomial_eulerSum
  obtain ⟨hmem, halt, htop⟩ := h.alexander_shape hΔ
  have hone := LaurentPolynomial.eq_one_of_alternating_of_gamma_eq_zero hΔ.2.1 hΔ.2.2 hmem halt htop
    (by rw [← (PlusCone.eulerMoment_of_symmetric hΔ.2.1 hΔ.2.2).2.2, h2, Int.cast_zero])
  refine Knot.isotopicB_unknot_toSphere_of_genus_eq_zero K ?_
  by_contra hg
  -- homology at a grading at least the genus, where the polynomial one has no term
  obtain ⟨c, hc, hne⟩ :=
    GenusLevel.exists_le_nontrivial_gridHomology K (Nat.pos_of_ne_zero hg)
  obtain ⟨⟨n, D, hD⟩, hrank⟩ := h.finrank_gridHomology_le_one
  have hn : 0 < n := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card D.Component by
      rw [hD.card_eq]; exact one_pos)
    exact (Quotient.out x).pos
  refine not_subsingleton_iff_nontrivial.2 (hne n D hD ⟨0, hn⟩)
    (Knot.subsingleton_hatGridHomology_of_finrank_le_one hD ⟨0, hn⟩ c (hrank n D hD ⟨0, hn⟩ c).2 hΔ
      ?_)
  rw [hone, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (by omega)

end FarFloer.Cosmetic

end

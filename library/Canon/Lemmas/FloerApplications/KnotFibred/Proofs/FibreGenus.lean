/-
Lemmas only: the genus of a fibre surface of a knot.
-/
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.FibreLongitude
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.TwistedAlexander.Detection.KnotFibre
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# The genus of a fibre surface

## Main results

* `FarFloer.FibredDetection.genus_eq_of_isFibreSurface`: fibre surfaces have the genus of the knot.
-/

open Metric
open scoped Manifold

noncomputable section

namespace FarFloer.FibredDetection

/-- The genus of a knot is that of each of its fibre surfaces: both count half the rank of the
abelianised commutator subgroup of the knot group. -/
theorem genus_eq_of_isFibreSurface
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : Knot.IsFibreSurface K F) {g : ℕ} (hg : Surface.IsOfType F g 1 0) :
    Knot.genus K = g := by
  obtain ⟨x, -, -, ι, -, hι, hrange, -⟩ :=
    Knot.GenusOneFibred.exists_isPeripheralPair_surfaceRelator hF hg
  obtain ⟨S, _, s, hS, ⟨e⟩⟩ := hF.isFibred.exists_isOfType_mulEquiv_commutator x
  obtain ⟨r, ⟨a⟩, hr, -⟩ := hS.exists_addEquiv_abelianization s
  have hab := (MulEquiv.toAdditive (((MonoidHom.ofInjective hι).trans
    (MulEquiv.subgroupCongr hrange)).trans e.symm).abelianizationCongr).trans a
  have h := (((FreeAbelianGroup.equivFinsupp (Fin g ⊕ Fin g)).symm.trans
    (hab : FreeAbelianGroup (Fin g ⊕ Fin g) ≃+ (Fin r → ℤ))).toIntLinearEquiv).finrank_eq
  simp only [Module.finrank_finsupp, Module.finrank_self, mul_one, Fintype.card_sum,
    Fintype.card_fin, Module.finrank_pi] at h
  have := hr one_pos
  omega

end FarFloer.FibredDetection

end

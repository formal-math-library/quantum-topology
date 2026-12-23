/-
Amenability of subfactors by the higher relative commutants, and subfactors that are not amenable.
-/
import Canon.Bridge.Proofs.Subfactor.Extremality
import Canon.Lemmas.Checks.Witnesses.NotExtremal
import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Subfactor.ADE.Proofs.Shapes
import Canon.Subfactor.Amenable
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower

/-!
# Amenable subfactors by their higher relative commutants

The principal graph of a subfactor is the part of the Bratteli diagram of the relative commutants
`N' ∩ M_k` that does not come from the level two steps below.  The subfactor is amenable when the
squared norm of this graph is the index.  Amenable subfactors are extremal, so above index `4` the
index does not make a subfactor amenable.

## Main results

* `Checks.isAmenable_iff_graphNorm_tower`: amenability by the graph of the relative commutants.
* `Checks.isExtremal_of_isAmenable`: amenable subfactors are extremal.
* `Checks.exists_not_isAmenable`: a subfactor of index `r` that is not amenable, for `r > 4`.
-/

open Subfactor VonNeumannAlgebra

namespace Checks

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **Amenability by the higher relative commutants**: the squared norm of the graph of the new
projections in the relative commutants of a Jones tower is the index. -/
theorem isAmenable_iff_graphNorm_tower {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hT : IsJonesTower N M T e tr) :
    IsAmenable N M ↔ (principalGraphOfTower hT).graphNorm ^ 2 = jonesIndex N M := by
  have key {V : Type} {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) :
      Γ.graphNorm = (principalGraphOfTower hT).graphNorm := by
    obtain ⟨ε, -, hε⟩ := (SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hT Γ).1 hΓ
    exact graphNorm_eq_of_underlyingIsomorphic ⟨ε, hε⟩
  constructor
  · rintro ⟨hN, hM, hle, hfin, V, Γ, hΓ, h⟩
    exact key ⟨hN, hM, hle, hfin, hΓ⟩ ▸ h
  · obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hT.isIIOneFactor_fst
      hT.isIIOneFactor_snd hT.le hT.index_ne_top
    exact fun h => ⟨hΓ.1, hΓ.2.1, hΓ.2.2.1, hΓ.2.2.2.1, V, Γ, hΓ.2.2.2.2, key hΓ ▸ h⟩

/-- **An amenable subfactor is extremal.** -/
theorem isExtremal_of_isAmenable (h : IsAmenable N M) : IsExtremal N M := by
  obtain ⟨B, _, _, _, _, T, e, tr, hT⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top h.1 h.2.1 h.2.2.1 h.2.2.2.1
  exact isExtremal_of_graphNorm_sq_eq hT ((isAmenable_iff_graphNorm_tower hT).1 h)

/-- In every index `r > 4` there is an inclusion of factors of type II₁ that is not amenable. -/
theorem exists_not_isAmenable {r : ℝ} (hr : 4 < r) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M = ENNReal.ofReal r ∧ ¬ IsAmenable N M := by
  obtain ⟨N, M, hN, hM, hle, hidx, h⟩ := exists_not_isExtremal hr
  exact ⟨_, _, _, _, N, M, hN, hM, hle, hidx, fun ha => h (isExtremal_of_isAmenable ha)⟩

end Checks

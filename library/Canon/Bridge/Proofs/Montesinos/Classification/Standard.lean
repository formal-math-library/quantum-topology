/-
The standard representation of the group of a row of positive excess.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Values
import Canon.Bridge.Proofs.Montesinos.Orientation.RowChain
import Canon.Lemmas.Montesinos.Polygon.NormalCyclic

/-!
# The standard representation

When the excess of `r` is positive, the sides of the polygon with the angles `π / αᵢ` lift to the
fibred boundary, and the group of the row is represented over the action of the polygon group on
the ideal boundary.  The only normal cyclic subgroups of the row group lie in the twist.

## Main definitions

* `Montesinos.IsRowProjection`

## Main results

* `Montesinos.exists_standard`, `Montesinos.mem_zpowers_twist_of_normal`
-/

noncomputable section

open Diagram (RowGroup)
open Diagram.RowGroup (top twist)
open FibredBoundary (infinity fibre involutions IsOver IsReflectionChain turningSum baseAction)
open MirrorChamber (IsMirrorSystem chamber)
open PolygonPlane (form cycleCoxeter boundaryAction)

namespace Montesinos

/-- Denominators at least two, cyclically indexed. -/
theorem two_le_denominator {r : List ℚ} [NeZero r.length] (h : ∀ x ∈ r, 2 ≤ x.den)
    (i : ZMod r.length) : 2 ≤ denominator r i := by
  rw [denominator, List.getD_eq_getElem _ _ i.val_lt]
  exact h _ (List.getElem_mem _)

/-- The projection of the row group onto the polygon group: the tops go to the sides, the band
to the first side, and the kernel is the twist. -/
structure IsRowProjection {e : ℤ} {r : List ℚ} [NeZero r.length] {hr : 3 ≤ r.length}
    {hden : ∀ i, 2 ≤ denominator r i}
    (π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group) : Prop where
  top_eq : ∀ j, π (top j) =
    (cycleCoxeter hr (denominator r) hden).simple ((j : ℕ) : ZMod r.length)
  twist_eq : π (twist _) = 1
  surjective : Function.Surjective π
  ker_le : π.ker ≤ Subgroup.zpowers (twist (rowValues e r))

variable {e : ℤ} {r : List ℚ} [NeZero r.length] {hr : 3 ≤ r.length}
  {hden : ∀ i, 2 ≤ denominator r i}
  {π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group}

/-- **Normal cyclic subgroups** of the row group lie in the twist. -/
theorem mem_zpowers_twist_of_normal (hA : 0 < hyperbolicExcess r)
    (hπ : IsRowProjection π)
    {x : RowGroup (rowValues e r)} (hx : (Subgroup.zpowers x).Normal) :
    x ∈ Subgroup.zpowers (twist (rowValues e r)) := by
  refine hπ.ker_le (MonoidHom.mem_ker.2 ?_)
  have hN : (Subgroup.zpowers (π x)).Normal := by
    rw [← MonoidHom.map_zpowers]
    exact hx.map π hπ.surjective
  have hA' : 2 < ∑ i, (1 - 1 / (denominator r i : ℝ)) := by
    have := excess_eq_hyperbolicExcess (r := r)
    linarith
  have h := PolygonPlane.eq_bot_of_normal_of_isCyclic hr hden hA' _
    (Subgroup.isCyclic_zpowers (π x))
  rwa [Subgroup.zpowers_eq_bot] at h

/-- **The standard representation.**  With `κ A = E`, the Euler number over the excess, the tops go
over the sides of the polygon and the twist to the unit translation. -/
theorem exists_standard (hA : 0 < hyperbolicExcess r)
    (hπ : IsRowProjection π) :
    ∃ (κ : ℝ) (n : ZMod r.length → Fin 3 → ℝ)
      (hn : IsMirrorSystem form (cycleCoxeter hr (denominator r) hden) n)
      (hq : ![0, 0, 1] ∈ chamber form n)
      (L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P : ℕ → FibredBoundary.Line × FibredBoundary.Line)
      (q : ℕ → ℕ) (ρ : RowGroup (rowValues e r) →* FibredBoundary.group κ infinity),
      (∀ z, (∀ i, form (n i) z = 0) → z = 0) ∧
      κ * hyperbolicExcess r = (((e : ℚ) + r.sum : ℚ) : ℝ) ∧
      IsReflectionChain (rowValues e r).length L P q ∧
      (∀ j : Fin (rowValues e r).length, (q j : ℤ) = (rowValues e r)[j].2) ∧
      turningSum (rowValues e r).length L P q infinity = -hyperbolicExcess r ∧
      (∀ j : Fin (rowValues e r).length, ρ (top j) ∈ (involutions κ infinity).carrier ∧
        IsOver κ infinity (ρ (top j)) (L j)) ∧
      ρ (twist _) = fibre κ infinity ∧
      ∀ x y, baseAction κ infinity (ρ x) y = boundaryAction hn ⟨_, hq⟩ (π x) y := by
  have hA' : 2 < ∑ i, (1 - 1 / (denominator r i : ℝ)) := by
    have := excess_eq_hyperbolicExcess (r := r)
    linarith
  obtain ⟨t, φ, n, ht, hgap, hperiod, hni, hn, hq, -, hcommon⟩ :=
    PolygonPlane.exists_incircle hr (denominator r) hden hA'
  obtain ⟨L, P, hchain, hL, -, hturn⟩ :=
    PolygonPlane.exists_reflectionChain ht hgap hperiod hni hn ⟨_, hq⟩
  rw [← length_rowValues e r] at hchain hturn
  have hex := excess_eq (e := e) (q := PolygonPlane.chainDenominator r.length (denominator r))
    (chainDenominator_eq e r)
  have hT := hturn infinity
  rw [hex] at hT
  set κ := (((e : ℚ) + r.sum : ℚ) : ℝ) / hyperbolicExcess r with hκ
  have hκA : κ * hyperbolicExcess r = (((e : ℚ) + r.sum : ℚ) : ℝ) := div_mul_cancel₀ _ hA.ne'
  obtain ⟨ρ, hρ, hρh⟩ := FibredBoundary.exists_hom_of_euler (κ := κ) (ξ := infinity) hchain
    (chainDenominator_eq e r) (by rw [hT, sum_values, ← hκA, mul_neg])
  refine ⟨κ, n, hn, hq, L, P, _, ρ, hcommon, hκA, hchain, chainDenominator_eq e r, hT, hρ, hρh,
    fun x => ?_⟩
  have key : (baseAction κ infinity).comp ρ = (boundaryAction hn ⟨_, hq⟩).comp π :=
    Diagram.RowGroup.hom_ext (fun j => Equiv.ext fun y => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hπ.top_eq,
        FibredBoundary.baseAction_apply κ infinity (hρ j).2, ← hL,
        Nat.mod_eq_of_lt (j.2.trans_eq (length_rowValues e r))])
      (by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hρh, hπ.twist_eq, map_one]
          exact FibredBoundary.baseAction_shift κ infinity 1)
  exact fun y => congrArg (fun f : Equiv.Perm FibredBoundary.Line => f y)
    (DFunLike.congr_fun key x)

end Montesinos

end

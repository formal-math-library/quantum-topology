/-
The excess and the Euler number are invariants of the group of a row of positive excess.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Standard
import Canon.Bridge.Proofs.Montesinos.Classification.Transport

/-!
# The excess and the Euler number from the shadow sums

An isomorphism of row groups that keeps parities and shadow sums carries the standard
representation of a row of positive excess `A` to one whose chain turns by `±A`, so the excess of
the second row is at least `A`, the twist goes to the twist or its inverse and the two Euler
numbers are equal.

## Main results

* `Montesinos.exists_transported_standard`
-/

noncomputable section

open Diagram (RowGroup closedRow IsUniversalRowColouring)
open Diagram.RowGroup (top twist parity oddInvolutions)
open FibredBoundary (infinity fibre involutions shadow IsOver IsReflectionChain turningSum)
open MirrorChamber (IsMirrorSystem chamber)
open PolygonPlane (form cycleCoxeter boundaryAction)

namespace Montesinos

variable {e e' : ℤ} {r r' : List ℚ}

/-- An isomorphism of row groups keeps parities and all shadow sums over fibred boundaries. -/
structure IsRowEquiv {l l' : List (List ℤ)} {hc : 0 < (rowValues e r).length}
    {hc' : 0 < (rowValues e' r').length}
    (C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions (rowValues e r)))
    (C₁ : (closedRow l').toUnoriented.Colouring (oddInvolutions (rowValues e' r')))
    (f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r)) : Prop where
  universal₀ : IsUniversalRowColouring l hc C₀
  universal₁ : IsUniversalRowColouring l' hc' C₁
  length₀ : l.length = (rowValues e r).length
  length₁ : l'.length = (rowValues e' r').length
  parity_eq : ∀ x, parity (rowValues e r) (f x) = parity (rowValues e' r') x
  value_eq : ∀ (κ : ℝ) (ρ : RowGroup (rowValues e r) →* FibredBoundary.group κ infinity)
    (hρ : ∀ x ∈ (oddInvolutions (rowValues e r)).carrier, ρ x ∈ (involutions κ infinity).carrier)
    (hρf : ∀ x ∈ (oddInvolutions (rowValues e' r')).carrier,
      ρ (f x) ∈ (involutions κ infinity).carrier),
    (shadow κ infinity).value (C₁.map (ρ.comp f.toMonoidHom) hρf) =
      (shadow κ infinity).value (C₀.map ρ hρ)

variable [NeZero r.length] [NeZero r'.length] {hr : 3 ≤ r.length} {hr' : 3 ≤ r'.length}
  {hden : ∀ i, 2 ≤ denominator r i} {hden' : ∀ i, 2 ≤ denominator r' i}
  {π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group}
  {π' : RowGroup (rowValues e' r') →* (cycleCoxeter hr' (denominator r') hden').Group}

/-- **The transported standard representation.** -/
theorem exists_transported_standard (hπ : IsRowProjection π) (hπ' : IsRowProjection π')
    (hA : 0 < hyperbolicExcess r) {l l' : List (List ℤ)} {hc : 0 < (rowValues e r).length}
    {hc' : 0 < (rowValues e' r').length}
    {C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions (rowValues e r))}
    {C₁ : (closedRow l').toUnoriented.Colouring (oddInvolutions (rowValues e' r'))}
    {f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r)}
    (hf : IsRowEquiv (hc := hc) (hc' := hc') C₀ C₁ f) :
    hyperbolicExcess r ≤ hyperbolicExcess r' ∧
    (((e' : ℚ) + r'.sum : ℚ) : ℝ) = (((e : ℚ) + r.sum : ℚ) : ℝ) ∧
    Function.Injective (fun m : ℤ => twist (rowValues e r) ^ m) ∧
    ∃ (κ : ℝ) (n : ZMod r.length → Fin 3 → ℝ)
      (hn : IsMirrorSystem form (cycleCoxeter hr (denominator r) hden) n)
      (hq : ![0, 0, 1] ∈ chamber form n)
      (L L' : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P P' : ℕ → FibredBoundary.Line × FibredBoundary.Line)
      (q q' : ℕ → ℕ) (a : ℤ),
      (∀ z, (∀ i, form (n i) z = 0) → z = 0) ∧
      IsReflectionChain (rowValues e r).length L P q ∧
      (∀ j : Fin (rowValues e r).length, (q j : ℤ) = (rowValues e r)[j].2) ∧
      IsReflectionChain (rowValues e' r').length L' P' q' ∧
      (∀ j : Fin (rowValues e' r').length, (q' j : ℤ) = (rowValues e' r')[j].2) ∧
      (∀ (j : Fin (rowValues e r).length) x, boundaryAction hn ⟨_, hq⟩ (π (top j)) x = L j • x) ∧
      (∀ (j : Fin (rowValues e' r').length) x,
        boundaryAction hn ⟨_, hq⟩ (π (f (top j))) x = L' j • x) ∧
      (a = 1 ∨ a = -1) ∧ f (twist _) = twist (rowValues e r) ^ a ∧
      turningSum (rowValues e r).length L P q infinity = -hyperbolicExcess r ∧
      turningSum (rowValues e' r').length L' P' q' infinity = -(a * hyperbolicExcess r) := by
  obtain ⟨κ, n, hn, hq, L, P, q, ρ, hcommon, hκ, hchain, hq₀, hT, hρ, hρh, hact⟩ :=
    exists_standard hA hπ
  obtain ⟨a, L', P', q', hchain', hq', hover, ha, haT, haE⟩ :=
    FibredBoundary.exists_transported_chain hf.universal₀ hf.universal₁ hf.length₀ hf.length₁
      (fun j => one_le_rowValues e' r' (List.getElem_mem j.2)) f hf.parity_eq (hf.value_eq κ)
      (fun x hx => mem_zpowers_twist_of_normal hA hπ hx) hchain ρ hρ hρh
  rw [hT] at haT
  rw [sum_values] at haE
  set A := hyperbolicExcess r
  set T' := turningSum (rowValues e' r').length L' P' q' infinity
  have hbound : |T'| ≤ max (hyperbolicExcess r') 0 := by
    rw [← excess_eq hq']
    exact hchain'.abs_turningSum_le infinity
  have hT0 : T' ≠ 0 := fun h0 => by rw [h0, mul_zero] at haT; linarith
  have hA' : 0 < hyperbolicExcess r' := by
    by_contra hle
    rw [max_eq_right (not_lt.1 hle)] at hbound
    exact hT0 (abs_nonpos_iff.1 hbound)
  rw [max_eq_left hA'.le] at hbound
  have hinj := FibredBoundary.twist_zpow_injective ρ hρh
  obtain ⟨b, hb⟩ : f.symm (twist _) ∈ Subgroup.zpowers (twist (rowValues e' r')) := by
    refine mem_zpowers_twist_of_normal hA' hπ' ?_
    rw [show Subgroup.zpowers (f.symm (twist (rowValues e r))) =
      (Subgroup.zpowers (twist (rowValues e r))).map f.symm.toMonoidHom from
        (MonoidHom.map_zpowers f.symm.toMonoidHom _).symm]
    exact (FibredBoundary.normal_zpowers_twist _).map f.symm.toMonoidHom f.symm.surjective
  have hab : a * b = 1 := hinj (by
    simp only [zpow_one, zpow_mul, ← ha, ← map_zpow]
    rw [show twist (rowValues e' r') ^ b = f.symm (twist _) from hb, f.apply_symm_apply])
  have ha1 : a = 1 ∨ a = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one b hab)
  have hsq : (a : ℝ) * a = 1 := by rcases ha1 with h | h <;> norm_num [h]
  have hT' : T' = -(a * A) := by linear_combination (a : ℝ) * haT - T' * hsq
  refine ⟨?_, ?_, hinj, κ, n, hn, hq, L, L', P, P', q, q', a, hcommon, hchain, hq₀, hchain', hq',
    fun j x => by rw [← hact, FibredBoundary.baseAction_apply κ infinity (hρ j).2],
    fun j x => by rw [← hact, FibredBoundary.baseAction_apply κ infinity (hover j)],
    ha1, ha, hT, hT'⟩
  · rcases ha1 with h | h <;> rw [hT', h] at hbound <;> push_cast at hbound <;>
      rw [abs_le] at hbound <;> linarith [hbound.1, hbound.2]
  · rw [hT'] at haE
    rw [← hκ]
    linear_combination (a : ℝ) * haE -
      ((((e' : ℚ) + r'.sum : ℚ) : ℝ) - κ * A) * hsq

end Montesinos

end

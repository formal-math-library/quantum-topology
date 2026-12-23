/-
The renormalised invariant of a graph with components coloured by Kirby colours.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.Checks.Proofs.CGP.RenormalizedValue

/-!
# Graphs coloured by Kirby colours

Costantino, Geer and Patureau-Mirand colour closed ribbons of a graph by the Kirby colours
`Ω_α = ∑_{k ∈ H_r} d(α + k) V_{α + k}` and extend the renormalised invariant `F'` multilinearly.
The relation `CGP.IsKirbyColouredValue` between the graph and its value is shown to be the graph of
this function: the value is the sum of the source, and it exists when the Kirby colours are those
of the source, with parameters `α` which are not integers.

## Main results

* `Checks.KirbyColouredValue.isKirbyColouredValue_iff_eq_sum`: the formula of the source.
* `Checks.KirbyColouredValue.existsUnique_isKirbyColouredValue`: existence and uniqueness.
-/

open CategoryTheory RibbonGraphB CGP Set
open QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace Checks.KirbyColouredValue

variable {r : ℕ} [NeZero r] {n : ℕ}
  {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {α : Fin n → ℂ}

/-- **The value of a graph coloured by Kirby colours.**  Let `Λ' k` be the graph `Λ` with each
ribbon `κ i` recoloured by `V_{α i + k i}`, for `k i` in `H_r`, and let `v k` be the value of `F'`
on it.  Then `F'` of the graph with each `κ i` coloured by `Ω_{α i}` is the number
`∑_k (∏_i d(α i + k i)) F'(Λ' k)`. -/
theorem isKirbyColouredValue_iff_eq_sum (hr : 2 ≤ r)
    {Λ' : (Fin n → ℤ) → Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {v : (Fin n → ℤ) → ℂ}
    (hΛ' : ∀ k ∈ Fintype.piFinset fun _ => weightSet r,
      Λ.IsRecolouring κ (fun i => typicalModule r (α i + k i)) (Λ' k))
    (hv : ∀ k ∈ Fintype.piFinset fun _ => weightSet r, IsRenormalizedValue r (Λ' k) (v k)) (x : ℂ) :
    IsKirbyColouredValue r Λ κ α x ↔ x = ∑ k ∈ Fintype.piFinset fun _ => weightSet r,
      (∏ i, modifiedDim r (α i + k i)) * v k := by
  classical
  let V : (Fin n → ℤ) → Fin n → WeightModuleB r := fun k i => typicalModule r (α i + k i)
  have hV : Function.Injective V := fun k k' h => funext fun i => by
    have h1 := typicalModule_injective (NeZero.ne r) (congrFun h i)
    exact_mod_cast add_left_cancel h1
  let y : (Fin n → WeightModuleB r) → ℂ := Function.extend V v 0
  have hsupp : ∀ W ∈ Fintype.piFinset fun i => (kirbyColor r (α i)).support,
      ∃ k ∈ Fintype.piFinset fun _ : Fin n => weightSet r, V k = W := fun W hW => by
    choose k hk hkW using fun i =>
      exists_of_mem_support_kirbyColor (Fintype.mem_piFinset.1 hW i)
    exact ⟨k, Fintype.mem_piFinset.2 hk, funext fun i => (hkW i).symm⟩
  have hy : ∀ k, y (V k) = v k := fun k => hV.extend_apply v 0 k
  let c : (Fin n → WeightModuleB r) → ℂ := fun W => (∏ i, kirbyColor r (α i) (W i)) * y W
  have hc : ∑ W ∈ Fintype.piFinset fun i => (kirbyColor r (α i)).support, c W =
      ∑ k ∈ Fintype.piFinset fun _ => weightSet r, (∏ i, modifiedDim r (α i + k i)) * v k := by
    rw [Finset.sum_subset (s₂ := (Fintype.piFinset fun _ => weightSet r).image V)
      (fun W hW => Finset.mem_image.2 (hsupp W hW)) fun W _ hW => ?_,
      Finset.sum_image fun k _ k' _ h => hV h]
    · refine Finset.sum_congr rfl fun k hk => ?_
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) (hy k)
      exact kirbyColor_apply_typicalModule_add (α i) (Fintype.mem_piFinset.1 hk i)
    · obtain ⟨i, hi⟩ := not_forall.1 fun h => hW (Fintype.mem_piFinset.2 h)
      have h0 : kirbyColor r (α i) (W i) = 0 := Finsupp.notMem_support_iff.1 hi
      show (∏ i, kirbyColor r (α i) (W i)) * y W = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  have hsum : IsKirbyColouredValue r Λ κ α (∑ k ∈ Fintype.piFinset fun _ => weightSet r,
      (∏ i, modifiedDim r (α i + k i)) * v k) := by
    refine ⟨hr, y, fun W hW => ?_, hc.symm⟩
    obtain ⟨k, hk, rfl⟩ := hsupp W hW
    exact ⟨Λ' k, hΛ' k hk, (hy k).symm ▸ hv k hk⟩
  exact ⟨fun hx => IsColouredValue.unique hx hsum, fun hx => hx ▸ hsum⟩

/-- **Existence and uniqueness.**  Let `κ i` be different closed ribbons of the graph `Λ` and `α i`
complex numbers which are not integers.  If there is such a ribbon, or else a ribbon of `Λ` with a
projective colour, then `F'` has one and only one value on the graph with each `κ i` coloured by
`Ω_{α i}`. -/
theorem existsUnique_isKirbyColouredValue (hr : 2 ≤ r) (hκ : Function.Injective κ)
    (hann : ∀ i, Λ.graph.annular (κ i) = true) (hα : ∀ i, ∀ m : ℤ, α i ≠ m)
    (h : n ≠ 0 ∨ ∃ ρ, Projective (Λ.colouring.ribbon ρ)) :
    ∃! x, IsKirbyColouredValue r Λ κ α x := by
  choose Λ' hΛ' using fun k : Fin n → ℤ => Λ.exists_isRecolouring_of_annular κ hκ hann
    fun i => typicalModule r (α i + k i)
  have hproj : ∀ k, ∃ ρ, Projective ((Λ' k).colouring.ribbon ρ) := fun k => by
    obtain ⟨ρ, W, hW, hρ⟩ : ∃ ρ W, Projective W ∧
        ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Λ.strand ρ 0 ≠ Λ.strand (κ i) s) ∧ W = Λ.colouring.ribbon ρ ∨
          ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, Λ.strand ρ 0 = Λ.strand (κ i) s ∧
            W = typicalModule r (α i + k i)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨ρ, hρ⟩ := h.resolve_left (not_not.2 rfl)
        exact ⟨ρ, _, hρ, Or.inl ⟨fun i => i.elim0, rfl⟩⟩
      · let i : Fin n := ⟨0, hn⟩
        refine ⟨κ i, _, WeightModuleB.projective_typicalModule (.inl fun m hm => hα i (m - k i) ?_),
          Or.inr ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl, rfl⟩⟩
        rw [Int.cast_sub, ← hm, add_sub_cancel_right]
    have hz : (Λ.strand ρ 0, ((1 : ℝ) * outward (Λ.graph.dir ρ)) • deriv (Λ.strand ρ) 0,
        (1 : ℝ) • Λ.framing ρ 0 + (0 : ℝ) • deriv (Λ.strand ρ) 0, W) ∈ (Λ' k).figure.1 := by
      rw [(hΛ' k).2]
      exact ⟨_, ⟨ρ, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, hρ⟩
    obtain ⟨ρ', _, -, _, -, _, -, _, e⟩ := hz
    have hW' : W = (Λ' k).colouring.ribbon ρ' := congrArg (fun z => z.2.2.2) e
    exact ⟨ρ', hW' ▸ hW⟩
  choose v hv using fun k => ((RenormalizedValue.existsUnique_isRenormalizedValue_iff hr
    (Λ' k)).2 (hproj k)).exists
  have key := isKirbyColouredValue_iff_eq_sum hr (fun k _ => hΛ' k) fun k _ => hv k
  exact ⟨_, (key _).2 rfl, fun y hy => (key y).1 hy⟩

end Checks.KirbyColouredValue

end

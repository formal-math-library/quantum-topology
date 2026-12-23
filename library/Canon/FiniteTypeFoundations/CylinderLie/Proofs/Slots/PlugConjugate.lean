/-
Moves of given data as plugged conjugates of tree braids.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.DataRealised

/-!
# Plugged conjugates

On a tangle with enough passes a move of given data is the plugging of a pure braid that is a
conjugate of the braid of its tree on distinct strands of the box.

## Main results

* `FiniteTypeFoundations.Slots.exists_isDataMove_plug_conj`.
-/

noncomputable section

open Set Function
open Canon.BraidGroup (ofWord toPerm)
open Canon.SlabTangle
open Canon (SlabTangle BraidWord)

namespace FiniteTypeFoundations.Slots

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n m R : ℕ} {e : V → V} {Γ : SlabTangle n 0} {q : Fin n → Fin R → Fin m}
  {τ : Fin n → Fin R → ℝ → ℝ}

/-- The two ends of a pass are run in the order of its parity. -/
theorem pass_ends_le_iff (hp : IsPasses Γ e q τ) (i : Fin n) (k : Fin R) (x y : Bool) :
    τ i k (if x then 2 / 3 else 1 / 3) ≤ τ i k (if y then 2 / 3 else 1 / 3) ↔
      x = y ∨ (Even (k : ℕ) ↔ (x = false ∧ y = true)) := by
  have m₁ : (3⁻¹ : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
  have m₂ : (2 / 3 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
  rcases Nat.even_or_odd (k : ℕ) with he | ho
  · have h := hp.up i k he m₁ m₂ (by norm_num)
    cases x <;> cases y <;> simp only [he, if_true, if_false, Bool.false_eq_true] <;>
      simp [one_div, h.le, h.not_ge]
  · have h := hp.down i k ho m₁ m₂ (by norm_num)
    have he : ¬ Even (k : ℕ) := Nat.not_even_iff_odd.2 ho
    cases x <;> cases y <;> simp only [he, if_true, if_false, Bool.false_eq_true] <;>
      simp [one_div, h.le, h.not_ge]

/-- **A move is a plugged conjugate.** A move of given data on a tangle with enough passes is the
plugging of a pure braid which is conjugate to the braid of the tree on distinct strands. -/
theorem exists_isDataMove_plug_conj {M : ℕ} {d : MoveData n 0 M}
    (hc : Crosses e (∅ : Finset (Fin m)) Γ) (hp : IsPasses Γ e q τ) (hR : 2 * M + 4 ≤ R)
    {γ γ' : SlabTangle n 0} (hd : IsDataMove d γ γ') :
    ∃ (w : BraidWord m) (hw : toPerm (ofWord w) = 1) (h : M + 2 ≤ m) (v : Canon.BraidGroup m),
      ofWord w = v * Canon.BraidGroup.inclusion h (ofWord d.word) * v⁻¹ ∧
      ∃ η, IsDataMove d Γ η ∧ (hc.plug (braidTangle w hw)).IsIsotopic η := by
  classical
  obtain ⟨col, k, hcol, hinj, hle⟩ := exists_pass hd hR
  have hpos : Injective fun p => q (col p) (k p) :=
    fun p p' h => hinj (Prod.ext_iff.2 (hp.injective _ _ _ _ h))
  have hMm : M + 2 ≤ m := by simpa using Fintype.card_le_of_injective _ hpos
  let π : Equiv.Perm (Fin m) :=
    ((Equiv.ofInjective _ (Fin.castLE_injective hMm)).symm.trans
      (Equiv.ofInjective _ hpos)).extendSubtype
  have hπ : ∀ p, π (Fin.castLE hMm p) = q (col p) (k p) := fun p => by
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨p, rfl⟩]
    simp
  obtain ⟨v, hv⟩ := Canon.BraidGroup.toPerm_surjective m π
  obtain ⟨j, Z, X₀, -, hjslot, hZ, hX₀, hins⟩ := exists_conjChart (n := n) (h := 0) d.isTreeWord
    hMm (v := v) (pos := fun p => q (col p) (k p)) (fun p => by rw [hv, hπ])
    (obst := ∅) (obst₀ := ∅) (fun p => by simp) Finset.univ_nonempty.ne_empty.symm
  obtain ⟨η, hη, hη'⟩ := hins e Γ hc
  obtain ⟨w, hwv⟩ := Canon.BraidGroup.ofWord_surjective
    (v * Canon.BraidGroup.inclusion hMm (ofWord d.word) * v⁻¹)
  have hw : toPerm (ofWord w) = 1 := by
    rw [hwv, map_mul, map_mul, map_inv,
      Canon.BraidGroup.toPerm_inclusion hMm _ (toPerm_treeWord d.isTreeWord), mul_one,
      mul_inv_cancel]
  -- the times of the ends of the slots
  set s : Fin (M + 2) × Bool → ℝ := fun a => τ (col a.1) (k a.1) (if a.2 then 2 / 3 else 1 / 3)
    with hs
  have hm : ∀ x : Bool, (if x then (2 / 3 : ℝ) else 1 / 3) ∈ Icc (-1 : ℝ) 2 := fun x => by
    split_ifs <;> norm_num
  refine ⟨w, hw, hMm, v, hwv, η, ⟨X₀, e ∘ j, s, ?_, ?_, fun a => ⟨hp.mem _ _ _ (hm a.2), ?_⟩,
    fun a b => ?_⟩, hc.plug_trackTangle_isIsotopic hw (hwv ▸ hZ) hη⟩
  · rwa [d.obstacles_eq_empty]
  · rwa [d.obstacles_eq_empty]
  · rw [hcol, component, Sum.elim_inl, hs, hp.apply _ _ _ (hm a.2), comp_apply,
      hjslot _ _ (by split_ifs <;> norm_num)]
    split_ifs <;> norm_num
  · rw [hle, hcol, hcol, Sum.inl.injEq]
    refine and_congr_right fun hc' => ?_
    obtain ⟨p, x⟩ := a
    obtain ⟨p', y⟩ := b
    simp only at hc'
    simp only [hs]
    rcases eq_or_ne p p' with rfl | hne
    · simpa using (pass_ends_le_iff hp (col p) (k p) x y).symm
    · have hkne : k p ≠ k p' := fun h => hne (hinj (Prod.ext hc' h))
      rw [← hc']
      simp only [hne, false_and, or_false]
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · exact iff_of_true hlt (hp.lt _ _ _ hlt _ (hm x) _ (hm y)).le
      · exact iff_of_false hgt.not_gt (hp.lt _ _ _ hgt _ (hm y) _ (hm x)).not_ge

end FiniteTypeFoundations.Slots

end

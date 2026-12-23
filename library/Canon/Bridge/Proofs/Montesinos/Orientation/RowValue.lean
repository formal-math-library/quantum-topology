/-
The shadow sum of a closed row of rational tangles in the fibred boundary group.
-/
import Canon.Bridge.Proofs.Montesinos.Orientation.TangleWeight
import Canon.Bridge.Proofs.Montesinos.TangleRegion
import Canon.Bridge.Proofs.Montesinos.UniversalColouring

/-!
# The shadow sum of a closed row

Colour a closed row of rational tangles in the group of the fibred boundary, the tops over the
reflections of a chain and the twist as the translation by `η`.  Each tangle is seen from its
orbit, where all its crossings have weight zero, so the shadow sum is the sum of the terms at the
ends, `-24 η` times the total turning of the chain.

## Main results

* `FibredBoundary.value_eq_turningSum`
-/

noncomputable section

open scoped LinearAlgebra.Projectivization
open Canon (ShadowCocycle)
open Diagram (rationalTangle fraction endNW endNE endSE endSW rowDart closedRow prevPoint RowGroup)
open Diagram.RowGroup (top twist oddInvolutions)
open Sum (inl inr)

namespace FibredBoundary

variable {κ : ℝ} {ξ : Line}

/-- The averaged orientation of a point and two pairs. -/
theorem orient_single {A B : Points} {a b : Line × Line}
    (hA : A.1.map Prod.fst = {a.1, a.2}) (hB : B.1.map Prod.fst = {b.1, b.2}) (p : Line × ℝ) :
    Points.orient (Points.single p) A B = pairOrientation p.1 a b := by
  have key : ∀ Q : Points, ∀ {b : Line × Line}, Q.1.map Prod.fst = {b.1, b.2} → ∀ f : Line → ℝ,
      Points.avg (fun x => f x.1) Q = (f b.1 + f b.2) / 2 := by
    intro Q b hQ f
    rw [Points.avg_eq_of_map_fst (Q := Points.pair (b.1, 0) (b.2, 0)) (by simp [hQ, Points.pair]) f,
      Points.avg_pair]
  rw [Points.orient, Points.avg_single,
    key _ hA (fun x => Points.avg (fun y => orientation p.1 x y.1) B),
    key _ hB (orientation p.1 a.1), key _ hB (orientation p.1 a.2)]
  simp only [pairOrientation]
  ring

/-- The regions beside a point and the point's meridian at an end term. -/
def pointTerm {T : TangleB.PD 2 2} (R : T.Dart → group κ ξ) (Q p : Points) (x : T.Dart) : ℝ :=
  endTerm Q p (R x) (R x * (R (prevPoint x))⁻¹) -
    endTerm Q p (R (prevPoint x)) (R x * (R (prevPoint x))⁻¹)

/-- Round one tangle the terms at the crossings cancel those at the ends. -/
theorem sum_pointTerm {T : TangleB.PD 2 2} {c R : T.Dart → group κ ξ}
    (hc : ∀ x, c x ∈ (involutions κ ξ).carrier) (hR : Diagram.IsTangleRegion T c R)
    (Q p : Points) :
    ∑ d, pointTerm R Q p (inl d) = -∑ z, pointTerm R Q p (inr z) := by
  rw [eq_neg_iff_add_eq_zero, ← Fintype.sum_sum_type]
  have hm : ∀ x, (R x * (R (prevPoint x))⁻¹) ∈ (involutions κ ξ).carrier := fun x => by
    rw [hR.turn x]
    exact (involutions κ ξ).conj_mem _ (hc x) _
  refine Finset.sum_involution (fun x _ => T.edge x) (fun x _ => ?_) (fun x _ _ => T.edge_ne x)
    (fun x _ => Finset.mem_univ _) fun x _ => T.edge_edge x
  have h1 : R (prevPoint (T.edge x)) = R x := by
    have h := hR.edge (T.edge x)
    rw [T.edge_edge] at h
    exact h.symm
  have h2 : R (prevPoint x) * (R x)⁻¹ = R x * (R (prevPoint x))⁻¹ := by
    rw [← (involutions κ ξ).inv_eq (hm x), mul_inv_rev, inv_inv]
  simp only [pointTerm, hR.edge, h1, h2]
  ring

/-- **The shadow sum of a closed row** is `-24 η` times the turning of the chain of its tops. -/
theorem value_eq_turningSum {l : List (List ℤ)} {c : List (ℤ × ℤ)} {hc : 0 < c.length}
    {C₀ : (closedRow l).toUnoriented.Colouring (oddInvolutions c)}
    (hu : Diagram.IsUniversalRowColouring l hc C₀) (hlen : l.length = c.length)
    {L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : ℕ → Line × Line} {q : ℕ → ℕ}
    (h : IsReflectionChain c.length L P q) (ρ : RowGroup c →* group κ ξ)
    (hρ : ∀ x ∈ (oddInvolutions c).carrier, ρ x ∈ (involutions κ ξ).carrier)
    (hL : ∀ j : Fin c.length, IsOver κ ξ (ρ (top j)) (L j)) {η : ℝ}
    (hη : ρ (twist c) = shift κ ξ η) :
    (shadow κ ξ).value (C₀.map ρ hρ) = -24 * η * turningSum c.length L P q ξ := by
  obtain ⟨cs, hd, hslot⟩ := hu.rowData (M := involutions κ ξ) ρ hρ
  set C := C₀.map (N := involutions κ ξ) ρ hρ
  set t : ℕ → group κ ξ := fun j => ρ (Diagram.RowGroup.cutPair hc j).1 with ht
  have htM : ∀ j, t j ∈ (involutions κ ξ).carrier := fun j =>
    hρ _ (Diagram.RowGroup.cutPair_mem hc j).1
  have hperL : Function.Periodic L c.length := fun j => (h.periodic j).1
  have hperP : Function.Periodic P c.length := fun j => (h.periodic j).2.1
  have htL : ∀ j, IsOver κ ξ (t j) (L j) := fun j => by
    rw [← hperL.map_mod_nat j]
    exact hL ⟨j % c.length, Nat.mod_lt _ hc⟩
  have hsnd : ∀ j, ρ (Diagram.RowGroup.cutPair hc j).2 = t j * shift κ ξ η := fun j => by
    simp only [ht, Diagram.RowGroup.cutPair, map_mul, hη]
  have hax : ∀ j, (axisPoint κ ξ (t j)).1.map Prod.fst = {(P j).1, (P j).2} := fun j =>
    map_fst_axisPoint (htM j) (htL j) (h.reflection j) (h.ne j)
  let Q : ℕ → Points := fun j =>
    haveI : NeZero (q j) := ⟨Nat.one_le_iff_ne_zero.1 (h.one_le j)⟩
    orbitPoints (t j) (t (j + 1)) (q j)
  have hQ : ∀ j, t j ∈ keeping (Q j) ∧ t (j + 1) ∈ keeping (Q j) := fun j => by
    have : NeZero (q j) := ⟨Nat.one_le_iff_ne_zero.1 (h.one_le j)⟩
    exact mem_keeping_orbitPoints (htL j) (htL (j + 1)) (h.rotate_iterate j) (hax (j + 1))
      (h.reflection j).involutive (h.reflection (j + 1))
  have hbar : ∀ j, Points.orient (Q j) (axisPoint κ ξ (t (j + 1))) (axisPoint κ ξ (t j)) =
      orbitOrientation (L j) (L (j + 1)) (q j) (P j) (P (j + 1)) := fun j => by
    have : NeZero (q j) := ⟨Nat.one_le_iff_ne_zero.1 (h.one_le j)⟩
    exact orient_orbitPoints (htL j) (htL (j + 1)) (hax (j + 1)) (hax j)
  obtain ⟨Rs, hRs, hmem, R, hR, hRd⟩ := hd.exists_region (h := shift κ ξ η)
    (fun j _ => hsnd j) (congrArg ρ (congrArg Prod.fst
      (hlen ▸ Diagram.RowGroup.cutPair_length hc))) C hslot
  -- the colours of a tangle keep its orbit
  have hkeep : ∀ (j : Fin l.length) x, Rs j x ∈ keeping (Q j) := by
    intro j x
    refine (Subgroup.closure_le _).2 ?_ (hmem j x)
    rintro _ ⟨y, rfl⟩
    obtain ⟨N, hN⟩ := Diagram.exists_isPattern_rationalTangle l[j]
    obtain ⟨x₀, w, -, -, hcw⟩ := hN.universal (involutions κ ξ) (cs j) (hd.colouring j)
    have hend : cs j (inr endSW) ∈ keeping (Q j) ∧ cs j (inr endNW) ∈ keeping (Q j) ∧
        cs j (inr endSE) ∈ keeping (Q j) := by
      have h1 := shift_mem_keeping (κ := κ) (ξ := ξ) (Q j) η
      rw [(hd.west j).1, (hd.west j).2, (hd.east j).2]
      dsimp only
      rw [hsnd, hsnd]
      exact ⟨mul_mem (hQ j).1 h1, (hQ j).1, mul_mem (hQ j).2 h1⟩
    have hx₀ : x₀ ∈ keeping (Q j) := by
      have := hend.1
      rwa [hcw, hN.sw, zpow_zero, one_mul] at this
    have h2 : w ^ (fraction l[j]).2 ∈ keeping (Q j) := by
      have := hend.2.1
      rw [hcw, hN.nw] at this
      simpa using mul_mem this (inv_mem hx₀)
    have h3 : w ^ (-(fraction l[j]).1) ∈ keeping (Q j) := by
      have := hend.2.2
      rw [hcw, hN.se] at this
      simpa using mul_mem this (inv_mem hx₀)
    obtain ⟨u, v, huv⟩ := hN.coprime
    have hw : w ∈ keeping (Q j) := by
      have := mul_mem (Subgroup.zpow_mem _ h3 (-u)) (Subgroup.zpow_mem _ h2 v)
      rwa [← zpow_mul, ← zpow_mul, ← zpow_add,
        show -(fraction l[j]).1 * -u + (fraction l[j]).2 * v = 1 by linear_combination huv,
        zpow_one] at this
    rw [hcw]
    exact mul_mem (Subgroup.zpow_mem _ hw _) hx₀
  set p : Points := (shadow κ ξ).base
  -- one tangle
  have htangle : ∀ j : Fin l.length,
      ∑ k : Fin (rationalTangle l[j]).numCrossings,
        (shadow κ ξ).weight p (fun s => R ((rowDart l j (k, 0)).1, s)) =
      -endSum (Q j) p (t j) (t (j + 1)) (shift κ ξ η) := by
    intro j
    have hd' : ∀ (k : Fin (rationalTangle l[j]).numCrossings) (i : ZMod 4),
        R ((closedRow l).slotMap.symm ((rowDart l j (k, 0)).1, i)) = Rs j (inl (k, i)) := by
      intro k i
      exact (congrArg (fun d => R ((closedRow l).slotMap.symm d))
        (Diagram.rowDart_eq l j k i).symm).trans (hRd j (k, i))
    have hk : ∀ k : Fin (rationalTangle l[j]).numCrossings,
        (shadow κ ξ).weight p (fun s => R ((rowDart l j (k, 0)).1, s)) =
          ∑ i : ZMod 4, pointTerm (Rs j) (Q j) p (inl (k, i)) := by
      intro k
      set K := (rowDart l j (k, 0)).1
      have hzero : ((shadow κ ξ).withBase (Q j)).weight (Q j) (fun s => R (K, s)) = 0 := by
        refine weight_eq_zero C hR (Q j) K fun s => ?_
        obtain ⟨i, hi⟩ : ∃ i, (K, s) = (closedRow l).slotMap.symm (K, i) :=
          ⟨_, ((closedRow l).slotMap.symm_apply_apply (K, s)).symm⟩
        exact Eq.mpr (congrArg (· ∈ keeping (Q j)) ((congrArg R hi).trans (hd' k i))) (hkeep j _)
      have hch := (shadow κ ξ).weight_change C hR (Q j) p (Q j) p K
      rw [hzero, sub_zero] at hch
      refine hch.trans (Fintype.sum_equiv (Equiv.addRight ((closedRow l).slotShift K)) _ _ ?_)
      intro (s : Fin 4)
      have e : ∀ u : Fin 4,
          R (K, u) = Rs j (inl (k, ((closedRow l).slotMap (K, u)).2)) := fun u => by
        rw [← hd']
        exact congrArg R ((closedRow l).slotMap.symm_apply_apply (K, u)).symm
      have e' : R ((closedRow l).toUnoriented.prevSlot (K, s)) =
          Rs j (prevPoint (inl (k, ((closedRow l).slotMap (K, s)).2))) :=
        (e (s - 1)).trans (congrArg (fun i => Rs j (inl (k, i)))
          (show ((closedRow l).slotMap (K, (s - 1 : Fin 4))).2 =
              ((closedRow l).slotMap (K, s)).2 - 1 from
            @sub_add_eq_add_sub (ZMod 4) _ s 1 ((closedRow l).slotShift K)))
      show endTerm (Q j) p (R (K, s))
          (R (K, s) * (R ((closedRow l).toUnoriented.prevSlot (K, s)))⁻¹) -
          endTerm (Q j) p (R ((closedRow l).toUnoriented.prevSlot (K, s)))
            (R (K, s) * (R ((closedRow l).toUnoriented.prevSlot (K, s)))⁻¹) =
        pointTerm (Rs j) (Q j) p (inl (k, ((closedRow l).slotMap (K, s)).2))
      exact congrArg₂ (fun N P => endTerm (Q j) p N (N * P⁻¹) - endTerm (Q j) p P (N * P⁻¹))
        (e s) e'
    obtain ⟨hreg, hN', hE', hS', hW'⟩ := hRs j
    have hE : Rs j (inr endNE) = t (j + 1) := hE'
    have hW : Rs j (inr endSW) = t j := hW'
    rw [Finset.sum_congr rfl fun k _ => hk k, ← Fintype.sum_prod_type
      (f := fun d => pointTerm (Rs j) (Q j) p (inl d)),
      sum_pointTerm (hd.colouring j).mem hreg]
    congr 1
    have tt : ∀ i, t i * t i = 1 := fun i => (involutions κ ξ).mul_self _ (htM i)
    have tinv : ∀ i, (t i)⁻¹ = t i := fun i => (involutions κ ξ).inv_eq (htM i)
    have hcomm : t j * (shift κ ξ η)⁻¹ = shift κ ξ η * t j := by
      rw [shift_inv, mul_shift κ ξ (htM j).2, neg_neg]
    have pW : Rs j (prevPoint (inr endNW)) = t j := hW
    have pN : Rs j (prevPoint (inr endNE)) = 1 := hN'
    have pE : Rs j (prevPoint (inr endSE)) = t (j + 1) := hE
    have pS : Rs j (prevPoint (inr endSW)) = shift κ ξ η := hS'
    have h1 : ∀ m : group κ ξ, endTerm (Q j) p 1 m = 0 := fun m => by
      simp only [endTerm, ShadowCocycle.shiftTerm, shadow, one_smul]
      linarith [pairCochain_swap_middle κ ξ (Q j) p p (axisPoint κ ξ m),
        pairCochain_swap_first κ ξ (Q j) (Q j) p (axisPoint κ ξ m)]
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [pointTerm, pW, pN, pE, pS, hN', hE, hS', hW, one_mul, inv_one, mul_one, h1,
      tinv, hcomm]
    rw [endSum]
    ring
  rw [(shadow κ ξ).value_eq C hR p]
  refine (Diagram.sum_crossings_rowTangle l fun K =>
    (shadow κ ξ).weight p fun s => R (K, s)).trans ?_
  rw [Finset.sum_congr rfl fun j _ => htangle j, Finset.sum_neg_distrib,
    Fin.sum_univ_eq_sum_range (fun j => endSum (Q j) p (t j) (t (j + 1)) (shift κ ξ η)), hlen,
    sum_endSum htM (fun j => (hQ j).1) (fun j => (hQ j).2) ?_ ?_ p η]
  · rw [turningSum]
    simp only [stepValue, hbar]
    have hp : ∀ j, Points.orient p (axisPoint κ ξ (t (j + 1))) (axisPoint κ ξ (t j)) =
        pairOrientation ξ (P (j + 1)) (P j) := fun j => orient_single (hax (j + 1)) (hax j) (ξ, 0)
    simp only [hp]
    ring
  · simp only [ht, Diagram.RowGroup.cutPair_length hc]
  · have e0 : t c.length = t 0 := by simp only [ht, Diagram.RowGroup.cutPair_length hc]
    have e1 : t (c.length + 1) = t (0 + 1) := by
      simp only [ht, Diagram.RowGroup.cutPair, Nat.add_mod_left]
    have eq0 : q c.length = q 0 := by simpa using (h.periodic 0).2.2
    simp only [Q, e0, e1, eq0]

end FibredBoundary

end

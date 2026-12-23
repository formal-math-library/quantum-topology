/-
The arcs of the cable of a knot diagram are the arcs of the diagram of the parallels.
-/
import Canon.Lemmas.Diagram.CableGrid

/-!
# The arcs of the cable and the arcs of the parallels

For a placement of the cable of a code on the parallels of its knot diagram, the arc of the cable
at a dart along which a parallel leaves a crossing ends at the next crossing of that parallel.

## Main results

* `Diagram.PD.IsCablePlacement.exists_next`: the arc at an outgoing dart of the cable ends at the
  next crossing of its parallel.
-/

namespace Diagram

namespace PD

namespace IsCablePlacement

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {comp : P.Dart → Fin 1}
  {par : P.Dart → ℝ} {z : ℝ → ℝ} {ε₀ δ ε : ℝ} {k : ℕ} {Dk : PlaneDiagram k}
  {pr : (P.cable fun _ => k).Dart → ℝ}

/-- Along a parallel, in the direction of the curve, of two darts of the cable that run beside
the same dart of the code, along which the curve leaves the crossing, on the same copy, the one
with at least as many crossings of the grid between itself and the side of the grid does not
come later. -/
private theorem pr_le_of_le (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    {x y : (P.cable fun _ => k).Dart} (hd : (P.cableEquiv k x).1 = (P.cableEquiv k y).1)
    (hl : P.cableCopy o k x = P.cableCopy o k y) (ho : o.out (P.cableEquiv k x).1 = true)
    (hs : (P.cableEquiv k y).2.2 ≤ (P.cableEquiv k x).2.2) : pr x ≤ pr y := by
  rcases hs.lt_or_eq with hlt | heq
  · exact (h.pr_lt_of_lt hd hl ho hlt).le
  · have hxy : x = y :=
      cableDart_ext o hd hl (by rw [cableCopy_rot, cableCopy_rot, hd, heq])
    rw [hxy]

/-- Along a parallel, in the direction of the curve, of two darts of the cable that run beside
the same dart of the code, along which the curve arrives at the crossing, on the same copy, the
one with at least as many crossings of the grid between itself and the side of the grid does not
come earlier. -/
private theorem pr_le_of_le_of_out_eq_false (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    {x y : (P.cable fun _ => k).Dart} (hd : (P.cableEquiv k x).1 = (P.cableEquiv k y).1)
    (hl : P.cableCopy o k x = P.cableCopy o k y) (ho : o.out (P.cableEquiv k x).1 = false)
    (hs : (P.cableEquiv k y).2.2 ≤ (P.cableEquiv k x).2.2) : pr y ≤ pr x := by
  rcases hs.lt_or_eq with hlt | heq
  · exact (h.pr_lt_of_lt_of_out_eq_false hd hl ho hlt).le
  · have hxy : x = y :=
      cableDart_ext o hd hl (by rw [cableCopy_rot, cableCopy_rot, hd, heq])
    rw [hxy]

/-- **The arcs of the cable follow the parallels.**  For a placement of the cable on the
parallels of a knot diagram, let `x` be a dart of the cable that runs beside a dart of the code
along which the curve leaves its crossing.  Then the parallel of `x` runs from the place of `x`,
without meeting a crossing, to the place of the dart at the other end of the arc of `x`. -/
theorem exists_next (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (x : (P.cable fun _ => k).Dart) (hx : o.out (P.cableEquiv k x).1 = true) :
    ∃ θ > 0, SameParam (P.cableCopy o k ((P.cable fun _ => k).edge x)) (P.cableCopy o k x)
        (pr ((P.cable fun _ => k).edge x)) (pr x + θ) ∧
      ∀ t ∈ Set.Ioo 0 θ, Dk (P.cableCopy o k x) (pr x + t) ∉ Dk.crossings := by
  have hδ := h.grid.δ_pos
  have hx' := abs_lt.mp (h.abs_sub_lt x)
  by_cases hs : ((P.cableEquiv k x).2.2 : ℕ) = 0
  · -- the dart points to the side of its grid: the arc leads to the next grid
    obtain ⟨hbd, hdepth⟩ := cableEquiv_edge_of_eq_zero hs
    have hcopy := P.cableCopy_edge o k x
    have hy' := abs_lt.mp (h.abs_sub_lt ((P.cable fun _ => k).edge x))
    rw [hbd] at hy'
    obtain ⟨θ₁, hθ₁, ⟨-, m, hm⟩, hfree⟩ := h.marking.2.2.2.2.2.1 _ hx
    -- the two ends of the arc of the code are double points, hence far apart
    have hA := h.marking.isDoubleParam_rot (P.cableEquiv k x).1
    have hB : IsDoubleParam (D 0) (par (P.cableEquiv k x).1 + θ₁)
        (par (P.rot (P.edge (P.cableEquiv k x).1))) := by
      have hB' := IsDoubleParam.add_int_mul (D.periodic 0)
        (h.marking.isDoubleParam_rot (P.edge (P.cableEquiv k x).1)) (-m)
      have e : par (P.cableEquiv k x).1 + θ₁ =
          par (P.edge (P.cableEquiv k x).1) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [e]
      exact hB'
    have h3 : 3 * δ ≤ θ₁ := by
      have h3' := h.grid.separated _ _ _ _ hA hB (by linarith)
      rwa [show par (P.cableEquiv k x).1 - (par (P.cableEquiv k x).1 + θ₁) = -θ₁ by ring,
        abs_neg, abs_of_pos hθ₁] at h3'
    refine ⟨pr ((P.cable fun _ => k).edge x) - m * (2 * Real.pi) - pr x, by linarith,
      ⟨hcopy, m, by ring⟩, ?_⟩
    intro t ht hc
    obtain ⟨j, t', he, hne⟩ := Dk.exists_of_apply_mem_crossings hc
    obtain ⟨a, b, hab, ha, -⟩ := h.exists_window he hne
    rw [abs_lt] at ha
    by_cases haA : a = par (P.cableEquiv k x).1
    · -- a crossing in the grid of `x`, after `x`
      have hτ : |pr x + t - par (P.cableEquiv k x).1| < δ := by
        rw [abs_lt]
        constructor <;> linarith [ht.1]
      obtain ⟨w, hw1, hw2, -, hw4⟩ := h.exists_dart_of_apply_eq hτ he hne
      have hle := pr_le_of_le h hw1 hw2 (by rw [hw1]; exact hx)
        (by rw [Fin.le_def, hs]; exact Nat.zero_le _)
      linarith [ht.1]
    · by_cases haB : a = par (P.cableEquiv k x).1 + θ₁
      · -- a crossing in the grid at the other end of the arc, before the end of the arc
        have hτ : |pr x + t + m * (2 * Real.pi) - par (P.edge (P.cableEquiv k x).1)| < δ := by
          rw [abs_lt]
          constructor <;> linarith [ht.1]
        have he' : Dk (P.cableCopy o k x) (pr x + t + m * (2 * Real.pi)) = Dk j t' := by
          rw [← he]
          exact (Dk.periodic _).int_mul m _
        have hne' : ¬ SameParam (P.cableCopy o k x) j (pr x + t + m * (2 * Real.pi)) t' :=
          fun ⟨h1, n, hn⟩ => hne ⟨h1, n - m, by push_cast; linarith⟩
        obtain ⟨w, hw1, hw2, -, hw4⟩ := h.exists_dart_of_apply_eq hτ he' hne'
        have hle := pr_le_of_le_of_out_eq_false h (hw1.trans hbd.symm) (hw2.trans hcopy.symm)
          (by rw [hw1, o.out_edge, hx]; rfl) (by rw [Fin.le_def, hdepth]; exact Nat.zero_le _)
        linarith [ht.2]
      · -- a crossing of the code strictly inside the arc
        have h1 := h.grid.separated _ _ _ _ hab hA haA
        have h2 := h.grid.separated _ _ _ _ hab hB haB
        have h1' : 3 * δ ≤ a - par (P.cableEquiv k x).1 := by
          rcases le_abs.mp h1 with h1 | h1
          · exact h1
          · linarith [ht.1]
        have h2' : a - (par (P.cableEquiv k x).1 + θ₁) ≤ -(3 * δ) := by
          rcases le_abs.mp h2 with h2 | h2
          · linarith [ht.2]
          · linarith
        refine hfree (a - par (P.cableEquiv k x).1) ⟨by linarith, by linarith⟩ ?_
        rw [show par (P.cableEquiv k x).1 + (a - par (P.cableEquiv k x).1) = a by ring,
          Subsingleton.elim (comp (P.cableEquiv k x).1) 0]
        exact D.mem_crossings hab.1 ((isDoubleParam_iff D a b).mp hab).2
  · -- inside the grid: the arc leads to the next crossing of the grid
    obtain ⟨hbd, hdepth⟩ := cableEquiv_opp_edge_of_ne_zero hs
    have hcopy : P.cableCopy o k ((P.cable fun _ => k).opp ((P.cable fun _ => k).edge x)) =
        P.cableCopy o k x := by rw [cableCopy_opp, cableCopy_edge]
    have hpr := h.pr_opp ((P.cable fun _ => k).edge x)
    have hy' := abs_lt.mp (h.abs_sub_lt ((P.cable fun _ => k).opp ((P.cable fun _ => k).edge x)))
    rw [hbd, hpr] at hy'
    have hlt : pr x < pr ((P.cable fun _ => k).edge x) := by
      rw [← hpr]
      exact h.pr_lt_of_lt hbd.symm hcopy.symm hx (Fin.lt_def.mpr (by omega))
    refine ⟨pr ((P.cable fun _ => k).edge x) - pr x, sub_pos.mpr hlt,
      ⟨P.cableCopy_edge o k x, 0, by ring⟩, ?_⟩
    intro t ht hc
    obtain ⟨j, t', he, hne⟩ := Dk.exists_of_apply_mem_crossings hc
    have hτ : |pr x + t - par (P.cableEquiv k x).1| < δ := by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨w, hw1, hw2, -, hw4⟩ := h.exists_dart_of_apply_eq hτ he hne
    rcases lt_or_ge ((P.cableEquiv k w).2.2 : ℕ) ((P.cableEquiv k x).2.2 : ℕ) with hlt' | hge
    · -- the crossing is not before the end of the arc
      have hle := pr_le_of_le h (hbd.trans hw1.symm) (hcopy.trans hw2.symm)
        (by rw [hbd]; exact hx) (Fin.le_def.mpr (by omega))
      rw [hpr] at hle
      linarith [ht.2]
    · -- the crossing is not after `x`
      have hle := pr_le_of_le h hw1 hw2 (by rw [hw1]; exact hx) (Fin.le_def.mpr hge)
      linarith [ht.1]

end IsCablePlacement

end PD

end Diagram

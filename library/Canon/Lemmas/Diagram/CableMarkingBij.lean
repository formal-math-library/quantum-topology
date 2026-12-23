/-
The crossings of the cable of a knot diagram are the crossings of the diagram of the parallels.
-/
import Canon.Lemmas.Diagram.CableGrid

/-!
# The crossings of the cable and the crossings of the parallels

For a placement of the cable of a code on the parallels of its knot diagram, the crossings of the
cable correspond bijectively to the crossings of the plane diagram of the parallels.

## Main results

* `Diagram.PD.IsCablePlacement.bijOn`: the bijection.
-/

namespace Diagram

namespace PD

namespace IsCablePlacement

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {comp : P.Dart → Fin 1}
  {par : P.Dart → ℝ} {z : ℝ → ℝ} {ε₀ δ ε : ℝ} {k : ℕ} {Dk : PlaneDiagram k}
  {pr : (P.cable fun _ => k).Dart → ℝ}

/-- The four darts of a crossing of the cable are placed at the same point of the plane. -/
private theorem apply_dart_eq (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (x : (P.cable fun _ => k).Dart) :
    Dk (P.cableCopy o k x) (pr x) = Dk (P.cableCopy o k (x.1, 0)) (pr (x.1, 0)) := by
  obtain ⟨q, i⟩ := x
  have hf : ∀ j : ZMod 4, Dk (P.cableCopy o k (q, j)) (pr (q, j)) =
      Dk (P.cableCopy o k (q, j + 1)) (pr (q, j + 1)) := fun j => h.apply_rot (q, j)
  have h3 := hf 3
  have h2 := hf 2
  have h1 := hf 1
  fin_cases i
  · rfl
  · exact h1.trans (h2.trans h3)
  · exact h2.trans h3
  · exact h3

/-- Two parameters that differ by a multiple of the period and lie in the windows of two darts of
the code: the two darts sit at the same parameter point. -/
private theorem sameParam_of_abs_sub_lt (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    {d d' : P.Dart} {t t' : ℝ} (ht : |t - par d| < δ) (ht' : |t' - par d'| < δ) {m : ℤ}
    (hm : t - t' = m * (2 * Real.pi)) : SameParam (comp d) (comp d') (par d) (par d') := by
  refine ⟨Subsingleton.elim _ _, m, ?_⟩
  by_contra hne
  have h1 := h.marking.isDoubleParam_rot d
  have h2 := (h.marking.isDoubleParam_rot d').add_int_mul (D.periodic 0) m
  have h3 := h.grid.separated _ _ _ _ h1 h2 (fun e => hne (by linarith))
  have h4 := abs_lt.1 ht
  have h5 := abs_lt.1 ht'
  have h6 : |par d - (par d' + m * (2 * Real.pi))| < 2 * δ := by
    rw [abs_lt]
    constructor <;> linarith
  linarith [h.grid.δ_pos]

/-- Two darts with the number `0` of crossings of the cable that are placed at the same point of
the plane are equal. -/
private theorem eq_of_apply_eq_of_snd_eq_zero
    (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr) {x x' : (P.cable fun _ => k).Dart}
    (hx : x.2 = 0) (hx' : x'.2 = 0)
    (he : Dk (P.cableCopy o k x) (pr x) = Dk (P.cableCopy o k x') (pr x')) : x = x' := by
  have e := h.apply_rot x
  have hne := h.not_sameParam x
  have hb : ∀ y : (P.cable fun _ => k).Dart, ((P.cableEquiv k y).1).2 = y.2 := fun _ => rfl
  rcases Dk.sameParam_or_sameParam e he.symm hne with h1 | h1
  · obtain ⟨-, m, hm⟩ := id h1
    rcases h.marking.eq_or_eq_opp
      (sameParam_of_abs_sub_lt h (h.abs_sub_lt x') (h.abs_sub_lt x) hm) with e1 | e1
    · have e' : Dk (P.cableCopy o k ((P.cable fun _ => k).rot x'))
          (pr ((P.cable fun _ => k).rot x')) = Dk (P.cableCopy o k x) (pr x) :=
        (h.apply_rot x').symm.trans he.symm
      rcases Dk.sameParam_or_sameParam e e' hne with h2 | h2
      · exact absurd (h1.trans h2.symm) (h.not_sameParam x')
      · exact cableDart_ext o e1 h1.1.symm h2.1.symm
    · have e2 := congrArg Prod.snd e1
      rw [hb x, hx] at e2
      change (0 : ZMod 4) = ((P.cableEquiv k x').1).2 + 2 at e2
      rw [hb x', hx'] at e2
      exact absurd e2 (by decide)
  · obtain ⟨-, m, hm⟩ := h1
    have hr : ((P.cable fun _ => k).rot x).2 = 1 := by
      change x.2 + 1 = 1
      rw [hx, zero_add]
    rcases h.marking.eq_or_eq_opp
      (sameParam_of_abs_sub_lt h (h.abs_sub_lt x') (h.abs_sub_lt _) hm) with e1 | e1
    · have e2 := congrArg Prod.snd e1
      rw [hb, hr, hb x', hx'] at e2
      exact absurd e2 (by decide)
    · have e2 := congrArg Prod.snd e1
      rw [hb, hr] at e2
      change (1 : ZMod 4) = ((P.cableEquiv k x').1).2 + 2 at e2
      rw [hb x', hx'] at e2
      exact absurd e2 (by decide)

/-- **The crossings of the cable are the crossings of the parallels.**  For a placement of the
cable on the parallels of a knot diagram, sending a crossing of the cable to the point of the
plane where its dart `0` sits is a bijection onto the crossings of the diagram of the
parallels. -/
theorem bijOn (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr) :
    Set.BijOn (fun q => Dk (P.cableCopy o k (q, 0)) (pr (q, 0))) Set.univ Dk.crossings := by
  refine ⟨fun q _ => ?_, fun q _ q' _ he => ?_, fun p hp => ?_⟩
  · exact Dk.mem_crossings (h.apply_rot (q, 0)) (h.not_sameParam (q, 0))
  · exact congrArg Prod.fst (eq_of_apply_eq_of_snd_eq_zero h (x := (q, 0)) (x' := (q', 0)) rfl
      rfl he)
  · obtain ⟨i, j, s, t, h1, h2, hne⟩ := hp
    obtain ⟨a, b, hab, hsa, -⟩ := h.exists_window (h1.trans h2.symm) hne
    obtain ⟨d, n, hn⟩ := h.marking.exists_dart_of_isDoubleParam hab
    have hs : Dk i (s - n * (2 * Real.pi)) = Dk i s :=
      Dk.apply_eq_of_sameParam ⟨rfl, -n, by push_cast; ring⟩
    have hne' : ¬ SameParam i j (s - n * (2 * Real.pi)) t := by
      rintro ⟨hij, m, hm⟩
      exact hne ⟨hij, m + n, by push_cast; linarith⟩
    have hw : |s - n * (2 * Real.pi) - par d| < δ := by
      have e : s - n * (2 * Real.pi) - par d = s - a := by rw [hn]; ring
      rw [e]
      exact hsa
    obtain ⟨y, -, hy2, -, hy4⟩ := h.exists_dart_of_apply_eq hw (hs.trans (h1.trans h2.symm)) hne'
    refine ⟨y.1, Set.mem_univ _, ?_⟩
    change Dk (P.cableCopy o k (y.1, 0)) (pr (y.1, 0)) = p
    rw [← apply_dart_eq h y, hy2, hy4, hs, h1]

end IsCablePlacement

end PD

end Diagram

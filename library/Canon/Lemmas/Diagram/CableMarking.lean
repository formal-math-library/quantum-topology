/-
The cable of the code of a knot diagram is the code of the diagram of the parallels.
-/
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Diagram.CableMarkingBij
import Canon.Lemmas.Diagram.CableMarkingNext
import Canon.Lemmas.Diagram.ParallelDiagram
import Canon.Lemmas.Diagram.ParallelGrid
import Canon.Lemmas.Diagram.Presents

/-!
# The cable of a code is the code of the parallels

Let `P` be the code of a knot diagram `D`, the projection of a knot `L` in `ℝ³`.  The cable of `P`
with `k` copies, with all copies directed along `P`, is the code of the plane diagram of the
parallels of `D` at small levels `ε, 2ε, …, kε`; hence it is a diagram of the link of the `k`
push-offs of `L` along its horizontal normals.

## Main results

* `Diagram.PD.IsCablePlacement.isMarking`: a placement of the cable on the parallels is a marking.
* `Diagram.PD.IsMarking.presents_cable`: the cable of the code of a knot diagram presents the
  diagram of the parallels inside a grid.
* `Diagram.PD.Presents.exists_isDiagramOf_cable`: the cable of a code of the projection of a knot
  is a diagram of the push-off cables of the knot with small steps.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {comp : P.Dart → Fin 1}
  {par : P.Dart → ℝ} {z : ℝ → ℝ} {ε₀ δ ε : ℝ} {k : ℕ} {Dk : PlaneDiagram k}

/-- **A placement of the cable is a marking.**  Let the darts of the cable of `P` with `k` copies
be placed on the parallels of the knot diagram `D`, let a height function `z` tell the
overcrossings of `D` and of the diagram `Dk` of the parallels, and let the cable be directed
along `P`.  Then the copies of the darts and their places form a marking of `Dk` by the cable. -/
theorem IsCablePlacement.isMarking {pr : (P.cable fun _ => k).Dart → ℝ}
    (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (hover : ∀ i j s t, Dk i s = Dk j t → ¬ SameParam i j s t → (Dk.IsOver i s ↔ z t < z s))
    (hz : ∀ a b, D 0 a = D 0 b → ¬ SameParam (0 : Fin 1) 0 a b → (D.IsOver 0 a ↔ z b < z a))
    {oE : (P.cable fun _ => k).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2)) :
    (P.cable fun _ => k).IsMarking oE Dk (P.cableCopy o k) pr := by
  refine ⟨fun x => ⟨P.cableCopy_opp o k x, h.pr_opp x⟩, fun q => ⟨h.apply_rot (q, 0),
    h.not_sameParam (q, 0)⟩, fun q => ?_, fun q => ?_, h.bijOn, fun x hx => ?_, ?_⟩
  · -- the overcrossings
    have hab := h.marking.isDoubleParam_rot ((P.cableTriple (fun _ => k) q).1, 0)
    have h1 := h.marking.2.2.1 (P.cableTriple (fun _ => k) q).1
    rw [Subsingleton.elim (comp ((P.cableTriple (fun _ => k) q).1, 1)) 0] at h1
    have h2 := hz _ _ hab.1.symm ((isDoubleParam_iff D _ _).1 hab.symm).2
    have h3 := hover _ _ _ _ (h.apply_rot (q, 0)).symm
      (fun hs => h.not_sameParam (q, 0) ⟨hs.1.symm, by
        obtain ⟨m, hm⟩ := hs.2
        exact ⟨-m, by push_cast; linarith⟩⟩)
    have h4 := h.grid.height _ _ hab _ _ (h.abs_sub_lt (q, 0)) (by
      have := h.abs_sub_lt ((P.cable fun _ => k).rot (q, 0))
      rwa [cableEquiv_rot_fst] at this)
    exact h1.trans (h2.trans (h4.symm.trans h3.symm))
  · -- the signs
    rw [hoE, hoE]
    have hab := h.marking.isDoubleParam_rot ((P.cableTriple (fun _ => k) q).1, 0)
    have h1 := h.marking.out_eq_rot_iff_zero ((P.cableTriple (fun _ => k) q).1, 0)
    have h2 := h.grid.planeDet_pos _ _ hab _ _ (pr (q, 0)) (pr ((P.cable fun _ => k).rot (q, 0)))
      (h.abs_level_le (P.cableCopy o k (q, 0)))
      (h.abs_level_le (P.cableCopy o k ((P.cable fun _ => k).rot (q, 0))))
      (h.abs_sub_lt (q, 0)) (by
        have := h.abs_sub_lt ((P.cable fun _ => k).rot (q, 0))
        rwa [cableEquiv_rot_fst] at this)
    have e : ∀ j : Fin k, (Dk j : ℝ → EuclideanSpace ℝ (Fin 2)) =
        parallel (D 0) (ε * ((j : ℝ) + 1)) := fun j => funext fun t => h.apply_eq j t
    rw [← e, ← e] at h2
    exact h1.trans (pos_iff_pos_of_mul_pos h2).symm
  · -- the arcs
    exact h.exists_next x (by rw [← hx, hoE]; rfl)
  · -- the loops
    rw [loops_cable_const, h.marking.2.2.2.2.2.2]
    by_cases hc : Nonempty P.Crossing
    · obtain ⟨c⟩ := hc
      have e1 : IsEmpty {i : Fin 1 // ∀ t, D i t ∉ D.crossings} :=
        ⟨fun i => i.2 (par (c, 0)) (by
          have := h.marking.2.2.2.2.1.mapsTo (Set.mem_univ c)
          rwa [Subsingleton.elim (comp (c, 0)) i.1] at this)⟩
      have e2 : IsEmpty {i : Fin k // ∀ t, Dk i t ∉ Dk.crossings} := by
        refine ⟨fun i => ?_⟩
        obtain ⟨x, -, hx2, -⟩ := P.exists_cableDart o k (c, 0) i.1 i.1
        refine i.2 (pr x) ?_
        rw [← hx2]
        exact Dk.mem_crossings (h.apply_rot x) (h.not_sameParam x)
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty, mul_zero]
    · rw [not_nonempty_iff] at hc
      have e1 : D.crossings = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨c, -, -⟩ := h.marking.2.2.2.2.1.surjOn hp
        exact hc.elim c
      have e2 : Dk.crossings = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨q, -, -⟩ := h.bijOn.surjOn hp
        exact hc.elim (P.cableTriple (fun _ => k) q).1
      rw [e1, e2]
      simp

/-- **The cable presents the diagram of the parallels.**  Let the oriented code `P` be placed on
the knot diagram `D` by a marking, let the parallels of `D` form a grid, and let `Dk` be a plane
diagram whose curves are the parallels of `D` at the levels `ε, 2ε, …, kε` inside the grid and
whose overcrossings, like those of `D`, are told by the height function `z`.  Then the cable of
`P` with `k` copies, directed along `P`, is the code of `Dk`. -/
theorem IsMarking.presents_cable (hP : P.IsMarking o D comp par)
    (hgrid : IsParallelGrid (D 0) z ε₀ δ) (hε : 0 < ε) (hεk : ε * k ≤ ε₀)
    (hDk : ∀ j t, Dk j t = parallel (D 0) (ε * ((j : ℝ) + 1)) t)
    (hover : ∀ i j s t, Dk i s = Dk j t → ¬ SameParam i j s t → (Dk.IsOver i s ↔ z t < z s))
    (hz : ∀ a b, D 0 a = D 0 b → ¬ SameParam (0 : Fin 1) 0 a b → (D.IsOver 0 a ↔ z b < z a))
    {oE : (P.cable fun _ => k).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2)) :
    (P.cable fun _ => k).Presents oE Dk := by
  have hlev : ∀ j : Fin k, |ε * ((j : ℝ) + 1)| ≤ ε₀ := by
    intro j
    have h1 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    rw [abs_of_nonneg (mul_nonneg hε.le (by linarith))]
    exact (mul_le_mul_of_nonneg_left h2 hε.le).trans hεk
  have H : ∀ x : (P.cable fun _ => k).Dart, ∃! q : ℝ × ℝ,
      |q.1 - par (P.cableEquiv k x).1| < δ ∧ |q.2 - par (P.rot (P.cableEquiv k x).1)| < δ ∧
        parallel (D 0) (ε * ((P.cableCopy o k x : ℝ) + 1)) q.1 =
          parallel (D 0) (ε * ((P.cableCopy o k ((P.cable fun _ => k).rot x) : ℝ) + 1)) q.2 :=
    fun x => hgrid.existsUnique _ _ (hP.isDoubleParam_rot _) _ _ (hlev _) (hlev _)
  choose Y hY using fun x => (H x).exists
  have hswap : ∀ x, Y ((P.cable fun _ => k).rot x) = ((Y x).2, (Y x).1) := by
    intro x
    refine (H ((P.cable fun _ => k).rot x)).unique (hY _) ⟨?_, ?_, ?_⟩
    · rw [cableEquiv_rot_fst]
      exact (hY x).2.1
    · have e : P.rot (P.cableEquiv k ((P.cable fun _ => k).rot x)).1 =
          P.opp (P.cableEquiv k x).1 := by
        rw [cableEquiv_rot_fst]
        exact Prod.ext rfl ((add_assoc _ 1 1).trans (congrArg _ one_add_one_eq_two))
      rw [e, (hP.1 _).2]
      exact (hY x).1
    · have e : (P.cable fun _ => k).rot ((P.cable fun _ => k).rot x) =
          (P.cable fun _ => k).opp x :=
        Prod.ext rfl ((add_assoc _ 1 1).trans (congrArg _ one_add_one_eq_two))
      rw [e, cableCopy_opp]
      exact (hY x).2.2.symm
  refine ⟨P.cableCopy o k, fun x => (Y x).1, IsCablePlacement.isMarking (z := z) (ε₀ := ε₀)
    (δ := δ) (ε := ε) (comp := comp) (par := par) ?_ hover hz hoE⟩
  refine ⟨hP, hgrid, hε, hεk, hDk, fun x => (hY x).1, fun x => ?_⟩
  rw [hDk, hDk, hswap]
  exact (hY x).2.2

/-- **The cable of a code is a diagram of the push-off cable.**  Let the oriented code `P` be the
code of the knot diagram `D`, the vertical projection of the knot `L` in `ℝ³`.  Then for every
small step `ε > 0` the cable of `P` with `k` copies, directed along `P`, is a diagram of every
link that consists of the `k` push-offs of `L` along its horizontal normals at the levels
`ε, 2ε, …, kε`. -/
theorem Presents.exists_isDiagramOf_cable
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P.Presents o D) (hD : D.IsProjectionOf L) (k : ℕ)
    {oE : (P.cable fun _ => k).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2)) :
    ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ →
      ∀ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        (horizontalFramed L hD.deriv_horizontal).IsPushoffCable ε C →
          (P.cable fun _ => k).IsDiagramOf oE C := by
  obtain ⟨comp, par, hm⟩ := hP
  have hzc : Continuous fun t => L 0 t 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (L.contDiff 0).continuous
  have hzper : Function.Periodic (fun t => L 0 t 2) (2 * Real.pi) := fun t => by
    show L 0 (t + 2 * Real.pi) 2 = L 0 t 2
    rw [L.periodic 0 t]
  have hz : ∀ a b, D 0 a = D 0 b → ¬ SameParam (0 : Fin 1) 0 a b →
      (D.IsOver 0 a ↔ L 0 b 2 < L 0 a 2) := fun a b => hD.2 0 0 a b
  have hzne : ∀ a b, IsDoubleParam (D 0) a b → L 0 a 2 ≠ L 0 b 2 := by
    intro a b hab heq
    have hne := ((isDoubleParam_iff D _ _).1 hab).2
    have hne' := ((isDoubleParam_iff D _ _).1 hab.symm).2
    have h1 := hz a b hab.1 hne
    have h2 := hz b a hab.1.symm hne'
    have h3 := D.isOver_xor hab.1 hne
    rw [heq] at h1
    rw [heq] at h2
    exact (lt_irrefl _) (h1.1 (h3.2 fun hb => lt_irrefl _ (h2.1 hb)))
  obtain ⟨ε₀, δ, hgrid⟩ := D.exists_isParallelGrid hzc hzper hzne
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨ε₀ / (k + 1), div_pos hgrid.ε_pos hk, fun ε hε hle C hC => ?_⟩
  have hεk : ε * k ≤ ε₀ := by
    have h1 : ε * (k + 1) ≤ ε₀ := by rwa [le_div_iff₀ hk] at hle
    nlinarith
  obtain ⟨Dk, hDk, hproj⟩ := hD.exists_parallelDiagram hgrid hε hεk hC
  have hC2 : ∀ (j : Fin k) (t : ℝ), C j t 2 = L 0 t 2 := by
    intro j t
    rw [hC j t]
    show (L 0 t + (ε * ((j : ℝ) + 1)) • leftNormal (deriv (L 0) t)) 2 = L 0 t 2
    simp
  have hover : ∀ i j s t, Dk i s = Dk j t → ¬ SameParam i j s t →
      (Dk.IsOver i s ↔ L 0 t 2 < L 0 s 2) := by
    intro i j s t he hne
    rw [← hC2 j t, ← hC2 i s]
    exact hproj.2 i j s t he hne
  exact ⟨Dk, hm.presents_cable hgrid hε hεk hDk hover hz hoE, hproj.isDiagramOf⟩

end PD

end Diagram

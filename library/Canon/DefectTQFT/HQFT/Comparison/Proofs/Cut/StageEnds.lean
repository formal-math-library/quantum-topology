/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Book
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.RowLabels
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookVertices

/-!
# The degrees of the stages by the two ends of a cut book

A side of a triangle of a stage between points of the boundary can be pushed down to the start of
the cut book, or up to its end, through the intervals over its points.  So its degree is that of
the side at the start, and of its image under the monodromy read at the end.  In the turned book
the stage after the first turn is the row at the start.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsCutMap.stageDegree_front`, `stageDegree_back`: a
  side at the two ends.
* `DefectTQFT.SurgeryHQFT.OpenBook.stageDegree_row`: the row at the start.
-/

open Set Function Topology
open DefectTQFT.SurgeryHQFT (PathDegree)

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {R : Set (page n)} {d : C(page n, ℝ)}
  {H : C(Icc (0 : ℝ) 1 × page n, page n)} {G : Type w'} [Group G]
  (ρ : PathDegree (CutBook w R) G)

/-- The inclusion of the squeezed book in the cut book. -/
abbrev squeezedIncl (w : List (Fin (n - 1) × Bool)) (R : Set (page n)) (d : C(page n, ℝ))
    (H : C(Icc (0 : ℝ) 1 × page n, page n)) :
    C(range ((cutQuot w R).comp ((timeLift w d).comp (isotopyMap H))), CutBook w R) :=
  ⟨Subtype.val, continuous_subtype_val⟩

namespace Layering.IsCutMap

variable {M : Type} [TopologicalSpace M]
  {L : Layering (page n) (innerPage n) fun p => pageMonodromy w (H (1, p))} {S : Set (Fin L.size)}
  {f : C(page n × Icc (0 : ℝ) 1, M)} (hg : L.IsCutMap S f (cutBookMap w R d H))
  (hf : IsBookMap (innerPage n) (fun p => pageMonodromy w (H (1, p))) f)

/-- **A side between points of the boundary has one degree at all times.** -/
theorem stageDegree_time {k : ℕ} {i : Fin L.size} {a b : Fin 3}
    (hx : L.tri k i (stdSimplex.vertex a) ∉ innerPage n)
    (hy : L.tri k i (stdSimplex.vertex b) ∉ innerPage n) (t : Icc (0 : ℝ) 1) {u v : CutBook w R}
    (p : Path u v)
    (hp : ∀ s, p s = squeezedIncl w R d H (cutBookMap w R d H (L.tri k i (edgeCurve a b s), t))) :
    hg.stageDegree hf (ρ.comap (squeezedIncl w R d H)) k i a b = ρ.deg p := by
  let c : C(unitInterval, page n) := (L.tri k i).comp ⟨edgeCurve a b, map_continuous _⟩
  have hc₀ : c 0 ∉ innerPage n := by simpa [c] using hx
  have hc₁ : c 1 ∉ innerPage n := by simpa [c] using hy
  let τ : unitInterval × unitInterval → Icc (0 : ℝ) 1 := fun y =>
    projIcc 0 1 zero_le_one ((1 - (y.2 : ℝ)) * L.stageHeight k (c y.1) + y.2 * t)
  let K : C(unitInterval × unitInterval, CutBook w R) :=
    ⟨fun y => squeezedIncl w R d H (cutBookMap w R d H (c y.1, τ y)),
      (map_continuous _).comp (continuous_of_collapse hf.isOpen hg.collapse
        (c.comp ⟨Prod.fst, continuous_fst⟩) (continuous_projIcc.comp_continuousOn
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousOn.mul
            (((L.height_continuousOn _ (min_le_right k L.flips)).comp
              (c.continuous.comp continuous_fst).continuousOn fun _ h => h))).add
            ((continuous_subtype_val.comp continuous_snd).continuousOn.mul continuousOn_const))))⟩
  let left : Path (K (0, 0)) (K (0, 1)) := ⟨⟨fun r => K (0, r), by fun_prop⟩, rfl, rfl⟩
  let right : Path (K (1, 0)) (K (1, 1)) := ⟨⟨fun r => K (1, r), by fun_prop⟩, rfl, rfl⟩
  let bot : Path (K (0, 0)) (K (1, 0)) := ⟨⟨fun s => K (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path (K (0, 1)) (K (1, 1)) := ⟨⟨fun s => K (s, 1), by fun_prop⟩, rfl, rfl⟩
  have key := ρ.deg_square K bot right left top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  rw [ρ.deg_eq_one_of_const left fun _ =>
      congrArg (squeezedIncl w R d H) (hg.collapse _ hc₀ _ _),
    ρ.deg_eq_one_of_const right fun _ =>
      congrArg (squeezedIncl w R d H) (hg.collapse _ hc₁ _ _), mul_one, one_mul] at key
  rw [Layering.IsCutMap.stageDegree, PathDegree.comap_deg]
  refine ((ρ.deg_eq_of_apply_eq _ bot fun s => ?_).trans key).trans
    (ρ.deg_eq_of_apply_eq top p fun s => ((congrArg (fun z => squeezedIncl w R d H
      (cutBookMap w R d H (c s, z))) ?_)).trans (hp s).symm)
  · show squeezedIncl w R d H (cutBookMap w R d H (c s, L.stageHeight k (c s))) = _
    exact congrArg (fun z => squeezedIncl w R d H (cutBookMap w R d H (c s, z)))
      (by simp [τ, projIcc_val])
  · simp [τ, projIcc_val]

/-- **A side between points of the boundary is the side at the start.** -/
theorem stageDegree_front (hH₀ : ∀ p, H (0, p) = p) {k : ℕ} {i : Fin L.size} {a b : Fin 3}
    (hx : L.tri k i (stdSimplex.vertex a) ∉ innerPage n)
    (hy : L.tri k i (stdSimplex.vertex b) ∉ innerPage n) {x y : punctured n} (γ : Path x y)
    (hγ : ∀ s, (γ s : ℂ) = (L.tri k i (edgeCurve a b s) : ℂ)) :
    hg.stageDegree hf (ρ.comap (squeezedIncl w R d H)) k i a b =
      (ρ.comap (pageFront w R)).deg γ := by
  let z : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let p : Path _ _ := (edgeCurve a b).map (f := fun q =>
    squeezedIncl w R d H (cutBookMap w R d H (L.tri k i q, z))) (by fun_prop)
  refine (hg.stageDegree_time ρ hf hx hy z p fun _ => rfl).trans ?_
  have hγ' : ∀ s, (γ s : ℂ) ∈ page n := fun s => (hγ s).symm ▸ (L.tri k i (edgeCurve a b s)).2
  refine deg_time_eq ρ γ hγ' ?_ ?_
    (ContinuousMap.snd.comp ((timeLift w d).comp
      (((L.tri k i).comp ⟨edgeCurve a b, map_continuous _⟩).prodMk (ContinuousMap.const _ z))))
    p fun s => ?_
  · have e : (⟨γ 0, hγ' 0⟩ : page n) = L.tri k i (stdSimplex.vertex a) :=
      Subtype.ext ((hγ 0).trans (by rw [(edgeCurve a b).source]))
    simpa [← e] using hx
  · have e : (⟨γ 1, hγ' 1⟩ : page n) = L.tri k i (stdSimplex.vertex b) :=
      Subtype.ext ((hγ 1).trans (by rw [(edgeCurve a b).target]))
    simpa [← e] using hy
  · show cutQuot w R (timeLift w d (H (z, L.tri k i (edgeCurve a b s)), z)) = _
    rw [show H (z, L.tri k i (edgeCurve a b s)) = _ from hH₀ _]
    exact congrArg (cutQuot w R) (Prod.ext (Subtype.ext (hγ s).symm) rfl)

/-- **A side between points of the boundary is its image at the end.** -/
theorem stageDegree_back (hfix : ∀ t, ∀ p ∉ innerPage n, H (t, p) = p) {k : ℕ} {i : Fin L.size}
    {a b : Fin 3} (hx : L.tri k i (stdSimplex.vertex a) ∉ innerPage n)
    (hy : L.tri k i (stdSimplex.vertex b) ∉ innerPage n) {x y : punctured n} (γ : Path x y)
    (hγ : ∀ s, (γ s : ℂ) =
      (pageMonodromy w (H (1, L.tri k i (edgeCurve a b s))) : ℂ)) :
    hg.stageDegree hf (ρ.comap (squeezedIncl w R d H)) k i a b =
      (ρ.comap (pageBack w R)).deg γ := by
  let z : Icc (0 : ℝ) 1 := 1
  let p : Path _ _ := (edgeCurve a b).map (f := fun q =>
    squeezedIncl w R d H (cutBookMap w R d H (L.tri k i q, z))) (by fun_prop)
  refine (hg.stageDegree_time ρ hf hx hy z p fun _ => rfl).trans ?_
  rw [PathDegree.comap_deg]
  let c : C(unitInterval, page n) :=
    ⟨fun s => H (z, L.tri k i (edgeCurve a b s)), by fun_prop⟩
  refine deg_time_square ρ c
    (ContinuousMap.snd.comp ((timeLift w d).comp (c.prodMk (ContinuousMap.const _ z))))
    (ContinuousMap.const _ ⟨1, zero_le_one, le_rfl⟩) ?_ ?_ p _ (fun s => rfl) fun s => ?_
  · show H (z, L.tri k i (edgeCurve a b 0)) ∉ _
    rw [(edgeCurve a b).source, hfix _ _ hx]
    exact hx
  · show H (z, L.tri k i (edgeCurve a b 1)) ∉ _
    rw [(edgeCurve a b).target, hfix _ _ hy]
    exact hy
  · have e : toPage n (γ s) = pageMonodromy w (c s) :=
      Subtype.ext ((toPage_of_mem ((hγ s).symm ▸ (pageMonodromy w _).2)).trans (hγ s))
    show cutQuot w R ((pageMonodromyHomeo w).symm (toPage n (γ s)), _) = cutQuot w R (c s, _)
    rw [e, show (pageMonodromyHomeo w).symm (pageMonodromy w (c s)) = c s from
      (pageMonodromyHomeo w).symm_apply_apply _]
    rfl

end Layering.IsCutMap

open Stages

variable {S : Set (Fin (turnedLayering w).size)}
  (hg : (turnedLayering w).IsCutMap S (turnedBook w) (cutBookMap w R d (bookSchedule w).isotopy))

/-- **The stage after the first turn is the row at the start.** -/
theorem stageDegree_row (x : Index n) (a b : Fin 3) :
    hg.stageDegree (isBookMap_turnedBook w)
        (ρ.comap (squeezedIncl w R d (bookSchedule w).isotopy)) (n + 1) (number n x) a b =
      (ρ.comap (pageFront w R)).deg (rowPath w x a b) := by
  have e : (turnedLayering w).tri (n + 1) (number n x) = (bookSchedule w).tri 0 (number n x) :=
    ((turnFlips w).stage_middle (bookHomeomorph w) (k := 0) (Nat.zero_le _) (number n x)).1
  have hv : ∀ l, (turnedLayering w).tri (n + 1) (number n x) (stdSimplex.vertex l) ∉ innerPage n :=
    fun l => by
      rw [e]
      exact (exists_tri_vertex w (Nat.zero_le _) _ l).choose_spec.2
  refine hg.stageDegree_front ρ _ (bookSchedule w).isFixedIsotopy_isotopy.apply_zero (hv a) (hv b)
    (rowPath w x a b) fun s => ?_
  rw [e]
  rfl

end DefectTQFT.SurgeryHQFT.OpenBook

end

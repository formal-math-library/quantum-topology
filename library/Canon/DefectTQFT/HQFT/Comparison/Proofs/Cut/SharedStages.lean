/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedTrace

/-!
# One label at every middle of the stages of a cut book

In a run of colourings of the stages of a cut book that weighs, with ends that agree at the cut,
sides of triangles of any stages with one middle in the cut book have one label.  So the two ends
of the state sum of a cut book may be taken with one label at every middle of their sides.

## Main definitions

* `FieldTheoryResults.CutBook.SharedEnds`: one label at every middle of the sides of the two ends.

## Main results

* `FieldTheoryResults.CutBook.label_eq_of_run`: one label at every middle along a run.
* `FieldTheoryResults.CutBook.systemSumWith_cutSystem_shared`,
  `FieldTheoryResults.CutBook.systemSumWith_turned_shared`: the sums over such ends.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open FieldTheoryResults.RimSystem
open StateSum (TetWeights stepSum)

variable {Y M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]

section Run

variable [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {S : Set (Fin L.size)}
  {f : C(Y × Icc (0 : ℝ) 1, M)} {g : C(Y × Icc (0 : ℝ) 1, N)} (hf : IsBookMap U μ f)
  (hg : L.IsCutMap S f g) {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀)
  (dim : I → K)

/-- **One label at every middle along a run that weighs.** -/
theorem label_eq_of_run (hgl : (L.system hf).IsGlued)
    {C : Fin (L.flips + 1) → Fin L.size → (Fin 3 → I) × I₀}
    (hclose : ∀ i, i ∉ S → C (Fin.last L.flips) i = C 0 (L.closing i))
    (hends : EndsAgree hf hg (fun i => C (Fin.last L.flips) i) fun i => C 0 (L.closing i))
    (hne : ∀ k, L.transfer (L.flipWeight gp gn dim) k (C k.castSucc) (C k.succ) ≠ 0)
    (k k' : Fin (L.flips + 1)) {i i' : Fin L.size} {m m' : Fin 3}
    (e : cutSide hf hg k i m = cutSide hf hg k' i' m') : (C k i).1 m = (C k' i').1 m' := by
  have hc : IsCutColouring L S C := ⟨fun j i hi => by
    by_contra h
    exact hne j (if_neg fun h' => h (h' i hi)), hclose⟩
  set T := Layering.cutSystem hf hg
  set φ := L.ofStages C
  have hφ : ∀ a b, T.mate a = some b → φ a = φ b := fun a b hab => by
    obtain ⟨ha, rfl⟩ := Layering.cutMate_eq_some hab
    exact (agreesOffCut_ofStages hc a ha).symm
  have hsides : ∀ j, SidesAgree fun l => φ (j, l) := fun j => by
    by_contra h
    refine hne j (((if_pos (hc.1 j)).trans (congrArg (L.flipWeight gp gn dim j)
      (funext fun l => (L.ofStages_flip C j l).symm))).trans (if_neg h))
  have hrim : RimAgree T φ := (rimAgree_iff_endsAgree hf hg φ).2 <| by
    simpa only [φ, ofStages_lastFace hc, ofStages_firstFace hc] using hends
  have hcen := (centresAgree_iff_rimAgree hφ hsides
    (Layering.isGluedOffRim_cutSystem hf hg hgl)).2 hrim
  rw [← ofStages_atSide hc (k := k) (Or.inl (atStage_sideFace L k i)),
    ← ofStages_atSide hc (k := k') (Or.inl (atStage_sideFace L k' i'))]
  exact (hsides _ _ m).trans ((hcen
    (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove m Fin.zero_lt_one))
    (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove m' Fin.zero_lt_one)) e).trans
      (hsides _ _ m').symm)

/-- **The two ends give one label to all their sides with one middle.** -/
def SharedEnds (σ τ : Fin L.size → (Fin 3 → I) × I₀) : Prop :=
  ∀ (b b' : Bool) i i' (m m' : Fin 3),
    cutSide hf hg (bif b then L.flips else 0) i m =
        cutSide hf hg (bif b' then L.flips else 0) i' m' →
      ((bif b then τ else σ) i).1 m = ((bif b' then τ else σ) i').1 m'

variable {G : Type w'} [Group G] (ρ : PathDegree N G) (col : G → Finset I)
  (st : I → I → I → Finset I₀) (c : K) {ζ : Type*} [Nonempty I] [Nonempty I₀] [Fintype ζ]

/-- **The state sum of a cut book over ends with one label at every middle.** -/
theorem systemSumWith_cutSystem_shared (hgl : (L.system hf).IsGlued) {e : ζ → N}
    (he : Injective e)
    (hE : ∀ p, (∃ z, e z = p) ↔ p ∈ (Layering.cutSystem hf hg).edgeCentres ∧
      ∀ k, (Layering.cutSystem hf hg).edgeCentre k (L.order k 0) (L.order k 2) ≠ p)
    (Ψ : (S → (Fin 3 → I) × I₀) → (S → (Fin 3 → I) × I₀) → K) :
    systemSumWith ρ (Layering.cutSystem hf hg) gp gn col st dim c
        (fun χ s => Ψ (fun i => centreColour (Layering.cutSystem hf hg) χ s (lastFace L i))
          fun i => centreColour (Layering.cutSystem hf hg) χ s (firstFace L i)) =
      c⁻¹ ^ (Layering.cutSystem hf hg).vertexPoints.card *
        ∑ β ∈ Fintype.piFinset
            (fun z => col (colourDeg ρ (Layering.cutSystem hf hg) (e z))),
          (∏ z, dim (β z)) *
            ∑ C ∈ (Fintype.piFinset fun k : Fin (L.flips + 1) =>
                  Fintype.piFinset fun i => cutColours hf hg ρ col st e β k i).filter
                (fun C => (∀ i, i ∉ S → C (Fin.last L.flips) i = C 0 (L.closing i)) ∧
                  EndsAgree hf hg (fun i => C (Fin.last L.flips) i) fun i => C 0 (L.closing i)),
              (if SharedEnds hf hg (C 0) (C (Fin.last L.flips)) then
                  Ψ (fun i => C (Fin.last L.flips) i) (fun i => C 0 (L.closing i)) else 0) *
                ∏ k, L.transfer (L.flipWeight gp gn dim) k (C k.castSucc) (C k.succ) := by
  refine (systemSumWith_cutSystem hf hg ρ gp gn col st dim c hgl he hE Ψ).trans
    (congrArg _ (Finset.sum_congr rfl fun β _ => congrArg _ (Finset.sum_congr rfl fun C hC => ?_)))
  obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hC
  by_cases hp : ∏ k, L.transfer (L.flipWeight gp gn dim) k (C k.castSucc) (C k.succ) = 0
  · rw [hp, mul_zero, mul_zero]
  · refine congrArg (· * _) (if_pos fun b b' i i' m m' e => ?_).symm
    have hne := fun k => Finset.prod_ne_zero_iff.1 hp k (Finset.mem_univ k)
    have := label_eq_of_run hf hg gp gn dim hgl h₁ h₂ hne (bif b then Fin.last L.flips else 0)
      (bif b' then Fin.last L.flips else 0) (i := i) (i' := i') (m := m) (m' := m')
      (by cases b <;> cases b' <;> exact e)
    cases b <;> cases b' <;> exact this

end Run

section Turned

variable [MetricSpace Y] {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {m : ℕ}
  (F : L.FirstFlips m) (cover : ∀ p, ∃ i q, L.tri 0 i q = p) (e : Y ≃ₜ Y)
  (he : ∀ p, μ p = e p) (hU : ∀ p, e p ∈ U ↔ p ∈ U)
  {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀) (dim : I → K)
  {S : Set (Fin (F.layering cover e he hU).size)} {f : C(Y × Icc (0 : ℝ) 1, M)} {g :
    C(Y × Icc (0 : ℝ) 1, N)}
  (hf : IsBookMap U μ f) (hg : (F.layering cover e he hU).IsCutMap S f g)
  {G : Type w'} [Group G] (ρ : PathDegree N G) (col : G → Finset I)
  (st : I → I → I → Finset I₀) (c : K) {ζ : Type*}
  [Nonempty I] [Nonempty I₀] [Fintype ζ]

/-- **The turned cut sum over ends with one label at every middle.** -/
theorem systemSumWith_turned_shared (hgl : ((F.layering cover e he hU).system hf).IsGlued)
    {ez : ζ → N} (hez : Injective ez)
    (hE : ∀ p, (∃ z, ez z = p) ↔ p ∈ (Layering.cutSystem hf hg).edgeCentres ∧
      ∀ k, (Layering.cutSystem hf hg).edgeCentre k ((F.layering cover e he hU).order k 0)
        ((F.layering cover e he hU).order k 2) ≠ p)
    (Ψ : (S → (Fin 3 → I) × I₀) → (S → (Fin 3 → I) × I₀) → K) :
    systemSumWith ρ (Layering.cutSystem hf hg) gp gn col st dim c
        (fun χ s => Ψ (fun i => centreColour (Layering.cutSystem hf hg) χ s (lastFace
          (F.layering cover e he hU) i))
          fun i => centreColour (Layering.cutSystem hf hg) χ s (firstFace
            (F.layering cover e he hU) i)) =
      c⁻¹ ^ (Layering.cutSystem hf hg).vertexPoints.card *
        ∑ β ∈ Fintype.piFinset
            (fun z => col (colourDeg ρ (Layering.cutSystem hf hg) (ez z))),
          (∏ z, dim (β z)) *
            ∑ σ ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β 0),
            ∑ τ ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β (m + L.flips + m)),
              (if ((∀ i, i ∉ S → τ i = σ ((F.layering cover e he hU).closing i)) ∧
                  EndsAgree hf hg (fun i => τ i) (fun i => σ
                    ((F.layering cover e he hU).closing i))) ∧ SharedEnds hf hg σ τ then
                Ψ (fun i => τ i) (fun i => σ ((F.layering cover e he hU).closing i)) else 0) *
              ∑ x ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β m),
              ∑ y ∈ Fintype.piFinset (cutColours hf hg ρ col st ez β (m + L.flips)),
                turnStep F cover e he hU gp gn dim σ x *
                  stepSum (fun j => Fintype.piFinset (cutColours hf hg ρ col st ez β (m + j)))
                    (L.stepAt (L.flipWeight gp gn dim)) 0 L.flips x y *
                  turnBackStep F cover e he hU gp gn dim y τ := by
  refine (systemSumWith_cutSystem_shared hf hg gp gn dim ρ col st c hgl hez hE Ψ).trans
    (congrArg _ (Finset.sum_congr rfl fun β _ => congrArg _ ?_))
  refine Eq.trans ?_ (sum_turnedRuns F cover e he hU gp gn dim
    (cutColours hf hg ρ col st ez β) (cutColours_succ F cover e he hU hf hg ρ col st ez β)
    fun σ τ => if ((∀ i, i ∉ S → τ i = σ ((F.layering cover e he hU).closing i)) ∧
        EndsAgree hf hg (fun i => τ i) (fun i => σ ((F.layering cover e he hU).closing i))) ∧
        SharedEnds hf hg σ τ then
      Ψ (fun i => τ i) (fun i => σ ((F.layering cover e he hU).closing i)) else 0)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [ite_and]
  split_ifs <;> simp_all

end Turned

end FieldTheoryResults.CutBook

end

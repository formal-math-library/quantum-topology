/-
The run of tropical mutations of a flip.
-/
import Canon.Lemmas.Cluster.FlipTropicalSeed
import Mathlib.Data.Finset.Basic

/-!
# The run of tropical mutations of a flip

Given an embedding `v` of the vertices of an `m`-triangulated quadrilateral into the vertices of
a seed, whose inner ones pair only with the quadrilateral, the mutations of the flip are green;
their arguments are the segments `Cluster.FlipSeed.stepVector`, and they lead to the seed
`Cluster.FlipSeed.after` inside the quadrilateral and change nothing outside it.

* `Cluster.FlipSeed.IsFlipSequence`: a list of centres for each step.
* `Cluster.FlipSeed.seedAfter_flip`: the arguments and the final seed of a flip.
-/

namespace Cluster

namespace FlipSeed

variable {ι L : Type*} [DecidableEq ι] [AddCommGroup L] (ω : L →+ L →+ ℤ)

/-- `f i` lists, once each and in some order, the centres of step `i + 1` of the flip. -/
def IsFlipSequence (m : ℤ) (f : ℕ → List (ℤ × ℤ)) : Prop :=
  ∀ i : ℕ, ((i : ℤ) + 1 ≤ m - 1) → (f i).Nodup ∧ ∀ p, p ∈ f i ↔ InStep m ((i : ℤ) + 1) p

/-- A centre is a vertex of the quadrilateral. -/
theorem inQuad_of_inStep {m i : ℤ} {p : ℤ × ℤ} (h : InStep m i p) : InQuad m p := by
  simp only [InStep, InQuad] at *
  omega

variable {ω} {m : ℤ}

/-- The first `j` steps of a flip: their arguments, and the seed that they lead to. -/
theorem seedAfter_flip (hω : ∀ a b, ω a b = -ω b a) (c : ι → L) (v : ℤ × ℤ → ι)
    (hv : Set.InjOn v {p | InQuad m p}) (hq : IsQuadSeed ω (c ∘ v) m)
    (hout : ∀ z, (∀ p, InQuad m p → v p ≠ z) → ∀ u, IsInner m u → ω (c (v u)) (c z) = 0)
    {f : ℕ → List (ℤ × ℤ)} (hf : IsFlipSequence m f) (j : ℕ) (hj : (j : ℤ) ≤ m - 1) :
    GreenRun.args ω c (((List.range j).flatMap f).map v) =
        (List.range j).flatMap (fun i => (f i).map (stepVector (c ∘ v) ((i : ℤ) + 1))) ∧
      (∀ p, InQuad m p → GreenRun.seedAfter ω c (((List.range j).flatMap f).map v) (v p) =
        after (c ∘ v) m j p) ∧
      ∀ z, (∀ p, InQuad m p → v p ≠ z) →
        GreenRun.seedAfter ω c (((List.range j).flatMap f).map v) z = c z := by
  induction j with
  | zero =>
    refine ⟨rfl, fun p hp => ?_, fun z _ => rfl⟩
    obtain ⟨σ, x⟩ := p
    simp only [InQuad] at hp
    simp only [List.range_zero, List.flatMap_nil, List.map_nil, GreenRun.seedAfter_nil,
      Nat.cast_zero, after, afterData]
    rcases (by omega : (0 < x ∨ x < -0) ∨ x = 0) with h | rfl
    · rw [if_pos h]
      simp [value, segment]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [value, segment]
  | succ j ih =>
    obtain ⟨ha, hin, hz⟩ := ih (by omega)
    obtain ⟨hn, hmem⟩ := hf j (by omega)
    have hj1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
    set l := ((List.range j).flatMap f).map v with hl
    set c' := GreenRun.seedAfter ω c l with hc'
    set e := c ∘ v with he
    have hS : ∀ k ∈ f j, c' (v k) = stepVector e ((j : ℤ) + 1) k := fun k hk => by
      rw [hin k (inQuad_of_inStep ((hmem k).1 hk)),
        after_of_inStep e ((hmem k).1 hk)]
    have harr : ∀ k ∈ f j, ∀ p, InQuad m p → GreenRun.arrows ω c' (v k) (v p) =
        ind (p.1 = k.1 ∧ (p.2 = k.2 - 1 ∨ p.2 = k.2 + 1)) := fun k hk p hp => by
      rw [GreenRun.arrows, hS k hk, hin p hp]
      exact arrows_after hq (by omega) (by omega) ((hmem k).1 hk) hp
    have hskew : ∀ a b, (max 0 (ω a b) / 2 = 0 ∧ max 0 (ω b a) / 2 = 0) → |ω a b| ≤ 1 :=
      fun a b h => by rw [hω b a] at h; rw [abs_le]; omega
    have heven : ∀ k ∈ f j, ∀ p, InQuad m p → 2 ∣ ω (c' (v k)) (c' (v p)) := fun k hk p hp => by
      rw [hS k hk, hin p hp, after, form_stepVector_value hq (by omega) ((hmem k).1 hk) _ _
        fun t ht => inQuad_afterData (by omega) (by omega) hp ht]
      exact ⟨_, rfl⟩
    have hnm : (((f j).map v)).Nodup :=
      hn.map_on fun a ha b hb h =>
        hv (inQuad_of_inStep ((hmem a).1 ha)) (inQuad_of_inStep ((hmem b).1 hb)) h
    have ho : ∀ a ∈ (f j).map v, ∀ b ∈ (f j).map v, ω (c' a) (c' b) = 0 := by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have hA := (hmem a).1 ha
      have hB := (hmem b).1 hb
      have h1 := harr a ha b (inQuad_of_inStep hB)
      have h2 := harr b hb a (inQuad_of_inStep hA)
      simp only [InStep] at hA hB
      rw [ind, if_neg (by omega), GreenRun.arrows] at h1 h2
      have h3 := abs_le.1 (hskew _ _ ⟨h1, h2⟩)
      have h4 := heven a ha b (inQuad_of_inStep ((hmem b).1 hb))
      omega
    obtain ⟨h1, h2⟩ := GreenRun.seedAfter_of_orthogonal ω hnm ho
    have hsplit : ((List.range (j + 1)).flatMap f).map v = l ++ (f j).map v := by
      simp [List.range_succ, hl]
    rw [hsplit, GreenRun.args_append, ha, GreenRun.seedAfter_append, ← hc', h1]
    refine ⟨?_, fun p hp => ?_, fun z hz' => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_map]
      exact congrArg _ (List.map_congr_left hS)
    · rw [h2 (v p)]
      by_cases hps : InStep m ((j : ℤ) + 1) p
      · rw [if_pos (List.mem_map.2 ⟨p, (hmem p).2 hps, rfl⟩), hS p ((hmem p).2 hps), hj1,
          after_succ_of_inStep e hps]
      · have hnot : v p ∉ (f j).map v := fun h => by
          obtain ⟨k, hk, hkp⟩ := List.mem_map.1 h
          exact hps (hv (inQuad_of_inStep ((hmem k).1 hk)) hp hkp ▸ (hmem k).1 hk)
        rw [if_neg hnot, hin p hp, hj1, after_succ (by omega) (by omega) hp hps, List.map_map]
        congr 1
        rw [List.map_congr_left (g := fun k =>
          (if k = (p.1, p.2 - 1) then stepVector e ((j : ℤ) + 1) k else 0) +
            (if k = (p.1, p.2 + 1) then stepVector e ((j : ℤ) + 1) k else 0)) ?_,
          ← List.sum_toFinset _ hn, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        · simp only [List.mem_toFinset, hmem, ind, ite_smul, one_smul, zero_smul]
        · intro k hk
          simp only [Function.comp_apply, harr k hk p hp, hS k hk, ind, Prod.ext_iff, ite_smul,
            one_smul, zero_smul]
          split_ifs <;> first | (exfalso; omega) | simp
    · have hnot : z ∉ (f j).map v := fun h => by
        obtain ⟨k, hk, hkp⟩ := List.mem_map.1 h
        exact hz' k (inQuad_of_inStep ((hmem k).1 hk)) hkp
      rw [h2 z, if_neg hnot, hz z hz', add_eq_left]
      refine List.sum_eq_zero fun x hx => ?_
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      have hk' := (hmem k).1 hk
      have h0 : ω (stepVector e ((j : ℤ) + 1) k) (c z) = 0 := by
        simp only [stepVector, segment, map_sum, AddMonoidHom.finsetSum_apply]
        refine Finset.sum_eq_zero fun t ht => hout z hz' _ ?_
        simp only [InStep, IsInner, Finset.mem_range] at *
        omega
      simp [GreenRun.arrows, hS k hk, hz z hz', h0]

end FlipSeed

end Cluster

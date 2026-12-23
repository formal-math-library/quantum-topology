/-
Sums and composites of differential operators given by iterated commutators.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Chart

/-!
# The calculus of differential operators

An operator of order `r` has every higher order, the commutator with a function lowers the order
by one, sums keep the order and the orders of composites add.

## Main results

* `BVTheory.IsDiffOpOfOrder.mono`, `BVTheory.IsDiffOpOfOrder.add`
* `BVTheory.IsDiffOpOfOrder.comp`
-/

open scoped Manifold ContDiff
open Filter Set

noncomputable section

namespace BVTheory

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Iterated commutators on smooth maps see the operator on smooth maps only. -/
theorem iteratedCommutator_congr {A B : (X → V) → X → W}
    (h : ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → A u = B u) :
    ∀ fs : List (X → ℝ), (∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) →
      ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u →
        iteratedCommutator fs A u = iteratedCommutator fs B u := by
  intro fs
  induction fs with
  | nil => exact fun _ u hu => h u hu
  | cons f fs ih =>
    intro hf u hu
    have ih' := ih fun g hg => hf g (List.mem_cons_of_mem _ hg)
    show iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u = _
    rw [ih' _ ((hf f List.mem_cons_self).smul hu), ih' u hu]
    rfl

omit [TopologicalSpace X] in
/-- Iterated commutators are additive in the operator. -/
theorem iteratedCommutator_add (A B : (X → V) → X → W) :
    ∀ (fs : List (X → ℝ)) (u : X → V), iteratedCommutator fs (fun v => A v + B v) u =
      iteratedCommutator fs A u + iteratedCommutator fs B u := by
  intro fs
  induction fs with
  | nil => exact fun u => rfl
  | cons f fs ih =>
    intro u
    show iteratedCommutator fs _ (f • u) - f • iteratedCommutator fs _ u = _
    rw [ih, ih]
    show _ = (iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u) +
      (iteratedCommutator fs B (f • u) - f • iteratedCommutator fs B u)
    rw [smul_add]
    abel

omit [TopologicalSpace X] in
/-- Iterated commutators of the zero operator vanish. -/
theorem iteratedCommutator_zero_op (fs : List (X → ℝ)) :
    iteratedCommutator fs (fun (_ : X → V) => (0 : X → W)) = fun _ => 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    show commutator f (iteratedCommutator fs _) = _
    rw [ih]
    funext u
    simp [commutator]

namespace IsDiffOpOfOrder

variable {r r' : ℕ} {A B : (X → V) → X → W}

/-- An operator of order at most `r` has order at most `r + 1`. -/
theorem succ (h : IsDiffOpOfOrder IX r A) : IsDiffOpOfOrder IX (r + 1) A := by
  refine ⟨h.contMDiff_apply, h.map_add, h.map_smul, fun fs hlen hf u hu => ?_⟩
  obtain _ | ⟨f, fs⟩ := fs
  · simp at hlen
  have hf' : ∀ g ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ g := fun g hg => hf g (List.mem_cons_of_mem _ hg)
  have hlen' : fs.length = r + 1 := by simpa using hlen
  show iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u = 0
  rw [h.iteratedCommutator_eq_zero fs hlen' hf' _ ((hf f List.mem_cons_self).smul hu),
    h.iteratedCommutator_eq_zero fs hlen' hf' u hu, smul_zero, sub_zero]

/-- An operator of order at most `r` has every higher order. -/
theorem mono (h : IsDiffOpOfOrder IX r A) (hr : r ≤ r') : IsDiffOpOfOrder IX r' A := by
  induction r', hr using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ

/-- A sum of two operators has the larger order. -/
theorem add (hA : IsDiffOpOfOrder IX r A) (hB : IsDiffOpOfOrder IX r' B) :
    IsDiffOpOfOrder IX (max r r') fun u => A u + B u := by
  refine ⟨fun u hu => (hA.contMDiff_apply u hu).add (hB.contMDiff_apply u hu),
    fun u v hu hv => ?_, fun c u hu => ?_, fun fs hlen hf u hu => ?_⟩
  · rw [hA.map_add u v hu hv, hB.map_add u v hu hv]
    abel
  · rw [hA.map_smul c u hu, hB.map_smul c u hu, smul_add]
  · rw [iteratedCommutator_add, (hA.mono (le_max_left r r')).iteratedCommutator_eq_zero fs hlen hf u hu,
      (hB.mono (le_max_right r r')).iteratedCommutator_eq_zero fs hlen hf u hu, add_zero]

/-- The commutator with a smooth function lowers the order by one. -/
theorem commutator_right (h : IsDiffOpOfOrder IX (r + 1) A) {f : X → ℝ}
    (hf : ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) : IsDiffOpOfOrder IX r (BVTheory.commutator f A) := by
  refine ⟨fun u hu => (h.contMDiff_apply _ (hf.smul hu)).sub (hf.smul (h.contMDiff_apply u hu)),
    fun u v hu hv => ?_, fun c u hu => ?_, fun fs hlen hfs u hu => ?_⟩
  · simp only [BVTheory.commutator, smul_add, h.map_add _ _ (hf.smul hu) (hf.smul hv),
      h.map_add u v hu hv]
    abel
  · simp only [BVTheory.commutator, smul_comm f c, h.map_smul c _ (hf.smul hu),
      h.map_smul c u hu, smul_sub]
  · rw [show iteratedCommutator fs (BVTheory.commutator f A) = iteratedCommutator (fs ++ [f]) A by
      simp [iteratedCommutator]]
    refine h.iteratedCommutator_eq_zero _ (by simp [hlen]) (fun g hg => ?_) u hu
    rcases List.mem_append.1 hg with hg | hg
    exacts [hfs g hg, List.eq_of_mem_singleton hg ▸ hf]

/-- An operator of order zero commutes with multiplication by smooth functions. -/
theorem commutator_eq_zero (h : IsDiffOpOfOrder IX 0 A) {f : X → ℝ}
    (hf : ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) {u : X → V} (hu : ContMDiff IX 𝓘(ℝ, V) ∞ u) :
    BVTheory.commutator f A u = 0 :=
  h.iteratedCommutator_eq_zero [f] rfl (by simpa using hf) u hu

/-- **The orders of composites add.** -/
theorem comp {A : (X → W) → X → Z} {B : (X → V) → X → W} (hA : IsDiffOpOfOrder IX r A)
    (hB : IsDiffOpOfOrder IX r' B) : IsDiffOpOfOrder IX (r + r') fun u => A (B u) := by
  obtain ⟨m, hm⟩ : ∃ m, r + r' = m := ⟨_, rfl⟩
  rw [hm]
  induction m generalizing r r' A B with
  | zero =>
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ r' = 0 := by omega
    refine ⟨fun u hu => hA.contMDiff_apply _ (hB.contMDiff_apply u hu), fun u v hu hv => ?_,
      fun c u hu => ?_, fun fs hlen hf u hu => ?_⟩
    · rw [hB.map_add u v hu hv,
        hA.map_add _ _ (hB.contMDiff_apply u hu) (hB.contMDiff_apply v hv)]
    · rw [hB.map_smul c u hu, hA.map_smul c _ (hB.contMDiff_apply u hu)]
    · obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
      have hfs := hf f List.mem_cons_self
      have hBu := hB.contMDiff_apply u hu
      have e1 : B (f • u) = f • B u := sub_eq_zero.1 (hB.commutator_eq_zero hfs hu)
      have e2 : A (f • B u) = f • A (B u) := sub_eq_zero.1 (hA.commutator_eq_zero hfs hBu)
      show A (B (f • u)) - f • A (B u) = 0
      rw [e1, e2, sub_self]
  | succ m ih =>
    refine ⟨fun u hu => hA.contMDiff_apply _ (hB.contMDiff_apply u hu), fun u v hu hv => ?_,
      fun c u hu => ?_, fun fs hlen hf u hu => ?_⟩
    · rw [hB.map_add u v hu hv,
        hA.map_add _ _ (hB.contMDiff_apply u hu) (hB.contMDiff_apply v hv)]
    · rw [hB.map_smul c u hu, hA.map_smul c _ (hB.contMDiff_apply u hu)]
    · obtain ⟨gs, f, rfl⟩ := (List.eq_nil_or_concat' fs).resolve_left (by rintro rfl; simp at hlen)
      have hfs : ContMDiff IX 𝓘(ℝ, ℝ) ∞ f := hf f (by simp)
      have hgs : ∀ g ∈ gs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ g := fun g hg => hf g (by simp [hg])
      have hlen' : gs.length = m + 1 := by simpa using hlen
      rw [show iteratedCommutator (gs ++ [f]) (fun u => A (B u)) =
          iteratedCommutator gs (BVTheory.commutator f fun u => A (B u)) by
        simp [iteratedCommutator],
        iteratedCommutator_congr (B := fun u =>
          (fun v => A (BVTheory.commutator f B v)) u +
            (fun v => BVTheory.commutator f A (B v)) u) (fun v hv => ?_) gs hgs u hu,
        iteratedCommutator_add]
      · have h1 : iteratedCommutator gs (fun v => A (BVTheory.commutator f B v)) u = 0 := by
          obtain _ | r' := r'
          · rw [iteratedCommutator_congr (B := fun _ => 0) (fun v hv => ?_) gs hgs u hu,
              iteratedCommutator_zero_op]
            rw [hB.commutator_eq_zero hfs hv, hA.map_zero]
          · exact (ih hA (hB.commutator_right hfs) (by omega)).iteratedCommutator_eq_zero gs
              hlen' hgs u hu
        have h2 : iteratedCommutator gs (fun v => BVTheory.commutator f A (B v)) u = 0 := by
          obtain _ | r := r
          · rw [iteratedCommutator_congr (B := fun _ => 0) (fun v hv => ?_) gs hgs u hu,
              iteratedCommutator_zero_op]
            exact hA.commutator_eq_zero hfs (hB.contMDiff_apply v hv)
          · exact (ih (hA.commutator_right hfs) hB (by omega)).iteratedCommutator_eq_zero gs
              hlen' hgs u hu
        rw [h1, h2, add_zero]
      · have hBv := hB.contMDiff_apply v hv
        have hfB : ContMDiff IX 𝓘(ℝ, W) ∞ (BVTheory.commutator f B v) :=
          (hB.contMDiff_apply _ (hfs.smul hv)).sub (hfs.smul hBv)
        have e : A (B (f • v)) = A (BVTheory.commutator f B v) + A (f • B v) := by
          rw [← hA.map_add _ _ hfB (hfs.smul hBv)]
          simp [BVTheory.commutator]
        show A (B (f • v)) - f • A (B v) = _
        rw [e]
        simp only [BVTheory.commutator]
        abel

end IsDiffOpOfOrder

end BVTheory

/-
Multi-periodic functions as functions split along all the families, and clear angles of graphs.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandJump
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Functions split along several families of curves

A function whose corner sums vanish where any one of several closed sets crosses the others, as a
multi-periodic domain, is near each point a sum of functions continuous off one of the sets, when
no point lies on three of them.  And a graph in a band has a dense set of clear angles as soon as
it meets `A`, the core and the other graphs at countably many angles.

## Main results

* `FloerAnalysis.exists_sum_of_forall_isSplit`: the local sums.
* `FloerAnalysis.isGraphSplit_of_forall_isSplit`: for cores and graphs in bands.
* `FloerAnalysis.dense_clearAngles`: clear angles are dense.
-/

open Set Topology Function

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S]

/-- If a function splits along each of finitely many closed sets and the union of the others, and
no point lies on three of the sets, then near every point it is a sum of functions each
continuous off one of the sets. -/
theorem exists_sum_of_forall_isSplit {μ : Type*} [Fintype μ] [Nonempty μ] {C : μ → Set S}
    (hC : ∀ i, IsClosed (C i))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → C i ∩ C j ∩ C l = ∅) {φ : S → ℤ}
    (hφ : ∀ i, IsSplit (C i) (⋃ j ∈ {j | j ≠ i}, C j) φ) (p : S) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ g : μ → S → ℤ, (∀ i, ContinuousOn (g i) (U \ C i)) ∧
      ∀ x ∈ U, (∀ i, x ∉ C i) → φ x = ∑ i, g i x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, (∃ j, p ∈ C j) → p ∈ C i := by
    by_cases h : ∃ j, p ∈ C j
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary μ, fun h' => absurd h' h⟩
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ i p
  -- at most one other set passes through `p`
  obtain ⟨j, hj⟩ : ∃ j, ∀ l, l ≠ i → p ∈ C l → l = j := by
    by_cases h : ∃ j, j ≠ i ∧ p ∈ C j
    · obtain ⟨j, hji, hpj⟩ := h
      refine ⟨j, fun l hli hpl => by_contra fun hlj => ?_⟩
      exact (eq_empty_iff_forall_notMem.1 (h3 i j l (Ne.symm hji) (Ne.symm hlj) (Ne.symm hli))) p
        ⟨⟨hi ⟨j, hpj⟩, hpj⟩, hpl⟩
    · exact ⟨i, fun l hli hpl => absurd ⟨l, hli, hpl⟩ h⟩
  set K := ⋃ l ∈ {l | l ≠ i ∧ (l ≠ j ∨ p ∉ C l)}, C l with hK
  have hKc : IsClosed K := (Set.toFinite _).isClosed_biUnion fun l _ => hC l
  have hpK : p ∉ K := by
    simp only [hK, mem_iUnion, mem_ofPred_eq, not_exists]
    rintro l ⟨hli, hl⟩ hpl
    exact hl.elim (fun h => h (hj l hli hpl)) fun h => h hpl
  have hoth : ∀ x ∈ U \ K, ∀ l, l ≠ i → x ∈ C l → l = j ∧ p ∈ C l := by
    intro x hx l hli hxl
    by_contra hne
    exact hx.2 (mem_biUnion (show l ∈ {l | l ≠ i ∧ (l ≠ j ∨ p ∉ C l)} from
      ⟨hli, (not_and_or.1 hne)⟩) hxl)
  by_cases hpj : j ≠ i ∧ p ∈ C j
  · refine ⟨U \ K, hU.sdiff hKc, ⟨hpU, hpK⟩,
      fun l => if l = i then f else if l = j then g else fun _ => 0, fun l => ?_, ?_⟩
    · dsimp only
      split_ifs with h1 h2
      · subst h1
        exact hf.mono fun x hx => ⟨hx.1.1, hx.2⟩
      · subst h2
        refine hg.mono fun x hx => ⟨hx.1.1, fun h => ?_⟩
        obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 h
        exact hx.2 ((hoth x hx.1 m hm hxm).1 ▸ hxm)
      · exact continuousOn_const
    · intro x hx hxC
      rw [hfg x ⟨hx.1, fun h => h.elim (hxC i) fun h' => by
        obtain ⟨m, -, hxm⟩ := mem_iUnion₂.1 h'; exact hxC m hxm⟩,
        Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hpj.1)
          (fun c _ hc => by simp [hc.1, hc.2])]
      simp [hpj.1]
  · refine ⟨U \ K, hU.sdiff hKc, ⟨hpU, hpK⟩,
      fun l => if l = i then (fun x => f x + g x) else fun _ => 0, fun l => ?_, ?_⟩
    · dsimp only
      split_ifs with h1
      · subst h1
        refine (hf.mono fun x hx => ⟨hx.1.1, hx.2⟩).add (hg.mono fun x hx => ⟨hx.1.1, fun h => ?_⟩)
        obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 h
        obtain ⟨rfl, hpm⟩ := hoth x hx.1 m hm hxm
        exact hpj ⟨hm, hpm⟩
      · exact continuousOn_const
    · intro x hx hxC
      rw [hfg x ⟨hx.1, fun h => h.elim (hxC i) fun h' => by
        obtain ⟨m, -, hxm⟩ := mem_iUnion₂.1 h'; exact hxC m hxm⟩,
        Finset.sum_eq_single i (fun c _ hc => by simp [hc])
          fun h => absurd (Finset.mem_univ i) h]
      simp

variable {ι κ : Type*} {G : ι → ℝ × ℝ → S} {A : Set S} {f : ι → κ → ℝ → ℝ}

/-- A function that splits along each of `A`, the cores and the families of graphs against the
rest, without triple points, is split along them all. -/
theorem isGraphSplit_of_forall_isSplit [Fintype κ] {C : Option (Option κ) → Set S}
    (hCA : C none = A) (hC0 : C (some none) = bandGraph G fun _ _ => 0)
    (hCj : ∀ j, C (some (some j)) = bandGraph G fun i => f i j) (hC : ∀ i, IsClosed (C i))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → C i ∩ C j ∩ C l = ∅) {φ : S → ℤ}
    (hφ : ∀ i, IsSplit (C i) (⋃ j ∈ {j | j ≠ i}, C j) φ) : IsGraphSplit G A f φ := by
  intro p
  obtain ⟨U, hU, hpU, g, hg, hsum⟩ := exists_sum_of_forall_isSplit hC h3 hφ p
  refine ⟨U, hU, hpU, g none, g (some none), fun j => g (some (some j)), hCA ▸ hg none,
    hC0 ▸ hg (some none), fun j => hCj j ▸ hg (some (some j)), fun x hx hxA hx0 hxj => ?_⟩
  rw [hsum x hx fun i => ?_, Fintype.sum_option, Fintype.sum_option, add_assoc]
  match i with
  | none => rwa [hCA]
  | some none => rwa [hC0]
  | some (some j) => rw [hCj j]; exact hxj j

omit [TopologicalSpace S] in
/-- The clear angles of a graph are dense when it meets `A`, the core and the other graphs at
countably many angles only. -/
theorem dense_clearAngles [Countable κ] {i : ι} {j : κ}
    (hA : {θ | G i (θ, f i j θ) ∈ A}.Countable) (h0 : {θ | f i j θ = 0}.Countable)
    (hl : ∀ l, l ≠ j → {θ | f i l θ = f i j θ}.Countable) :
    Dense (clearAngles G A f i j) := by
  have h : ({θ | G i (θ, f i j θ) ∈ A} ∪ {θ | f i j θ = 0} ∪
      ⋃ l : {l // l ≠ j}, {θ | f i l θ = f i j θ}).Countable :=
    (hA.union h0).union (countable_iUnion fun l => hl l l.2)
  refine (h.dense_compl ℝ).mono fun θ hθ => ?_
  simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hθ
  exact ⟨hθ.1.1, hθ.1.2, fun l hlj => hθ.2 ⟨l, hlj⟩⟩

end FloerAnalysis

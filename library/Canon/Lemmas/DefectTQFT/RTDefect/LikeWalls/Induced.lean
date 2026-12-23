/-
Trees of triangulated surfaces that become induced ones.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Basic

/-!
# Induced trees

A tree in the edges of a triangulated surface need not be an induced subgraph.  It becomes one when
the other edges between its vertices are cut.

## Main results

* `DefectTQFT.RTDefect.exists_isInducedTree`: every tree becomes an induced one.
-/

open Finset DefectTQFT.StratifiedComplex Supplements

universe u

namespace DefectTQFT.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- Every tree becomes an induced one after the other edges between its vertices are cut. -/
theorem exists_isInducedTree {T : List ℕ} (hn : T.Nodup) (hT : ∀ v ∈ T, v ∈ S.vertices)
    (hne : T ≠ []) (f : ℕ → ℕ)
    (hf : ∀ w l, w :: l <:+ T → l ≠ [] → f w ∈ l ∧ {f w, w} ∈ S.faces)
    (hr : ∀ w, [w] <:+ T → f w = w) :
    ∃ S', Relation.ReflTransGen (IsEdgeCut {s | s ⊆ T.toFinset → ∃ w ∈ T, s = {f w, w}}) S S' ∧
      IsInducedTree S' T := by
  classical
  let bad (S : StratifiedComplex L 1) : Finset (Finset ℕ) :=
    T.toFinset.powerset.filter fun s => s ∈ S.faces ∧ s.card = 2 ∧ ∀ w ∈ T, s ≠ {f w, w}
  induction h : (bad S).card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases (bad S).eq_empty_or_nonempty with hb | ⟨s, hs⟩
    · refine ⟨S, .refl, ?_⟩
      have key (l : List ℕ) (hl : l <:+ T) (h₀ : l ≠ []) : IsInducedTree S l := by
        induction l with
        | nil => exact absurd rfl h₀
        | cons w l ih =>
          rcases eq_or_ne l [] with rfl | hl₀
          · exact .single (hT w (hl.subset (by simp)))
          obtain ⟨ha, haw⟩ := hf w l hl hl₀
          have hwl : w ∉ l := (List.nodup_cons.1 (hn.sublist hl.sublist)).1
          refine .cons (ih ((List.suffix_cons w l).trans hl) hl₀) hwl ha haw fun b hbl hbw => ?_
          have hne : b ≠ w := ne_of_mem_of_not_mem hbl hwl
          by_contra hbf
          refine notMem_empty ({b, w} : Finset ℕ) (hb ▸ mem_filter.2 ⟨?_, hbw, card_pair hne,
            fun v hv h => ?_⟩)
          · rw [mem_powerset, insert_subset_iff, singleton_subset_iff, List.mem_toFinset,
              List.mem_toFinset]
            exact ⟨hl.subset (List.mem_cons_of_mem _ hbl), hl.subset (by simp)⟩
          have hv : v ∈ ({b, w} : Finset ℕ) := h ▸ by simp
          have hfv : f v ∈ ({b, w} : Finset ℕ) := h ▸ by simp
          have hbv : b ∈ ({f v, v} : Finset ℕ) := h ▸ by simp
          have hwv : w ∈ ({f v, v} : Finset ℕ) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at hv hfv hbv hwv
          rcases hv with rfl | rfl
          · have hw : f v = w := (hwv.resolve_right hne.symm).symm
            obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hbl
            have hl₂ : v :: l₂ <:+ T :=
              (List.suffix_append l₁ _).trans ((List.suffix_cons w _).trans hl)
            rcases eq_or_ne l₂ [] with rfl | h₂
            · exact hne ((hr v hl₂).symm.trans hw)
            · exact hwl (hw ▸ by simp [(hf v l₂ hl₂ h₂).1])
          · exact hbf (hbv.resolve_right hne)
      exact key T List.suffix_rfl hne
    · obtain ⟨hsT, hsS, hs₂, hsf⟩ := mem_filter.1 hs
      rw [mem_powerset] at hsT
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs₂
      obtain ⟨w, hw⟩ := S.finite_vertices.exists_notMem
      have hwT {t : Finset ℕ} (ht : t ⊆ T.toFinset) : w ∉ t := fun h =>
        hw (hT w (List.mem_toFinset.1 (ht h)))
      have hsub : bad (S.starEdge a b w) ⊆ bad S := fun t ht => by
        obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 ht
        rw [mem_faces_starEdge, starParent_of_notMem (hwT (mem_powerset.1 h₁))] at h₂
        exact mem_filter.2 ⟨h₁, h₂.2, h₃⟩
      have hlt : (bad (S.starEdge a b w)).card < n := by
        rw [← h]
        exact card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨{a, b}, hs, fun h' =>
          (mem_faces_starEdge.1 (mem_filter.1 h').2.1).1 subset_rfl⟩)
      have hf' (v : ℕ) (l : List ℕ) (hl : v :: l <:+ T) (h₀ : l ≠ []) :
          f v ∈ l ∧ {f v, v} ∈ (S.starEdge a b w).faces := by
        obtain ⟨h₁, h₂⟩ := hf v l hl h₀
        refine ⟨h₁, mem_faces_starEdge.2 ⟨fun h => ?_, ?_⟩⟩
        · exact hsf v (hl.subset (by simp))
            (eq_of_subset_of_card_le h (by rw [hs₂]; exact card_le_two))
        · rwa [starParent_of_notMem (notMem_of_mem_faces hw h₂)]
      obtain ⟨S', h₁, h₂⟩ := ih _ hlt
        (fun v hv => (isFiner_starEdge hab hsS hw).subset (hT v hv)) hf' rfl
      exact ⟨S', .head ⟨a, b, w, hab, hsS, fun h => (h hsT).elim fun v hv => hsf v hv.1 hv.2,
        hw, rfl⟩ h₁, h₂⟩

end DefectTQFT.RTDefect

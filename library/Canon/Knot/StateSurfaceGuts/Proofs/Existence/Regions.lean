/-
The faces of a region of an interval bundle in a ball.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.BundleRegion

/-!
# The regions of interval bundles in the balls

A path in the balls of a disc system crosses no middle disc, so its word is trivial.  Hence the
part of an interval bundle piece joined to a point inside one ball meets two faces at most.

## Main results

* `SkeinStructure.Guts.DiscSystem.notMem_middle_of_mem_cut`.
* `SkeinStructure.Guts.DiscSystem.word_eq_one_of_forall_mem_cut`.
* `SkeinStructure.Guts.DiscSystem.IsPrime.ncard_faces_le_two`.
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The balls miss the middle discs. -/
theorem notMem_middle_of_mem_cut {x : X} (hx : x ∈ D.cut) : x ∉ D.middle := by
  simp only [middle, mem_iUnion, not_exists]
  rintro i ⟨p, hp, e⟩
  exact hx i ⟨p, by simp [show p.2 = 0 from hp], e⟩

variable [T2Space X]

/-- A path in the balls has the trivial word. -/
theorem word_eq_one_of_forall_mem_cut {x y : X} (γ : Path x y) (h : ∀ t, γ t ∈ D.cut) :
    D.word γ = 1 :=
  D.word_eq_one_of_forall_notMem γ fun t => notMem_middle_of_mem_cut (h t)

/-- **A region of an interval bundle meets two faces at most.** -/
theorem IsPrime.ncard_faces_le_two (hD : D.IsPrime) (hP : IsClosed P) {W : Set X}
    (hW : IsIntervalBundlePiece P W) (hWc : IsCompact W) (x : X) :
    (D.face '' (P ∩ {y | JoinedIn (W ∩ D.cut) x y})).encard ≤ 2 := by
  by_contra! h
  obtain ⟨F, -, G, -, H, -, hFG, hFH, hGH, hsub⟩ :
      ∃ F ∈ D.face '' (P ∩ {y | JoinedIn (W ∩ D.cut) x y}),
      ∃ G ∈ D.face '' (P ∩ {y | JoinedIn (W ∩ D.cut) x y}),
      ∃ H ∈ D.face '' (P ∩ {y | JoinedIn (W ∩ D.cut) x y}), F ≠ G ∧ F ≠ H ∧ G ≠ H ∧
        ({F, G, H} : Set (Set X)) ⊆ D.face '' (P ∩ {y | JoinedIn (W ∩ D.cut) x y}) := by
    obtain ⟨t, ht, h3⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt h)
    obtain ⟨F, G, H, h1, h2, h4, rfl⟩ := encard_eq_three.1 h3
    exact ⟨F, ht (by simp), G, ht (by simp), H, ht (by simp), h1, h2, h4, ht⟩
  simp only [insert_subset_iff, singleton_subset_iff] at hsub
  obtain ⟨⟨a, ⟨haP, ha⟩, rfl⟩, ⟨b, ⟨hbP, hb⟩, rfl⟩, ⟨c, ⟨hcP, hc⟩, rfl⟩⟩ := hsub
  have hab := ha.symm.trans hb
  have hac := ha.symm.trans hc
  rcases hD.face_eq_or_face_eq_of_intervalBundle hP hW hWc
      ⟨⟨ha.target_mem.1, haP⟩, ha.target_mem.2⟩ ⟨⟨hb.target_mem.1, hbP⟩, hb.target_mem.2⟩
      ⟨⟨hc.target_mem.1, hcP⟩, hc.target_mem.2⟩
      hab.somePath (fun t => (hab.somePath_mem t).1)
      (word_eq_one_of_forall_mem_cut _ fun t => (hab.somePath_mem t).2)
      hac.somePath (fun t => (hac.somePath_mem t).1)
      (word_eq_one_of_forall_mem_cut _ fun t => (hac.somePath_mem t).2) with e | e | e
  exacts [hFG e, hFH e, hGH e]

end SkeinStructure.Guts.DiscSystem

end

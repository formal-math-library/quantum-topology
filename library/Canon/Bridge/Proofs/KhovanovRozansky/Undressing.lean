import Canon.Bridge.Proofs.KhovanovRozansky.DressedMatching

/-!
# An equivalence seen through relabellings comes from one before them

Composing an equivalence of a matching seen through two relabellings with their inverses gives an
equivalence of the matching itself.

## Main results

* `DiagramMatching.exists_dressMap_eq`: undressing an equivalence.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

open LinkMarking (renameChains circleMarks_codeMatch_pos)

variable {D D' S T : LinkDiagram} (pre : D.Relabelling S) (post : T.Relabelling D')
  (L : DiagramMatching S T) {n : ℕ} {p : ZMod 2}

/-- Every equivalence of a dressed matching is a dressed equivalence. -/
theorem exists_dressMap_eq
    {g : (dress pre post L).marking.Chain →ₗ[ℚ] (dress pre post L).marking'.Chain}
    (hg : (dress pre post L).IsHomotopyEquivalence n p g) :
    ∃ f, L.IsHomotopyEquivalence n p f ∧ dressMap pre post L f = g := by
  have h₀ := LinkMarking.isHomotopyEquivalence_renameChains L.circleMarks_pos
    (circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos) (preRelabelling pre L) n
  have h₁ := LinkMarking.isHomotopyEquivalence_renameChains_symm (postRelabelling post L)
    L.circleMarks_pos' (circleMarks_codeMatch_pos post L.circleMarks_pos') n
  let R₀ := LinkMarking.replacementOf L.circleMarks_pos
    (circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos) (preRelabelling pre L)
  have c₁ := hg.comp (L := R₀) rfl h₀
  have c₂ := h₁.comp (L := R₀.trans (dress pre post L) rfl) rfl c₁
  rw [zero_add, add_zero] at c₂
  have hf : L.IsHomotopyEquivalence n p ((renameChains (postRelabelling post L)).symm.toLinearMap
      ∘ₗ g ∘ₗ (renameChains (preRelabelling pre L)).toLinearMap) :=
    IsHomotopyEquivalence.restrict
      (L := (R₀.trans (dress pre post L) rfl).trans
        (postReplacement post L).symm rfl)
      c₂ (σ := L.crossings) (hσ := fun c c' h => ?_) (hslot := L.slot_eq) (harc := L.arc_eq)
      (fun m m' h => ?_) (fun j j' h => ?_)
  · refine ⟨_, hf, LinearMap.ext fun v => ?_⟩
    obtain ⟨v, rfl⟩ := (renameChains (preRelabelling pre L)).surjective v
    rw [dressMap_apply]
    exact (renameChains (postRelabelling post L)).apply_symm_apply _
  · refine (PEquiv.mem_trans _ _ _ _).2 ⟨post.crossing c', (PEquiv.mem_trans _ _ _ _).2
      ⟨pre.crossing.symm c, ?_, (mem_crossings_dress pre post L _ _).2
        ⟨c', by rwa [Equiv.apply_symm_apply], rfl⟩⟩, (PEquiv.mem_iff_mem _).2 rfl⟩
    rfl
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨(postRelabelling post L).mark m',
      (PEquiv.mem_trans _ _ _ _).2 ⟨(preRelabelling pre L).mark m, rfl,
        (mem_marks_dress pre post L m m').2 h⟩, (PEquiv.mem_iff_mem _).2 rfl⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨(postRelabelling post L).arc j',
      (PEquiv.mem_trans _ _ _ _).2 ⟨(preRelabelling pre L).arc j, rfl,
        (mem_arcs_dress pre post L j j').2 h⟩, (PEquiv.mem_iff_mem _).2 rfl⟩

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

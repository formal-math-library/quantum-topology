import Canon.Bridge.Proofs.BarNatan.MoveTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.StepMap

/-!
# A matching seen through relabellings before and after

A matching of two marked diagrams, with a relabelling of the first diagram before it and one of
the second after it, is a matching of the outer two diagrams.  A chain map of the first gives one
of the second, and the map that this induces in homology is the composite with the step maps of
the relabellings, up to a nonzero factor.

## Main definitions

* `DiagramMatching.dress`: the matching of the outer diagrams.
* `DiagramMatching.dressMap`: the map of the outer complexes.

## Main results

* `DiagramMatching.IsHomotopyEquivalence.dress`: homotopy equivalences stay so.
* `DiagramMatching.Induces.exists_dress`: the induced map.
-/

noncomputable section

open MvPolynomial

namespace Canon

variable {D D' S T : LinkDiagram}

namespace LinkHomology.KhovanovRozansky

namespace LinkMarking

/-- The carried marks of a relabelling follow it. -/
theorem follows_codeMatch (e : D.Relabelling D') (μ : LinkMarking D) :
    Follows ((codeMatch e).relabelling μ :
      Marking.Relabelling μ ((codeMatch e).marking μ)) e := by
  refine ⟨rfl, fun m => ?_⟩
  rcases m with ⟨⟨y | z, hy⟩, k⟩ | ⟨f, k⟩
  · rfl
  · exact z.elim0
  · rfl

/-- A mark on every circle gives one on every circle after a relabelling. -/
theorem circleMarks_codeMatch_pos (e : D.Relabelling D') {μ : LinkMarking D}
    (h : ∀ k, 0 < μ.circleMarks k) (k : Fin D'.numFreeCircles) :
    0 < ((codeMatch e).marking μ).circleMarks k :=
  h _

variable {μ : LinkMarking D} {μ' : LinkMarking D'} (R : Marking.Relabelling μ μ')
  (h : ∀ k, 0 < μ.circleMarks k) (h' : ∀ k, 0 < μ'.circleMarks k) (n : ℕ)

/-- The inverse renaming is an equivalence of the replacement read backwards. -/
theorem isHomotopyEquivalence_renameChains_symm :
    (replacementOf h h' R).symm.IsHomotopyEquivalence n 0 (renameChains R).symm.toLinearMap := by
  refine ⟨⟨renameInverse_isOutsideLinear h h' R, fun p i j v hv => ?_, ?_, 0,
      DiagramMatching.isOutsideLinear_zero _ _ _, DiagramMatching.isHomogeneous_zero _ _ _ _, ?_⟩,
    (renameChains R).toLinearMap, (isHomotopyEquivalence_renameChains h h' R n).1, ?_, ?_⟩
  · rw [add_zero, add_zero, add_zero]
    exact (renameChains_mem_part_iff R n).1
      ((congrArg (· ∈ μ'.part n p i j) ((renameChains R).apply_symm_apply v)).mpr hv)
  · refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans (one_smul _ _)).symm
    exact (symm_comp_of_comp R (totalDifferential_renameChains R n)).symm
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
    exact sub_eq_zero.2 (symm_comp_of_comp R (edgeDifferential_renameChains R n)).symm
  · convert (replacementOf h h' R).symm.source.isNullHomotopic_zero (n := n) 0 0
    exact LinearMap.ext fun v => sub_eq_zero.2 ((renameChains R).apply_symm_apply v)
  · have e : (renameChains R).symm.toLinearMap ∘ₗ (renameChains R).toLinearMap -
        LinearMap.id = 0 :=
      LinearMap.ext fun v => sub_eq_zero.2 ((renameChains R).symm_apply_apply v)
    exact e.symm ▸ (replacementOf h h' R).source.isNullHomotopic_zero (n := n) 0 0

end LinkMarking

open LinkMarking (replacementOf renameChains circleMarks_codeMatch_pos follows_codeMatch)

namespace DiagramMatching

variable (pre : D.Relabelling S) (post : T.Relabelling D') (L : DiagramMatching S T) {n : ℕ}

/-- The marks of the first diagram carried back along the relabelling before. -/
abbrev preRelabelling : Marking.Relabelling L.marking ((codeMatch pre.inverse).marking L.marking) :=
  (codeMatch pre.inverse).relabelling L.marking

/-- The marks of the second diagram carried along the relabelling after. -/
abbrev postRelabelling : Marking.Relabelling L.marking' ((codeMatch post).marking L.marking') :=
  (codeMatch post).relabelling L.marking'

/-- The replacement of the relabelling before. -/
abbrev preReplacement : DiagramMatching D S :=
  (replacementOf L.circleMarks_pos (circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos)
    (preRelabelling pre L)).symm

/-- The replacement of the relabelling after. -/
abbrev postReplacement : DiagramMatching T D' :=
  replacementOf L.circleMarks_pos' (circleMarks_codeMatch_pos post L.circleMarks_pos')
    (postRelabelling post L)

/-- The matching of the outer diagrams. -/
def dress : DiagramMatching D D' :=
  ((preReplacement pre L).trans L rfl).trans (postReplacement post L) rfl

/-- The map of the outer complexes. -/
def dressMap (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) :
    (dress pre post L).marking.Chain →ₗ[ℚ] (dress pre post L).marking'.Chain :=
  (renameChains (postRelabelling post L)).toLinearMap ∘ₗ f ∘ₗ
    (renameChains (preRelabelling pre L)).symm.toLinearMap

theorem dressMap_apply (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) (v : L.marking.Chain) :
    dressMap pre post L f (renameChains (preRelabelling pre L) v) =
      renameChains (postRelabelling post L) (f v) :=
  congrArg (fun x => renameChains (postRelabelling post L) (f x))
    ((renameChains (preRelabelling pre L)).symm_apply_apply v)

theorem mem_marks_dress (m : L.marking.InternalMark) (m' : L.marking'.InternalMark) :
    (postRelabelling post L).mark m' ∈
        (dress pre post L).marks ((preRelabelling pre L).mark m) ↔ m' ∈ L.marks m := by
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    obtain ⟨x, hx, hxy⟩ := (PEquiv.mem_trans _ _ _ _).1 hy
    obtain rfl := (preRelabelling pre L).mark.injective
      (Option.some.inj ((PEquiv.mem_iff_mem _).1 hx))
    obtain rfl := (postRelabelling post L).mark.injective (Option.some.inj hy')
    exact hxy
  · exact fun h => (PEquiv.mem_trans _ _ _ _).2
      ⟨m', (PEquiv.mem_trans _ _ _ _).2 ⟨m, (PEquiv.mem_iff_mem _).2 rfl, h⟩, rfl⟩

theorem mem_arcs_dress (j : Fin L.marking.arcs.length) (j' : Fin L.marking'.arcs.length) :
    (postRelabelling post L).arc j' ∈
        (dress pre post L).arcs ((preRelabelling pre L).arc j) ↔ j' ∈ L.arcs j := by
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    obtain ⟨x, hx, hxy⟩ := (PEquiv.mem_trans _ _ _ _).1 hy
    obtain rfl := (preRelabelling pre L).arc.injective
      (Option.some.inj ((PEquiv.mem_iff_mem _).1 hx))
    obtain rfl := (postRelabelling post L).arc.injective (Option.some.inj hy')
    exact hxy
  · exact fun h => (PEquiv.mem_trans _ _ _ _).2
      ⟨j', (PEquiv.mem_trans _ _ _ _).2 ⟨j, (PEquiv.mem_iff_mem _).2 rfl, h⟩, rfl⟩

theorem mem_crossings_dress (c : Fin D.numCrossings) (c' : Fin D'.numCrossings) :
    c' ∈ (dress pre post L).crossings c ↔
      ∃ d, d ∈ L.crossings (pre.crossing c) ∧ post.crossing d = c' := by
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    obtain ⟨x, hx, hxy⟩ := (PEquiv.mem_trans _ _ _ _).1 hy
    have hxc : pre.inverse.crossing x = c := Option.some.inj ((PEquiv.mem_iff_mem _).1 hx)
    obtain rfl : x = pre.crossing c := by
      rw [← hxc]; exact (pre.crossing.apply_symm_apply x).symm
    exact ⟨y, hxy, Option.some.inj hy'⟩
  · rintro ⟨d, hd, rfl⟩
    refine (PEquiv.mem_trans _ _ _ _).2 ⟨d, (PEquiv.mem_trans _ _ _ _).2
      ⟨pre.crossing c, (PEquiv.mem_iff_mem _).2 ?_, hd⟩, rfl⟩
    exact congrArg some (pre.crossing.symm_apply_apply c)

theorem toMark_preRelabelling (m : L.marking.InternalMark) :
    LinkMarking.toMark (dress pre post L).marking ((preRelabelling pre L).mark m) =
      relabelMark pre.inverse (L.marking.toMark m) :=
  (follows_codeMatch pre.inverse L.marking).toMark m

theorem toMark_postRelabelling (m : L.marking'.InternalMark) :
    LinkMarking.toMark (dress pre post L).marking' ((postRelabelling post L).mark m) =
      relabelMark post (L.marking'.toMark m) :=
  (follows_codeMatch post L.marking').toMark m

theorem preReplacement_isMadeBy : (preReplacement pre L).IsMadeBy (.relabel pre) := by
  have ht := LinkMarking.replacementOf_isTotal L.circleMarks_pos
    (circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos) (preRelabelling pre L)
  have hT : (preReplacement pre L).IsTotal :=
    ⟨ht.crossings_symm, ht.crossings, ht.marks_symm, ht.marks, ht.arcs_symm, ht.arcs⟩
  have hmark : ∀ m, hT.relabelling.mark ((preRelabelling pre L).mark m) = m := fun m =>
    hT.mem_marks.1 ((PEquiv.mem_iff_mem _).2 rfl)
  refine hT.isMadeBy ⟨Equiv.ext fun c => hT.mem_crossings.1 ((PEquiv.mem_iff_mem _).2
    (congrArg some (pre.crossing.symm_apply_apply c))), fun m => ?_⟩
  obtain ⟨x, rfl⟩ := (preRelabelling pre L).mark.surjective m
  rw [hmark]
  refine Eq.trans ?_ (congrArg (relabelMark pre)
    ((follows_codeMatch pre.inverse L.marking).toMark x).symm)
  show L.marking.toMark x = _
  generalize L.marking.toMark x = y
  rcases y with ⟨y, hy⟩ | f
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (pre.crossing.apply_symm_apply y.1).symm rfl))
  · exact congrArg Sum.inr (pre.circle.apply_symm_apply f).symm

theorem postReplacement_isMadeBy : (postReplacement post L).IsMadeBy (.relabel post) := by
  have hT : (postReplacement post L).IsTotal := LinkMarking.replacementOf_isTotal _ _ _
  refine hT.isMadeBy ⟨Equiv.ext fun c => hT.mem_crossings.1 rfl, fun m => ?_⟩
  rw [hT.mem_marks.1 (show (postRelabelling post L).mark m ∈ (postReplacement post L).marks m
    from rfl)]
  exact (follows_codeMatch post L.marking').toMark m

variable {p : ZMod 2} {q : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- An equivalence stays one. -/
theorem IsHomotopyEquivalence.dress (hf : L.IsHomotopyEquivalence n p f) :
    (DiagramMatching.dress pre post L).IsHomotopyEquivalence n p (dressMap pre post L f) := by
  have h₁ := hf.comp (L := preReplacement pre L) rfl
    (LinkMarking.isHomotopyEquivalence_renameChains_symm (preRelabelling pre L) L.circleMarks_pos
      (circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos) n)
  have h₂ := (LinkMarking.isHomotopyEquivalence_renameChains L.circleMarks_pos'
    (circleMarks_codeMatch_pos post L.circleMarks_pos') (postRelabelling post L) n).comp
      (L := (preReplacement pre L).trans L rfl) rfl h₁
  rw [zero_add, add_zero] at h₂
  exact h₂

/-- The dressed map induces the composite with the maps of the relabellings, up to a factor. -/
theorem Induces.exists_dress {φ : GradedMap n S T} (hφ : L.Induces n q f φ)
    (hf : L.IsChainMap n p q f) (hp : resolutionParity S + p = resolutionParity T)
    {ρ₀ : GradedMap n D S} (hρ₀ : IsStepMap n (.relabel pre) ρ₀)
    {ρ₁ : GradedMap n T D'} (hρ₁ : IsStepMap n (.relabel post) ρ₁) :
    ∃ a : ℚ, a ≠ 0 ∧ (DiagramMatching.dress pre post L).Induces n q (dressMap pre post L f)
      (a • GradedMap.comp (GradedMap.comp ρ₀ φ) ρ₁) := by
  have h₀ := LinkMarking.isHomotopyEquivalence_renameChains_symm (preRelabelling pre L)
    L.circleMarks_pos (circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos) n
  have h₁ := LinkMarking.isHomotopyEquivalence_renameChains L.circleMarks_pos'
    (circleMarks_codeMatch_pos post L.circleMarks_pos') (postRelabelling post L) n
  have hp₀ : resolutionParity D + 0 = resolutionParity S := by
    rw [resolutionParity_relabel pre, add_zero]
  have hp₁ : resolutionParity T + 0 = resolutionParity D' := by
    rw [resolutionParity_relabel post, add_zero]
  obtain ⟨σ₀, hσ₀⟩ := h₀.1.exists_induces hp₀
  obtain ⟨σ₁, hσ₁⟩ := h₁.1.exists_induces hp₁
  obtain ⟨a, ha, rfl⟩ := ((isStepMap_relabel_iff n).2
    ⟨_, _, preReplacement_isMadeBy pre L, h₀, hσ₀⟩).exists_eq_smul_of_relabel hρ₀
  obtain ⟨b, hb, rfl⟩ := ((isStepMap_relabel_iff n).2
    ⟨_, _, postReplacement_isMadeBy post L, h₁, hσ₁⟩).exists_eq_smul_of_relabel hρ₁
  refine ⟨(b * a)⁻¹, inv_ne_zero (mul_ne_zero hb ha), ?_⟩
  have c₁ := hf.comp (L := preReplacement pre L) rfl h₀.1
  have i₁ := hφ.comp (L := preReplacement pre L) rfl hσ₀ hf h₀.1 hp₀ hp
  have hp₂ : resolutionParity D + (0 + p) = resolutionParity T := by
    rw [← hp, ← hp₀, add_assoc]
  have i₂ := hσ₁.comp (L := (preReplacement pre L).trans L rfl) rfl i₁ h₁.1 c₁ hp₂ hp₁
  rw [zero_add, add_zero] at i₂
  rw [GradedMap.smul_comp, GradedMap.comp_smul, GradedMap.smul_comp]
  simp only [GradedMap.smul_smul]
  have e : (b * a)⁻¹ * (b * a) = 1 := inv_mul_cancel₀ (mul_ne_zero hb ha)
  have one : ∀ φ : GradedMap n D D', (1 : ℚ) • φ = φ := fun φ =>
    GradedMap.ext rfl (one_smul ℚ φ.component)
  rw [e, one]
  exact i₂

end DiagramMatching

end LinkHomology.KhovanovRozansky

end Canon

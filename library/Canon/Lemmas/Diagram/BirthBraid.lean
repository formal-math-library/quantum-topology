/-
Labelled braids of the two sides of a birth of a curve.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.InnerStrand
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SplitDiagram
import Canon.Lemmas.Knot.SplitUnionUnique
import Canon.Lemmas.Knot.LinkUnion

/-!
# Labelled braids at a birth

Every link has a labelled braid.  At the birth of a curve in a disc that the diagram does not meet
the link gains an unknot split off, so the braid of the old link read on one more strand is a braid
of the new one.

## Main results

* `Knot.Link.exists_labelledBraid`: every link has a labelled braid.
* `Knot.Link.isotopicB_of_split_component`: a split unknot is unique up to isotopy.
* `Diagram.PlaneDiagram.IsBirthIn.exists_labelledBraids`: the braids of the two sides of a birth.
-/

open scoped Manifold ContDiff

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

namespace Knot.Link

variable {n : ℕ}

/-- Every link is isotopic, component by component, to a closed braid with slots labelled by its
components. -/
theorem exists_labelledBraid (L : Link 𝓘(ℝ, E3) E3 n) :
    ∃ (s : ℕ) (w : List (Fin (s - 1) × Bool)) (f : Fin n → Fin s) (lab : Fin s → Fin n)
      (C : Link 𝓘(ℝ, E3) E3 n), Braid.IsClosedBraidFrom w f C ∧ C.IsotopicB L ∧
        (∀ k, lab (Braid.strandPerm w k) = lab k) ∧ ∀ c, lab (f c) = c := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨s, β, w, C, -, ⟨f, hC⟩, hiso⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  choose lab hlab huniq using hC.1
  exact ⟨s, w, f, lab, C, hC, hiso.trans h01.symm,
    fun k => huniq k _ (Equiv.Perm.sameCycle_apply_right.1 (hlab _)),
    fun c => (huniq _ c (Equiv.Perm.SameCycle.refl _ _)).symm⟩

/-- A link whose component `j₀` has a picture in the plane that misses the pictures of the others
becomes, renumbered and with that component raised, two groups in disjoint balls. -/
theorem exists_split_balls (P : Link 𝓘(ℝ, E3) E3 (n + 1)) (j₀ : Fin (n + 1))
    (hd : ∀ i s t, Diagram.vertProj (P (j₀.succAbove i) s) ≠ Diagram.vertProj (P j₀ t)) :
    ∃ (M : Link 𝓘(ℝ, E3) E3 (n + 1)) (p₁ p₂ : E3) (r₁ r₂ : ℝ),
      (P.reindex ((finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' j₀).symm)).IsotopicB M ∧
        Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂) ∧
        (M.sublink (Fin.castAddEmb 1)).IsotopicB (P.sublink (Fin.succAboveEmb j₀)) ∧
        (∀ i t, M (Fin.castAdd 1 i) t ∈ Metric.closedBall p₁ r₁) ∧
        (M.sublink (Fin.natAddEmb n)).IsotopicB (P.component j₀) ∧
        ∀ j t, M (Fin.natAdd n (j : Fin 1)) t ∈ Metric.closedBall p₂ r₂ := by
  set e : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' j₀).symm with he
  have e₁ : ∀ i : Fin n, e i.castSucc = j₀.succAbove i := fun i => by
    rw [he, Equiv.trans_apply, finSuccEquiv'_below (Fin.castSucc_lt_last i),
      finSuccEquiv'_symm_some]
  have e₂ : e (Fin.last n) = j₀ := by simp [he]
  have hlast : ∀ j : Fin 1, Fin.natAdd n j = Fin.last n := fun j => Fin.ext (by simp)
  obtain ⟨R, hR0, hR⟩ := P.exists_forall_norm_le
  set T : Fin (n + 1) → ℝ := Fin.snoc (fun _ => (0 : ℝ)) (2 * R + 1) with hT
  obtain ⟨M, hM, hMa⟩ := (P.reindex e).exists_isotopicB_add_vertical T fun i j s t h => by
    change Diagram.vertProj (P (e i) s) = Diagram.vertProj (P (e j) t) at h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => rw [e₁, e₂] at h; exact absurd h.symm (hd j t s)
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [e₁, e₂] at h; exact absurd h (hd i s t)
      | cast j => simp [hT]
  have hM₁ : ∀ i t, M (Fin.castAdd 1 i) t = P (j₀.succAbove i) t := fun i t => by
    show M i.castSucc t = _
    rw [hMa]
    show P (e i.castSucc) t + _ = _
    simp [hT, e₁]
  have hM₂ : ∀ j t, M (Fin.natAdd n (j : Fin 1)) t =
      P j₀ t + EuclideanSpace.single 2 (2 * R + 1) := fun j t => by
    rw [hlast, hMa]
    show P (e (Fin.last n)) t + _ = _
    simp [hT, e₂]
  refine ⟨M, 0, EuclideanSpace.single 2 (2 * R + 1), R, R, hM,
    Metric.closedBall_disjoint_closedBall ?_, ?_, fun i t => ?_, ?_, fun j t => ?_⟩
  · rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos] <;> linarith
  · rw [show M.sublink (Fin.castAddEmb 1) = P.sublink (Fin.succAboveEmb j₀) from Link.ext hM₁]
    exact IsotopicB.refl _
  · rw [hM₁, mem_closedBall_zero_iff]
    exact hR _ t
  · rw [show M.sublink (Fin.natAddEmb n) =
        (P.component j₀).translate (EuclideanSpace.single 2 (2 * R + 1)) from Link.ext hM₂]
    exact translate_isotopic _ _
  · rw [hM₂, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hR _ t

/-- Two links with an unknotted component whose picture misses the others are isotopic when the
rest of the one is isotopic to the rest of the other. -/
theorem isotopicB_of_split_component {P Q : Link 𝓘(ℝ, E3) E3 (n + 1)} (j₀ : Fin (n + 1))
    (hP : ∀ i s t, Diagram.vertProj (P (j₀.succAbove i) s) ≠ Diagram.vertProj (P j₀ t))
    (hQ : ∀ i s t, Diagram.vertProj (Q (j₀.succAbove i) s) ≠ Diagram.vertProj (Q j₀ t))
    (h : (P.sublink (Fin.succAboveEmb j₀)).IsotopicB (Q.sublink (Fin.succAboveEmb j₀)))
    (hP₀ : (P.component j₀).IsotopicB unknot) (hQ₀ : (Q.component j₀).IsotopicB unknot) :
    P.IsotopicB Q := by
  obtain ⟨M, p₁, p₂, r₁, r₂, hPM, hd, h₁, hb₁, h₂, hb₂⟩ := P.exists_split_balls j₀ hP
  obtain ⟨N, q₁, q₂, u₁, u₂, hQN, hd', k₁, hc₁, k₂, hc₂⟩ := Q.exists_split_balls j₀ hQ
  set e : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' j₀).symm
  have := (hPM.trans ((isotopicB_of_groups_in_disjoint_balls hd (h₁.trans h) hb₁ (h₂.trans hP₀) hb₂
    hd' k₁ hc₁ (k₂.trans hQ₀) hc₂).trans hQN.symm)).reindex e⁻¹
  rwa [reindex_reindex, reindex_reindex, mul_inv_cancel, reindex_one, reindex_one] at this

end Knot.Link

namespace Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A link with the diagram after a birth has, after an isotopy, the born component as an unknot
whose picture misses the others, and the others form a link with the diagram before. -/
theorem IsBirthIn.exists_split (h : D.IsBirthIn D' j₀ x r)
    {L' : Knot.Link 𝓘(ℝ, E3) E3 (n + 1)} (hL' : D'.IsDiagramOf L') :
    ∃ M : Knot.Link 𝓘(ℝ, E3) E3 (n + 1), L'.IsotopicB M ∧
      (∀ i s t, vertProj (M (j₀.succAbove i) s) ≠ vertProj (M j₀ t)) ∧
      D.IsDiagramOf (M.sublink (Fin.succAboveEmb j₀)) ∧
      (M.component j₀).IsotopicB Knot.unknot := by
  obtain ⟨M, hM, hp⟩ := hL'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hv : ∀ i t, vertProj (M i t) = D' i t := fun i t => (hp.1 i t).symm
  refine ⟨M, hM, fun i s t e => ?_, IsProjectionOf.isDiagramOf ⟨fun i t => ?_,
    fun i j s t e hne => ?_⟩, ?_⟩
  · rw [hv, hv, h1] at e
    exact h4 i s (e ▸ Metric.ball_subset_closedBall (h3 t))
  · exact (h1 i t).symm.trans (hp.1 _ t)
  · refine (h2 i s).symm.trans
      (hp.2 _ _ _ _ ((h1 i s).trans (e.trans (h1 j t).symm)) fun hs => hne ?_)
    exact ⟨Fin.succAbove_right_injective hs.1, hs.2⟩
  have hK : ∀ i t, vertProj (M.component j₀ i t) = D' j₀ t := fun _ t => hv j₀ t
  have hinj : ∀ i j s t, vertProj (M.component j₀ i s) = vertProj (M.component j₀ j t) →
      SameParam i j s t := fun i j s t e =>
    ⟨Subsingleton.elim i j, h5 s t (by rwa [hK, hK] at e)⟩
  have g₁ : ∀ i t, vertProj (deriv (M.component j₀ i) t) ≠ 0 := fun i t e => by
    obtain ⟨a, b⟩ := hp.deriv_apply j₀ t
    have e₀ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e
    have e₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e
    simp only [vertProj_apply_zero, vertProj_apply_one] at e₀ e₁
    refine D'.deriv_ne_zero j₀ t (PiLp.ext fun k => ?_)
    fin_cases k
    · exact a.symm.trans e₀
    · exact b.symm.trans e₁
  have hiso := (isProjectionOf_ofLink (M.component j₀) g₁
    (fun i j s t e hne => absurd (hinj i j s t e) hne)
    (fun i j k s t u e _ => .inl (hinj i j s t e))).isDiagramOf
  refine hiso.isotopic_unknot_of_crossingNumber_le_two (le_of_eq_of_le ?_ (Nat.zero_le 2))
  rw [crossingNumber, Set.ncard_eq_zero (finite_crossings _)]
  exact Set.eq_empty_of_forall_notMem fun p ⟨i, j, s, t, e₁, e₂, hne⟩ =>
    hne (hinj i j s t (e₁.trans e₂.symm))

/-- The braid of a link read on one more strand, the new slot labelled by the born component, is a
braid of the link after the birth. -/
theorem IsBirthIn.exists_closedBraid (h : D.IsBirthIn D' j₀ x r) {L : Knot.Link 𝓘(ℝ, E3) E3 n}
    {L' : Knot.Link 𝓘(ℝ, E3) E3 (n + 1)} (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L')
    {s : ℕ} {w : List (Fin (s - 1) × Bool)} {f : Fin n → Fin s} {lab : Fin s → Fin n}
    {C : Knot.Link 𝓘(ℝ, E3) E3 n} (hC : Braid.IsClosedBraidFrom w f C) (hCL : C.IsotopicB L)
    (hlab : ∀ k, lab (Braid.strandPerm w k) = lab k) (hf : ∀ c, lab (f c) = c) :
    let lab' : Fin (s + 1) → Fin (n + 1) := Fin.snoc (j₀.succAbove ∘ lab) j₀
    ∃ (f' : Fin (n + 1) → Fin (s + 1)) (C' : Knot.Link 𝓘(ℝ, E3) E3 (n + 1)),
      Braid.IsClosedBraidFrom (w.map Braid.liftLetter) f' C' ∧ C'.IsotopicB L' ∧
        (∀ k, lab' (Braid.strandPerm (w.map Braid.liftLetter) k) = lab' k) ∧
        ∀ c, lab' (f' c) = c := by
  obtain ⟨C', hC', hd, hsub, hcomp⟩ := hC.exists_innerStrand j₀
  obtain ⟨M, hM, hdM, hDM, hM₀⟩ := h.exists_split hL'
  refine ⟨_, C', hC', (Knot.Link.isotopicB_of_split_component j₀ hd hdM
    (hsub.trans (hCL.trans (hL.isotopic hDM))) (hcomp ▸ Knot.Link.IsotopicB.refl _) hM₀).trans
      hM.symm, fun k => ?_, fun c => ?_⟩
  · induction k using Fin.lastCases with
    | last => rw [Braid.strandPerm_map_liftLetter_last]
    | cast k =>
      rw [Braid.strandPerm_map_liftLetter_castSucc]
      simp [hlab]
  · rcases Fin.eq_self_or_eq_succAbove j₀ c with rfl | ⟨c, rfl⟩ <;> simp [hf]

/-- The two sides of a birth have labelled braids that differ by one idle strand. -/
theorem IsBirthIn.exists_labelledBraids (h : D.IsBirthIn D' j₀ x r)
    {L : Knot.Link 𝓘(ℝ, E3) E3 n} {L' : Knot.Link 𝓘(ℝ, E3) E3 (n + 1)} (hL : D.IsDiagramOf L)
    (hL' : D'.IsDiagramOf L') :
    ∃ (s : ℕ) (w : List (Fin (s - 1) × Bool)) (f : Fin n → Fin s) (lab : Fin s → Fin n)
      (C : Knot.Link 𝓘(ℝ, E3) E3 n) (w' : List (Fin (s + 1 - 1) × Bool))
      (f' : Fin (n + 1) → Fin (s + 1)) (C' : Knot.Link 𝓘(ℝ, E3) E3 (n + 1)),
      Braid.IsClosedBraidFrom w f C ∧ C.IsotopicB L ∧
        (∀ k, lab (Braid.strandPerm w k) = lab k) ∧ (∀ c, lab (f c) = c) ∧
        Braid.BraidGroup.mk (s + 1) (FreeGroup.mk w') =
          Braid.BraidGroup.inclSucc s (Braid.BraidGroup.mk s (FreeGroup.mk w)) ∧
        Braid.IsClosedBraidFrom w' f' C' ∧ C'.IsotopicB L' ∧
        let lab' : Fin (s + 1) → Fin (n + 1) := Fin.snoc (j₀.succAbove ∘ lab) j₀
        (∀ k, lab' (Braid.strandPerm w' k) = lab' k) ∧ ∀ c, lab' (f' c) = c := by
  obtain ⟨s, w, f, lab, C, hC, hCL, hlab, hf⟩ := L.exists_labelledBraid
  obtain ⟨f', C', hC', hCL', h'⟩ := h.exists_closedBraid hL hL' hC hCL hlab hf
  exact ⟨s, w, f, lab, C, _, f', C', hC, hCL, hlab, hf, Braid.BraidGroup.mk_map_liftLetter w,
    hC', hCL', h'⟩

end Diagram.PlaneDiagram

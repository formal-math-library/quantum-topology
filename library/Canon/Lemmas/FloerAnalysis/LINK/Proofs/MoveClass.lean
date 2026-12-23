/-
The class of numbered diagrams on which the minus complexes of a link are compared.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.BalancedIsotopy
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.BalancedStart
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepValidity
import Canon.Lemmas.FloerAnalysis.LINK.Renumber
import Canon.Lemmas.FloerAnalysis.Stab.Admissible

/-!
# Comparable numbered diagrams

A numbered diagram is comparable for a map of its pairs to components when its pairs are balanced
on the components, its further points are distinct and it is admissible.  Comparable diagrams are
valid and filtered by the components.  Moves with an admissible end, stabilisations, free
stabilisations, renumberings and the interchange of the families keep them comparable.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.IsComparable`: the class.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsComparable.isValid`: comparable diagrams are valid.
* `FloerAnalysis.Link.LinkPointed.IsComparable.of_isMove`, `of_isStabilisation`, `of_isFreeStep`,
  `renumber`, `dual`, `moved_withZ`: the operations that keep the class.
* `FloerAnalysis.Link.LinkPointed.IsDiagramOfLink.isComparable`: diagrams of links.
-/

open Set Function Metric Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P Q : LinkPointed k}

/-- A matching map which is injective on the further points keeps them distinct. -/
theorem Matches.injective_z {f : P.D.Surface → Q.D.Surface} (h : P.Matches Q f)
    (hf : InjOn f (range P.z)) (hz : Injective P.z) : Injective Q.z := fun a b hab =>
  hz (hf (mem_range_self a) (mem_range_self b) ((h a).2.trans (hab.trans (h b).2.symm)))

/-- Distinct further points stay distinct under moves. -/
theorem injective_z_of_isMove (hz : Injective P.z) (h : P.IsMove Q) : Injective Q.z := by
  rcases h with ⟨e, -, hm⟩ | ⟨e, hm, -, -⟩ | ⟨e, hm, -⟩ | h | h
  · exact hm.injective_z e.injective.injOn hz
  · exact hm.injective_z e.injective.injOn hz
  · exact hm.injective_z e.injective.injOn hz
  · obtain ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hm⟩ := h
    refine hm.injective_z (f.injOn.mono (range_subset_iff.2 fun i => ?_)) hz
    rw [hs]
    exact fun h => hp (Or.inr ⟨i, h⟩)
  · obtain ⟨p, a, b, c, f, -, -, -, -, -, -, -, -, -, hm⟩ := h
    exact fun i j hij => hz (by rw [← (hm i).2, hij, (hm j).2])

/-- A free stabilisation of distinct further points has distinct further points. -/
theorem IsFreeStep.injective_z {i : Fin k} {Q : LinkPointed (k + 1)} (hQ : P.IsFreeStep i Q)
    (hz : Injective P.z) : Injective Q.z := by
  obtain ⟨ψ, O, h, e, -, -, -, hold, hi₁, hnew⟩ := hQ
  have hmem : ∀ c : ℂ, ‖c‖ ≤ 2 → c ∈ closedBall (0 : ℂ) 2 := fun c hc =>
    mem_closedBall_zero_iff.2 hc
  have hne : ∀ (c : ℂ) (j : Fin k), ‖c‖ ≤ 2 → j ≠ i → ψ c ≠ P.z j := fun c j hc hj he =>
    h.notMem (hmem c hc) (Or.inr ⟨⟨j, he.symm⟩, fun hp => hj (hz (he.symm.trans hp))⟩)
  have hpm : ψ 1 ≠ ψ (-1) := fun he => by
    have := h.isDisc.injOn (h.subset (hmem 1 (by norm_num))) (h.subset (hmem (-1) (by norm_num))) he
    norm_num at this
  -- the further points of the stabilised diagram, before the diffeomorphism
  let g : Fin (k + 1) → P.D.Surface :=
    Fin.snoc (fun j => if j = i then ψ 1 else P.z j) (ψ (-1))
  have hg : ∀ j, Q.z j = e (g j) := fun j => by
    induction j using Fin.lastCases with
    | last => simp [g, hnew]
    | cast j =>
      rcases eq_or_ne j i with rfl | hj
      · simp [g, hi₁]
      · simp [g, hj, hold j hj]
  have hginj : Injective g := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hab
        split at hab
        · exact absurd hab.symm hpm
        · next hb => exact absurd hab (hne (-1) b (by norm_num) hb)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hab
        split at hab
        · exact absurd hab hpm
        · next ha => exact absurd hab.symm (hne (-1) a (by norm_num) ha)
      | cast b =>
        simp only [g, Fin.snoc_castSucc] at hab
        split at hab <;> rename_i ha <;> split at hab <;> rename_i hb
        · rw [ha, hb]
        · exact absurd hab (hne 1 b (by norm_num) hb)
        · exact absurd hab.symm (hne 1 a (by norm_num) ha)
        · rw [hz hab]
  exact fun a b hab => hginj (e.injective ((hg a).symm.trans (hab.trans (hg b))))

/-- The pairs are balanced on the components, the further points are distinct and the diagram is
admissible. -/
structure IsComparable (P : LinkPointed k) (comp : Fin k → Fin r) : Prop where
  /-- The pairs are balanced on the components. -/
  isBalanced : P.IsBalanced comp
  /-- The further points are distinct. -/
  injective : Injective P.z
  /-- The diagram is admissible. -/
  isAdmissible : P.D.IsAdmissible

namespace IsComparable

/-- Comparable diagrams are valid. -/
theorem isValid (h : P.IsComparable comp) : P.IsValid comp :=
  h.isBalanced.isValid h.isAdmissible

/-- Comparable diagrams are filtered by the components. -/
theorem isComponentFiltered (h : P.IsComparable comp) : P.IsComponentFiltered comp :=
  h.isBalanced.isComponentFiltered h.injective

/-- A move with an admissible end keeps the class. -/
theorem of_isMove (h : P.IsComparable comp) (hmove : P.IsMove Q) (hQ : Q.D.IsAdmissible) :
    Q.IsComparable comp :=
  ⟨h.isBalanced.of_isMove hmove, injective_z_of_isMove h.injective hmove, hQ⟩

/-- A stabilisation keeps the class. -/
theorem of_isStabilisation (h : P.IsComparable comp) (hs : P.IsStabilisation Q) :
    Q.IsComparable comp := by
  refine h.of_isMove (.inr (.inr (.inr (.inl hs)))) ?_
  obtain ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := hs
  exact PointedDiagram.IsStabilisation.isAdmissible (z := range P.z) (z' := range Q.z)
    ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm.image_range_w, hm.image_range_z⟩
    h.isAdmissible

/-- A free stabilisation keeps the class. -/
theorem of_isFreeStep {i : Fin k} {Q : LinkPointed (k + 1)} (h : P.IsComparable comp)
    (hQ : P.IsFreeStep i Q) : Q.IsComparable (Fin.snoc comp (comp i)) :=
  ⟨h.isBalanced.of_isFreeStep (fun _ hj => h.injective.ne hj) hQ, hQ.injective_z h.injective,
    hQ.isAdmissible h.isAdmissible⟩

/-- Renumbering the pairs keeps the class. -/
theorem renumber (h : P.IsComparable comp) (σ : Equiv.Perm (Fin k)) :
    (P.renumber σ).IsComparable (comp ∘ σ.symm) :=
  ⟨h.isBalanced.renumber σ, h.injective.comp σ.symm.injective, h.isAdmissible⟩

/-- Interchanging the families keeps the class. -/
theorem dual (h : P.IsComparable comp) : P.dual.IsComparable comp :=
  ⟨h.isBalanced.dual, h.injective, Duality.isAdmissible_dual _ h.isAdmissible⟩

/-- Moving the points inside their regions keeps the class, when the further points stay
distinct. -/
theorem moved_withZ (h : P.IsComparable comp) (w' : Fin k → P.D.Surface)
    (hw' : ∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i))
    {z' : Fin k → P.D.Surface}
    (hz' : ∀ i, z' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i))
    (hinj : Injective z') : ((P.moved w' hw').withZ z').IsComparable comp :=
  ⟨h.isBalanced.moved_withZ w' hw' hz', hinj,
    (Grid.isAdmissible_moveBasepoints P.D _ (P.moved_mem_region w' hw')).2 h.isAdmissible⟩

end IsComparable

/-- The further points of a diagram of a link are distinct. -/
theorem IsDiagramOfLink.injective_z {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M r}
    (h : P.IsDiagramOfLink o L comp) : Injective P.z := by
  obtain ⟨H₁, H₂, ι, -, hL, -⟩ := h
  exact Injective.of_comp (f := ι) hL.isPointed.2.basepoint_injective

/-- **An admissible diagram of a link in the three-sphere is comparable.** -/
theorem IsDiagramOfLink.isComparable
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
    (h : P.IsDiagramOfLink o L comp) (hadm : P.D.IsAdmissible) : P.IsComparable comp :=
  ⟨h.isBalanced, h.injective_z, hadm⟩

end FloerAnalysis.Link.LinkPointed

end

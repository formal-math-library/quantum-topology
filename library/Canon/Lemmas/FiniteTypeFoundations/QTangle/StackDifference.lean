/-
Stacks that differ in a deep part.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CanonicalLift
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueVertices
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks

/-!
# Stacks that differ in a deep part

Two stacks without circles with a common lower part, whose upper parts have the same components
and arcs with the same ends, have the same components made of the same pieces. If the series of
the upper parts differ first in degree `k + 1`, by diagrams with at least `k` vertices, so do
those of the stacks, and the part with `k` vertices of the difference is that of the upper parts
with renamed colours.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsLinkedStack.eq_of_ends`: the pieces agree.
* `FiniteTypeFoundations.QTangleDecomposition.IsLinkedStack.lift_eq`: no difference below `k + 1`.
* `FiniteTypeFoundations.QTangleDecomposition.IsLinkedStack.openVertexPart_sub`: the first difference.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

open Jacobi StrandChord
open StrandChord.CompletedChordAlgebra (pull)

variable {X Y Z : Type} {D D' : QTangleDecomposition X} {A A' : QTangleDecomposition Y}
  {B : QTangleDecomposition Z} {c c' : X → List (Y ⊕ Z)}

/-- **Stacks with the same ends consist of the same pieces.** -/
theorem IsLinkedStack.eq_of_ends (h : D.IsLinkedStack A B c) (h' : D'.IsLinkedStack A' B c')
    (hA : A.IsMatching A' (Equiv.refl Y)) (hD : ∀ x, D.closed x = false)
    (hD' : ∀ x, D'.closed x = false) (he : ∀ x, D'.entryPlace x = D.entryPlace x) : c' = c := by
  have hlink : ∀ t t', Link A' B t t' → Link A B t t' := by
    rintro (y | z) (y' | z') hl
    · exact hl.elim
    · obtain ⟨hy, hz, i, hi, hi'⟩ := hl
      exact ⟨(hA.closed y).trans hy, hz, i, (hA.exit y hy).trans hi, hi'⟩
    · obtain ⟨hy, hz, i, hi, hi'⟩ := hl
      exact ⟨(hA.closed y').trans hy, hz, i, hi, (hA.entry y' hy).trans hi'⟩
    · exact hl.elim
  have hstart : ∀ t, StartsOutside A' B t →
      StartsOutside A B t ∧ Sum.elim A.entryPlace B.entryPlace t =
        Sum.elim A'.entryPlace B.entryPlace t := by
    rintro (y | z) ⟨e, e'⟩
    · exact ⟨⟨(hA.closed y).trans e, by rw [← e']; exact congrArg Prod.fst (hA.entry y e)⟩,
        hA.entry y e⟩
    · exact ⟨⟨e, e'⟩, rfl⟩
  have hend : ∀ t, EndsOutside A' B t → EndsOutside A B t := by
    rintro (y | z) ⟨e, e'⟩
    · exact ⟨(hA.closed y).trans e, by rw [← e']; exact congrArg Prod.fst (hA.exit y e)⟩
    · exact ⟨e, e'⟩
  funext x
  obtain ⟨hs, hl⟩ := h.linkage.arc x (hD x)
  obtain ⟨hs', hl'⟩ := h'.linkage.arc x (hD' x)
  refine (eq_of_isChain_link (h.linkage.ne_nil x) (h'.linkage.ne_nil x)
    (h.joining.toIsCutting.nodup x) (h'.joining.toIsCutting.nodup x) (h.linkage.chain x)
    ((h'.linkage.chain x).imp fun _ _ => hlink _ _) ?_
    (fun u hu => absurd hl hu.not_endsOutside)
    (fun u hu => absurd (hend _ hl') hu.not_endsOutside)).symm
  have hh := (h.entry x (hD x)).symm.trans ((he x).symm.trans (h'.entry x (hD' x)))
  obtain ⟨hs'', e⟩ := hstart _ hs'
  rw [← e] at hh
  generalize (c x).head (h.linkage.ne_nil x) = t at hs hh
  generalize (c' x).head (h'.linkage.ne_nil x) = t' at hs'' hh
  rcases t with y | z <;> rcases t' with y' | z'
  · exact congrArg Sum.inl (A.eq_of_entryPlace_eq hs.1 hs''.1 hh)
  · exact absurd (hs.2.symm.trans ((congrArg Prod.fst hh).trans hs''.2)) (by simp)
  · exact absurd (hs.2.symm.trans ((congrArg Prod.fst hh).trans hs''.2)) (by simp)
  · exact congrArg Sum.inr (B.eq_of_entryPlace_eq hs.1 hs''.1 hh)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {Φ : CompletedChordAlgebra ℚ (Fin 3)} {nA nA' : Y → ℕ} {nB : Z → ℕ} {nD nD' : X → ℕ} {k : ℕ}

/-- The series of the pieces of a stack read on intervals. -/
theorem IsStack.exists_chordsToJacobi (h : D.IsStack A B c) (hD : ∀ x, D.closed x = false)
    (hn : ∀ x, nD x = ((c x).map (Sum.elim nA nB)).sum) :
    ∃ hj : IsJoining (skeletonKinds fun _ : Y ⊕ Z => false) (skeletonKinds fun _ : X => false) c,
      ∀ d, chordsToJacobi ℚ (fun _ => false)
          (GradedCompletion.component _ d (D.withNu Φ nD)) =
        joinSpace ℚ hj (chordsToJacobi ℚ (fun _ => false) (GradedCompletion.component _ d
          (pull ℚ (Sum.elim some fun _ => none) (A.withNu Φ nA) *
            pull ℚ (Sum.elim (fun _ => none) some) (B.withNu Φ nB)))) := by
  suffices key : ∀ cl, D.closed = cl →
      ∃ hj : IsJoining (skeletonKinds fun _ : Y ⊕ Z => false) (skeletonKinds cl) c,
        ∀ d, chordsToJacobi ℚ cl (GradedCompletion.component _ d (D.withNu Φ nD)) =
          joinSpace ℚ hj (chordsToJacobi ℚ (fun _ => false) (GradedCompletion.component _ d
            (pull ℚ (Sum.elim some fun _ => none) (A.withNu Φ nA) *
              pull ℚ (Sum.elim (fun _ => none) some) (B.withNu Φ nB)))) from
    key _ (funext hD)
  rintro _ rfl
  refine ⟨h.isJoining, fun d => ?_⟩
  rw [← completedChordsToJacobi_apply, ← completedChordsToJacobi_apply]
  exact h.completedChordsToJacobi_withNu Φ nA nB nD hn d

variable (h : D.IsLinkedStack A B c) (h' : D'.IsLinkedStack A' B c')
  (hA : A.IsMatching A' (Equiv.refl Y)) (hD : ∀ x, D.closed x = false)
  (hD' : ∀ x, D'.closed x = false) (he : ∀ x, D'.entryPlace x = D.entryPlace x)
  (hn : ∀ x, nD x = ((c x).map (Sum.elim nA nB)).sum)
  (hn' : ∀ x, nD' x = ((c' x).map (Sum.elim nA' nB)).sum)
  (hdeep : A.withNu Φ nA - A'.withNu Φ nA' ∈
    GradedCompletion.degreeGE (ChordAlgebra.degreePart ℚ Y) (k + 1))

include h h' hA hD hD' he hn hn' in
/-- The difference of two stacks is that of the upper parts beside the lower one, joined. -/
theorem IsLinkedStack.exists_chordsToJacobi_sub :
    ∃ hj : IsJoining (skeletonKinds fun _ : Y ⊕ Z => false) (skeletonKinds fun _ : X => false) c,
      ∀ d, chordsToJacobi ℚ (fun _ => false) (GradedCompletion.component _ d (D.withNu Φ nD) -
          GradedCompletion.component _ d (D'.withNu Φ nD')) =
        joinSpace ℚ hj (chordsToJacobi ℚ (fun _ => false)
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal d,
            ChordAlgebra.pull ℚ (Sum.elim some fun _ => none)
                (GradedCompletion.component _ q.1 (A.withNu Φ nA - A'.withNu Φ nA')) *
              ChordAlgebra.pull ℚ (Sum.elim (fun _ => none) some)
                (GradedCompletion.component _ q.2 (B.withNu Φ nB)))) := by
  obtain rfl := h.eq_of_ends h' hA hD hD' he
  obtain ⟨hj, e⟩ := h.toIsStack.exists_chordsToJacobi (Φ := Φ) hD hn
  obtain ⟨hj', e'⟩ := h'.toIsStack.exists_chordsToJacobi (Φ := Φ) hD' hn'
  refine ⟨hj, fun d => ?_⟩
  rw [map_sub, e, e', ← map_sub, ← map_sub, ← map_sub, ← sub_mul, ← map_sub,
    GradedCompletion.component_mul]
  simp only [CompletedChordAlgebra.component_pull]

include h h' hA hD hD' he hn hn' hdeep in
/-- **No difference below `k + 1`.** -/
theorem IsLinkedStack.lift_eq {d : ℕ} (hd : d ≤ k) :
    (canonicalLift (D.withNu Φ nD)).1 d = (canonicalLift (D'.withNu Φ nD')).1 d := by
  obtain ⟨hj, e⟩ := h.exists_chordsToJacobi_sub h' hA hD hD' he hn hn'
  have e := e d
  rw [Finset.sum_eq_zero fun q hq => ?_, map_zero, map_zero, map_sub, sub_eq_zero] at e
  swap
  · have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [GradedCompletion.mem_degreeGE.mp hdeep q.1 (by omega), map_zero, zero_mul]
  show intervalEquiv.symm _ = intervalEquiv.symm _
  rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply, e]

include h h' hA hD hD' he hn hn' hdeep in
/-- **The first difference**, in the part with `j ≤ k` vertices. -/
theorem IsLinkedStack.openVertexPart_sub
    (hB : GradedCompletion.component (ChordAlgebra.degreePart ℚ Z) 0 (B.withNu Φ nB) = 1)
    (hk : GradedCompletion.component (ChordAlgebra.degreePart ℚ Y) (k + 1)
      (A.withNu Φ nA - A'.withNu Φ nA') ∈ chordVertexSpan Y k)
    (o : Y → X) (ho : ∀ x y, Sum.inl y ∈ c x → o y = x) {j : ℕ} (hjk : j ≤ k) :
    openVertexPart X j (GradedCompletion.component _ (k + 1) (D.withNu Φ nD) -
        GradedCompletion.component _ (k + 1) (D'.withNu Φ nD')) =
      if j = k then DiagramSpace.recolour ℚ o (openVertexPart Y k
        (GradedCompletion.component _ (k + 1) (A.withNu Φ nA - A'.withNu Φ nA')))
      else 0 := by
  classical
  obtain ⟨hj, e⟩ := h.exists_chordsToJacobi_sub h' hA hD hD' he hn hn'
  have e := e (k + 1)
  rw [Finset.sum_eq_single (k + 1, 0) (fun q hq hne => ?_) (fun hne => absurd
      ((Finset.HasAntidiagonal.mem_antidiagonal (n := k + 1) (a := (k + 1, 0))).mpr rfl) hne), hB, map_one,
    mul_one] at e
  swap
  · have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [GradedCompletion.mem_degreeGE.mp hdeep q.1 (by
      by_contra hlt
      exact hne (Prod.ext (by omega) (by omega))), map_zero, zero_mul]
  have hf : ∀ (u : Y ⊕ Z) (y : Y),
      (Sum.elim some fun _ : Z => none : Y ⊕ Z → Option Y) u = some y ↔ Sum.inl y = u := by
    rintro (u | u) y <;> simp [eq_comm]
  rw [chordsToJacobi_pull_embed (e := (Sum.inl : Y → Y ⊕ Z)) Sum.inl_injective hf] at e
  have hv : joinSpace ℚ (isJoining_embedPieces (Sum.inl : Y → Y ⊕ Z))
      (chordsToJacobi ℚ (fun _ => false) (GradedCompletion.component _ (k + 1)
        (A.withNu Φ nA - A'.withNu Φ nA'))) ∈ vertexSpan (Y ⊕ Z) k :=
    joinSpace_mem_vertexSpan _ hk
  simp only [openVertexPart, LinearMap.comp_apply]
  change DiagramSpace.keep ℚ _ (ofOpenSpace X (intervalEquiv.symm _)) = _
  rw [e]
  split_ifs with hjk'
  swap
  · exact keep_vertexCount_symm_eq_zero (by omega) (joinSpace_mem_vertexSpan _ hv)
  subst hjk'
  let o' : Y ⊕ Z → X := fun t => (h.joining.toIsCutting.cover t).choose
  have ho' : ∀ x, ∀ t ∈ c x, o' t = x := fun x t ht => by
    by_contra hne
    exact h.joining.toIsCutting.disjoint _ _ hne
      (h.joining.toIsCutting.cover t).choose_spec ht
  rw [keep_vertexCount_symm_joinSpace hj o' ho' hv,
    keep_vertexCount_symm_joinSpace (isJoining_embedPieces Sum.inl) Sum.inl
      (fun t y hy => by
        simp only [embedPieces, Finset.mem_toList, Finset.mem_filter] at hy
        exact hy.2) hk,
    DiagramSpace.recolour_recolour_apply]
  refine congrArg (fun f => DiagramSpace.recolour ℚ f _) (funext fun y => ?_)
  exact (ho _ y (h.joining.toIsCutting.cover (Sum.inl y)).choose_spec).symm

end FiniteTypeFoundations.QTangleDecomposition

end

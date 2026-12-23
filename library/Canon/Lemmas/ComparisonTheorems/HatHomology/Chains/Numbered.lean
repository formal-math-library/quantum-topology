/-
Lemmas only: moves of marked diagrams come from moves of diagrams with numbered points.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Vanishing

/-!
# Numbering the marked points along a chain of moves

Some results on moves are proved for diagrams whose basepoints and further points are numbered.  A
move carries the marked points along, so it carries their numbering: a chain of moves of marked
diagrams that starts at a numbered one is the chain under moves of numbered diagrams.

## Main definitions

* `ComparisonTheorems.HatHomology.marked`: the marked diagram under a numbered one.

## Main results

* `ComparisonTheorems.HatHomology.exists_isMove_of_moveStep`: one move.
* `ComparisonTheorems.HatHomology.exists_isMoves_of_moveSteps`: a chain of moves.
* `ComparisonTheorems.HatHomology.exists_marked_eq`: every diagram with as many further points as
  basepoints is under a numbered one.
* `ComparisonTheorems.HatHomology.card_eq_of_moveSteps`: moves keep this equality of numbers.
-/

open Set Function Manifold3 Relation FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {k : ℕ}

/-- The marked diagram under a numbered one. -/
def marked (P : LinkPointed k) : MarkedDiagram := ⟨P.D, (finite_range P.z).toFinset⟩

/-- The further points of the marked diagram are the numbered ones. -/
@[simp]
theorem coe_marked (P : LinkPointed k) :
    ((marked P).2 : Set (marked P).1.Surface) = range P.z :=
  (finite_range P.z).coe_toFinset

/-- **One move** from the marked diagram under a numbered one is under a move of numbered
diagrams. -/
theorem exists_isMove_of_moveStep (P : LinkPointed k) {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : MoveStep ⟨P.D, range P.z⟩ Q) :
    ∃ Q' : LinkPointed k, P.IsMove Q' ∧
      (⟨Q'.D, range Q'.z⟩ : Σ E : PointedDiagram, Set E.Surface) = Q := by
  obtain ⟨E, Z⟩ := Q
  replace h : P.D.IsMove (range P.z) E Z := h
  rcases h with ⟨e, he, rfl⟩ | ⟨e, hw, rfl, hl, hu⟩ | ⟨e, hw, rfl, hcase⟩ |
    ⟨p, a, b, c, f, hp, h2, h3, h4, h5, h6, h7, h8, h9, hw, rfl⟩ |
    ⟨p, a, b, c, f, hp, h2, h3, h4, h5, h6, h7, h8, h9, hw, hz⟩
  · exact ⟨⟨E, e ∘ P.w, e ∘ P.z, e.injective.comp P.w_injective, by
      rw [range_comp, P.range_w, he.2.2.2]⟩, .inl ⟨e, he, fun _ => ⟨rfl, rfl⟩⟩,
      by simp only [range_comp]⟩
  · exact ⟨⟨E, e ∘ P.w, e ∘ P.z, e.injective.comp P.w_injective, by
      rw [range_comp, P.range_w, hw]⟩, .inr (.inl ⟨e, fun _ => ⟨rfl, rfl⟩,
        by simpa only [range_comp] using hl, by simpa only [range_comp] using hu⟩),
      by simp only [range_comp]⟩
  · exact ⟨⟨E, e ∘ P.w, e ∘ P.z, e.injective.comp P.w_injective, by
      rw [range_comp, P.range_w, hw]⟩, .inr (.inr (.inl ⟨e, fun _ => ⟨rfl, rfl⟩,
        by simpa only [range_comp] using hcase⟩)), by simp only [range_comp]⟩
  · have hsrc : ∀ i, P.w i ∈ f.source := fun i => h3 ▸ fun hi => hp (Or.inl (Or.inr
      (P.range_w ▸ (mem_singleton_iff.1 hi) ▸ mem_range_self i)))
    exact ⟨⟨E, f ∘ P.w, f ∘ P.z, fun i j hij => P.w_injective (f.injOn (hsrc i) (hsrc j) hij), by
      rw [range_comp, P.range_w, hw]⟩, .inr (.inr (.inr (.inl ⟨p, a, b, c, f, hp, h2, h3, h4, h5,
        h6, h7, h8, h9, fun _ => ⟨rfl, rfl⟩⟩))), by simp only [range_comp]⟩
  · have hwt : ∀ i, P.w i ∈ f.target ∧ f.symm (P.w i) ∈ range E.w := fun i => by
      obtain ⟨y, hy, hyi⟩ : P.w i ∈ f '' range E.w := hw ▸ P.range_w ▸ mem_range_self i
      have hys : y ∈ f.source := h3 ▸ fun h => hp (Or.inl (Or.inr (mem_singleton_iff.1 h ▸ hy)))
      exact hyi ▸ ⟨f.map_source hys, (f.left_inv hys).symm ▸ hy⟩
    have hzt : ∀ i, P.z i ∈ f.target ∧ f.symm (P.z i) ∈ Z := fun i => by
      obtain ⟨y, hy, hyi⟩ : P.z i ∈ f '' Z := hz ▸ mem_range_self i
      have hys : y ∈ f.source := h3 ▸ fun h => hp (Or.inr (mem_singleton_iff.1 h ▸ hy))
      exact hyi ▸ ⟨f.map_source hys, (f.left_inv hys).symm ▸ hy⟩
    have hrw : range (f.symm ∘ P.w) = range E.w := by
      refine Subset.antisymm (range_subset_iff.2 fun i => (hwt i).2) fun y hy => ?_
      have hys : y ∈ f.source := h3 ▸ fun h => hp (Or.inl (Or.inr (mem_singleton_iff.1 h ▸ hy)))
      obtain ⟨i, hi⟩ : f y ∈ range P.w := P.range_w ▸ hw ▸ mem_image_of_mem f hy
      exact ⟨i, (congrArg f.symm hi).trans (f.left_inv hys)⟩
    have hrz : range (f.symm ∘ P.z) = Z := by
      refine Subset.antisymm (range_subset_iff.2 fun i => (hzt i).2) fun y hy => ?_
      have hys : y ∈ f.source := h3 ▸ fun h => hp (Or.inr (mem_singleton_iff.1 h ▸ hy))
      obtain ⟨i, hi⟩ : f y ∈ range P.z := hz ▸ mem_image_of_mem f hy
      exact ⟨i, (congrArg f.symm hi).trans (f.left_inv hys)⟩
    exact ⟨⟨E, f.symm ∘ P.w, f.symm ∘ P.z, fun i j hij =>
      P.w_injective (f.symm.injOn (hwt i).1 (hwt j).1 hij), hrw⟩,
      .inr (.inr (.inr (.inr ⟨p, a, b, c, f, hrz.symm ▸ hp, h2, h3, h4, h5, h6, h7, h8, h9,
        fun i => ⟨f.right_inv (hwt i).1, f.right_inv (hzt i).1⟩⟩))), by simp only [hrz]⟩

/-- Moves of numbered diagrams are moves of the marked diagrams under them. -/
theorem moveStep_marked {P Q : LinkPointed k} (h : P.IsMove Q) :
    MoveStep ⟨(marked P).1, ((marked P).2 : Set (marked P).1.Surface)⟩
      ⟨(marked Q).1, ((marked Q).2 : Set (marked Q).1.Surface)⟩ := by
  rw [coe_marked, coe_marked]
  exact h.isMove

/-- **A chain of moves** from the marked diagram under a numbered one is under a chain of moves of
numbered diagrams. -/
theorem exists_isMoves_of_moveSteps {P : LinkPointed k} {Q : Σ E : PointedDiagram, Set E.Surface}
    (h : ReflTransGen MoveStep ⟨P.D, range P.z⟩ Q) :
    ∃ Q' : LinkPointed k, ReflTransGen LinkPointed.IsMove P Q' ∧
      (⟨Q'.D, range Q'.z⟩ : Σ E : PointedDiagram, Set E.Surface) = Q := by
  induction h with
  | refl => exact ⟨P, .refl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨R, hR, rfl⟩ := ih
    obtain ⟨Q', hQ', hQ⟩ := exists_isMove_of_moveStep R hstep
    exact ⟨Q', hR.tail hQ', hQ⟩

/-- A diagram with as many further points as basepoints is under a numbered one. -/
theorem exists_marked_eq (P : MarkedDiagram) (h : P.2.card = P.1.k) :
    ∃ (k : ℕ) (L : LinkPointed k), Injective L.z ∧ marked L = P := by
  obtain ⟨D, z⟩ := P
  have e : Fin D.k ≃ z := (z.equivFinOfCardEq h).symm
  refine ⟨D.k, ⟨D, D.w, fun i => e i, D.w_injective, rfl⟩,
    Subtype.val_injective.comp e.injective, ?_⟩
  have : (finite_range fun i => (e i : D.Surface)).toFinset = z := by
    refine Finset.coe_injective ?_
    rw [Finite.coe_toFinset]
    exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact congrArg (Sigma.mk D) this

/-- A move keeps the number of further points and that of basepoints. -/
theorem ncard_eq_of_moveStep {P Q : Σ E : PointedDiagram, Set E.Surface} (h : MoveStep P Q) :
    Q.2.ncard = P.2.ncard ∧ (range Q.1.w).ncard = (range P.1.w).ncard := by
  obtain ⟨D, Y⟩ := P
  obtain ⟨E, Z⟩ := Q
  replace h : D.IsMove Y E Z := h
  rcases h with ⟨e, he, rfl⟩ | ⟨e, hw, rfl, -⟩ | ⟨e, hw, rfl, -⟩ |
    ⟨p, a, b, c, f, hp, -, h3, -, -, -, -, -, -, hw, rfl⟩ |
    ⟨p, a, b, c, f, hp, -, h3, -, -, -, -, -, -, hw, rfl⟩
  · exact ⟨ncard_image_of_injective _ e.injective,
      (congrArg ncard he.2.2.2.symm).trans (ncard_image_of_injective _ e.injective)⟩
  · exact ⟨ncard_image_of_injective _ e.injective,
      (congrArg ncard hw.symm).trans (ncard_image_of_injective _ e.injective)⟩
  · exact ⟨ncard_image_of_injective _ e.injective,
      (congrArg ncard hw.symm).trans (ncard_image_of_injective _ e.injective)⟩
  · have hsub : ∀ y ∈ range D.w ∪ Y, y ∈ f.source := fun y hy => h3 ▸ fun h =>
      hp (mem_singleton_iff.1 h ▸ hy.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    exact ⟨(f.injOn.mono fun y hy => hsub y (Or.inr hy)).ncard_image,
      (congrArg ncard hw.symm).trans
        ((f.injOn.mono fun y hy => hsub y (Or.inl hy)).ncard_image)⟩
  · have hsub : ∀ y ∈ range E.w ∪ Z, y ∈ f.source := fun y hy => h3 ▸ fun h =>
      hp (mem_singleton_iff.1 h ▸ hy.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    exact ⟨((f.injOn.mono fun y hy => hsub y (Or.inr hy)).ncard_image).symm,
      ((congrArg ncard hw.symm).trans
        ((f.injOn.mono fun y hy => hsub y (Or.inl hy)).ncard_image)).symm⟩

/-- Moves between marked diagrams keep the property of having as many further points as
basepoints. -/
theorem card_eq_of_moveSteps {P Q : MarkedDiagram} (hP : P.2.card = P.1.k)
    (h : ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ ⟨Q.1, (Q.2 : Set Q.1.Surface)⟩) :
    Q.2.card = Q.1.k := by
  have hw : ∀ D : PointedDiagram, (range D.w).ncard = D.k := fun D => by
    rw [← image_univ, ncard_image_of_injective _ D.w_injective, ncard_univ, Nat.card_fin]
  have key : ∀ {R : Σ E : PointedDiagram, Set E.Surface},
      ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ R → R.2.ncard = (range R.1.w).ncard :=
    fun h => by
    induction h with
    | refl => simpa [hw] using hP
    | tail _ hstep ih =>
      obtain ⟨h1, h2⟩ := ncard_eq_of_moveStep hstep
      rw [h1, h2, ih]
  simpa [hw] using key h

end ComparisonTheorems.HatHomology

end

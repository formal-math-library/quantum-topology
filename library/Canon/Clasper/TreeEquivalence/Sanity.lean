/-
Tests of `C_k`-equivalence and simple `C_k`-equivalence of links
(`Clasper.Link.TreeClasperEquivalent`).
-/
import Canon.Clasper.TreeEquivalence
import Canon.Clasper.TreeMove.Sanity

/-!
# Tests for `C_k`-equivalence

* Links with the relations `Clasper.Link.CEquivalent` and `Clasper.Link.SimpleCEquivalent`.
* It is an equivalence relation, it contains the moves and the equivalence of links, and it is
  the smallest such relation; simply `C_k`-equivalent links are `C_k`-equivalent.
* Degenerate ranges: for `k = 0` and outside dimension three it is equivalence of links, and so
  is simple `C_k`-equivalence of the empty link.
* An invariant for every `k`: a closed component of two `C_k`-equivalent links lies on the same
  side of every open and closed subset of the manifold.  In space without a plane, a circle
  above the plane and a circle below it are `C_k`-equivalent for no `k`.
* A second invariant for every `k`: a closed component of two `C_k`-equivalent links winds
  equally often with respect to every continuous map from the manifold to the circle.  In space
  without a line, which is connected, a circle around the line and a circle beside it are
  `C_k`-equivalent for no `k`, although they are equivalent links of the whole space.
* Examples: the link of two loops and the clasped link are `C_1`-equivalent and not
  equivalent, so `C_1`-equivalence is strictly coarser than equivalence of links, and for no
  `k ≥ 2` are they `C_k`-equivalent, by the linking numbers; the link of
  three loops and its image under surgery on the Y-tree are `C_2`-equivalent; a translate of
  the unknot is `C_k`-equivalent to the unknot; the trefoil and the unknot are not
  `C_0`-equivalent.
-/

namespace Clasper

namespace Link

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-! ### The two kinds of equivalence -/

/-- Link with `Clasper.Link.CEquivalent`: without the flag the relation is
`C_k`-equivalence. -/
theorem treeClasperEquivalent_false_iff (k : ℕ) (γ γ' : Link I M P c) :
    γ.TreeClasperEquivalent o k false γ' ↔ CEquivalent o k γ γ' :=
  (cEquivalent_iff_eqvGen_isTreeClasperMove k γ γ').symm

/-- Link with `Clasper.Link.SimpleCEquivalent`: with the flag the relation is simple
`C_k`-equivalence. -/
theorem treeClasperEquivalent_true_iff (k : ℕ) (γ γ' : Link I M P c) :
    γ.TreeClasperEquivalent o k true γ' ↔ SimpleCEquivalent o k γ γ' :=
  (simpleCEquivalent_iff_eqvGen_isTreeClasperMove k γ γ').symm

/-! ### The smallest equivalence relation with the moves and the isotopies -/

/-- `C_k`-equivalence, simple or not, is an equivalence relation. -/
theorem treeClasperEquivalent_equivalence (k : ℕ) (simple : Bool) :
    Equivalence (TreeClasperEquivalent (P := P) (c := c) o k simple) :=
  Relation.EqvGen.is_equivalence _

/-- Two links of which the second is obtained from the first by a move of degree `k` are
`C_k`-equivalent, simply so if the move is simple. -/
theorem IsTreeClasperMove.treeClasperEquivalent {k : ℕ} {simple : Bool} {γ γ' : Link I M P c}
    (h : γ.IsTreeClasperMove o k simple γ') : γ.TreeClasperEquivalent o k simple γ' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Equivalent links are `C_k`-equivalent and simply `C_k`-equivalent, for every `k` and every
orientation of the manifold. -/
theorem treeClasperEquivalent_of_equivalent (o : Manifold.Orientation I M) (k : ℕ)
    (simple : Bool) {γ γ' : Link I M P c} (h : γ.Equivalent γ') :
    γ.TreeClasperEquivalent o k simple γ' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- `C_k`-equivalence is contained in every equivalence relation that contains the moves of
degree `k` and the equivalence of links: it is the smallest one. -/
theorem treeClasperEquivalent_le_of_equivalence {k : ℕ} {simple : Bool}
    {r : Link I M P c → Link I M P c → Prop} (hr : Equivalence r)
    (hmove : ∀ γ γ', γ.IsTreeClasperMove o k simple γ' → r γ γ')
    (hiso : ∀ γ γ', γ.Equivalent γ' → r γ γ') {γ γ' : Link I M P c}
    (h : γ.TreeClasperEquivalent o k simple γ') : r γ γ' := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h1
    · exact hmove _ _ h1
    · exact hiso _ _ h1
  | refl x => exact hr.refl x
  | symm x y _ ih => exact hr.symm ih
  | trans x y z _ _ ih1 ih2 => exact hr.trans ih1 ih2

/-- Simply `C_k`-equivalent links are `C_k`-equivalent. -/
theorem TreeClasperEquivalent.of_simple {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.TreeClasperEquivalent o k true γ') : γ.TreeClasperEquivalent o k false γ' :=
  treeClasperEquivalent_le_of_equivalence (treeClasperEquivalent_equivalence k false)
    (fun _ _ h1 => h1.of_simple.treeClasperEquivalent)
    (fun _ _ h1 => treeClasperEquivalent_of_equivalent o k false h1) h

/-! ### Degenerate ranges -/

/-- For `k = 0`, where there is no move, the relation is equivalence of links. -/
theorem treeClasperEquivalent_zero_iff (simple : Bool) (γ γ' : Link I M P c) :
    γ.TreeClasperEquivalent o 0 simple γ' ↔ γ.Equivalent γ' :=
  eqvGen_or_equivalent_iff (fun γ₁ γ₂ => not_isTreeClasperMove_zero simple γ₁ γ₂) γ γ'

/-- Outside dimension three, where there are no tree claspers, the relation is equivalence of
links. -/
theorem treeClasperEquivalent_iff_of_finrank_ne {k : ℕ} {simple : Bool}
    (hdim : Module.finrank ℝ E ≠ 3) (γ γ' : Link I M P c) :
    γ.TreeClasperEquivalent o k simple γ' ↔ γ.Equivalent γ' :=
  eqvGen_or_equivalent_iff (fun _ _ h => hdim h.finrank_eq_three) γ γ'

/-- For the empty link, without arcs and without circles, simple `C_k`-equivalence is
equivalence of links: no disk-leaf can cross it. -/
theorem treeClasperEquivalent_true_iff_of_empty {k : ℕ} {P₀ : Fin 0 × Bool → M}
    (γ γ' : Link I M P₀ 0) : γ.TreeClasperEquivalent o k true γ' ↔ γ.Equivalent γ' :=
  eqvGen_or_equivalent_iff (fun γ₁ γ₂ => not_isTreeClasperMove_true_of_empty k γ₁ γ₂) γ γ'

/-! ### An invariant -/

/-- Property (the pieces of the manifold).  A closed component of two `C_k`-equivalent links
lies on the same side of every subset of the manifold that is open and closed, for every `k`:
neither a move nor an ambient isotopy takes a component from one piece of the manifold to
another. -/
theorem TreeClasperEquivalent.circle_mem_iff_of_isClopen {k : ℕ} {simple : Bool}
    {γ γ' : Link I M P c} (h : γ.TreeClasperEquivalent o k simple γ') {A : Set M}
    (hA : IsClopen A) (j : Fin c) : (∀ t, γ.toFun j t ∈ A) ↔ ∀ s, γ'.toFun j s ∈ A := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h1
    · exact h1.circle_mem_iff_of_isClopen hA j
    · exact h1.circle_mem_iff_of_isClopen hA j
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Property (winding).  In a Hausdorff manifold, a closed component of two `C_k`-equivalent
links winds equally often with respect to every continuous map `w` from the manifold to the
circle, for every `k`: `w` along the component of `γ'` is `w` along the component of `γ` times
the exponential of a continuous real function of period `2π`. -/
theorem TreeClasperEquivalent.exists_winding_eq [T2Space M] {k : ℕ} {simple : Bool}
    {γ γ' : Link I M P c} (h : γ.TreeClasperEquivalent o k simple γ') {w : M → Circle}
    (hw : Continuous w) (j : Fin c) :
    ∃ δ : ℝ → ℝ, Continuous δ ∧ Function.Periodic δ (2 * Real.pi) ∧
      ∀ t, w (γ'.toFun j t) = w (γ.toFun j t) * Circle.exp (δ t) := by
  have h' : γ.TreeClasperEquivalent o k false γ' := by
    cases simple
    · exact h
    · exact h.of_simple
  exact ((treeClasperEquivalent_false_iff k γ γ').1 h').sameWinding hw j

end General

/-! ### Examples -/

/-- Example (`C_1`-equivalent links that are not equivalent).  The link of two loops in `ℝ × ℂ`
and the link that surgery on the standard edge makes of it, with the two loops clasped, are
`C_1`-equivalent, simply and not simply, and they are not equivalent: `C_1`-equivalence is
strictly coarser than equivalence of links. -/
theorem exists_treeClasperEquivalent_not_equivalent :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.TreeClasperEquivalent stdOr 1 true γ' ∧ γ.TreeClasperEquivalent stdOr 1 false γ' ∧
        ¬ γ.Equivalent γ' := by
  obtain ⟨γ, γ', h1, -, hne⟩ := exists_isTreeClasperMove_one_not_equivalent
  exact ⟨γ, γ', h1.treeClasperEquivalent, h1.treeClasperEquivalent.of_simple, hne⟩

/-- Example (degree two).  Every result of surgery on the Y-tree from the link of three loops in
`ℝ × ℂ` is `C_2`-equivalent to that link, simply and not simply, and such results exist. -/
theorem treeClasperEquivalent_two_of_isSurgery_yLinkTree :
    (∃ γ', yLink.IsSurgery yLinkTree γ') ∧
      ∀ γ', yLink.IsSurgery yLinkTree γ' →
        yLink.TreeClasperEquivalent stdOr 2 true γ' ∧
          yLink.TreeClasperEquivalent stdOr 2 false γ' := by
  obtain ⟨γ₀, h₀, h1, -⟩ := exists_isSimpleCMove_yLink
  refine ⟨⟨γ₀, h₀⟩, fun γ' h => ?_⟩
  have h2 : yLink.TreeClasperEquivalent stdOr 2 true γ' :=
    Relation.EqvGen.trans _ _ _ ((isTreeClasperMove_true_iff 2 yLink γ₀).2 h1).treeClasperEquivalent
      (treeClasperEquivalent_of_equivalent stdOr 2 true (h₀.equivalent h))
  exact ⟨h2, h2.of_simple⟩

/-- Property (linking numbers).  For `k ≥ 2` the linking integral of two different components
of a link in the model space is an invariant of `C_k`-equivalence, simple or not. -/
theorem TreeClasperEquivalent.modelLinking_eq {k c : ℕ} {simple : Bool} (hk : 2 ≤ k)
    {γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) c}
    (h : γ.TreeClasperEquivalent stdOr k simple γ') {i j : Fin c} (hij : i ≠ j) :
    modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ'.toFun i) (γ'.toFun j) := by
  have h' : γ.TreeClasperEquivalent stdOr k false γ' := by
    cases simple
    · exact h
    · exact h.of_simple
  exact modelLinking_eq_of_cEquivalent hk ((treeClasperEquivalent_false_iff k γ γ').1 h') hij

/-- Non-example that depends on `k` (two unlinked loops and their clasp).  The link of two loops
and its image under surgery on the standard edge are `C_1`-equivalent, simply and not simply,
and for no `k ≥ 2` are they `C_k`-equivalent, simply or not: the linking integral goes from `0`
to `4π`. -/
theorem exists_treeClasperEquivalent_one_not_two_le :
    ∃ γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 2,
      γ.TreeClasperEquivalent stdOr 1 true γ' ∧ γ.TreeClasperEquivalent stdOr 1 false γ' ∧
        ∀ k, 2 ≤ k → ∀ simple, ¬ γ.TreeClasperEquivalent stdOr k simple γ' := by
  obtain ⟨γ', hsurg, h1, -, -, -⟩ := exists_isSimpleCMove_loopLink_not_equivalent
  have h1' : loopLink.TreeClasperEquivalent stdOr 1 true γ' :=
    ((isTreeClasperMove_true_iff 1 loopLink γ').2 h1).treeClasperEquivalent
  refine ⟨loopLink, γ', h1', h1'.of_simple, fun k hk simple h => ?_⟩
  have e := TreeClasperEquivalent.modelLinking_eq hk h (i := 0) (j := 1) (by decide)
  have e0 : modelLinking (loopLink.toFun 0) (loopLink.toFun 1) = 0 := modelLinking_leafLoops
  rw [e0, modelLinking_of_isSurgery_loopTree γ' hsurg] at e
  linarith [Real.pi_pos]

/-- Example (knots in space).  A translate of the unknot is `C_k`-equivalent to the unknot, for
every `k`, simply and not simply. -/
theorem treeClasperEquivalent_translate_unknot
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (k : ℕ) (simple : Bool)
    (v : EuclideanSpace ℝ (Fin 3))
    (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1)
    (hγ : ∀ t, γ.toFun 0 t = Knot.unknot 0 t + v) :
    γ.TreeClasperEquivalent o k simple Sanity.unknot :=
  treeClasperEquivalent_of_equivalent o k simple (Sanity.equivalent_translate_unknot v γ hγ)

/-- Value (`k = 0`, a translate).  The unknot moved by one unit along the first axis is
`C_0`-equivalent to the unknot, simply and not simply, for either orientation of space: there is
no move of degree `0`, and it is the ambient isotopy, one of the two generating relations, that
relates the two knots. -/
theorem treeClasperEquivalent_zero_translate_unknot
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (simple : Bool) :
    (ofLink (Knot.unknot.translate (EuclideanSpace.single 0 1)) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1)
      |>.TreeClasperEquivalent o 0 simple (ofLink Knot.unknot) :=
  treeClasperEquivalent_translate_unknot o 0 simple _ _ fun _ => rfl

/-- Non-example (`k = 0`).  The trefoil and the unknot are not `C_0`-equivalent, for either
orientation of space. -/
theorem not_treeClasperEquivalent_zero_leftTrefoil_unknot
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (simple : Bool) :
    ¬ Sanity.leftTrefoil.TreeClasperEquivalent o 0 simple Sanity.unknot := by
  rw [treeClasperEquivalent_zero_iff]
  exact Sanity.not_equivalent_leftTrefoil_unknot

/-- Non-example (a 3-manifold, every `k`).  In space without the horizontal plane, the unit
circle at a positive height and the unit circle at a negative height are `C_k`-equivalent for
no `k`, simply or not: no chain of moves and isotopies takes a circle across the missing
plane. -/
theorem not_treeClasperEquivalent_circleAt (k : ℕ) (simple : Bool) {h h' : ℝ} (hh : 0 < h)
    (hh' : h' < 0) :
    ¬ (circleAt h hh.ne').TreeClasperEquivalent
      ((Manifold.Orientation.euclidean 3).restrictOpens offPlane) k simple
      (circleAt h' hh'.ne) := by
  intro hp
  have h1 := (hp.circle_mem_iff_of_isClopen isClopen_upper 0).1
    (fun t => by
      show 0 < (((circleAt h hh.ne').toFun 0 t : offPlane) : EuclideanSpace ℝ (Fin 3)) 2
      rw [circleAt_apply]
      simpa using hh) 0
  have h2 : 0 < (((circleAt h' hh'.ne).toFun 0 0 : offPlane) : EuclideanSpace ℝ (Fin 3)) 2 := h1
  rw [circleAt_apply] at h2
  have h3 : (0 : ℝ) < h' := by simpa using h2
  linarith

/-- Non-example in a connected 3-manifold, for every `k`.  Space without the vertical axis is
connected.  There the unit circle around the axis, `t ↦ (cos t, sin t, 0)`, and the unit circle
beside the axis, `t ↦ (3 + cos t, sin t, 0)`, are `C_k`-equivalent for no `k` and no
orientation, simply or not: the first circle goes once around the axis and the second does not,
and neither a move nor an isotopy changes how often a closed component goes around the axis.
In the whole space the second circle is a translate of the first, and the two are
`C_k`-equivalent for every `k` by `treeClasperEquivalent_translate_unknot`. -/
theorem not_treeClasperEquivalent_roundCircle_sideCircle :
    ConnectedSpace offAxis ∧
      (∀ t, ((roundCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, ((sideCircle.toFun 0 t : offAxis) : EuclideanSpace ℝ (Fin 3)) =
        !₂[3 + Real.cos t, Real.sin t, 0]) ∧
      ∀ o k simple, ¬ roundCircle.TreeClasperEquivalent o k simple sideCircle := by
  refine ⟨inferInstance, roundCircle_apply, sideCircle_apply, fun o k simple h => ?_⟩
  have h' : roundCircle.TreeClasperEquivalent o k false sideCircle := by
    cases simple
    · exact h
    · exact h.of_simple
  exact _root_.Clasper.not_cEquivalent_roundCircle_sideCircle o k
    ((treeClasperEquivalent_false_iff k _ _).1 h')

end Link

end Clasper

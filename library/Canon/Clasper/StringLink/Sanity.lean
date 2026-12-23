/-
Tests of `Clasper.StringLink` and `Clasper.IsComposition`: the trivial string link and the pure
braids of two points turning about the origin as examples, a half turn and a composite taken in
the wrong order as non-examples, the defining property of the arcs, the points under a string
link, composition as concatenation of loops, the factors and the composite determining each
other, and the string links of tangles in a box.
-/
import Canon.Clasper.StringLink
import Canon.Tangle.StringLink
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.TurnBraid

namespace Clasper.StringLinkSanity

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {Pe : Fin n × Bool → S × unitInterval}

/-! ### The two halves of the thickened surface -/

/-- The squeezing map onto the lower half keeps the bottom level. -/
theorem lowerHalf_zero {X : Type*} (x : X) : lowerHalf (x, (0 : unitInterval)) = (x, 0) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show ((0 : unitInterval) : ℝ) / 2 = ((0 : unitInterval) : ℝ)
  simp

/-- The squeezing map onto the upper half keeps the top level. -/
theorem upperHalf_one {X : Type*} (x : X) : upperHalf (x, (1 : unitInterval)) = (x, 1) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show 1 / 2 + ((1 : unitInterval) : ℝ) / 2 = ((1 : unitInterval) : ℝ)
  norm_num

/-- The two halves fit together: the top of the lower half is the bottom of the upper half. -/
theorem lowerHalf_one_eq_upperHalf_zero {X : Type*} (x : X) :
    lowerHalf (x, (1 : unitInterval)) = upperHalf (x, 0) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show ((1 : unitInterval) : ℝ) / 2 = 1 / 2 + ((0 : unitInterval) : ℝ) / 2
  norm_num

/-- The image of the first squeezing map is the lower half of the thickened space, the levels
up to `1/2`. -/
theorem range_lowerHalf {X : Type*} :
    range (lowerHalf (S := X)) = {q | (q.2 : ℝ) ≤ 1 / 2} := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    show (r.2 : ℝ) / 2 ≤ 1 / 2
    linarith [r.2.2.2]
  · intro hq
    refine ⟨(q.1, doubleTime q.2), Prod.ext rfl (Subtype.ext ?_)⟩
    show (doubleTime q.2 : ℝ) / 2 = q.2
    rw [coe_doubleTime hq]
    ring

/-- The image of the second squeezing map is the upper half of the thickened space, the levels
from `1/2` on. -/
theorem range_upperHalf {X : Type*} :
    range (upperHalf (S := X)) = {q | 1 / 2 ≤ (q.2 : ℝ)} := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    show 1 / 2 ≤ 1 / 2 + (r.2 : ℝ) / 2
    linarith [r.2.2.1]
  · intro hq
    refine ⟨(q.1, doubleTimeSub q.2), Prod.ext rfl (Subtype.ext ?_)⟩
    show 1 / 2 + (doubleTimeSub q.2 : ℝ) / 2 = q.2
    rw [coe_doubleTimeSub hq]
    ring

/-- The first squeezing map is injective. -/
theorem lowerHalf_injective {X : Type*} : Function.Injective (lowerHalf (S := X)) := by
  intro q r h
  have h0 : (lowerHalf q).1 = (lowerHalf r).1 := congrArg Prod.fst h
  have h1 : q.1 = r.1 := h0
  refine Prod.ext h1 (Subtype.ext ?_)
  have h2 : (q.2 : ℝ) / 2 = (r.2 : ℝ) / 2 := congrArg (fun u : X × unitInterval => (u.2 : ℝ)) h
  linarith

/-- The second squeezing map is injective. -/
theorem upperHalf_injective {X : Type*} : Function.Injective (upperHalf (S := X)) := by
  intro q r h
  have h0 : (upperHalf q).1 = (upperHalf r).1 := congrArg Prod.fst h
  have h1 : q.1 = r.1 := h0
  refine Prod.ext h1 (Subtype.ext ?_)
  have h2 : 1 / 2 + (q.2 : ℝ) / 2 = 1 / 2 + (r.2 : ℝ) / 2 :=
    congrArg (fun u : X × unitInterval => (u.2 : ℝ)) h
  linarith

/-- The image of the graph of a path under the squeezing map onto the lower half is the graph,
over the first half of the time, of the path run at double speed. -/
theorem lowerHalf_image_graph {X : Type*} (f : unitInterval → X) :
    lowerHalf '' {q : X × unitInterval | q.1 = f q.2} =
      {q | (q.2 : ℝ) ≤ 1 / 2 ∧ q.1 = f (doubleTime q.2)} := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h1 : ((lowerHalf r).2 : ℝ) ≤ 1 / 2 := by
      show (r.2 : ℝ) / 2 ≤ 1 / 2
      linarith [r.2.2.2]
    refine ⟨h1, ?_⟩
    have h2 : doubleTime (lowerHalf r).2 = r.2 := by
      apply Subtype.ext
      rw [coe_doubleTime h1]
      show 2 * ((r.2 : ℝ) / 2) = r.2
      ring
    rw [h2]
    exact hr
  · rintro ⟨h1, h2⟩
    refine ⟨(q.1, doubleTime q.2), h2, Prod.ext rfl (Subtype.ext ?_)⟩
    show (doubleTime q.2 : ℝ) / 2 = q.2
    rw [coe_doubleTime h1]
    ring

/-- The image of the graph of a path under the squeezing map onto the upper half is the graph,
over the second half of the time, of the path run at double speed. -/
theorem upperHalf_image_graph {X : Type*} (f : unitInterval → X) :
    upperHalf '' {q : X × unitInterval | q.1 = f q.2} =
      {q | 1 / 2 ≤ (q.2 : ℝ) ∧ q.1 = f (doubleTimeSub q.2)} := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h1 : 1 / 2 ≤ ((upperHalf r).2 : ℝ) := by
      show 1 / 2 ≤ 1 / 2 + (r.2 : ℝ) / 2
      linarith [r.2.2.1]
    refine ⟨h1, ?_⟩
    have h2 : doubleTimeSub (upperHalf r).2 = r.2 := by
      apply Subtype.ext
      rw [coe_doubleTimeSub h1]
      show 2 * (1 / 2 + (r.2 : ℝ) / 2) - 1 = r.2
      ring
    rw [h2]
    exact hr
  · rintro ⟨h1, h2⟩
    refine ⟨(q.1, doubleTimeSub q.2), h2, Prod.ext rfl (Subtype.ext ?_)⟩
    show 1 / 2 + (doubleTimeSub q.2 : ℝ) / 2 = q.2
    rw [coe_doubleTimeSub h1]
    ring

/-! ### String links: the defining property -/

/-- The `i`-th arc of a string link over the points `x` starts at `(x i, 0)`. -/
theorem stringLink_arc_zero {x : Fin n → S} (γ : StringLink I x) (i : Fin n) :
    γ.arc i 0 = (x i, 0) :=
  γ.arc_zero i

/-- The `i`-th arc of a string link over the points `x` ends at `(x i, 1)`. -/
theorem stringLink_arc_one {x : Fin n → S} (γ : StringLink I x) (i : Fin n) :
    γ.arc i 1 = (x i, 1) :=
  γ.arc_one i

/-- The definition of the source: the string links over the points `x` are exactly the links of
`n` arcs and no circle in the thickened surface whose `i`-th arc runs from `(x i, 0)` to
`(x i, 1)`.  A link of `n` arcs and no circle, of any pattern, has the arcs of a string link
over `x` exactly when it has this property. -/
theorem exists_stringLink_iff {x : Fin n → S}
    (γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) Pe 0) :
    (∃ γ' : StringLink I x, ∀ i t, γ'.arc i t = γ.arc i t) ↔
      ∀ i, γ.arc i 0 = (x i, 0) ∧ γ.arc i 1 = (x i, 1) := by
  constructor
  · rintro ⟨γ', hγ'⟩ i
    exact ⟨(hγ' i 0).symm.trans (γ'.arc_zero i), (hγ' i 1).symm.trans (γ'.arc_one i)⟩
  · intro h
    obtain rfl : Pe = fun e : Fin n × Bool => (x e.1, if e.2 then 1 else 0) := by
      funext e
      obtain ⟨i, b⟩ := e
      cases b
      · rw [← γ.arc_zero i, (h i).1]
        rfl
      · rw [← γ.arc_one i, (h i).2]
        rfl
    exact ⟨γ, fun _ _ => rfl⟩

/-! ### String links: examples -/

/-- The trivial string link over distinct points of a manifold without boundary, for instance
of the plane: its `i`-th arc is `{x i} × [0, 1]`, run upwards. -/
theorem exists_stringLink_trivial [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]
    (x : Fin n → S) (hx : Function.Injective x) :
    ∃ γ : StringLink I x, ∀ i t, γ.arc i t = (x i, t) :=
  ⟨trivialStringLink (I := I) x hx, fun _ _ => rfl⟩

/-- The link swept by `n` moving points of a surface is a string link over the points `x` exactly
when every point starts and ends at its place: a pure braid in the thickened surface. -/
theorem exists_stringLink_ofPaths_iff [IsManifold I ∞ S] [T2Space S]
    (p : Fin n → unitInterval → S)
    (hp : ∀ i, ContMDiff (𝓡∂ 1) I ∞ (p i)) (hne : ∀ i j t, p i t = p j t → i = j)
    (hint : ∀ i t, p i t ∈ I.interior S)
    (hρ : ∀ i, ∃ ρ : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y ∈ I.boundary S, ρ y = 0) ∧
      ρ (p i 0) ≠ 0 ∧ ρ (p i 1) ≠ 0) (x : Fin n → S) :
    (∃ γ : StringLink I x, ∀ i t, γ.arc i t = (p i t, t)) ↔ ∀ i, p i 0 = x i ∧ p i 1 = x i := by
  constructor
  · rintro ⟨γ, hγ⟩ i
    have h0 := (hγ i 0).symm.trans (stringLink_arc_zero γ i)
    have h1 := (hγ i 1).symm.trans (stringLink_arc_one γ i)
    exact ⟨congrArg Prod.fst h0, congrArg Prod.fst h1⟩
  · intro h
    obtain ⟨γ, hγ⟩ := (exists_stringLink_iff (x := x) (ofPaths p hp hne hint hρ)).2 fun i => by
      rw [ofPaths_arc, ofPaths_arc]
      exact ⟨Prod.ext (h i).1 rfl, Prod.ext (h i).2 rfl⟩
    exact ⟨γ, fun i t => (hγ i t).trans (ofPaths_arc p hp hne hint hρ i t)⟩

/-- The two points `-1` and `1` of the plane, turned about the origin by an angle that runs from
`0` to a whole number `m` of turns, sweep a string link on two strings over `-1` and `1`: the pure
braid of `m` full turns. -/
theorem exists_stringLink_turnLink {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {m : ℤ} (h0 : θ 0 = 0)
    (h1 : θ 1 = m) :
    ∃ γ : StringLink 𝓘(ℝ, ℂ) basePoints, ∀ i t, γ.arc i t = (turnPath θ i t, t) := by
  obtain ⟨γ, hγ⟩ := (exists_stringLink_iff (x := basePoints) (turnLink θ hθ)).2 fun i => by
    rw [turnLink_arc, turnLink_arc]
    refine ⟨Prod.ext (turnPath_of_int (m := 0) ?_ i) rfl,
      Prod.ext (turnPath_of_int (m := m) ?_ i) rfl⟩
    · simpa using h0
    · simpa using h1
  exact ⟨γ, fun i t => (hγ i t).trans (turnLink_arc θ hθ i t)⟩

/-! ### String links: non-examples -/

/-- After half a turn the two points have changed places: the two arcs swept are a link in the
thickened plane, but no string link over the points `-1` and `1` has these arcs. -/
theorem not_exists_stringLink_halfTurn :
    ¬ ∃ γ : StringLink 𝓘(ℝ, ℂ) basePoints,
      ∀ i t, γ.arc i t = (turnPath (fun t => t / 2) i t, t) := by
  rintro ⟨γ, hγ⟩
  have h1 := congrArg Prod.fst ((hγ 0 1).symm.trans (stringLink_arc_one γ 0))
  have h2 : turnPath (fun t => t / 2) 0 ((1 : unitInterval) : ℝ) = 1 := turnPath_halfAngle_one
  have h3 : (1 : ℂ) = basePoints 0 := h2.symm.trans h1
  unfold basePoints at h3
  norm_num at h3

/-- A string link over the points `x` is not a string link over other points: two string links
whose arcs start at the same points lie over the same points. -/
theorem points_eq_of_stringLink {x y : Fin n → S} (γ : StringLink I x) (γ' : StringLink I y)
    (h : ∀ i, γ.arc i 0 = γ'.arc i 0) : x = y := by
  funext i
  exact congrArg Prod.fst
    ((stringLink_arc_zero γ i).symm.trans ((h i).trans (stringLink_arc_zero γ' i)))

/-! ### String links: properties -/

/-- The points under a string link are distinct. -/
theorem injective_of_stringLink {x : Fin n → S} (γ : StringLink I x) : Function.Injective x := by
  intro i j hij
  have h1 : γ.arc i 0 = γ.arc j 0 := by
    rw [stringLink_arc_zero γ i, stringLink_arc_zero γ j, hij]
  exact (γ.arc_injective h1).1

/-- In a manifold without boundary, for instance the plane, there is a string link over the
points `x` exactly when these points are distinct. -/
theorem nonempty_stringLink_iff [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]
    (x : Fin n → S) :
    Nonempty (StringLink I x) ↔ Function.Injective x := by
  constructor
  · rintro ⟨γ⟩
    exact injective_of_stringLink γ
  · intro hx
    obtain ⟨γ, -⟩ := exists_stringLink_trivial (I := I) x hx
    exact ⟨γ⟩

/-- The points under a string link lie in the interior of the surface: an arc of a link is not
tangent to the boundary at its end points, so it cannot end at a corner of the thickened
surface.  Together with the previous test this gives back the setting of the source, distinct
points in the interior of the surface. -/
theorem mem_interior_of_stringLink {x : Fin n → S} (γ : StringLink I x) (i : Fin n) :
    x i ∈ I.interior S := by
  by_contra hx
  have hb : x i ∈ I.boundary S := by
    rw [← ModelWithCorners.compl_interior]
    exact hx
  obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i 0 (Or.inl rfl)
  apply hne
  have hcomp : (fun s => f (γ.arc i s)) = f ∘ γ.arc i := rfl
  rw [hcomp, mfderiv_comp (0 : unitInterval) (hf.mdifferentiableAt (by simp))
    ((γ.arc_contMDiff i).mdifferentiableAt (by simp)), stringLink_arc_zero γ i,
    mfderiv_eq_zero_of_corner hf hf0 hb (Or.inl rfl)]
  exact ContinuousLinearMap.zero_comp _

/-! ### Composition: examples -/

/-- The image of an arc that is the graph of a moving point is that graph. -/
theorem range_arc_of_graph {x : Fin n → S} {γ : StringLink I x} {p : Fin n → unitInterval → S}
    (hγ : ∀ i t, γ.arc i t = (p i t, t)) (i : Fin n) :
    range (γ.arc i) = {q | q.1 = p i q.2} := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    rw [hγ i t]
    rfl
  · intro hq
    exact ⟨q.2, (hγ i q.2).trans (Prod.ext hq.symm rfl)⟩

/-- For string links swept by moving points, so that the `i`-th arcs are `t ↦ (p i t, t)`,
`t ↦ (p' i t, t)` and `t ↦ (p'' i t, t)`, the third is the composition of the first two exactly
when `p''` runs through `p` at double speed during the first half of the time and through `p'`
at double speed during the second half. -/
theorem isComposition_iff_of_graph {x : Fin n → S} {γ γ' γ'' : StringLink I x}
    {p p' p'' : Fin n → unitInterval → S} (hγ : ∀ i t, γ.arc i t = (p i t, t))
    (hγ' : ∀ i t, γ'.arc i t = (p' i t, t)) (hγ'' : ∀ i t, γ''.arc i t = (p'' i t, t)) :
    IsComposition γ γ' γ'' ↔
      ∀ (i : Fin n) (t : unitInterval), ((t : ℝ) ≤ 1 / 2 → p'' i t = p i (doubleTime t)) ∧
        (1 / 2 ≤ (t : ℝ) → p'' i t = p' i (doubleTimeSub t)) := by
  unfold IsComposition
  refine forall_congr' fun i => ?_
  rw [range_arc_of_graph hγ, range_arc_of_graph hγ', range_arc_of_graph hγ'',
    lowerHalf_image_graph, upperHalf_image_graph]
  constructor
  · intro h t
    have ht : ((p'' i t, t) : S × unitInterval) ∈ {q : S × unitInterval | q.1 = p'' i q.2} := rfl
    constructor
    · intro hle
      rw [h] at ht
      rcases ht with ht | ht
      · exact ht.2
      · have h1 : (t : ℝ) = 1 / 2 := le_antisymm hle ht.1
        have h2 : doubleTime t = 1 := by
          apply Subtype.ext; rw [coe_doubleTime hle, h1]; norm_num
        have h4 : ((p i 1, t) : S × unitInterval) ∈
            {q : S × unitInterval | q.1 = p'' i q.2} := by
          rw [h]
          left
          exact ⟨hle, by rw [h2]⟩
        rw [h2]
        exact h4.symm
    · intro hge
      rw [h] at ht
      rcases ht with ht | ht
      · have h1 : (t : ℝ) = 1 / 2 := le_antisymm ht.1 hge
        have h3 : doubleTimeSub t = 0 := by
          apply Subtype.ext; rw [coe_doubleTimeSub hge, h1]; norm_num
        have h4 : ((p' i 0, t) : S × unitInterval) ∈
            {q : S × unitInterval | q.1 = p'' i q.2} := by
          rw [h]
          right
          exact ⟨hge, by rw [h3]⟩
        rw [h3]
        exact h4.symm
      · exact ht.2
  · intro h
    ext q
    constructor
    · intro hq
      rcases le_total (q.2 : ℝ) (1 / 2) with hle | hge
      · left
        exact ⟨hle, hq.trans ((h q.2).1 hle)⟩
      · right
        exact ⟨hge, hq.trans ((h q.2).2 hge)⟩
    · rintro (⟨hle, hq⟩ | ⟨hge, hq⟩)
      · exact hq.trans ((h q.2).1 hle).symm
      · exact hq.trans ((h q.2).2 hge).symm

/-- Stacking pure braids is concatenating loops: for string links over the points `x` swept by
loops `P i`, `P' i` and `P'' i` based at `x i`, the third is the composition of the first two
exactly when each `P'' i` is the concatenation of `P i` and `P' i`. -/
theorem isComposition_iff_trans {x : Fin n → S} {γ γ' γ'' : StringLink I x}
    {P P' P'' : ∀ i, Path (x i) (x i)} (hγ : ∀ i t, γ.arc i t = (P i t, t))
    (hγ' : ∀ i t, γ'.arc i t = (P' i t, t)) (hγ'' : ∀ i t, γ''.arc i t = (P'' i t, t)) :
    IsComposition γ γ' γ'' ↔ ∀ i, P'' i = (P i).trans (P' i) := by
  rw [isComposition_iff_of_graph (p := fun i t => P i t) (p' := fun i t => P' i t)
    (p'' := fun i t => P'' i t) hγ hγ' hγ'']
  exact forall_congr' fun i => (eq_trans_iff (P i) (P' i) (P'' i)).symm

/-- The composition of the trivial string link with itself is the trivial string link. -/
theorem isComposition_trivialStringLink [IsManifold I ∞ S] [T2Space S]
    [BoundarylessManifold I S] (x : Fin n → S) (hx : Function.Injective x) :
    IsComposition (I := I) (x := x) (trivialStringLink x hx) (trivialStringLink x hx)
      (trivialStringLink x hx) :=
  (isComposition_iff_of_graph (p := fun i _ => x i) (p' := fun i _ => x i)
    (p'' := fun i _ => x i) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).2
    fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- The pure braid of `a` full turns followed by `b` full turns is the composition of the pure
braid of `a` full turns and the pure braid of `b` full turns, in this order. -/
theorem isComposition_turnBraid (a b : ℤ) :
    IsComposition (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid a) (turnBraid b)
      (twoTurnBraid a b) := by
  rw [isComposition_iff_of_graph (p := fun i t => turnPath (stepAngle a) i t)
    (p' := fun i t => turnPath (stepAngle b) i t)
    (p'' := fun i t => turnPath (twoStepAngle a b) i t) (turnBraid_arc a) (turnBraid_arc b)
    (twoTurnBraid_arc a b)]
  intro i t
  constructor
  · intro ht
    rw [coe_doubleTime ht]
    refine turnPath_add_int i 0 ?_
    have h1 : Real.smoothTransition (2 * (t : ℝ) - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [twoStepAngle, stepAngle, h1]
  · intro ht
    rw [coe_doubleTimeSub ht]
    refine turnPath_add_int i a ?_
    have h1 : Real.smoothTransition (2 * (t : ℝ)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [twoStepAngle, stepAngle, h1]

/-! ### Composition: non-examples -/

/-- The order of the factors matters: the braid that makes a full turn during the first half of
the time and then rests is not the composition of the trivial braid and the braid of a full turn,
in this order. -/
theorem not_isComposition_swap :
    ¬ IsComposition (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 0) (turnBraid 1)
      (twoTurnBraid 1 0) := by
  rw [isComposition_iff_of_graph (p := fun i t => turnPath (stepAngle 0) i t)
    (p' := fun i t => turnPath (stepAngle 1) i t)
    (p'' := fun i t => turnPath (twoStepAngle 1 0) i t) (turnBraid_arc 0) (turnBraid_arc 1)
    (twoTurnBraid_arc 1 0)]
  intro h
  have hq : ((1 / 4 : ℝ)) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have h1 := (h 0 ⟨1 / 4, hq⟩).1 (by norm_num)
  have h2 : (doubleTime ⟨1 / 4, hq⟩ : ℝ) = 1 / 2 := by
    rw [coe_doubleTime (by norm_num)]; norm_num
  rw [h2, turnPath_stepAngle_zero] at h1
  exact turnPath_twoStepAngle_quarter_ne h1

/-- A braid that turns is not the composition of two trivial braids: the composition of the
trivial string link with itself is trivial, and the braid of a full turn made during the first
half of the time is not. -/
theorem not_isComposition_trivial_turn :
    ¬ IsComposition (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 0) (turnBraid 0)
      (twoTurnBraid 1 0) := by
  rw [isComposition_iff_of_graph (p := fun i t => turnPath (stepAngle 0) i t)
    (p' := fun i t => turnPath (stepAngle 0) i t)
    (p'' := fun i t => turnPath (twoStepAngle 1 0) i t) (turnBraid_arc 0) (turnBraid_arc 0)
    (twoTurnBraid_arc 1 0)]
  intro h
  have hq : ((1 / 4 : ℝ)) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have h1 := (h 0 ⟨1 / 4, hq⟩).1 (by norm_num)
  have h2 : (doubleTime ⟨1 / 4, hq⟩ : ℝ) = 1 / 2 := by
    rw [coe_doubleTime (by norm_num)]; norm_num
  rw [h2, turnPath_stepAngle_zero] at h1
  exact turnPath_twoStepAngle_quarter_ne h1

/-! ### Composition: properties -/

/-- In a composition the two factors are joined at the level `1/2` over the points `x i`: the
top end of the squeezed `i`-th arc of the first factor and the bottom end of the squeezed `i`-th
arc of the second factor are the point `(x i, 1/2)`, which lies on the `i`-th arc of the
composite. -/
theorem IsComposition.junction {x : Fin n → S} {γ γ' γ'' : StringLink I x}
    (hc : IsComposition γ γ' γ'') (i : Fin n) :
    lowerHalf (γ.arc i 1) = upperHalf (γ'.arc i 0) ∧
      lowerHalf (γ.arc i 1) ∈ range (γ''.arc i) := by
  constructor
  · rw [stringLink_arc_one γ i, stringLink_arc_zero γ' i]
    exact lowerHalf_one_eq_upperHalf_zero (x i)
  · rw [hc i]
    exact Or.inl ⟨γ.arc i 1, mem_range_self _, rfl⟩

/-- In a composition the first string link fills the lower half: the part of the `i`-th arc of
the composite below the level `1/2` is the squeezed `i`-th arc of the first factor below that
level. -/
theorem isComposition_lower {x : Fin n → S} {γ γ' γ'' : StringLink I x}
    (hc : IsComposition γ γ' γ'') (i : Fin n) :
    range (γ''.arc i) ∩ {q | (q.2 : ℝ) < 1 / 2} =
      lowerHalf '' range (γ.arc i) ∩ {q | (q.2 : ℝ) < 1 / 2} := by
  rw [hc i, union_inter_distrib_right]
  have h : upperHalf '' range (γ'.arc i) ∩ {q : S × unitInterval | (q.2 : ℝ) < 1 / 2} = ∅ := by
    ext q
    constructor
    · rintro ⟨⟨r, -, rfl⟩, hq⟩
      have h1 : 1 / 2 ≤ 1 / 2 + (r.2 : ℝ) / 2 := by linarith [r.2.2.1]
      exact absurd hq (not_lt.2 h1)
    · intro hq
      exact absurd hq (notMem_empty q)
  rw [h, union_empty]

/-- In a composition the second string link fills the upper half: the part of the `i`-th arc of
the composite above the level `1/2` is the squeezed `i`-th arc of the second factor above that
level. -/
theorem isComposition_upper {x : Fin n → S} {γ γ' γ'' : StringLink I x}
    (hc : IsComposition γ γ' γ'') (i : Fin n) :
    range (γ''.arc i) ∩ {q | 1 / 2 < (q.2 : ℝ)} =
      upperHalf '' range (γ'.arc i) ∩ {q | 1 / 2 < (q.2 : ℝ)} := by
  rw [hc i, union_inter_distrib_right]
  have h : lowerHalf '' range (γ.arc i) ∩ {q : S × unitInterval | 1 / 2 < (q.2 : ℝ)} = ∅ := by
    ext q
    constructor
    · rintro ⟨⟨r, -, rfl⟩, hq⟩
      have h1 : (r.2 : ℝ) / 2 ≤ 1 / 2 := by linarith [r.2.2.2]
      exact absurd hq (not_lt.2 h1)
    · intro hq
      exact absurd hq (notMem_empty q)
  rw [h, empty_union]

/-- The factors are determined by the composite: if one string link is the composition of `γ₁`
and `γ₁'` and also of `γ₂` and `γ₂'`, then the `i`-th arcs of `γ₁` and `γ₂` have the same image,
and so do those of `γ₁'` and `γ₂'`. -/
theorem IsComposition.range_arc_eq {x : Fin n → S} {γ₁ γ₁' γ₂ γ₂' γ'' : StringLink I x}
    (h₁ : IsComposition γ₁ γ₁' γ'') (h₂ : IsComposition γ₂ γ₂' γ'') (i : Fin n) :
    range (γ₁.arc i) = range (γ₂.arc i) ∧ range (γ₁'.arc i) = range (γ₂'.arc i) := by
  have key : ∀ {δ δ' ε ε' : StringLink I x}, IsComposition δ δ' γ'' → IsComposition ε ε' γ'' →
      range (δ.arc i) ⊆ range (ε.arc i) ∧ range (δ'.arc i) ⊆ range (ε'.arc i) := by
    intro δ δ' ε ε' hδ hε
    constructor
    · rintro q ⟨t, rfl⟩
      have hq : lowerHalf (δ.arc i t) ∈ range (γ''.arc i) := by
        rw [hδ i]
        exact Or.inl ⟨_, mem_range_self t, rfl⟩
      rw [hε i] at hq
      rcases hq with ⟨r, hr, hrq⟩ | ⟨r, ⟨s, rfl⟩, hrq⟩
      · rw [← lowerHalf_injective hrq]
        exact hr
      · have hlev := congrArg (fun u : S × unitInterval => (u.2 : ℝ)) hrq
        have hlev' : 1 / 2 + ((ε'.arc i s).2 : ℝ) / 2 = ((δ.arc i t).2 : ℝ) / 2 := hlev
        have ht1 : ((δ.arc i t).2 : ℝ) = 1 := by
          linarith [(ε'.arc i s).2.2.1, (δ.arc i t).2.2.2]
        have hb : δ.arc i t ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) :=
          mem_boundary_of_level (δ.arc i t).1 (Or.inr ht1)
        rcases (δ.arc_mem_boundary_iff i t).1 hb with h0 | h1
        · exfalso
          have : t = 0 := Subtype.ext h0
          rw [this, stringLink_arc_zero δ i] at ht1
          simp at ht1
        · have ht : t = 1 := Subtype.ext h1
          rw [ht, stringLink_arc_one δ i, ← stringLink_arc_one ε i]
          exact mem_range_self _
    · rintro q ⟨t, rfl⟩
      have hq : upperHalf (δ'.arc i t) ∈ range (γ''.arc i) := by
        rw [hδ i]
        exact Or.inr ⟨_, mem_range_self t, rfl⟩
      rw [hε i] at hq
      rcases hq with ⟨r, ⟨s, rfl⟩, hrq⟩ | ⟨r, hr, hrq⟩
      · have hlev := congrArg (fun u : S × unitInterval => (u.2 : ℝ)) hrq
        have hlev' : ((ε.arc i s).2 : ℝ) / 2 = 1 / 2 + ((δ'.arc i t).2 : ℝ) / 2 := hlev
        have ht0 : ((δ'.arc i t).2 : ℝ) = 0 := by
          linarith [(δ'.arc i t).2.2.1, (ε.arc i s).2.2.2]
        have hb : δ'.arc i t ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) :=
          mem_boundary_of_level (δ'.arc i t).1 (Or.inl ht0)
        rcases (δ'.arc_mem_boundary_iff i t).1 hb with h0 | h1
        · have ht : t = 0 := Subtype.ext h0
          rw [ht, stringLink_arc_zero δ' i, ← stringLink_arc_zero ε' i]
          exact mem_range_self _
        · exfalso
          have : t = 1 := Subtype.ext h1
          rw [this, stringLink_arc_one δ' i] at ht0
          simp at ht0
      · rw [← upperHalf_injective hrq]
        exact hr
  exact ⟨Subset.antisymm (key h₁ h₂).1 (key h₂ h₁).1, Subset.antisymm (key h₁ h₂).2 (key h₂ h₁).2⟩

/-- The composition of two string links is unique up to a change of parameter: if `γ₁` and `γ₂`
are both compositions of `γ` and `γ'`, then each arc of `γ₁` is the corresponding arc of `γ₂`
precomposed with a homeomorphism of `[0, 1]` that fixes `0`.  So the two string links have the
same oriented arcs. -/
theorem exists_reparametrization_of_isComposition [T2Space S] {x : Fin n → S}
    {γ γ' γ₁ γ₂ : StringLink I x} (h₁ : IsComposition γ γ' γ₁) (h₂ : IsComposition γ γ' γ₂)
    (i : Fin n) :
    ∃ φ : unitInterval ≃ₜ unitInterval, φ 0 = 0 ∧ ∀ t, γ₂.arc i (φ t) = γ₁.arc i t := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_range_eq (γ₁.continuous_arc i) (γ₂.continuous_arc i)
    (fun t t' ht => (γ₁.arc_injective ht).2) (fun t t' ht => (γ₂.arc_injective ht).2)
    ((h₁ i).trans (h₂ i).symm)
  refine ⟨φ, ?_, hφ⟩
  have h3 : γ₂.arc i (φ 0) = γ₂.arc i 0 := by
    rw [hφ 0, stringLink_arc_zero γ₁ i, stringLink_arc_zero γ₂ i]
  exact (γ₂.arc_injective h3).2

/-- Two compositions of the same string links have the same image. -/
theorem carrier_eq_of_isComposition {x : Fin n → S} {γ γ' γ₁ γ₂ : StringLink I x}
    (h₁ : IsComposition γ γ' γ₁) (h₂ : IsComposition γ γ' γ₂) : γ₁.carrier = γ₂.carrier := by
  unfold Link.carrier
  have h : ∀ i, range (γ₁.arc i) = range (γ₂.arc i) := fun i => (h₁ i).trans (h₂ i).symm
  have hc : γ₁.toLink.carrier = γ₂.toLink.carrier := by
    unfold Knot.Link.carrier
    ext q
    simp
  rw [iUnion_congr h, hc]

/-! ### String links in a box -/

/-- The height of a point of an arc of a tangle lies between `0` and the height of the box. -/
theorem tangle_arc_height_mem {a c : ℕ} (T : TangleB a c) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (T.arc i t).2.2 ∈ Icc 0 T.height := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    rcases (T.arc_zero_mem i).2.2.2 with hz | hz
    · rw [hz]; exact ⟨le_refl _, T.height_pos.le⟩
    · rw [hz]; exact ⟨T.height_pos.le, le_refl _⟩
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h']
    rcases (T.arc_one_mem i).2.2.2 with hz | hz
    · rw [hz]; exact ⟨le_refl _, T.height_pos.le⟩
    · rw [hz]; exact ⟨T.height_pos.le, le_refl _⟩
  · have := T.arc_mem_openBox i t ⟨h, h'⟩
    exact ⟨this.2.2.2.2.1.le, this.2.2.2.2.2.le⟩

/-- A point of an arc of a tangle lies on the bottom or on the top face of the box exactly when
it is an end point of the arc. -/
theorem tangle_arc_height_eq_iff {a c : ℕ} (T : TangleB a c) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((T.arc i t).2.2 = 0 ∨ (T.arc i t).2.2 = T.height) ↔ (t = 0 ∨ t = 1) := by
  constructor
  · intro hz
    by_contra hne
    rw [not_or] at hne
    have h1 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
    have h2 : t < 1 := lt_of_le_of_ne ht.2 hne.2
    have := T.arc_mem_openBox i t ⟨h1, h2⟩
    rcases hz with hz | hz
    · exact absurd hz this.2.2.2.2.1.ne'
    · exact absurd hz this.2.2.2.2.2.ne
  · rintro (rfl | rfl)
    · exact (T.arc_zero_mem i).2.2.2
    · exact (T.arc_one_mem i).2.2.2

/-- The two notions of string link agree.  A string link in the sense of tangles in a box
(`TangleB.IsStringLink`: the strings run in the box `[0, 1] × [-1, 1] × [0, h]` from the top face
to the bottom face, over the points `p i`), whose strings are not tangent to these two faces,
gives a string link in the thickened plane over the points `(p i, 0)`: its `i`-th arc is the
`i`-th string, the height `z` being replaced by the level `1 - z / h`, so that the top of the box
is the level `0`. -/
theorem exists_stringLink_of_tangle {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) (h0 : ∀ i, deriv (fun t => (T.arc i t).2.2) 0 ≠ 0)
    (h1 : ∀ i, deriv (fun t => (T.arc i t).2.2) 1 ≠ 0) :
    ∃ γ : StringLink 𝓘(ℝ, ℝ × ℝ) (fun i => (p i, (0 : ℝ))),
      ∀ i (t : unitInterval), (γ.arc i t).1 = ((T.arc i t).1, (T.arc i t).2.1) ∧
        ((γ.arc i t).2 : ℝ) = 1 - (T.arc i t).2.2 / T.height := by
  suffices hex : ∃ (Q : Fin n × Bool → (ℝ × ℝ) × unitInterval)
      (γ : Link (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ((ℝ × ℝ) × unitInterval) Q 0),
      (∀ i (t : unitInterval), (γ.arc i t).1 = ((T.arc i t).1, (T.arc i t).2.1) ∧
        ((γ.arc i t).2 : ℝ) = 1 - (T.arc i t).2.2 / T.height) ∧
      ∀ i, γ.arc i 0 = ((p i, (0 : ℝ)), 0) ∧ γ.arc i 1 = ((p i, (0 : ℝ)), 1) by
    obtain ⟨Q, γ, harc, hends⟩ := hex
    obtain ⟨γ', hγ'⟩ := (exists_stringLink_iff (x := fun i => (p i, (0 : ℝ))) γ).2 hends
    exact ⟨γ', fun i t => by rw [hγ' i t]; exact harc i t⟩
  have hh : T.height ≠ 0 := T.height_pos.ne'
  have hx : ∀ i, ContDiff ℝ ∞ (fun t => (T.arc i t).1) := fun i =>
    contDiff_fst.comp (T.arc_contDiff i)
  have hy : ∀ i, ContDiff ℝ ∞ (fun t => (T.arc i t).2.1) := fun i =>
    contDiff_fst.comp (contDiff_snd.comp (T.arc_contDiff i))
  have hz : ∀ i, ContDiff ℝ ∞ (fun t => (T.arc i t).2.2) := fun i =>
    contDiff_snd.comp (contDiff_snd.comp (T.arc_contDiff i))
  have hq : ∀ i, ContDiff ℝ ∞ (fun t => ((T.arc i t).1, (T.arc i t).2.1)) := fun i =>
    (hx i).prodMk (hy i)
  have hu : ∀ i, ContDiff ℝ ∞ (fun t => 1 - (T.arc i t).2.2 / T.height) := fun i =>
    contDiff_const.sub ((hz i).div_const _)
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - (T.arc i t).2.2 / T.height ∈ Icc (0 : ℝ) 1 := by
    intro i t ht
    have h := tangle_arc_height_mem T i ht
    have h2 : 0 ≤ (T.arc i t).2.2 / T.height := div_nonneg h.1 T.height_pos.le
    have h3 : (T.arc i t).2.2 / T.height ≤ 1 := (div_le_one T.height_pos).2 h.2
    exact ⟨by linarith, by linarith⟩
  have hderu : ∀ i t, deriv (fun t => 1 - (T.arc i t).2.2 / T.height) t =
      -(deriv (fun t => (T.arc i t).2.2) t / T.height) := by
    intro i t
    have hd : HasDerivAt (fun t => (T.arc i t).2.2) (deriv (fun t => (T.arc i t).2.2) t) t :=
      ((hz i).differentiable (by simp)).differentiableAt.hasDerivAt
    have := (hd.div_const T.height).const_sub 1
    exact this.deriv
  have hderiv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (fun t => ((T.arc i t).1, (T.arc i t).2.1)) t ≠ 0 ∨
        deriv (fun t => 1 - (T.arc i t).2.2 / T.height) t ≠ 0 := by
    intro i t ht
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    apply T.arc_deriv_ne_zero i t ht
    have hd : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    have hdx : HasDerivAt (fun t => (T.arc i t).1) (deriv (T.arc i) t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    have hdy : HasDerivAt (fun t => (T.arc i t).2.1) (deriv (T.arc i) t).2.1 t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd
    have hdz : HasDerivAt (fun t => (T.arc i t).2.2) (deriv (T.arc i) t).2.2 t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd
    have hdq : HasDerivAt (fun t => ((T.arc i t).1, (T.arc i t).2.1))
        ((deriv (T.arc i) t).1, (deriv (T.arc i) t).2.1) t := hdx.prodMk hdy
    rw [hdq.deriv] at hc1
    rw [hderu, hdz.deriv, neg_eq_zero, div_eq_zero_iff] at hc2
    have hz0 : (deriv (T.arc i) t).2.2 = 0 := hc2.resolve_right hh
    have hx0 : (deriv (T.arc i) t).1 = 0 := congrArg Prod.fst hc1
    have hy0 : (deriv (T.arc i) t).2.1 = 0 := congrArg Prod.snd hc1
    exact Prod.ext hx0 (Prod.ext hy0 hz0)
  have hinj : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ((T.arc i t).1, (T.arc i t).2.1) = ((T.arc i' t').1, (T.arc i' t').2.1) →
      1 - (T.arc i t).2.2 / T.height = 1 - (T.arc i' t').2.2 / T.height → i = i' ∧ t = t' := by
    intro i i' t ht t' ht' h1' h2'
    apply T.arc_injective i i' t ht t' ht'
    have hz' : (T.arc i t).2.2 = (T.arc i' t').2.2 := by
      have : (T.arc i t).2.2 / T.height = (T.arc i' t').2.2 / T.height := by linarith
      field_simp at this
      exact this
    exact Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h1').2 hz')
  have hbdry : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - (T.arc i t).2.2 / T.height = 0 ∨ 1 - (T.arc i t).2.2 / T.height = 1) ↔
        (t = 0 ∨ t = 1) := by
    intro i t ht
    rw [← tangle_arc_height_eq_iff T i ht]
    constructor
    · rintro (h | h)
      · right
        have : (T.arc i t).2.2 / T.height = 1 := by linarith
        rwa [div_eq_one_iff_eq hh] at this
      · left
        have : (T.arc i t).2.2 / T.height = 0 := by linarith
        exact (div_eq_zero_iff.1 this).resolve_right hh
    · rintro (h | h)
      · right
        rw [h, zero_div, sub_zero]
      · left
        rw [h, div_self hh, sub_self]
  have h0' : ∀ i, deriv (fun t => 1 - (T.arc i t).2.2 / T.height) 0 ≠ 0 := by
    intro i
    rw [hderu, neg_ne_zero]
    exact div_ne_zero (h0 i) hh
  have h1' : ∀ i, deriv (fun t => 1 - (T.arc i t).2.2 / T.height) 1 ≠ 0 := by
    intro i
    rw [hderu, neg_ne_zero]
    exact div_ne_zero (h1 i) hh
  refine ⟨_, ofCurves _ _ hq hu hmem hderiv hinj hbdry h0' h1', fun i t => ?_, fun i => ?_⟩
  · rw [ofCurves_arc]
    exact ⟨rfl, coe_projIcc_of_mem (hmem i t t.2)⟩
  · rw [ofCurves_arc, ofCurves_arc]
    have e0 := (hT.2 i).1
    have e1 := (hT.2 i).2
    constructor
    · refine Prod.ext ?_ (Subtype.ext ?_)
      · show ((T.arc i ((0 : unitInterval) : ℝ)).1, (T.arc i ((0 : unitInterval) : ℝ)).2.1) =
          (p i, 0)
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, e0]
      · rw [coe_projIcc_of_mem (hmem i _ (0 : unitInterval).2),
          show ((0 : unitInterval) : ℝ) = 0 from rfl, e0]
        show 1 - T.height / T.height = 0
        rw [div_self hh, sub_self]
    · refine Prod.ext ?_ (Subtype.ext ?_)
      · show ((T.arc i ((1 : unitInterval) : ℝ)).1, (T.arc i ((1 : unitInterval) : ℝ)).2.1) =
          (p i, 0)
        rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, e1]
      · rw [coe_projIcc_of_mem (hmem i _ (1 : unitInterval).2),
          show ((1 : unitInterval) : ℝ) = 1 from rfl, e1]
        show 1 - (0 : ℝ) / T.height = 1
        rw [zero_div, sub_zero]

end Clasper.StringLinkSanity

/-
Isotopy with fixed end points of tangles framed with the vector `(1, 0, 0)` there, and framed
tangles whose end points lie at integer places.
-/
import Canon.Lemmas.Checks.Witnesses.EndVector.Classes
import Canon.Lemmas.Tangle.FramedEndSets
import Canon.Lemmas.Tangle.PresentsEven

/-!
# The end vector `(1, 0, 0)` at fixed end points

Many authors let the tangles from a word of `m` signs to a word of `n` signs end at the points
`(i, 0, 0)` and `(j, 0, 1)`, with the framing vector `(1, 0, 0)` there, and identify them by the
isotopies that move neither the end points nor these vectors. The morphisms `TangleB.FramedHom v w`
are classes of framed tangles with the end vector `(0, -1, 0)` whose end points may slide. This
file has what is needed to compare the two sets of classes.

## Main definitions and results

* `EndFramed.IsFixedEndIsotopic`: isotopy with fixed end points and fixed end vectors;
  `isFixedEndIsotopic_iff`: it is the same for the two end vectors.
* `HasIntegerEnds T m n`: the end points of `T` are the points `(i, 0, 0)` and `(j, 0, 1)`;
  `exists_freeEndIsotopic_hasIntegerEnds`: those of a framed tangle can be moved to these points.
* `exists_isFixedEndIsotopic_isQuarterTurnOf`: up to isotopy with fixed end points a tangle framed
  with `(1, 0, 0)` has a quarter turn of the framing near the two faces.
-/

open Set TangleB
open scoped ContDiff

namespace Checks.EndVector

variable {a c : ℕ} {e e' : ℝ × ℝ × ℝ}

/-! ### Isotopy with fixed end points -/

/-- Two framed tangles are isotopic with fixed end points and fixed end vectors: up to changes of
parametrisation, they are joined by a smooth family of framed tangles with the vector `e` at the
end points, and these do not move. -/
def EndFramed.IsFixedEndIsotopic (X Y : EndFramed e a c) : Prop :=
  ∃ F : ℝ → EndFramed e a c, EndFramed.IsSmoothFamily F ∧ HasFixedEnds (fun s => (F s).tangle) ∧
    X.IsReparam (F 0) ∧ (F 1).IsReparam Y

/-- The tangles of two framed tangles that are isotopic with fixed end points are so too. -/
theorem EndFramed.IsFixedEndIsotopic.tangle {X Y : EndFramed e a c} (h : X.IsFixedEndIsotopic Y) :
    X.tangle.FixedEndIsotopic Y.tangle := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  exact ⟨_, hF.1, hE, h0.tangle, h1.tangle⟩

/-- Turning space about the end points respects isotopy with fixed end points. -/
theorem EndFramed.IsFixedEndIsotopic.turned {X Y : EndFramed e a c} (hXY : X.IsFixedEndIsotopic Y)
    (θ : ℝ) (h : Curve.turn θ e = e') : (X.turned θ h).IsFixedEndIsotopic (Y.turned θ h) := by
  obtain ⟨F, hF, hE, h0, h1⟩ := hXY
  exact ⟨_, hF.turned θ h, fun s i =>
    ⟨(endPoint_image_aboutEnds (F s).tangle θ (i, false)).trans
      ((hE s i).1.trans (endPoint_image_aboutEnds (F 0).tangle θ (i, false)).symm),
    (endPoint_image_aboutEnds (F s).tangle θ (i, true)).trans
      ((hE s i).2.trans (endPoint_image_aboutEnds (F 0).tangle θ (i, true)).symm)⟩,
    h0.turned θ h, h1.turned θ h⟩

/-- **Isotopy with fixed end points is the same for the two end vectors.** Two tangles framed with
`(1, 0, 0)` are isotopic with fixed end points exactly when their quarter turns are. -/
theorem isFixedEndIsotopic_iff {X Y : EndFramed (1, 0, 0) a c} :
    X.IsFixedEndIsotopic Y ↔ (quarterTurn a c X).FixedEndIsotopic (quarterTurn a c Y) := by
  constructor
  · intro h
    obtain ⟨F, hF, hE, h0, h1⟩ := h.turned (-(Real.pi / 2)) Curve.turn_neg_pi_div_two
    exact ⟨fun s => framedEquiv a c (F s), hF, hE, h0, h1⟩
  · rintro ⟨F, hF, hE, h0, h1⟩
    have h : (X.turned _ Curve.turn_neg_pi_div_two).IsFixedEndIsotopic
        (Y.turned _ Curve.turn_neg_pi_div_two) :=
      ⟨fun s => (framedEquiv a c).symm (F s), hF, hE, h0, h1⟩
    have h' := h.turned (Real.pi / 2) Curve.turn_pi_div_two
    rwa [X.turned_turned_neg (by ring), Y.turned_turned_neg (by ring)] at h'

/-! ### The standard end points -/

/-- The end points of the tangle `T` are the points `(i, 0, 0)` for `i = 1, …, m` and `(j, 0, 1)`
for `j = 1, …, n`, in the box of height `1` and width `max m n + 1`. -/
def HasIntegerEnds (T : TangleB a c) (m n : ℕ) : Prop :=
  T.width = max (m : ℝ) n + 1 ∧ T.height = 1 ∧
    range T.endPoint = (fun i : ℕ => ((i : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 m ∪
      (fun j : ℕ => ((j : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 n

/-- An increasing diffeomorphism of the line moves the end points on one line of a wide box to the
first integers. -/
theorem exists_isIncrDiffeo_integers (T : TangleB a c) (top : Bool)
    (h : ((T.faceWord top).length : ℝ) < T.width) :
    ∃ χ : ℝ → ℝ, IsIncrDiffeo χ ∧ χ 0 = 0 ∧ χ T.width = T.width ∧
      (fun e => χ (T.endPoint e).1) '' {e | T.IsTopEnd e ↔ top = true} =
        (fun i : ℕ => (i : ℝ)) '' Icc 1 (T.faceWord top).length := by
  obtain ⟨L, hmem, hlt⟩ := T.exists_list_faceWord top
  rw [T.faceWord_eq_map top hmem hlt, List.length_map] at h ⊢
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_isIncrDiffeo_places
    (x := fun i : Fin L.length => (T.endPoint (L.get i)).1)
    (fun i j hij => List.pairwise_iff_get.1 hlt i j hij) T.width_pos
    (fun i => ⟨(T.endPoint_mem_endLines _).1, (T.endPoint_mem_endLines _).2.1⟩) h
  refine ⟨χ, h1, h2, h3, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ((hmem e).2 he)
    exact ⟨i + 1, ⟨by omega, i.2⟩, (Nat.cast_succ _).trans (h4 i).symm⟩
  · rintro _ ⟨i, ⟨hi, hi'⟩, rfl⟩
    refine ⟨L.get ⟨i - 1, by omega⟩, (hmem _).1 (List.get_mem _ _), (h4 ⟨i - 1, by omega⟩).trans ?_⟩
    show ((i - 1 : ℕ) : ℝ) + 1 = i
    rw [Nat.cast_sub hi]
    simp

/-- **The end points can be moved to the standard points.** Every framed tangle is isotopic with
free ends to one whose end points are the points `(i, 0, 0)` and `(j, 0, 1)`. -/
theorem exists_freeEndIsotopic_hasIntegerEnds (T : FramedTangleB a c) :
    ∃ S : FramedTangleB a c, T.FreeEndIsotopic S ∧
      HasIntegerEnds S.toTangleB T.toTangleB.botWord.length T.toTangleB.topWord.length := by
  obtain ⟨m, hm⟩ : ∃ m, m = T.toTangleB.botWord.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T.toTangleB.topWord.length := ⟨_, rfl⟩
  have hW : 0 < max (m : ℝ) n + 1 := by positivity
  -- the box is given the right size
  obtain ⟨S, hw, hh, hS⟩ : ∃ S : FramedTangleB a c, S.width = max (m : ℝ) n + 1 ∧ S.height = 1 ∧
      T.FreeEndIsotopic S := by
    refine ⟨T.rescale (fun x => (max (m : ℝ) n + 1) / T.width * x) (fun x => 1 / T.height * x)
      (FramedTangleB.isIncrDiffeo_const_mul (div_pos hW T.width_pos))
      (FramedTangleB.isIncrDiffeo_const_mul (div_pos one_pos T.height_pos)) (mul_zero _)
      (mul_zero _), div_mul_cancel₀ _ T.width_pos.ne', div_mul_cancel₀ _ T.height_pos.ne',
      (FramedTangleB.isotopic_rescale T _ _ _ _).freeEndIsotopic⟩
  have hbm : (S.toTangleB.faceWord false).length = m := by
    rw [hm, hS.botWord_eq]
    rfl
  have htn : (S.toTangleB.faceWord true).length = n := by
    rw [hn, hS.topWord_eq]
    rfl
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_isIncrDiffeo_integers S.toTangleB false (by
    rw [hbm, hw]
    linarith [le_max_left (m : ℝ) n])
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := exists_isIncrDiffeo_integers S.toTangleB true (by
    rw [htn, hw]
    linarith [le_max_right (m : ℝ) n])
  rw [hbm] at hb4
  rw [htn] at ht4
  have hχ := isXShear_lerp hb1 ht1 hb2 hb3 ht2 ht3 (ρ := Real.smoothTransition)
    Real.smoothTransition.contDiff
    fun z => ⟨Real.smoothTransition.nonneg z, Real.smoothTransition.le_one z⟩
  have hpt : ∀ e, (S.xShear _ hχ).endPoint e =
      xShearMap (fun p => (1 - Real.smoothTransition p.2) * b p.1 +
        Real.smoothTransition p.2 * t p.1) (S.endPoint e) := fun _ => rfl
  have hbot : ∀ e, ¬ S.IsTopEnd e → (S.xShear _ hχ).endPoint e = (b (S.endPoint e).1, 0, 0) := by
    intro e he
    have hz : (S.endPoint e).2.2 = 0 := (S.toTangleB.not_isTopEnd_iff e).1 he
    have hy : (S.endPoint e).2.1 = 0 := (S.toTangleB.endPoint_mem_endLines e).2.2.1
    simp [hpt, xShearMap, hz, hy]
  have htop : ∀ e, S.IsTopEnd e → (S.xShear _ hχ).endPoint e = (t (S.endPoint e).1, 0, 1) := by
    intro e he
    have hz : (S.endPoint e).2.2 = 1 := Eq.trans he hh
    have hy : (S.endPoint e).2.1 = 0 := (S.toTangleB.endPoint_mem_endLines e).2.2.1
    simp [hpt, xShearMap, hz, hy]
  refine ⟨S.xShear _ hχ, hS.trans (S.freeEndIsotopic_xShear hχ), ?_⟩
  rw [← hm, ← hn]
  refine ⟨hw, hh, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨e, rfl⟩
    by_cases he : S.IsTopEnd e
    · obtain ⟨j, hj, h⟩ := ht4.subset (mem_image_of_mem _ (show e ∈ {e | _ ↔ _} by simpa using he))
      exact Or.inr ⟨j, hj, by rw [htop e he]; exact congrArg (·, (0 : ℝ), (1 : ℝ)) h⟩
    · obtain ⟨i, hi, h⟩ := hb4.subset (mem_image_of_mem _ (show e ∈ {e | _ ↔ _} by simpa using he))
      exact Or.inl ⟨i, hi, by rw [hbot e he]; exact congrArg (·, (0 : ℝ), (0 : ℝ)) h⟩
  · rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · obtain ⟨e, he, h⟩ := hb4.superset (mem_image_of_mem _ hi)
      exact ⟨e, by rw [hbot e (by simpa using he)]; exact congrArg (·, (0 : ℝ), (0 : ℝ)) h⟩
    · obtain ⟨e, he, h⟩ := ht4.superset (mem_image_of_mem _ hj)
      exact ⟨e, by rw [htop e (by simpa using he)]; exact congrArg (·, (0 : ℝ), (1 : ℝ)) h⟩

/-! ### Quarter turns -/

/-- The quarter turn of a framed tangle has the same end points. -/
theorem endPoint_quarterTurn (X : EndFramed (1, 0, 0) a c) :
    (quarterTurn a c X).toTangleB.endPoint = X.tangle.endPoint :=
  funext fun b => endPoint_image_aboutEnds X.tangle _ b

/-- Every tangle framed with `(1, 0, 0)` at the end points is isotopic with fixed end points to one
whose framing has a quarter turn near the two faces. -/
theorem exists_isFixedEndIsotopic_isQuarterTurnOf (X : EndFramed (1, 0, 0) a c) :
    ∃ (Y : EndFramed (1, 0, 0) a c) (G : FramedTangleB a c), X.IsFixedEndIsotopic Y ∧
      G.IsQuarterTurnOf Y.tangle Y.arcFrame Y.circleFrame := by
  obtain ⟨G, hG, ht⟩ := (quarterTurn a c X).exists_fixedEndIsotopic_transversal
  obtain ⟨ν, μ, hfr, hq⟩ := G.exists_isQuarterTurnOf ht
  exact ⟨⟨G.toTangleB, ν, μ, hfr⟩, G, isFixedEndIsotopic_iff.2
    (hG.trans (fixedEndIsotopic_quarterTurn ⟨G.toTangleB, ν, μ, hfr⟩ hq)), hq⟩

end Checks.EndVector

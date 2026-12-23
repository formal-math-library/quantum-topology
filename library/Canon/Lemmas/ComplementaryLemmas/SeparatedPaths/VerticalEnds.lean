import Canon.Geometry.Manifold.MorseTheory.Compactification
import Canon.Lemmas.ComplementaryLemmas.ZPath.Regular
import Canon.Lemmas.ComplementaryLemmas.ZPath.Steps

/-!
# Z-paths with vertical ends

Constant vertical segments can be put before a horizontal first segment of a Z-path and behind a
horizontal last one. So every Z-path has a form whose first and last segments are vertical.

## Main results

* `ComplementaryLemmas.exists_verticalEnds`: the form with vertical ends, which has the same segments up to
  constant ones at the ends.
* `ComplementaryLemmas.exists_mk_eq_verticalEnds`: each point of the space of Z-paths is given by a Z-path
  with vertical ends.
-/

open Set Bundle Manifold
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {J : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {f : TotalSpace F E → ℝ}
  {ξ : TotalSpace F E → F} {h : B → ℝ} {η : (b : B) → TangentSpace J b} {x y : TotalSpace F E}

/-- A constant segment is a flow-line. -/
theorem isFlowLine_const (ξ : TotalSpace F E → F) (x : TotalSpace F E) :
    (⟨0, 0, fun _ ↦ x⟩ : PathSegment (TotalSpace F E)).IsFlowLine ξ :=
  ⟨⟨⟨le_rfl, continuousOn_const, fun _ ha _ hb _ ↦ (le_antisymm ha.2 ha.1).trans
    (le_antisymm hb.2 hb.1).symm⟩, x.proj, fun _ _ ↦ rfl⟩, PathSegment.isRegular_point 0 _,
    fun _ hT ↦ absurd (hT.1.trans hT.2) (lt_irrefl _)⟩

/-- Every Z-path becomes one whose first and last segments are vertical when at most one constant
segment is put before it and at most one behind it. -/
theorem exists_verticalEnds (γ : ZPath J f ξ h η x y) :
    ∃ (γ' : ZPath J f ξ h η x y) (k l : ℕ), k ≤ 1 ∧ l ≤ 1 ∧ γ'.n = k + γ.n + l ∧
      γ'.vertical ⟨0, γ'.pos⟩ = true ∧
      γ'.vertical ⟨γ'.n - 1, Nat.sub_lt γ'.pos one_pos⟩ = true ∧
      (∀ (i : Fin γ.n) (hi : k + i.1 < γ'.n), γ'.seg ⟨k + i.1, hi⟩ = γ.seg i) ∧
      ∀ j : Fin γ'.n, j.1 < k ∨ k + γ.n ≤ j.1 → (γ'.seg j).lo = (γ'.seg j).hi := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 0 ∧ γ.vertical ⟨0, γ.pos⟩ = true ∨
      k = 1 ∧ γ.vertical ⟨0, γ.pos⟩ = false := by
    cases γ.vertical ⟨0, γ.pos⟩
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = 0 ∧ γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true ∨
      l = 1 ∧ γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = false := by
    cases γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  have hpos := γ.pos
  -- the segments and their directions, with constant segments outside the path
  let s : ℕ → PathSegment (TotalSpace F E) := fun j ↦
    if j < k then ⟨0, 0, fun _ ↦ x⟩ else if hj : j - k < γ.n then γ.seg ⟨j - k, hj⟩ else
      ⟨0, 0, fun _ ↦ y⟩
  let v : ℕ → Bool := fun j ↦
    if j < k then true else if hj : j - k < γ.n then γ.vertical ⟨j - k, hj⟩ else true
  have hs : ∀ (i : ℕ) (hi : i < γ.n), s (k + i) = γ.seg ⟨i, hi⟩ := fun i hi ↦ by
    simp only [s, Nat.add_sub_cancel_left, hi, dif_pos, if_neg (show ¬ k + i < k by omega)]
  have hv : ∀ (i : ℕ) (hi : i < γ.n), v (k + i) = γ.vertical ⟨i, hi⟩ := fun i hi ↦ by
    simp only [v, Nat.add_sub_cancel_left, hi, dif_pos, if_neg (show ¬ k + i < k by omega)]
  have hs₀ : ∀ j < k, s j = ⟨0, 0, fun _ ↦ x⟩ ∧ v j = true := fun j hj ↦ by simp [s, v, hj]
  have hs₁ : ∀ j, k + γ.n ≤ j → s j = ⟨0, 0, fun _ ↦ y⟩ ∧ v j = true := fun j hj ↦ by
    simp only [s, v, if_neg (show ¬ j < k by omega), dif_neg (show ¬ j - k < γ.n by omega)]
    exact ⟨trivial, trivial⟩
  -- the three kinds of indices
  have hcase : ∀ j, j < k ∨ (∃ i : Fin γ.n, j = k + i.1) ∨ k + γ.n ≤ j := fun j ↦ by
    by_cases h₁ : j < k
    · exact Or.inl h₁
    · by_cases h₂ : j - k < γ.n
      · exact Or.inr (Or.inl ⟨⟨j - k, h₂⟩, by simp only; omega⟩)
      · exact Or.inr (Or.inr (by omega))
  refine ⟨⟨k + γ.n + l, fun j ↦ s j.1, fun j ↦ v j.1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    k, l, by omega, by omega, rfl, ?_, ?_, fun i _ ↦ hs i.1 i.2, ?_⟩
  · intro j
    rcases hcase j.1 with hj | ⟨i, hi⟩ | hj
    · simp only [(hs₀ _ hj).1, (hs₀ _ hj).2]
      exact le_refl (f x)
    · simp only [hi, hs i.1 i.2, hv i.1 i.2]
      exact γ.descending i
    · simp only [(hs₁ _ hj).1, (hs₁ _ hj).2]
      exact le_refl (f y)
  · intro j hj
    rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have := hs 0 hpos
      simp only [zero_add] at this
      simp only [hj, this]
      exact γ.start ⟨0, hpos⟩ rfl
    · simp only [hj, (hs₀ 0 one_pos).1]
  · intro j hj
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have hj' : j.1 = k + (γ.n - 1) := by omega
      simp only [hj', hs (γ.n - 1) (by omega)]
      exact γ.finish ⟨γ.n - 1, by omega⟩ (by simp only; omega)
    · simp only [(hs₁ j.1 (by omega)).1]
  · intro j j' hj
    have hj' := j'.2
    rcases hcase j.1 with h₁ | ⟨i, hi⟩ | h₁
    · have h₂ : j'.1 = k + 0 := by omega
      simp only [h₂, hs 0 hpos, (hs₀ _ h₁).1]
      exact (γ.start ⟨0, hpos⟩ rfl).symm
    · by_cases hi' : i.1 + 1 < γ.n
      · have h₂ : j'.1 = k + (i.1 + 1) := by omega
        simp only [h₂, hi, hs i.1 i.2, hs _ hi']
        exact γ.chain i ⟨i.1 + 1, hi'⟩ rfl
      · simp only [hi, hs i.1 i.2, (hs₁ j'.1 (by omega)).1]
        exact γ.finish i (by omega)
    · omega
  · intro j j' hj
    have hj' := j'.2
    rcases hcase j.1 with h₁ | ⟨i, hi⟩ | h₁
    · have h₂ : j'.1 = k + 0 := by omega
      simp only [h₂, hv 0 hpos, (hs₀ _ h₁).2]
      rcases hk with ⟨rfl, -⟩ | ⟨rfl, hk⟩
      · omega
      · simp [hk]
    · by_cases hi' : i.1 + 1 < γ.n
      · have h₂ : j'.1 = k + (i.1 + 1) := by omega
        simp only [h₂, hi, hv i.1 i.2, hv _ hi']
        exact γ.alternate i ⟨i.1 + 1, hi'⟩ rfl
      · simp only [hi, hv i.1 i.2, (hs₁ j'.1 (by omega)).2]
        rcases hl with ⟨rfl, -⟩ | ⟨rfl, hl⟩
        · omega
        · have : i = ⟨γ.n - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this, hl]
          rfl
    · omega
  · intro j hvj
    have hj' := j.2
    rcases hcase j.1 with h₁ | ⟨i, hi⟩ | h₁
    · simp only [(hs₀ _ h₁).1]
      exact ⟨isFlowLine_const ξ x, fun h ↦ absurd (by omega) h⟩
    · simp only [hi, hs i.1 i.2, hv i.1 i.2] at hvj ⊢
      refine ⟨(γ.flowLine i hvj).1, fun h₁ h₂ ↦ (γ.flowLine i hvj).2 (fun h₀ ↦ ?_) fun h₀ ↦ ?_⟩
      · rcases hk with ⟨rfl, -⟩ | ⟨rfl, hk⟩
        · omega
        · have : i = ⟨0, hpos⟩ := Fin.ext h₀
          rw [this, hk] at hvj
          exact absurd hvj (by decide)
      · rcases hl with ⟨rfl, -⟩ | ⟨rfl, hl⟩
        · omega
        · have : i = ⟨γ.n - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this, hl] at hvj
          exact absurd hvj (by decide)
    · simp only [(hs₁ _ h₁).1]
      exact ⟨isFlowLine_const ξ y, fun _ h ↦ absurd (by omega) h⟩
  · intro j hvj
    rcases hcase j.1 with h₁ | ⟨i, hi⟩ | h₁
    · exact absurd ((hs₀ _ h₁).2.symm.trans hvj) (by decide)
    · simp only [hi, hs i.1 i.2, hv i.1 i.2] at hvj ⊢
      exact γ.horizontal i hvj
    · exact absurd ((hs₁ _ h₁).2.symm.trans hvj) (by decide)
  · intro j hn
    have h₁ : j.1 = k + 0 := by omega
    simp only [h₁, hs 0 hpos]
    exact γ.single ⟨0, hpos⟩ (by omega)
  · show v 0 = true
    rcases hk with ⟨rfl, hk⟩ | ⟨rfl, -⟩
    · simpa [hk] using hv 0 hpos
    · exact (hs₀ 0 one_pos).2
  · show v (k + γ.n + l - 1) = true
    rcases hl with ⟨rfl, hl⟩ | ⟨rfl, -⟩
    · rw [show k + γ.n + 0 - 1 = k + (γ.n - 1) by omega, hv _ (by omega), hl]
    · exact (hs₁ _ (by omega)).2
  · rintro ⟨j, hj⟩ (h | h)
    · show (s j).lo = (s j).hi
      rw [(hs₀ _ h).1]
    · show (s j).lo = (s j).hi
      rw [(hs₁ _ h).1]

/-- Z-paths that differ by reparametrisations of their segments give the same point of the space of
Z-paths. -/
theorem mk_eq_mk_of_equivalent {γ γ' : ZPath J f ξ h η x y} (hγ : γ.Equivalent γ') :
    ZPathSpace.mk J γ = ZPathSpace.mk J γ' :=
  Sigma.ext rfl (heq_of_eq (Quot.sound (ZPath.steps_iff_samePath.2 (.equivalent hγ))))

/-- Each point of the space of Z-paths is given by a Z-path whose first and last segments are
vertical. -/
theorem exists_mk_eq_verticalEnds (c : ZPathSpace J f ξ h η) :
    ∃ γ : ZPath J f ξ h η c.1.1 c.1.2, ZPathSpace.mk J γ = c ∧ γ.vertical ⟨0, γ.pos⟩ = true ∧
      γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true := by
  obtain ⟨⟨x, y⟩, c⟩ := c
  induction c using Quot.ind with
  | mk γ =>
    obtain ⟨γ', k, l, -, -, hn, h₀, h₁, hs, hc⟩ := exists_verticalEnds γ
    refine ⟨γ', Eq.symm (Sigma.ext rfl (heq_of_eq (Quot.sound ?_))), h₀, h₁⟩
    have hs' (i : Fin γ.n) : γ'.seg ⟨k + i.1, by omega⟩ = γ.seg i := hs i _
    let e (i : {i // (γ.seg i).lo < (γ.seg i).hi}) : {i // (γ'.seg i).lo < (γ'.seg i).hi} :=
      ⟨⟨k + i.1.1, by omega⟩, by rw [hs']; exact i.2⟩
    have he : StrictMono e := fun i j hij ↦ Nat.add_lt_add_left hij k
    have he' : Function.Surjective e := fun ⟨j, hj⟩ ↦ by
      have hj' : k ≤ j.1 ∧ j.1 < k + γ.n := by
        by_contra h
        exact hj.ne (hc j (by omega))
      have hij : (⟨k + (j.1 - k), by omega⟩ : Fin γ'.n) = j := Fin.ext (by simp only; omega)
      exact ⟨⟨⟨j.1 - k, by omega⟩, by rw [← hs', hij]; exact hj⟩, Subtype.ext hij⟩
    refine ⟨he.orderIsoOfSurjective e he', fun i ↦ ?_⟩
    show (γ.seg i.1).Reparam (γ'.seg (e i).1)
    rw [show γ'.seg (e i).1 = γ.seg i.1 from hs' i.1]
    exact ZPath.reparam_refl _

end ComplementaryLemmas

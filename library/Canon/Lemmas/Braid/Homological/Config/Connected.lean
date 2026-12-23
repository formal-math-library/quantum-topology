import Canon.Lemmas.Braid.Homological.Config.Basic

/-!
# The configuration space of several points of a punctured disc is path connected

The points of a configuration can be moved one after another along paths that avoid the marked
points and the points at rest.  Consequently a continuous self-map of the covering space by
logarithms that commutes with the covering transformations is determined by the map below it and
one value.

## Main results

* `Braid.Config.instPathConnectedSpace`: the configuration space is path connected.
* `Braid.Config.lift_unique`: uniqueness of lifts.
-/

open Set Metric Function UnorderedConfigurationSpace

namespace Braid.Config

variable {P : Finset (ball (0 : ℂ) 1)} {n : ℕ}

/-- Two tuples that differ in one entry are joined by a path of tuples. -/
theorem joined_of_eq_off {w w' : Tuples P n} {i : Fin n}
    (h : ∀ j, j ≠ i → (w.1 j : UnmarkedPoint P) = w'.1 j) : Joined w w' := by
  have hs : (punctures P ∪ point w '' {i}ᶜ).Countable :=
    (P.finite_toSet.image _).countable.union (Set.toFinite _).countable
  have h' : ∀ j, j ≠ i → point w' j = point w j := fun j hj => by rw [point, point, h j hj]
  have ha : point w i ∈ closedBall (0 : ℂ) 1 \ (punctures P ∪ point w '' {i}ᶜ) :=
    ⟨(w.1 i).1.2, fun hm => hm.elim (w.1 i).2 fun ⟨j, hj, e⟩ => hj (point_injective w e)⟩
  have hb : point w' i ∈ closedBall (0 : ℂ) 1 \ (punctures P ∪ point w '' {i}ᶜ) :=
    ⟨(w'.1 i).1.2, fun hm => hm.elim (w'.1 i).2 fun ⟨j, hj, e⟩ =>
      hj (point_injective w' ((h' j hj).trans e))⟩
  obtain ⟨γ, hγ⟩ := Complex.joinedIn_closedBall_diff_countable hs ha hb
  let pt : unitInterval → UnmarkedPoint P := fun t =>
    ⟨⟨γ t, (hγ t).1⟩, fun hm => (hγ t).2 (Or.inl hm)⟩
  have hptc : Continuous pt := (γ.continuous.subtype_mk _).subtype_mk _
  have hinj : ∀ t, Injective (update (w.1 : Fin n → UnmarkedPoint P) i (pt t)) := by
    intro t j j' e
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · rw [hj, hj']
    · rw [hj, update_self, update_of_ne hj'] at e
      exact absurd (Or.inr ⟨j', hj', (congrArg (fun z : UnmarkedPoint P => (z.1 : ℂ)) e).symm⟩)
        (hγ t).2
    · rw [hj', update_self, update_of_ne hj] at e
      exact absurd (Or.inr ⟨j, hj, congrArg (fun z : UnmarkedPoint P => (z.1 : ℂ)) e⟩) (hγ t).2
    · rw [update_of_ne hj, update_of_ne hj'] at e
      exact w.2 e
  refine ⟨{ toFun := fun t => ⟨_, hinj t⟩
            continuous_toFun := continuous_tuple fun j => ?_
            source' := ?_
            target' := ?_ }⟩
  · by_cases hj : j = i
    · subst hj
      simpa using hptc
    · simp only [update_of_ne hj]
      exact continuous_const
  · refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [update_self]
      exact Subtype.ext (Subtype.ext γ.source)
    · simp only [update_of_ne hj]
  · refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [update_self]
      exact Subtype.ext (Subtype.ext γ.target)
    · simp only [update_of_ne hj]
      exact h j hj

/-- Two tuples none of whose entries agree, except at equal positions, are joined by moving the
entries one after another. -/
theorem joined_of_disjoint {w w' : Tuples P n}
    (h : ∀ i j, i ≠ j → (w.1 i : UnmarkedPoint P) ≠ w'.1 j) : Joined w w' := by
  let mix : ℕ → Fin n → UnmarkedPoint P := fun k j => if (j : ℕ) < k then w'.1 j else w.1 j
  have hinj : ∀ k, Injective (mix k) := by
    intro k a b e
    by_contra hne
    simp only [mix] at e
    split_ifs at e
    · exact hne (w'.2 e)
    · exact h b a (Ne.symm hne) e.symm
    · exact h a b hne e
    · exact hne (w.2 e)
  have key : ∀ k, k ≤ n → Joined w (⟨mix k, hinj k⟩ : Tuples P n) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show (⟨mix 0, hinj 0⟩ : Tuples P n) = w from Subtype.ext (funext fun j => by simp [mix])]
    | succ k ih =>
      intro hk
      refine (ih (Nat.le_of_succ_le hk)).trans
        (joined_of_eq_off (i := (⟨k, hk⟩ : Fin n)) fun j hj => ?_)
      have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e)
      show (if (j : ℕ) < k then _ else _) = if (j : ℕ) < k + 1 then _ else _
      by_cases hjk : (j : ℕ) < k
      · rw [if_pos hjk, if_pos (by omega)]
      · rw [if_neg hjk, if_neg (by omega)]
  have := key n le_rfl
  rwa [show (⟨mix n, hinj n⟩ : Tuples P n) = w' from
    Subtype.ext (funext fun j => by simp [mix, j.2])] at this

/-- There are infinitely many unmarked points. -/
instance instInfiniteUnmarkedPoint : Infinite (UnmarkedPoint P) := by
  have hinf : (closedBall (0 : ℂ) 1 \ punctures P).Infinite :=
    (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((1 / (k + 1) : ℝ) : ℂ))
      (fun a b e => by simpa using e) fun k => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), div_le_one (by positivity)]
        simp).sdiff (P.finite_toSet.image _)
  have := hinf.to_subtype
  exact Infinite.of_injective
    (fun z : ↥(closedBall (0 : ℂ) 1 \ punctures P) =>
      (⟨⟨z.1, z.2.1⟩, z.2.2⟩ : UnmarkedPoint P))
    fun a b e => Subtype.ext (congrArg (fun z : UnmarkedPoint P => (z.1 : ℂ)) e)

/-- The configuration space is path connected. -/
instance instPathConnectedSpace : PathConnectedSpace (Space P n) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin n → UnmarkedPoint P, Injective f :=
    ⟨fun i => Infinite.natEmbedding _ i, (Infinite.natEmbedding _).injective.comp Fin.val_injective⟩
  refine ⟨⟨mk ⟨f, hf⟩⟩, fun a b => ?_⟩
  obtain ⟨w, rfl⟩ := mk_surjective a
  obtain ⟨w', rfl⟩ := mk_surjective b
  have hj : Joined w w' := by
    obtain ⟨S, hS, hcard⟩ : ∃ S : Finset (UnmarkedPoint P),
        ↑S ⊆ (range (w.1 : Fin n → UnmarkedPoint P) ∪ range (w'.1 : Fin n → UnmarkedPoint P))ᶜ ∧
          S.card = n :=
      ((Set.finite_range _).union (Set.finite_range _)).infinite_compl.exists_subset_card_eq n
    let u : Tuples P n :=
      ⟨fun i => (S.equivFinOfCardEq hcard).symm i, Subtype.val_injective.comp (Equiv.injective _)⟩
    have hu : ∀ i, (u.1 i : UnmarkedPoint P) ∉
        range (w.1 : Fin n → UnmarkedPoint P) ∪ range (w'.1 : Fin n → UnmarkedPoint P) :=
      fun i => hS ((S.equivFinOfCardEq hcard).symm i).2
    exact (joined_of_disjoint (w := w) (w' := u) fun i j _ e => hu j (Or.inl ⟨i, e⟩)).trans
      (joined_of_disjoint (w := w') (w' := u) fun i j _ e => hu j (Or.inr ⟨i, e⟩)).symm
  exact ⟨hj.somePath.map continuous_mk⟩

/-- Two continuous self-maps of the cover that commute with the covering transformations, lie
above the same map and agree at one point are equal. -/
theorem lift_unique
    {F F' : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := P) (n := n))}
    (hF : Continuous F) (hF' : Continuous F')
    (hproj : ∀ x, LogCover.proj (F x) = LogCover.proj (F' x))
    (hdeck : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    (hdeck' : ∀ a x, F' (LogCover.deck a x) = LogCover.deck a (F' x))
    {x₀ : LogCover.Total (funs (P := P) (n := n))} (hbase : F x₀ = F' x₀) : F = F' :=
  LogCover.lift_unique continuous_funs funs_ne_zero hF hF' hproj hdeck hdeck' hbase

end Braid.Config

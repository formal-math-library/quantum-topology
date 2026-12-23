/-
The number of branches of a set at a point.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# The branches of a set at a point

A subset `A` of a topological space has at least `n` branches at a point `x` if there are, as near
to `x` as we like, `n` points of `A` other than `x` no two of which lie in one connected part of
`A` minus `x` near `x`.

* `ComplementaryLemmas.CurveBranches.HasBranches` : a set has at least `n` branches at a point.
* `ComplementaryLemmas.CurveBranches.hasBranches_congr` : the branches of a set at a point depend on the
  set near that point only.
* `ComplementaryLemmas.CurveBranches.hasBranches_union_leg` : a set that is joined by an arc which ends at
  the point gains exactly one branch.
* `ComplementaryLemmas.CurveBranches.not_hasBranches_three` : a simple arc does not have three branches at
  an inner point.
-/

open Set Topology Filter

namespace ComplementaryLemmas.CurveBranches

variable {S : Type*} [TopologicalSpace S] {n : ℕ} {A A' O : Set S} {x : S}

/-- The set `A` has at least `n` branches at the point `x`: there is a neighbourhood `W` of `x`
such that every neighbourhood of `x` contains `n` points of `A`, other than `x`, no two of which
lie in a preconnected subset of `A ∩ W` that misses `x`. -/
def HasBranches (n : ℕ) (A : Set S) (x : S) : Prop :=
  ∃ W ∈ 𝓝 x, ∀ W' ∈ 𝓝 x, ∃ p : Fin n → S, (∀ i, p i ∈ (A ∩ W') \ {x}) ∧
    ∀ i j, i ≠ j → ∀ K ⊆ (A ∩ W) \ {x}, IsPreconnected K → p i ∈ K → p j ∉ K

/-- The branches of a set at `x` depend on the set near `x` only. -/
theorem HasBranches.congr (h : HasBranches n A x) {U : Set S} (hU : U ∈ 𝓝 x)
    (hA : ∀ y ∈ U, y ≠ x → (y ∈ A ↔ y ∈ A')) : HasBranches n A' x := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨W ∩ U, inter_mem hW hU, fun W' hW' ↦ ?_⟩
  obtain ⟨p, hp, hK⟩ := h (W' ∩ U) (inter_mem hW' hU)
  refine ⟨p, fun i ↦ ⟨⟨(hA _ (hp i).1.2.2 (hp i).2).1 (hp i).1.1, (hp i).1.2.1⟩, (hp i).2⟩,
    fun i j hij K hKs hKc ↦ hK i j hij K (fun y hy ↦ ?_) hKc⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hKs hy
  exact ⟨⟨(hA _ h3 h4).2 h1, h2⟩, h4⟩

/-- The branches of a set at `x` depend on the set near `x` only. -/
theorem hasBranches_congr {U : Set S} (hU : U ∈ 𝓝 x)
    (hA : ∀ y ∈ U, y ≠ x → (y ∈ A ↔ y ∈ A')) : HasBranches n A x ↔ HasBranches n A' x :=
  ⟨fun h ↦ h.congr hU hA, fun h ↦ h.congr hU fun y hy hyx ↦ (hA y hy hyx).symm⟩

/-- A set with at least `n + 1` branches has at least `n` branches. -/
theorem HasBranches.pred (h : HasBranches (n + 1) A x) : HasBranches n A x := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨W, hW, fun W' hW' ↦ ?_⟩
  obtain ⟨p, hp, hK⟩ := h W' hW'
  exact ⟨fun i ↦ p i.succ, fun i ↦ hp _, fun i j hij ↦
    hK _ _ fun h ↦ hij (Fin.succ_injective _ h)⟩

/-- Every set has at least `0` branches at every point. -/
theorem hasBranches_zero : HasBranches 0 A x :=
  ⟨univ, univ_mem, fun _ _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

/-- A set without points near `x`, other than `x`, has no branch at `x`. -/
theorem not_hasBranches_succ {U : Set S} (hU : U ∈ 𝓝 x) (hA : ∀ y ∈ U, y ∈ A → y = x) :
    ¬ HasBranches (n + 1) A x := by
  rintro ⟨W, -, h⟩
  obtain ⟨p, hp, -⟩ := h U hU
  exact (hp 0).2 (hA _ (hp 0).1.2 (hp 0).1.1)

/-- A leg: near the end `g 0` of an arc `g` which does not come back to its end, the arc lies in a
connected part of itself that is as small as we like and misses the end. -/
theorem exists_isPreconnected_leg [T2Space S] {g : ℝ → S} (hg : ContinuousOn g (Icc 0 1))
    (hgx : g 0 = x) (hne : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≠ x) {W : Set S} (hW : W ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, ∃ K ⊆ (g '' Ioc 0 1 ∩ W), IsPreconnected K ∧ g '' Ioc 0 1 ∩ U ⊆ K := by
  -- a parameter before which the arc stays in `W`
  have h0 : g ⁻¹' W ∈ 𝓝[Icc 0 1] (0 : ℝ) := by
    have := hg 0 (left_mem_Icc.2 zero_le_one)
    exact this (by rwa [hgx])
  obtain ⟨δ, hδ, hδW⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) δ, g t ∈ W := by
    rw [mem_nhdsWithin] at h0
    obtain ⟨V, hV, h0V, hVW⟩ := h0
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 h0V
    refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun t ht ↦ hVW ⟨hεV ?_, ht.1, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    · exact (ht.2.trans_le (min_le_right _ _)).le
  -- the rest of the arc is compact and misses `x`
  have hcomp : IsClosed (g '' Icc δ 1) :=
    (isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Icc_left hδ.1.le))).isClosed
  refine ⟨(g '' Icc δ 1)ᶜ, hcomp.isOpen_compl.mem_nhds ?_, g '' Ioo 0 δ, ?_, ?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact hne t ⟨hδ.1.trans_le ht.1, ht.2⟩ rfl
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_image_of_mem g ⟨ht.1, ht.2.le.trans hδ.2⟩, hδW t ⟨ht.1.le, ht.2⟩⟩
  · exact isPreconnected_Ioo.image g (hg.mono fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hδ.2⟩)
  · rintro _ ⟨⟨t, ht, rfl⟩, h⟩
    refine mem_image_of_mem g ⟨ht.1, ?_⟩
    by_contra hlt
    exact h (mem_image_of_mem g ⟨not_lt.1 hlt, ht.2⟩)

/-- A set gains exactly one branch at `x` when an arc that ends at `x` is joined to it. -/
theorem hasBranches_union_leg [T2Space S] {g : ℝ → S} (hg : ContinuousOn g (Icc 0 1))
    (hgx : g 0 = x) (hne : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≠ x) (hO : IsClosed (insert x O))
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, g t ∉ O) :
    HasBranches (n + 1) (O ∪ g '' Ioc 0 1) x ↔ HasBranches n O x := by
  constructor
  · rintro ⟨W, hW, h⟩
    obtain ⟨U, hU, K₀, hK₀, hK₀c, hUK₀⟩ := exists_isPreconnected_leg hg hgx hne hW
    refine ⟨W, hW, fun W' hW' ↦ ?_⟩
    obtain ⟨p, hp, hK⟩ := h (W' ∩ U) (inter_mem hW' hU)
    -- at most one of the points lies on the leg
    have hone : ∀ i j, p i ∈ g '' Ioc 0 1 → p j ∈ g '' Ioc 0 1 → i = j := by
      intro i j hi hj
      by_contra hij
      refine hK i j hij K₀ (fun y hy ↦ ?_) hK₀c (hUK₀ ⟨hi, (hp i).1.2.2⟩)
        (hUK₀ ⟨hj, (hp j).1.2.2⟩)
      refine ⟨⟨Or.inr (hK₀ hy).1, (hK₀ hy).2⟩, ?_⟩
      obtain ⟨t, ht, rfl⟩ := (hK₀ hy).1
      exact hne t ht
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, i ≠ i₀ → p i ∈ O := by
      by_cases hex : ∃ i₀, p i₀ ∈ g '' Ioc 0 1
      · obtain ⟨i₀, hi₀⟩ := hex
        exact ⟨i₀, fun i hi ↦ (hp i).1.1.resolve_right fun h' ↦ hi (hone i i₀ h' hi₀)⟩
      · exact ⟨0, fun i _ ↦ (hp i).1.1.resolve_right fun h' ↦ hex ⟨i, h'⟩⟩
    refine ⟨fun i ↦ p (i₀.succAbove i), fun i ↦ ?_, fun i j hij K hKs hKc ↦ ?_⟩
    · exact ⟨⟨hi₀ _ (Fin.succAbove_ne _ _), (hp _).1.2.1⟩, (hp _).2⟩
    · exact hK _ _ (fun h' ↦ hij (Fin.succAbove_right_injective h')) K
        (fun y hy ↦ ⟨⟨Or.inl (hKs hy).1.1, (hKs hy).1.2⟩, (hKs hy).2⟩) hKc
  · rintro ⟨W, hW, h⟩
    have hL : IsClosed (g '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hg).isClosed
    -- a connected part away from `x` lies on the leg or in the old set
    have hsep : ∀ K ⊆ ((O ∪ g '' Ioc 0 1) ∩ W) \ {x}, IsPreconnected K →
        K ⊆ insert x O ∨ K ⊆ g '' Icc 0 1 := by
      intro K hK hKc
      refine isPreconnected_iff_subset_of_disjoint_closed.1 hKc _ _ hO hL (fun y hy ↦ ?_) ?_
      · exact (hK hy).1.1.imp (fun h ↦ Or.inr h) fun h ↦ image_mono Ioc_subset_Icc_self h
      · refine eq_empty_of_forall_notMem fun y ⟨hy, h1, t, ht, h2⟩ ↦ ?_
        have hyx : y ≠ x := (hK hy).2
        rcases h1 with h1 | h1
        · exact hyx h1
        · rcases ht.1.eq_or_lt with h0 | h0
          · exact hyx (by rw [← h2, ← h0, hgx])
          · exact hd t ⟨h0, ht.2⟩ (h2 ▸ h1)
    refine ⟨W, hW, fun W' hW' ↦ ?_⟩
    obtain ⟨p, hp, hK⟩ := h W' hW'
    -- a point of the leg in `W'`
    obtain ⟨t, ht, htW⟩ : ∃ t ∈ Ioc (0 : ℝ) 1, g t ∈ W' := by
      have h1 : g ⁻¹' W' ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
        hg 0 (left_mem_Icc.2 zero_le_one) (by rwa [hgx])
      have h2 : g ⁻¹' W' ∈ 𝓝[Ioc 0 1] (0 : ℝ) := nhdsWithin_mono _ Ioc_subset_Icc_self h1
      have h3 : (𝓝[Ioc 0 1] (0 : ℝ)).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT one_pos]
        infer_instance
      obtain ⟨t, h4, h5⟩ := h3.nonempty_of_mem (inter_mem self_mem_nhdsWithin h2)
      exact ⟨t, h4, h5⟩
    refine ⟨Fin.cons (g t) p, fun i ↦ ?_, fun i j hij K hKs hKc ↦ ?_⟩
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact ⟨⟨Or.inr (mem_image_of_mem g ht), htW⟩, hne t ht⟩
      · exact ⟨⟨Or.inl (hp i).1.1, (hp i).1.2⟩, (hp i).2⟩
    · have hleg : ∀ j, g t ∈ K → p j ∉ K := by
        intro j h1 h2
        rcases hsep K hKs hKc with h3 | h3
        · rcases h3 h1 with h4 | h4
          · exact hne t ht h4
          · exact hd t ht h4
        · obtain ⟨s, hs, h4⟩ := h3 h2
          rcases hs.1.eq_or_lt with h0 | h0
          · exact (hp j).2 (by rw [← h4, ← h0, hgx]; rfl)
          · exact hd s ⟨h0, hs.2⟩ (h4 ▸ (hp j).1.1)
      have hold : ∀ i j, i ≠ j → p i ∈ K → p j ∉ K := by
        intro i j hij h1 h2
        rcases hsep K hKs hKc with h3 | h3
        · refine hK i j hij K (fun y hy ↦ ⟨⟨?_, (hKs hy).1.2⟩, (hKs hy).2⟩) hKc h1 h2
          exact (h3 hy).resolve_left (hKs hy).2
        · obtain ⟨s, hs, h4⟩ := h3 h2
          rcases hs.1.eq_or_lt with h0 | h0
          · exact (hp j).2 (by rw [← h4, ← h0, hgx]; rfl)
          · exact hd s ⟨h0, hs.2⟩ (h4 ▸ (hp j).1.1)
      revert hij
      refine Fin.cases (fun hij ↦ ?_) (fun i hij ↦ ?_) i
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun h ↦ hij h.symm
        simpa using hleg j
      · revert hij
        refine Fin.cases (fun _ h1 h2 ↦ ?_) (fun j hij ↦ ?_) j
        · exact hleg i (by simpa using h2) (by simpa using h1)
        · simpa using hold i j fun h ↦ hij (by rw [h])

/-- A simple arc does not have three branches at an inner point. -/
theorem not_hasBranches_three [T2Space S] {g : ℝ → S} (hg : ContinuousOn g (Icc (-1) 1))
    (hinj : InjOn g (Icc (-1) 1)) {U : Set S} (hU : U ∈ 𝓝 (g 0))
    (hA : ∀ y ∈ U, y ≠ g 0 → (y ∈ A ↔ y ∈ g '' Icc (-1) 1)) : ¬ HasBranches 3 A (g 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-1 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hneg : ∀ t ∈ Icc (0 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg1 : ContinuousOn g (Icc 0 1) := hg.mono hpos
  have hg2 : ContinuousOn (fun t ↦ g (-t)) (Icc 0 1) := hg.comp continuous_neg.continuousOn hneg
  have hne1 : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≠ g 0 := fun t ht h ↦
    ht.1.ne' (hinj (hpos t ⟨ht.1.le, ht.2⟩) h0 h)
  have hne2 : ∀ t ∈ Ioc (0 : ℝ) 1, g (-t) ≠ g 0 := fun t ht h ↦
    ht.1.ne' (neg_eq_zero.1 (hinj (hneg t ⟨ht.1.le, ht.2⟩) h0 h))
  intro h
  have h1 : HasBranches (1 + 1 + 1) ((∅ ∪ g '' Ioc 0 1) ∪ (fun t ↦ g (-t)) '' Ioc 0 1) (g 0) := by
    refine h.congr hU fun y hy hy0 ↦ (hA y hy hy0).trans ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      rcases lt_trichotomy t 0 with h2 | rfl | h2
      · exact Or.inr ⟨-t, ⟨by linarith, by linarith [ht.1]⟩, by simp⟩
      · exact absurd rfl hy0
      · exact Or.inl (Or.inr ⟨t, ⟨h2, ht.2⟩, rfl⟩)
    · rintro ((h2 | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact absurd h2 (notMem_empty _)
      · exact ⟨t, hpos t ⟨ht.1.le, ht.2⟩, rfl⟩
      · exact ⟨-t, hneg t ⟨ht.1.le, ht.2⟩, rfl⟩
  have hcl : IsClosed (insert (g 0) (∅ ∪ g '' Ioc 0 1)) := by
    rw [empty_union, ← image_insert_eq, Ioc_insert_left zero_le_one]
    exact (isCompact_Icc.image_of_continuousOn hg1).isClosed
  rw [hasBranches_union_leg hg2 (by simp) hne2 hcl, hasBranches_union_leg hg1 rfl hne1 (by
    rw [insert_empty_eq]; exact isClosed_singleton) fun t _ ↦ notMem_empty _] at h1
  · exact not_hasBranches_succ (n := 0) univ_mem (fun y _ hy ↦ absurd hy (notMem_empty _)) h1
  · rintro t ht (h2 | ⟨u, hu, h2⟩)
    · exact notMem_empty _ h2
    · have := hinj (hpos u ⟨hu.1.le, hu.2⟩) (hneg t ⟨ht.1.le, ht.2⟩) h2
      linarith [hu.1, ht.1]

end ComplementaryLemmas.CurveBranches

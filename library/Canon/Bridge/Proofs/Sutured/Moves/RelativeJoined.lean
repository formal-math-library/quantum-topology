/-
Splitting sets of two heights with one germ at the boundary are joined by moves and bends.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativeBirth
import Canon.Bridge.Proofs.Sutured.Moves.RelativePath

/-!
# Splitting sets relative to the boundary are joined by moves and bends

Two relative heights with one germ at the boundary are joined by a generic path. Between two births
the splitting sets move with compact support, and across a birth there is at most one bend, so any
two splitting sets of the two heights are joined by moves with compact support and bends.

## Main results

* `Sutured.Moves.eqvGen_of_family`: along a family with finitely many births.
* `Sutured.Moves.eqvGen_of_isRelSplittingSet`: for two heights with one germ.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ : M → EuclideanSpace ℝ (Fin 3)} {g : M → ℝ}

/-- Along a family with one germ at the boundary which is relative except at finitely many births
the splitting sets are joined by moves with compact support and bends. -/
theorem eqvGen_of_family (hB : IsBoundaryPair ι v₀ g) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) {O : Set M}
    (hO : IsOpen O) (hbO : (𝓡∂ 3).boundary M ⊆ O) (hFO : ∀ t, EqOn (F t) g O)
    (hlt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, |F t (ι y)| < 1) {T : Finset ℝ}
    (hT : (T : Set ℝ) ⊆ Ioo 0 1)
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsRelFunction ι g (F t))
    (hbirth : ∀ t ∈ T, ∃ z, IsBirthPoint 3 (fun s y => F s (ι y)) t z ∧ ∀ x, x ≠ z →
      IsCriticalPoint (𝓡 3) (F t ∘ ι) x → IsNondegenerateCriticalPoint (𝓡 3) (F t ∘ ι) x)
    {U V : Set P} (hU : IsRelSplittingSet ι v₀ g (F 0) U)
    (hV : IsRelSplittingSet ι v₀ g (F 1) V) :
    Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ Bridge.Stable.IsBend A B) U V := by
  set J : ℝ → ℝ → Prop := fun t t' => ∀ A B, IsRelSplittingSet ι v₀ g (F t) A →
    IsRelSplittingSet ι v₀ g (F t') B →
      Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ Bridge.Stable.IsBend A B) A B
  set S : Set ℝ := Icc 0 1 \ ↑T
  have hS : ∀ t ∈ S, IsRelFunction ι g (F t) := fun t ht => hrel t ht.1 ht.2
  have htrans : ∀ {t t' t''}, t' ∈ S → J t t' → J t' t'' → J t t'' := fun ht' h h' A B hA hB' => by
    obtain ⟨W, hW⟩ := (hS _ ht').exists_isRelSplittingSet hB
    exact (h A W hA hW).trans _ _ _ (h' W B hW hB')
  have hpath : ∀ {s : Set ℝ}, IsPreconnected s → s ⊆ S → ∀ {t t'}, t ∈ s → t' ∈ s → J t t' :=
    fun hs hsS _ _ ht ht' A B hA hB' => .rel _ _ <| .inl <|
      isCompactlyMovable_of_isRelSplittingSet_path hB hF hO hbO hFO hs
        (fun r hr => hS r (hsS hr)) ht ht' hA hB'
  -- near each time the members are joined
  have hloc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ r in 𝓝 0, ∀ t ∈ S, ∀ t' ∈ S,
      |t - x| < r → |t' - x| < r → J t t' := by
    intro x hx
    obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_ball.mem_iff.1
      ((T.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (show x ∈ (↑(T.erase x) : Set ℝ)ᶜ by
        simp))
    refine (eventually_lt_nhds hr).mono fun r' hr' t ht t' ht' h h' => ?_
    have hfree : ∀ y, |y - x| < r → y ∈ T → y = x := fun y hy hyT => by_contra fun hne =>
      hrT (show y ∈ Metric.ball x r from hy) (Finset.mem_erase.2 ⟨hne, hyT⟩)
    by_cases hxT : x ∈ T
    · obtain ⟨z, hz, hnd⟩ := hbirth x hxT
      set r₀ := min r (min x (1 - x))
      have hr₀ : 0 < r₀ := lt_min hr (lt_min (hT hxT).1 (sub_pos.2 (hT hxT).2))
      have hbox : ∀ y, |y - x| < r₀ → y ∈ Icc (0 : ℝ) 1 := fun y hy => by
        simp only [r₀, lt_min_iff, abs_lt] at hy
        exact ⟨by linarith [hy.2.1.1], by linarith [hy.2.2.2]⟩
      have hev : ∀ᶠ y in 𝓝[≠] x, IsRelFunction ι g (F y) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr₀),
          self_mem_nhdsWithin] with y hy hne
        exact hrel y (hbox y hy) fun hyT =>
          hne (hfree y ((Metric.mem_ball.1 hy).trans_le (min_le_left _ _)) hyT)
      obtain ⟨a, ha, b, hb, hra, hrb, A, B, hA, hB', hAB⟩ :=
        exists_eqvGen_of_isBirthPoint hB hF hO hbO hFO (hlt x hx) hev hz hnd hr₀
      have hjab : J a b := fun A' B' hA' hB'' =>
        .trans _ _ _ (.rel _ _ (.inl (hra.isCompactlyMovable hB hA' hA)))
          (.trans _ _ _ hAB (.rel _ _ (.inl (hrb.isCompactlyMovable hB hB' hB''))))
      have ha' : |a - x| < r₀ := abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hb' : |b - x| < r₀ := abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have haS : a ∈ S := ⟨hbox a ha', fun h =>
        ha.2.ne (hfree a (ha'.trans_le (min_le_left _ _)) h)⟩
      have hbS : b ∈ S := ⟨hbox b hb', fun h =>
        hb.1.ne' (hfree b (hb'.trans_le (min_le_left _ _)) h)⟩
      set sl : Set ℝ := Ioo (x - r) x ∩ Icc 0 1
      set sr : Set ℝ := Ioo x (x + r) ∩ Icc 0 1
      have hl : sl ⊆ S := fun y hy => ⟨hy.2, fun h => hy.1.2.ne
        (hfree y (abs_lt.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩) h)⟩
      have hr'' : sr ⊆ S := fun y hy => ⟨hy.2, fun h => hy.1.1.ne'
        (hfree y (abs_lt.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩) h)⟩
      have hlp : IsPreconnected sl := (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected
      have hrp : IsPreconnected sr := (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected
      have hal : a ∈ sl := ⟨⟨by linarith [ha.1, min_le_left r (min x (1 - x))], ha.2⟩, haS.1⟩
      have hbr : b ∈ sr := ⟨⟨hb.1, by linarith [hb.2, min_le_left r (min x (1 - x))]⟩, hbS.1⟩
      rw [abs_lt] at h h'
      have hside : ∀ {y}, y ∈ S → -r' < y - x ∧ y - x < r' → y ∈ sl ∨ y ∈ sr := fun {y} hy hyr =>
        (lt_or_gt_of_ne fun e : y = x => hy.2 (e ▸ hxT)).imp
          (fun hlt => ⟨⟨by linarith [hyr.1], hlt⟩, hy.1⟩)
          fun hgt => ⟨⟨hgt, by linarith [hyr.2]⟩, hy.1⟩
      rcases hside ht h, hside ht' h' with ⟨hy | hy, hy' | hy'⟩
      · exact hpath hlp hl hy hy'
      · exact htrans haS (hpath hlp hl hy hal) (htrans hbS hjab (hpath hrp hr'' hbr hy'))
      · refine fun A B hA hB' => .symm _ _ ?_
        exact htrans haS (hpath hlp hl hy' hal) (htrans hbS hjab (hpath hrp hr'' hbr hy)) B A hB' hA
      · exact hpath hrp hr'' hy hy'
    · refine hpath (s := Metric.ball x r ∩ Icc 0 1)
        (((convex_ball x r).inter (convex_Icc 0 1)).isPreconnected) (fun y hy => ⟨hy.2, fun hyT =>
          hxT (hfree y hy.1 hyT ▸ hyT)⟩) ⟨h.trans hr', ht.1⟩ ⟨h'.trans hr', ht'.1⟩
  have hne : ∀ y ∈ Icc (0 : ℝ) 1, (𝓝[S] y).NeBot := fun y hy => by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_mono ?_ (show
      y ∈ closure (Ioo (0 : ℝ) 1 \ ↑T) from ?_))
    · exact fun z hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    · rw [sdiff_eq]
      exact closure_minimal ((dense_univ.sdiff_finite T.finite_toSet).open_subset_closure_inter
        isOpen_Ioo |>.trans (by rw [compl_eq_univ_sdiff])) isClosed_closure
        (by rwa [closure_Ioo zero_ne_one])
  have key : ∀ᶠ t in 𝓝[S] (0 : ℝ), ∀ᶠ t' in 𝓝[S] (1 : ℝ), J t t' :=
    isPreconnected_Icc.induction₂' (fun x y => ∀ᶠ t in 𝓝[S] x, ∀ᶠ t' in 𝓝[S] y, J t t')
      (fun x hx => by
        obtain ⟨r, hr, hr0⟩ := (((hloc x hx).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
        have hball := Metric.ball_mem_nhds x hr0
        filter_upwards [mem_nhdsWithin_of_mem_nhds hball] with y hy
        have near : ∀ z ∈ Metric.ball x r, ∀ᶠ t in 𝓝[S] z, t ∈ S ∧ |t - x| < r := fun z hz => by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz)] with t h₁ h₂
          exact ⟨h₁, h₂⟩
        exact ⟨(near x (Metric.mem_ball_self hr0)).mono fun t ht =>
            (near y hy).mono fun t' ht' => hr t ht.1 t' ht'.1 ht.2 ht'.2,
          (near y hy).mono fun t ht =>
            (near x (Metric.mem_ball_self hr0)).mono fun t' ht' =>
              hr t ht.1 t' ht'.1 ht.2 ht'.2⟩)
      (fun x y z _ hy _ hxy hyz => hxy.mono fun t ht => by
        have := hne y hy
        obtain ⟨t', ⟨hJ, hJ'⟩, ht'⟩ := ((ht.and hyz).and self_mem_nhdsWithin).exists
        exact hJ'.mono fun t'' h => htrans ht' hJ h)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 zero_le_one, fun h => (hT h).1.ne rfl⟩
  have h1 : (1 : ℝ) ∈ S := ⟨right_mem_Icc.2 zero_le_one, fun h => (hT h).2.ne rfl⟩
  exact (key.self_of_nhdsWithin h0).self_of_nhdsWithin h1 U V hU hV

/-- **Splitting sets of heights with one germ at the boundary are joined by moves and bends.** -/
theorem eqvGen_of_isRelSplittingSet (hB : IsBoundaryPair ι v₀ g) {f₀ f₁ : M → ℝ}
    (h₀ : IsRelFunction ι g f₀) (h₁ : IsRelFunction ι g f₁) {U V : Set P}
    (hU : IsRelSplittingSet ι v₀ g f₀ U) (hV : IsRelSplittingSet ι v₀ g f₁ V) :
    Relation.EqvGen (fun A B => IsCompactlyMovable A B ∨ Bridge.Stable.IsBend A B) U V := by
  obtain ⟨F, hF, rfl, rfl, ⟨O, hO, hbO, hFO⟩, hlt, T, hT, hrel, hbirth⟩ :=
    exists_rel_generic_path hB h₀ h₁
  exact eqvGen_of_family hB hF hO hbO hFO hlt hT hrel hbirth hU hV

end Sutured.Moves

end

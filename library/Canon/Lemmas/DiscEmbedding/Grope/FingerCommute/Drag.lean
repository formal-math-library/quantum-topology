/-
A small chart of a disc dragged along a path to a point near another disc.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.ArcClasses
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Avoid
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Chart
import Canon.Lemmas.SimplyConnectedFour.Position.PathDrag

/-!
# The dragged chart

A small chart `g₀` at one point of the discs is dragged in their complement, off a finite set,
until `(1, 0)` lands on the point `(0, 1)` of a small chart `e₁` at another one.  Its segment from
`r` to `1` continues the radius from `1` to `r` to a path homotopic to the given one.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_draggedChart`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {W T : Set M}

/-- Finitely many discs form a closed set. -/
theorem isClosed_support [T2Space M] [Finite ι] (D : PlumbedDiscs J M ι) : IsClosed D.support :=
  isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      ((D.contMDiffOn i).continuousOn.comp (by fun_prop) fun _ hx =>
        ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D.radius_pos⟩)).isClosed

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [T2Space M] [Finite ι]

/-- **The dragged chart.** -/
theorem exists_draggedChart (hdim : Module.finrank ℝ EM = 4) (hW : IsOpen W)
    (hint : W ⊆ J.interior M) (hS : IsPathConnected (W \ D.support)) (hT : T.Finite)
    {g₀ e₁ : ℂ × ℂ → M} (h₀ : D.IsChartMissing W T g₀)
    (hg₀ : ∀ z, g₀ z ∈ D.support ↔ z.1 = 0) (h₁ : D.IsChartMissing W T e₁)
    (he₁ : ∀ z, e₁ z ∈ D.support ↔ z.2 = 0) (hd : Disjoint (range g₀) (range e₁))
    {a b : ↥(W \ D.support)} (ha : (a : M) = g₀ (1, 0)) (hb : (b : M) = e₁ (0, 1))
    (c : Path a b) :
    ∃ g : ℂ × ℂ → M, D.IsChartMissing W T g ∧ (∀ z, g z ∈ D.support ↔ z.1 = 0) ∧
      (∀ z, z ∈ closedBall (0 : ℂ × ℂ) (1 / 2) ∨ z.1 = 0 → g z = g₀ z) ∧ g (1, 0) = e₁ (0, 1) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ (P : ↥(W \ D.support)) (p : Path a P) (q : Path P b)
        (p' : Path (1 : ℝ) r) (q' : Path r 1), (∀ t, p' t ∈ Icc r 1) → (∀ t, q' t ∈ Icc r 1) →
        (∀ t, (p t : M) = g₀ (p' t, 0)) → (∀ t, (q t : M) = g (q' t, 0)) →
        (p.trans q).Homotopic c := by
  have hg := h₀.isOpenEmbedding
  have he := h₁.isOpenEmbedding
  have hSo : IsOpen (W \ D.support) := hW.sdiff D.isClosed_support
  have haT : (a : M) ∉ T := by rw [ha]; exact (h₀.range_subset (mem_range_self _)).2
  have hbT : (b : M) ∉ T := by rw [hb]; exact (h₁.range_subset (mem_range_self _)).2
  obtain ⟨c₁, hc₁T, hc₁⟩ := exists_homotopic_compl_finite (J := J) (hdim.symm ▸ by norm_num) hSo hS
    (fun x hx => hint hx.1) hT haT hbT c
  -- in the complement of the points, out of the two balls
  set A : Set M := (W \ D.support) \ T
  let c₂ : Path (⟨a, a.2, haT⟩ : A) ⟨b, b.2, hbT⟩ :=
    { toFun := fun t => ⟨c₁ t, (c₁ t).2, hc₁T t⟩
      continuous_toFun := (continuous_subtype_val.comp c₁.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val c₁.source :)
      target' := Subtype.ext (congrArg Subtype.val c₁.target :) }
  have hkeep : ∀ (φ : ℂ × ℂ → M) (π : ℂ × ℂ →ₗ[ℝ] ℂ), D.IsChartMissing W T φ →
      (∀ z, φ z ∈ D.support ↔ π z = 0) →
      ∀ z, ∀ k : ℝ, 0 < k → φ z ∈ A → φ (k • z) ∈ A := fun φ π hφ hπ z k hk hz =>
    ⟨⟨(hφ.range_subset (mem_range_self _)).1, fun h => hz.1.2 ((hπ z).2 (by
      simpa [hk.ne'] using (hπ _).1 h))⟩, (hφ.range_subset (mem_range_self _)).2⟩
  have h00 : ∀ (φ : ℂ × ℂ → M), φ 0 ∈ D.support → φ 0 ∉ A := fun φ h h' => h'.1.2 h
  have hna : (a : M) ∉ g₀ '' ball 0 (3 / 4) := by
    rintro ⟨z, hz, he⟩
    rw [ha] at he
    rw [h₀.injective he, mem_ball_zero_iff] at hz
    norm_num [Prod.norm_def] at hz
  have hnb : (b : M) ∉ e₁ '' ball 0 (3 / 4) := by
    rintro ⟨z, hz, he⟩
    rw [hb] at he
    rw [h₁.injective he, mem_ball_zero_iff] at hz
    norm_num [Prod.norm_def] at hz
  have hna' : (a : M) ∉ e₁ '' ball 0 (3 / 4) := fun h =>
    disjoint_left.1 hd (ha ▸ mem_range_self _) (image_subset_range _ _ h)
  have hnb' : (b : M) ∉ g₀ '' ball 0 (3 / 4) := fun h =>
    disjoint_left.1 hd (image_subset_range _ _ h) (hb ▸ mem_range_self _)
  obtain ⟨c₃, hc₃, hc₃0, -⟩ := exists_homotopic_off_ball hg
    (hkeep g₀ (LinearMap.fst ℝ ℂ ℂ) h₀ hg₀) (h00 _ ((hg₀ 0).2 rfl))
    (a := (⟨a, a.2, haT⟩ : A)) (b := ⟨b, b.2, hbT⟩) hna hnb' c₂
  obtain ⟨c₄, hc₄, hc₄1, hc₄e⟩ := exists_homotopic_off_ball he
    (hkeep e₁ (LinearMap.snd ℝ ℂ ℂ) h₁ he₁) (h00 _ ((he₁ 0).2 rfl))
    (a := (⟨a, a.2, haT⟩ : A)) (b := ⟨b, b.2, hbT⟩) hna' hnb c₃
  have hc₄0 : ∀ t, (c₄ t : M) ∉ g₀ '' ball 0 (3 / 4) := fun t => by
    rcases hc₄e t with e | e
    · rw [e]; exact hc₃0 t
    · exact fun h => disjoint_left.1 hd (image_subset_range _ _ h) e
  -- drag
  set O : Set M := A \ (g₀ '' closedBall 0 (1 / 2) ∪ e₁ '' closedBall 0 (1 / 2))
  have hO : IsOpen O := (hSo.sdiff hT.isClosed).sdiff
    (((isCompact_closedBall _ _).image hg.continuous).union
      ((isCompact_closedBall _ _).image he.continuous)).isClosed
  have hcO : ∀ t, (c₄ t : M) ∈ O := fun t => ⟨(c₄ t).2, fun h => h.elim
    (fun h' => hc₄0 t (image_mono (closedBall_subset_ball (by norm_num)) h'))
    (fun h' => hc₄1 t (image_mono (closedBall_subset_ball (by norm_num)) h'))⟩
  have haO : (a : M) ∈ O := by simpa [c₄.source] using hcO 0
  have hbO : (b : M) ∈ O := by simpa [c₄.target] using hcO 1
  let γ : Path (⟨a, haO⟩ : O) ⟨b, hbO⟩ :=
    { toFun := fun t => ⟨c₄ t, hcO t⟩
      continuous_toFun := (continuous_subtype_val.comp c₄.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val c₄.source :)
      target' := Subtype.ext (congrArg Subtype.val c₄.target :) }
  obtain ⟨Φ, hΦ, hΦb, hΦh⟩ := Manifold.exists_isSupportedIn_track_homotopic (I := J) hO
    (fun x hx => hint hx.1.1.1) γ
  have hOA : O ⊆ A := sdiff_subset
  have hΦA : ∀ t x, x ∈ W \ D.support → Φ t x ∈ W \ D.support := fun t x hx => by
    by_cases h : x ∈ O
    · exact (hOA (hΦ.mem t h)).1
    · rwa [hΦ.eq_of_notMem t h]
  have hΦs : ∀ t x, Φ t x ∈ D.support ↔ x ∈ D.support := fun t x => by
    by_cases h : x ∈ O
    · exact iff_of_false (hOA (hΦ.mem t h)).1.2 (hOA h).1.2
    · rw [hΦ.eq_of_notMem t h]
  have hΦfix : ∀ t, ∀ z ∈ closedBall (0 : ℂ × ℂ) (1 / 2), Φ t (g₀ z) = g₀ z := fun t z hz =>
    hΦ.eq_of_notMem t fun h => h.2 (Or.inl ⟨z, hz, rfl⟩)
  set g : ℂ × ℂ → M := fun z => Φ 1 (g₀ z)
  refine ⟨g, ⟨fun z => IsLocalDiffeomorphAt.comp J M (h₀.isLocalDiffeomorph z)
      ((Φ 1).isLocalDiffeomorph _), (Φ 1).injective.comp h₀.injective, ?_,
      fun j y hy ⟨z, hz⟩ => ?_⟩,
    fun z => (hΦs 1 _).trans (hg₀ z), fun z hz => hz.elim (hΦfix 1 z) fun h0 =>
      hΦ.eq_of_notMem 1 fun h => (hOA h).1.2 ((hg₀ z).2 h0), ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_cases h : g₀ z ∈ O
    · exact ⟨(hOA (hΦ.mem 1 h)).1.1, (hOA (hΦ.mem 1 h)).2⟩
    · show Φ 1 (g₀ z) ∈ W \ T
      rw [hΦ.eq_of_notMem 1 h]
      exact h₀.range_subset (mem_range_self z)
  · have hsup : g₀ z ∈ D.support := (hΦs 1 _).1 (by
      show g z ∈ D.support
      rw [hz]
      exact mem_iUnion.2 ⟨j, y, hy, rfl⟩)
    refine h₀.isSimple j y hy ⟨z, ?_⟩
    rw [← hz]
    exact (hΦ.eq_of_notMem 1 fun h => (hOA h).1.2 hsup).symm
  · show Φ 1 (g₀ (1, 0)) = _
    rw [← ha, ← hb]
    exact hΦb
  intro r hr hr2 P p q p' q' hp' hq' hp hq
  let incl : C(O, ↥(W \ D.support)) := ⟨fun x => ⟨x, (hOA x.2).1⟩, by fun_prop⟩
  let inclA : C(A, ↥(W \ D.support)) := ⟨fun x => ⟨x, x.2.1⟩, by fun_prop⟩
  let track : Path a b :=
    { toFun := fun t => ⟨Φ t a, hΦA t a a.2⟩
      continuous_toFun := (continuous_subtype_val.comp
        (hΦ.track ⟨a, haO⟩).continuous).subtype_mk _
      source' := Subtype.ext (hΦ.2.1 a)
      target' := Subtype.ext hΦb }
  have ht₁ : track.Homotopic c := by
    refine Path.Homotopic.trans ?_ hc₁
    have h1 := hΦh.map incl
    have h2 := (hc₄.trans hc₃).map inclA
    refine (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) h1).trans ?_
    exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) h2
  refine Path.Homotopic.trans ?_ ht₁
  let f : ℝ × ℝ → M := fun z => Φ z.2 (g₀ (z.1, 0))
  have hPg : (P : M) = g₀ (r, 0) := by simpa using hp 1
  have hrb : ((r : ℂ), (0 : ℂ)) ∈ closedBall (0 : ℂ × ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Complex.norm_real, norm_zero, Real.norm_eq_abs,
      abs_of_pos hr, max_eq_left hr.le]
    exact hr2
  refine ((Path.Homotopic.refl p).hcomp
    (⟨(Path.Homotopy.reflTrans q).symm⟩ : q.Homotopic _)).trans ?_
  refine homotopic_of_lift ((convex_Icc r 1).prod (convex_Icc (0 : ℝ) 1)) f
    (Continuous.continuousOn ?_) (fun z hz => ?_)
    ((p'.prod (Path.refl (0 : ℝ))).trans
      (((Path.refl r).prod (Path.segment (0 : ℝ) 1)).trans (q'.prod (Path.refl (1 : ℝ)))))
    ((Path.refl (1 : ℝ)).prod (Path.segment (0 : ℝ) 1)) (fun t => ?_) (fun t => ?_)
    _ track (fun t => ?_) (fun t => ?_)
  · exact hΦ.1.continuous.comp (continuous_snd.prodMk (hg.continuous.comp (by fun_prop)))
  · refine hΦA _ _ ⟨(h₀.range_subset (mem_range_self _)).1, fun h => ?_⟩
    have h0 := (hg₀ _).1 h
    simp only [Complex.ofReal_eq_zero] at h0
    linarith [hz.1.1, h0]
  · have hseg : ∀ s : unitInterval, (Path.segment (0 : ℝ) 1) s ∈ Icc (0 : ℝ) 1 := fun s => by
      simp [AffineMap.lineMap_apply_ring]
    have hr1 : r ∈ Icc r 1 := left_mem_Icc.2 (by linarith)
    simp only [Path.trans_apply]
    split_ifs
    · exact ⟨hp' _, left_mem_Icc.2 zero_le_one⟩
    · exact ⟨hr1, hseg _⟩
    · exact ⟨hq' _, right_mem_Icc.2 zero_le_one⟩
  · exact ⟨right_mem_Icc.2 (by linarith), by simp [AffineMap.lineMap_apply_ring]⟩
  · refine lift_trans (f := f) (fun s => ?_) (fun s => lift_trans (f := f) (fun s => ?_)
      (fun s => ?_) s) t
    · show (p s : M) = Φ 0 (g₀ (p' s, 0))
      rw [hp, hΦ.2.1]
    · show (P : M) = Φ ((Path.segment (0 : ℝ) 1) s) (g₀ (r, 0))
      rw [hΦfix _ _ hrb, hPg]
    · exact hq s
  · show Φ t a = Φ ((Path.segment (0 : ℝ) 1) t) (g₀ ((1 : ℝ), 0))
    simp [ha, AffineMap.lineMap_apply_ring]

end DiscEmbedding.PlumbedDiscs

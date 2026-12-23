/-
Routes in a cap round the boxes.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan
import Canon.Lemmas.DiscEmbedding.Good.PolygonalRoute
import Canon.Lemmas.DiscEmbedding.Good.SquareCircle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Routes in a cap round the boxes

A disc less finitely many disjoint open squares in its interior is path connected: it is the image
of the plane less the centres, retracted onto the disc and pushed radially out of each square.  So
the side of every square is joined to the collar.  For separated boxes this gives the routes in
the caps asked for by a layout of copies.  They are polygonal, so that the slides of holes along
them are surfaces.

## Main results

* `DiscEmbedding.exists_segments_joinedIn_diff_squares`: a polygonal route round finitely many
  squares.
* `DiscEmbedding.PlumbingList.exists_capRoute`: the routes of a plumbing list.
-/

open Set Metric Function

namespace DiscEmbedding

/-- **A route round finitely many squares.**  In the disc of radius `1 - d` the side of one of
finitely many squares of half side `d`, apart and away from the boundary, is joined to the collar
point off all the open squares. -/
theorem exists_isCompact_joinedIn_diff_squares {d : ℝ} (hd : 0 < d) (hd8 : d < 1 / 8) {X : Set ℂ}
    (hfin : X.Finite) (hX : ∀ x ∈ X, ‖x‖ + 2 * d < 1 - d)
    (hsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 2 * d < squareNorm (x - x')) {y : ℂ} (hy : y ∈ X) :
    ∃ S : Set ℂ, IsCompact S ∧
      (∀ x ∈ S, ‖x‖ ≤ 1 - d ∧ ∀ x₀ ∈ X, d ≤ squareNorm (x - x₀)) ∧
      JoinedIn S (y + (d : ℂ)) (collarPoint 0 d) := by
  classical
  have hsq : Continuous squareNorm := by unfold squareNorm; fun_prop
  set S := {x : ℂ | ‖x‖ ≤ 1 - d ∧ ∀ x₀ ∈ X, d ≤ squareNorm (x - x₀)}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : ℂ) (1 - d)).of_isClosed_subset ?_
      fun x hx => mem_closedBall_zero_iff.2 hx.1
    simp only [S, ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_biInter fun x₀ _ =>
      isClosed_le continuous_const (hsq.comp (continuous_id.sub continuous_const)))
  have hr : 0 < 1 - d := by linarith
  set g : ℂ → ℂ := fun w => ((1 - d) / max (1 - d) ‖w‖) • w
  have hg : Continuous g := (continuous_const.div (continuous_const.max continuous_norm)
    fun w => (hr.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hgeq : ∀ w, ‖w‖ ≤ 1 - d → g w = w := fun w hw => by
    simp only [g, max_eq_left hw, div_self hr.ne', one_smul]
  have hgn : ∀ w, ‖g w‖ ≤ 1 - d := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (hr.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hgX : ∀ w ∉ X, g w ∉ X := fun w hw hgw => by
    rcases le_or_gt ‖w‖ (1 - d) with h | h
    · exact hw (hgeq w h ▸ hgw)
    · have : ‖g w‖ = 1 - d := by
        rw [norm_smul, max_eq_right h.le, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (hr.trans h).ne']
      linarith [hX _ hgw]
  set φ : ℂ → ℂ → ℂ := fun x₀ x => (max (d / squareNorm (x - x₀)) 1 - 1) • (x - x₀)
  set f : ℂ → ℂ := fun x => x + ∑ x₀ ∈ hfin.toFinset, φ x₀ x
  have hf : ContinuousOn f Xᶜ := continuousOn_id.add (continuousOn_finsetSum _ fun x₀ hx₀ => by
    have hdiv : ContinuousOn (fun x => d / squareNorm (x - x₀)) Xᶜ :=
      ContinuousOn.div continuousOn_const (hsq.comp (continuous_id.sub continuous_const)).continuousOn
        fun x (hx : x ∈ Xᶜ) => (squareNorm_pos (sub_ne_zero.2 fun h : x = x₀ =>
          (show x ∉ X from hx) (h ▸ hfin.mem_toFinset.1 hx₀))).ne'
    exact ((continuous_max.comp_continuousOn (hdiv.prodMk continuousOn_const)).sub continuousOn_const).smul
      (continuousOn_id.sub continuousOn_const))
  have hzero : ∀ x₀ x, d ≤ squareNorm (x - x₀) → φ x₀ x = 0 := fun x₀ x h => by
    simp only [φ]
    rw [max_eq_right ((div_le_one (hd.trans_le h)).2 h), sub_self, zero_smul]
  have hfix : ∀ x, (∀ x₀ ∈ X, d ≤ squareNorm (x - x₀)) → f x = x := fun x h => by
    simp only [f, Finset.sum_eq_zero fun x₀ hx₀ => hzero x₀ x (h x₀ (hfin.mem_toFinset.1 hx₀)),
      add_zero]
  have hmem : ∀ x ∉ X, ‖x‖ ≤ 1 - d → f x ∈ S := fun x hxX hxn => by
    by_cases h : ∀ x₀ ∈ X, d ≤ squareNorm (x - x₀)
    · rw [hfix x h]
      exact ⟨hxn, h⟩
    push Not at h
    obtain ⟨x₀, hx₀, hlt⟩ := h
    have hpos := squareNorm_pos (sub_ne_zero.2 fun e : x = x₀ => hxX (e ▸ hx₀))
    have hother : ∀ x₁ ∈ X, x₁ ≠ x₀ → d ≤ squareNorm (x - x₁) := fun x₁ hx₁ hne => by
      have h1 := squareNorm_sub_le x₀ x x₁
      rw [squareNorm_sub_comm x₀ x] at h1
      linarith [hsep x₀ hx₀ x₁ hx₁ hne.symm]
    have hfx : f x = x₀ + (d / squareNorm (x - x₀)) • (x - x₀) := by
      simp only [f]
      rw [Finset.sum_eq_single_of_mem x₀ (hfin.mem_toFinset.2 hx₀) fun x₁ hx₁ hne =>
        hzero x₁ x (hother x₁ (hfin.mem_toFinset.1 hx₁) hne)]
      simp only [φ, max_eq_left ((one_le_div hpos).2 hlt.le), sub_smul, one_smul]
      abel
    have hu : squareNorm (f x - x₀) = d := by
      rw [hfx, add_sub_cancel_left, squareNorm_smul (div_pos hd hpos).le,
        div_mul_cancel₀ _ hpos.ne']
    refine ⟨?_, fun x₁ hx₁ => ?_⟩
    · linarith [norm_le_norm_add_norm_sub' (f x) x₀, norm_le_two_mul_squareNorm (f x - x₀),
        hX x₀ hx₀]
    · rcases eq_or_ne x₁ x₀ with rfl | hne
      · exact hu.ge
      · have h1 := squareNorm_sub_le x₀ (f x) x₁
        rw [squareNorm_sub_comm x₀ (f x), hu] at h1
        linarith [hsep x₀ hx₀ x₁ hx₁ hne.symm]
  have hside : ∀ x₀ ∈ X, d ≤ squareNorm (y + (d : ℂ) - x₀) := fun x₀ hx₀ => by
    have hdd : squareNorm (d : ℂ) = d := by simp [squareNorm, abs_of_pos hd, hd.le]
    rcases eq_or_ne x₀ y with rfl | hne
    · rw [add_sub_cancel_left, hdd]
    · have h1 := squareNorm_sub_le y (y + (d : ℂ)) x₀
      rw [squareNorm_sub_comm y (y + (d : ℂ)), add_sub_cancel_left, hdd] at h1
      linarith [hsep y hy x₀ hx₀ hne.symm]
  have hsideN : ‖y + (d : ℂ)‖ ≤ 1 - d := by
    linarith [norm_add_le y (d : ℂ), hX y hy, show ‖(d : ℂ)‖ = d by simp [abs_of_pos hd]]
  have hcol : collarPoint 0 d = ((1 - d : ℝ) : ℂ) := by simp [collarPoint]
  have hcolN : ‖((1 - d : ℝ) : ℂ)‖ = 1 - d := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hcolX : ∀ x₀ ∈ X, d ≤ squareNorm (((1 - d : ℝ) : ℂ) - x₀) := fun x₀ hx₀ => by
    linarith [norm_le_two_mul_squareNorm (((1 - d : ℝ) : ℂ) - x₀), hX x₀ hx₀,
      norm_sub_norm_le (((1 - d : ℝ) : ℂ)) x₀]
  have hout : ∀ x, (∀ x₀ ∈ X, d ≤ squareNorm (x - x₀)) → x ∈ Xᶜ := fun x h hx => by
    have := h x hx
    simp [squareNorm] at this
    linarith
  have hconn : IsPathConnected Xᶜ := hfin.countable.isPathConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; norm_num)
  have hj := ((hconn.image' (f := f ∘ g)
    (hf.comp hg.continuousOn fun w hw => hgX w hw)).joinedIn _
      (mem_image_of_mem _ (hout _ hside)) _ (mem_image_of_mem _ (hout _ hcolX)))
  rw [comp_apply, hgeq _ hsideN, hfix _ hside, comp_apply, hgeq _ hcolN.le, hfix _ hcolX,
    ← hcol] at hj
  exact ⟨S, hS, fun x hx => hx,
    hj.mono (by rintro _ ⟨w, hw, rfl⟩; exact hmem _ (hgX w hw) (hgn w))⟩

/-- **A polygonal route round finitely many squares**, with its ends on the side of one of them
and on the collar. -/
theorem exists_segments_joinedIn_diff_squares {d : ℝ} (hd : 0 < d) (hd8 : d < 1 / 8) {X : Set ℂ}
    (hfin : X.Finite) (hX : ∀ x ∈ X, ‖x‖ + 2 * d < 1 - d)
    (hsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 2 * d < squareNorm (x - x')) {y : ℂ} (hy : y ∈ X) :
    ∃ T : Set (ℂ × ℂ), T.Finite ∧
      (∀ p ∈ T, ∀ x ∈ segment ℝ p.1 p.2, ‖x‖ ≤ 1 - d ∧ ∀ x₀ ∈ X, d ≤ squareNorm (x - x₀)) ∧
      JoinedIn (⋃ p ∈ T, segment ℝ p.1 p.2) (y + (d : ℂ)) (collarPoint 0 d) := by
  obtain ⟨d', ⟨hd8', hX', hsep'⟩, hdd⟩ : ∃ d' : ℝ, (d' < 1 / 8 ∧
      (∀ x ∈ X, ‖x‖ + 2 * d' < 1 - d') ∧
      ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 2 * d' < squareNorm (x - x')) ∧ d < d' := by
    refine ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((gt_mem_nhds hd8).and (Filter.Eventually.and ?_ ?_))).and
        (self_mem_nhdsWithin (s := Ioi d))).exists
    · refine hfin.eventually_all.2 fun x hx => ?_
      exact (show Continuous fun t : ℝ => ‖x‖ + 2 * t from by fun_prop).continuousAt.eventually_lt
        (show Continuous fun t : ℝ => 1 - t from by fun_prop).continuousAt (hX x hx)
    · refine hfin.eventually_all.2 fun x hx => hfin.eventually_all.2 fun x' hx' => ?_
      by_cases h : x = x'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · exact ((show Continuous fun t : ℝ => 2 * t from by fun_prop).continuousAt.eventually_lt
          continuousAt_const (hsep x hx x' hx' h)).mono fun t ht _ => ht
  obtain ⟨S, -, hS, hj⟩ := exists_isCompact_joinedIn_diff_squares (hd.trans hdd) hd8' hfin hX'
    hsep' hy
  set U := {x : ℂ | ‖x‖ < 1 - d ∧ ∀ x₀ ∈ X, d < squareNorm (x - x₀)}
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact (isOpen_lt continuous_norm continuous_const).inter
      (hfin.isOpen_biInter fun x₀ _ => isOpen_lt continuous_const
        (continuous_squareNorm.comp (continuous_id.sub continuous_const)))
  have hSU : S ⊆ U := fun x hx =>
    ⟨by linarith [(hS x hx).1], fun x₀ hx₀ => hdd.trans_le ((hS x hx).2 x₀ hx₀)⟩
  have hjU := hj.mono hSU
  obtain ⟨T, hT, hTU, hTj⟩ := exists_segments_joinedIn hU.connectedComponentIn
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hjU.source_mem)
    ((isPreconnected_range hjU.somePath.continuous).subset_connectedComponentIn
      ⟨0, hjU.somePath.source⟩ (range_subset_iff.2 hjU.somePath_mem) ⟨1, hjU.somePath.target⟩)
  refine ⟨insert (y + (d : ℂ), y + (d' : ℂ)) (insert (collarPoint 0 d', collarPoint 0 d) T),
    (hT.insert _).insert _, ?_, ?_⟩
  · rintro p (rfl | rfl | hp) x hx
    · rw [segment_eq_image'] at hx
      obtain ⟨θ, hθ, rfl⟩ := hx
      set t := d + θ * (d' - d)
      have ht : d ≤ t ∧ t ≤ d' := ⟨le_add_of_nonneg_right (mul_nonneg hθ.1 (by linarith)),
        by nlinarith [hθ.2]⟩
      have he : y + (d : ℂ) + θ • (y + (d' : ℂ) - (y + (d : ℂ))) = y + (t : ℂ) := by
        simp only [t, Complex.real_smul]; push_cast; ring
      have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hst : squareNorm (t : ℂ) = t := by
        simp [squareNorm, abs_of_pos (hd.trans_le ht.1), (hd.trans_le ht.1).le]
      dsimp only
      rw [he]
      refine ⟨by linarith [norm_add_le y (t : ℂ), hX' y hy], fun x₀ hx₀ => ?_⟩
      rcases eq_or_ne x₀ y with rfl | hne
      · rw [add_sub_cancel_left, hst]; exact ht.1
      · have h1 := squareNorm_sub_le y (y + (t : ℂ)) x₀
        rw [squareNorm_sub_comm y (y + (t : ℂ)), add_sub_cancel_left, hst] at h1
        linarith [hsep' y hy x₀ hx₀ hne.symm]
    · rw [segment_eq_image'] at hx
      obtain ⟨θ, hθ, rfl⟩ := hx
      set t := d' + θ * (d - d')
      have ht : d ≤ t ∧ t ≤ d' := ⟨by nlinarith [hθ.2], by nlinarith [hθ.1]⟩
      have he : collarPoint 0 d' + θ • (collarPoint 0 d - collarPoint 0 d') =
          ((1 - t : ℝ) : ℂ) := by
        simp [collarPoint, t, Complex.real_smul]; ring
      have hn : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      dsimp only
      rw [he]
      refine ⟨by linarith, fun x₀ hx₀ => ?_⟩
      linarith [norm_le_two_mul_squareNorm (((1 - t : ℝ) : ℂ) - x₀), hX' x₀ hx₀,
        norm_sub_norm_le (((1 - t : ℝ) : ℂ)) x₀]
    · exact ⟨((connectedComponentIn_subset _ _) (hTU p hp hx)).1.le,
        fun x₀ hx₀ => (((connectedComponentIn_subset _ _) (hTU p hp hx)).2 x₀ hx₀).le⟩
  · simp only [biUnion_insert]
    exact (((joinedIn_segment _ _).mono subset_union_left).trans
      (hTj.mono (subset_union_right.trans subset_union_right))).trans
        ((joinedIn_segment _ _).mono (subset_union_left.trans subset_union_right))

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

/-- **The routes in the caps** of a plumbing list with separated boxes: the fields `capRoute`,
`isCompact_capRoute`, `norm_le`, `avoid_box` and `joined_cap` of `CopyRoutes`.  Each route is a
finite union of segments. -/
theorem PlumbingList.exists_capRoute (P : PlumbingList A)
    (hsep : ∀ e e', P.fromCap e = P.fromCap e' → e ≠ e' →
      2 * A.δ < squareNorm ((P.site e).2.1 - (P.site e').2.1)) :
    ∃ S : Fin P.n → Set ℂ, ∀ e, IsCompact (S e) ∧ (∀ x ∈ S e, ‖x‖ ≤ 1 - A.δ) ∧
      (∀ e', P.fromCap e' = P.toCap e → ∀ x ∈ S e, A.δ ≤ squareNorm (x - (P.site e').2.1)) ∧
      JoinedIn (S e) ((P.site e).2.2.2.1 + (A.δ : ℂ)) (collarPoint 0 A.δ) ∧
      ∃ T : Set (ℂ × ℂ), T.Finite ∧ S e = ⋃ p ∈ T, segment ℝ p.1 p.2 := by
  have key : ∀ e : Fin P.n, ∃ S : Set ℂ, IsCompact S ∧ (∀ x ∈ S, ‖x‖ ≤ 1 - A.δ) ∧
      (∀ e', P.fromCap e' = P.toCap e → ∀ x ∈ S, A.δ ≤ squareNorm (x - (P.site e').2.1)) ∧
      JoinedIn S ((P.site e).2.2.2.1 + (A.δ : ℂ)) (collarPoint 0 A.δ) ∧
      ∃ T : Set (ℂ × ℂ), T.Finite ∧ S = ⋃ p ∈ T, segment ℝ p.1 p.2 := fun e => by
    obtain ⟨T, hT, hmem, hj⟩ := exists_segments_joinedIn_diff_squares A.δ_pos.1 A.δ_pos.2
      (X := (fun e' => (P.site e').2.1) '' {e' | P.fromCap e' = P.toCap e})
      ((toFinite _).image _)
      (by rintro _ ⟨e', -, rfl⟩; exact A.pairs_norm _ _ _ _ _ _ (P.site_mem e'))
      (by
        rintro _ ⟨e₁, h₁, rfl⟩ _ ⟨e₂, h₂, rfl⟩ hne
        exact hsep e₁ e₂ (h₁.trans h₂.symm) fun h => hne (h ▸ rfl))
      (y := (P.site e).2.2.2.1) ⟨P.rev e, by
        show P.fromCap (P.rev e) = P.toCap e
        rw [PlumbingList.fromCap, P.site_rev]
        rfl, by show (P.site (P.rev e)).2.1 = _; rw [P.site_rev]; rfl⟩
    refine ⟨_, isCompact_biUnion_segment hT, fun x hx => ?_, fun e' he' x hx => ?_, hj, T, hT, rfl⟩
    all_goals obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    · exact (hmem p hp x hx).1
    · exact (hmem p hp x hx).2 _ ⟨e', he', rfl⟩
  choose S hS using key
  exact ⟨S, hS⟩

end DiscEmbedding

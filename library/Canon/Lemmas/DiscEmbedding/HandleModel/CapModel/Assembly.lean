/-
The thin models of a cap in a plumbed disc with filled corners.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Balanced
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.BehindFront
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.BodyOnto
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.CapClauses
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Covered
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterThin
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Shears
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding

/-!
# The models of a cap

A disc of balanced self-plumbed discs with its filled corners has thin models of a Whitehead
stage: the planar part and the bodies of the children in the plumbed disc, sheared at the
corners, with the rises to the sockets on the corner circles.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_capRooms`: the thin rooms of a cap.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.hasChildModels_cap`: the models.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)

namespace PlumbedDiscs.CornerPlan

open CapModel StageHandle
open StageEmbedding (stageFibre)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type} {D : PlumbedDiscs J M ι} (P : D.CornerPlan)

/-- The line of a loop is on its disc or its filled corner. -/
theorem loop_line_mem_disc_union_fin {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ D.pairs) (t : ℝ) :
    P.loop pq ((t : ℂ), 0) ∈ D.disc pq.1.1 ∪ P.fin pq := by
  obtain ⟨p, q, hp, hq, s, hs, h1, h2, he⟩ := P.exists_place_of_loop_ray (R := 0) (X₀ := 0)
    (by linarith [P.scale_pos.1]) h t (X := 0) ⟨le_rfl, le_rfl⟩ le_rfl
  rw [ofReal_zero, mul_zero] at he
  rw [← he]
  exact (P.quadrant_mem_of_isShadowed_zero (y := ((p, q), 0)) h
    ⟨by simp, by simp, by simpa using hp, by simpa using hq, s, hs, h1, h2⟩).1

/-- Just inside a collar the disc reads the framed circle. -/
theorem exists_toFun_eq_socketReading {i : ι} {C : ℂ × ℂ → M} (hcol : D.HasCollar i C) :
    ∃ δ > (0 : ℝ), ∀ η σ ν : ℝ, 0 < η → η ≤ δ → σ ∈ Icc 0 (2 * η) → |ν| = 1 → ∀ z ∈ handleEdge,
      D.toFun i ((1 - σ) • z.1, η • stageFibre ν z.2) = socketReading C η σ ν z := by
  obtain ⟨δ, hδ, hcollar⟩ := hcol
  refine ⟨δ / 8, by positivity, fun η σ ν hη hle hσ hν z hz => ?_⟩
  have hz2 := (handle_bound hz.1).2
  set f := η • stageFibre ν z.2
  have hf : ‖f‖ < δ := by
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [f, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hη,
      stageFibre, hν, one_mul]
    nlinarith [Complex.abs_re_le_norm z.2, Complex.abs_im_le_norm z.2]
  have h := hcollar (z.1.arg / (2 * Real.pi)) σ f
    (by rw [abs_of_nonneg hσ.1]; linarith [hσ.2]) hf
  rw [show (2 * Real.pi * (z.1.arg / (2 * Real.pi)) : ℝ) = z.1.arg by
    field_simp [Real.pi_ne_zero]] at h
  have hunit := norm_mul_exp_arg_mul_I z.1
  rw [show ‖z.1‖ = 1 from hz.2, ofReal_one, one_mul] at hunit
  rw [hunit, ← Complex.real_smul] at h
  rw [h]
  simp [socketReading, f]

/-- The circle of the handle is in the outer disc. -/
theorem mem_outerDisc_of_norm_eq_one {N : ℕ} {a : ℂ} (h : ‖a‖ = 1) : a ∈ outerDisc N :=
  ⟨mem_closedBall_zero_iff.2 h.le, fun j hj => by
    obtain ⟨b, hb, he⟩ := hj
    have := norm_parallelDisc_lt j ((mem_ball_zero_iff.1 hb).le.trans (by norm_num))
    rw [he, h] at this
    exact lt_irrefl _ this⟩

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- **The thin rooms of a cap**: below a size the tubes of the corners are apart from one another
and from the tube of the rim. -/
theorem exists_capRooms {i : ι} {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    (hcol : D.HasCollar i C) {w : ℝ}
    (htube : ∀ pq ∈ D.pairs, IsTube J circlePeriods (P.circle w pq)) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ pq ∈ D.pairs, Disjoint (tubeBox (P.circle w pq) κ)
      (tubeBox C κ) ∧ ∀ pq' ∈ D.pairs, pq ≠ pq' →
        Disjoint (tubeBox (P.circle w pq) κ) (tubeBox (P.circle w pq') κ) := by
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ pq ∈ D.pairs, Disjoint (tubeBox (P.circle w pq) κ)
      (tubeBox C κ) ∧ ∀ pq' ∈ D.pairs, pq ≠ pq' →
        Disjoint (tubeBox (P.circle w pq) κ) (tubeBox (P.circle w pq') κ) := by
    refine (Filter.eventually_all_finset D.pairs).2 fun pq h => Filter.Eventually.and ?_
      ((Filter.eventually_all_finset D.pairs).2 fun pq' h' => ?_)
    · obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox (htube pq h) hC fun s t he => by
        have ht : C ((t : ℂ), 0) ∈ D.rim i := hcol.rim_eq.superset ⟨t, rfl⟩
        rw [← he, P.circle_line] at ht
        exact P.loop_line_notMem_rim h s i ht
      filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ
      exact hd.mono (tubeBox_mono _ hκ.2) (tubeBox_mono _ hκ.2)
    · by_cases hne : pq = pq'
      · exact .of_forall fun _ h'' => (h'' hne).elim
      obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox (htube pq h) (htube pq' h') fun s t he => by
        rw [P.circle_line, P.circle_line] at he
        exact hne (P.eq_of_loop_line h h' he).1
      filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ
      exact fun _ => hd.mono (tubeBox_mono _ hκ.2) (tubeBox_mono _ hκ.2)
  obtain ⟨κ₀, hκ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  exact ⟨κ₀, hκ₀, fun κ hκ => hsub hκ⟩

omit [CompleteSpace EM] in
/-- **The models of a cap**: a disc of balanced self-plumbed discs with its filled corners has
thin models of a Whitehead stage, the children read on the circles of the corners. -/
theorem hasChildModels_cap (hD : D.IsBalancedSelf) (i : ι) {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C) (hcol : D.HasCollar i C) {w : ℝ} (hw : 0 < w)
    (htube : ∀ pq ∈ D.pairs, IsTube J circlePeriods (P.circle w pq)) :
    HasChildModels StageKind.whitehead (fun _ _ => True) (fun _ : Unit => C)
      (fun k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i} => P.circle w k.1)
      (D.disc i ∪ ⋃ k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i}, P.fin k.1) := by
  obtain ⟨N, q, hsum⟩ := D.exists_numbering hD i
  choose r₁ hr₁ e₁ he₁ hside houter using fun r => P.exists_outerPart i r (fun j => (q j).1)
    (fun j => (q j).2) (fun j l h => q.injective (Subtype.ext h))
    (fun pq h hi => ⟨q.symm ⟨pq, h, hi⟩, by simp⟩) (hsum r)
  obtain ⟨R₀, hR₀, κ₁, hκ₁, hshears⟩ := P.exists_shears hC hcol hw htube
  have ht := P.scale_pos.1
  -- the radius of the shears
  set R := min (min R₀ (P.scale / 8)) (min (e₁ true / 2) (e₁ false / 2)) with hRdef
  have hR : 0 < R := lt_min (lt_min hR₀ (by linarith))
    (lt_min (by linarith [he₁ true]) (by linarith [he₁ false]))
  have hRt : 8 * R ≤ P.scale := by
    linarith [(min_le_left _ _).trans (min_le_right R₀ (P.scale / 8)) |>.trans_eq' hRdef]
  have hRe : ∀ r, 2 * R ≤ e₁ r := fun r => by
    have := (hRdef ▸ min_le_right _ _ : R ≤ min (e₁ true / 2) (e₁ false / 2))
    cases r
    · linarith [this.trans (min_le_right _ _)]
    · linarith [this.trans (min_le_left _ _)]
  have hrow : P.RowsIn (2 * R) := fun pq h σ hσ y hy =>
    (((hside true pq h).2.2 σ hσ y (hy.trans (hRe true)))).trans (hr₁ true).2.le
  obtain ⟨H, hHloop, -, hHC, hHA⟩ :=
    hshears R ⟨hR, (hRdef ▸ min_le_left _ _ : R ≤ _).trans (min_le_left _ _)⟩
  have hshear : ∀ j, P.IsShearing H R (q j).1 := fun j s h v h1 h2 h3 =>
    hHloop _ (q j).2.1 (q j).2.2 s h h1 v h2 h3
  set A := D.disc i ∪ ⋃ k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i}, P.fin k.1
  have hfix : ∀ y ∈ A, H y = y := fun y hy => hHA y (by
    rcases hy with hy | hy
    · exact Or.inl (mem_iUnion.2 ⟨i, hy⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion₂.2 ⟨k.1, k.2.1, hk⟩))
  have hcore : ∀ j (t : ℝ), P.loop (q j).1 ((t : ℂ), 0) ∈ A := fun j t =>
    (P.loop_line_mem_disc_union_fin (q j).2.1 t).imp (fun h => by rwa [(q j).2.2] at h)
      fun h => mem_iUnion.2 ⟨q j, h⟩
  obtain ⟨κd, hκd, hthinDisc⟩ := D.exists_thinDisc hC hcol
  obtain ⟨κs, hκs, hshadow⟩ := P.exists_shadow_subset_diff_tubeBox hC hcol hR hRt hrow
  obtain ⟨κr, hκr, hrooms⟩ := P.exists_capRooms hC hcol htube
  obtain ⟨ks, hks, hsweep⟩ := P.exists_sweepPart
  obtain ⟨cs, hcs, hsweep⟩ := hsweep R hR hRt hrow
  obtain ⟨cb, hcb, hbehind⟩ := P.exists_shadow_behind
  obtain ⟨cc, hcc, -, hcovered⟩ := P.exists_covered
  obtain ⟨δc, hδc, hcollar⟩ := exists_toFun_eq_socketReading hcol
  have hw4 : 0 < R / (4 * w) := by positivity
  refine ⟨min (min (min κd κs) (min κr κ₁)) (min (R / (4 * w)) 1), by positivity,
    fun κ hκ U hU hAU => ?_⟩
  simp only [mem_Ioc, le_min_iff] at hκ
  obtain ⟨hκ0, ⟨⟨hκd', hκs'⟩, hκr', hκ1'⟩, hκR, hκone⟩ := hκ
  -- the room before the shears
  have hU₀ : IsOpen (H ⁻¹' U) := hU.preimage H.continuous
  have hAU₀ : A ⊆ H ⁻¹' U := fun y hy => by rw [mem_preimage, hfix y hy]; exact hAU hy
  obtain ⟨ηd, hηd, hdisc⟩ := hthinDisc κ ⟨hκ0, hκd'⟩ _ hU₀ fun y hy => hAU₀ (Or.inl hy)
  obtain ⟨ε, hε, hsh⟩ := hshadow _ hU₀ (fun y hy => hAU₀ (Or.inl hy))
    fun pq h hi y hy => hAU₀ (Or.inr (mem_iUnion.2 ⟨⟨pq, h, hi⟩, hy⟩))
  choose δU hδU hinU using fun j => (htube _ (q j).2.1).exists_circle_mem hU fun t => by
    rw [P.circle_line]
    exact hAU (hcore j t)
  obtain ⟨δ, hδ, hδj⟩ : ∃ δ > (0 : ℝ), ∀ j, δ ≤ δU j := by
    rcases isEmpty_or_nonempty (Fin N) with h | h
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min δU
      exact ⟨δU j₀, hδU j₀, hj₀⟩
  have hrad := D.radius_pos
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ > (0 : ℝ), η₀ ≤ ηd ∧ η₀ ≤ δ / 3 ∧ η₀ ≤ κ / 3 ∧
      η₀ ≤ R / (4 * w) ∧ η₀ ≤ δc ∧ η₀ ≤ D.radius / 2 ∧ η₀ ≤ 1 / 4 ∧
      η₀ ≤ (1 - r₁ true) / 4 ∧ η₀ ≤ (1 - r₁ false) / 4 ∧
      η₀ ≤ min (min cs cb) (min cc ε) / w := by
    have h1 := sub_pos.2 (hr₁ true).2
    have h2 := sub_pos.2 (hr₁ false).2
    have h3 := hcs.1
    refine ⟨min (min (min ηd (δ / 3)) (min (κ / 3) (R / (4 * w))))
      (min (min (min δc (D.radius / 2)) (1 / 4)) (min (min ((1 - r₁ true) / 4)
        ((1 - r₁ false) / 4)) (min (min cs cb) (min cc ε) / w))), by positivity, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [min_le_iff, le_refl, true_or, or_true]
  refine ⟨η₀, hη₀, fun η hη σ hσ ν hν => ?_⟩
  obtain ⟨hη0, hηle⟩ := hη
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hη₀le
  -- the sizes
  set r : Bool := decide (ν () = -1) with hrdef
  have hsgn : (if r then (-1 : ℝ) else 1) = ν () := by
    rcases (abs_eq zero_le_one).1 (hν ()) with h | h <;> rw [hrdef, h] <;> norm_num
  have hwη : η * w ≤ min (min cs cb) (min cc ε) := by
    rw [← le_div_iff₀ hw]
    linarith
  simp only [le_min_iff] at hwη
  obtain ⟨⟨hw1, hw2⟩, hw3, hw4'⟩ := hwη
  have hwR : 4 * (w * η) ≤ R := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * w)).1 (hηle.trans g4)
    linarith
  set X₀ := η * w / 8 with hX₀def
  have hX₀ : 0 < X₀ := by positivity
  set e := min (min (e₁ r) (X₀ / 16)) (min (min (R / 6) ε) η) with hedef
  have he : 0 < e := lt_min (lt_min (he₁ r) (by positivity))
    (lt_min (lt_min (by positivity) hε) hη0)
  obtain ⟨⟨he1, he16⟩, ⟨he6, heε⟩, heη⟩ :
      (e ≤ e₁ r ∧ e ≤ X₀ / 16) ∧ (e ≤ R / 6 ∧ e ≤ ε) ∧ e ≤ η := by
    simpa only [le_min_iff] using (le_refl e).trans_eq hedef
  set k := e * ks with hkdef
  have hXc : X₀ ≤ cc := by rw [hX₀def]; linarith
  have hs : P.CapSizes w η X₀ k e R :=
    { rise :=
        { width_pos := hw
          level_le := hηle.trans g7
          plane_pos := hX₀
          side_pos := mul_pos he hks.1
          side_le := by
            have : k ≤ e * 1 := mul_le_mul_of_nonneg_left (hks.2.trans (by norm_num)) he.le
            linarith
          narrow := by rw [hX₀def]; linarith }
      rowsIn := hrow
      radius_le := hRt
      tube_le := hwR
      thin_pos := he
      thin_le := by linarith
      thin_plane := by linarith
      plane_le := by rw [hX₀def]; linarith
      behind := hbehind R e X₀ hRt hrow (by linarith) ⟨hX₀, by rw [hX₀def]; linarith⟩
        (by rw [hX₀def]; linarith) }
  set S := 1 - σ with hSdef
  have hσ1 : σ ≤ 2 * η := hσ.2
  have hS : S ∈ Ioc (r₁ r) 1 := by
    refine ⟨?_, by rw [hSdef]; linarith [hσ.1]⟩
    rw [hSdef]
    cases r <;> linarith [hr₁ true, hr₁ false, (hr₁ true).2, (hr₁ false).2]
  obtain ⟨Ψ, v, -, hOc, hOi, himage, hpt, hrim, hhole⟩ :=
    houter r e ⟨he, he1⟩ η ⟨hη0, by linarith⟩ S hS
  have hvle : ∀ a ∈ outerDisc N, ∀ b : ℂ, ‖b‖ ≤ 1 → ‖v a b‖ ≤ η := fun a ha b hb =>
    ((hpt a ha).2.2 b hb).1.trans (max_le le_rfl (by linarith))
  have hO : P.IsPlanarPart i r q η e R S Ψ v :=
    { continuousOn := hOc
      injOn := hOi
      image := himage
      le_one := hS.2
      zero := fun a ha => (hpt a ha).2.1
      rim_of_norm := fun a ha => (hpt a ha).1
      norm_le := fun a ha b hb => ⟨hvle a ha b hb, by linarith [hvle a ha b hb]⟩
      near := fun a ha b hb pq h hnear => ((hpt a ha).2.2 b hb).2 (by
        obtain ⟨n1, n2, -⟩ := hside r pq h
        rcases hnear with hn | hn
        · linarith [norm_le_norm_add_norm_sub' (Ψ a) pq.1.2]
        · linarith [norm_le_norm_add_norm_sub' (Ψ a) pq.2.2])
      rows := fun a ha b hb pq h _ σ' hσ' τ hτ hΨ => ((hpt a ha).2.2 b hb).2
        (hΨ ▸ (hside r pq h).2.2 σ' hσ' τ (hτ.trans (hRe r)))
      rim := hrim
      hole := hhole }
  choose F hF using fun j => hsweep X₀ ⟨hX₀, by rw [hX₀def]; linarith⟩ e he (by linarith) r
    (q j).1 (q j).2.1
  have hSw : ∀ j, P.IsSweep (q j).1 r X₀ k e R (F j) := fun j => by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hF j
    exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
  obtain ⟨φ, hφ, hφs⟩ := exists_loopTurn continuousOn_socketParam strictMonoOn_socketParam
    socketParam_pi_eq
  have hηκ : 2 * η ≤ κ := by linarith
  have hd : Pairwise fun j l => Disjoint (tubeBox (P.circle w (q j).1) κ)
      (tubeBox (P.circle w (q l).1) κ) := fun j l hjl =>
    (hrooms κ ⟨hκ0, hκr'⟩ _ (q j).2.1).2 _ (q l).2.1 fun h => hjl (q.injective (Subtype.ext h))
  have htube' : ∀ j, IsTube J circlePeriods (P.circle w (q j).1) := fun j => htube _ (q j).2.1
  obtain ⟨Φ, hΦ⟩ := exists_capMap hs hO hshear htube'
    (fun j l hjl => (hd hjl).mono (tubeBox_mono _ hηκ) (tubeBox_mono _ hηκ))
    (φ := fun _ => φ) (fun _ => hφ) hSw
  set n : Fin N → ℤ := fun j => rowSense (D.sign (q j).1) r
  have hn : ∀ j, n j = 1 ∨ n j = -1 := fun j => rowSense_eq _ _
  have hφ' : ∀ j : Fin N, IsDiscTurn ((fun _ => φ) j) := fun _ => hφ
  have hmodel : ∀ u : Unit, handleModel
      (fun c : {c : {pq // pq ∈ D.pairs ∧ pq.1.1 = i} // () = u} =>
        capChild n (fun _ => φ) (q.symm c.1)) = handleModel (capChild n fun _ => φ) := fun u =>
    handleModel_congr (e := fun c : {c // () = u} => q.symm c.1)
      (fun j => ⟨⟨q j, rfl⟩, q.symm_apply_apply j⟩) fun _ => rfl
  -- what the shears leave in the tube of the rim
  have hHnot : ∀ y, y ∉ lowBox C κ σ → H y ∉ lowBox C κ σ := fun y hy h => hy (by
    rwa [H.injective (hHC _ (tubeBox_mono _ hκ1' (lowBox_subset_tubeBox _ _ _ h)))] at h)
  -- the new part is in the room
  have hnew : ∀ z ∈ handleModel (capChild n fun _ => φ), ‖z.1‖ < 1 →
      Φ z ∈ U \ ⋃ _ : Unit, lowBox C κ σ := by
    intro z hz hz1
    rw [iUnion_const]
    rw [handleModel_capChild hn hφ'] at hz
    rcases hz with hz | hz
    · rw [hΦ.planar z hz]
      have hlt : ‖Ψ z.1‖ < S := (hO.norm_place_le hz.1).1.lt_of_ne fun h =>
        hz1.ne (hO.rim_of_norm _ hz.1 h)
      obtain ⟨h1, h2⟩ := (hdisc σ ⟨hσ.1, by linarith⟩).1 (Ψ z.1) (v z.1 z.2) (hSdef ▸ hlt)
        ((hvle _ hz.1 _ (mem_closedBall_zero_iff.1 hz.2)).trans (hηle.trans g1))
      exact ⟨h1, hHnot _ h2⟩
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hz
      rcases hΦ.cases j u hu with ⟨y, hy, he'⟩ | ⟨p, p1, p2, -, he'⟩
      · rw [he']
        obtain ⟨h1, h2⟩ := hsh _ (q j).2.1 (q j).2.2 e heε X₀
          ⟨hX₀.le, by rw [hX₀def]; linarith⟩ y hy
        exact ⟨h1, hHnot _ fun h =>
          h2 (tubeBox_mono _ hκs' (lowBox_subset_tubeBox _ _ _ h))⟩
      · rw [he']
        refine ⟨hinU j p.1 p.2 (by linarith [hδj j]) (by linarith [hδj j]), fun h => ?_⟩
        exact disjoint_left.1 (hrooms κ ⟨hκ0, hκr'⟩ _ (q j).2.1).1
          ⟨p, ⟨p1.trans hηκ, p2.trans hηκ⟩, rfl⟩ (lowBox_subset_tubeBox _ _ _ h)
  -- the edge
  have hedge : ∀ z ∈ handleEdge, Φ z = socketReading C η σ (ν ()) z := fun z hz => by
    rw [hΦ.planar z ⟨mem_outerDisc_of_norm_eq_one hz.2,
      mem_closedBall_zero_iff.2 (handle_bound hz.1).2⟩]
    obtain ⟨e1, e2⟩ := hrim z.1 hz.2
    rw [e1, e2, hsgn, hSdef, hcollar η σ _ hη0 (hηle.trans g5) hσ (hν ()) z hz]
    exact hHC _ (tubeBox_mono _ hκ1' (lowBox_subset_tubeBox _ _ _
      (socketReading_mem_lowBox C hσ (by linarith) (hν ()) hz)))
  let T : StageModels {pq // pq ∈ D.pairs ∧ pq.1.1 = i}
      (fun u : Unit => socketReading ((fun _ : Unit => C) u) η σ (ν u))
      (U \ ⋃ _ : Unit, lowBox C κ σ) :=
    { parent := fun _ => ()
      child := fun c => capChild n (fun _ => φ) (q.symm c)
      back := fun c => capPattern n hφ' (q.symm c)
      map := fun _ => Φ
      isLevelled := fun c => isLevelled_capChild hn hφ' _
      disjoint := fun c d _ h => disjoint_capChild hn hφ' fun h' => h (q.symm.injective h')
      continuousOn := fun u => (hmodel u).symm ▸ hΦ.continuousOn
      injOn := fun u => (hmodel u).symm ▸ hΦ.injOn
      eqOn_edge := fun _ z hz => hedge z hz
      mapsTo := fun u z hz => hnew z (hmodel u ▸ hz.1) hz.2
      disjoint_map := fun u u' h => (h (Subsingleton.elim u u')).elim }
  have hlow : lowPart n (fun _ => φ) Φ ⊆ T.lowImage := by
    rintro _ ⟨z, ⟨hz, h⟩, rfl⟩
    exact mem_iUnion.2 ⟨(), z, ⟨(hmodel ()).symm ▸ hz, h⟩, rfl⟩
  -- behind the front everything is covered
  have hcov : ∀ j, ∀ p p' : ℝ, 0 ≤ p → 0 ≤ p' → ∀ s ∈ Icc (-13 / 64 : ℝ) (51 / 64),
      p ≤ (P.cornerPlaces s X₀).1 → p' ≤ (P.cornerPlaces s X₀).2 →
        H (P.quadrant (q j).1 ((p, p'), 0)) ∈ lowPart n (fun _ => φ) Φ :=
    fun j p p' hp hp' s hs' h1 h2 => hΦ.quadrant_mem_lowPart hφ' hSw j
      (hcovered X₀ ⟨hX₀, hXc⟩ e he (by linarith) (2 * R) (by linarith)
        (by linarith) hrow (q j).1 (q j).2.1 r p p' hp hp' s hs' h1 h2)
  refine ⟨T, fun _ => if r then 1 else -1, fun _ => by cases r <;> simp, trivial,
    fun c => ⟨allows_capPattern hn hφ' _, fun z hz => norm_capChild_fst_lt hn hφ' _ hz⟩,
    fun c z hz => ?_, fun u c => ?_, ?_, fun c t ρ hρ => ?_⟩
  · obtain ⟨j, rfl⟩ := q.surjective c
    show Φ (capChild n (fun _ => φ) (q.symm (q j)) z) = _
    rw [q.symm_apply_apply]
    exact hΦ.eq_socketReading hφs rfl (htube' j) hz
  · obtain ⟨j, rfl⟩ := q.surjective c
    rintro y ⟨⟨z, hz, rfl⟩, p, ⟨p1, p2⟩, hp⟩
    exact ⟨p, ⟨p1, p2, hΦ.re_le_of_eq_circle hφ' hs hO hshear htube' hκone hκR hηκ hd
      (hmodel u ▸ hz.1) p1 p2 hp⟩, hp⟩
  · rintro y ⟨hy, hyl⟩
    rw [iUnion_const] at hyl
    rw [← hfix y hy]
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · exact hlow (hΦ.disc_mem_lowPart hφ' hs hO (by linarith [hS.1, (hr₁ r).1])
        (hSdef ▸ (hdisc σ ⟨hσ.1, by linarith⟩).2 x (mem_closedBall_zero_iff.1 hx) hyl))
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hy
      obtain ⟨j, rfl⟩ := q.surjective c
      obtain ⟨p, p', hp, hp', s, hs', h1, h2, he'⟩ := P.exists_place_of_mem_fin hX₀.le hc
      rw [← he']
      exact hlow (hcov j p p' hp hp' s hs' h1 h2)
  · obtain ⟨j, rfl⟩ := q.surjective c
    exact hlow (hΦ.circle_mem_lowPart hφ' hs hshear htube' hcov j t hρ)

end PlumbedDiscs.CornerPlan

end DiscEmbedding

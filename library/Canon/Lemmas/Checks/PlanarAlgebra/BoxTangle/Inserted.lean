import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Spoked

/-!
# A drawing is put into a box of another drawing

## Main definitions

* `Checks.BoxTangle.insertSlice`: a list of slices is put into the place of a box.

## Main results

* `Checks.BoxTangle.IsUprightBoxDrawing.eventually_insert`: a box of a drawing is replaced by a
  small drawing.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice discs)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {ι κ : Type}

open Classical in
/-- A slice of a list in which the box `h` is replaced by the slices `y`. -/
def insertSlice (h : ι) (y : List (Slice κ)) : Slice ι → List (Slice ({i // i ≠ h} ⊕ κ))
  | .min p => [.min p]
  | .max p => [.max p]
  | .disc p i =>
    if hi : i = h then y.map fun g => (g.map .inr).shift p else [.disc p (.inl ⟨i, hi⟩)]

open Classical in
/-- The boxes of a list of slices that is put into the place of a box. -/
theorem discs_insertSlice (b : ι) (y : List (Slice κ)) (x : List (Slice ι)) :
    discs (x.flatMap (insertSlice b y)) = (discs x).flatMap fun i =>
      if hi : i = b then (discs y).map .inr else [.inl ⟨i, hi⟩] := by
  induction x with
  | nil => rfl
  | cons g x ih =>
    rw [List.flatMap_cons, ShadedPlanar.discs_append, ih, ShadedPlanar.discs_cons,
      List.flatMap_append]
    congr 1
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p i =>
      by_cases hi : i = b
      · simp [insertSlice, dif_pos hi, ShadedPlanar.discs_map_shift, ShadedPlanar.Slice.name?]
      · simp [insertSlice, dif_neg hi, ShadedPlanar.Slice.name?, discs]

/-- Every box occurs in the new list. -/
theorem mem_discs_insertSlice {b : ι} {y : List (Slice κ)} {x : List (Slice ι)}
    (hx : ∀ i, i ∈ discs x) (hy : ∀ i, i ∈ discs y) (i : {i // i ≠ b} ⊕ κ) :
    i ∈ discs (x.flatMap (insertSlice b y)) := by
  rw [discs_insertSlice, List.mem_flatMap]
  rcases i with i | i
  · exact ⟨i, hx i, by simp [i.2]⟩
  · exact ⟨b, hx b, by simp [hy i]⟩

/-- No box occurs twice in the new list. -/
theorem nodup_discs_insertSlice {b : ι} {y : List (Slice κ)} {x : List (Slice ι)}
    (hx : (discs x).Nodup) (hy : (discs y).Nodup) :
    (discs (x.flatMap (insertSlice b y))).Nodup := by
  rw [discs_insertSlice, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, hx.imp fun {i j} hij => ?_⟩
  · split_ifs with h
    · exact hy.map Sum.inr_injective
    · exact List.nodup_singleton _
  · simp only [Function.onFun]
    split_ifs with h h' h'
    · exact absurd (h.trans h'.symm) hij
    · simp
    · simp
    · simpa using Ne.symm hij

/-- The events of a list of slices are put together from those of lists that stand for the single
slices. -/
theorem exists_events_flatMap {α β : Type} {F : α → List β} {P : β → ℂ → Prop} {N : ℂ → Set ℂ}
    {x : List α} {e : List ℂ} {d : ℝ} (he : e.Pairwise fun a b => b.im + 2 * d ≤ a.im)
    (h : List.Forall₂ (fun g z => ∃ E : List ℂ, E.Pairwise (fun a b => b.im < a.im) ∧
      List.Forall₂ P (F g) E ∧ (∀ w ∈ E, |w.im - z.im| < d) ∧ ∀ w ∈ N z, w ∈ E) x e) :
    ∃ E : List ℂ, E.Pairwise (fun a b => b.im < a.im) ∧ List.Forall₂ P (x.flatMap F) E ∧
      (∀ w ∈ E, ∃ z ∈ e, |w.im - z.im| < d) ∧ ∀ z ∈ e, ∀ w ∈ N z, w ∈ E := by
  induction h with
  | nil => exact ⟨[], .nil, .nil, by simp, by simp⟩
  | @cons g z x e hg h ih =>
    obtain ⟨E₁, h1, h2, h3, h4⟩ := hg
    obtain ⟨E₂, h5, h6, h7, h8⟩ := ih he.of_cons
    refine ⟨E₁ ++ E₂, List.pairwise_append.2 ⟨h1, h5, fun a ha b hb => ?_⟩, ?_, fun w hw => ?_,
      fun a ha w hw => List.mem_append.2 ?_⟩
    · obtain ⟨c, hc, hbc⟩ := h7 b hb
      have h9 := List.rel_of_pairwise_cons he hc
      linarith [(abs_lt.1 (h3 a ha)).1, (abs_lt.1 hbc).2]
    · rw [List.flatMap_cons]
      exact List.rel_append h2 h6
    · rcases List.mem_append.1 hw with hw | hw
      · exact ⟨z, List.mem_cons_self, h3 w hw⟩
      · obtain ⟨c, hc, hwc⟩ := h7 w hw
        exact ⟨c, List.mem_cons_of_mem _ hc, hwc⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact .inl (h4 w hw)
      · exact .inr (h8 a ha w hw)

/-- A point that is not the centre lies on a ray from the centre to a marked point exactly when it
lies on the cross, seen from the centre. -/
theorem mem_spokes_iff {m : ℕ} {z : ℂ} (hz : z ≠ centre m) :
    z ∈ spokes m ↔ z - centre m ∈ cross m := by
  rw [cross, mem_ofPred_eq, or_iff_right (sub_ne_zero.2 hz), add_sub_cancel]

namespace IsSpokedDrawing

variable {m : ι → ℕ} {k : ℕ} {x : List (Slice ι)} {v : ι → ℂ} {l : ι → ℝ} {C M : Set ℂ}

/-- The points of a drawing between the lower and the upper edge lie in the box. -/
theorem mem_standardBox (h : IsSpokedDrawing m k x v l C M) {z : ℂ} (hz : z ∈ M)
    (hi : z.im ∈ Icc (0 : ℝ) 1) : z ∈ standardBox k := by
  by_cases hC : z ∈ C
  · exact interior_subset (h.subset hC)
  by_cases hz' : z = centre k
  · rw [hz', ← zero_add (centre k), add_centre_mem_standardBox]
    simp
    positivity
  have h1 := (mem_spokes_iff hz').1 ((h.outside z hC).1 hz)
  rw [← sub_add_cancel z (centre k), add_centre_mem_standardBox]
  have h2 : |(z - centre k).im| ≤ 1 / 2 := abs_le.2 ⟨by
    rw [Complex.sub_im, centre]; linarith [hi.1], by rw [Complex.sub_im, centre]; linarith [hi.2]⟩
  refine ⟨?_, h2⟩
  obtain ⟨-, j, hj, h3⟩ := (mem_cross_iff.1 h1).resolve_left (sub_ne_zero.2 hz')
  have h4 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have h5 : |2 * (j : ℝ) + 1 - k| ≤ k :=
    abs_le.2 ⟨by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by linarith⟩
  rw [h3, abs_mul, abs_abs]
  refine (mul_le_mul h5 h2 (abs_nonneg _) ((abs_nonneg _).trans h5)).trans ?_
  linarith

/-- There are finitely many points on the left of a point in the box. -/
theorem finite_left (h : IsSpokedDrawing m k x v l C M) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    {a : ℝ | (⟨a, y⟩ : ℂ) ∈ M}.Finite := by
  obtain ⟨e, -, he, hreg, -⟩ := h.events
  obtain ⟨r, hr⟩ := (isCompact_convex_standardBox k).1.isBounded.subset_ball 0
  refine (finite_level_of_isolated (S := M ∩ standardBox k) (r := r) (h.isClosed.inter
    (isCompact_convex_standardBox k).1.isClosed) (fun z hz => (Complex.abs_re_le_norm z).trans_lt
    (mem_ball_zero_iff.1 (hr hz.2))) (fun z hz => ?_) y).subset fun a ha =>
    ⟨ha, h.mem_standardBox ha hy⟩
  refine Eventually.mono (p := fun a => (⟨a, z.im⟩ : ℂ) ∈ M → a = z.re) ?_ fun a ha hS => ha hS.1
  rcases hreg z hz.1 with hze | hzr
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hze
    exact (he.get (he.length_eq ▸ hj) hj).isolated
  · exact hzr.isolated hz.1

end IsSpokedDrawing

/-- **A box of a drawing is replaced by a small drawing** whose strings lie on the rays to the
marked points near the edges of the box. -/
theorem IsUprightBoxDrawing.eventually_insert {m : ι → ℕ} {n : κ → ℕ} {k : ℕ} {x : List (Slice ι)}
    {y : List (Slice κ)} {v : ι → ℂ} {l : ι → ℝ} {u : κ → ℂ} {a : κ → ℝ} {S C M : Set ℂ}
    (h : IsUprightBoxDrawing m k x v l S) (hx : ∀ i, i ∈ discs x) {b : ι}
    (hM : IsSpokedDrawing n (m b) y u a C M) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S' : Set ℂ,
      IsUprightBoxDrawing (Sum.elim (fun i : {i // i ≠ b} => m i) n) k (x.flatMap (insertSlice b y))
        (Sum.elim (fun i => v i) fun i => v b + ε * (u i - centre (m b)))
        (Sum.elim (fun i => l i) fun i => ε * a i) S' ∧
      (∀ z ∈ standardBox (m b), v b + ε * (z - centre (m b)) ∈ S' ↔ z ∈ M) ∧
      ∀ w, (∀ z ∈ interior (standardBox (m b)), w ≠ v b + ε * (z - centre (m b))) →
        (w ∈ S' ↔ w ∈ S) := by
  have : Finite ι := .of_finite_univ ((discs x).finite_toSet.subset fun i _ => hx i)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (m b : ℝ) + 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = l b * (m b + 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ by positivity
  have hR0 : 0 < R := by
    rw [hR, ← hq]
    exact mul_pos (h.pos b) hq0
  have hmem := h.mem_iff b
  have hsub := h.subset b
  rw [← hR] at hmem hsub
  obtain ⟨δ, hδ, hS⟩ := h.isDrawing
  rw [← hc, isUprightDrawing_image_sub_iff] at hS
  obtain ⟨hSc, hSr, hSv, he'⟩ := hS
  have hS : IsUprightDrawing m v δ (1 - δ) (2 * c) {a | a - c ∈ places k} x
      {a | a - c ∈ places k} S :=
    ⟨hSc, fun z hz => by
      have := abs_lt.1 (hSr z hz)
      exact abs_lt.2 ⟨by linarith, by linarith⟩, fun z hz => hSv z (.inl hz),
      fun z hz => hSv z (.inr hz), he'⟩
  obtain ⟨e, he, hxe, hreg, hve⟩ := hS.exists_events hx
  have hR' : ∀ i, 0 < l i * (m i + 2) := fun i => mul_pos (h.pos i) (by positivity)
  have hqt : Tendsto (fun ε : ℝ => ε * q) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul q)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun ε hε => mul_pos hε hq0⟩
  filter_upwards [hqt.eventually ((hS.eventually_separated he hreg hve hR' h.mem_iff).and
    (nhdsWithin_le_nhds (gt_mem_nhds hR0))), self_mem_nhdsWithin] with ε ⟨⟨hsep, hleft⟩, hεR⟩ hε0
  replace hleft := hleft b
  have hε0 : 0 < ε := hε0
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ε * q := ⟨_, rfl⟩
  rw [← hd] at hsep hleft hεR
  rw [← hR] at hleft
  have hd0 : 0 < d := hd ▸ mul_pos hε0 hq0
  -- the small drawing in the unit disc
  obtain ⟨B, hB⟩ : ∃ B : ℂ → ℂ, B = fun z => -((q⁻¹ : ℝ) * centre (m b)) + (q⁻¹ : ℝ) * z := ⟨_, rfl⟩
  have hq1 : 0 < q⁻¹ := inv_pos.2 hq0
  have hBz : ∀ z, B z = (q⁻¹ : ℝ) * (z - centre (m b)) := fun z => by
    rw [hB]
    ring
  have hBM : ∀ z, B z ∈ B '' M ↔ z ∈ M := fun z => by
    rw [hB]
    exact affine_mem_image hq1 _
  have hBs : ∀ u, ∃ z, B z = u := fun u => ⟨centre (m b) + q * u, by
    rw [hBz, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hq0.ne',
      Complex.ofReal_one, one_mul]⟩
  have hBn : ∀ z ∈ standardBox (m b), ‖B z‖ ≤ 1 / 2 := fun z hz => by
    rw [hBz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq1.le, inv_mul_le_iff₀ hq0, hq]
    linarith [norm_sub_centre_le hz]
  have hA : ∀ z, v b + ε * (z - centre (m b)) = v b + d * B z := fun z => by
    rw [hBz, ← mul_assoc, ← Complex.ofReal_mul, hd, mul_inv_cancel_right₀ hq0.ne']
  have hout : ∀ z, z ∉ interior (standardBox (m b)) → (z ∈ M ↔ B z ∈ cross (m b)) := fun z hz => by
    rw [hM.outside z fun h => hz (hM.subset h), mem_spokes_iff, hBz, mul_mem_cross_iff hq1]
    rintro rfl
    refine hz ?_
    rw [← zero_add (centre (m b)), add_centre_mem_interior]
    simp
    positivity
  obtain ⟨S', hS'⟩ := exists_isReplaced (ι := Unit) (v := fun _ => v b) (R := fun _ => R)
    (M := fun _ => B '' M) (S := S) hd0 (fun _ => hεR) Subsingleton.pairwise fun _ u hu hu1 => by
      obtain ⟨z, rfl⟩ := hBs u
      rw [hmem _ ((add_mul_mem_closedBall_iff hd0).2 hu), add_sub_cancel_left,
        mul_mem_cross_iff hd0, hBM, hout z fun h => by linarith [hBn z (interior_subset h)]]
  have hin : ∀ z ∈ standardBox (m b), v b + d * B z ∈ S' ↔ z ∈ M := fun z hz => by
    rw [hS'.inside () (B z) (by nlinarith [hBn z hz]), hBM]
  refine ⟨S', ?_, fun z hz => by rw [hA, hin z hz], fun w hw => ?_⟩
  · have hAb : ∀ z w r, v b + ε * (z - centre (m b)) ∈
        closedBall (v b + ε * (w - centre (m b))) (ε * r) ↔ z ∈ closedBall w r := fun z w r => by
      rw [mem_closedBall_iff_norm, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, mul_le_mul_iff_right₀ hε0,
        mem_closedBall_iff_norm]
    have hAs : ∀ w, ∃ z, v b + ε * (z - centre (m b)) = w := fun w => by
      obtain ⟨u, rfl⟩ := hS'.exists_eq () w
      obtain ⟨z, rfl⟩ := hBs u
      exact ⟨z, hA z⟩
    have hCR : ∀ z ∈ C, v b + ε * (z - centre (m b)) ∈ closedBall (v b) R := fun z hz => by
      rw [hA, add_mul_mem_closedBall_iff hd0]
      nlinarith [hBn z (interior_subset (hM.subset hz))]
    have hoff : ∀ i ≠ b, ∀ w ∈ closedBall (v i) (l i * (m i + 2)), w ∉ closedBall (v b) R :=
      fun i hi w hw hwb => disjoint_left.1 (h.disjoint hi) hw (hR ▸ hwb)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨δ', hδ', hδδ', hball⟩ : ∃ δ' ∈ Ioo (0 : ℝ) (1 / 2), δ' ≤ δ ∧
          ∀ z ∈ closedBall (v b) R, δ' < z.im ∧ z.im < 1 - δ' := by
        have h1 : ∀ a : ℝ, |a| = R → 0 < (v b).im + a ∧ (v b).im + a < 1 := fun a ha => by
          simpa using (mem_interior_standardBox.1 (hsub (show v b + a * Complex.I ∈ _ by
            simp [ha]))).2
        have h2 := h1 R (abs_of_pos hR0)
        have h3 := h1 (-R) ((abs_neg R).trans (abs_of_pos hR0))
        obtain ⟨δ', h4, h5⟩ := exists_between (show 0 < min δ (min ((v b).im + -R)
          (1 - ((v b).im + R))) from lt_min hδ.1 (lt_min h3.1 (by linarith)))
        rw [lt_min_iff, lt_min_iff] at h5
        refine ⟨δ', ⟨h4, h5.1.trans hδ.2⟩, h5.1.le, fun z hz => ?_⟩
        have h6 := abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hz))
        rw [Complex.sub_im] at h6
        exact ⟨by linarith, by linarith⟩
      refine ⟨δ', hδ', ?_⟩
      rw [← hc]
      refine isUprightDrawing_image_sub_iff.2 ⟨hS'.isClosed hSc fun _ => ?_, fun z hz => ?_,
        fun z hz => ?_, ?_⟩
      · have h1 : B = PlaneDiffeo.affineHomeomorph (centre (m b)) 0 q⁻¹ hq1.ne' := by
          funext z
          rw [hBz, PlaneDiffeo.affineHomeomorph_apply, zero_add, Complex.real_smul]
        rw [h1]
        exact (Homeomorph.isClosed_image _).2 hM.isClosed
      · by_cases h1 : z ∈ ball (v b) d
        · have h2 := (mem_interior_standardBox.1 (hsub (ball_subset_closedBall (ball_subset_ball
            hεR.le h1)))).1
          exact abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
        · exact hSr z ((hS'.outside z fun _ => h1).1 hz)
      · rw [hS'.outside z fun _ h1 => ?_, hSv z (hz.imp (·.trans hδδ') fun h => by linarith)]
        have h2 := hball z (ball_subset_closedBall (ball_subset_ball hεR.le h1))
        rcases hz with hz | hz <;> linarith [h2.1, h2.2]
      · obtain ⟨N, hN⟩ : ∃ N : ℂ → Set ℂ,
            ∀ z w, w ∈ N z ↔ w ∈ S' ∧ ¬IsRegularAt S' w ∧ w ∈ closedBall z d :=
          ⟨fun z => {w | _}, fun _ _ => Iff.rfl⟩
        -- the events of the other slices do not change
        have hne : ∀ z ∈ e, z ≠ v b → ∀ w : ℂ, |w.im - z.im| ≤ d → w ∉ closedBall (v b) d := by
          intro z hz hzv w hw hi
          have h1 := (Complex.abs_im_le_norm (w - v b)).trans (mem_closedBall_iff_norm.1 hi)
          rw [Complex.sub_im] at h1
          rw [abs_sub_comm] at hw
          linarith [hsep z hz (v b) (hve b) hzv, abs_sub_le z.im w.im (v b).im]
        have hplain : ∀ (g : Slice ({i // i ≠ b} ⊕ κ)) z,
            IsUprightEvent (Sum.elim (fun i : {i // i ≠ b} => m i) n)
              (Sum.elim (fun i => v i) fun i => v b + ε * (u i - centre (m b))) S g z → z ∈ e →
            z ≠ v b → ∃ E : List ℂ, E.Pairwise (fun a b => b.im < a.im) ∧
              List.Forall₂ (IsUprightEvent (Sum.elim (fun i : {i // i ≠ b} => m i) n)
                (Sum.elim (fun i => v i) fun i => v b + ε * (u i - centre (m b))) S') [g] E ∧
              (∀ w ∈ E, |w.im - z.im| < d) ∧ ∀ w ∈ N z, w ∈ E := by
          intro g z hg hz hzv
          refine ⟨[z], List.pairwise_singleton _ _, .cons (hg.congr ?_ fun _ _ => rfl) .nil,
            fun w hw => ?_, fun w hw => ?_⟩
          · have h1 : |z.im - z.im| < d := by rwa [sub_self, abs_zero]
            filter_upwards [(continuous_id.sub
              continuous_const).abs.continuousAt.eventually_lt_const h1] with y hy w hw
            exact hS'.outside w fun _ h2 => hne z hz hzv w (hw ▸ le_of_lt hy)
              (ball_subset_closedBall h2)
          · rwa [List.mem_singleton.1 hw, sub_self, abs_zero]
          · obtain ⟨hw, hwr, hwz⟩ := (hN z w).1 hw
            have h2 : |w.im - z.im| ≤ d := by
              rw [← Complex.sub_im]
              exact (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hwz)
            have h3 := hS'.eventually_outside fun _ => hne z hz hzv w h2
            have h4 := (hreg w (h3.self_of_nhds.1 hw)).resolve_right fun h4 => hwr (h4.congr h3)
            by_contra h5
            linarith [hsep w h4 z hz fun h6 => h5 (List.mem_singleton.2 h6)]
        -- the events of the small drawing
        have hhole : ∃ E : List ℂ, E.Pairwise (fun a b => b.im < a.im) ∧
            List.Forall₂ (IsUprightEvent (Sum.elim (fun i : {i // i ≠ b} => m i) n)
              (Sum.elim (fun i => v i) fun i => v b + ε * (u i - centre (m b))) S')
              (y.map fun g => (g.map .inr).shift (leftCount S (v b))) E ∧
            (∀ w ∈ E, |w.im - (v b).im| < d) ∧ ∀ w ∈ N (v b), w ∈ E := by
          obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hM.events
          have hAim : ∀ z : ℂ, (v b + ε * (z - centre (m b))).im = (v b).im + ε * (z.im - 1 / 2) :=
            fun z => by simp [centre]
          have hA' : ∀ w, v b + ε * (w - centre (m b)) = v b - ε * centre (m b) + ε * w :=
            fun w => by ring
          have hnear : ∀ z, d * ‖B z‖ < R → ∀ᶠ w in 𝓝 (v b + ε * (z - centre (m b))),
              w ∈ S' ↔ w ∈ (fun z : ℂ => v b - ε * centre (m b) + ε * z) '' M := fun z hz => by
            rw [hA]
            refine (hS'.eventually_inside (i := ()) hz).mono fun w hw => hw.trans ?_
            rw [image_image]
            simp only [← hA, hA']
          refine ⟨f.map fun z => v b + ε * (z - centre (m b)), List.pairwise_map.2 (hf1.imp
            fun hab => ?_), List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
            (List.forall₂_iff_get.2 ⟨hf2.length_eq, fun i hi hi' => ?_⟩)), fun w hw => ?_,
            fun w hw => ?_⟩
          · rw [hAim, hAim]
            gcongr
          · have hg := hf2.get hi hi'
            have hgC := hf4 _ (List.get_mem f ⟨i, hi'⟩)
            generalize y.get ⟨i, hi⟩ = g at hg
            generalize f.get ⟨i, hi'⟩ = z at hg hgC
            have hz := hBn z (interior_subset (hM.subset hgC))
            have hzi := (mem_interior_standardBox.1 (hM.subset hgC)).2
            have hlevel : ∀ w, (B w).im = (B z).im → w.im = z.im := fun w hw => by
              rw [hBz, hBz, Complex.im_ofReal_mul, Complex.im_ofReal_mul, mul_right_inj' hq1.ne',
                Complex.sub_im, Complex.sub_im, sub_left_inj] at hw
              exact hw
            have h1 : leftCount S' (v b - ε * centre (m b) + ε * z) =
                leftCount S (v b) + g.pos := by
              rw [← hA', hA, hS'.leftCount_eq (i := ()) (fun j hj => absurd rfl hj)
                ((Complex.abs_im_le_norm _).trans_lt (hz.trans_lt (by norm_num))) ?_ ?_
                (hS.finite_level _), hleft _ ((add_mul_mem_ball_iff hd0).2 (by linarith)), hB,
                leftCount_affine hq1, hg.2.1]
              · rintro _ ⟨w, hw, rfl⟩ hwi -
                refine (hBn w (hM.mem_standardBox hw ?_)).trans_lt (by norm_num)
                rw [hlevel w hwi]
                exact ⟨hzi.1.le, hzi.2.le⟩
              · refine ((hM.finite_left ⟨hzi.1.le, hzi.2.le⟩).image fun a => B ⟨a, z.im⟩).subset ?_
                rintro _ ⟨⟨w, hw, rfl⟩, hwi, -⟩
                have h1 : (⟨w.re, z.im⟩ : ℂ) = w := Complex.ext rfl (hlevel w hwi).symm
                exact ⟨w.re, (congrArg (· ∈ M) h1).mpr hw, congrArg B h1⟩
            have h2 := hg.affine (g' := g.shift (leftCount S (v b))) hε0 (v b - ε * centre (m b))
              (hA' z ▸ hnear z (by nlinarith)) (by rw [h1]; cases g <;> rfl) fun i _ => hA' (u i)
            rw [hA']
            cases g <;> exact h2
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
            have h1 := (Complex.abs_im_le_norm _).trans
              (hBn z (interior_subset (hM.subset (hf4 z hz))))
            rw [hA, Complex.add_im, Complex.im_ofReal_mul, add_sub_cancel_left, abs_mul,
              abs_of_pos hd0]
            nlinarith
          · obtain ⟨hw, hwr, hwd⟩ := (hN _ w).1 hw
            obtain ⟨z, rfl⟩ := hAs w
            rw [hA, add_mul_mem_closedBall_iff hd0] at hwd
            have h1 : d * ‖B z‖ < R := hwd.trans_lt hεR
            rw [hA, hS'.inside () _ h1.le, hBM] at hw
            refine List.mem_map_of_mem ((hf3 z hw).resolve_right fun h2 => hwr ?_)
            have h3 := h2.affine hε0 (v b - ε * centre (m b))
            rw [← hA'] at h3
            exact h3.congr (hnear z h1)
        obtain ⟨E, hE1, hE2, -, hE3⟩ := exists_events_flatMap (F := insertSlice b y) (N := N)
          (d := d) (he.imp_of_mem fun {a c} ha hc hac => by
            have h1 := hsep a ha c hc fun h1 => hac.ne (congrArg Complex.im h1.symm)
            rw [abs_of_pos (sub_pos.2 hac)] at h1
            linarith) (hxe.imp fun g z ⟨hg, hz, hzv⟩ => by
            cases g with
            | min p => exact hplain (.min p) z hg hz fun h => by cases hzv b h.symm
            | max p => exact hplain (.max p) z hg hz fun h => by cases hzv b h.symm
            | disc p i =>
              by_cases hi : i = b
              · subst hi
                obtain ⟨-, rfl, rfl, -⟩ := hg
                simpa only [insertSlice, dif_pos] using hhole
              · simpa only [insertSlice, dif_neg hi] using hplain (.disc p (.inl ⟨i, hi⟩)) z hg hz
                  fun h => hi (Option.some.inj (hzv b h.symm)))
        refine ⟨E, hE1, hE2, fun w hw => or_iff_not_imp_right.2 fun hwr => ?_⟩
        by_cases hb : w ∈ closedBall (v b) d
        · exact hE3 (v b) (hve b) w ((hN _ _).2 ⟨hw, hwr, hb⟩)
        · have h1 := hS'.eventually_outside fun _ => hb
          exact hE3 w ((hreg w (h1.self_of_nhds.1 hw)).resolve_right fun h2 => hwr (h2.congr h1)) w
            ((hN _ _).2 ⟨hw, hwr, mem_closedBall_self hd0.le⟩)
    · rintro (i | i)
      · exact h.pos i
      · exact mul_pos hε0 (hM.pos i)
    · rintro (i | i)
      · exact h.subset i
      · intro w hw
        obtain ⟨z, rfl⟩ := hAs w
        simp only [Sum.elim_inr, mul_assoc, hAb] at hw
        exact hsub (hCR z (hM.ball_subset i hw))
    · have h1 : ∀ j, closedBall (v b + ε * (u j - centre (m b))) (ε * a j * (n j + 2)) ⊆
          closedBall (v b) R := fun j w hw => by
        obtain ⟨z, rfl⟩ := hAs w
        rw [mul_assoc, hAb] at hw
        exact hCR z (hM.ball_subset j hw)
      rintro (i | i) (j | j) hij
      · exact h.disjoint fun h => hij (congrArg Sum.inl (Subtype.ext h))
      · exact disjoint_left.2 fun w hw hw' => hoff i i.2 w hw (h1 j hw')
      · exact disjoint_left.2 fun w hw hw' => hoff j j.2 w hw' (h1 i hw)
      · refine disjoint_left.2 fun w hw hw' => ?_
        obtain ⟨z, rfl⟩ := hAs w
        simp only [Sum.elim_inr, mul_assoc, hAb] at hw hw'
        exact disjoint_left.1 (hM.disjoint fun h => hij (congrArg Sum.inr h)) hw hw'
    · rintro (i | i) w hw
      · simp only [Sum.elim_inl] at hw ⊢
        rw [hS'.outside w fun _ hwb => hoff i i.2 w hw (ball_subset_closedBall (ball_subset_ball
          hεR.le hwb)), h.mem_iff i w hw]
      · obtain ⟨z, rfl⟩ := hAs w
        simp only [Sum.elim_inr, mul_assoc, hAb] at hw ⊢
        rw [hA, hin z (interior_subset (hM.subset (hM.ball_subset i hw))), hM.mem_iff i z hw, ← hA,
          add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, mul_mem_cross_iff hε0]
  · by_cases hwd : w ∈ ball (v b) d
    · obtain ⟨u, rfl⟩ := hS'.exists_eq () w
      obtain ⟨z, rfl⟩ := hBs u
      have h1 := ((add_mul_mem_closedBall_iff hd0).1 (ball_subset_closedBall hwd)).trans hεR.le
      rw [hS'.inside () _ h1, hBM, hout z fun h => hw z h (hA z).symm,
        hmem _ ((add_mul_mem_closedBall_iff hd0).2 h1), add_sub_cancel_left, mul_mem_cross_iff hd0]
    · exact hS'.outside w fun _ => hwd

end Checks.BoxTangle

end

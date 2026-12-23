/-
Unnested spines of the same combinatorics differ by a diffeomorphism of the plane.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.CorePlaces
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Glue
import Canon.Lemmas.Manifold.MovePoints

/-!
# Comparison of planar spines

The coordinates of two spines with the same ends, loops and slots give one embedding of a
neighbourhood of the rigid part of the first.  It extends over the holes by the theorem on
embeddings near loops, then, as the filled tree is squeezable, to the plane; a last motion inside
the holes carries the points of the first spine to those of the second.

## Main results

* `Standardisation.PlanarSpine.exists_diffeomorph_of_isUnnested`.
-/

noncomputable section

open Set Filter Complex Metric
open scoped Topology ContDiff Manifold

namespace Standardisation

/-- Two embeddings of an open set differ by an embedding of the image of the first. -/
theorem exists_transition {O : Set ℂ} (hO : IsOpen O) {f₀ f : ℂ → ℂ} (h₀ : ContDiffOn ℝ ∞ f₀ O)
    (hi₀ : InjOn f₀ O) (hd₀ : ∀ z ∈ O, 0 < (fderiv ℝ f₀ z).det) (hf : ContDiffOn ℝ ∞ f O)
    (hd : ∀ z ∈ O, 0 < (fderiv ℝ f z).det) :
    ∃ T : ℂ → ℂ, IsOpen (f₀ '' O) ∧ ContDiffOn ℝ ∞ T (f₀ '' O) ∧ (∀ z ∈ O, T (f₀ z) = f z) ∧
      ∀ x ∈ f₀ '' O, 0 < (fderiv ℝ T x).det := by
  obtain ⟨Ψ, hs, hΨ, hsm⟩ := Schoenflies.exists_openPartialHomeomorph_of_contDiffOn hO h₀ hi₀
    fun z hz => (hd₀ z hz).ne'
  have htgt : Ψ.target = f₀ '' O := by rw [← Ψ.image_source_eq_target, hs, hΨ]
  have hback : ∀ z ∈ O, Ψ.symm (f₀ z) = z := fun z hz => by
    rw [← hΨ]
    exact Ψ.left_inv (hs.symm ▸ hz)
  have hsmooth : ∀ x ∈ f₀ '' O, ContDiffAt ℝ ∞ (f ∘ Ψ.symm) x := by
    rintro _ ⟨z, hz, rfl⟩
    refine ContDiffAt.comp _ ?_ (hsm.2 _ (htgt.symm ▸ mem_image_of_mem _ hz))
    rw [hback z hz]
    exact hf.contDiffAt (hO.mem_nhds hz)
  refine ⟨f ∘ Ψ.symm, htgt ▸ Ψ.open_target, fun x hx => (hsmooth x hx).contDiffWithinAt,
    fun z hz => congrArg f (hback z hz), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hev : (fun y => (f ∘ Ψ.symm) (f₀ y)) =ᶠ[𝓝 z] f :=
    eventually_of_mem (hO.mem_nhds hz) fun y hy => congrArg f (hback y hy)
  have h1 := ((hsmooth _ (mem_image_of_mem _ hz)).differentiableAt (by simp)).hasFDerivAt.comp z
    ((h₀.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h2 : (fderiv ℝ (f ∘ Ψ.symm) (f₀ z)).comp (fderiv ℝ f₀ z) = fderiv ℝ f z := by
    rw [← hev.fderiv_eq]
    exact h1.fderiv.symm
  have h3 := hd z hz
  rw [← h2, Canon.det_clm_comp] at h3
  exact pos_of_mul_pos_left h3 (hd₀ z hz).le

namespace PlanarSpine

variable {nV nE g : ℕ} {S₀ S : PlanarSpine nV nE g}

/-- The coordinates of two spines of the same combinatorics give one embedding near the squares
and the bands of the first. -/
theorem exists_coordinate_embedding (he : S.ends = S₀.ends) (hs : S.slot = S₀.slot) :
    ∃ (N : Set ℂ) (Φ : ℂ → ℂ), IsOpen N ∧ ContDiffOn ℝ ∞ Φ N ∧ InjOn Φ N ∧
      (∀ x ∈ N, 0 < (fderiv ℝ Φ x).det) ∧
      (∀ v, ∀ z ∈ stdSquare, S₀.chart v z ∈ N ∧ Φ (S₀.chart v z) = S.chart v z) ∧
      ∀ e, ∀ z ∈ bandRect, S₀.band e z ∈ N ∧ Φ (S₀.band e z) = S.band e z := by
  choose O₀ hO₀ hR₀ hb₀ hi₀ hd₀ using S₀.band_embedded
  choose O hO hR hb hi hd using S.band_embedded
  choose T hTo hT hTeq hTd using fun e => exists_transition ((hO₀ e).inter (hO e))
    ((hb₀ e).mono inter_subset_left) ((hi₀ e).mono inter_subset_left)
    (fun z hz => hd₀ e z hz.1) ((hb e).mono inter_subset_right) fun z hz => hd e z hz.2
  have hRR : ∀ e, bandRect ⊆ O₀ e ∩ O e := fun e => subset_inter (hR₀ e) (hR e)
  let K : Fin nV ⊕ Fin nE → Set ℂ :=
    Sum.elim (fun v => S₀.chart v '' stdSquare) fun e => S₀.band e '' bandRect
  let U : Fin nV ⊕ Fin nE → Set ℂ :=
    Sum.elim (fun _ => univ) fun e => S₀.band e '' (O₀ e ∩ O e)
  let f : Fin nV ⊕ Fin nE → ℂ → ℂ :=
    Sum.elim (fun v => (S.chart v) ∘ (S₀.chart v).symm) T
  -- a window in the two coordinates
  have hwin : ∀ e b, ∀ z ∈ bandRect, z.re = (if b then 1 else 0) →
      f (.inr e) =ᶠ[𝓝 (S₀.band e z)] f (.inl (S₀.ends e b)) := by
    intro e b z hz hb'
    have h1 := S₀.band_eq e b z hz hb'
    have h2 := S.band_eq e b z hz hb'
    rw [he, hs] at h2
    rw [← map_nhds_of_det_ne_zero ((hb₀ e).contDiffAt ((hO₀ e).mem_nhds (hR₀ e hz)))
      (hd₀ e z (hR₀ e hz)).ne']
    show ∀ᶠ y in map (S₀.band e) (𝓝 z), f (.inr e) y = f (.inl (S₀.ends e b)) y
    rw [eventually_map]
    filter_upwards [h1, h2, ((hO₀ e).inter (hO e)).mem_nhds (hRR e hz)] with y hy1 hy2 hyO
    show T e (S₀.band e y) = S.chart _ ((S₀.chart _).symm (S₀.band e y))
    rw [hTeq e y hyO, hy1, Diffeomorph.symm_apply_apply, hy2]
  -- a band meets a square only in a common window, in both spines
  have hmeet : ∀ (R : PlanarSpine nV nE g), R.ends = S₀.ends → R.slot = S₀.slot →
      ∀ e v, ∀ z ∈ bandRect, ∀ w ∈ stdSquare, R.band e z = R.chart v w →
        ∃ b, S₀.ends e b = v ∧ z.re = (if b then 1 else 0) ∧ w = arm (S₀.slot e b) b z := by
    intro R hRe hRs e v z hz w hw heq
    obtain ⟨b, hv, hb'⟩ := R.band_inter_square e v z hz ⟨w, hw, heq.symm⟩
    have h := (R.band_eq e b z hz hb').eq_of_nhds
    rw [heq, ← hv] at h
    exact ⟨b, hRe ▸ hv, hb', by rw [← hRs]; exact (R.chart _).injective h⟩
  have hsquare : ∀ v, ∀ w, f (.inl v) (S₀.chart v w) = S.chart v w := fun v w => by
    show S.chart v ((S₀.chart v).symm (S₀.chart v w)) = _
    rw [Diffeomorph.symm_apply_apply]
  have hband : ∀ e, ∀ z ∈ bandRect, f (.inr e) (S₀.band e z) = S.band e z := fun e z hz =>
    hTeq e z (hRR e hz)
  obtain ⟨N, Φ, hN, hKN, hΦ, hΦi, hΦd, hΦe⟩ := exists_embedding_glue (K := K) (O := U) (f := f)
    (fun i => by
      rcases i with v | e
      · exact (isCompact_Icc.reProdIm isCompact_Icc).image (S₀.chart v).continuous
      · exact (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
          ((hb₀ e).continuousOn.mono (hR₀ e)))
    (fun i => by
      rcases i with v | e
      · exact isOpen_univ
      · exact hTo e)
    (fun i => by
      rcases i with v | e
      · exact subset_univ _
      · exact image_mono (hRR e))
    (fun i => by
      rcases i with v | e
      · exact ((S.chart v).contDiff.comp (S₀.chart v).symm.contDiff).contDiffOn
      · exact hT e)
    (fun i => by
      rcases i with v | e
      · rintro _ ⟨w, -, rfl⟩
        show 0 < (fderiv ℝ (S.chart v ∘ (S₀.chart v).symm) (S₀.chart v w)).det
        have hinv : HasFDerivAt (S₀.chart v).symm
            (fderiv ℝ (S₀.chart v).symm (S₀.chart v w)) (S₀.chart v w) :=
          ((S₀.chart v).symm.contDiff.differentiable (by simp) _).hasFDerivAt
        rw [fderiv_comp _ ((S.chart v).contDiff.differentiable (by simp) _) hinv.differentiableAt,
          Canon.det_clm_comp]
        refine mul_pos (S.det_chart v _) ?_
        have h := Schoenflies.det_fderiv_symm_mul_det_fderiv (S₀.chart v).toHomeomorph
          (z := w) (S₀.chart v).contDiff.contDiffAt (S₀.chart v).symm.contDiff.contDiffAt
        exact pos_of_mul_pos_left (h ▸ zero_lt_one) (S₀.det_chart v w).le
      · exact fun x hx => hTd e x (image_mono (hRR e) hx))
    (fun i j x hx => by
      rcases i with v | e <;> rcases j with v' | e'
      · obtain rfl : v = v' := by
          by_contra hne
          exact disjoint_left.1 (S₀.disjoint_square v v' hne) hx.1 hx.2
        exact EventuallyEq.rfl
      · obtain ⟨⟨w, hw, rfl⟩, z, hz, heq⟩ := hx
        obtain ⟨b, rfl, hb', -⟩ := hmeet S₀ rfl rfl e' v z hz w hw heq
        exact heq ▸ (hwin e' b z hz hb').symm
      · obtain ⟨⟨z, hz, rfl⟩, w, hw, heq⟩ := hx
        obtain ⟨b, rfl, hb', -⟩ := hmeet S₀ rfl rfl e v' z hz w hw heq.symm
        exact hwin e b z hz hb'
      · obtain rfl : e = e' := by
          by_contra hne
          exact disjoint_left.1 (S₀.disjoint_band e e' hne) hx.1 hx.2
        exact EventuallyEq.rfl)
    (fun i j x hx y hy hxy => by
      rcases i with v | e <;> rcases j with v' | e' <;> obtain ⟨a, ha, rfl⟩ := hx <;>
        obtain ⟨a', ha', rfl⟩ := hy
      · rw [hsquare, hsquare] at hxy
        obtain rfl : v = v' := by
          by_contra hne
          exact disjoint_left.1 (S.disjoint_square v v' hne) ⟨a, ha, rfl⟩ ⟨a', ha', hxy.symm⟩
        rw [(S.chart v).injective hxy]
      · rw [hsquare, hband e' a' ha'] at hxy
        obtain ⟨b, rfl, hb', rfl⟩ := hmeet S he hs e' v a' ha' a ha hxy.symm
        exact ((S₀.band_eq e' b a' ha' hb').eq_of_nhds).symm
      · rw [hband e a ha, hsquare] at hxy
        obtain ⟨b, rfl, hb', rfl⟩ := hmeet S he hs e v' a ha a' ha' hxy
        exact (S₀.band_eq e b a ha hb').eq_of_nhds
      · rw [hband e a ha, hband e' a' ha'] at hxy
        obtain rfl : e = e' := by
          by_contra hne
          exact disjoint_left.1 (S.disjoint_band e e' hne) ⟨a, ha, rfl⟩ ⟨a', ha', hxy.symm⟩
        rw [hi e (hR e ha) (hR e ha') hxy])
  refine ⟨N, Φ, hN, hΦ, hΦi, hΦd, fun v z hz => ?_, fun e z hz => ?_⟩
  · have hm : S₀.chart v z ∈ K (.inl v) := ⟨z, hz, rfl⟩
    exact ⟨hKN (mem_iUnion.2 ⟨_, hm⟩), (hΦe _ _ hm).eq_of_nhds.trans (hsquare v z)⟩
  · have hm : S₀.band e z ∈ K (.inr e) := ⟨z, hz, rfl⟩
    exact ⟨hKN (mem_iUnion.2 ⟨_, hm⟩), (hΦe _ _ hm).eq_of_nhds.trans (hband e z hz)⟩

/-- An embedding near the rigid part of the first spine that has the coordinates of both is
extended over the holes. -/
theorem exists_filled_embedding (he : S.ends = S₀.ends) (hl : S.loop = S₀.loop)
    (hs : S.slot = S₀.slot) (h₀ : S₀.IsUnnested) (h : S.IsUnnested) :
    ∃ (N : Set ℂ) (Φ : ℂ → ℂ), IsOpen N ∧ S₀.body ⊆ N ∧ ContDiffOn ℝ ∞ Φ N ∧ InjOn Φ N ∧
      (∀ x ∈ N, 0 < (fderiv ℝ Φ x).det) ∧
      (∀ v, ∀ z ∈ S₀.rigidSquare v, Φ (S₀.chart v z) = S.chart v z) ∧
      (∀ e, ∀ z ∈ bandMiddle, Φ (S₀.band e z) = S.band e z) ∧
      ∀ i, Φ (S₀.puncture i) ∈ S.hole i := by
  classical
  obtain ⟨N₁, Φ₁, hN₁, hΦ₁, hi₁, hd₁, hsq, hbd⟩ := exists_coordinate_embedding he hs
  have hleaf : ∀ i, S.leaf i = S₀.leaf i := fun i => by simp only [leaf, he, hl]
  have hrs : ∀ v, S.rigidSquare v = S₀.rigidSquare v := fun v => by
    simp only [rigidSquare, show S.leaf = S₀.leaf from funext hleaf]
  have hrig : ∀ x ∈ S₀.rigid, x ∈ N₁ ∧ Φ₁ x ∈ S.rigid := by
    rintro x (hx | hx) <;> simp only [mem_iUnion] at hx
    · obtain ⟨v, w, hw, rfl⟩ := hx
      obtain ⟨hN, hval⟩ := hsq v w (rigidSquare_subset v hw)
      exact ⟨hN, hval ▸ Or.inl (mem_iUnion.2 ⟨v, w, (hrs v).symm ▸ hw, rfl⟩)⟩
    · obtain ⟨e, z, hz, rfl⟩ := hx
      obtain ⟨hN, hval⟩ := hbd e z (bandMiddle_subset hz)
      exact ⟨hN, hval ▸ Or.inr (mem_iUnion.2 ⟨e, z, hz, rfl⟩)⟩
  -- the curves and petals correspond
  have hpetal : ∀ i, ∀ x ∈ S₀.petal i, Φ₁ x ∈ S.petal i := by
    rintro i x (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [(hbd _ z (bandMiddle_subset hz)).2, ← hl]
      exact Or.inl ⟨z, hz, rfl⟩
    · rw [(hsq _ w hw.1).2, ← hleaf]
      exact Or.inr ⟨w, hw, rfl⟩
  have hinner : ∀ i, Φ₁ '' S₀.innerCurve i = S.innerCurve i := fun i => by
    have hq : ∀ w ∈ innerArc, w ∈ stdSquare := fun w hw =>
      mem_stdSquare_of_outerGauge (outerGauge_lt_one_of_innerGauge_le_one hw.2.le).le hw.1
    have hline : Icc (0 : ℝ) 1 ×ℂ {-outerSide (S₀.slot (S₀.loop i) false)} ⊆ bandRect :=
      fun z hz => mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, by
        rw [(mem_reProdIm.1 hz).2, outerSide]; split_ifs <;> norm_num⟩
    rw [innerCurve, innerCurve, image_union, image_image, image_image, hl, hs, hleaf]
    exact congrArg₂ (· ∪ ·) (image_congr fun z hz => (hbd _ z (hline hz)).2)
      (image_congr fun w hw => (hsq _ w (hq w hw)).2)
  have hinN : ∀ i, S₀.innerCurve i ⊆ N₁ := fun i x hx =>
    (hrig x (petal_subset_rigid i ((S₀.curves_subset_petal i).2 hx))).1
  have hQ : ∀ i, ∃ Q : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ Q z).det) ∧
      (∀ z ∈ S₀.innerCurve i, Q =ᶠ[𝓝 z] Φ₁) ∧ Q '' S₀.hole i = S.hole i := fun i => by
    obtain ⟨c, hc, hr⟩ := S₀.exists_isLoop_innerCurve i
    have hU : S₀.innerCurve i ⊆ interior (S₀.petal i ∪ S₀.hole i) ∩ N₁ := fun x hx =>
      ⟨mem_interior_iff_mem_nhds.2 (petal_union_hole_mem_nhds (h₀.centre_mem i)
        ((S₀.curves_subset_petal i).2 hx) fun h' => Jordan.disjoint_inside _ |>.le_bot
          ⟨innerCurve_subset_insideOuter (h₀.centre_mem i) hx, h'⟩), hinN i hx⟩
    obtain ⟨Q, hQd, hQe, hQi⟩ := exists_diffeomorph_near_loop hc
      (isOpen_interior.inter hN₁) (hr ▸ hU) (hΦ₁.mono inter_subset_right)
      (hi₁.mono (hr ▸ hinN i)) (fun z hz => hd₁ z (hinN i (hr ▸ hz)))
      (fun z hz => by
        rw [hr, hinner i]
        refine disjoint_left.1 (disjoint_petal_insideInner (h.centre_mem i)) (hpetal i z ?_)
        exact (interior_subset hz.1.1).resolve_right fun hh =>
          disjoint_left.1 (Jordan.disjoint_inside_outside _) hh (hr ▸ hz.2))
    exact ⟨Q, hQd, fun z hz => hQe z (hr.symm ▸ hz), by rw [hole, ← hr, hQi, hr, hinner i]; rfl⟩
  choose Q hQd hQe hQi using hQ
  have hclos : ∀ (R : PlanarSpine nV nE g) i, closure (R.hole i) = R.hole i ∪ R.innerCurve i := by
    intro R i
    obtain ⟨c, hc, hr⟩ := R.exists_isLoop_innerCurve i
    rw [hole, ← hr]
    exact closure_inside_range hc
  have hsub : ∀ {R : PlanarSpine nV nE g}, R.IsUnnested → ∀ i, closure (R.hole i) ⊆ R.disc i := by
    intro R hR i
    refine closure_mono ?_
    exact (insideInner_subset (hR.centre_mem i)).1
  let K : Option (Fin g) → Set ℂ := fun o => o.elim S₀.rigid fun i => closure (S₀.hole i)
  let U : Option (Fin g) → Set ℂ := fun o => o.elim N₁ fun _ => univ
  let f : Option (Fin g) → ℂ → ℂ := fun o => o.elim Φ₁ fun i => Q i
  have hcompact : ∀ i, IsCompact (closure (S₀.hole i)) := fun i => by
    obtain ⟨c, hc, hr⟩ := S₀.exists_isLoop_innerCurve i
    obtain ⟨D, hD⟩ := exists_disc_param hc
    rw [hole, ← hr, closure_inside_range_of_param hD]
    exact (isCompact_closedBall _ _).image D.continuous
  have hcommon : ∀ i, ∀ x ∈ S₀.rigid, x ∈ closure (S₀.hole i) → x ∈ S₀.innerCurve i := by
    intro i x hx hx'
    rw [hclos] at hx'
    exact hx'.resolve_left fun hh => disjoint_left.1 (h₀.rigid_notMem_hole i) hx hh
  have hQc : ∀ i, ∀ y ∈ closure (S₀.hole i), Q i y ∈ closure (S.hole i) := fun i y hy => by
    rw [← hQi i]
    exact image_closure_subset_closure_image (Q i).continuous ⟨y, hy, rfl⟩
  have hone : ∀ i, ∀ x ∈ S₀.rigid, ∀ y ∈ closure (S₀.hole i), Φ₁ x = Q i y → x = y := by
    intro i x hx y hy hxy
    rw [hclos] at hy
    rcases hy with hy | hy
    · refine (disjoint_left.1 (h.rigid_notMem_hole i) (hrig x hx).2 ?_).elim
      rw [hxy, ← hQi i]
      exact mem_image_of_mem _ hy
    · rw [(hQe i y hy).eq_of_nhds] at hxy
      exact hi₁ (hrig x hx).1 (hinN i hy) hxy
  obtain ⟨N, Φ, hN, hKN, hΦ, hΦi, hΦd, hΦe⟩ := exists_embedding_glue (K := K) (O := U) (f := f)
    (fun o => by cases o; exacts [isCompact_rigid, hcompact _])
    (fun o => by cases o; exacts [hN₁, isOpen_univ])
    (fun o => by cases o; exacts [fun x hx => (hrig x hx).1, subset_univ _])
    (fun o => by
      cases o with
      | none => exact hΦ₁
      | some i => exact (Q i).contDiff.contDiffOn)
    (fun o => by
      cases o with
      | none => exact fun x hx => hd₁ x (hrig x hx).1
      | some i => exact fun x _ => hQd i x)
    (fun o o' x hx => by
      rcases o with _ | i <;> rcases o' with _ | j
      · exact EventuallyEq.rfl
      · exact (hQe j x (hcommon j x hx.1 hx.2)).symm
      · exact hQe i x (hcommon i x hx.2 hx.1)
      · obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (h₀.disc_disjoint hne) (hsub h₀ i hx.1) (hsub h₀ j hx.2)
        exact EventuallyEq.rfl)
    (fun o o' x hx y hy hxy => by
      rcases o with _ | i <;> rcases o' with _ | j
      · exact hi₁ (hrig x hx).1 (hrig y hy).1 hxy
      · exact hone j x hx y hy hxy
      · exact (hone i y hy x hx hxy.symm).symm
      · obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (h.disc_disjoint hne) (hsub h i (hQc i x hx))
            (hsub h j (show f (some i) x ∈ closure (S.hole j) from hxy ▸ hQc j y hy))
        exact (Q i).injective hxy)
  have hrigid : ∀ x ∈ S₀.rigid, Φ x = Φ₁ x := fun x hx => (hΦe none x hx).eq_of_nhds
  refine ⟨N, Φ, hN, ?_, hΦ, hΦi, hΦd, fun v z hz => ?_, fun e z hz => ?_, fun i => ?_⟩
  · refine h₀.body_subset_rigid_union_hole.trans
      (union_subset ?_ (iUnion_subset fun i => ?_))
    · exact (subset_iUnion K none).trans hKN
    · exact subset_closure.trans ((subset_iUnion K (some i)).trans hKN)
  · rw [hrigid _ (Or.inl (mem_iUnion.2 ⟨v, z, hz, rfl⟩))]
    exact (hsq v z (rigidSquare_subset v hz)).2
  · rw [hrigid _ (Or.inr (mem_iUnion.2 ⟨e, z, hz, rfl⟩))]
    exact (hbd e z (bandMiddle_subset hz)).2
  · rw [(hΦe (some i) _ (subset_closure h₀.puncture_mem_hole)).eq_of_nhds, ← hQi i]
    exact mem_image_of_mem _ h₀.puncture_mem_hole

/-- Points given in the holes are moved to others in the same holes. -/
theorem exists_diffeomorph_holes (h : S.IsUnnested) {x : Fin g → ℂ} (hx : ∀ i, x i ∈ S.hole i) :
    ∃ μ : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ μ z).det) ∧ (∀ z ∈ S.rigid, μ z = z) ∧
      ∀ i, μ (x i) = S.puncture i := by
  classical
  have hdis : ∀ i j : Fin g, i ≠ j → Disjoint (S.hole i) (S.hole j) := fun i j hij =>
    (h.disc_disjoint hij).mono (((insideInner_subset (h.centre_mem i)).1).trans subset_closure)
      (((insideInner_subset (h.centre_mem j)).1).trans subset_closure)
  suffices key : ∀ s : Finset (Fin g), ∃ μ : ℂ ≃ₘ[ℝ] ℂ,
      (∀ z, (∀ i ∈ s, z ∉ S.hole i) → μ z = z) ∧ ∀ i ∈ s, μ (x i) = S.puncture i by
    obtain ⟨μ, hfix, hμ⟩ := key Finset.univ
    refine ⟨μ, ?_, fun z hz => hfix z fun i _ =>
      disjoint_left.1 (h.rigid_notMem_hole i) hz, fun i => hμ i (Finset.mem_univ i)⟩
    -- a point far away is fixed with all its neighbours
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i, ∀ z ∈ S.hole i, ‖z‖ ≤ C := by
      have hb : ∀ i, ∃ C, ∀ z ∈ closure (S.hole i), ‖id z‖ ≤ C := fun i => by
        obtain ⟨c, hc, hr⟩ := S.exists_isLoop_innerCurve i
        obtain ⟨D, hD⟩ := exists_disc_param hc
        have hcp : IsCompact (closure (S.hole i)) := by
          rw [hole, ← hr, closure_inside_range_of_param hD]
          exact (isCompact_closedBall _ _).image D.continuous
        exact hcp.exists_bound_of_continuousOn continuous_id.continuousOn
      choose C hC using hb
      exact ⟨∑ i, |C i|, fun i z hz => (hC i z (subset_closure hz)).trans
        ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j))
          (Finset.mem_univ i)))⟩
    obtain ⟨p, hp⟩ : ∃ p : ℂ, C < ‖p‖ := ⟨((|C| + 1 : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self C]⟩
    have hev : (μ : ℂ → ℂ) =ᶠ[𝓝 p] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with y hy
      exact hfix y fun i _ hi => (hC i y hi).not_gt hy
    refine fun z => det_fderiv_pos_of_exists μ (z₀ := p) ?_ z
    rw [hev.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞, fun _ _ => rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨μ, hfix, hμ⟩ := ih
    obtain ⟨c, hc, hr⟩ := S.exists_isLoop_innerCurve j
    have hconn : IsPreconnected (S.hole j) := by
      rw [hole, ← hr]
      exact (isConnected_inside hc).isPreconnected
    have hopen : IsOpen (S.hole j) := by
      obtain ⟨D, hD⟩ := exists_disc_param hc
      rw [hole, ← hr, inside_range_of_param hD]
      exact D.toHomeomorph.isOpenMap _ isOpen_ball
    have hxj : μ (x j) = x j := hfix _ fun i hi => disjoint_left.1
      (hdis j i fun h' => hj (h' ▸ hi)) (hx j)
    obtain ⟨φ, hφ, hφfix, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
      (I := 𝓘(ℝ, ℂ)) hopen hconn (fun _ _ => BoundarylessManifold.isInteriorPoint) (hx j)
      h.puncture_mem_hole
    refine ⟨μ.trans φ, fun z hz => ?_, fun i hi => ?_⟩
    · show φ (μ z) = z
      rw [hfix z fun i hi => hz i (Finset.mem_insert_of_mem hi),
        hφfix z (hz j (Finset.mem_insert_self j s))]
    · show φ (μ (x i)) = _
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [hxj, hφ]
      · rw [hμ i hi', hφfix _ (disjoint_left.1 (hdis i j fun h' => hj (h' ▸ hi'))
          h.puncture_mem_hole)]

/-- **Comparison.**  Two unnested spines with the same ends, loops and slots, the first a tree,
differ by an orientation preserving diffeomorphism of the plane that carries the points of the
first to those of the second and the parts that carry the states, coordinates included, to
those of the second. -/
theorem exists_diffeomorph_of_isUnnested (he : S.ends = S₀.ends) (hl : S.loop = S₀.loop)
    (hs : S.slot = S₀.slot) (h₀ : S₀.IsUnnested) (h : S.IsUnnested) (hT : S₀.IsTree) :
    ∃ Ψ : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ Ψ z).det) ∧
      (∀ i, Ψ (S₀.puncture i) = S.puncture i) ∧
      (∀ v, ∀ z ∈ stateRect, Ψ (S₀.chart v z) = S.chart v z) ∧
      (∀ v k, ∀ z ∈ armRect k, Ψ (S₀.chart v z) = S.chart v z) ∧
      ∀ e, ∀ z ∈ bandCore, Ψ (S₀.band e z) = S.band e z := by
  obtain ⟨N, Φ, hN, hbN, hΦ, hΦi, hΦd, hsq, hbd, hpun⟩ := exists_filled_embedding he hl hs h₀ h
  obtain ⟨Ψ, O, hO, hbO, hΨ⟩ := (h₀.isSqueezable_body hT hN hbN).exists_diffeomorph_eventuallyEq
    hN hbN hΦ hΦi fun z hz => (hΦd z hz).ne'
  have hbody : ∀ x ∈ S₀.body, Ψ x = Φ x := fun x hx => hΨ (hbO hx)
  have hhole : ∀ i, Ψ (S₀.puncture i) ∈ S.hole i := fun i => by
    rw [hbody _ ?_]
    · exact hpun i
    refine Or.inl (mem_iUnion.2 ⟨S₀.leaf i, ?_⟩)
    rw [piece_leaf, closure_insideOuter_eq (h₀.centre_mem i)]
    exact Or.inr (Or.inr h₀.puncture_mem_hole)
  have hrs : ∀ v, S.rigidSquare v = S₀.rigidSquare v := fun v => by
    simp only [rigidSquare, show S.leaf = S₀.leaf from funext fun i => by simp only [leaf, he, hl]]
  obtain ⟨μ, hμd, hμ, hμp⟩ := exists_diffeomorph_holes h hhole
  have hchart : ∀ v, ∀ z ∈ S₀.rigidSquare v, (Ψ.trans μ) (S₀.chart v z) = S.chart v z := by
    intro v z hz
    show μ (Ψ (S₀.chart v z)) = _
    rw [hbody _ (h₀.rigid_subset_body (Or.inl (mem_iUnion.2 ⟨v, z, hz, rfl⟩))), hsq v z hz]
    exact hμ _ (Or.inl (mem_iUnion.2 ⟨v, z, (hrs v).symm ▸ hz, rfl⟩))
  refine ⟨Ψ.trans μ, fun z => ?_, hμp, fun v z hz => hchart v z (stateRect_subset_rigidSquare v hz),
    fun v k z hz => hchart v z (armRect_subset_rigidSquare v k hz), fun e z hz => ?_⟩
  · obtain ⟨hconn, hcard⟩ := hT
    have hnV : 0 < nV := by omega
    obtain ⟨y, hy⟩ : S₀.body.Nonempty := ⟨_, h₀.rigid_subset_body (Or.inl (mem_iUnion.2
      ⟨⟨0, hnV⟩, 0, stateRect_subset_rigidSquare _ (by simp [stateRect, mem_reProdIm]; norm_num),
        rfl⟩))⟩
    have hΨd : ∀ w, 0 < (fderiv ℝ Ψ w).det := fun w => det_fderiv_pos_of_exists Ψ (z₀ := y)
      (by rw [(hΨ.eventuallyEq_of_mem (hO.mem_nhds (hbO hy))).fderiv_eq]; exact hΦd y (hbN hy)) w
    rw [show ⇑(Ψ.trans μ) = μ ∘ Ψ from rfl,
      fderiv_comp z (μ.contDiff.differentiable (by simp) _) (Ψ.contDiff.differentiable (by simp) _),
      Canon.det_clm_comp]
    exact mul_pos (hμd _) (hΨd z)
  · have hm := bandCore_subset_bandMiddle hz
    show μ (Ψ (S₀.band e z)) = _
    rw [hbody _ (h₀.rigid_subset_body (Or.inr (mem_iUnion.2 ⟨e, z, hm, rfl⟩))), hbd e z hm]
    exact hμ _ (Or.inr (mem_iUnion.2 ⟨e, z, hm, rfl⟩))

end PlanarSpine

end Standardisation

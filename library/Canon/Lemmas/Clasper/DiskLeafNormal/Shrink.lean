/-
An atlas of a graph clasper in whose disk-leaf charts the link runs within the closed cylinders of
radius `2/5` that the domain of a leaf leaves out.
-/
import Canon.Lemmas.Clasper.DiskLeafNormal.StarRegion
import Canon.Lemmas.Clasper.DiskLeafCrossing
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.MoebiusLoop
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Knot.TubeCone

/-!
# Drawing the crossings of the disk-leaves together

A link meets the chart of a disk-leaf in vertical segments over points of the open disc of radius
`1/2`.  A change of the plane coordinate, the same at all heights and the identity outside the
disc of radius `9/10`, brings these points into the closed disc of radius `2/5`; the new charts
form an atlas of the same surface with the same neighbourhood and the same solid tori.

## Main results

* `Clasper.IsAtlas.exists_isAtlas_crossings_le`: the atlas.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- A flow of the plane supported in the disc of radius `9/10` away from the centre carries the
open disc of radius `2/5` onto that of radius `r`, for `2/5 < r < 9/10`. -/
theorem exists_planeDilation {r : ℝ} (hr : 2 / 5 < r) (hr' : r < 9 / 10) :
    ∃ Θ : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => Θ p.1 p.2) ∧ (∀ z, Θ 0 z = z) ∧
      (∀ s t z, Θ (s + t) z = Θ s (Θ t z)) ∧ (∀ t z, 9 / 10 ≤ ‖z‖ → Θ t z = z) ∧
      Θ 1 '' ball 0 (2 / 5) = ball 0 r := by
  have hr0 : 0 < r := by linarith
  set G : ℂ → ℝ := fun z => ‖z‖ ^ 2 / r ^ 2 with hG
  have hlt : ∀ z : ℂ, G z < 1 ↔ ‖z‖ < r := fun z => by
    show ‖z‖ ^ 2 / r ^ 2 < 1 ↔ _
    rw [div_lt_one (by positivity), pow_lt_pow_iff_left₀ (norm_nonneg z) hr0.le two_ne_zero]
  have hint : interior (closedBall (0 : ℂ) (9 / 10)) = ball 0 (9 / 10) :=
    interior_closedBall _ (by norm_num)
  have hS : StarLevel (closedBall (0 : ℂ) (9 / 10)) G := by
    refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_,
      fun z _ => ((contDiff_norm_sq ℝ).div_const _).contDiffAt, (hlt 0).2 (by simpa using hr0),
      fun z hz => ?_, fun z _ h1 => ?_⟩
    · rw [hint]
      exact mem_ball_self (by norm_num)
    · rw [frontier_closedBall _ (by norm_num : (9 / 10 : ℝ) ≠ 0),
        mem_sphere_zero_iff_norm] at hz
      show 1 < ‖z‖ ^ 2 / r ^ 2
      rw [hz, one_lt_div (by positivity), pow_lt_pow_iff_left₀ hr0.le (by norm_num) two_ne_zero]
      exact hr'
    · have hd : HasFDerivAt G ((1 / r ^ 2) • (2 • innerSL ℝ z)) z := by
        have e : G = fun w : ℂ => 1 / r ^ 2 * ‖w‖ ^ 2 := funext fun w => by
          show ‖w‖ ^ 2 / r ^ 2 = _
          ring
        rw [e]
        exact ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul _
      rw [hd.fderiv]
      show 0 < 1 / r ^ 2 * (2 • (inner ℝ z z : ℝ))
      rw [real_inner_self_eq_norm_sq, nsmul_eq_mul]
      have h2 : ‖z‖ ^ 2 = r ^ 2 := by
        have h3 : ‖z‖ ^ 2 / r ^ 2 = 1 := h1
        rwa [div_eq_one_iff_eq (by positivity)] at h3
      rw [h2]
      positivity
  have hsub : closedBall (0 : ℂ) (2 / 5) ⊆ interior (closedBall (0 : ℂ) (9 / 10)) := by
    rw [hint]
    exact closedBall_subset_ball (by norm_num)
  obtain ⟨Θ, C, h1, h2, h3, -, h5, h6, h7⟩ := hS.exists_flow (b := 0) le_rfl (a := 2 / 5)
    (by norm_num) hsub fun z hz => (hlt z).2 ((mem_closedBall_zero_iff.1 hz).trans_lt hr)
  refine ⟨Θ, h1, h2, h3, fun t z hz => h6 t z fun hC => ?_, h7.trans ?_⟩
  · have := (h5 hC).1
    rw [hint, mem_ball_zero_iff] at this
    linarith
  · ext z
    rw [mem_ofPred_eq, hlt, mem_ball_zero_iff, mem_closedBall_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨(h.trans hr').le, h⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The points of a turned overlap box are at distance more than `9/10` from the axis. -/
theorem norm_slotRot_of_mem_stdOverlap (k : Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    9 / 10 < ‖(slotRot k q).2‖ := by
  show 9 / 10 < ‖slotDir k * q.2‖
  rw [norm_mul, norm_slotDir, one_mul]
  linarith [hq.2.1, Complex.re_le_norm q.2]

/-- **Crossings within radius `2/5`.**  A surface with an atlas of star charts has an atlas with
the same incidences, twists, neighbourhood and solid tori, in whose disk-leaf charts `γ` runs
over points of the closed disc of radius `2/5`. -/
theorem IsAtlas.exists_isAtlas_crossings_le
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M,
      IsAtlas o γ leaf diskLeaf node edge ends twist χ' ∧
      (∀ c, χ' c '' chartDomain c = χ c '' chartDomain c) ∧
      (∀ x t w, ‖w‖ ≤ 1 → χ' (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) ∧
      ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ ≤ 2 / 5) ∧
        ∀ p ∈ diskLeafDomain, χ' (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F := by
  classical
  choose F hF hFγ using h.2.2.2.2.2.2.2.2.2
  have hr : ∀ d, ∃ r : ℝ, 2 / 5 < r ∧ r < 1 / 2 ∧ ∀ ζ ∈ F d, ‖ζ‖ < r := fun d => by
    rcases (F d).eq_empty_or_nonempty with hF0 | hF0
    · exact ⟨9 / 20, by norm_num, by norm_num, by simp [hF0]⟩
    · obtain ⟨ζ₀, h₀, hmax⟩ := (F d).exists_max_image (fun ζ => ‖ζ‖) hF0
      refine ⟨(max ‖ζ₀‖ (2 / 5) + 1 / 2) / 2, ?_, ?_, fun ζ hζ => ?_⟩
      · linarith [le_max_right ‖ζ₀‖ (2 / 5 : ℝ)]
      · linarith [max_lt (hF d _ h₀) (show (2 / 5 : ℝ) < 1 / 2 by norm_num)]
      · linarith [hmax ζ hζ, le_max_left ‖ζ₀‖ (2 / 5 : ℝ),
          max_lt (hF d _ h₀) (show (2 / 5 : ℝ) < 1 / 2 by norm_num)]
  choose r hr1 hr2 hrF using hr
  choose Θ hΘc hΘ0 hΘadd hΘfix hΘim using fun d => exists_planeDilation (r := r d) (hr1 d)
    (by linarith [hr2 d])
  -- the changes of coordinates, as families through diffeomorphisms
  let φ : Fin nd → ℝ → (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) := fun d s =>
    { toFun := fun p => (p.1, Θ d s p.2)
      invFun := fun p => (p.1, Θ d (-s) p.2)
      left_inv := fun p => Prod.ext rfl (by simp [← hΘadd, hΘ0])
      right_inv := fun p => Prod.ext rfl (by simp [← hΘadd, hΘ0])
      contMDiff_toFun := (contDiff_fst.prodMk
        ((hΘc d).comp (contDiff_const.prodMk contDiff_snd))).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk
        ((hΘc d).comp (contDiff_const.prodMk contDiff_snd))).contMDiff }
  let φid : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) := Diffeomorph.refl _ _ _
  let P : Fin nl ⊕ Fin nd ⊕ Fin nn → (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
    Sum.elim (fun _ => φid) (Sum.elim (fun d => φ d 1) fun _ => φid)
  have hPfix : ∀ c p, 9 / 10 ≤ ‖p.2‖ → P c p = p := by
    rintro (l | d | v) p hp
    · rfl
    · exact Prod.ext rfl (hΘfix d 1 _ hp)
    · rfl
  have hPsfix : ∀ c p, 9 / 10 ≤ ‖p.2‖ → (P c).symm p = p := fun c p hp => by
    conv_lhs => rw [← hPfix c p hp]
    exact (P c).symm_apply_apply p
  have hor : ∀ c, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex) (P c) := by
    rintro (l | d | v)
    · exact fun p => Manifold.Orientation.preservesAt_id _ p
    · exact Manifold.Orientation.preserves_of_diffeomorph_family _ (φ d)
        (((contDiff_fst.comp contDiff_snd).prodMk ((hΘc d).comp (contDiff_fst.prodMk
          (contDiff_snd.comp contDiff_snd))) : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) =>
            (p.2.1, Θ d p.1 p.2.2)).contMDiff.comp
              (contMDiff_fst.prodMk_space contMDiff_snd))
        (Diffeomorph.ext fun p => Prod.ext rfl (hΘ0 d _)) 1
    · exact fun p => Manifold.Orientation.preservesAt_id _ p
  have hfst : ∀ c p, (P c p).1 = p.1 := by
    rintro (l | d | v) p <;> rfl
  have hmem : ∀ c, ∀ p ∈ chartDomain c, P c p ∈ chartDomain c := by
    rintro (l | d | v) p hp
    · exact hp
    · rcases le_or_gt (9 / 10) ‖p.2‖ with h1 | h1
      · rwa [hPfix _ p h1]
      · refine Or.inl ⟨?_, ?_⟩
        · rw [hfst]
          exact abs_fst_lt_one_of_mem_chartDomain
            (Sum.inr (Sum.inl d) : Fin nl ⊕ Fin nd ⊕ Fin nn) hp
        · by_contra hn
          have h2 := hPsfix (Sum.inr (Sum.inl d)) (P (Sum.inr (Sum.inl d)) p)
            (le_trans (by norm_num) (not_lt.1 hn))
          rw [(P _).symm_apply_apply] at h2
          exact hn (by rw [← h2]; linarith)
    · exact hp
  have hmem' : ∀ c, ∀ p ∈ chartDomain c, (P c).symm p ∈ chartDomain c := by
    rintro (l | d | v) p hp
    · exact hp
    · rcases le_or_gt (9 / 10) ‖p.2‖ with h1 | h1
      · rwa [hPsfix _ p h1]
      · refine Or.inl ⟨?_, ?_⟩
        · rw [← hfst (Sum.inr (Sum.inl d)), (P _).apply_symm_apply]
          exact abs_fst_lt_one_of_mem_chartDomain
            (Sum.inr (Sum.inl d) : Fin nl ⊕ Fin nd ⊕ Fin nn) hp
        · by_contra hn
          have h2 := hPfix (Sum.inr (Sum.inl d)) ((P (Sum.inr (Sum.inl d))).symm p)
            (le_trans (by norm_num) (not_lt.1 hn))
          rw [(P _).apply_symm_apply] at h2
          exact hn (by rw [← h2]; linarith)
    · exact hp
  have hdisc : ∀ c, P c '' stdDisc = stdDisc := fun c => by
    have hin : ∀ (Q : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)),
        (∀ p, 9 / 10 ≤ ‖p.2‖ → Q.symm p = p) → (∀ p, (Q p).1 = p.1) →
          ∀ p ∈ stdDisc, Q p ∈ stdDisc := fun Q hQ hQ1 p hp => by
      rcases le_or_gt (9 / 10) ‖(Q p).2‖ with h1 | h1
      · have h2 := hQ (Q p) h1
        rw [Q.symm_apply_apply] at h2
        rwa [← h2]
      · exact ⟨(hQ1 p).trans hp.1, h1.le.trans (by norm_num), fun k =>
          ((Complex.re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul])).trans
            (h1.le.trans (by norm_num))⟩
    refine Subset.antisymm (image_subset_iff.2 (hin (P c) (hPsfix c) (hfst c))) fun p hp =>
      ⟨(P c).symm p, hin (P c).symm (hPfix c) (fun q => ?_) p hp, (P c).apply_symm_apply p⟩
    rw [← hfst c, (P c).apply_symm_apply]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  have hev : ∀ c, ∀ p ∈ chartDomain c, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) (P c p) :=
    fun c p hp => (h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds (hmem c p hp))
  refine ⟨fun c => χ c ∘ P c, ⟨fun c p hp => ?_, fun c p hp => ⟨(h2 c _ (hmem c p hp)).1, ?_⟩,
    fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_, fun c c' p p' hp hp' => ?_,
    fun l p hp => h8 l _ hp, fun v p hp => h9 v _ hp, fun d => ?_⟩, fun c => ?_,
    fun x t w hw => ?_, fun d => ?_⟩
  · exact ((hev c p hp).comp p (P c).contMDiff.contMDiffAt).contMDiffWithinAt
  · exact Manifold.Orientation.PreservesAt.comp (h2 c _ (hmem c p hp)).2 (hor c p)
      ((hev c p hp).mdifferentiableAt (by simp)) ((P c).contMDiff.mdifferentiableAt (by simp))
  · exact h3 l
  · rw [h4 d, image_comp, hdisc]
  · exact h5 v
  · rw [h6 x, image_comp]
    congr 1
    refine ((image_congr fun p hp => hPfix _ p ?_).trans (image_id' _)).symm
    obtain ⟨q, hq, rfl⟩ := hp
    exact (norm_slotRot_of_mem_stdOverlap _ (mem_stdOverlap_of_mem_stdBand hq)).le
  · show χ c (P c p) = χ c' (P c' p') ↔ _
    rw [h7 c c' _ _ (hmem c p hp) (hmem c' p' hp')]
    refine or_congr ⟨?_, ?_⟩ (exists_congr fun x => exists_congr fun y => and_congr_right
      fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun q => and_congr_right fun hq => ?_)
    · rintro ⟨rfl, e⟩
      exact ⟨rfl, (P c).injective e⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    have a1 := hPfix c _ (norm_slotRot_of_mem_stdOverlap (endSlot x) hq).le
    have a2 := hPfix c' _ (norm_slotRot_of_mem_stdOverlap (endSlot y)
      (stdOverlap_stdFlip_mem (twist (ends x).1) hq)).le
    exact ⟨fun ⟨e, e'⟩ => ⟨(P c).injective (e.trans a1.symm), (P c').injective (e'.trans a2.symm)⟩,
      fun ⟨e, e'⟩ => ⟨(congrArg (P c) e).trans a1, (congrArg (P c') e').trans a2⟩⟩
  · refine ⟨(F d).image (Θ d (-1)), fun ζ hζ => ?_, fun p hp => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hζ
      exact (crossing_lt hΘadd hΘ0 hΘim hrF d hu).trans (by norm_num)
    · exact crossing_iff hΘadd hΘ0 hFγ d p (hmem (Sum.inr (Sum.inl d)) p hp)
  · show (χ c ∘ P c) '' chartDomain c = _
    rw [image_comp]
    exact congrArg _ (Subset.antisymm (image_subset_iff.2 (hmem c)) fun p hp =>
      ⟨(P c).symm p, hmem' c p hp, (P c).apply_symm_apply p⟩)
  · show χ _ (P _ _) = _
    rw [hPfix]
    show 9 / 10 ≤ ‖slotDir _ * (stdTube (t, w)).2‖
    rw [norm_mul, norm_slotDir, one_mul]
    have h11 := norm_stdTube_snd_sub_one t
      (show -40 < w.re by linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1])
    have h12 := norm_sub_le (stdTube (t, w)).2 1
    rw [norm_one] at h12
    linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1]
  · refine ⟨(F d).image (Θ d (-1)), fun ζ hζ => ?_, fun p hp => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hζ
      exact (crossing_lt hΘadd hΘ0 hΘim hrF d hu).le
    · exact crossing_iff hΘadd hΘ0 hFγ d p (hmem (Sum.inr (Sum.inl d)) p hp)
where
  crossing_lt {Θ : Fin nd → ℝ → ℂ → ℂ} {F : Fin nd → Finset ℂ} {r : Fin nd → ℝ}
      (hadd : ∀ d s t z, Θ d (s + t) z = Θ d s (Θ d t z)) (h0 : ∀ d z, Θ d 0 z = z)
      (him : ∀ d, Θ d 1 '' ball 0 (2 / 5) = ball 0 (r d)) (hF : ∀ d, ∀ ζ ∈ F d, ‖ζ‖ < r d)
      (d : Fin nd) {u : ℂ} (hu : u ∈ F d) : ‖Θ d (-1) u‖ < 2 / 5 := by
    obtain ⟨z, hz, rfl⟩ : u ∈ Θ d 1 '' ball 0 (2 / 5) :=
      (him d).symm ▸ mem_ball_zero_iff.2 (hF d u hu)
    rw [← hadd, neg_add_cancel, h0]
    exact mem_ball_zero_iff.1 hz
  crossing_iff {Θ : Fin nd → ℝ → ℂ → ℂ} {F : Fin nd → Finset ℂ}
      (hadd : ∀ d s t z, Θ d (s + t) z = Θ d s (Θ d t z)) (h0 : ∀ d z, Θ d 0 z = z)
      (hFγ : ∀ d, ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F d)
      (d : Fin nd) (p : ℝ × ℂ) (hp : (p.1, Θ d 1 p.2) ∈ diskLeafDomain) :
      χ (Sum.inr (Sum.inl d)) (p.1, Θ d 1 p.2) ∈ γ ↔ p.2 ∈ (F d).image (Θ d (-1)) := by
    rw [hFγ d _ hp, Finset.mem_image]
    constructor
    · exact fun hm => ⟨_, hm, by rw [← hadd, neg_add_cancel, h0]⟩
    · rintro ⟨u, hu, e⟩
      show Θ d 1 p.2 ∈ F d
      rw [← e, ← hadd, add_neg_cancel, h0]
      exact hu

end Clasper

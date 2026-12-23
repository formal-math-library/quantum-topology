/-
The interior is no different off the boundary collars of immersed discs.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar
import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Equiv

/-!
# The interior off the boundary collars

The half collars of immersed discs reach the boundary of the manifold, so the interior is pushed
off them along the collars, towards the discs.  Hence the interior less the half collars has the
homotopy type of the interior.

## Main results

* `DiscEmbedding.IsCollared.nonempty_homotopyEquiv_interior`: the homotopy equivalence.
* `DiscEmbedding.IsCollared.isSimplyConnected_interior_diff_collarUnion`: simple connectivity.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- A map on a compact image is continuous if its composite is. -/
theorem continuousOn_image_of_isCompact {X Y Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {K : Set X} (hK : IsCompact K)
    {Φ : X → Y} (hΦ : ContinuousOn Φ K) {g : Y → Z} (hg : ContinuousOn (g ∘ Φ) K) :
    ContinuousOn g (Φ '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  refine ⟨Φ '' (K ∩ g ∘ Φ ⁻¹' t), ((hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed
    hK.isClosed ht) inter_subset_left).image_of_continuousOn (hΦ.mono inter_subset_left)).isClosed,
    ?_⟩
  refine Subset.antisymm ?_ fun y ⟨⟨x, hx, he⟩, hy⟩ => ⟨he ▸ hx.2, hy⟩
  rintro y ⟨hy, x, hx, rfl⟩
  exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩

/-- One over a half collar and zero beyond three quarters of its radius. -/
def collarWeight (δ : ℝ) (v : P₂) : ℝ := max 0 (min 1 (3 - 4 * ‖v‖ / δ))

/-- The push along the collars: at time one the half collar goes inside radius `1 - 3 δ / 4`. -/
def collarPush (δ t : ℝ) (p : P₂ × P₂) : P₂ × P₂ :=
  ((1 - t * collarWeight δ p.2 * max 0 (1 - (1 - 3 * δ / 4) / ‖p.1‖)) • p.1, p.2)

variable {δ t : ℝ} {p : P₂ × P₂}

/-- The weight lies between zero and one. -/
theorem collarWeight_mem_Icc (δ : ℝ) (v : P₂) : collarWeight δ v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The radius after the push. -/
theorem norm_collarPush (ht : t ∈ Icc (0 : ℝ) 1) (hδ1 : δ < 1) (hp : 0 < ‖p.1‖) :
    ‖(collarPush δ t p).1‖ =
      ‖p.1‖ - t * collarWeight δ p.2 * max 0 (‖p.1‖ - (1 - 3 * δ / 4)) := by
  have h1 : max 0 (1 - (1 - 3 * δ / 4) / ‖p.1‖) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg (by linarith) hp.le))
  have h2 : t * collarWeight δ p.2 ≤ 1 :=
    mul_le_one₀ ht.2 (collarWeight_mem_Icc δ p.2).1 (collarWeight_mem_Icc δ p.2).2
  have h3 : 0 ≤ 1 - t * collarWeight δ p.2 * max 0 (1 - (1 - 3 * δ / 4) / ‖p.1‖) :=
    sub_nonneg.2 (mul_le_one₀ h2 (le_max_left _ _) h1)
  rw [collarPush, norm_smul, Real.norm_of_nonneg h3, sub_mul, one_mul, mul_assoc,
    max_mul_of_nonneg _ _ hp.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']

/-- The push moves nothing outwards, nor inwards beyond radius `1 - 3 δ / 4`. -/
theorem norm_collarPush_mem (ht : t ∈ Icc (0 : ℝ) 1) (hδ1 : δ < 1) (hp : 0 < ‖p.1‖) :
    ‖(collarPush δ t p).1‖ ∈ Icc (min ‖p.1‖ (1 - 3 * δ / 4)) ‖p.1‖ := by
  rw [norm_collarPush ht hδ1 hp]
  have hw := collarWeight_mem_Icc δ p.2
  have h1 : 0 ≤ t * collarWeight δ p.2 := mul_nonneg ht.1 hw.1
  have h2 : t * collarWeight δ p.2 ≤ 1 := mul_le_one₀ ht.2 hw.1 hw.2
  refine ⟨?_, sub_le_self _ (mul_nonneg h1 (le_max_left _ _))⟩
  rcases le_total ‖p.1‖ (1 - 3 * δ / 4) with h | h
  · rw [max_eq_left (by linarith), mul_zero, sub_zero]
    exact min_le_left _ _
  · rw [max_eq_right (by linarith), min_eq_right h]
    nlinarith

/-- The collar is carried into itself. -/
theorem collarPush_mem_rimBlock (ht : t ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hp : p ∈ rimBlock δ) : collarPush δ t p ∈ rimBlock δ := by
  have h := norm_collarPush_mem ht hδ1 (show 0 < ‖p.1‖ by linarith [hp.1])
  exact ⟨(le_min hp.1 (by linarith)).trans h.1, h.2.trans hp.2.1, hp.2.2⟩

/-- At the rims of the collar nothing moves. -/
theorem collarPush_eq_self (hδ : 0 < δ) (hδ1 : δ < 1)
    (h : ‖p.1‖ = 1 - δ ∨ ‖p.2‖ = δ) : collarPush δ t p = p := by
  suffices t * collarWeight δ p.2 * max 0 (1 - (1 - 3 * δ / 4) / ‖p.1‖) = 0 by
    simp [collarPush, this]
  rcases h with h | h
  · rw [max_eq_left (a := (0 : ℝ)) (b := 1 - _) ?_, mul_zero]
    rw [sub_nonpos, one_le_div (by linarith)]
    linarith
  · rw [collarWeight, h, mul_div_cancel_right₀ _ hδ.ne', max_eq_left
      ((min_le_right _ _).trans (by norm_num)), mul_zero, zero_mul]

/-- The push is continuous on a collar. -/
theorem continuousOn_collarPush (hδ1 : δ < 1) :
    ContinuousOn (fun z : I × (P₂ × P₂) => collarPush δ z.1 z.2) (univ ×ˢ rimBlock δ) := by
  refine ContinuousOn.prodMk (ContinuousOn.fun_smul ?_ continuous_snd.fst.continuousOn)
    continuous_snd.snd.continuousOn
  refine continuousOn_const.sub (((continuous_subtype_val.comp continuous_fst).continuousOn.mul
    ?_).mul (continuousOn_const.sup (continuousOn_const.sub (continuousOn_const.div
      continuous_snd.fst.norm.continuousOn fun z hz => ?_))))
  · exact (continuous_const.sup (continuous_const.inf (continuous_const.sub
      ((continuous_const.mul continuous_snd.snd.norm).div_const δ)))).continuousOn
  · linarith [hz.2.1]

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : ι → P₂ → M} {F : ι → P₂ × P₂ → M}

open Classical in
/-- The push carried to the manifold. -/
def collarValue (F : ι → P₂ × P₂ → M) (δ t : ℝ) (y : M) : M :=
  if h : ∃ ip : ι × (P₂ × P₂), ip.2 ∈ rimBlock δ ∧ F ip.1 ip.2 = y then
    F h.choose.1 (collarPush δ t h.choose.2) else y

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- On a collar it is the push. -/
theorem IsCollared.collarValue_apply (h : IsCollared F δ) (t : ℝ) (i : ι) (hp : p ∈ rimBlock δ) :
    collarValue F δ t (F i p) = F i (collarPush δ t p) := by
  have hex : ∃ ip : ι × (P₂ × P₂), ip.2 ∈ rimBlock δ ∧ F ip.1 ip.2 = F i p := ⟨(i, p), hp, rfl⟩
  rw [collarValue, dif_pos hex]
  obtain ⟨h1, h2⟩ := h.eq_of_apply_eq _ _ _ hex.choose_spec.1 p hp.2.1 hp.2.2 hex.choose_spec.2
  rw [h1, h2]

/-- The image of an open set of the open disc and the fibre is open. -/
theorem isOpen_image_of_normalThickening {f : P₂ → M} {F : P₂ × P₂ → M}
    (hF : Manifold.IsNormalThickening f F) {U : Set (P₂ × P₂)} (hU : IsOpen U)
    (hsub : U ⊆ ball (0 : P₂) 1 ×ˢ univ) : IsOpen (F '' U) := by
  have hsub' : U ⊆ closedBall (0 : P₂) 1 ×ˢ univ :=
    hsub.trans (prod_mono ball_subset_closedBall subset_rfl)
  have hG : ContMDiffOn 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) ∞ F (closedBall (0 : P₂) 1 ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have hn : closedBall (0 : P₂) 1 ×ˢ (univ : Set P₂) ∈ 𝓝 p :=
    mem_of_superset (hU.mem_nhds hp) hsub'
  have hb : Bijective (mfderiv 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) F p) := by
    rw [← mfderivWithin_of_mem_nhds hn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.bijective_mfderivWithin p.1 (hsub' hp).1 p.2
  have hi : F p ∈ (𝓡∂ 4).interior M := by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
    intro h
    exact (mem_ball_zero_iff.1 (hsub hp).1).ne (mem_sphere_zero_iff_norm.1
      ((hF.mem_boundary_iff p.1 (hsub' hp).1 p.2).1 h))
  obtain ⟨e, hpe, hes, heq⟩ := exists_openPartialHomeomorph hU (hG.mono hsub') hp hb hi
  refine ⟨e.target, fun y hy => ⟨e.symm y, hes (e.map_target hy), ?_⟩, e.open_target,
    (heq hpe) ▸ e.map_source hpe⟩
  rw [← heq (e.map_target hy), e.right_inv hy]

variable [T2Space M] [Finite ι] (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
include hF

/-- The push is continuous on the interior and stays there. -/
theorem IsCollared.exists_push (h : IsCollared F δ) :
    ∃ G : C(I × ↥((𝓡∂ 4).interior M), ↥((𝓡∂ 4).interior M)),
      (∀ y, G (0, y) = y) ∧ (∀ y, (G (1, y) : M) ∉ collarUnion F δ) ∧
        ∀ (t : I) (y : ↥((𝓡∂ 4).interior M)), (y : M) ∉ collarUnion F δ → (G (t, y) : M) ∉ collarUnion F δ := by
  set O : Set (P₂ × P₂) := {p | ‖p.1‖ ∈ Ioo (1 - δ) 1 ∧ ‖p.2‖ < δ}
  have hOo : IsOpen O :=
    (isOpen_Ioo.preimage continuous_fst.norm).inter (isOpen_lt continuous_snd.norm continuous_const)
  have hint : ∀ i, ∀ p ∈ rimBlock δ, F i p ∈ (𝓡∂ 4).interior M ↔ ‖p.1‖ < 1 := fun i p hp => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff,
      show F i p = F i (p.1, p.2) from rfl,
      (hF i).mem_boundary_iff p.1 (mem_closedBall_zero_iff.2 hp.2.1) p.2, mem_sphere_zero_iff_norm]
    exact ⟨fun h => hp.2.1.lt_of_ne h, fun h => h.ne⟩
  -- off the open collars nothing moves
  have hfix : ∀ t (y : M), y ∈ (𝓡∂ 4).interior M → (∀ i, y ∉ F i '' O) →
      collarValue F δ t y = y := by
    intro t y hy hyO
    by_cases hex : ∃ ip : ι × (P₂ × P₂), ip.2 ∈ rimBlock δ ∧ F ip.1 ip.2 = y
    · obtain ⟨⟨i, p⟩, hp, rfl⟩ := hex
      rw [h.collarValue_apply t i hp, collarPush_eq_self h.pos h.lt_one]
      by_contra hne
      push Not at hne
      exact hyO i ⟨p, ⟨⟨hp.1.lt_of_ne hne.1.symm, (hint i p hp).1 hy⟩, hp.2.2.lt_of_ne hne.2⟩, rfl⟩
    · rw [collarValue, dif_neg hex]
  have hmem : ∀ (t : I) (y : ↥((𝓡∂ 4).interior M)),
      collarValue F δ t y ∈ (𝓡∂ 4).interior M := by
    rintro t ⟨y, hy⟩
    by_cases hex : ∃ ip : ι × (P₂ × P₂), ip.2 ∈ rimBlock δ ∧ F ip.1 ip.2 = y
    · obtain ⟨⟨i, p⟩, hp, rfl⟩ := hex
      show collarValue F δ t (F i p) ∈ _
      rw [h.collarValue_apply t i hp, hint i _ (collarPush_mem_rimBlock t.2 h.pos h.lt_one hp)]
      exact (norm_collarPush_mem t.2 h.lt_one
        (show 0 < ‖p.1‖ by linarith [hp.1, h.lt_one])).2.trans_lt ((hint i p hp).1 hy)
    · rwa [collarValue, dif_neg hex]
  -- continuity on the collars and off them
  let C : Option ι → Set (I × ↥((𝓡∂ 4).interior M)) := fun o => o.elim
    {z | ∀ i, (z.2 : M) ∉ F i '' O} fun i => {z | (z.2 : M) ∈ F i '' rimBlock δ}
  have hcont : Continuous fun z : I × ↥((𝓡∂ 4).interior M) => collarValue F δ z.1 z.2 := by
    refine (locallyFinite_of_finite C).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      by_cases hz : ∀ i, (z.2 : M) ∉ F i '' O
      · exact ⟨none, hz⟩
      · push Not at hz
        obtain ⟨i, p, hp, he⟩ := hz
        exact ⟨some i, p, ⟨hp.1.1.le, hp.1.2.le, hp.2.le⟩, he⟩
    · have hval : Continuous fun z : I × ↥((𝓡∂ 4).interior M) => (z.2 : M) := by fun_prop
      rintro (_ | i)
      · show IsClosed {z : I × ↥((𝓡∂ 4).interior M) | ∀ i, (z.2 : M) ∉ F i '' O}
        rw [show {z : I × ↥((𝓡∂ 4).interior M) | ∀ i, (z.2 : M) ∉ F i '' O} =
          (fun z => (z.2 : M)) ⁻¹' (⋃ i, F i '' O)ᶜ from Set.ext fun z => by simp]
        exact (isOpen_iUnion fun i => isOpen_image_of_normalThickening (hF i) hOo fun p hp =>
          ⟨mem_ball_zero_iff.2 hp.1.2, mem_univ _⟩).isClosed_compl.preimage hval
      · exact (((isCompact_rimBlock δ).image_of_continuousOn
          ((hF i).contMDiffOn.continuousOn.mono fun _ hp =>
            ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_univ _⟩)).isClosed).preimage hval
    · rintro (_ | i)
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr
          fun z hz => hfix _ _ z.2.2 hz
      · have hFc : ContinuousOn (F i) (rimBlock δ) :=
          (hF i).contMDiffOn.continuousOn.mono fun _ hp =>
            ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_univ _⟩
        have hc : ContinuousOn (fun z : I × M => collarValue F δ z.1 z.2)
            ((fun z : I × (P₂ × P₂) => (z.1, F i z.2)) '' (univ ×ˢ rimBlock δ)) := by
          refine continuousOn_image_of_isCompact (isCompact_univ.prod (isCompact_rimBlock δ))
            (continuousOn_fst.prodMk (hFc.comp continuousOn_snd fun z hz => hz.2)) ?_
          refine (hFc.comp (continuousOn_collarPush h.lt_one) fun z hz =>
            collarPush_mem_rimBlock z.1.2 h.pos h.lt_one hz.2).congr fun z hz =>
              h.collarValue_apply _ i hz.2
        exact hc.comp (f := fun z : I × ↥((𝓡∂ 4).interior M) => (z.1, (z.2 : M)))
          (by fun_prop : Continuous _).continuousOn fun z ⟨p, hp, he⟩ =>
            ⟨(z.1, p), ⟨mem_univ _, hp⟩, Prod.ext rfl he⟩
  refine ⟨⟨fun z => ⟨collarValue F δ z.1 z.2, hmem z.1 z.2⟩, hcont.subtype_mk _⟩,
    fun y => Subtype.ext ?_, fun y => ?_, fun t y hy => ?_⟩
  · show collarValue F δ ((0 : I) : ℝ) y = y
    by_cases hex : ∃ ip : ι × (P₂ × P₂), ip.2 ∈ rimBlock δ ∧ F ip.1 ip.2 = (y : M)
    · obtain ⟨⟨i, p⟩, hp, he⟩ := hex
      rw [← he, h.collarValue_apply _ i hp]
      simp [collarPush]
    · rw [collarValue, dif_neg hex]
  all_goals
    intro hY
    obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hY
    simp only [ContinuousMap.coe_mk] at he
  · by_cases hex : ∃ ip : ι × (P₂ × P₂), ip.2 ∈ rimBlock δ ∧ F ip.1 ip.2 = (y : M)
    · obtain ⟨⟨i, p⟩, hp, hpy⟩ := hex
      dsimp only at hp hpy
      rw [← hpy, h.collarValue_apply _ i hp] at he
      obtain ⟨rfl, hqp⟩ := h.eq_of_apply_eq j i q (rimBlock_half_subset h.pos.le hq) _
        (collarPush_mem_rimBlock (right_mem_Icc.2 zero_le_one) h.pos h.lt_one hp).2.1 hp.2.2 he
      have hp0 : 0 < ‖p.1‖ := by linarith [hp.1, h.lt_one]
      have hn : ‖(collarPush δ ((1 : I) : ℝ) p).1‖ ≤ 1 - 3 * δ / 4 := by
        have hv : collarWeight δ p.2 = 1 := by
          have h2 : ‖p.2‖ ≤ δ / 2 := by
            have h3 := hq.2.2
            rw [hqp] at h3
            exact h3
          have h4 : 4 * ‖p.2‖ / δ ≤ 2 := by rw [div_le_iff₀ h.pos]; linarith
          rw [collarWeight, min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [norm_collarPush (1 : I).2 h.lt_one hp0, hv]
        simp only [Set.Icc.coe_one, mul_one, one_mul]
        linarith [le_max_right (0 : ℝ) (‖p.1‖ - (1 - 3 * δ / 4))]
      simp only [Set.Icc.coe_one] at hn hqp
      rw [← hqp] at hn
      linarith [hq.1, h.pos]
    · rw [collarValue, dif_neg hex] at he
      exact hex ⟨(j, q), rimBlock_half_subset h.pos.le hq, he⟩
  · by_cases hex : ∃ ip : ι × (P₂ × P₂), ip.2 ∈ rimBlock δ ∧ F ip.1 ip.2 = (y : M)
    · obtain ⟨⟨i, p⟩, hp, hpy⟩ := hex
      dsimp only at hp hpy
      rw [← hpy, h.collarValue_apply _ i hp] at he
      obtain ⟨rfl, hqp⟩ := h.eq_of_apply_eq j i q (rimBlock_half_subset h.pos.le hq) _
        (collarPush_mem_rimBlock t.2 h.pos h.lt_one hp).2.1 hp.2.2 he
      have hn := (norm_collarPush_mem t.2 h.lt_one
        (show 0 < ‖p.1‖ by linarith [hp.1, h.lt_one])).2
      have h1 := hq.1
      have h2 := hq.2.2
      rw [hqp] at h1 h2
      exact hy (mem_iUnion.2 ⟨j, p, ⟨h1.trans hn, hp.2.1, h2⟩, hpy⟩)
    · rw [collarValue, dif_neg hex] at he
      exact hy (mem_iUnion.2 ⟨j, q, hq, he⟩)

/-- **The interior less the half collars has the homotopy type of the interior.** -/
theorem IsCollared.nonempty_homotopyEquiv_interior (h : IsCollared F δ) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥((𝓡∂ 4).interior M \ collarUnion F δ)
      ↥((𝓡∂ 4).interior M)) := by
  obtain ⟨G, h0, h1, ht⟩ := h.exists_push hF
  refine ⟨⟨⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩,
    ⟨fun y => ⟨G (1, y), (G (1, y)).2, h1 y⟩, by fun_prop⟩, ?_, ?_⟩⟩
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun z => ⟨G (z.1, Set.inclusion sdiff_subset z.2),
        (G _).2, ht z.1 _ z.2.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y => Subtype.ext (congrArg Subtype.val (h0 _) :)
      map_one_left := fun y => rfl }⟩
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := fun y => h0 y
      map_one_left := fun y => rfl }⟩

/-- **Simple connectivity survives the collars.** -/
theorem IsCollared.isSimplyConnected_interior_diff_collarUnion (h : IsCollared F δ)
    (hM : IsSimplyConnected ((𝓡∂ 4).interior M)) :
    IsSimplyConnected ((𝓡∂ 4).interior M \ collarUnion F δ) := by
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv_interior hF
  have := hM.simplyConnectedSpace
  exact e.simplyConnectedSpace

end DiscEmbedding

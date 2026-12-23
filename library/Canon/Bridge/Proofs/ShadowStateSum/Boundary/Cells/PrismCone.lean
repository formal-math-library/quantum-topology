/-
A prism over a ball as the cone over it.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Prisms and cones

Scaling along the rays from the centre of the base carries the prism over a ball onto the cone
over it, fixing the base and carrying the side and the top onto the side.  Maps which agree where
closed pieces meet are glued.

## Main results

* `Canon.ShadowRow.bijOn_prismScale`: the scaling.
* `Canon.ShadowRow.continuousOn_coneMap`: the cone over a parametrised set.
* `Canon.ShadowRow.exists_glue_pieces`: the gluing.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon.ShadowRow

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The prism over the unit ball. -/
def prism (F : Type*) [NormedAddCommGroup F] : Set (F × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- The cone over the unit ball. -/
def coneModel (F : Type*) [NormedAddCommGroup F] : Set (F × ℝ) :=
  {p | ‖p.1‖ + p.2 ≤ 1 ∧ 0 ≤ p.2}

/-- The scaling along the rays from the centre of the base. -/
def prismScale (p : F × ℝ) : F × ℝ :=
  (max ‖p.1‖ p.2 / (‖p.1‖ + p.2)) • p

/-- The inverse scaling. -/
def coneScale (p : F × ℝ) : F × ℝ :=
  ((‖p.1‖ + p.2) / max ‖p.1‖ p.2) • p

/-- The point over `p` of the cone over the set parametrised by `φ`, the apex at the origin. -/
def coneMap (φ : F → G) (p : F × ℝ) : G :=
  (1 - p.2) • φ ((1 - p.2)⁻¹ • p.1)

omit [NormedSpace ℝ F] in
/-- Off the centre the two measures of a point over the base are positive. -/
theorem pos_of_ne_zero {p : F × ℝ} (hp : p ≠ 0) (h2 : 0 ≤ p.2) :
    0 < ‖p.1‖ + p.2 ∧ 0 < max ‖p.1‖ p.2 := by
  rcases h2.lt_or_eq with h | h
  · exact ⟨by positivity, lt_max_of_lt_right h⟩
  · have : p.1 ≠ 0 := fun e ↦ hp (Prod.ext e h.symm)
    have := norm_pos_iff.2 this
    exact ⟨by linarith, lt_max_of_lt_left this⟩

/-- Bounded multiples of the point, continuous off the centre, are continuous. -/
theorem continuousOn_smul_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {r : H → ℝ}
    {s : Set H} {C : ℝ} (hr : ∀ p ∈ s, p ≠ 0 → ContinuousWithinAt r s p)
    (hC : ∀ p ∈ s, |r p| ≤ C) : ContinuousOn (fun p ↦ r p • p) s := fun p hp ↦ by
  rcases eq_or_ne p 0 with rfl | h
  · rw [ContinuousWithinAt, smul_zero]
    refine squeeze_zero_norm' (a := fun q ↦ C * ‖q‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC q hq) (norm_nonneg q)
    · exact ((continuous_const.mul continuous_norm).tendsto' (0 : H) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
  · exact (hr p hp h).smul continuousWithinAt_id

/-- The scaling is continuous on the prism. -/
theorem continuousOn_prismScale : ContinuousOn prismScale (prism F) := by
  refine continuousOn_smul_self (r := fun p : F × ℝ ↦ max ‖p.1‖ p.2 / (‖p.1‖ + p.2)) (C := 1)
    (fun p hp h ↦ ?_) fun p hp ↦ ?_
  · exact ContinuousAt.continuousWithinAt
      (ContinuousAt.div (by fun_prop) (by fun_prop) (pos_of_ne_zero h hp.2.1).1.ne')
  · have := norm_nonneg p.1
    have := hp.2.1
    rw [abs_of_nonneg (div_nonneg (le_max_of_le_left (norm_nonneg _)) (by linarith))]
    exact div_le_one_of_le₀ (max_le (by linarith) (by linarith)) (by linarith)

/-- The values of the scaling. -/
theorem prismScale_spec {p : F × ℝ} (h2 : 0 ≤ p.2) :
    ‖(prismScale p).1‖ + (prismScale p).2 = max ‖p.1‖ p.2 ∧ 0 ≤ (prismScale p).2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [prismScale]
  obtain ⟨ha, hm⟩ := pos_of_ne_zero hp h2
  have hr : 0 ≤ max ‖p.1‖ p.2 / (‖p.1‖ + p.2) := by positivity
  refine ⟨?_, mul_nonneg hr h2⟩
  simp only [prismScale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr, ← mul_add, div_mul_cancel₀ _ ha.ne']

/-- The values of the inverse scaling. -/
theorem coneScale_spec {p : F × ℝ} (h2 : 0 ≤ p.2) :
    max ‖(coneScale p).1‖ (coneScale p).2 = ‖p.1‖ + p.2 ∧ 0 ≤ (coneScale p).2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [coneScale]
  obtain ⟨ha, hm⟩ := pos_of_ne_zero hp h2
  have hr : 0 ≤ (‖p.1‖ + p.2) / max ‖p.1‖ p.2 := by positivity
  refine ⟨?_, mul_nonneg hr h2⟩
  simp only [coneScale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr, ← mul_max_of_nonneg _ _ hr, div_mul_cancel₀ _ hm.ne']

/-- The scalings are inverse to each other. -/
theorem coneScale_prismScale {p : F × ℝ} (h2 : 0 ≤ p.2) : coneScale (prismScale p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [coneScale, prismScale]
  obtain ⟨ha, hm⟩ := pos_of_ne_zero hp h2
  have hr : 0 ≤ max ‖p.1‖ p.2 / (‖p.1‖ + p.2) := by positivity
  simp only [coneScale, prismScale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr, ← mul_add, ← mul_max_of_nonneg _ _ hr, smul_smul]
  rw [show _ * _ = (1 : ℝ) by field_simp, one_smul]

/-- The scalings are inverse to each other. -/
theorem prismScale_coneScale {p : F × ℝ} (h2 : 0 ≤ p.2) : prismScale (coneScale p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [coneScale, prismScale]
  obtain ⟨ha, hm⟩ := pos_of_ne_zero hp h2
  have hr : 0 ≤ (‖p.1‖ + p.2) / max ‖p.1‖ p.2 := by positivity
  simp only [coneScale, prismScale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr, ← mul_add, ← mul_max_of_nonneg _ _ hr, smul_smul]
  rw [show _ * _ = (1 : ℝ) by field_simp, one_smul]

/-- **The prism over a ball is carried onto the cone over it.**  The base is fixed, and the side
and the top go onto the side. -/
theorem bijOn_prismScale :
    BijOn prismScale (prism F) (coneModel F) ∧ (∀ x : F, prismScale (x, 0) = (x, 0)) ∧
      ∀ p ∈ prism F, (‖(prismScale p).1‖ + (prismScale p).2 = 1 ↔ ‖p.1‖ = 1 ∨ p.2 = 1) := by
  refine ⟨InvOn.bijOn (f' := coneScale) ⟨fun p hp ↦ coneScale_prismScale hp.2.1,
    fun p hp ↦ prismScale_coneScale hp.2⟩ (fun p hp ↦ ?_) fun p hp ↦ ?_, fun x ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨h, h2⟩ := prismScale_spec hp.2.1
    exact ⟨h ▸ max_le hp.1 hp.2.2, h2⟩
  · obtain ⟨h, h2⟩ := coneScale_spec hp.2
    exact ⟨(le_max_left _ _).trans (h ▸ hp.1), h2, (le_max_right _ _).trans (h ▸ hp.1)⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [prismScale, Prod.ext_iff]
    · simp [prismScale, hx]
  · rw [(prismScale_spec hp.2.1).1]
    constructor
    · intro h
      rcases max_choice ‖p.1‖ p.2 with e | e
      · exact .inl (e.symm.trans h)
      · exact .inr (e.symm.trans h)
    · rintro (h | h)
      · exact le_antisymm (max_le hp.1 hp.2.2) (h.symm.le.trans (le_max_left _ _))
      · exact le_antisymm (max_le hp.1 hp.2.2) (h.symm.le.trans (le_max_right _ _))

/-- Over the cone the base point lies in the ball. -/
theorem norm_base_le {p : F × ℝ} (hp : p ∈ coneModel F) : ‖(1 - p.2)⁻¹ • p.1‖ ≤ 1 := by
  have hy : 0 ≤ 1 - p.2 := by linarith [hp.1, norm_nonneg p.1]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hy, inv_mul_eq_div]
  exact div_le_one_of_le₀ (by linarith [hp.1]) hy

/-- The cone over a parametrised set is continuous, at the apex too. -/
theorem continuousOn_coneMap [FiniteDimensional ℝ F] {φ : F → G}
    (hφ : ContinuousOn φ (closedBall 0 1)) : ContinuousOn (coneMap φ) (coneModel F) := fun p hp ↦ by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : F) 1).exists_bound_of_continuousOn hφ
  rcases eq_or_ne p.2 1 with h | h
  · have h0 : coneMap φ p = 0 := by simp [coneMap, h]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun q : F × ℝ ↦ |1 - q.2| * C) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [coneMap, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (hC _ (mem_closedBall_zero_iff.2 (norm_base_le hq))) (abs_nonneg _)
    · exact (Continuous.tendsto' (by fun_prop) p 0 (by simp [h])).mono_left nhdsWithin_le_nhds
  · have h1 : 1 - p.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have hb : ContinuousWithinAt (fun q : F × ℝ ↦ (1 - q.2)⁻¹ • q.1)
        (coneModel F) p :=
      (((continuous_const.sub continuous_snd).continuousAt.inv₀ h1).smul
        continuous_fst.continuousAt).continuousWithinAt
    have hφ' : ContinuousWithinAt (fun q : F × ℝ ↦ φ ((1 - q.2)⁻¹ • q.1)) (coneModel F) p :=
      (hφ _ (mem_closedBall_zero_iff.2 (norm_base_le hp))).comp (f := fun q : F × ℝ ↦
        (1 - q.2)⁻¹ • q.1) hb fun q hq ↦ mem_closedBall_zero_iff.2 (norm_base_le hq)
    exact (continuousWithinAt_const.sub continuous_snd.continuousWithinAt).smul hφ'

/-- A map is continuous on a compact image when its composite with the parametrisation is. -/
theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {Φ : X → Y} {g : Y → Z} {D : Set X} (hD : IsCompact D)
    (hΦ : ContinuousOn Φ D) (h : ContinuousOn (g ∘ Φ) D) : ContinuousOn g (Φ '' D) := by
  refine continuousOn_iff_isClosed.2 fun t ht ↦ ?_
  obtain ⟨u, hu, hut⟩ := continuousOn_iff_isClosed.1 h t ht
  refine ⟨Φ '' (D ∩ u), ((hD.inter_right hu).image_of_continuousOn
    (hΦ.mono inter_subset_left)).isClosed, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨hxt, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, (hut.subset ⟨hxt, hx⟩).1⟩, rfl⟩, x, hx, rfl⟩
  · rintro _ ⟨⟨x, ⟨hx, hxu⟩, rfl⟩, -⟩
    exact ⟨(hut.superset ⟨hxu, hx⟩).1, x, hx, rfl⟩

variable {X ι : Type*} [TopologicalSpace X] {B : Set X} {I : Finset ι} {S T : ι → Set X}
  {g : ι → X → X}

/-- **Gluing.**  Maps of closed pieces which meet only in a set that they fix make a bijection,
carrying one predicate to another as soon as each of them does. -/
theorem exists_glue_pieces (hB : IsClosed B) (hS : ∀ i ∈ I, IsClosed (S i))
    (hSS : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → S i ∩ S j ⊆ B)
    (hTT : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → T i ∩ T j ⊆ B)
    (hTS : ∀ i ∈ I, T i ∩ B ⊆ S i)
    (hg : ∀ i ∈ I, ContinuousOn (g i) (S i) ∧ BijOn (g i) (S i) (T i) ∧
      ∀ y ∈ S i ∩ B, g i y = y)
    {P Q : X → Prop} (hP : ∀ y ∈ B, P y ↔ Q y) (hgP : ∀ i ∈ I, ∀ y ∈ S i, P y ↔ Q (g i y)) :
    ∃ G : X → X, ContinuousOn G (B ∪ ⋃ i ∈ I, S i) ∧
      BijOn G (B ∪ ⋃ i ∈ I, S i) (B ∪ ⋃ i ∈ I, T i) ∧
        ∀ y ∈ B ∪ ⋃ i ∈ I, S i, P y ↔ Q (G y) := by
  classical
  let G : X → X := fun y ↦
    if y ∈ B then y else if h : ∃ i ∈ I, y ∈ S i then g h.choose y else y
  have hGB : ∀ y ∈ B, G y = y := fun y hy ↦ if_pos hy
  have hGS : ∀ i ∈ I, ∀ y ∈ S i, G y = g i y := fun i hi y hy ↦ by
    by_cases hyB : y ∈ B
    · rw [hGB y hyB, (hg i hi).2.2 y ⟨hy, hyB⟩]
    · have h : ∃ i ∈ I, y ∈ S i := ⟨i, hi, hy⟩
      simp only [G, if_neg hyB, dif_pos h]
      obtain rfl : h.choose = i := by_contra fun hne ↦
        hyB (hSS _ h.choose_spec.1 i hi hne ⟨h.choose_spec.2, hy⟩)
      rfl
  refine ⟨G, ?_, ⟨fun y hy ↦ ?_, fun y hy z hz he ↦ ?_, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · refine ContinuousOn.union_of_isClosed (continuousOn_id.congr hGB) ?_ hB
      (isClosed_biUnion_finset hS)
    have : ∀ J : Finset ι, J ⊆ I → ContinuousOn G (⋃ i ∈ J, S i) := fun J hJ ↦ by
      induction J using Finset.induction_on with
      | empty => simp
      | insert a J _ ih =>
        rw [Finset.set_biUnion_insert]
        rw [Finset.insert_subset_iff] at hJ
        exact ((hg a hJ.1).1.congr (hGS a hJ.1)).union_of_isClosed (ih hJ.2) (hS a hJ.1)
          (isClosed_biUnion_finset fun i hi ↦ hS i (hJ.2 hi))
    exact this I subset_rfl
  · rcases hy with hy | hy
    · exact .inl (by rwa [hGB y hy])
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
      exact .inr (mem_biUnion hi (hGS i hi y hyi ▸ (hg i hi).2.1.mapsTo hyi))
  · -- a point with image in the fixed set is fixed
    have hfix : ∀ y ∈ B ∪ ⋃ i ∈ I, S i, G y ∈ B → y ∈ B := fun y hy hG ↦ by
      rcases hy with hy | hy
      · exact hy
      · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
        rw [hGS i hi y hyi] at hG
        have hmem : g i y ∈ S i := hTS i hi ⟨(hg i hi).2.1.mapsTo hyi, hG⟩
        rw [← (hg i hi).2.1.injOn hmem hyi ((hg i hi).2.2 _ ⟨hmem, hG⟩)]
        exact hG
    by_cases hyB : y ∈ B
    · have hzB := hfix z hz (by rwa [← he, hGB y hyB])
      rwa [hGB y hyB, hGB z hzB] at he
    have hzB : z ∉ B := fun h ↦ hyB (hfix y hy (by rwa [he, hGB z h]))
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hy.resolve_left hyB)
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (hz.resolve_left hzB)
    rw [hGS i hi y hyi, hGS j hj z hzj] at he
    obtain rfl : i = j := by
      by_contra hne
      exact hyB (hfix y hy (hGS i hi y hyi ▸
        hTT i hi j hj hne ⟨(hg i hi).2.1.mapsTo hyi, he ▸ (hg j hj).2.1.mapsTo hzj⟩))
    exact (hg i hi).2.1.injOn hyi hzj he
  · rcases hz with hz | hz
    · exact ⟨z, .inl hz, hGB z hz⟩
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
      obtain ⟨y, hy, rfl⟩ := (hg i hi).2.1.surjOn hzi
      exact ⟨y, .inr (mem_biUnion hi hy), hGS i hi y hy⟩
  · rcases hy with hy | hy
    · rw [hGB y hy]
      exact hP y hy
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
      rw [hGS i hi y hyi]
      exact hgP i hi y hyi

end Canon.ShadowRow

end

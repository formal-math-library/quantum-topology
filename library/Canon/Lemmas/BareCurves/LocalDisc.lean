/-
Curves near a disc are discs.
-/
import Canon.Lemmas.BareCurves.LocalModel

/-!
# Curves near a disc

A curve on a part of a surface is a disc, or a half-disc, near the first axis if it is one near its
boundary.

## Main results

* `BareCurves.exists_disc_of_ring`
-/

open Complex Filter HolderDbar Manifold Metric Set Topology
open FurtherProofs.OoguriVafa
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {H : Set ℂ} {J : Along → Along →L[ℝ] Along} {ε δ : ℝ} {O Q : Set S} {g : S → Along} {t : S → ℂ}
  {v w : ℂ → Along} {k : ℂ → ℂ} {J' : Along → Along →L[ℝ] Along} {U : Set Along} {V : ℂ → Along}
  {χ : ℂ → Fin 2 → ℂ} {l : ℂ → ℂ}

/-- The derivatives of the inverse of the first coordinate. -/
theorem IsAxisMap.partialDeriv_inv (hV : IsAxisMap H δ V l) {p : S}
    (ht : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) t p) (h : ∀ᶠ q in 𝓝 p, t q ∈ H) (j : Fin 2) :
    partialDeriv t j p = (fderiv ℝ V (l (t p)) (partialDeriv (fun q => l (t q)) j p)).1 := by
  have h1 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => l (t q)) p :=
    (hV.contDiff_inv.differentiable (by simp) _).mdifferentiableAt.comp p ht
  have h2 : t =ᶠ[𝓝 p] fun q => (V (l (t q))).1 := h.mono fun q hq => (hV.fst_inv _ hq).symm
  have h3 := ((hV.contDiff.differentiable (by simp)) (l (t p))).hasFDerivAt.fst
  have h4 := partialDeriv_comp_fderiv (f := fun q => l (t q)) h3.differentiableAt h1 j
  rw [h3.fderiv] at h4
  refine Eq.trans ?_ h4
  rw [partialDeriv, h2.mfderiv_eq]
  rfl

/-- The derivative of the inverse of the first coordinate is bounded. -/
theorem IsAxisMap.norm_fderiv_inv_le (hH : IsHalf H) (hV : IsAxisMap H δ V l) (hδ : δ ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ H) : ‖fderiv ℝ l z‖ ≤ 2 := by
  have h1 := (((hV.contDiff.differentiable (by simp)) (l z)).hasFDerivAt.fst).comp z
    ((hV.contDiff_inv.differentiable (by simp)) z).hasFDerivAt
  have h2 := (hH.uniqueDiffOn z hz).eq h1.hasFDerivWithinAt
    ((hasFDerivWithinAt_id z H).congr (fun y hy => hV.fst_inv y hy) (hV.fst_inv z hz))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun a => ?_
  have h3 : (fderiv ℝ V (l z) (fderiv ℝ l z a)).1 = a := DFunLike.congr_fun h2 a
  have h4 := (norm_fst_le _).trans (ContinuousLinearMap.le_of_opNorm_le _
    (hV.norm_fderiv_sub_le _ (hV.inv_mem _ hz)) (fderiv ℝ l z a))
  have h5 : ((fderiv ℝ V (l z) - .inl ℝ ℂ (Fin 2 → ℂ)) (fderiv ℝ l z a)).1 =
      a - fderiv ℝ l z a := by simp [h3]
  rw [h5] at h4
  have h6 := norm_sub_norm_le (fderiv ℝ l z a) a
  rw [norm_sub_rev] at h6
  nlinarith [norm_nonneg (fderiv ℝ l z a)]

/-- The inverse of the first coordinate of the model is holomorphic away from zero. -/
theorem IsDiscModel.partialDeriv_inv_eq (m : IsDiscModel J H δ v w k J' U V χ l) (hδ : δ < 1)
    {p : S} (ht : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) t p) (h : ∀ᶠ q in 𝓝 p, t q ∈ H)
    (h1 : 1 / 2 ≤ ‖t p‖) (hd : partialDeriv t 0 p = I * partialDeriv t 1 p) :
    partialDeriv (fun q => l (t q)) 0 p = I * partialDeriv (fun q => l (t q)) 1 p := by
  have h2 := h.self_of_nhds
  have h3 := m.curve.inv_mem _ h2
  have h4 := m.isGlobalCurve.fderiv_I_mul _ h3 (partialDeriv (fun q => l (t q)) 1 p)
  rw [m.isLocalised.eq_smul _ (h1.trans_eq (congrArg _ (m.curve.fst_inv _ h2).symm))] at h4
  refine eq_of_sub_eq_zero (eq_zero_of_fst hδ (m.curve.norm_fderiv_sub_le _ h3) ?_)
  rw [m.curve.partialDeriv_inv ht h, m.curve.partialDeriv_inv ht h] at hd
  rw [map_sub, h4, Prod.fst_sub, hd]
  exact sub_self _

open Classical in
/-- The projection of the curve to the first axis: over the ring it is `t`. -/
def glueCoord (Q : Set S) (g : S → Along) (t : S → ℂ) (w : ℂ → Along) (k : ℂ → ℂ) (p : S) : ℂ :=
  if p ∈ Q ∧ 1 / 2 < ‖t p‖ then t p else (axisCoord w k (g p)).1

open Classical in
/-- The curve as a map of the disc. -/
def glueMap (v w V : ℂ → Along) (l : ℂ → ℂ) (z : ℂ) : Along :=
  if ‖z‖ ≤ 3 / 4 then w z + (0, (V (l z)).2) else v z

namespace IsNearDisc

variable [BorderedRiemannSurface S] [CompactSpace S] (h : IsNearDisc J H ε O Q g t v)
  (hH : IsHalf H) (hJ : IsNearStandard J (1 / 100)) (hδ : δ ≤ 1 / 400) (hε : ε ≤ 1 / 400)
  (m : IsDiscModel J H δ v w k J' U V χ l)
include h m

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- Over the ring the coordinates along `w` are those of the ring. -/
theorem axisCoord_eq {p : S} (hp : p ∈ Q) (h1 : 5 / 16 ≤ ‖t p‖) (h2 : ‖t p‖ ≤ 7 / 8) :
    axisCoord w k (g p) = (t p, 0) := by
  have h3 := (h.bijOn.mapsTo hp).1
  rw [h.eq_curve p hp, ← m.eq_curve _ h3 h1 h2, m.coord.axisCoord_apply h3]

omit [BorderedRiemannSurface S] [CompactSpace S] in
theorem glueCoord_eq {p : S} (hp : p ∈ Q) (h1 : 5 / 16 ≤ ‖t p‖) : glueCoord Q g t w k p = t p := by
  rw [glueCoord]
  split_ifs with h2
  · rfl
  · rw [h.axisCoord_eq m hp h1 ((not_lt.1 fun h3 => h2 ⟨hp, h3⟩).trans (by norm_num))]

omit [BorderedRiemannSurface S] [CompactSpace S] in
theorem glueCoord_eq_fst {p : S} (hp : p ∈ Q → ‖t p‖ ≤ 7 / 8) :
    glueCoord Q g t w k p = (axisCoord w k (g p)).1 := by
  rw [glueCoord]
  split_ifs with h2
  · rw [h.axisCoord_eq m h2.1 (by linarith) (hp h2.1)]
  · rfl

include hH hJ hδ hε

/-- Off the ring the projection is small. -/
theorem glueCoord_small {p : S} (hp : p ∈ O) (h1 : ¬ (p ∈ Q ∧ 5 / 16 ≤ ‖t p‖)) :
    glueCoord Q g t w k p ∈ H ∧ ‖glueCoord Q g t w k p‖ ≤ 11 / 32 := by
  have h2 (hpQ : p ∈ Q) : ‖t p‖ < 5 / 16 := not_le.1 fun h2 => h1 ⟨hpQ, h2⟩
  have h3 := h.fst_mem hH hJ m.coord m.eq_curve hδ hε hp fun hpQ => (h2 hpQ).trans (by norm_num)
  have h4 := (h.eq_or_norm_le m.eq_curve hp fun hpQ =>
    ((h2 hpQ).trans (by norm_num)).le).resolve_left fun h4 => h1 ⟨h4.1, h4.2.1⟩
  rw [h.glueCoord_eq_fst m fun hpQ => ((h2 hpQ).trans (by norm_num)).le]
  exact ⟨m.coord.inv_mem _ h3, by linarith [m.coord.norm_axisCoord_le h3]⟩

theorem glueCoord_mem {p : S} (hp : p ∈ O) : glueCoord Q g t w k p ∈ H ∩ ball 0 1 := by
  by_cases h1 : p ∈ Q ∧ 5 / 16 ≤ ‖t p‖
  · rw [h.glueCoord_eq m h1.1 h1.2]
    exact ⟨(h.bijOn.mapsTo h1.1).1, mem_ball_zero_iff.2 (h.bijOn.mapsTo h1.1).2.2⟩
  · obtain ⟨h2, h3⟩ := h.glueCoord_small hH hJ hδ hε m hp h1
    exact ⟨h2, mem_ball_zero_iff.2 (h3.trans_lt (by norm_num))⟩

omit [BorderedRiemannSurface S] [CompactSpace S] hH hJ hδ in
/-- The projection near a point. -/
theorem glueCoord_eventuallyEq {p : S} (hp : p ∈ O) :
    ((p ∈ Q → ‖t p‖ < 7 / 8) ∧ glueCoord Q g t w k =ᶠ[𝓝 p] fun q => (axisCoord w k (g q)).1) ∨
      p ∈ Q ∧ 7 / 8 ≤ ‖t p‖ ∧ glueCoord Q g t w k =ᶠ[𝓝 p] t := by
  by_cases h1 : p ∈ Q → ‖t p‖ < 7 / 8
  · refine .inl ⟨h1, ?_⟩
    filter_upwards [(h.isOpen_inner hε (r := 7 / 8) (by norm_num)).mem_nhds ⟨hp, h1⟩] with q hq
      using h.glueCoord_eq_fst m fun hqQ => (hq.2 hqQ).le
  · obtain ⟨h2, h3⟩ := Classical.not_imp.1 h1
    refine .inr ⟨h2, not_lt.1 h3, ?_⟩
    filter_upwards [h.isOpen_ring.mem_nhds h2, continuousAt_const.eventually_lt
      (h.contMDiffOn_ring.continuousOn.continuousAt (h.isOpen_ring.mem_nhds h2)).norm
        (show 5 / 16 < ‖t p‖ from lt_of_lt_of_le (by norm_num) (not_lt.1 h3))] with q hq hq1
      using h.glueCoord_eq m hq hq1.le

omit [BorderedRiemannSurface S] [CompactSpace S] hH hJ hδ in
theorem contMDiffOn_glueCoord :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (glueCoord Q g t w k) O := fun p hp => by
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases h.glueCoord_eventuallyEq hε m hp with ⟨-, h1⟩ | ⟨h1, -, h2⟩
  · exact (contDiff_fst.contMDiff.comp m.coord.contDiff_axisCoord.contMDiff).contMDiffAt.comp p
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)) |>.congr_of_eventuallyEq h1
  · exact (h.contMDiffOn_ring.contMDiffAt (h.isOpen_ring.mem_nhds h1)).congr_of_eventuallyEq h2

/-- The coordinate of the model is holomorphic on the surface. -/
theorem partialDeriv_modelCoord {p : S} (hp : p ∈ O) :
    partialDeriv (fun q => l (glueCoord Q g t w k q)) 0 p =
      I * partialDeriv (fun q => l (glueCoord Q g t w k q)) 1 p := by
  have key {s s' : S → ℂ} (h : s =ᶠ[𝓝 p] s') (j : Fin 2) :
      partialDeriv (fun q => l (s q)) j p = partialDeriv (fun q => l (s' q)) j p := by
    have h1 : (fun q => l (s q)) =ᶠ[𝓝 p] fun q => l (s' q) := h.mono fun q hq => congrArg l hq
    rw [partialDeriv, h1.mfderiv_eq]
    rfl
  rcases h.glueCoord_eventuallyEq hε m hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [key h2, key h2]
    exact (h.eq_model hH hJ hδ hε m hp h1).2
  · rw [key h3, key h3]
    exact m.partialDeriv_inv_eq (by linarith) ((h.contMDiffOn_ring.contMDiffAt
      (h.isOpen_ring.mem_nhds h1)).mdifferentiableAt (by simp))
        ((h.isOpen_ring.eventually_mem h1).mono fun q hq => (h.bijOn.mapsTo hq).1) (by linarith)
          (h.partialDeriv_ring p h1)

omit [BorderedRiemannSurface S] [CompactSpace S] hH hJ hδ hε in
/-- The boundary of the surface is over the boundary of the half-plane. -/
theorem glueCoord_frontier {p : S} (hp : p ∈ O) (hpb : p ∈ (𝓡∂ 2).boundary S) :
    glueCoord Q g t w k p ∈ frontier H := by
  by_cases h1 : p ∈ Q ∧ 5 / 16 ≤ ‖t p‖
  · rw [h.glueCoord_eq m h1.1 h1.2]
    exact h.boundary_ring p h1.1 hpb
  · have h2 (hpQ : p ∈ Q) : ‖t p‖ ≤ 7 / 8 :=
      (not_le.1 fun h2 => h1 ⟨hpQ, h2⟩).le.trans (by norm_num)
    rw [h.glueCoord_eq_fst m h2]
    obtain ⟨h3, h4⟩ := h.boundary p hp hpb
    refine m.coord.inv_frontier _ ?_
    rw [h3, frontier_setOfPred_le_im]
    exact conj_eq_iff_im.1 (congrArg Prod.fst h4)

omit [BorderedRiemannSurface S] [CompactSpace S] hJ hδ hε hH in
theorem contMDiffOn_modelCoord (hε : ε ≤ 1 / 400) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p => l (glueCoord Q g t w k p)) O :=
  m.curve.contDiff_inv.contMDiff.comp_contMDiffOn (h.contMDiffOn_glueCoord hε m)

omit [BorderedRiemannSurface S] [CompactSpace S] hH hJ hδ hε in
/-- Over the outer part of the ring the coordinate of the model is injective. -/
theorem injOn_modelCoord {r : ℝ} (hr : 5 / 16 ≤ r) :
    InjOn (fun p => l (glueCoord Q g t w k p)) {p ∈ Q | r < ‖t p‖} := fun p hp q hq hpq => by
  have h1 {p : S} (hp : p ∈ Q ∧ r < ‖t p‖) : (V (l (glueCoord Q g t w k p))).1 = t p := by
    rw [h.glueCoord_eq m hp.1 (hr.trans hp.2.le), m.curve.fst_inv _ (h.bijOn.mapsTo hp.1).1]
  refine h.bijOn.injOn hp.1 hq.1 ((h1 hp).symm.trans (Eq.trans ?_ (h1 hq)))
  exact congrArg (fun z => (V z).1) hpq

/-- The coordinate of the model is not locally constant. -/
theorem frequently_modelCoord_ne {p : S} (hp : p ∈ O) :
    ∃ᶠ q in 𝓝 p, l (glueCoord Q g t w k q) ≠ l (glueCoord Q g t w k p) := by
  set σ : S → ℂ := fun p => l (glueCoord Q g t w k p) with hσ
  intro h1
  have h1 : ∀ᶠ q in 𝓝 p, σ q = σ p := h1.mono fun q hq => not_not.1 hq
  let C : Set S := {q | q ∈ O ∧ ∀ᶠ r in 𝓝 q, σ r = σ p}
  have h2 : IsOpen {q | q ∈ Q ∧ ‖t q‖ ∈ Ioi (3 / 4 : ℝ)} :=
    h.contMDiffOn_ring.continuousOn.norm.isOpen_inter_preimage h.isOpen_ring isOpen_Ioi
  have h3 : C ⊆ {q | q ∈ O ∧ (q ∈ Q → ‖t q‖ ≤ 3 / 4)} := fun q hq => by
    refine ⟨hq.1, fun hqQ => not_lt.1 fun h3 => ?_⟩
    refine frequently_ne_of_injOn h2 (h.injOn_modelCoord m (by norm_num)) (p := q) ⟨hqQ, h3⟩ ?_
    filter_upwards [hq.2] with r hr
    exact not_not.2 (hr.trans hq.2.self_of_nhds.symm)
  have h4 : IsClopen C := by
    refine ⟨isClosed_of_closure_subset fun q hq => ?_, isOpen_iff_eventually.2 fun q hq =>
      (h.isOpen.eventually_mem hq.1).and (eventually_eventually_nhds.2 hq.2)⟩
    have h5 := (closure_minimal h3 (h.isCompact_inner (r := 3 / 4) (by norm_num)).isClosed hq).1
    exact ⟨h5, eventually_eq_of_frequently h.isOpen (h.contMDiffOn_modelCoord m hε)
      (fun p hp => h.partialDeriv_modelCoord hH hJ hδ hε m hp) h5
        ((mem_closure_iff_frequently.1 hq).mono fun r hr => hr.2)⟩
  obtain ⟨q, hq, hq1⟩ := h.exists_ne p hp
  have h5 : p ∈ C := ⟨hp, h1⟩
  have h6 : q ∈ C := h4.connectedComponent_subset h5 hq
  have h7 {q : S} (hq : q ∈ C) : V (σ p) = axisCoord w k (g q) ∧ (g q).1 ∈ H := by
    have h8 := h3 hq
    have h9 : q ∈ Q → ‖t q‖ < 7 / 8 := fun h => (h8.2 h).trans_lt (by norm_num)
    refine ⟨?_, h.fst_mem hH hJ m.coord m.eq_curve hδ hε h8.1 h9⟩
    rw [← hq.2.self_of_nhds, ← (h.eq_model hH hJ hδ hε m h8.1 h9).1]
    exact congrArg (fun z => V (l z)) (h.glueCoord_eq_fst m fun h => (h9 h).le)
  refine hq1 h6.1 ?_
  rw [← m.coord.add_axisCoord (h7 h6).2, ← m.coord.add_axisCoord (h7 h5).2, ← (h7 h6).1, (h7 h5).1]

/-- The coordinate of the model has a simple value. -/
theorem exists_simple_value : ∃ p ∈ O, partialDeriv (fun q => l (glueCoord Q g t w k q)) 1 p ≠ 0 ∧
    ∀ q ∈ O, l (glueCoord Q g t w k q) = l (glueCoord Q g t w k p) → q = p := by
  have h1 : IsOpen {q | q ∈ Q ∧ ‖t q‖ ∈ Ioi (1 / 2 : ℝ)} :=
    h.contMDiffOn_ring.continuousOn.norm.isOpen_inter_preimage h.isOpen_ring isOpen_Ioi
  obtain ⟨r, hr, hr1⟩ := h.bijOn.surjOn (a := ((3 / 4 : ℝ) : ℂ)) ⟨hH.ofReal_mem _, by norm_num⟩
  obtain ⟨p, hp, hp1⟩ := exists_partialDeriv_ne_zero_of_injOn h1 ⟨r, hr, by
    rw [hr1, norm_real]
    norm_num⟩ (((h.contMDiffOn_modelCoord m hε).mono h.subset).mono fun q hq => hq.1)
      (fun q hq => h.partialDeriv_modelCoord hH hJ hδ hε m (h.subset hq.1))
      (h.injOn_modelCoord m (by norm_num))
  refine ⟨p, h.subset hp.1, hp1, fun q hq hqp => ?_⟩
  have h2 : glueCoord Q g t w k q = glueCoord Q g t w k p := by
    rw [← m.curve.fst_inv _ (h.glueCoord_mem hH hJ hδ hε m hq).1, hqp,
      m.curve.fst_inv _ (h.glueCoord_mem hH hJ hδ hε m (h.subset hp.1)).1]
  have h3 : 1 / 2 < ‖t p‖ := hp.2
  rw [h.glueCoord_eq m hp.1 (by linarith)] at h2
  by_cases h4 : q ∈ Q ∧ 5 / 16 ≤ ‖t q‖
  · rw [h.glueCoord_eq m h4.1 h4.2] at h2
    exact h.bijOn.injOn h4.1 hp.1 h2
  · have h5 := (h.glueCoord_small hH hJ hδ hε m hq h4).2
    rw [h2] at h5
    linarith

/-- The coordinate of the model is proper. -/
theorem isCompact_modelCoord {K : Set ℂ} (hK : IsCompact K)
    (hK1 : ∀ z ∈ K, (V z).1 ∈ ball (0 : ℂ) 1) :
    IsCompact (O ∩ (fun p => l (glueCoord Q g t w k p)) ⁻¹' K) := by
  obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball (hK.image
    (m.curve.contDiff.continuous.fst)).isClosed (x := 0) (r := 1) (by
      rintro _ ⟨z, hz, rfl⟩
      exact hK1 z hz)
  have h1 := h.isCompact_inner (r := max r (1 / 2)) (max_lt hr (by norm_num))
  refine (congrArg IsCompact (?_ : _ = {p | p ∈ O ∧ (p ∈ Q → ‖t p‖ ≤ max r (1 / 2))} ∩
    (fun p => l (glueCoord Q g t w k p)) ⁻¹' K)).mpr (h1.of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed ((h.contMDiffOn_modelCoord m hε).continuousOn.mono
        fun p hp => hp.1) h1.isClosed hK.isClosed) inter_subset_left)
  refine Subset.antisymm (fun p hp => ⟨⟨hp.1, fun hpQ => ?_⟩, hp.2⟩) fun p hp => ⟨hp.1.1, hp.2⟩
  rcases le_or_gt ‖t p‖ (1 / 2) with h2 | h2
  · exact h2.trans (le_max_right _ _)
  · have h3 := mem_ball_zero_iff.1 (hKr (mem_image_of_mem _ hp.2))
    rw [m.curve.fst_inv _ (h.glueCoord_mem hH hJ hδ hε m hp.1).1,
      h.glueCoord_eq m hpQ (by linarith)] at h3
    exact h3.le.trans (le_max_left _ _)

/-- **The curve is a disc.** -/
theorem bijOn_glueCoord : BijOn (glueCoord Q g t w k) O (H ∩ ball 0 1) ∧
    ∀ p ∈ O, partialDeriv (fun q => l (glueCoord Q g t w k q)) 1 p ≠ 0 ∧
      (p ∈ (𝓡∂ 2).boundary S ↔ glueCoord Q g t w k p ∈ frontier H) := by
  set s := glueCoord Q g t w k with hs
  have hsm {p : S} (hp : p ∈ O) : s p ∈ H ∩ ball 0 1 := h.glueCoord_mem hH hJ hδ hε m hp
  have hV {p : S} (hp : p ∈ O) : (V (l (s p))).1 = s p := m.curve.fst_inv _ (hsm hp).1
  have hD : {z | (V z).1 ∈ ball (0 : ℂ) 1} ∩ H = l '' (H ∩ ball 0 1) := by
    refine Subset.antisymm (fun z hz => ⟨(V z).1, ⟨m.curve.fst_mem _ hz.2, hz.1⟩,
      m.curve.inv_fst _ hz.2⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, m.curve.inv_mem _ hz.1⟩
    rw [mem_ofPred_eq, m.curve.fst_inv _ hz.1]
    exact hz.2
  obtain ⟨h1, h2⟩ := bijOn_of_proper h.isOpen (h.contMDiffOn_modelCoord m hε)
    (fun p hp => h.partialDeriv_modelCoord hH hJ hδ hε m hp)
    (fun p hp => h.frequently_modelCoord_ne hH hJ hδ hε m hp) hH
    (isOpen_ball.preimage m.curve.contDiff.continuous.fst) (D := {z | (V z).1 ∈ ball (0 : ℂ) 1})
    (by
      rw [hD]
      exact (hH.convex.inter (convex_ball 0 1)).isPreconnected.image _
        m.curve.contDiff_inv.continuous.continuousOn) (fun p hp => ⟨by
      rw [mem_ofPred_eq, hV hp]
      exact (hsm hp).2, m.curve.inv_mem _ (hsm hp).1⟩)
    (fun p hp => m.curve.inv_frontier _ (h.glueCoord_frontier m hp.1 hp.2))
    (fun K hK hKc => h.isCompact_modelCoord hH hJ hδ hε m hKc fun z hz => (hK hz).1)
    (h.exists_simple_value hH hJ hδ hε m)
  refine ⟨⟨fun p hp => hsm hp, fun p hp q hq hpq => h1.injOn hp hq (congrArg l hpq),
    fun z hz => ?_⟩, fun p hp => ⟨(h2 p hp).1, h.glueCoord_frontier m hp, fun h3 => (h2 p hp).2.2
      (m.curve.inv_frontier _ h3)⟩⟩
  obtain ⟨p, hp, hpz⟩ := h1.surjOn (hD.symm.subset (mem_image_of_mem l hz))
  refine ⟨p, hp, ?_⟩
  rw [← hV hp, ← m.curve.fst_inv z hz.1]
  exact congrArg (fun z => (V z).1) hpz

/-- The projection has injective derivatives. -/
theorem injective_mfderiv_glueCoord {p : S} (hp : p ∈ O) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (glueCoord Q g t w k) p) := by
  have key (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (h0 : T (EuclideanSpace.single 0 1) =
      I * T (EuclideanSpace.single 1 1)) (h1 : T (EuclideanSpace.single 1 1) ≠ 0) :
      Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    have h2 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    rw [h2, map_add, map_smul, map_smul, h0, real_smul, real_smul, ← mul_assoc, ← add_mul] at hv
    have h3 := (mul_eq_zero.1 hv).resolve_right h1
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp at h4 h5
    ext k
    fin_cases k
    · simpa using h5
    · simpa using h4
  have h1 := ((h.contMDiffOn_glueCoord hε m).contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt
    (by simp)
  have h2 := ((m.curve.contDiff_inv.differentiable (by simp)
    (glueCoord Q g t w k p)).hasFDerivAt.hasMFDerivAt.comp p h1.hasMFDerivAt).mfderiv
  have h3 : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (l ∘ glueCoord Q g t w k) p) :=
    key _ (h.partialDeriv_modelCoord hH hJ hδ hε m hp)
      ((h.bijOn_glueCoord hH hJ hδ hε m).2 p hp).1
  rw [h2] at h3
  exact Function.Injective.of_comp h3

/-- Off the outer part of the ring the curve is the model in the coordinates along `w`. -/
theorem eq_add {p : S} (hp : p ∈ O) (hp1 : p ∈ Q → ‖t p‖ < 7 / 8) :
    g p = w (glueCoord Q g t w k p) + (0, (V (l (glueCoord Q g t w k p))).2) := by
  have h1 := (h.eq_model hH hJ hδ hε m hp hp1).1
  have h2 := m.coord.add_axisCoord (h.fst_mem hH hJ m.coord m.eq_curve hδ hε hp hp1)
  rw [h.glueCoord_eq_fst m fun h => (hp1 h).le, h1, h2]

/-- Over the ring the model in the coordinates along `w` is the given curve. -/
theorem add_eq {z : ℂ} (hz : z ∈ H) (h1 : 5 / 16 ≤ ‖z‖) (h2 : ‖z‖ < 7 / 8) :
    w z + (0, (V (l z)).2) = v z := by
  obtain ⟨p, hp, rfl⟩ := h.bijOn.surjOn ⟨hz, by linarith, by linarith⟩
  rw [← h.eq_curve p hp, h.eq_add hH hJ hδ hε m (h.subset hp) fun _ => h2, h.glueCoord_eq m hp h1]

theorem glueMap_of_lt {z : ℂ} (hz : z ∈ H) (h1 : ‖z‖ < 7 / 8) :
    glueMap v w V l z = w z + (0, (V (l z)).2) := by
  rw [glueMap]
  split_ifs with h2
  · rfl
  · exact (h.add_eq hH hJ hδ hε m hz (by linarith) h1).symm

theorem glueMap_of_le {z : ℂ} (hz : z ∈ H) (h1 : 5 / 16 ≤ ‖z‖) : glueMap v w V l z = v z := by
  rw [glueMap]
  split_ifs with h2
  · exact h.add_eq hH hJ hδ hε m hz h1 (by linarith)
  · rfl

end IsNearDisc

/-- **A curve near a disc is a disc**, if it is one near its boundary. -/
theorem exists_disc_of_ring : ∃ C : ℝ, 0 < C ∧ ∀ {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {H : Set ℂ}, IsHalf H → ∀ {J : Along → Along →L[ℝ] Along} {ε : ℝ}, ε ≤ C⁻¹ →
    IsNearStandard J ε → ∀ {O Q : Set S} {g : S → Along} {t : S → ℂ} {v : ℂ → Along},
    -- the curve
    IsOpen O → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Along) ∞ g O →
    (∀ p ∈ O, partialDeriv g 0 p = J (g p) (partialDeriv g 1 p)) →
    (∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → H = {z | 0 ≤ z.im} ∧ star (g p) = g p) →
    (∀ p ∈ O, ∃ q ∈ connectedComponent p, q ∈ O → g q ≠ g p) →
    -- its part over the ring
    IsOpen Q → Q ⊆ O → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ t Q →
    (∀ p ∈ Q, partialDeriv t 0 p = I * partialDeriv t 1 p) →
    BijOn t Q (H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}) →
    (∀ p ∈ Q, p ∈ (𝓡∂ 2).boundary S → t p ∈ frontier H) →
    IsCurveIn J H {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1} v → (∀ p ∈ Q, g p = v (t p)) →
    (∀ z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}, ‖v z - (z, 0)‖ ≤ ε) →
    -- the rest
    (∀ p ∈ O \ Q, ‖g p‖ ≤ 1 / 4 + ε) →
    (∀ r < 1, IsCompact (O \ {p ∈ Q | r < ‖t p‖})) →
    ∃ (s : S → ℂ) (G : ℂ → Along), ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ s O ∧
      BijOn s O (H ∩ ball 0 1) ∧ (∀ p ∈ Q, 1 / 2 < ‖t p‖ → s p = t p) ∧
      (∀ p ∈ O, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) s p) ∧
        (p ∈ (𝓡∂ 2).boundary S ↔ s p ∈ frontier H)) ∧
      ContDiffOn ℝ ∞ G (H ∩ ball 0 1) ∧ (∀ p ∈ O, g p = G (s p)) ∧
      (∀ z ∈ H ∩ ball 0 1, ‖G z - (z, 0)‖ ≤ C * ε) ∧ ∀ z ∈ H ∩ ball 0 (3 / 4),
        ‖fderivWithin ℝ G H z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ C * ε := by
  obtain ⟨C, hC, hm⟩ := exists_isDiscModel
  refine ⟨400 * C, by positivity, ?_⟩
  intro S _ _ _ _ H hH J ε hε hJ O Q g t v hO hg he hb hc hQ hQO ht ht' htb htf hv hgv hvε hr hK
  have h : IsNearDisc J H ε O Q g t v :=
    ⟨hO, hg, he, hb, hc, hQ, hQO, ht, ht', htb, htf, hgv, hvε, hr, hK⟩
  have hε0 := nonneg_of_ring hH hvε
  rw [← one_div, le_div_iff₀' (by positivity)] at hε
  obtain ⟨w, k, J', U, V, χ, l, m⟩ := hm hH (by linarith) hJ hv hvε
  have hεC : ε ≤ C * ε := le_mul_of_one_le_left hε0 hC
  have hδ : C * ε ≤ 1 / 400 := by linarith
  have hε' : ε ≤ 1 / 400 := by linarith
  have hJ' : IsNearStandard J (1 / 100) := hJ.mono (by linarith)
  have hG : ContDiff ℝ ∞ fun z => w z + (0, (V (l z)).2) := m.coord.contDiff.add
    (contDiff_const.prodMk (m.curve.contDiff.comp m.curve.contDiff_inv).snd)
  have hGe {z : ℂ} (hz : z ∈ H) (h1 : ‖z‖ < 7 / 8) :
      glueMap v w V l =ᶠ[𝓝[H] z] fun z => w z + (0, (V (l z)).2) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const h1)] with y hy hy1
      using h.glueMap_of_lt hH hJ' hδ hε' m hy hy1
  refine ⟨glueCoord Q g t w k, glueMap v w V l, h.contMDiffOn_glueCoord hε' m,
    (h.bijOn_glueCoord hH hJ' hδ hε' m).1, fun p hp hp1 => h.glueCoord_eq m hp (by linarith),
    fun p hp => ⟨h.injective_mfderiv_glueCoord hH hJ' hδ hε' m hp,
      ((h.bijOn_glueCoord hH hJ' hδ hε' m).2 p hp).2⟩, fun z hz => ?_, fun p hp => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · rcases lt_or_ge ‖z‖ (7 / 8) with h1 | h1
    · exact (hG.contDiffWithinAt.congr_of_eventuallyEq (hGe hz.1 h1)
        (h.glueMap_of_lt hH hJ' hδ hε' m hz.1 h1)).mono inter_subset_left
    · have h2 : {z : ℂ | 5 / 16 < ‖z‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_lt_of_le (by norm_num) h1)
      refine ((hv.contDiffOn z ⟨hz.1, by linarith, mem_ball_zero_iff.1 hz.2⟩).mono_of_mem_nhdsWithin
        ?_).congr_of_eventuallyEq ?_ (h.glueMap_of_le hH hJ' hδ hε' m hz.1 (by linarith))
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with y hy hy1
          using ⟨hy.1, lt_trans (by norm_num) hy1, mem_ball_zero_iff.1 hy.2⟩
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with y hy hy1
          using h.glueMap_of_le hH hJ' hδ hε' m hy.1 (le_of_lt hy1)
  · have h1 := (h.glueCoord_mem hH hJ' hδ hε' m hp).1
    by_cases h2 : p ∈ Q ∧ 5 / 16 ≤ ‖t p‖
    · rw [h.glueCoord_eq m h2.1 h2.2] at h1 ⊢
      rw [h.glueMap_of_le hH hJ' hδ hε' m h1 h2.2, hgv p h2.1]
    · have h3 := (h.glueCoord_small hH hJ' hδ hε' m hp h2).2
      rw [h.glueMap_of_lt hH hJ' hδ hε' m h1 (by linarith)]
      exact h.eq_add hH hJ' hδ hε' m hp fun hpQ => (not_le.1 fun h4 => h2 ⟨hpQ, h4⟩).trans
        (by norm_num)
  · rcases lt_or_ge ‖z‖ (7 / 8) with h1 | h1
    · have h2 : w z + (0, (V (l z)).2) - (z, 0) = w z - (z, 0) + (0, (V (l z)).2) := by abel
      have h3 : ‖((0, (V (l z)).2) : Along)‖ ≤ C * ε := by
        have h4 := (norm_snd_le _).trans (m.curve.norm_sub_le _ (m.curve.inv_mem _ hz.1))
        simpa [Prod.norm_def] using h4
      rw [h.glueMap_of_lt hH hJ' hδ hε' m hz.1 h1, h2]
      exact (norm_add_le _ _).trans (by linarith [m.coord.norm_sub_le z hz.1])
    · rw [h.glueMap_of_le hH hJ' hδ hε' m hz.1 (by linarith)]
      exact (hvε z ⟨hz.1, by linarith, mem_ball_zero_iff.1 hz.2⟩).trans (by linarith)
  · have h1 : ‖z‖ < 7 / 8 := (mem_ball_zero_iff.1 hz.2).trans (by norm_num)
    have h2 := (m.curve.contDiff.differentiable (by simp) (l z)).hasFDerivAt.comp z
      (m.curve.contDiff_inv.differentiable (by simp) z).hasFDerivAt
    have h3 := ((m.coord.contDiff.differentiable (by simp) z).hasFDerivAt.add
      ((hasFDerivAt_const (0 : ℂ) z).prodMk h2.snd)).fderiv
    rw [(hGe hz.1 h1).fderivWithin_eq (h.glueMap_of_lt hH hJ' hδ hε' m hz.1 h1),
      fderivWithin_eq_fderiv (hH.uniqueDiffOn z hz.1) (hG.differentiable (by simp) z)]
    set T : ℂ →L[ℝ] Along := fderiv ℝ (fun z => w z + (0, (V (l z)).2)) z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    have h4 : (T - .inl ℝ ℂ (Fin 2 → ℂ)) a = (fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)) a +
        (0, (fderiv ℝ V (l z) (fderiv ℝ l z a)).2) := by
      have h5 : T a = fderiv ℝ w z a + (0, (fderiv ℝ V (l z) (fderiv ℝ l z a)).2) :=
        DFunLike.congr_fun h3 a
      rw [sub_apply, sub_apply, h5]
      abel
    have h5 := ContinuousLinearMap.le_of_opNorm_le _ (m.coord.norm_fderiv_sub_le z hz.1) a
    have h6 := (norm_snd_le _).trans (ContinuousLinearMap.le_of_opNorm_le _
      (m.curve.norm_fderiv_sub_le _ (m.curve.inv_mem _ hz.1)) (fderiv ℝ l z a))
    have h7 := ContinuousLinearMap.le_of_opNorm_le _
      (m.curve.norm_fderiv_inv_le hH (by linarith) hz.1) a
    have h8 : ‖((0, (fderiv ℝ V (l z) (fderiv ℝ l z a)).2) : Along)‖ ≤ C * ε * (2 * ‖a‖) := by
      have h9 : ((fderiv ℝ V (l z) - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)) (fderiv ℝ l z a)).2 =
          (fderiv ℝ V (l z) (fderiv ℝ l z a)).2 := by simp
      rw [h9] at h6
      simpa [Prod.norm_def] using h6.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    have : 0 ≤ C * ε * ‖a‖ := by positivity
    linarith

end BareCurves

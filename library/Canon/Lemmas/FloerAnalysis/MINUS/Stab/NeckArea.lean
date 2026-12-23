/-
A bound on the area of a stabilised surface that does not depend on the length of the neck.
-/
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.EN.CoveredArea
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.GluedMetric
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces

/-!
# The area of a long neck

Let a surface `X` with a coordinate at a point be sewn to the torus through the coordinate divided
by `l`, so that the neck grows as `l` goes to zero.  The metric of `X` outside the disc of radius
`2 l`, that of the torus outside the disc of radius two and a blend of the two on the annulus
between give a Hermitian metric of the sewn surface whose area is bounded independently of `l`:
the metric of `X` has on the annulus a size of the order of `l` and that of the torus is fixed.
So the integral of the area density of a map into the symmetric product is bounded by its counts,
with one constant for all `l`.

## Main results

* `FloerAnalysis.Stab.model_cases`: the three parts of the sewn surface.
* `FloerAnalysis.Stab.exists_area_le_of_split`: the bound.
-/

open MeasureTheory Set Metric Function
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Stab

open SymmetricProductSpace HeegaardFloer

/-- The pulled-back area form of an analytic map is bounded on a compact set. -/
theorem exists_areaJacobian_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {f : ℂ → S} {U A : Set ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f U) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ A, areaJacobian g f z ≤ C := by
  obtain ⟨C, hC⟩ := hA.bddAbove_image
    ((continuousOn_areaJacobian hg hU (contMDiffOn_real hf)).mono hAU)
  exact ⟨max C 0, le_max_right _ _, fun z hz => (hC (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩

/-- The derivative of a local biholomorphism of the plane into a surface is not zero. -/
theorem derivAt_ne_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (e : OpenPartialHomeomorph ℂ S) (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {z : ℂ} (hz : z ∈ e.source) :
    derivAt e z 1 ≠ 0 := fun h => by
  have h' := (biholomorphism_derivative e he he').2.2 z hz 1
  have h0 : planeDeriv e z 1 = 0 := h
  rw [h0, map_zero] at h'
  exact zero_ne_one h'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- A point of a coordinate lies in the image of a set iff its value does. -/
theorem symm_mem_image_iff {Y : Type*} [TopologicalSpace Y] {e : OpenPartialHomeomorph Y ℂ}
    {A : Set ℂ} (hA : A ⊆ e.target) {z : ℂ} (hz : z ∈ e.target) :
    e.symm z ∈ e.symm '' A ↔ z ∈ A :=
  ⟨fun ⟨_, ha, h⟩ => e.symm.injOn (hA ha) hz h ▸ ha, mem_image_of_mem _⟩

/-- The piece of the torus off the closed disc of radius `1/2`. -/
def newPiece : OpenPartialHomeomorph AngleTorus (ModelSurface c) :=
  (newMap c).restrOpen ((torusCoordinates.coord 0).symm '' closedBall 0 (1 / 2))ᶜ
    (isClosed_disc torusCoordinates_target (by norm_num)).isOpen_compl

/-- The piece is holomorphic both ways. -/
theorem contMDiffOn_newPiece :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (newPiece c) (newPiece c).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (newPiece c).symm (newPiece c).target :=
  ⟨(contMDiffOn_newMap c).1.mono inter_subset_left, (contMDiffOn_newMap c).2.mono inter_subset_left⟩

/-- A point off the disc of radius two is in the old piece. -/
theorem mem_oldPiece_source_of_notMem_ball {x : X} (hx : x ∉ (c.coord 0).symm '' ball 0 2) :
    x ∈ (oldPiece c).source := by
  rw [oldPiece_source]
  exact fun h => hx (image_mono (closedBall_subset_ball (by norm_num)) h)

variable (hc : (c.coord 0).target = ball 0 4)

include hc

omit [RiemannSurface X] in
/-- The piece is defined off the closed disc. -/
theorem newPiece_source :
    (newPiece c).source = ((torusCoordinates.coord 0).symm '' closedBall 0 (1 / 2))ᶜ := by
  rw [newPiece, OpenPartialHomeomorph.restrOpen_source, newMap_source c hc]
  exact inter_eq_right.2
    (compl_subset_compl.2 (image_mono (closedBall_subset_closedBall (by norm_num))))

omit [RiemannSurface X] in
/-- A point off the disc of radius two is in the piece. -/
theorem mem_newPiece_source {t : AngleTorus}
    (ht : t ∉ (torusCoordinates.coord 0).symm '' ball 0 2) : t ∈ (newPiece c).source := by
  rw [newPiece_source c hc]
  exact fun h => ht (image_mono (closedBall_subset_ball (by norm_num)) h)

/-- **The three parts**: off the disc of radius two in `X`, off that in the torus, or the annulus
`1/2 < ‖w‖ < 2` of the coordinate of `X`. -/
theorem model_cases (y : ModelSurface c) :
    (∃ x ∉ (c.coord 0).symm '' ball 0 2, oldMap c x = y) ∨
      (∃ t ∉ (torusCoordinates.coord 0).symm '' ball 0 2, newMap c t = y) ∨
      ∃ w : ℂ, 1 / 2 < ‖w‖ ∧ ‖w‖ < 2 ∧ oldMap c ((c.coord 0).symm w) = y := by
  set e := c.coord 0
  set eT := torusCoordinates.coord 0
  rcases mem_oldMap_target_or c y with hy | hy
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (oldMap c).source, oldMap c x = y :=
      ⟨_, (oldMap c).map_target hy, (oldMap c).right_inv hy⟩
    by_cases hx2 : x ∈ e.symm '' ball 0 2
    swap
    · exact Or.inl ⟨x, hx2, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hx2
    rw [mem_ball_zero_iff] at hw
    by_cases hw' : 1 / 2 < ‖w‖
    · exact Or.inr (Or.inr ⟨w, hw', hw, rfl⟩)
    have hwt : w ∈ e.target := by rw [hc, mem_ball_zero_iff]; linarith
    have hw4 : 1 / 4 < ‖w‖ := by
      rw [oldMap_source] at hx
      by_contra h
      exact hx ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
    refine Or.inr (Or.inl ⟨eT.symm w⁻¹, fun h => ?_, ?_⟩)
    · rw [symm_mem_image_iff (torusCoordinates_target ▸ ball_subset_ball (by norm_num))
        (by rw [torusCoordinates_target, mem_ball_zero_iff, norm_inv,
          inv_lt_comm₀ (by linarith) (by norm_num)]; linarith),
        mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)] at h
      linarith
    · rw [oldMap_eq_newMap c hx (e.map_target hwt), e.right_inv hwt]
  · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ (newMap c).source, newMap c t = y :=
      ⟨_, (newMap c).map_target hy, (newMap c).right_inv hy⟩
    by_cases ht2 : t ∈ eT.symm '' ball 0 2
    swap
    · exact Or.inr (Or.inl ⟨t, ht2, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := ht2
    rw [mem_ball_zero_iff] at hv
    have hvt : v ∈ eT.target := by rw [torusCoordinates_target, mem_ball_zero_iff]; linarith
    have hv4 : 1 / 4 < ‖v‖ := by
      rw [newMap_source c hc] at ht
      by_contra h
      exact ht ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
    have hwt : v⁻¹ ∈ e.target := by
      rw [hc, mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    have hw : 1 / 2 < ‖v⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ (by norm_num) (by linarith)]
      linarith
    have hsrc : e.symm v⁻¹ ∈ (oldMap c).source := by
      rw [oldMap_source]
      intro h
      rw [symm_mem_image_iff (hc ▸ closedBall_subset_ball (by norm_num)) hwt,
        mem_closedBall_zero_iff] at h
      linarith
    have he : oldMap c (e.symm v⁻¹) = newMap c (eT.symm v) := by
      rw [oldMap_eq_newMap c hsrc (e.map_target hwt), e.right_inv hwt, inv_inv]
    by_cases hw2 : ‖v⁻¹‖ < 2
    · exact Or.inr (Or.inr ⟨v⁻¹, hw, hw2, he⟩)
    · refine Or.inl ⟨e.symm v⁻¹, fun h => hw2 ?_, he⟩
      rw [symm_mem_image_iff (hc ▸ ball_subset_ball (by norm_num)) hwt, mem_ball_zero_iff] at h
      exact h

/-- A point off the disc of radius two is not in the piece of the torus. -/
theorem oldMap_notMem_newPiece_target {x : X} (hx : x ∉ (c.coord 0).symm '' ball 0 2) :
    oldMap c x ∉ (newPiece c).target := fun h => by
  have ht := (newPiece c).map_target h
  have he : newMap c ((newPiece c).symm (oldMap c x)) = oldMap c x := (newPiece c).right_inv h
  obtain ⟨hxc, h0, htc, heq⟩ := coord_of_oldMap_eq_newMap c
    (oldPiece_source_subset c (mem_oldPiece_source_of_notMem_ball c hx)) ht.1 he.symm
  rw [newPiece_source c hc] at ht
  refine ht ⟨_, ?_, (torusCoordinates.coord 0).left_inv htc⟩
  rw [mem_closedBall_zero_iff, heq, norm_inv, one_div]
  refine inv_anti₀ two_pos (not_lt.1 fun h' => hx ⟨_, mem_ball_zero_iff.2 h', ?_⟩)
  exact (c.coord 0).left_inv hxc

/-- A point of the torus off the disc of radius two is not in the piece of `X`. -/
theorem newMap_notMem_oldPiece_target {t : AngleTorus}
    (ht : t ∉ (torusCoordinates.coord 0).symm '' ball 0 2) :
    newMap c t ∉ (oldPiece c).target := fun h => by
  have hx := (oldPiece c).map_target h
  have he : oldMap c ((oldPiece c).symm (newMap c t)) = newMap c t := (oldPiece c).right_inv h
  obtain ⟨hxc, h0, htc, heq⟩ := coord_of_oldMap_eq_newMap c (oldPiece_source_subset c hx)
    (mem_newPiece_source c hc ht).1 he
  rw [oldPiece_source] at hx
  refine hx ⟨_, ?_, (c.coord 0).left_inv hxc⟩
  rw [mem_closedBall_zero_iff, one_div, ← inv_inv (c.coord 0 _), ← heq, norm_inv]
  refine inv_anti₀ two_pos (not_lt.1 fun h' => ht ⟨_, mem_ball_zero_iff.2 h', ?_⟩)
  exact (torusCoordinates.coord 0).left_inv htc

/-- A point of the annulus `1/2 < ‖w‖ < 2` is in both pieces, with inverse coordinates. -/
theorem annulus_mem {w : ℂ} (h₁ : 1 / 2 < ‖w‖) (h₂ : ‖w‖ < 2) :
    (c.coord 0).symm w ∈ (oldPiece c).source ∧
      (torusCoordinates.coord 0).symm w⁻¹ ∈ (newPiece c).source ∧
      oldMap c ((c.coord 0).symm w) = newMap c ((torusCoordinates.coord 0).symm w⁻¹) := by
  have hwt : w ∈ (c.coord 0).target := by rw [hc, mem_ball_zero_iff]; linarith
  have hi : 1 / 2 < ‖w⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  have hit : w⁻¹ ∈ (torusCoordinates.coord 0).target := by
    rw [torusCoordinates_target, mem_ball_zero_iff, norm_inv,
      inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hx : (c.coord 0).symm w ∈ (oldPiece c).source := by
    rw [oldPiece_source]
    intro h
    rw [symm_mem_image_iff (hc ▸ closedBall_subset_ball (by norm_num)) hwt,
      mem_closedBall_zero_iff] at h
    linarith
  refine ⟨hx, ?_, ?_⟩
  · rw [newPiece_source c hc]
    intro h
    rw [symm_mem_image_iff (torusCoordinates_target ▸ closedBall_subset_ball (by norm_num)) hit,
      mem_closedBall_zero_iff] at h
    linarith
  · rw [oldMap_eq_newMap c (oldPiece_source_subset c hx) ((c.coord 0).map_target hwt),
      (c.coord 0).right_inv hwt]

/-- The sewn surface of a closed surface is closed. -/
theorem compactSpace_modelSurface [CompactSpace X] : CompactSpace (ModelSurface c) := by
  refine ⟨IsCompact.of_isClosed_subset (((isClosed_compl_iff.2 ?_).isCompact.image_of_continuousOn
    ((oldMap c).continuousOn.mono fun x hx => oldPiece_source_subset c (mem_oldPiece_source_of_notMem_ball c hx))).union
    (((isClosed_compl_iff.2 ?_).isCompact.image_of_continuousOn ((newMap c).continuousOn.mono
      fun t ht => (mem_newPiece_source c hc ht).1)).union
    ((isCompact_closedBall (0 : ℂ) 2).inter_right
      (isClosed_le continuous_const continuous_norm (f := fun _ => (1 / 2 : ℝ)))
      |>.image_of_continuousOn (f := fun w => oldMap c ((c.coord 0).symm w)) ?_)))
    isClosed_univ fun y _ => ?_⟩
  · exact (c.coord 0).isOpen_image_symm_of_subset_target isOpen_ball
      (hc ▸ ball_subset_ball (by norm_num))
  · exact (torusCoordinates.coord 0).isOpen_image_symm_of_subset_target isOpen_ball
      (torusCoordinates_target ▸ ball_subset_ball (by norm_num))
  · have hsub : ∀ w ∈ closedBall (0 : ℂ) 2 ∩ {w : ℂ | (1 / 2 : ℝ) ≤ ‖w‖},
        w ∈ (c.coord 0).target := fun w hw => hc ▸ closedBall_subset_ball (by norm_num) hw.1
    refine (oldMap c).continuousOn.comp ((c.coord 0).continuousOn_symm.mono hsub) fun w hw => ?_
    rw [oldMap_source]
    intro h
    rw [symm_mem_image_iff (hc ▸ closedBall_subset_ball (by norm_num)) (hsub w hw),
      mem_closedBall_zero_iff] at h
    have : (1 / 2 : ℝ) ≤ ‖w‖ := hw.2
    linarith
  · rcases model_cases c hc y with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨w, h₁, h₂, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, ⟨mem_closedBall_zero_iff.2 h₂.le, h₁.le⟩, rfl⟩)

omit hc

set_option maxHeartbeats 800000 in
/-- **The area of the long neck.**  For coordinates `c'` equal to `c` divided by `l` there are
Hermitian metrics of the sewn surface, equal to `g` outside the disc of radius `2 l` of `X` and to
`gT` on the torus outside the disc of radius two, for which one constant bounds the integral of
the area density by the signed counts, whatever `l` is. -/
theorem exists_area_le_of_split [CompactSpace X] (hc : (c.coord 0).target = ball 0 4)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : IsInvariantI g)
    (gT : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p) (hgT : IsInvariantI gT) :
    ∃ K : ℝ≥0, ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ c' : BoundaryCoordinates X 1,
      (c'.coord 0).target = ball 0 4 →
      (∀ x ∈ (c'.coord 0).source, x ∈ (c.coord 0).source ∧
        c.coord 0 x = l * c'.coord 0 x) →
      ∃ g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
          fun p : ModelSurface c' => TangentSpace 𝓘(ℝ, ℂ) p,
        IsInvariantI g' ∧
        (∀ x ∉ (c'.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
          g'.inner (oldMap c' x) (planeDeriv (oldMap c') x v) (planeDeriv (oldMap c') x w) =
            g.inner x v w) ∧
        (∀ t ∉ (torusCoordinates.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
          g'.inner (newMap c' t) (planeDeriv (newMap c') t v) (planeDeriv (newMap c') t w) =
            gT.inner t v w) ∧
        ∀ (d : ℕ) (Ω : Set ℂ) (u : ℂ → SymmetricProductSpace (ModelSurface c') d), IsOpen Ω →
          {z ∈ Ω | ¬(points (u z)).Nodup}.Countable →
          (∀ z ∈ Ω, (points (u z)).Nodup → ∃ W P, z ∈ W ∧ IsLocalLift u W P) →
          (∀ z ∈ Ω, 0 ≤ areaDensity g' u z) →
          ∀ h : ℂ → ℝ≥0∞, ∫⁻ z in Ω, h z ≠ ⊤ →
          (∀ z ∈ Ω, ∀ (p : Fin d → ModelSurface c') (v w : Fin d → ℂ), IsVectorLift u z p v w →
            ∑ k, ENNReal.ofReal (-g'.inner (p k) (Complex.I * v k : ℂ) (w k)) ≤ h z) →
          ∀ N : Set (ModelSurface c'), IsChartNull N →
          (∀ w ∉ N, IsCompact {z ∈ Ω | w ∈ points (u z)}) →
          ∀ M : ℕ, (∀ w ∉ N, ∀ (F : Finset ℂ) (ε : ℂ → ℤ),
              (∀ z, z ∈ Ω ∧ w ∈ points (u z) ↔ z ∈ F) →
              (∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧ IsLocalLift u W P ∧ P z k = w ∧
                0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) →
              ∑ z ∈ F, ε z ≤ M) →
          ∫⁻ z in Ω, ENNReal.ofReal (areaDensity g' u z) ≤ K * M := by
  classical
  obtain ⟨m, cX, A, B, hAB, huniq, harea⟩ := exists_area_partition g
  obtain ⟨mT, cT, AT, BT, hABT, huniqT, hareaT⟩ := exists_area_partition gT
  set eT := torusCoordinates.coord 0 with heT
  have heTa := contMDiffOn_symm_of_mem_maximalAtlas (torusCoordinates.coord_mem 0)
  have hea := contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)
  obtain ⟨C, hC0, hC⟩ := exists_areaJacobian_le hg (c.coord 0).open_target hea
    (isCompact_closedBall 0 2) (hc ▸ closedBall_subset_ball (by norm_num))
  set U : Set ℂ := {w : ℂ | w ≠ 0} ∩ (fun w : ℂ => w⁻¹) ⁻¹' eT.target with hUdef
  have hU : IsOpen U :=
    (continuousOn_inv₀ (G₀ := ℂ)).isOpen_inter_preimage isOpen_ne eT.open_target
  have hUT : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ => eT.symm w⁻¹) U :=
    heTa.comp ((contDiffOn_inv ℂ).contMDiffOn.mono fun w hw => hw.1) fun w hw => hw.2
  obtain ⟨CT, hCT0, hCT⟩ := exists_areaJacobian_le hgT hU hUT
    ((isCompact_closedBall (0 : ℂ) 2).inter_right
      (isClosed_le continuous_const continuous_norm (f := fun _ => (1 / 2 : ℝ))))
    fun w hw => by
      have hw' : (1 / 2 : ℝ) ≤ ‖w‖ := hw.2
      refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
      rw [mem_preimage, heT, torusCoordinates_target, mem_ball_zero_iff, norm_inv,
        inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
  set K : ℝ≥0∞ :=
    ((∑ j, ∫⁻ y in chartAt ℂ (cX j) '' (A j \ B j), ENNReal.ofReal (chartArea g (cX j) y)) +
      ∑ j, ∫⁻ y in chartAt ℂ (cT j) '' (AT j \ BT j), ENNReal.ofReal (chartArea gT (cT j) y)) +
      ENNReal.ofReal (C + CT) * volume (ball (0 : ℂ) 2) with hK
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun j _ => (harea j).ne, ENNReal.sum_ne_top.2 fun j _ => (hareaT j).ne⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩
  refine ⟨K.toNNReal, fun l hl hl1 c' hc' hscale => ?_⟩
  have := compactSpace_modelSurface c' hc'
  set f₁ := oldPiece c'
  set f₂ := newPiece c'
  obtain ⟨hf₁, hf₁'⟩ := contMDiffOn_oldPiece c'
  obtain ⟨hf₂, hf₂'⟩ := contMDiffOn_newPiece c'
  have hcov : ∀ y, y ∈ f₁.target ∨ y ∈ f₂.target := fun y => by
    rcases model_cases c' hc' y with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨w, h₁, h₂, rfl⟩
    · exact Or.inl (f₁.map_source (mem_oldPiece_source_of_notMem_ball c' hx))
    · exact Or.inr (f₂.map_source (mem_newPiece_source c' hc' ht))
    · exact Or.inl (f₁.map_source (annulus_mem c' hc' h₁ h₂).1)
  obtain ⟨g', hg', hold, hnew, hboth⟩ :=
    exists_hermitianMetric_gluing f₁ hf₁ hf₁' f₂ hf₂ hf₂' g gT hcov hg hgT
  have hold' : ∀ x ∉ (c'.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (oldMap c' x) (planeDeriv (oldMap c') x v) (planeDeriv (oldMap c') x w) =
        g.inner x v w := fun x hx =>
    hold x (mem_oldPiece_source_of_notMem_ball c' hx) (oldMap_notMem_newPiece_target c' hc' hx)
  have hnew' : ∀ t ∉ eT.symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (newMap c' t) (planeDeriv (newMap c') t v) (planeDeriv (newMap c') t w) =
        gT.inner t v w := fun t ht =>
    hnew t (mem_newPiece_source c' hc' ht) (newMap_notMem_oldPiece_target c' hc' ht)
  refine ⟨g', hg', hold', hnew', fun d Ω u hΩ hZ hlift hD h hh hneg N hN hcompact M hcount => ?_⟩
  rw [ENNReal.coe_toNNReal hKtop]
  -- the parametrisations
  set e' := c'.coord 0 with he'
  set disc : Set X := e'.symm '' ball 0 2
  set discT : Set AngleTorus := eT.symm '' ball 0 2
  have hdisc : IsOpen disc :=
    e'.isOpen_image_symm_of_subset_target isOpen_ball (hc' ▸ ball_subset_ball (by norm_num))
  have hdiscT : IsOpen discT := eT.isOpen_image_symm_of_subset_target isOpen_ball
    (heT ▸ torusCoordinates_target ▸ ball_subset_ball (by norm_num))
  set F : (Fin m ⊕ Fin mT) ⊕ Unit → ℂ → ModelSurface c' :=
    Sum.elim (Sum.elim (fun j => f₁ ∘ (chartAt ℂ (cX j)).symm)
      fun j => f₂ ∘ (chartAt ℂ (cT j)).symm) fun _ => f₁ ∘ e'.symm
  set W : (Fin m ⊕ Fin mT) ⊕ Unit → Set ℂ :=
    Sum.elim (Sum.elim
      (fun j => chartAt ℂ (cX j) '' (A j \ B j) \
        ((chartAt ℂ (cX j)).target ∩ (chartAt ℂ (cX j)).symm ⁻¹' disc))
      fun j => chartAt ℂ (cT j) '' (AT j \ BT j) \
        ((chartAt ℂ (cT j)).target ∩ (chartAt ℂ (cT j)).symm ⁻¹' discT))
      fun _ => {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  -- holomorphy and values of the forms on each part
  have hXpart : ∀ j, ∀ y ∈ chartAt ℂ (cX j) '' (A j \ B j) \
      ((chartAt ℂ (cX j)).target ∩ (chartAt ℂ (cX j)).symm ⁻¹' disc),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f₁ ∘ (chartAt ℂ (cX j)).symm) y ∧
        0 < areaJacobian g' (f₁ ∘ (chartAt ℂ (cX j)).symm) y ∧
        areaJacobian g' (f₁ ∘ (chartAt ℂ (cX j)).symm) y = chartArea g (cX j) y := by
    intro j y hy
    set e := chartAt ℂ (cX j) with he
    obtain ⟨⟨x, hx, hxy⟩, hyd⟩ := hy
    have hxs := (hAB j).2.2 hx.1
    have hyt : y ∈ e.target := hxy ▸ e.map_source hxs
    have hsd : e.symm y ∉ disc := fun h => hyd ⟨hyt, h⟩
    have hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm y :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω)
        (cX j))).contMDiffAt (e.open_target.mem_nhds hyt) |>.mdifferentiableAt (by simp)
    have hs := mem_oldPiece_source_of_notMem_ball c' hsd
    have hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₁ (e.symm y) :=
      (hf₁.contMDiffAt (f₁.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have heq : areaJacobian g' (f₁ ∘ e.symm) y = chartArea g (cX j) y :=
      (areaJacobian_comp hg' hf hh).trans (hold' _ hsd _ _)
    exact ⟨hf.comp y hh, heq ▸ chartArea_pos _ hyt, heq⟩
  have hTpart : ∀ j, ∀ y ∈ chartAt ℂ (cT j) '' (AT j \ BT j) \
      ((chartAt ℂ (cT j)).target ∩ (chartAt ℂ (cT j)).symm ⁻¹' discT),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f₂ ∘ (chartAt ℂ (cT j)).symm) y ∧
        0 < areaJacobian g' (f₂ ∘ (chartAt ℂ (cT j)).symm) y ∧
        areaJacobian g' (f₂ ∘ (chartAt ℂ (cT j)).symm) y = chartArea gT (cT j) y := by
    intro j y hy
    set e := chartAt ℂ (cT j) with he
    obtain ⟨⟨x, hx, hxy⟩, hyd⟩ := hy
    have hxs := (hABT j).2.2 hx.1
    have hyt : y ∈ e.target := hxy ▸ e.map_source hxs
    have hsd : e.symm y ∉ discT := fun h => hyd ⟨hyt, h⟩
    have hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm y :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω)
        (cT j))).contMDiffAt (e.open_target.mem_nhds hyt) |>.mdifferentiableAt (by simp)
    have hs := mem_newPiece_source c' hc' hsd
    have hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₂ (e.symm y) :=
      (hf₂.contMDiffAt (f₂.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have heq : areaJacobian g' (f₂ ∘ e.symm) y = chartArea gT (cT j) y :=
      (areaJacobian_comp hg' hf hh).trans (hnew' _ hsd _ _)
    exact ⟨hf.comp y hh, heq ▸ chartArea_pos _ hyt, heq⟩
  have hmid : ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f₁ ∘ e'.symm) w ∧
        0 < areaJacobian g' (f₁ ∘ e'.symm) w ∧
        areaJacobian g' (f₁ ∘ e'.symm) w ≤ C + CT := by
    intro w h₁ h₂
    have hwt : w ∈ e'.target := by rw [hc', mem_ball_zero_iff]; linarith
    obtain ⟨hx₁, hx₂, hgl⟩ := annulus_mem c' hc' h₁ h₂
    have he'a := contMDiffOn_symm_of_mem_maximalAtlas (c'.coord_mem 0)
    have hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e'.symm w :=
      (he'a.contMDiffAt (e'.open_target.mem_nhds hwt)).mdifferentiableAt (by simp)
    have hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₁ (e'.symm w) :=
      (hf₁.contMDiffAt (f₁.open_source.mem_nhds hx₁)).mdifferentiableAt (by simp)
    have hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f₁ ∘ e'.symm) w := hf.comp w hh
    have hne : derivAt (f₁ ∘ e'.symm) w 1 ≠ 0 := fun h0 => by
      rw [derivAt_comp (mdifferentiableAt_real_of_complex hf)
        (mdifferentiableAt_real_of_complex hh)] at h0
      have h' := (biholomorphism_derivative f₁ hf₁ hf₁').2.2 _ hx₁ (derivAt e'.symm w 1)
      rw [show planeDeriv f₁ (e'.symm w) (derivAt e'.symm w 1) = 0 from h0, map_zero] at h'
      exact derivAt_ne_zero e'.symm (by simpa using he'a)
        (by simpa using contMDiffOn_of_mem_maximalAtlas (c'.coord_mem 0))
        (by simpa using hwt) h'.symm
    refine ⟨hF, areaJacobian_pos hg' hF hne, ?_⟩
    have hy₁ : f₁ (e'.symm w) ∈ f₁.target := f₁.map_source hx₁
    have hy₂ : f₁ (e'.symm w) ∈ f₂.target := by
      show oldMap c' (e'.symm w) ∈ f₂.target
      rw [hgl]
      exact f₂.map_source hx₂
    have hs₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₁.symm ((f₁ ∘ e'.symm) w) :=
      (hf₁'.contMDiffAt (f₁.open_target.mem_nhds hy₁)).mdifferentiableAt (by simp)
    have hs₂ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₂.symm ((f₁ ∘ e'.symm) w) :=
      (hf₂'.contMDiffAt (f₂.open_target.mem_nhds hy₂)).mdifferentiableAt (by simp)
    rw [areaJacobian_eq_inner_self hg' hF]
    refine (hboth _ hy₁ hy₂ _).trans (add_le_add ?_ ?_)
    · refine le_of_eq_of_le ((pullbackForm_apply g _ _ _ _).trans
        (areaJacobian_comp hg hs₁ hF).symm) ?_
      have hcong : (f₁.symm ∘ f₁ ∘ e'.symm) =ᶠ[𝓝 w] (c.coord 0).symm ∘ fun v => (l : ℂ) * v := by
        filter_upwards [e'.open_target.mem_nhds hwt, (e'.continuousAt_symm hwt).preimage_mem_nhds
          (f₁.open_source.mem_nhds hx₁)] with v hv hv₁
        obtain ⟨hs, hval⟩ := hscale _ (e'.map_target hv)
        rw [e'.right_inv hv] at hval
        simp only [comp_apply, f₁.left_inv hv₁, ← hval]
        exact ((c.coord 0).left_inv hs).symm
      have hlw : ‖(l : ℂ) * w‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
        nlinarith [norm_nonneg w]
      have hlt : (l : ℂ) * w ∈ (c.coord 0).target :=
        hc ▸ closedBall_subset_ball (by norm_num) (mem_closedBall_zero_iff.2 hlw)
      have hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c.coord 0).symm ((l : ℂ) * w) :=
        (hea.contMDiffAt ((c.coord 0).open_target.mem_nhds hlt)).mdifferentiableAt (by simp)
      have hlin := (hasFDerivAt_id (𝕜 := ℝ) w).const_mul (l : ℂ)
      have hlinC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v : ℂ => (l : ℂ) * v) w :=
        mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.const_mul _)
      rw [areaJacobian_congr hcong, areaJacobian_comp hg hψ hlinC]
      have hd1 : derivAt (fun v : ℂ => (l : ℂ) * v) w 1 = l • (1 : ℂ) := by
        rw [derivAt, mfderiv_eq_fderiv]
        exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hlin.fderiv).trans (by simp)
      rw [hd1]
      set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c.coord 0).symm ((l : ℂ) * w) with hL
      change metricAt g ((c.coord 0).symm ((l : ℂ) * w)) (L (l • (1 : ℂ))) (L (l • (1 : ℂ))) ≤ C
      have hJ := hC _ (mem_closedBall_zero_iff.2 hlw)
      rw [areaJacobian_eq_inner_self hg hψ] at hJ
      simp only [map_smul, smul_apply, smul_eq_mul]
      refine le_trans ?_ hJ
      have h0 : 0 ≤ metricAt g ((c.coord 0).symm ((l : ℂ) * w)) (L 1) (L 1) :=
        inner_surface_self_nonneg g _ _
      calc l * (l * metricAt g ((c.coord 0).symm ((l : ℂ) * w)) (L 1) (L 1))
          ≤ 1 * (1 * metricAt g ((c.coord 0).symm ((l : ℂ) * w)) (L 1) (L 1)) := by gcongr
        _ = metricAt g ((c.coord 0).symm ((l : ℂ) * w)) (derivAt (c.coord 0).symm ((l : ℂ) * w) 1)
            (derivAt (c.coord 0).symm ((l : ℂ) * w) 1) := by rw [one_mul, one_mul]; rfl
    · refine le_of_eq_of_le ((pullbackForm_apply gT _ _ _ _).trans
        (areaJacobian_comp hgT hs₂ hF).symm) ?_
      have hcong : (f₂.symm ∘ f₁ ∘ e'.symm) =ᶠ[𝓝 w] fun v => eT.symm v⁻¹ := by
        have hann : IsOpen {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 2} :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hann.mem_nhds (show w ∈ _ from ⟨h₁, h₂⟩)] with v hv
        obtain ⟨-, hv₂, hv'⟩ := annulus_mem c' hc' hv.1 hv.2
        show f₂.symm (oldMap c' (e'.symm v)) = _
        rw [hv']
        exact f₂.left_inv hv₂
      rw [areaJacobian_congr hcong]
      exact hCT w ⟨mem_closedBall_zero_iff.2 h₂.le, h₁.le⟩
  have hWm : ∀ i, MeasurableSet (W i) := by
    rintro ((j | j) | _)
    · exact (measurableSet_chart_image_sdiff (hAB j).1 (hAB j).2.1 (hAB j).2.2).diff
        ((chartAt ℂ (cX j)).isOpen_inter_preimage_symm hdisc).measurableSet
    · exact (measurableSet_chart_image_sdiff (hABT j).1 (hABT j).2.1 (hABT j).2.2).diff
        ((chartAt ℂ (cT j)).isOpen_inter_preimage_symm hdiscT).measurableSet
    · exact ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hd' : ∀ i, ∀ z ∈ W i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F i) z := by
    rintro ((j | j) | _) z hz
    · exact mdifferentiableAt_real_of_complex (hXpart j z hz).1
    · exact mdifferentiableAt_real_of_complex (hTpart j z hz).1
    · exact mdifferentiableAt_real_of_complex (hmid z hz.1 hz.2).1
  have hpos : ∀ i, ∀ z ∈ W i, 0 < areaJacobian g' (F i) z := by
    rintro ((j | j) | _) z hz
    · exact (hXpart j z hz).2.1
    · exact (hTpart j z hz).2.1
    · exact (hmid z hz.1 hz.2).2.1
  have hcover : ∀ y, ∃ i, ∃ z ∈ W i, F i z = y := fun y => by
    rcases model_cases c' hc' y with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨w, h₁, h₂, rfl⟩
    · obtain ⟨j, hj, -⟩ := huniq x
      have hxs := (hAB j).2.2 hj.1
      refine ⟨.inl (.inl j), chartAt ℂ (cX j) x, ⟨mem_image_of_mem _ hj, fun h => hx ?_⟩, ?_⟩
      · have h2 := h.2
        rwa [mem_preimage, (chartAt ℂ (cX j)).left_inv hxs] at h2
      · show oldMap c' ((chartAt ℂ (cX j)).symm (chartAt ℂ (cX j) x)) = _
        rw [(chartAt ℂ (cX j)).left_inv hxs]
    · obtain ⟨j, hj, -⟩ := huniqT t
      have hxs := (hABT j).2.2 hj.1
      refine ⟨.inl (.inr j), chartAt ℂ (cT j) t, ⟨mem_image_of_mem _ hj, fun h => ht ?_⟩, ?_⟩
      · have h2 := h.2
        rwa [mem_preimage, (chartAt ℂ (cT j)).left_inv hxs] at h2
      · show newMap c' ((chartAt ℂ (cT j)).symm (chartAt ℂ (cT j) t)) = _
        rw [(chartAt ℂ (cT j)).left_inv hxs]
    · exact ⟨.inr (), w, ⟨h₁, h₂⟩, rfl⟩
  refine (lintegral_areaDensity_le_of_cover hg' hWm hd' hpos hcover hΩ hZ hlift hD hh hneg hN
    hcompact hcount).trans (mul_le_mul' ?_ le_rfl)
  simp only [Fintype.sum_sum_type, hK]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact Finset.sum_le_sum fun j _ => le_of_eq_of_le (setLIntegral_congr_fun (hWm (.inl (.inl j)))
      fun z hz => congrArg ENNReal.ofReal (hXpart j z hz).2.2) (lintegral_mono_set sdiff_subset)
  · exact Finset.sum_le_sum fun j _ => le_of_eq_of_le (setLIntegral_congr_fun (hWm (.inl (.inr j)))
      fun z hz => congrArg ENNReal.ofReal (hTpart j z hz).2.2) (lintegral_mono_set sdiff_subset)
  · rw [Fintype.sum_unique]
    calc ∫⁻ z in W (.inr default), ENNReal.ofReal (areaJacobian g' (F (.inr default)) z)
        ≤ ∫⁻ _ in W (.inr default), ENNReal.ofReal (C + CT) :=
          setLIntegral_mono measurable_const fun z hz =>
            ENNReal.ofReal_le_ofReal (hmid z hz.1 hz.2).2.2
      _ ≤ ∫⁻ _ in ball (0 : ℂ) 2, ENNReal.ofReal (C + CT) :=
          lintegral_mono_set fun z hz => mem_ball_zero_iff.2 hz.2
      _ = ENNReal.ofReal (C + CT) * volume (ball (0 : ℂ) 2) := setLIntegral_const _ _

end FloerAnalysis.Stab

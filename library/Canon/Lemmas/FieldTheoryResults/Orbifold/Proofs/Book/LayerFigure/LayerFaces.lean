/-
The faces of the layers of the reference pattern in the straight coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerPoles

/-!
# The faces of the layers

Two tetrahedra of layers glued over a shared edge are linear on the two sides of their face in
one chart, on opposite sides as they do not overlap.  A face on the roof is the restriction of a
local diffeomorphism that continues below the roof, and a face at the top is a product with the
collar up to a change of the depth that is smooth but not linear.

## Main results

* `FieldTheoryResults.Orbifold.exists_layerReading`: two layer tetrahedra at their common face.
* `FieldTheoryResults.Orbifold.exists_oldGerm`: a layer tetrahedron at its face on the roof.
* `FieldTheoryResults.Orbifold.chart_freshFace`: a layer tetrahedron at its face at the top.
-/

open Set Filter Function Topology DefectTQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.TetraSystem (faceDiffeo inward faceWeights)
open scoped Manifold ContDiff
open Canon.HandlebodyProfile (Surface)
open Canon.StandardSurface (lift plane)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A local diffeomorphism has a chart through it: a local inverse read from the value. -/
theorem exists_centredInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {q : M → E} {p : M} (hq : IsLocalDiffeomorphAt J 𝓘(ℝ, E) ∞ q p) :
    ∃ c : E → M, IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ c 0 ∧ c 0 = p ∧
      (∀ᶠ z in 𝓝 0, q (c z) = q p + z) ∧
      ∃ U ∈ 𝓝 p, InjOn q U ∧ ∀ y ∈ U, c (q y - q p) = y := by
  obtain ⟨Φ, hp, hΦ⟩ := hq
  have hqp : q p = Φ p := hΦ hp
  have ht : Φ p ∈ Φ.target := Φ.map_source' hp
  have hsymm : IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ Φ.symm (q p + ContinuousLinearEquiv.refl ℝ E 0) :=
    ⟨Φ.symm, by show q p + (0 : E) ∈ Φ.target; rw [add_zero, hqp]; exact ht, fun _ _ => rfl⟩
  refine ⟨fun z => Φ.symm (q p + z),
    (isLocalDiffeomorphAt_add_linear (q p) (ContinuousLinearEquiv.refl ℝ E) 0).comp J M hsymm,
    by show Φ.symm (q p + 0) = p; rw [add_zero, hqp]; exact Φ.left_inv' hp, ?_,
    Φ.source, Φ.open_source.mem_nhds hp, fun y hy y' hy' e => ?_, fun y hy => ?_⟩
  · have ht' : ∀ᶠ z : E in 𝓝 0, q p + z ∈ Φ.target :=
      ((continuous_const.add continuous_id).tendsto' 0 (Φ p) (by simp [hqp])).eventually
        (Φ.open_target.mem_nhds ht)
    filter_upwards [ht'] with z hz
    exact (hΦ (Φ.map_target' hz)).trans (Φ.right_inv' hz)
  · rw [hΦ hy, hΦ hy'] at e
    exact Φ.toPartialEquiv.injOn hy hy' e
  · show Φ.symm (q p + (q y - q p)) = y
    rw [add_sub_cancel, hΦ hy]
    exact Φ.left_inv' hy

/-- Near the centre of a face the tetrahedron is near the centre. -/
theorem eventually_faceMap_mem {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    (a : Fin T.card × Fin 4) {U : Set W} (hU : U ∈ 𝓝 (T.faceMap a 0)) :
    ∀ᶠ w in 𝓝 0, 0 ≤ w.2.2 → T.faceMap a w ∈ U := by
  have h := T.continuousOn_faceMap a 0 ⟨Metric.mem_ball_self (by norm_num), le_refl (0 : ℝ)⟩
  rw [inter_comm, continuousWithinAt_inter (Metric.ball_mem_nhds 0 (by norm_num))] at h
  exact eventually_nhdsWithin_iff.1 (h.tendsto.eventually hU)

/-- The weights of the centre of a face. -/
theorem bary_faceDiffeo_zero (j : Fin 4) :
    DualModel.bary (faceDiffeo j 0) j = 0 ∧
      ∀ m, DualModel.bary (faceDiffeo j 0) (j.succAbove m) = 1 / 3 := by
  refine ⟨by simp [TetraSystem.bary_faceDiffeo_self], fun m => ?_⟩
  rw [TetraSystem.bary_faceDiffeo_succAbove]
  fin_cases m <;> simp [faceWeights]

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K)
  (hN : ∀ x q, δ x q = referenceTriangle g N x q)
  {T : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier)}
  {a b : Fin T.card × Fin 4} {x x' : RegionIndex g} {c c' after after' : Bool} {k k' : Fin 3}

include hK in
/-- The centre of a face over a shared edge has its foot inside. -/
theorem planeProfile_pos_of_shared {l : Fin 3} {x₁ : RegionIndex g} {l₁ : Fin 3}
    (hx : regionAcross x l = some (x₁, l₁)) (hl : l ≠ k) {j : Fin 4}
    (hj : j = liftPosition k l) (q : stdSimplex ℝ (Fin 4))
    (hq0 : q j = 0) (hq : ∀ i, i ≠ j → 0 < q i) :
    0 < planeProfile g (δ x (stdSimplex.map k.predAbove q)) := by
  subst hj
  refine (hK.profile_pos_iff x _).2 (regionPoint_mem_of_inner h hx ?_ fun m hm => ?_)
  · rw [collapse_apply_other k l hl]
    exact hq0
  · rcases eq_or_ne m k with rfl | hmk
    · rw [collapse_apply_corner true]
      exact add_pos (hq _ (liftPosition_spec true m l hl).2.1.symm)
        (hq _ (liftPosition_spec true m l hl).1.symm)
    · rw [collapse_apply_other k m hmk]
      refine hq _ fun e => hm ?_
      rw [← (liftPosition_spec true k m hmk).2.2.1, e, (liftPosition_spec true k l hl).2.2.1]

include hN

/-- A tetrahedron of a layer at a face in the coordinates. -/
theorem layerCoord_faceMap
    (hca : ∀ y, T.cell a.1 y =
      (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (hs : 0 ≤ w.2.2) :
    layerCoord g N (T.faceMap a w) =
      ∑ i, DualModel.bary (faceDiffeo a.2 w) i • layerVertex x after k i :=
  layerCoord_chart hδ hK hN hca (TetraSystem.faceDiffeo_mem_openStar a.2 hw hs).1

/-- At the centre of a face below the top with its foot inside the coordinates are a chart. -/
theorem isLocalDiffeomorphAt_layerCoord_centre
    (hca : ∀ y, T.cell a.1 y =
      (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y)
    (ha : a.2 ≠ freshPosition after k)
    (hp : ∀ q : stdSimplex ℝ (Fin 4), q a.2 = 0 → (∀ i, i ≠ a.2 → 0 < q i) →
      0 < planeProfile g (δ x (stdSimplex.map k.predAbove q))) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (layerCoord g N) (T.faceMap a 0) := by
  obtain ⟨h0, h1⟩ := bary_faceDiffeo_zero a.2
  have hmem := (TetraSystem.faceDiffeo_mem_openStar a.2 (w := 0)
    (Metric.mem_ball_self (by norm_num)) le_rfl).1
  have hpos : ∀ i, i ≠ a.2 → 0 < DualModel.bary (faceDiffeo a.2 0) i := fun i hi => by
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [h1 m]
    norm_num
  rw [TetraSystem.faceMap, T.chart_of_mem hmem, hca]
  exact isLocalDiffeomorphAt_layerCoord_layerPoint hδ hK hN c (hpos _ (Ne.symm ha))
    (hp _ h0 hpos)

/-- **Two tetrahedra of layers at their common face**: in one chart, a translate of the straight
coordinates, linear on the two sides and on opposite sides. -/
theorem exists_layerReading (hab : T.mate a = some b)
    (hca : ∀ y, T.cell a.1 y =
      (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y)
    (hcb : ∀ y, T.cell b.1 y =
      (doublePattern hδ hK).layerPoint after' (doubleIndex g (x', c'), k') y)
    (ha : a.2 ≠ freshPosition after k)
    (hp : ∀ q : stdSimplex ℝ (Fin 4), q a.2 = 0 → (∀ i, i ≠ a.2 → 0 < q i) →
      0 < planeProfile g (δ x (stdSimplex.map k.predAbove q))) :
    ∃ (χ : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier)
      (A B : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ) (m ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ 0 ∧
      (∀ w, m w = w.2.2) ∧ m (0, 0, 1) = 1 ∧
      (∀ w, 0 < m w → 0 < ℓ (A w)) ∧ (∀ w, m w < 0 → ℓ (B w) < 0) ∧
      (∀ w, m w = 0 → A w = B w) ∧
      (∀ᶠ w in 𝓝 0, T.sew a b w = χ (if 0 ≤ m w then A w else B w)) ∧
      (∀ᶠ z in 𝓝 0, layerCoord g N (χ z) = layerCoord g N (T.sew a b 0) + z) ∧
      (∀ w, layerCoord g N (T.sew a b 0) + A w =
        ∑ i, DualModel.bary (faceDiffeo b.2 w) i • layerVertex x' after' k' i) ∧
      ∀ w, layerCoord g N (T.sew a b 0) + B w =
        ∑ i, DualModel.bary (faceDiffeo a.2 (w.1, w.2.1, -w.2.2)) i • layerVertex x after k i := by
  have hball : Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∈ 𝓝 0 := Metric.ball_mem_nhds 0 (by norm_num)
  have h00 : (0 : ℝ × ℝ × ℝ) ∈ Metric.ball 0 (1 / 12) := Metric.mem_ball_self (by norm_num)
  have hs0 : T.sew a b 0 = T.faceMap a 0 := by
    rw [T.sew_of_le a b (w := (0 : ℝ × ℝ × ℝ)) le_rfl]
    simp [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl]
  obtain ⟨χ, hχ, -, hχv, U, hU, hinj, hχU⟩ :=
    exists_centredInverse (isLocalDiffeomorphAt_layerCoord_centre hδ hK hN hca ha hp)
  obtain ⟨A₁, hA₁⟩ := exists_faceReading (layerVertex_independent x after k) a.2
  obtain ⟨A, hA⟩ := exists_faceReading (layerVertex_independent x' after' k') b.2
  set v := layerCoord g N (T.faceMap a 0)
  have hva : ∑ i, DualModel.bary (faceDiffeo a.2 0) i • layerVertex x after k i = v :=
    (layerCoord_faceMap hδ hK hN hca h00 le_rfl).symm
  have hvb : ∑ i, DualModel.bary (faceDiffeo b.2 0) i • layerVertex x' after' k' i = v := by
    rw [← layerCoord_faceMap hδ hK hN hcb h00 le_rfl, ← TetraSystem.faceMap_mate hab h00 rfl]
  simp only [hva] at hA₁
  simp only [hvb] at hA
  -- on the plane of the face the two readings agree
  have hplane : ∀ w : ℝ × ℝ × ℝ, w.2.2 = 0 → A w = A₁ w := fun w hw => by
    obtain ⟨t, ht, htw⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 12 by norm_num) ‖w‖
    have hb : t • w ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      linarith
    have h0 : (t • w).2.2 = 0 := by simp [hw]
    have e := layerCoord_faceMap hδ hK hN hca hb h0.ge
    rw [TetraSystem.faceMap_mate hab hb h0, layerCoord_faceMap hδ hK hN hcb hb h0.ge, hA, hA₁,
      map_smul, map_smul, add_right_inj] at e
    exact smul_right_injective _ ht.ne' e
  let flip : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ))
  have hflip : ∀ w, flip w = (w.1, w.2.1, -w.2.2) := fun _ => rfl
  let B : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := flip.trans A₁
  have hB : ∀ w, B w = A₁ (w.1, w.2.1, -w.2.2) := fun _ => rfl
  let m : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hm : ∀ w, m w = w.2.2 := fun _ => rfl
  have hAB : ∀ w, m w = 0 → A w = B w := fun w hw => by
    rw [hB, show -w.2.2 = w.2.2 by rw [← hm, hw, neg_zero]]
    exact hplane w hw
  set ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := m.comp (A.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) with hℓ
  have hℓA : ∀ w, ℓ (A w) = m w := fun w => by simp [hℓ]
  set e₃ : ℝ × ℝ × ℝ := (0, 0, 1)
  set r := A.symm (A₁ e₃)
  -- the sewn chart in the coordinates
  have hread : ∀ᶠ w in 𝓝 0, T.sew a b w ∈ U ∧
      layerCoord g N (T.sew a b w) = v + if 0 ≤ m w then A w else B w := by
    have hin : ∀ᶠ w in 𝓝 0, T.sew a b w ∈ U :=
      ((TetraSystem.continuousOn_sew hab).continuousAt hball).preimage_mem_nhds (hs0 ▸ hU)
    filter_upwards [hin, hball] with w hwU hw
    refine ⟨hwU, ?_⟩
    rcases le_or_gt w.2.2 0 with hs | hs
    · rw [T.sew_of_le a b hs, layerCoord_faceMap hδ hK hN hca (TetraSystem.reflect_mem_ball hw)
        (show 0 ≤ -w.2.2 by linarith), hA₁, ← hB]
      split_ifs with h
      · rw [hAB w (le_antisymm hs h)]
      · rfl
    · rw [T.sew_of_lt a b hs, layerCoord_faceMap hδ hK hN hcb hw hs.le, hA,
        if_pos (show 0 ≤ m w from hs.le)]
  -- the two sides do not overlap
  have hr : m r < 0 := by
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h0 | hpos
    · have e : A r = A₁ r := hplane r h0.symm
      rw [A.apply_symm_apply] at e
      have := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) (A₁.injective e)
      rw [show r.2.2 = m r from rfl, ← h0] at this
      simp [e₃] at this
    · have hsmall : ∀ z : ℝ × ℝ × ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
          t • z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∧ T.sew a b (t • z) ∈ U ∧
            layerCoord g N (T.sew a b (t • z)) =
              v + if 0 ≤ m (t • z) then A (t • z) else B (t • z) := fun z =>
        (((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ z)).mono_left
          nhdsWithin_le_nhds).eventually (Filter.Eventually.and hball hread)
      obtain ⟨t, ⟨hzb, hzU, hz⟩, ⟨hrb, hrU, hrd⟩, ht⟩ :=
        ((hsmall (-e₃)).and ((hsmall r).and self_mem_nhdsWithin)).exists
      replace ht : 0 < t := ht
      rw [if_neg (by simp [hm, e₃, ht])] at hz
      rw [if_pos (by rw [map_smul, smul_eq_mul]; positivity)] at hrd
      have hBe : B (t • -e₃) = A (t • r) := by
        rw [map_smul, map_smul, A.apply_symm_apply, hB]
        simp [e₃]
      have heq := TetraSystem.injOn_sew hab hzb hrb (hinj hzU hrU (by rw [hz, hrd, hBe]))
      have := congrArg m heq
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        show m (-e₃) = -1 from by simp [hm, e₃]] at this
      nlinarith
  refine ⟨χ, A, B, m, ℓ, hχ, hm, rfl, fun w hw => (hℓA w).symm ▸ hw, fun w hw => ?_, hAB,
    ?_, hs0 ▸ hχv, fun w => by rw [hs0]; exact (hA w).symm,
    fun w => by rw [hs0, hB]; exact (hA₁ _).symm⟩
  · have hsplit : B w = A (w.1, w.2.1, 0) + (-w.2.2) • A₁ e₃ := by
      rw [hplane (w.1, w.2.1, 0) rfl, ← map_smul, ← map_add, hB]
      exact congrArg A₁ (by simp [e₃])
    have e : ℓ (B w) = -w.2.2 * m r := by
      rw [hsplit, map_add, map_smul, hℓA]
      simp [hℓ, r, hm]
    rw [e]
    exact mul_neg_of_pos_of_neg (neg_pos.2 (hm w ▸ hw)) hr
  · filter_upwards [hread] with w ⟨hwU, hw⟩
    exact (hχU _ hwU).symm.trans (by rw [hw, add_sub_cancel_left])

/-- **A tetrahedron of a layer at its face on the roof**: near the centre it continues as a local
diffeomorphism below the roof. -/
theorem exists_oldGerm
    (hcb : ∀ y, T.cell b.1 y = (doublePattern hδ hK).layerPoint after
      (doubleIndex g (x, c), poleIdx (regionAbove x)) y)
    (hb : b.2 = oldPosition after (poleIdx (regionAbove x))) :
    ∃ G : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ G 0 ∧
      ∀ᶠ w in 𝓝 0, (0 ≤ w.2.2 → T.faceMap b w = G w) ∧
        (w.2.2 ≤ 0 → G w ∈ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false))) ∧
        layerCoord g N (G w) = ∑ i, DualModel.bary (faceDiffeo b.2 w) i •
          layerVertex x after (poleIdx (regionAbove x)) i := by
  set k := poleIdx (regionAbove x) with hk
  set P := doublePattern hδ hK
  set f := freshPosition after k
  obtain ⟨hb0, hb1⟩ := bary_faceDiffeo_zero b.2
  have hne : b.2 ≠ f := hb ▸ (position_spec after k).1
  have hpos : ∀ i, i ≠ b.2 → 0 < DualModel.bary (faceDiffeo b.2 0) i := fun i hi => by
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [hb1 m]
    norm_num
  -- the collapsed weights
  let Z : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun w m =>
    ∑ i, if k.predAbove i = m then DualModel.bary (faceDiffeo b.2 w) i else 0
  have hbary : Continuous fun w => DualModel.bary (faceDiffeo b.2 w) :=
    DualModel.continuous_bary.comp (faceDiffeo b.2).continuous
  have hZ : Continuous Z := continuous_pi fun m => continuous_finsetSum _ fun i _ => by
    split_ifs
    · exact (continuous_apply i).comp hbary
    · exact continuous_const
  have hZsum : ∀ w, ∑ m, Z w m = 1 := fun w => by
    rw [← DualModel.sum_bary (faceDiffeo b.2 w), Finset.sum_comm]
    simp
  have hY0 := (TetraSystem.faceDiffeo_mem_openStar b.2 (w := 0)
    (Metric.mem_ball_self (by norm_num)) le_rfl).1
  set y₀ : stdSimplex ℝ (Fin 4) := ⟨_, hY0⟩
  have hZ0 : Z 0 = (stdSimplex.map k.predAbove y₀).1 := funext fun m => (map_coord _ y₀ m).symm
  have hposZ : ∀ m, 0 < stdSimplex.map k.predAbove y₀ m := fun m => by
    rcases eq_or_ne m k with rfl | hm
    · rw [collapse_apply_corner after]
      exact add_pos_of_nonneg_of_pos (stdSimplex.zero_le y₀ _) (hpos _ (Ne.symm hne))
    · rw [collapse_apply_other k m hm]
      exact hpos _ (hb ▸ (liftPosition_spec after k m hm).2.1)
  obtain ⟨χ, hχ, -, hχv, U, hU, hinj, hχU⟩ := exists_centredInverse
    (isLocalDiffeomorphAt_layerCoord_centre hδ hK hN hcb hne fun q hq0 hq => hδ.pos _ _ fun m => by
      rcases eq_or_ne m k with rfl | hm
      · rw [collapse_apply_corner after]
        exact add_pos_of_nonneg_of_pos (stdSimplex.zero_le q _) (hq _ (Ne.symm hne))
      · rw [collapse_apply_other k m hm]
        exact hq _ (hb ▸ (liftPosition_spec after k m hm).2.1))
  obtain ⟨A, hA⟩ := exists_faceReading (layerVertex_independent x after k) b.2
  set v := layerCoord g N (T.faceMap b 0)
  have hv : ∑ i, DualModel.bary (faceDiffeo b.2 0) i • layerVertex x after k i = v :=
    (layerCoord_faceMap hδ hK hN hcb (Metric.mem_ball_self (by norm_num)) le_rfl).symm
  simp only [hv] at hA
  refine ⟨χ ∘ A, (A.toDiffeomorph.isLocalDiffeomorph 0).comp _ _
    (show IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (A 0) by
      rw [map_zero]; exact hχ), ?_⟩
  have htA : Tendsto (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (𝓝 0) (𝓝 0) :=
    A.continuous.tendsto' 0 0 (map_zero _)
  -- the point with these weights, for weights near the centre
  classical
  let Q : ℝ × ℝ × ℝ → stdSimplex ℝ (Fin 3) := fun w =>
    if h : Z w ∈ stdSimplex ℝ (Fin 3) then ⟨Z w, h⟩ else stdSimplex.map k.predAbove y₀
  have hmem : ∀ᶠ w in 𝓝 0, Z w ∈ stdSimplex ℝ (Fin 3) := by
    have : ∀ᶠ w in 𝓝 0, ∀ m, 0 ≤ Z w m := eventually_all.2 fun m =>
      ((((continuous_apply m).comp hZ).tendsto' 0 (Z 0 m) rfl).eventually
        (eventually_gt_nhds (hZ0 ▸ hposZ m))).mono fun _ h => h.le
    exact this.mono fun w hw => ⟨hw, hZsum w⟩
  have hQ : Tendsto Q (𝓝 0) (𝓝 (stdSimplex.map k.predAbove y₀)) :=
    tendsto_subtype_rng.2 ((hZ.tendsto' 0 _ hZ0).congr' (hmem.mono fun w hw => by
      simp [Q, dif_pos hw]))
  let P' : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier := fun w =>
    cylinderLevel _ (projIcc (0 : ℝ) 1 zero_le_one (1 - DualModel.bary (faceDiffeo b.2 w) f / 2),
      P.tri (doubleIndex g (x, c)) (Q w))
  have hP'0 : cylinderLevel _ (projIcc (0 : ℝ) 1 zero_le_one (1 - y₀ f / 2),
      P.tri (doubleIndex g (x, c)) (stdSimplex.map k.predAbove y₀)) = T.faceMap b 0 := by
    rw [TetraSystem.faceMap, T.chart_of_mem hY0, hcb]
    refine congrArg (cylinderLevel _) (Prod.ext ?_ rfl)
    exact projIcc_of_mem zero_le_one _
  have hP' : ∀ᶠ w in 𝓝 0, P' w ∈ U := by
    refine (Tendsto.eventually ?_ hU)
    rw [← hP'0]
    exact ((cylinderLevel _).continuous.tendsto _).comp
      ((((continuous_projIcc.comp (continuous_const.sub
        (((continuous_apply f).comp hbary).div_const 2))).tendsto' 0 _ rfl).prodMk_nhds
        (((P.tri _).continuous.tendsto _).comp hQ)))
  have hf : ∀ᶠ w in 𝓝 0, 0 < DualModel.bary (faceDiffeo b.2 w) f ∧
      DualModel.bary (faceDiffeo b.2 w) f < 1 := by
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have ht := ((continuous_apply f).comp hbary).tendsto' 0 (1 / 3) (by simp [← hm, hb1 m])
    exact (ht.eventually (eventually_gt_nhds (by norm_num))).and
      (ht.eventually (eventually_lt_nhds (by norm_num)))
  filter_upwards [htA.eventually hχv, eventually_faceMap_mem T b hU,
    Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num), hmem, hP', hf,
    ((hχ.contMDiffAt.continuousAt.tendsto.comp htA).eventually
      (show ∀ᶠ p in 𝓝 (χ 0), p ∈ U by
        have := hχU _ (mem_of_mem_nhds hU)
        rw [sub_self] at this
        rwa [this]))]
    with w hcoord hFw hw hZw hPw ⟨hf0, hf1⟩ hGw
  have hG : layerCoord g N (χ (A w)) = ∑ i, DualModel.bary (faceDiffeo b.2 w) i •
      layerVertex x after k i := by rw [hcoord, hA]
  refine ⟨fun hs => hinj (hFw hs) hGw ?_, fun hs => ?_, hG⟩
  · exact (layerCoord_faceMap hδ hK hN hcb hw hs).trans hG.symm
  set t := 1 - DualModel.bary (faceDiffeo b.2 w) f / 2 with ht
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq : Q w = ⟨Z w, hZw⟩ := dif_pos hZw
  -- the continuation is the point with these weights
  have e : χ (A w) = P' w := by
    refine hinj hGw hPw (hG.trans ?_)
    rw [sum_layerVertex x after k (DualModel.sum_bary _) (q := ⟨Z w, hZw⟩) (fun m => rfl)]
    simp only [P', layerCoord, SurfacePattern.cylinderDiffeomorph_level, P, doublePattern_tri, hq,
      hN]
    rw [plane_sheet (planeProfile_referenceTriangle x _).1, referenceChart_triangle]
    exact congrArg (Cell.toSpace _) (congrArg Subtype.val (projIcc_of_mem zero_le_one ht01)).symm
  rw [comp_apply, e]
  -- below the product of the two roofs
  have hroof : ∀ q, P.roof (doublePole g δ true) (P.tri (doubleIndex g (x, c)) q) *
      P.roof (doublePole g δ false) (P.tri (doubleIndex g (x, c)) q) = 1 - q k / 2 := fun q => by
    simp only [SurfacePattern.roof, P, doublePattern_cornerWeight, k]
    cases regionAbove x <;> simp
  have hq1 : (Q w) k / 2 ≤ DualModel.bary (faceDiffeo b.2 w) f / 2 := by
    have e1 : Z w k = DualModel.bary (faceDiffeo b.2 w) (oldPosition after k) +
        DualModel.bary (faceDiffeo b.2 w) f := by
      refine (show ∀ (a' : Bool) (l : Fin 3) (y : Fin 4 → ℝ),
        (∑ i, if l.predAbove i = l then y i else 0) =
          y (oldPosition a' l) + y (freshPosition a' l) from fun a' l y => ?_) after k _
      rw [Fin.sum_univ_four]
      cases a' <;> fin_cases l <;> simp [oldPosition, freshPosition, predAbove_apply] <;> ring
    have e2 : DualModel.bary (faceDiffeo b.2 w) (oldPosition after k) = w.2.2 / 4 := by
      rw [← hb, TetraSystem.bary_faceDiffeo_self]
    rw [hq]
    show Z w k / 2 ≤ _
    linarith
  set u := P.tri (doubleIndex g (x, c)) (Q w) with hu
  set ρ := P.roof (doublePole g δ true) u * P.roof (doublePole g δ false) u
  have hρ : 0 < ρ ∧ t ≤ ρ := by
    refine ⟨mul_pos (lt_of_lt_of_le (by norm_num) (P.roof_mem _ _).1)
      (lt_of_lt_of_le (by norm_num) (P.roof_mem _ _).1), ?_⟩
    rw [show ρ = _ from hroof (Q w)]
    linarith
  refine ⟨cylinderLevel _ (⟨t / ρ, div_nonneg ht01.1 hρ.1.le, (div_le_one hρ.1).2 hρ.2⟩, u), ?_⟩
  have eP : P' w = cylinderLevel _ (⟨t, ht01⟩, u) := by
    simp only [P', u]
    rw [projIcc_of_mem zero_le_one ht01]
  rw [eP]
  obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_shrink (doublePole g δ true)
    (P.shrink (doublePole g δ false) (cylinderLevel _
      (⟨t / ρ, div_nonneg ht01.1 hρ.1.le, (div_le_one hρ.1).2 hρ.2⟩, u)))
  obtain ⟨h₃, h₄⟩ := P.cylinderDiffeomorph_shrink (doublePole g δ false) (cylinderLevel _
      (⟨t / ρ, div_nonneg ht01.1 hρ.1.le, (div_le_one hρ.1).2 hρ.2⟩, u))
  rw [SurfacePattern.cylinderDiffeomorph_level] at h₃ h₄
  refine (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective
    (Prod.ext (Subtype.ext (h₁.trans ?_)) ((h₂.trans h₄).trans ?_))
  · rw [h₃, h₄]
    refine Eq.trans ?_ (congrArg (fun z : Icc (0 : ℝ) 1 × _ => (z.1 : ℝ))
      (SurfacePattern.cylinderDiffeomorph_level _)).symm
    show t / ρ * P.roof (doublePole g δ false) u * P.roof (doublePole g δ true) u = t
    rw [mul_assoc, mul_comm (P.roof (doublePole g δ false) u)]
    exact div_mul_cancel₀ t hρ.1.ne'
  · exact (congrArg Prod.snd (SurfacePattern.cylinderDiffeomorph_level _)).symm

omit hN in
/-- **A tetrahedron of a layer at its face at the top**: a product with the collar over the germ
of the triangle, the depth changed smoothly. -/
theorem chart_freshFace {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)
    {T' : TetraSystem (BordismB.cylinder S).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)} {b' : Fin T'.card × Fin 4}
    {i : Fin P.card} {k₀ : Fin 3}
    (hcb : ∀ y, T'.cell b'.1 y = P.layerPoint after (i, k₀) y)
    (hb : b'.2 = freshPosition after k₀) :
    ∀ᶠ w in 𝓝 0, 0 ≤ w.2.2 → T'.faceMap b' w = (BordismB.cylinder S).outCollar
      (Manifold.halfLineMk (w.2.2 / (8 - 2 * w.2.2)),
        P.centreGerm i (w.1 - w.2.2 / 12 + (if k₀ = 0 then w.2.2 / 4 else 0),
          w.2.1 - w.2.2 / 12 + (if k₀ = 1 then w.2.2 / 4 else 0))) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num)]
    with w hw hs
  have hmem := (TetraSystem.faceDiffeo_mem_openStar b'.2 hw hs).1
  set y : stdSimplex ℝ (Fin 4) := ⟨_, hmem⟩
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hw
  have hyf : y (freshPosition after k₀) = w.2.2 / 4 := by
    show DualModel.bary (faceDiffeo b'.2 w) (freshPosition after k₀) = _
    rw [← hb, TetraSystem.bary_faceDiffeo_self]
  have hys : ∀ m, y ((freshPosition after k₀).succAbove m) =
      faceWeights w.1 w.2.1 m - w.2.2 / 12 := fun m => by
    show DualModel.bary (faceDiffeo b'.2 w) ((freshPosition after k₀).succAbove m) = _
    rw [← hb, TetraSystem.bary_faceDiffeo_succAbove]
  -- the collapsed weights are those of the germ
  have hz : ∀ m, stdSimplex.map k₀.predAbove y m = ![1 / 3 + (w.1 - w.2.2 / 12 +
      (if k₀ = 0 then w.2.2 / 4 else 0)), 1 / 3 + (w.2.1 - w.2.2 / 12 +
      (if k₀ = 1 then w.2.2 / 4 else 0)), 1 / 3 - (w.1 - w.2.2 / 12 +
      (if k₀ = 0 then w.2.2 / 4 else 0)) - (w.2.1 - w.2.2 / 12 +
      (if k₀ = 1 then w.2.2 / 4 else 0))] m := fun m => by
    rw [map_coord, Fin.sum_univ_succAbove _ (freshPosition after k₀),
      (position_spec after k₀).2.2.1]
    simp only [(position_spec after k₀).2.2.2.1, hyf, hys, Fin.sum_univ_three]
    fin_cases k₀ <;> fin_cases m <;> simp [faceWeights] <;> ring
  have hzmem : (![1 / 3 + (w.1 - w.2.2 / 12 + (if k₀ = 0 then w.2.2 / 4 else 0)), 1 / 3 +
      (w.2.1 - w.2.2 / 12 + (if k₀ = 1 then w.2.2 / 4 else 0)), 1 / 3 - (w.1 - w.2.2 / 12 +
      (if k₀ = 0 then w.2.2 / 4 else 0)) - (w.2.1 - w.2.2 / 12 +
      (if k₀ = 1 then w.2.2 / 4 else 0))] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) := by
    rw [show _ = ((stdSimplex.map k₀.predAbove y : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) from
      (funext hz).symm]
    exact (stdSimplex.map k₀.predAbove y).2
  rw [TetraSystem.faceMap, T'.chart_of_mem hmem, hcb]
  refine (BordismB.cylinderDiffeomorph S).injective ?_
  refine Eq.trans ?_ (BordismB.cylinderDiffeomorph_outCollar S _).symm
  obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_layerPoint after (i, k₀) y
  refine Prod.ext (Subtype.ext (h₁.trans ?_)) (h₂.trans ?_)
  · have h8 : (0 : ℝ) < 8 - 2 * w.2.2 := by linarith
    have hσ : BordismB.collarProfile
        (Manifold.halfLineCoord (Manifold.halfLineMk (w.2.2 / (8 - 2 * w.2.2)))) = w.2.2 / 8 := by
      rw [Manifold.halfLineCoord_mk_of_nonneg (div_nonneg hs h8.le), BordismB.collarProfile]
      rw [show (1 : ℝ) + 2 * (w.2.2 / (8 - 2 * w.2.2)) = 8 / (8 - 2 * w.2.2) by
        field_simp
        ring, div_div_div_cancel_right₀ h8.ne']
    show 1 - y (freshPosition after k₀) / 2 = _
    simp only [BordismB.cylinderOutCollar, hσ, hyf]
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    ring
  · show P.tri i _ = _
    simp only [BordismB.cylinderOutCollar, SurfacePattern.centreGerm, dif_pos hzmem]
    exact congrArg (P.tri i) (Subtype.ext (funext hz))

end FieldTheoryResults.Orbifold

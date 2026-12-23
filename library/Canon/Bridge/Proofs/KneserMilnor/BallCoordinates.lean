/-
Balls in space with collared rims have coordinates, and finitely many are moved to round ones.
-/
import Canon.Bridge.Proofs.KneserMilnor.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.BallFilling

/-!
# Round position of disjoint balls

A ball in space whose rim has a collar with one half outside it is the image of the closed unit
ball under coordinates of space, inside any open set that contains it.  By the disc theorem,
finitely many disjoint such balls inside the open unit ball are carried to round ones, one after
the other, by a homeomorphism fixed outside the unit ball.

* `KneserMilnor.exists_coordinates_ball`: the coordinates.
* `KneserMilnor.exists_round_balls`: the round position.
-/

open Set Metric Filter Function Topology

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

/-- A ball in space, outside which one half of a collar of its rim lies, and inside which the
other, is the image of the closed unit ball under coordinates inside a given open set around it. -/
theorem exists_coordinates_ball {d : S2 × Ioo (-1 : ℝ) 1 → E3} (hd : IsOpenEmbedding d)
    {K O : Set E3} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hfr : frontier K = range fun v => d (v, ⟨0, by simp⟩))
    (hneg : ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) < 0 → d (v, s) ∉ K)
    (hpos : ∀ v (s : Ioo (-1 : ℝ) 1), 0 < (s : ℝ) → d (v, s) ∈ interior K) :
    ∃ i : E3 → E3, IsOpenEmbedding i ∧ range i ⊆ O ∧ i '' closedBall 0 1 = K := by
  let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : K.Nonempty :=
    ⟨_, hK.isClosed.frontier_subset (hfr.symm.subset (mem_range_self v₀))⟩
  have hcne : Kᶜ.Nonempty := ⟨_, hneg v₀ ⟨-1 / 2, by norm_num⟩ (by norm_num)⟩
  let e : ℝ → Ioo (-1 : ℝ) 1 := ((Homeomorph.neg ℝ).trans Homeomorph.unitBall).trans
    (Homeomorph.setCongr (by rw [Real.ball_eq_Ioo]; norm_num))
  have heval : ∀ t, (e t : ℝ) = (√(1 + ‖-t‖ ^ 2))⁻¹ * -t := fun t => rfl
  have hesign : ∀ t, ((e t : ℝ) < 0 ↔ 0 < t) := fun t => by
    have : (0 : ℝ) < (√(1 + ‖-t‖ ^ 2))⁻¹ := by positivity
    rw [heval, mul_neg, neg_lt_zero, mul_pos_iff_of_pos_left this]
  have he0 : e 0 = ⟨0, by simp⟩ := Subtype.ext (by rw [heval]; simp)
  let D : Canon.UnitSphere 2 × ℝ → E3 := fun p => d (p.1, e p.2)
  have hD : IsOpenEmbedding D :=
    hd.comp (IsOpenEmbedding.id.prodMap (Homeomorph.isOpenEmbedding _))
  let G : E3 → ℝ := fun x => infDist x K - infDist x Kᶜ
  have hGout : ∀ x, 0 < G x ↔ x ∉ K := fun x => by
    refine ⟨fun h hx => ?_, fun hx => ?_⟩
    · simp only [G, infDist_zero_of_mem hx] at h
      linarith [infDist_nonneg (x := x) (s := Kᶜ)]
    · simp only [G, infDist_zero_of_mem (show x ∈ Kᶜ from hx), sub_zero]
      exact (hK.isClosed.notMem_iff_infDist_pos hne).1 hx
  have hG0 : ∀ x, G x = 0 ↔ x ∈ frontier K := fun x => by
    rw [hK.isClosed.frontier_eq, Set.mem_sdiff, ← mem_compl_iff (interior K), ← closure_compl,
      mem_closure_iff_infDist_zero hcne]
    refine ⟨fun h => ?_, fun ⟨hx, h⟩ => by simp [G, infDist_zero_of_mem hx, h]⟩
    have hx : x ∈ K := by_contra fun hn => ((hGout x).2 hn).ne' h
    exact ⟨hx, by simpa [G, infDist_zero_of_mem hx] using h⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : E3)
  have hG : Continuous G := (continuous_infDist_pt K).sub (continuous_infDist_pt Kᶜ)
  obtain ⟨i, hi, -, hiK⟩ := Canon.Smoothing.exists_ball_filling hD hG (fun u t => by
      rw [hGout, ← hesign t]
      refine ⟨fun h => ?_, hneg u (e t)⟩
      rcases lt_trichotomy (e t : ℝ) 0 with h' | h' | h'
      · exact h'
      · refine absurd (hK.isClosed.frontier_subset (hfr.symm.subset ⟨u, ?_⟩)) h
        simp only [D]
        rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = e t from Subtype.ext h'.symm]
      · exact absurd (interior_subset (hpos u _ h')) h)
    (ext fun x => (hG0 x).trans (by simp only [hfr, D, he0]))
    (ρ := M + 1) (fun x hx => (hGout x).2 fun h => by
      linarith [mem_closedBall_zero_iff.1 (hM h)])
  have hiK' : i '' closedBall 0 1 = K := hiK.trans (ext fun x =>
    ⟨fun h => by_contra fun hn => ((hGout x).2 hn).not_ge h,
      fun h => (not_lt.1 fun h' => (hGout x).1 h' h : G x ≤ 0)⟩)
  -- squeeze the coordinates into the open set
  obtain ⟨a, ha, haO⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
    (hO.preimage hi.continuous) (image_subset_iff.1 (hiK'.subset.trans hKO))
  rw [cthickening_closedBall ha.le zero_le_one] at haO
  obtain ⟨ρ, hρ, hρ1, hρlt, -⟩ := Canon.exists_isOpenEmbedding_squeeze (n := 3) ha
  refine ⟨i ∘ ρ, hi.comp hρ, range_subset_iff.2 fun v => haO
    (mem_closedBall_zero_iff.2 (by linarith [hρlt v])), ?_⟩
  rw [image_comp, image_congr fun z hz => hρ1 z (mem_closedBall_zero_iff.1 hz), image_id',
    hiK']

/-- Coordinates around a given centre carrying the closed unit ball onto a round ball, with values
in the ball of twice the radius. -/
private theorem exists_round_chart (p : E3) {r : ℝ} (hr : 0 < r) :
    ∃ k : E3 → E3, IsOpenEmbedding k ∧ range k ⊆ ball p (2 * r) ∧
      k '' closedBall 0 1 = closedBall p r := by
  obtain ⟨ρ, hρ, hρ1, hρlt, -⟩ := Canon.exists_isOpenEmbedding_squeeze (n := 3) one_pos
  let A : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft p)
  have hA : ∀ z, A z = p + r • z := fun z => rfl
  refine ⟨A ∘ ρ, A.isOpenEmbedding.comp hρ, range_subset_iff.2 fun v => ?_, ?_⟩
  · rw [mem_ball_iff_norm, comp_apply, hA, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    nlinarith [hρlt v]
  · rw [image_comp, image_congr fun z hz => hρ1 z (mem_closedBall_zero_iff.1 hz), image_id']
    ext y
    simp only [mem_image, mem_closedBall_zero_iff, mem_closedBall_iff_norm (E := E3) (a := p), hA]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hz
    · intro hy
      refine ⟨r⁻¹ • (y - p), ?_, by simp [smul_smul, hr.ne']⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
      exact (inv_mul_le_one₀ hr).2 hy

/-- **Round position.**  Finitely many disjoint balls with coordinates inside the open unit ball
are carried to round balls inside it by a homeomorphism fixed outside it. -/
theorem exists_round_balls {ι : Type*} [Finite ι] (i : ι → E3 → E3)
    (hi : ∀ e, IsOpenEmbedding (i e)) (hib : ∀ e, i e '' closedBall 0 1 ⊆ ball 0 1)
    (hd : Pairwise fun e e' => Disjoint (i e '' closedBall 0 1) (i e' '' closedBall 0 1)) :
    ∃ g : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) 1, g x = x) ∧
      ∀ e, ∃ p : E3, ∃ r > 0, g '' (i e '' closedBall 0 1) = closedBall p r := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ g : E3 ≃ₜ E3, (∀ x ∉ ball (0 : E3) 1, g x = x) ∧
      ∀ e ∈ s, ∃ p : E3, ∃ r > 0, g '' (i e '' closedBall 0 1) = closedBall p r by
    obtain ⟨g, hg, hgs⟩ := h Finset.univ
    exact ⟨g, hg, fun e => hgs e (Finset.mem_univ e)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _, fun _ _ => rfl, by simp⟩
  | @insert e s he ih =>
    obtain ⟨g, hg, hgs⟩ := ih
    -- the ball to be moved and an open connected set around it avoiding the others
    set L : ι → Set E3 := fun e => g '' (i e '' closedBall 0 1) with hL
    have hLc : ∀ e, IsCompact (L e) := fun e =>
      ((isCompact_closedBall 0 1).image (hi e).continuous).image g.continuous
    have hLb : L e ⊆ ball 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      exact h ((g.injective (hg _ h)).symm ▸ hib e hx)
    set W : Set E3 := ball 0 1 \ ⋃ e' ∈ {e' | e' ≠ e}, L e' with hW
    have hWo : IsOpen W := isOpen_ball.sdiff
      ((Set.toFinite _).isCompact_biUnion fun e' _ => hLc e').isClosed
    have hLW : L e ⊆ W := by
      refine subset_sdiff.2 ⟨hLb, Set.disjoint_iUnion₂_right.2 fun e' he' => ?_⟩
      exact disjoint_image_of_injective g.injective (hd (Ne.symm he'))
    set q := g (i e 0)
    have hq : q ∈ L e := mem_image_of_mem g (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
    set U := connectedComponentIn W q
    have hUo : IsOpen U := hWo.connectedComponentIn
    have hLU : L e ⊆ U := (((convex_closedBall _ _).isPreconnected.image _
      (hi e).continuous.continuousOn).image g g.continuous.continuousOn).subset_connectedComponentIn
        hq hLW
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo q (hLU hq)
    obtain ⟨k, hk, hkr, hkb⟩ := exists_round_chart q (half_pos hr)
    obtain ⟨G, hG, σ, hσ, hGk⟩ := exists_isMove_ball hUo isPreconnected_connectedComponentIn
      (fun x _ => ⟨id, IsOpenEmbedding.id, mem_range_self x⟩) (g.isOpenEmbedding.comp (hi e))
      (show (g ∘ i e) '' closedBall 0 1 ⊆ U by rw [image_comp]; exact hLU) hk
      (hkr.trans (by rwa [mul_div_cancel₀ r two_ne_zero]))
    refine ⟨g.trans G, fun x hx => ?_, fun e' he' => ?_⟩
    · rw [Homeomorph.trans_apply, hg x hx]
      exact hG.apply_of_notMem fun h => hx (connectedComponentIn_subset _ _ h).1
    rw [show g.trans G '' (i e' '' closedBall 0 1) = G '' L e' from image_comp G g _]
    rcases Finset.mem_insert.1 he' with rfl | he'
    · refine ⟨q, r / 2, half_pos hr, ?_⟩
      rw [← hkb, hL]
      dsimp only
      rw [← image_comp, ← image_comp]
      refine (image_congr (f := ⇑G ∘ (⇑g ∘ i e')) (g := k ∘ (σ • ·)) fun z hz => hGk z hz).trans ?_
      rw [image_comp]
      congr 1
      rcases hσ with rfl | rfl <;> simp
    · have hne : e' ≠ e := fun h => he (h ▸ he')
      obtain ⟨p, r', hr', hp⟩ := hgs e' he'
      refine ⟨p, r', hr', ?_⟩
      rw [← hp]
      refine (image_congr fun x hx => hG.apply_of_notMem fun h => ?_).trans (image_id' _)
      exact (connectedComponentIn_subset _ _ h).2 (mem_biUnion (x := e') hne hx)

end KneserMilnor

end

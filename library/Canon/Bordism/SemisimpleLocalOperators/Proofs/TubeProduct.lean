/-
Two tubes about the same sphere, next to each other and one above the other.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.TubeStrip

/-!
# Two tubes in the product with the line

The part of `K × ℝ` over an interval without two tubes over discs at different heights is composed
in two ways: of the sphere times the pair of pants and the part without one tube, and of two parts
without one tube, joined.

## Main definitions

* `RefinedNotions.IsTwoTubeStrip`: the part without two tubes.
* `RefinedNotions.joinPairs K`: the bordism which joins two parts.

## Main results

* `RefinedNotions.exists_comp_pants`, `exists_comp_joinPairs`: the two ways.
-/

open Set Function BordismB Module HandleCalculus.RoundAlgebra Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

variable {K : ClosedOrientedManifold 3} {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}

/-- A map carries a band to a band. -/
theorem isBand_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X} {E₂ : Type}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type} [TopologicalSpace X₂] [ChartedSpace H₂ X₂]
    [IsManifold I₂ 1 X₂] {o₂ : Manifold.Orientation I₂ X₂} {N : ClosedOrientedManifold 3}
    {γ : ℝ × N.carrier → X} (h : IsBand o γ) {F : X → X₂}
    (hF : ∀ x, IsLocalDiffeomorphAt I I₂ ∞ F x ∧ o.PreservesAt o₂ F x)
    (hFi : InjOn F (range γ)) : IsBand o₂ fun p => F (γ p) :=
  ⟨fun p => (h.1 p).comp _ _ (hF _).1, fun p q e => h.2.1 (hFi ⟨p, rfl⟩ ⟨q, rfl⟩ e),
    fun p => (hF _).2.comp (h.2.2 p) ((hF _).1.mdifferentiableAt (by simp))
      ((h.1 p).mdifferentiableAt (by simp))⟩

/-- The centres of the two tubes. -/
abbrev axis (t : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 t

/-- A map of the plane which carries the two holes of the pair of pants above each other. -/
theorem exists_pantsMap : ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    IsEmb (Manifold.Orientation.euclidean 2) f ∧
    (∀ v, ‖v‖ < 2 → ‖f v‖ < 8) ∧
    (∀ v, ‖v‖ ≤ 1 → f (hom (pt (-(1 / 2))) (1 / 4) v) = hom (axis (-2)) (1 / 4) v) ∧
    ∀ v, ‖v‖ ≤ 1 → f (hom (pt (1 / 2)) (1 / 4) v) = hom (axis 2) (1 / 4) v := by
  obtain ⟨h, hh, h₁, h₂⟩ := exists_isMove_two (n := 2) le_rfl (c₁ := pt (-(1 / 2)))
    (c₂ := pt (1 / 2)) (d₁ := axis (-(1 / 2))) (d₂ := axis (1 / 2)) (s₁ := 1 / 4) (s₂ := 1 / 4)
    (t₁ := 1 / 16) (t₂ := 1 / 16) (by norm_num) (by norm_num) (by rw [norm_pt]; norm_num)
    (by rw [norm_pt]; norm_num) (by rw [dist_pt]; norm_num) (by norm_num) (by norm_num)
    (by simp; norm_num) (by simp; norm_num)
    (by rw [axis, axis, PiLp.dist_single_same, Real.dist_eq]; norm_num)
  have key : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      hom 0 4 (hom (axis t) (1 / 16) v) = hom (axis (4 * t)) (1 / 4) v := fun t v => by
    have h4 : (4 : ℝ) • axis t = axis (4 * t) := by ext i; fin_cases i <;> simp
    rw [hom, zero_add, hom, smul_add, h4, smul_smul, hom]
    norm_num
  refine ⟨hom 0 4 ∘ h, (isEmb_hom 0 (by norm_num)).comp_pos hh.isEmb, fun v hv => ?_,
    fun v hv => ?_, fun v hv => ?_⟩
  · have h3 : ‖h v‖ < 2 := by
      by_cases hb : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      · exact (mem_ball_zero_iff.1 (hh.mapsTo hb)).trans one_lt_two
      · rwa [hh.2 v hb]
    rw [comp_apply, hom, zero_add, norm_smul]
    norm_num
    linarith
  · rw [comp_apply, h₁ v hv, key]
    norm_num
  · rw [comp_apply, h₂ v hv, key]
    norm_num

/-- The part between the heights `-10` and `10` without two tubes. -/
def IsTwoTubeStrip (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (U : BordismB (Y.sum Y) (K.sum K.reverse)) : Prop :=
  IsDrawn (lineProd K) U
    (univ ×ˢ Icc (-10) 10 \ bandTube β ''
      {q | q.2 ∈ Metric.ball (axis (-2)) (1 / 4) ∪ Metric.ball (axis 2) (1 / 4)})
    (Sum.elim (fun y => bandTube β ((tubeModel he).boundary (hom (axis (-2)) (1 / 4)) y))
      (fun y => bandTube β ((tubeModel he).boundary (hom (axis 2) (1 / 4)) y)) :
        (Y.sum Y).carrier → K.carrier × ℝ)
    (Sum.elim (fun x => (x, -10)) (fun x => (x, 10)) :
      (K.sum K.reverse).carrier → K.carrier × ℝ)

/-- **The sphere times the pair of pants and the part without a tube compose to the part without
two tubes.** -/
theorem exists_comp_pants (hβ : IsSphereBand K β)
    {he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e}
    {P : BordismB (Y.sum Y) Y}
    (hP : (tubeModel he).Realises P (pants 2)
      (Sum.elim ((tubeModel he).boundary (hom (pt (-(1 / 2))) (1 / 4)))
        ((tubeModel he).boundary (hom (pt (1 / 2)) (1 / 4)))) ((tubeModel he).boundary id))
    {T : BordismB Y (K.sum K.reverse)}
    (hT : ∀ (a b : ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsEmb (Manifold.Orientation.euclidean 2) g → (∀ v, g v 1 ∈ Ioo a b) →
        IsTubeStrip β he a b g T) :
    ∃ U, (Hom.mk P).comp (Hom.mk T) = Hom.mk U ∧ IsTwoTubeStrip β he U := by
  obtain ⟨f, hf, hf8, hf₁, hf₂⟩ := exists_pantsMap
  obtain ⟨σ, hσ, hσr, hσ1⟩ := exists_ball_round le_rfl (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  have hσ' : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 → σ v = v := fun v hv => by
    simp [hσ1 v hv, hom]
  obtain ⟨hJ, hJi, hJo⟩ := bandTube_spec hβ
  have hT' := hT (-10) 10 (f ∘ σ) (hf.comp_pos hσ) fun v => by
    have h1 := abs_lt.1 ((PiLp.norm_apply_le _ 1).trans_lt
      (hf8 (σ v) (by simpa using hσr (mem_range_self v))))
    exact ⟨by simp only [comp_apply]; linarith [h1.1], by simp only [comp_apply]; linarith [h1.2]⟩
  have hP' : IsDrawn (lineProd K) P _ _ _ := IsDrawn.map (hP.map_emb hf) isOpen_univ
    (subset_univ _) hJi.injOn fun q _ => ⟨hJ q, hJo q⟩
  set M := tubeModel he with hM
  have hb : ∀ y, M.boundary (f ∘ σ) y = M.lift f (M.boundary id y) := fun y => by
    rw [M.lift_boundary]
    exact congrFun (M.boundary_congr fun v hv => congrArg f (hσ' v hv.le)) y
  have hball : (f ∘ σ) '' Metric.ball 0 1 = f '' Metric.ball 0 1 := by
    rw [image_comp]
    congr 1
    exact (image_congr fun v hv => hσ' v (mem_ball_zero_iff.1 hv).le).trans (image_id _)
  have hpants : ∀ v : EuclideanSpace ℝ (Fin 2), 3 / 4 ≤ ‖v‖ → (v ∈ pants 2 ↔ ‖v‖ ≤ 1) :=
      fun v hv => by
    refine ⟨fun h => mem_closedBall_zero_iff.1 h.1, fun h => ⟨mem_closedBall_zero_iff.2 h, ?_⟩⟩
    rintro (h' | h') <;>
    · have h1 := Metric.mem_ball.1 h'
      have h2 := dist_triangle v _ 0 |>.trans_lt (add_lt_add_left h1 _)
      rw [dist_zero_right, dist_zero_right, norm_pt] at h2
      norm_num at h2
      linarith
  have hcol : ∀ (t : ℝ) (y : Y.carrier), ‖M.proj (M.collar (squash t, y))‖ = 1 + squash t :=
    fun t y => M.norm_proj_collar (p := (squash t, y)) ((abs_squash_lt t).trans (by norm_num))
  have hsq : ∀ t, -(1 / 4) < squash t ∧ squash t < 1 / 4 := fun t => abs_lt.1 (abs_squash_lt t)
  obtain ⟨U, hU, hUr⟩ := hP'.comp (hT'.congr rfl
    (a' := bandTube β ∘ (M.lift f ∘ M.boundary id)) (funext fun y => congrArg _ (hb y)) rfl)
    (isBand_map (M.band_pos hf) (fun q => ⟨hJ q, hJo q⟩) hJi.injOn)
    (fun y => by
      show bandTube β (M.posBand f (0, y)) = _
      rw [M.posBand_zero]
      exact congrArg _ (M.lift_boundary f id y).symm)
    (fun ⟨t, y⟩ => by
      show bandTube β (M.lift f (M.collar (squash t, y))) ∈ _ ↔ t ≤ 0
      rw [hJi.mem_set_image]
      show M.proj (M.lift f _) ∈ f '' _ ↔ _
      rw [M.proj_lift, hf.2.1.mem_set_image, hpants _ (by rw [hcol]; linarith [hsq t]), hcol,
        ← squash_nonpos_iff]
      constructor <;> intro h <;> linarith)
    (fun ⟨t, y⟩ => by
      show bandTube β (M.lift f (M.collar (squash t, y))) ∈ _ ↔ 0 ≤ t
      have h1 := abs_lt.1 ((PiLp.norm_apply_le _ 1).trans_lt
        (hf8 (M.proj (M.collar (squash t, y))) (by rw [hcol]; linarith [hsq t])))
      rw [hball, ← squash_nonneg_iff]
      constructor
      · intro h
        by_contra hc
        exact h.2 ⟨_, ⟨_, mem_ball_zero_iff.2 (by rw [hcol]; linarith), (M.proj_lift _ _).symm⟩,
          rfl⟩
      · intro ht
        refine ⟨⟨mem_univ _,
          (by linarith [h1.1] : (-10 : ℝ) ≤ f (M.proj (M.collar (squash t, y))) 1),
          (by linarith [h1.2] : f (M.proj (M.collar (squash t, y))) 1 ≤ (10 : ℝ))⟩, ?_⟩
        rintro ⟨q, ⟨v, hv, hvq⟩, hq⟩
        have h3 : v = M.proj (M.collar (squash t, y)) :=
          hf.2.1 (hvq.trans (congrArg M.proj (hJi hq)))
        rw [mem_ball_zero_iff, h3, hcol] at hv
        linarith)
    (by
      rintro _ ⟨⟨q, ⟨v, hv, hvq⟩, rfl⟩, hq⟩
      have h1 : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv.1)
          (not_lt.1 fun hc => hq.2 ⟨q, by
            rw [hball]
            exact ⟨v, mem_ball_zero_iff.2 hc, hvq⟩, rfl⟩))
      obtain ⟨y, hy⟩ : q ∈ range (M.boundary f) := by
        rw [M.range_boundary hf.2.1]
        exact ⟨v, h1, hvq⟩
      exact ⟨y, congrArg (bandTube β) ((M.lift_boundary f id y).trans hy)⟩)
  have e₁ : f '' Metric.ball (pt (-(1 / 2))) (1 / 4) = Metric.ball (axis (-2)) (1 / 4) :=
    (image_ball_of_eqOn (by norm_num) hf₁).trans (isRound_hom _ (by norm_num)).image_ball
  have e₂ : f '' Metric.ball (pt (1 / 2)) (1 / 4) = Metric.ball (axis 2) (1 / 4) :=
    (image_ball_of_eqOn (by norm_num) hf₂).trans (isRound_hom _ (by norm_num)).image_ball
  have hsub : Metric.ball (pt (-(1 / 2))) (1 / 4) ∪ Metric.ball (pt (1 / 2)) (1 / 4) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := union_subset
    (Metric.ball_subset_ball' (by rw [dist_zero_right, norm_pt]; norm_num))
    (Metric.ball_subset_ball' (by rw [dist_zero_right, norm_pt]; norm_num))
  refine ⟨U, hU, hUr.congr ?_ (funext fun y => ?_) rfl⟩
  · rw [hball, ← e₁, ← e₂, ← image_union]
    ext p
    constructor
    · rintro (⟨q, ⟨v, hv, hvq⟩, rfl⟩ | ⟨hp, hn⟩)
      · have h1 := abs_lt.1 ((PiLp.norm_apply_le (f v) 1).trans_lt
          (hf8 v ((mem_closedBall_zero_iff.1 hv.1).trans_lt one_lt_two)))
        rw [show f v = q.2 from hvq] at h1
        refine ⟨⟨mem_univ _, (by linarith [h1.1] : (-10 : ℝ) ≤ q.2 1),
          (by linarith [h1.2] : q.2 1 ≤ (10 : ℝ))⟩, ?_⟩
        rintro ⟨q', ⟨v', hv', hvq'⟩, hq'⟩
        exact hv.2 (hf.2.1 (hvq'.trans ((congrArg Prod.snd (hJi hq')).trans hvq.symm)) ▸ hv')
      · refine ⟨hp, ?_⟩
        rintro ⟨q, ⟨v, hv, hvq⟩, rfl⟩
        exact hn ⟨q, ⟨v, hsub hv, hvq⟩, rfl⟩
    · rintro ⟨hp, hn⟩
      by_cases h : p ∈ bandTube β '' {q | q.2 ∈ f '' Metric.ball 0 1}
      · obtain ⟨q, ⟨v, hv, hvq⟩, rfl⟩ := h
        exact Or.inl ⟨q, ⟨v, ⟨Metric.ball_subset_closedBall hv,
          fun h => hn ⟨q, ⟨v, h, hvq⟩, rfl⟩⟩, hvq⟩, rfl⟩
      · exact Or.inr ⟨hp, h⟩
  · rcases y with y | y
    · exact congrArg (bandTube β) (congrFun (M.lift_comp_boundary fun v hv => hf₁ v hv.le) y)
    · exact congrArg (bandTube β) (congrFun (M.lift_comp_boundary fun v hv => hf₂ v hv.le) y)

open ClosedOrientedManifold in
/-- The bordism which joins the second end of the first pair to the first end of the second. -/
def joinPairs (K : ClosedOrientedManifold 3) :
    BordismB ((K.sum K.reverse).sum (K.sum K.reverse)) (K.sum K.reverse) :=
  (((((cylinder K).sum (cylinder K).bendOut).sum (cylinder K.reverse)).relabelIn
    (sumCongr (sumAssoc K K.reverse K) (Diffeomorph.refl (𝓡 3) K.reverse.carrier ∞))
    (preserves_sumCongr (preserves_sumAssoc _ _ _) (preserves_refl K.reverse))).relabelIn
      (sumAssoc (K.sum K.reverse) K K.reverse).symm (preserves_sumAssoc_symm _ _ _)).relabelOut
        (sumCongr (sumEmpty K) (Diffeomorph.refl (𝓡 3) K.reverse.carrier ∞))
        (preserves_sumCongr (preserves_sumEmpty K) (preserves_refl K.reverse))

/-- The joining bordism between and about the two parts. -/
theorem isDrawn_joinPairs : IsDrawn (lineProd K) (joinPairs K)
    ((univ ×ˢ Icc (-10) (-3) ∪ univ ×ˢ Icc (-1) 1) ∪ univ ×ˢ Icc 3 10)
    (Sum.elim (Sum.elim (fun x => (x, -3)) (fun x => (x, -1)) : (K.sum K.reverse).carrier → _)
      (Sum.elim (fun x => (x, 1)) (fun x => (x, 3)) : (K.sum K.reverse).carrier → _))
    (Sum.elim (fun x => (x, -10)) (fun x => (x, 10)) :
      (K.sum K.reverse).carrier → K.carrier × ℝ) := by
  have h := (((((isDrawn_down (K := K) (show (-10 : ℝ) < -3 by norm_num)).sum
    (isDrawn_down (K := K) (show (-1 : ℝ) < 1 by norm_num)).bendOut
      (Set.disjoint_left.2 fun p h h' => by linarith [h.2.2, h'.2.1])).sum
      (isDrawn_up (K := K) (show (3 : ℝ) < 10 by norm_num))
      (Set.disjoint_left.2 fun p h h' => by
        rcases h with h | h <;> linarith [h.2.2, h'.2.1])).relabelIn _
        (ClosedOrientedManifold.preserves_sumCongr
          (ClosedOrientedManifold.preserves_sumAssoc K K.reverse K)
          (preserves_refl K.reverse))).relabelIn _
      (ClosedOrientedManifold.preserves_sumAssoc_symm (K.sum K.reverse) K K.reverse)).relabelOut _
        (ClosedOrientedManifold.preserves_sumCongr (ClosedOrientedManifold.preserves_sumEmpty K)
          (preserves_refl K.reverse))
  refine h.congr rfl (funext fun x => ?_) (funext fun x => ?_)
  · rcases x with (x | x) | (x | x) <;> rfl
  · rcases x with x | x <;> rfl

/-- **Two parts without a tube join to the part without two tubes.** -/
theorem exists_comp_joinPairs
    {he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e}
    {T : BordismB Y (K.sum K.reverse)}
    (hT : ∀ (a b : ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsEmb (Manifold.Orientation.euclidean 2) g → (∀ v, g v 1 ∈ Ioo a b) →
        IsTubeStrip β he a b g T) :
    ∃ U, (Hom.mk (T.sum T)).comp (Hom.mk (joinPairs K)) = Hom.mk U ∧ IsTwoTubeStrip β he U := by
  obtain ⟨σ, hσ, hσr, hσ1⟩ := exists_ball_round le_rfl (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  have hσ' : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 → σ v = v := fun v hv => by
    simp [hσ1 v hv, hom]
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  -- the two strips
  have key : ∀ a b c : ℝ, a = c - 1 → b = c + 1 → IsDrawn (lineProd K) T
      (univ ×ˢ Icc a b \ bandTube β '' {q | q.2 ∈ Metric.ball (axis c) (1 / 4)})
      (fun y => bandTube β ((tubeModel he).boundary (hom (axis c) (1 / 4)) y))
      (Sum.elim (fun x => (x, a)) (fun x => (x, b)) :
        (K.sum K.reverse).carrier → K.carrier × ℝ) := fun a b c ha hb => by
    refine (hT a b (hom (axis c) (1 / 4) ∘ σ) ((isEmb_hom _ h4).comp_pos hσ)
      fun v => ?_).congr ?_ (funext fun y => congrArg _ ?_) rfl
    · have h1 : ‖σ v‖ < 2 := by simpa using hσr (mem_range_self v)
      have h2 := abs_lt.1 ((PiLp.norm_apply_le (σ v) 1).trans_lt h1)
      have h3 : (hom (axis c) (1 / 4) ∘ σ) v 1 = c + 1 / 4 * σ v 1 := by simp [hom]
      rw [h3]
      constructor <;> linarith [h2.1, h2.2]
    · rw [image_comp, image_congr fun v hv => hσ' v (mem_ball_zero_iff.1 hv).le]
      rw [show (fun a : EuclideanSpace ℝ (Fin 2) => a) = id from rfl, image_id,
        (isRound_hom _ h4).image_ball]
    · exact congrFun ((tubeModel he).boundary_congr fun v hv => congrArg _ (hσ' v hv.le)) y
  have h1 := key (-3) (-1) (-2) (by norm_num) (by norm_num)
  have h2 := key 1 3 2 (by norm_num) (by norm_num)
  have h3 := h1.sum h2 (Set.disjoint_left.2 fun p h h' => by linarith [h.1.2.2, h'.1.2.1])
  -- the bands
  have hsq : ∀ t, -(1 / 4) < squash t ∧ squash t < 1 / 4 := fun t => abs_lt.1 (abs_squash_lt t)
  have hdown : ∀ c : ℝ, IsBand (lineProd K) (N := K) fun p => (p.2, c - squash p.1) := fun c =>
    isBand_down (contDiff_const.sub contDiff_squash) (fun t => (hasDerivAt_squash t).const_sub c)
      (fun t => neg_lt_zero.2 (by positivity)) fun s t e => injective_squash (sub_right_injective e)
  have hup : ∀ c : ℝ, IsBand (lineProd K) (N := K.reverse) fun p => (p.2, c + squash p.1) :=
    fun c => isBand_up (contDiff_const.add contDiff_squash)
      (fun t => (hasDerivAt_squash t).const_add c) (fun t => by positivity)
      fun s t e => injective_squash (add_right_injective c e)
  have hband := ((hdown (-3)).sum (hup (-1)) (Set.disjoint_left.2 (by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    linarith [(Prod.ext_iff.1 hq).2, hsq p.1, hsq q.1]))).sum
      ((hdown 1).sum (hup 3) (Set.disjoint_left.2 (by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        linarith [(Prod.ext_iff.1 hq).2, hsq p.1, hsq q.1]))) (Set.disjoint_left.2 (by
    rintro _ ⟨⟨t, x | x⟩, rfl⟩ ⟨⟨s, y | y⟩, hq⟩ <;>
    · have h5 := (Prod.ext_iff.1 hq).2
      dsimp only [Sum.elim_inl, Sum.elim_inr] at h5
      linarith [hsq t, hsq s]))
  set S₁ := bandTube β '' {q | q.2 ∈ Metric.ball (axis (-2)) (1 / 4)} with hS₁
  set S₂ := bandTube β '' {q | q.2 ∈ Metric.ball (axis 2) (1 / 4)} with hS₂
  have htube : ∀ (c : ℝ) (p : K.carrier × ℝ),
      p ∈ bandTube β '' {q | q.2 ∈ Metric.ball (axis c) (1 / 4)} → |p.2 - c| < 1 / 4 := by
    rintro c _ ⟨q, hq, rfl⟩
    have h5 := (PiLp.norm_apply_le (q.2 - axis c) 1).trans_lt (mem_ball_iff_norm.1 hq)
    have h6 : |q.2 1 - c| < 1 / 4 := by simpa [axis] using h5
    exact h6
  have hlow : ∀ p : K.carrier × ℝ, p.2 < -(5 / 2) ∨ -(3 / 2) < p.2 → p ∉ S₁ := fun p hp h => by
    have h5 := abs_lt.1 (htube _ p h)
    rcases hp with hp | hp <;> linarith [h5.1, h5.2]
  have hhigh : ∀ p : K.carrier × ℝ, p.2 < 3 / 2 ∨ 5 / 2 < p.2 → p ∉ S₂ := fun p hp h => by
    have h5 := abs_lt.1 (htube _ p h)
    rcases hp with hp | hp <;> linarith [h5.1, h5.2]
  have hin : ∀ (x : K.carrier) (s : ℝ), s < -(5 / 2) ∨ -(3 / 2) < s ∧ s < 3 / 2 ∨ 5 / 2 < s →
      ((x, s) ∈ (univ ×ˢ Icc (-3) (-1) \ S₁ ∪ univ ×ˢ Icc 1 3 \ S₂ : Set (K.carrier × ℝ)) ↔
        s ∈ Icc (-3) (-1) ∪ Icc 1 3) := fun x s hs => by
    constructor
    · rintro (h | h)
      exacts [Or.inl h.1.2, Or.inr h.1.2]
    · rintro (h | h)
      · exact Or.inl ⟨⟨mem_univ _, h⟩, hlow _ (by
          rcases hs with hs | hs | hs
          exacts [Or.inl hs, Or.inr hs.1, absurd h.2 (by linarith)])⟩
      · exact Or.inr ⟨⟨mem_univ _, h⟩, hhigh _ (by
          rcases hs with hs | hs | hs
          exacts [absurd h.1 (by linarith), Or.inl hs.2, Or.inr hs])⟩
  have hout : ∀ (x : K.carrier) (s : ℝ),
      (x, s) ∈ ((univ ×ˢ Icc (-10) (-3) ∪ univ ×ˢ Icc (-1) 1) ∪ univ ×ˢ Icc 3 10 :
        Set (K.carrier × ℝ)) ↔ s ∈ Icc (-10) (-3) ∪ Icc (-1) 1 ∪ Icc 3 10 := fun x s => by simp
  obtain ⟨U, hU, hUr⟩ := h3.comp isDrawn_joinPairs hband
    (fun y => by rcases y with (y | y) | (y | y) <;> simp [squash])
    (by
      rintro ⟨t, (x | x) | (x | x)⟩ <;> have h5 := hsq t
      · refine (hin x (-3 - squash t) (Or.inl (by linarith))).trans (Iff.trans ⟨?_, fun h =>
          Or.inl ⟨?_, ?_⟩⟩ (squash_nonpos_iff (t := t)))
        · rintro (h | h) <;> linarith [h.1]
        all_goals linarith
      · refine (hin x (-1 + squash t) (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).trans (Iff.trans
          ⟨?_, fun h => Or.inl ⟨?_, ?_⟩⟩ (squash_nonpos_iff (t := t)))
        · rintro (h | h) <;> linarith [h.1, h.2]
        all_goals linarith
      · refine (hin x (1 - squash t) (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).trans (Iff.trans
          ⟨?_, fun h => Or.inr ⟨?_, ?_⟩⟩ (squash_nonpos_iff (t := t)))
        · rintro (h | h) <;> linarith [h.1, h.2]
        all_goals linarith
      · refine (hin x (3 + squash t) (Or.inr (Or.inr (by linarith)))).trans (Iff.trans
          ⟨?_, fun h => Or.inr ⟨?_, ?_⟩⟩ (squash_nonpos_iff (t := t)))
        · rintro (h | h) <;> linarith [h.1, h.2]
        all_goals linarith)
    (by
      rintro ⟨t, (x | x) | (x | x)⟩ <;> have h5 := hsq t
      · refine (hout x (-3 - squash t)).trans (Iff.trans ⟨?_, fun h =>
          Or.inl (Or.inl ⟨?_, ?_⟩)⟩ (squash_nonneg_iff (t := t)))
        · rintro ((h | h) | h) <;> linarith [h.1, h.2]
        all_goals linarith
      · refine (hout x (-1 + squash t)).trans (Iff.trans ⟨?_, fun h =>
          Or.inl (Or.inr ⟨?_, ?_⟩)⟩ (squash_nonneg_iff (t := t)))
        · rintro ((h | h) | h) <;> linarith [h.1, h.2]
        all_goals linarith
      · refine (hout x (1 - squash t)).trans (Iff.trans ⟨?_, fun h =>
          Or.inl (Or.inr ⟨?_, ?_⟩)⟩ (squash_nonneg_iff (t := t)))
        · rintro ((h | h) | h) <;> linarith [h.1, h.2]
        all_goals linarith
      · refine (hout x (3 + squash t)).trans (Iff.trans ⟨?_, fun h =>
          Or.inr ⟨?_, ?_⟩⟩ (squash_nonneg_iff (t := t)))
        · rintro ((h | h) | h) <;> linarith [h.1, h.2]
        all_goals linarith)
    (by
      rintro ⟨x, s⟩ ⟨h, h'⟩
      have hs : s = -3 ∨ s = -1 ∨ s = 1 ∨ s = 3 := by
        rcases h with h | h <;> rcases (hout x s).1 h' with (h' | h') | h'
        · exact Or.inl (le_antisymm h'.2 h.1.2.1)
        · exact Or.inr (Or.inl (le_antisymm h.1.2.2 h'.1))
        · linarith [h.1.2.2, h'.1]
        · linarith [h.1.2.1, h'.2]
        · exact Or.inr (Or.inr (Or.inl (le_antisymm h'.2 h.1.2.1)))
        · exact Or.inr (Or.inr (Or.inr (le_antisymm h.1.2.2 h'.1)))
      rcases hs with rfl | rfl | rfl | rfl
      exacts [⟨Sum.inl (Sum.inl x), rfl⟩, ⟨Sum.inl (Sum.inr x), rfl⟩, ⟨Sum.inr (Sum.inl x), rfl⟩,
        ⟨Sum.inr (Sum.inr x), rfl⟩])
  refine ⟨U, hU, hUr.congr ?_ rfl rfl⟩
  rw [show {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) |
      q.2 ∈ Metric.ball (axis (-2)) (1 / 4) ∪ Metric.ball (axis 2) (1 / 4)} =
    {q | q.2 ∈ Metric.ball (axis (-2)) (1 / 4)} ∪ {q | q.2 ∈ Metric.ball (axis 2) (1 / 4)} from rfl,
    image_union]
  ext ⟨x, s⟩
  constructor
  · rintro ((h | h) | h)
    · exact ⟨⟨mem_univ _, by linarith [h.1.2.1], by linarith [h.1.2.2]⟩, fun hc =>
        hc.elim h.2 (hhigh _ (Or.inl (by linarith [h.1.2.2])))⟩
    · exact ⟨⟨mem_univ _, by linarith [h.1.2.1], by linarith [h.1.2.2]⟩, fun hc =>
        hc.elim (hlow _ (Or.inr (by linarith [h.1.2.1]))) h.2⟩
    · rcases (hout x s).1 h with (h | h) | h <;>
      refine ⟨⟨mem_univ _, by linarith [h.1], by linarith [h.2]⟩, ?_⟩ <;> rintro (hc | hc)
      · exact hlow _ (Or.inl (by linarith [h.2])) hc
      · exact hhigh _ (Or.inl (by linarith [h.2])) hc
      · exact hlow _ (Or.inr (by linarith [h.1])) hc
      · exact hhigh _ (Or.inl (by linarith [h.2])) hc
      · exact hlow _ (Or.inr (by linarith [h.1])) hc
      · exact hhigh _ (Or.inr (by linarith [h.1])) hc
  · rintro ⟨h, hn⟩
    rcases le_total s (-3) with h1 | h1
    · exact Or.inr ((hout x s).2 (Or.inl (Or.inl ⟨h.2.1, h1⟩)))
    rcases le_total s (-1) with h2 | h2
    · exact Or.inl (Or.inl ⟨⟨mem_univ _, h1, h2⟩, fun hc => hn (Or.inl hc)⟩)
    rcases le_total s 1 with h3 | h3
    · exact Or.inr ((hout x s).2 (Or.inl (Or.inr ⟨h2, h3⟩)))
    rcases le_total s 3 with h4 | h4
    · exact Or.inl (Or.inr ⟨⟨mem_univ _, h3, h4⟩, fun hc => hn (Or.inr hc)⟩)
    · exact Or.inr ((hout x s).2 (Or.inr ⟨h4, h.2.2⟩))

end RefinedNotions

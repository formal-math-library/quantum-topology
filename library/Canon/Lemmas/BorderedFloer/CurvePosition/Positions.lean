/-
Admissible pulled tight positions and positions without bigons.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Annulus
import Canon.Lemmas.BorderedFloer.CurvePosition.Image

/-!
# Admissible positions

Primitive classes are put on straight lines, geodesics or deep horocycles, those of one of two
collections with a small wobble.  Such positions are pulled tight, cross transversely and cobound
no immersed annulus, as parallel ones cross.  When no two components are parallel no wobble is
needed, lifts meet at most once and there is no bigon.

## Main results

* `BorderedFloer.CurvePosition.exists_isAdmissiblePair_images`: pulled tight admissible positions
  of a collection and of the image of another under the gluing map.
* `BorderedFloer.CurvePosition.exists_bigonFree_positions`: admissible positions without bigons of
  two collections with no parallel components.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

variable {W W' : FreeGroup (Fin 2)}

/-- A wobble of height zero is none. -/
theorem wobble_zero : wobble 0 = fun _ => 0 := by
  funext t
  simp [wobble]

/-- The graph over an axis or over the horocycle of depth `y`. -/
def shapeLine (s : Axis W ⊕ Cusp W) (y : ℝ) (σ : ℝ → ℝ) : ℝ → ℝ × ℝ :=
  Sum.elim (fun A => A.strip.line σ) (fun P => P.strip.line fun t => y + σ t) s

/-- The power of an element with an axis fixes no null future vector. -/
theorem Axis.boost_zpow_ne_of_null (A : Axis W) {n : ℤ} (hn : n ≠ 0) {v : Space} (hv : Causal v)
    (h0 : form v v = 0) : boost (W ^ n) v ≠ v := by
  intro h
  have h1 := A.eq_smul_of_fix hn h
  have h2 : form v v = -(form v A.e) ^ 2 := by
    nth_rw 1 2 [h1]
    rw [form_smul_left, form_smul_right, A.form_ee]
    ring
  rw [h0] at h2
  have h3 : form v A.e = 0 := by nlinarith
  rw [h3, neg_zero, zero_smul] at h1
  exact hv.1.ne' (by rw [h1]; rfl)

/-- A whole power of a loop round the puncture fixes the vertex. -/
theorem Cusp.boost_zpow_corner (P : Cusp W) (n : ℤ) : boost (W ^ n) corner₀ = corner₀ := by
  induction n with
  | zero => simp
  | succ k ih => rw [zpow_add_one, boost_mul_apply, P.boost_corner, ih]
  | pred k ih =>
    conv_rhs => rw [← ih]
    rw [zpow_sub_one, boost_mul_apply]
    conv_lhs => rw [← P.boost_corner, boost_inv_boost]

/-- A power of an element with an axis is no conjugate of one of a loop round the puncture. -/
theorem Axis.zpow_ne_conj (A : Axis W) (P : Cusp W') {e : ℤ} (he : e ≠ 0) (e' : ℤ)
    (g : FreeGroup (Fin 2)) : W ^ e ≠ g * W' ^ e' * g⁻¹ := fun h =>
  A.boost_zpow_ne_of_null he (causal_boost g causal_corner.1)
    (by rw [form_boost]; exact causal_corner.2.1)
    (by rw [h, boost_mul_apply, boost_mul_apply, boost_inv_boost, P.boost_zpow_corner])

/-- A class round the puncture or with an axis. -/
theorem exists_shape (hW : IsPrimitive W) :
    ∃ W₀, ConjClasses.mk W = ConjClasses.mk W₀ ∧ IsPrimitive W₀ ∧
      Nonempty (Axis W₀ ⊕ Cusp W₀) := by
  rcases isPeripheral_or_nonempty_axis hW with h | ⟨⟨A⟩⟩
  · obtain ⟨W₀, e, ⟨P⟩⟩ := exists_cusp_of_isPeripheral h
    obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
    exact ⟨W₀, e, hk ▸ hW.conj k, ⟨Sum.inr P⟩⟩
  · exact ⟨W, rfl, hW, ⟨Sum.inl A⟩⟩

/-- The wobbling lines are equivariant and project to immersed curves. -/
theorem shapeLine_spec (s : Axis W ⊕ Cusp W) (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEquivariantCurve W (shapeLine s y (wobble ε)) ∧
      IsImmersedCurve (fun t => proj (shapeLine s y (wobble ε) t)) ∧
        holonomy (fun t => proj (shapeLine s y (wobble ε) t)) = ConjClasses.mk W := by
  have h := isSmall_wobble hε
  rcases s with A | P
  · exact ⟨A.strip.isEquivariantCurve_line h.contDiff.continuous h.periodic,
      A.strip.isImmersedCurve_proj_line h.contDiff h.periodic⟩
  · have hp : Function.Periodic (fun t => y + wobble ε t) 1 := fun t => by
      show y + wobble ε (t + 1) = y + wobble ε t
      rw [h.periodic t]
    exact ⟨P.strip.isEquivariantCurve_line (continuous_const.add h.contDiff.continuous) hp,
      P.strip.isImmersedCurve_proj_line (contDiff_const.add h.contDiff) hp⟩

/-- Slightly wobbling deep lines are tight. -/
theorem eventually_isTightLine (hW : IsPrimitive W) (s : Axis W ⊕ Cusp W) :
    ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ᶠ y in atBot, IsTightLine W (shapeLine s y (wobble ε)) := by
  rcases s with A | P
  · obtain ⟨ε₀, hε, h⟩ := A.exists_isTightLine hW
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε)] with ε h0 h1
    exact Eventually.of_forall fun y => h _ ((isSmall_wobble (Set.mem_Ici.1 h0)).mono h1)
  · filter_upwards [self_mem_nhdsWithin] with ε h0
    filter_upwards [eventually_lt_atBot (-1 - ε)] with y hy
    have h := isSmall_wobble (Set.mem_Ici.1 h0)
    refine P.isTightLine (continuous_const.add h.contDiff.continuous) (fun t => ?_) fun t => ?_
    · show y + wobble ε (t + 1) = y + wobble ε t
      rw [h.periodic t]
    · linarith [(abs_le.1 (h.abs_le t)).2]

/-- What is asked of a pair of positions: no annulus, transversality, and no bigon unless the
classes are parallel. -/
def IsGoodPair (W W' : FreeGroup (Fin 2)) (γ γ' : ℝ → ℝ × ℝ) : Prop :=
  IsTransverse γ γ' ∧ ¬ BoundsImmersedAnnulus γ γ' ∧
    ((∀ g, W ≠ g * W' * g⁻¹ ∧ W ≠ g * W'⁻¹ * g⁻¹) → ∀ s s' t t', ¬ IsBigon γ γ' s s' t t')

/-- Projected lines cross transversely if the lines cross all translates transversely. -/
theorem isTransverse_proj {L L' : ℝ → ℝ × ℝ} (hL : ∀ t, L t ∈ disc) (hL' : ∀ t, L' t ∈ disc)
    (h : ∀ g s t, L s = act g (L' t) →
      cross (deriv (fun u => proj (L u)) s) (deriv (fun u => proj (L' u)) t) ≠ 0) :
    IsTransverse (fun t => proj (L t)) fun t => proj (L' t) := fun s t p e => by
  obtain ⟨g, hg, -⟩ := (proj_eq_proj_add_iff (hL s) (hL' t) p).1 e
  exact h g s t hg

/-- A wobbling line and a straight one make a good pair, small wobble and great depth granted. -/
theorem eventually_isGoodPair (hW : IsPrimitive W) (hW' : IsPrimitive W')
    (s : Axis W ⊕ Cusp W) (s' : Axis W' ⊕ Cusp W') :
    ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ᶠ y in atBot,
      (ε ≠ 0 ∨ ∀ g, W ≠ g * W' * g⁻¹ ∧ W ≠ g * W'⁻¹ * g⁻¹) →
        IsGoodPair W W' (fun t => proj (shapeLine s y (wobble ε) t))
          fun t => proj (shapeLine s' y (wobble 0) t) := by
  rcases s with A | P <;> rcases s' with A' | P'
  · obtain ⟨ε₀, hε₀, -, hth⟩ := A.exists_threshold A'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε₀)] with ε h0 h1
    refine Eventually.of_forall fun y hnd => ?_
    have hσ := isSmall_wobble (Set.mem_Ici.1 h0)
    have hth' := hth _ _ (hσ.mono h1) (isSmall_zero hε₀.le)
    have hL := A.strip.isEquivariantCurve_line hσ.contDiff.continuous hσ.periodic
    have hL' := A'.strip.isEquivariantCurve_line (σ := fun _ => (0 : ℝ)) continuous_const
      fun _ => rfl
    simp only [shapeLine, Sum.elim_inl, wobble_zero]
    refine ⟨isTransverse_proj hL.2.1 hL'.2.1 fun g s t e => ?_, ?_, fun hne => ?_⟩
    · by_cases hg : boost g A'.e = A.e ∨ boost g A'.e = -A.e
      · obtain ⟨hz, hc⟩ := A.line_meet_of_fix A' hg hσ.contDiff e
        refine hc (deriv_wobble_ne_zero (hnd.resolve_right fun hne => ?_) hz)
        rcases A.eq_conj_of_boost_e A' hW hW' hg with h | h
        exacts [(hne g).1 h, (hne g).2 h]
      · exact (hth' g hg s t e).2.2 fun _ => rfl
    · refine not_boundsImmersedAnnulus_of_graph hL hL' (c := 0) (c' := 0)
        (fun t => by simp [latticePoint]) (fun t => by simp [latticePoint])
        A.strip.contDiff_toFun.continuous A.strip.mem_disc
        (fun z hz => (A.strip.contDiffAt_coord z hz).continuousAt.continuousWithinAt)
        A.strip.coord_toFun A.strip.toFun_coord (fun x => A.strip.act_toFun x.1 x.2)
        hσ.contDiff.continuous hσ.periodic (fun t => rfl) (c₀ := 0) (T₀ := 0)
        (by simp [wobble]) fun g e e' he he' hconj t => ?_
      have hfix : boost (W ^ e) (boost g A'.e) = boost g A'.e := by
        rw [hconj, boost_mul_apply, boost_mul_apply, boost_inv_boost, (A'.boost_zpow e').1]
      have hv := A.eq_smul_of_fix he hfix
      have hk : -form (boost g A'.e) A.e ≠ 0 := fun hk => by
        rw [hk, zero_smul] at hv
        have := congrArg (fun v => form v v) hv
        simp only [form_boost, A'.form_ee] at this
        norm_num [form] at this
      rw [Strip.line, A'.strip_toFun, act_pr (A'.timelike_point _).1.ne',
        A.strip_coord_pr (timelike_boost g (A'.timelike_point _))
          (by rw [form_boost, A'.form_point_point])]
      have h2 : form (boost g (A'.point (t, 0))) (boost g A'.e) = 0 := by
        rw [form_boost, (A'.form_point _).1]
        simp
      rw [hv, form_smul_right, mul_eq_zero] at h2
      rw [h2.resolve_left hk, neg_zero]
    · refine not_isBigon_of_meet_once ((A.strip.isImmersedCurve_proj_line hσ.contDiff
        hσ.periodic).1) hL hL' (c := 0) (c' := 0) (fun t => by simp [latticePoint])
        (fun t => by simp [latticePoint]) fun g s t s' t' e e' => ?_
      have hg : ¬(boost g A'.e = A.e ∨ boost g A'.e = -A.e) := fun hg => by
        rcases A.eq_conj_of_boost_e A' hW hW' hg with h | h
        exacts [(hne g).1 h, (hne g).2 h]
      exact ((hth' g hg s t e).2.1 _ _ e').1.symm
  · filter_upwards [self_mem_nhdsWithin] with ε h0
    have hσ := isSmall_wobble (Set.mem_Ici.1 h0)
    have hL := A.strip.isEquivariantCurve_line hσ.contDiff.continuous hσ.periodic
    obtain ⟨y₀, hy₀⟩ := exists_lt_height hL
    filter_upwards [eventually_lt_atBot y₀] with y hy hnd
    have hL' := P'.strip.isEquivariantCurve_line (σ := fun _ => y) continuous_const fun _ => rfl
    simp only [shapeLine, Sum.elim_inl, Sum.elim_inr, wobble_zero, add_zero]
    have hno : ∀ g s t, A.strip.line (wobble ε) s ≠ act g (P'.strip.line (fun _ => y) t) :=
      fun g s t e => by
        have h := hy₀ g⁻¹ s
        rw [e, ← act_mul _ _ (hL'.2.1 t), inv_mul_cancel, act_one, P'.height_line] at h
        linarith
    refine ⟨isTransverse_proj hL.2.1 hL'.2.1 fun g s t e => absurd e (hno g s t), fun hb => ?_,
      fun _ => not_isBigon_of_meet_once ((A.strip.isImmersedCurve_proj_line hσ.contDiff
        hσ.periodic).1) hL hL' (c := 0) (c' := 0) (fun t => by simp [latticePoint])
        (fun t => by simp [latticePoint]) fun g s t _ _ e _ => absurd e (hno g s t)⟩
    obtain ⟨e, e', g, -, -, -, he, -, hconj, -⟩ := exists_strip_of_boundsImmersedAnnulus hL hL'
      (c := 0) (c' := 0) (fun t => by simp [latticePoint]) (fun t => by simp [latticePoint]) hb
    exact A.zpow_ne_conj P' he e' g hconj
  · obtain ⟨y₀, hy₀⟩ := exists_lt_height (A'.strip.isEquivariantCurve_line
      (σ := fun _ => (0 : ℝ)) continuous_const fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with ε h0
    filter_upwards [eventually_lt_atBot (y₀ - ε)] with y hy hnd
    have hσ := isSmall_wobble (Set.mem_Ici.1 h0)
    have hp : Function.Periodic (fun t => y + wobble ε t) 1 := fun t => by
      show y + wobble ε (t + 1) = y + wobble ε t
      rw [hσ.periodic t]
    have hL : IsEquivariantCurve W (P.strip.line fun t => y + wobble ε t) :=
      P.strip.isEquivariantCurve_line (continuous_const.add hσ.contDiff.continuous) hp
    have hL' := A'.strip.isEquivariantCurve_line (σ := fun _ => (0 : ℝ)) continuous_const
      fun _ => rfl
    simp only [shapeLine, Sum.elim_inl, Sum.elim_inr, wobble_zero]
    have hno : ∀ g s t, P.strip.line (fun t => y + wobble ε t) s ≠
        act g (A'.strip.line (fun _ => 0) t) := fun g s t e => by
      have h := hy₀ g t
      rw [← e, P.height_line] at h
      linarith [(abs_le.1 (hσ.abs_le s)).2]
    refine ⟨isTransverse_proj hL.2.1 hL'.2.1 fun g s t e => absurd e (hno g s t), fun hb => ?_,
      fun _ => not_isBigon_of_meet_once ((P.strip.isImmersedCurve_proj_line
        (contDiff_const.add hσ.contDiff) hp).1) hL hL' (c := 0) (c' := 0)
        (fun t => by simp [latticePoint]) (fun t => by simp [latticePoint])
        fun g s t _ _ e _ => absurd e (hno g s t)⟩
    obtain ⟨e, e', g, -, -, -, he, he', hconj, -⟩ := exists_strip_of_boundsImmersedAnnulus hL hL'
      (c := 0) (c' := 0) (fun t => by simp [latticePoint]) (fun t => by simp [latticePoint]) hb
    refine A'.zpow_ne_conj P he' e g⁻¹ ?_
    rw [hconj]
    group
  · filter_upwards [self_mem_nhdsWithin] with ε h0
    filter_upwards [eventually_lt_atBot (-1 - ε)] with y hy hnd
    have hσ := isSmall_wobble (Set.mem_Ici.1 h0)
    have hp : Function.Periodic (fun t => y + wobble ε t) 1 := fun t => by
      show y + wobble ε (t + 1) = y + wobble ε t
      rw [hσ.periodic t]
    have hL : IsEquivariantCurve W (P.strip.line fun t => y + wobble ε t) :=
      P.strip.isEquivariantCurve_line (continuous_const.add hσ.contDiff.continuous) hp
    have hL' := P'.strip.isEquivariantCurve_line (σ := fun _ => y) continuous_const fun _ => rfl
    simp only [shapeLine, Sum.elim_inr, wobble_zero, add_zero]
    have hlow : ∀ t, y + wobble ε t < -1 := fun t => by linarith [(abs_le.1 (hσ.abs_le t)).2]
    have hlow' : ∀ _ : ℝ, y < -1 := fun _ => by linarith [Set.mem_Ici.1 h0]
    obtain ⟨m, hm⟩ := P'.eq_zpow_of_fix W P.boost_corner
    have hpar : W = W' ∨ W = W'⁻¹ := by
      rcases Int.natAbs_eq_iff.1 (hW.natAbs_eq_one hm) with h | h <;> subst h
      · exact Or.inl (hm.trans (zpow_one _))
      · exact Or.inr (hm.trans (zpow_neg_one _))
    have hε : ε ≠ 0 := hnd.resolve_right fun hne => by
      rcases hpar with h | h
      exacts [(hne 1).1 (by simpa using h), (hne 1).2 (by simpa using h)]
    refine ⟨isTransverse_proj hL.2.1 hL'.2.1 fun g s t e => ?_, ?_, fun hne => ?_⟩
    · obtain ⟨hg, hz⟩ := P.of_meet P' hlow hlow' e
      refine P.cross_ne_zero P' (contDiff_const.add hσ.contDiff) hg e ?_
      rw [deriv_const_add]
      exact deriv_wobble_ne_zero hε (by simpa using hz)
    · refine not_boundsImmersedAnnulus_of_graph hL hL' (c := 0) (c' := 0)
        (fun t => by simp [latticePoint]) (fun t => by simp [latticePoint])
        P.strip.contDiff_toFun.continuous P.strip.mem_disc
        (fun z hz => (P.strip.contDiffAt_coord z hz).continuousAt.continuousWithinAt)
        P.strip.coord_toFun P.strip.toFun_coord (fun x => P.strip.act_toFun x.1 x.2)
        (continuous_const.add hσ.contDiff.continuous) hp (fun t => rfl) (c₀ := y) (T₀ := 0)
        (by simp [wobble]) fun g e e' he _ hconj t => ?_
      rw [← conj_zpow] at hconj
      have hg : boost g corner₀ = corner₀ := P.boost_corner_of_conj (W' := W') (by
        rcases eq_or_eq_inv_of_zpow_eq hW (hW'.conj g) he hconj with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h]; group)) P'.boost_corner
      rw [P.coord_snd _ (act_mem_disc g (hL'.2.1 t)), height_act hg (hL'.2.1 t), P'.height_line]
    · exfalso
      rcases hpar with h | h
      exacts [(hne 1).1 (by simpa using h), (hne 1).2 (by simpa using h)]

/-! ### Collections -/

/-- The holonomy of a reversed curve. -/
theorem holonomy_reverse_eq {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ)
    (hW : holonomy γ = ConjClasses.mk W) :
    holonomy (fun t => γ (-t)) = ConjClasses.mk W⁻¹ := by
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve h
  rw [holonomy_eq hw h, ConjClasses.mk_eq_mk_iff_isConj] at hW
  obtain ⟨a, ha⟩ := isConj_iff.1 hW
  rw [holonomy_reverse hw h, ConjClasses.mk_eq_mk_iff_isConj]
  exact isConj_iff.2 ⟨a, by rw [← ha]; group⟩

/-- The reflected map of a change of parametrisation is a lift of a homeomorphism of the punctured
torus. -/
theorem isTorusLift_negSwap {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) :
    IsTorusLift fun w => H (-w).swap := by
  obtain ⟨h0, a, b, c, d, hdet, hadd⟩ := hH
  refine ⟨(((Homeomorph.neg (ℝ × ℝ)).trans (Homeomorph.prodComm ℝ ℝ)).trans H).isHomeomorph,
    { toFun := fun q => (-(a * q.2 + b * q.1), -(c * q.2 + d * q.1))
      invFun := fun q => (c * q.1 - a * q.2, b * q.2 - d * q.1)
      left_inv := fun q => ?_
      right_inv := fun q => ?_
      map_add' := fun q q' => ?_ }, 0, ?_, fun x q => ?_⟩
  · ext
    · linear_combination q.1 * hdet
    · linear_combination q.2 * hdet
  · ext
    · linear_combination q.1 * hdet
    · linear_combination q.2 * hdet
  · ext <;> simp <;> ring
  · simp [h0, latticePoint, Prod.ext_iff]
  · have h := hadd (-x).swap (-q.2) (-q.1)
    have e : (-(x + latticePoint q)).swap = (-x).swap + latticePoint (-q.2, -q.1) := by
      ext <;> simp [latticePoint] <;> ring
    simp only [e, h]
    simp [latticePoint, Prod.ext_iff]; constructor <;> ring

/-- The position of the image of a decorated curve on the projection of a tight line of the same
class. -/
theorem exists_isImage {c : DecoratedCurve} {K : ℝ × ℝ → ℝ × ℝ} (hlift : IsTorusLift K)
    (hcl : IsClosedCurve fun t => K (c.curve t)) {L : ℝ → ℝ × ℝ} (hW : IsPrimitive W)
    (hK : holonomy (fun t => K (c.curve t)) = ConjClasses.mk W) (hT : IsTightLine W L)
    (hi : IsImmersedCurve fun t => proj (L t))
    (hh : holonomy (fun t => proj (L t)) = ConjClasses.mk W) :
    ∃ D : DecoratedCurve, D.curve = (fun t => proj (L t)) ∧ c.IsImage K D := by
  refine ⟨⟨fun t => proj (L t), c.rank, c.monodromy, c.rank_pos, hi⟩, rfl,
    ⟨fun x hx => ?_, fun γ' hγ' h => ?_⟩, hlift, LinearEquiv.refl _ _,
    Or.inl ⟨?_, fun v => rfl⟩⟩
  · have h := (isNullHomotopic_iff hi.1).1 ⟨x, hx⟩
    rw [hh, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h
    exact hW.ne_one h
  · obtain ⟨L', q, hL', hp⟩ :=
      exists_lift hγ'.1 ((holonomy_eq_of_isFreelyHomotopic h).symm.trans hh)
    exact hT.encard_selfIntersections_le hL' hp
  · exact (isFreelyHomotopic_iff_holonomy_eq hcl hi.1).2 (hK.trans hh.symm)

/-- Positions of two collections: the curves of the first wobble, those of the second are
straight. -/
theorem exists_positions {r r' : ℕ} (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve)
    {K : ℝ × ℝ → ℝ × ℝ} (hlift : IsTorusLift K)
    (hcl : ∀ d, IsClosedCurve fun t => K ((C' d).curve t))
    (hC : ∀ c, ¬ (C c).IsProperPower)
    (hC' : ∀ d W, holonomy (fun t => K ((C' d).curve t)) = ConjClasses.mk W → IsPrimitive W) :
    ∃ (D : Fin r → DecoratedCurve) (D' : Fin r' → DecoratedCurve),
      (∀ c, (C c).IsImage id (D c)) ∧ (∀ d, (C' d).IsImage K (D' d)) ∧ IsAdmissiblePair D D' ∧
      ((∀ c d, ¬ IsFreelyHomotopic (C c).curve (fun t => K ((C' d).curve t)) ∧
          ¬ IsFreelyHomotopic (C c).curve fun t => K ((C' d).curve (-t))) →
        ∀ c d s s' t t', ¬ IsBigon (D c).curve (D' d).curve s s' t t') := by
  have hW : ∀ c, ∃ W, holonomy (C c).curve = ConjClasses.mk W ∧ IsPrimitive W ∧
      Nonempty (Axis W ⊕ Cusp W) := fun c => by
    obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy (C c).curve)
    obtain ⟨W₀, e, h⟩ := exists_shape (isPrimitive_of_not_isProperPower (hC c) hW.symm)
    exact ⟨W₀, hW.symm.trans e, h⟩
  have hW' : ∀ d, ∃ W, holonomy (fun t => K ((C' d).curve t)) = ConjClasses.mk W ∧
      IsPrimitive W ∧ Nonempty (Axis W ⊕ Cusp W) := fun d => by
    obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy fun t => K ((C' d).curve t))
    obtain ⟨W₀, e, h⟩ := exists_shape (hC' d W hW.symm)
    exact ⟨W₀, hW.symm.trans e, h⟩
  choose W hhol hprim hs using hW
  choose W' hhol' hprim' hs' using hW'
  let s := fun c => (hs c).some
  let s' := fun d => (hs' d).some
  have hev : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ᶠ y in atBot,
      (∀ c, IsTightLine (W c) (shapeLine (s c) y (wobble ε))) ∧
        (∀ d, IsTightLine (W' d) (shapeLine (s' d) y (wobble 0))) ∧
        ∀ c d, (ε ≠ 0 ∨ ∀ g, W c ≠ g * W' d * g⁻¹ ∧ W c ≠ g * (W' d)⁻¹ * g⁻¹) →
          IsGoodPair (W c) (W' d) (fun t => proj (shapeLine (s c) y (wobble ε) t))
            fun t => proj (shapeLine (s' d) y (wobble 0) t) := by
    have h2 : ∀ d, ∀ᶠ y in atBot, IsTightLine (W' d) (shapeLine (s' d) y (wobble 0)) := fun d =>
      (eventually_isTightLine (hprim' d) (s' d)).self_of_nhdsWithin (mem_Ici.2 le_rfl)
    filter_upwards [eventually_all.2 fun c => eventually_isTightLine (hprim c) (s c),
      eventually_all.2 fun c => eventually_all.2 fun d =>
        eventually_isGoodPair (hprim c) (hprim' d) (s c) (s' d)] with ε h1 h3
    exact (eventually_all.2 h1).and ((eventually_all.2 h2).and
      (eventually_all.2 fun c => eventually_all.2 (h3 c)))
  classical
  obtain ⟨ε, hε0, hεnd, hev'⟩ : ∃ ε : ℝ, 0 ≤ ε ∧ ((ε ≠ 0) ∨
      ∀ c d g, W c ≠ g * W' d * g⁻¹ ∧ W c ≠ g * (W' d)⁻¹ * g⁻¹) ∧
      ∀ᶠ y in atBot, (∀ c, IsTightLine (W c) (shapeLine (s c) y (wobble ε))) ∧
        (∀ d, IsTightLine (W' d) (shapeLine (s' d) y (wobble 0))) ∧
        ∀ c d, (ε ≠ 0 ∨ ∀ g, W c ≠ g * W' d * g⁻¹ ∧ W c ≠ g * (W' d)⁻¹ * g⁻¹) →
          IsGoodPair (W c) (W' d) (fun t => proj (shapeLine (s c) y (wobble ε) t))
            fun t => proj (shapeLine (s' d) y (wobble 0) t) := by
    by_cases hpar : ∀ c d g, W c ≠ g * W' d * g⁻¹ ∧ W c ≠ g * (W' d)⁻¹ * g⁻¹
    · exact ⟨0, le_rfl, Or.inr hpar, hev.self_of_nhdsWithin (mem_Ici.2 le_rfl)⟩
    · obtain ⟨ε, hε, h⟩ := ((hev.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
        self_mem_nhdsWithin).exists
      exact ⟨ε, (mem_Ioi.1 h).le, Or.inl (mem_Ioi.1 h).ne', hε⟩
  obtain ⟨y, hT, hT', hgood⟩ := hev'.exists
  have hgood' := fun c d => hgood c d (hεnd.imp id fun h g => h c d g)
  choose D hD hD' using fun c => exists_isImage (c := C c) isTorusLift_id (C c).isImmersed.1 (hprim c)
    (hhol c) (hT c) (shapeLine_spec (s c) y hε0).2.1 (shapeLine_spec (s c) y hε0).2.2
  choose D' hE hE' using fun d => exists_isImage hlift (hcl d) (hprim' d) (hhol' d) (hT' d)
    (shapeLine_spec (s' d) y le_rfl).2.1 (shapeLine_spec (s' d) y le_rfl).2.2
  refine ⟨D, D', hD', hE', fun c d => ?_, fun hne c d => ?_⟩
  · rw [hD, hE]
    exact ⟨(hgood' c d).1, (hgood' c d).2.1⟩
  · rw [hD, hE]
    refine (hgood' c d).2.2 fun g => ⟨fun e => (hne c d).1 ?_, fun e => (hne c d).2 ?_⟩
    · refine (isFreelyHomotopic_iff_holonomy_eq (C c).isImmersed.1 (hcl d)).2 ?_
      rw [hhol c, hhol' d, ConjClasses.mk_eq_mk_iff_isConj]
      exact (isConj_iff.2 ⟨g, e.symm⟩).symm
    · refine (isFreelyHomotopic_iff_holonomy_eq (C c).isImmersed.1
        (isClosedCurve_reverse (hcl d))).2 ?_
      rw [hhol c, holonomy_reverse_eq (hcl d) (hhol' d), ConjClasses.mk_eq_mk_iff_isConj]
      exact (isConj_iff.2 ⟨g, e.symm⟩).symm

/-- Two collections without proper powers have pulled tight positions, the second after the
gluing map, that form an admissible pair. -/
theorem exists_isAdmissiblePair_images {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (hC : ∀ c, ¬ (C c).IsProperPower)
    (hC' : ∀ d, ¬ (C' d).IsProperPower)
    {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) :
    ∃ (D : Fin r → DecoratedCurve) (D' : Fin r' → DecoratedCurve),
      (∀ c, (C c).IsImage id (D c)) ∧ (∀ d, (C' d).IsImage (fun w => H (-w).swap) (D' d)) ∧
        IsAdmissiblePair D D' := by
  obtain ⟨D, D', h1, h2, h3, -⟩ := exists_positions C C' (K := fun w => H (-w).swap)
    (isTorusLift_negSwap hH) (fun d => isClosedCurve_image hH (C' d).isImmersed.1) hC
    fun d W hW => isPrimitive_image hH (hC' d) hW
  exact ⟨D, D', h1, h2, h3⟩

/-- Two collections without proper powers and without parallel components have pulled tight
admissible positions without bigons. -/
theorem exists_bigonFree_positions {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (hC : ∀ c, ¬ (C c).IsProperPower)
    (hC' : ∀ d, ¬ (C' d).IsProperPower)
    (h : ∀ c d, ¬ IsFreelyHomotopic (C c).curve (C' d).curve ∧
      ¬ IsFreelyHomotopic (C c).curve fun t => (C' d).curve (-t)) :
    ∃ (D : Fin r → DecoratedCurve) (D' : Fin r' → DecoratedCurve),
      IsAdmissiblePair D D' ∧ (∀ c, (C c).IsImage id (D c)) ∧ (∀ d, (C' d).IsImage id (D' d)) ∧
        ∀ c d s s' t t', ¬ IsBigon (D c).curve (D' d).curve s s' t t' := by
  obtain ⟨D, D', h1, h2, h3, h4⟩ := exists_positions C C' (K := id)
    isTorusLift_id (fun d => (C' d).isImmersed.1) hC fun d W hW =>
      isPrimitive_of_not_isProperPower (hC' d) hW
  exact ⟨D, D', h3, h1, h2, h4 h⟩

end BorderedFloer.CurvePosition

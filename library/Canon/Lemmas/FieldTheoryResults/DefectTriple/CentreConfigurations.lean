/-
Embeddings of plain and marked cubes against configurations of their centres.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SliceDeformation

/-!
# Configurations of centres

Marked embeddings of unions of plain and marked cubes are homotopy equivalent to configurations
of distinct points, those of marked cubes in the subspace and those of plain cubes outside it.
The inverse takes balls about the points.  Points inside and outside the subspace are never
equal, so a union of a plain union and a marked union has as space of embeddings, up to
homotopy, the product of the two spaces.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_configs`: embeddings against configurations.
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_restrict`: the product decomposition.
-/

open CategoryTheory Topology Set Metric FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension FactorizationHomology.CubeDeformation
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} {a b : MarkedCubes d n}

variable (a b) in
/-- Configurations of centres: distinct points, on the submanifold exactly for marked cubes. -/
def configs : Set (Fin a.card → b.pts) :=
  {x | Function.Injective x ∧ ∀ c, x c ∈ b.submanifold ↔ a.marked c = true}

/-- The centres of a marked embedding. -/
def centres (e : a ⟶ b) : configs a b :=
  ⟨fun c => e.1.map (c, origin), fun _ _ h => congrArg Prod.fst (e.1.injective_map h),
    fun c => (e.2.1 (c, origin)).trans (and_iff_left origin_mem_axis)⟩

/-- The centres depend continuously on the embedding. -/
theorem continuous_centres : Continuous (centres : (a ⟶ b) → configs a b) :=
  continuous_induced_rng.2 (continuous_pi fun c => (((continuous_target c).comp
    continuous_subtype_val).prodMk (((continuous_centre c).comp
      continuous_subtype_val).subtype_mk fun e => (e.1.map (c, origin)).2.2)))

/-- Radii for which the balls about the points are disjoint, inside the cubes and off the axis
for the plain cubes in marked ones. -/
def IsRadii (x : configs a b) (ρ : Fin a.card → ℝ) : Prop :=
  ∀ c, 0 < ρ c ∧ ‖(x.1 c).2.1‖ + ρ c ≤ 1 ∧
    (∀ c', c' ≠ c → (x.1 c').1 = (x.1 c).1 → ρ c + ρ c' ≤ dist (x.1 c).2.1 (x.1 c').2.1) ∧
    (a.marked c = false → b.marked (x.1 c).1 = true → ρ c ≤ ‖rest d n (x.1 c).2.1‖)

/-- Admissible radii form a convex set. -/
theorem isRadii_convex {x : configs a b} {ρ ρ' : Fin a.card → ℝ} (hρ : IsRadii x ρ)
    (hσ : IsRadii x ρ') (τ : I) :
    IsRadii x fun c => (1 - (τ : ℝ)) * ρ c + τ * ρ' c := fun c => by
  obtain ⟨h1, h2, h3, h4⟩ := hρ c
  obtain ⟨k1, k2, k3, k4⟩ := hσ c
  have hτ := τ.2.1
  have hτ' := τ.2.2
  have hconv : ∀ {u v M : ℝ}, u ≤ M → v ≤ M → (1 - (τ : ℝ)) * u + τ * v ≤ M := fun hu hv => by
    nlinarith
  refine ⟨?_, ?_, fun c' hc he => ?_, fun hc hb => hconv (h4 hc hb) (k4 hc hb)⟩
  · rcases hτ.eq_or_lt with h0 | h0
    · simp [← h0, h1]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hτ') h1.le) (mul_pos h0 k1)
  · exact le_sub_iff_add_le'.1 (hconv (le_sub_iff_add_le'.2 h2) (le_sub_iff_add_le'.2 k2))
  · have := hconv (h3 c' hc he) (k3 c' hc he)
    dsimp only
    linarith

/-- The canonical radius about a point: its room, at most its distance from the axis when a plain
cube goes into a marked one. -/
def canonicalRadius (x : configs a b) (c : Fin a.card) : ℝ :=
  min (room (fun v => (x.1 v).1) (fun v => (x.1 v).2.1) c)
    (if a.marked c = false ∧ b.marked (x.1 c).1 = true then ‖rest d n (x.1 c).2.1‖ else 1)

/-- The canonical radii are admissible. -/
theorem isRadii_canonicalRadius (x : configs a b) : IsRadii x (canonicalRadius x) := fun c => by
  have hroom : ∀ v, canonicalRadius x v ≤ room (fun v => (x.1 v).1) (fun v => (x.1 v).2.1) v :=
    fun v => min_le_left _ _
  refine ⟨lt_min (room_pos (norm_lt_one_of_mem_cube (x.1 c).2) fun v hv he h =>
    hv (x.2.1 (Prod.ext he (Subtype.ext h)))) ?_, ?_, fun c' hc he => ?_, fun hc hb => ?_⟩
  · split_ifs with h
    · refine norm_pos_iff.2 fun h0 => ?_
      have := (x.2.2 c).1 ⟨h.2, (mem_axis_iff _).2 h0⟩
      rw [h.1] at this
      exact Bool.false_ne_true this
    · exact zero_lt_one
  · have := (hroom c).trans (room_le _ _ c)
    linarith
  · exact (add_le_add (hroom c) (hroom c')).trans
      (room_add_room_le (fun v => (x.1 v).1) (fun v => (x.1 v).2.1) hc he)
  · exact (min_le_right _ _).trans (le_of_eq (if_pos ⟨hc, hb⟩))

/-- The target of a point of a configuration is locally constant. -/
theorem isLocallyConstant_fst :
    IsLocallyConstant fun (x : configs a b) v => (x.1 v).1 :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun v =>
    continuous_fst.comp ((continuous_apply v).comp continuous_subtype_val))

/-- The coordinates of a point of a configuration are continuous. -/
theorem continuous_snd_configs (c : Fin a.card) :
    Continuous fun x : configs a b => (x.1 c).2.1 :=
  continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply c).comp
    continuous_subtype_val))

/-- The canonical radii are continuous. -/
theorem continuous_canonicalRadius : Continuous (canonicalRadius : configs a b → _) := by
  refine continuous_pi fun c => (continuous_room isLocallyConstant_fst
    continuous_snd_configs c).min (continuous_iff_continuousAt.2 fun x₀ => ?_)
  have h : Continuous fun x : configs a b =>
      if a.marked c = false ∧ b.marked (x₀.1 c).1 = true then ‖rest d n (x.1 c).2.1‖ else 1 := by
    split_ifs
    · exact ((rest d n).continuous.comp (continuous_snd_configs c)).norm
    · exact continuous_const
  refine h.continuousAt.congr ?_
  filter_upwards [isLocallyConstant_fst.eventually_eq x₀] with x hx
  simp only [show (x.1 c).1 = (x₀.1 c).1 from congrFun hx c]

variable (a b) in
/-- Configurations with admissible radii. -/
abbrev RadiiConfigs : Type := {q : configs a b × (Fin a.card → ℝ) // IsRadii q.1 q.2}

/-- The box about a point of a configuration. -/
def ballRect (q : RadiiConfigs a b) (c : Fin a.card) : RectMap n :=
  ⟨(fun _ => q.1.2 c, fun i => (q.1.1.1 c).2.1 i), fun i => by
    obtain ⟨h1, h2, -⟩ := q.2 c
    refine ⟨h1, ?_⟩
    have h3 : |(q.1.1.1 c).2.1 i| ≤ ‖(q.1.1.1 c).2.1‖ :=
      (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ _)
    dsimp only
    linarith⟩

/-- A box about a point is the point plus the scaled cube. -/
theorem ballRect_apply (q : RadiiConfigs a b) (c : Fin a.card) (y : Cube n) :
    ((ballRect q c).apply y).1 = (q.1.1.1 c).2.1 + q.1.2 c • y.1 :=
  funext fun i => add_comm (q.1.2 c * y.1 i) _

/-- A scaled point of the cube is shorter than the factor. -/
theorem norm_smul_cube_lt {r : ℝ} (hr : 0 < r) (y : Cube n) : ‖r • y.1‖ < r := by
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_iff_lt_one_right hr |>.2 (norm_lt_one_of_mem_cube y)

/-- The boxes about the points are disjoint. -/
theorem injective_ballRect (q : RadiiConfigs a b) :
    Function.Injective (rectMap (l := b.card) (fun c => (q.1.1.1 c).1) (ballRect q)) := by
  rintro ⟨c, y⟩ ⟨c', y'⟩ h
  rw [rectMap_apply, rectMap_apply] at h
  obtain ⟨ht, hx⟩ := Prod.mk.inj h
  by_cases hc : c = c'
  · subst hc
    exact Prod.ext rfl ((ballRect q c).apply_injective hx)
  exfalso
  have h1 := (q.2 c).2.2.1 c' (Ne.symm hc) ht.symm
  have hx' := congrArg Subtype.val hx
  rw [ballRect_apply, ballRect_apply] at hx'
  rw [dist_eq_norm, sub_eq_sub_iff_add_eq_add.2 (hx'.trans (add_comm _ _))] at h1
  linarith [norm_sub_le (q.1.2 c' • y'.1) (q.1.2 c • y.1),
    norm_smul_cube_lt (q.2 c).1 y, norm_smul_cube_lt (q.2 c').1 y']

/-- The balls about the points of a configuration, as a rectilinear embedding. -/
def ballEmb (q : RadiiConfigs a b) :
    cubeUnion n a.card ⟶ cubeUnion n b.card :=
  rectEmb _ (ballRect q) (injective_ballRect q)

/-- The balls respect the subspace. -/
theorem isMarkedEmbedding_ballEmb (q : RadiiConfigs a b) :
    MarkedCubes.IsMarkedEmbedding (d := d) a b (ballEmb q).1 := by
  refine ⟨?_, fun p _ t => twist_mapsTo_axis (ballRect q p.1) _⟩
  rintro ⟨c, y⟩
  change (b.marked (q.1.1.1 c).1 = true ∧ ((ballRect q c).apply y).1 ∈ axis d n) ↔
    (a.marked c = true ∧ y.1 ∈ axis d n)
  rw [ballRect_apply]
  rcases hc : a.marked c with _ | _
  · refine iff_of_false (fun h => ?_) (by simp)
    have h1 := (q.2 c).2.2.2 hc h.1
    have h2 := (mem_axis_iff _).1 h.2
    rw [map_add, add_eq_zero_iff_eq_neg] at h2
    rw [h2, norm_neg] at h1
    have h3 : ‖rest d n (q.1.2 c • y.1)‖ ≤ ‖q.1.2 c • y.1‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      rw [rest_apply]
      split_ifs
      · simp
      · exact norm_le_pi_norm _ i
    linarith [norm_smul_cube_lt (q.2 c).1 y]
  · obtain ⟨hb, hcen⟩ := (q.1.1.2.2 c).2 hc
    rw [and_iff_right hb, and_iff_right rfl]
    refine forall₂_congr fun i hi => ?_
    simp [hcen i hi, (q.2 c).1.ne']

/-- The balls about the points, as a marked embedding. -/
def ball (q : RadiiConfigs a b) : a ⟶ b :=
  ⟨(ballEmb q).1, isMarkedEmbedding_ballEmb q⟩

/-- The balls depend continuously on the points and radii. -/
theorem continuous_ball : Continuous (ball : RadiiConfigs a b → (a ⟶ b)) := by
  have hx : Continuous fun q : RadiiConfigs a b => q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hρ : Continuous fun q : RadiiConfigs a b => q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hfst : ∀ c, Continuous fun x : configs a b => (x.1 c).1 := fun c =>
    continuous_fst.comp ((continuous_apply c).comp continuous_subtype_val)
  have h : Continuous (ballEmb : RadiiConfigs a b →
      (cubeUnion n a.card ⟶ cubeUnion n b.card)) :=
    continuous_rectEmb (a := cubeUnion n a.card) (b := cubeUnion n b.card)
      (fun c => (hfst c).comp hx) fun c => Continuous.subtype_mk
        ((continuous_pi fun _ => (continuous_apply c).comp hρ).prodMk
          ((continuous_snd_configs c).comp hx)) _
  exact (continuous_subtype_val.comp h).subtype_mk _

/-- The centres of the balls are the points. -/
theorem centres_ball (q : RadiiConfigs a b) : centres (ball q) = q.1.1 :=
  Subtype.ext (funext fun c => Prod.ext rfl (Subtype.ext (by
    change ((ballRect q c).apply origin).1 = _
    simp [ballRect_apply, origin])))

/-- The small radii of an embedding are admissible at its centres. -/
theorem isRadii_small (e : a ⟶ b) : IsRadii (centres e) (small e).1.2 := fun c => by
  obtain ⟨⟨h0, -⟩, h2, h3⟩ := (small e).2 c
  have hr : ∀ v, (small e).1.2 v ≤ reach (small e).1.1 (small e).1.2 v := fun v =>
    le_mul_of_one_le_right ((small e).2 v).1.1.le (by linarith [bound_nonneg (small e).1.1 v])
  refine ⟨h0, ?_, fun c' hc he => ?_, fun hc hb => ?_⟩
  · have h : ‖centre e.1 c‖ + reach (small e).1.1 (small e).1.2 c ≤ 1 := h2
    change ‖centre e.1 c‖ + _ ≤ 1
    linarith [hr c]
  · exact (add_le_add (hr c) (hr c')).trans (h3 c' hc he)
  · have h : reach (small e).1.1 (small e).1.2 c ≤ (axisBound e c : ℝ) / 2 :=
      reach_toSmall_le (fun c => axisBound e c, e.1) c
    rw [axisBound, dif_pos ⟨hc, hb⟩] at h
    change _ ≤ ‖rest d n (centre e.1 c)‖
    dsimp only at h
    linarith [hr c, norm_nonneg (rest d n (centre e.1 c))]

/-- The linearisation at the centres consists of the balls with the small radii. -/
theorem linearisedLast_eq_ball (e : a ⟶ b) :
    linearisedLast a b e = ball ⟨(centres e, (small e).1.2), isRadii_small e⟩ := by
  refine Subtype.ext (Emb1.eq_of_isRect_of_map_eq
    (isRect_linearised_of_eq_zero (small e) (p := lastStage) rfl) (ballEmb _).2
    (ContinuousMap.ext fun p => ?_))
  obtain ⟨c, y⟩ := p
  refine Prod.ext rfl (Subtype.ext ?_)
  change linPoint (small e) lastStage c y.1 = ((ballRect _ c).apply y).1
  rw [ballRect_apply, linPoint, slope_of_eq_zero _ _ (p := lastStage) rfl,
    show matrixAt (small e).1.1 c 0 lastStage.1.2 = 1 from matrixAt_zero _ _ _]
  rfl

/-- The balls with the canonical radii. -/
def canonicalBalls : C(configs a b, a ⟶ b) :=
  ⟨fun x => ball ⟨(x, canonicalRadius x), isRadii_canonicalRadius x⟩,
    continuous_ball.comp ((continuous_id.prodMk continuous_canonicalRadius).subtype_mk _)⟩

variable (a b) in
/-- **Marked embeddings are configurations of their centres up to homotopy.** -/
theorem exists_homotopyEquiv_configs :
    ∃ e : ContinuousMap.HomotopyEquiv (a ⟶ b) (configs a b), ∀ f, e.toFun f = centres f := by
  refine ⟨⟨⟨centres, continuous_centres⟩, canonicalBalls, ?_, ?_⟩, fun _ => rfl⟩
  · obtain ⟨H⟩ := exists_homotopy_linearised a b
    let K : ContinuousMap.Homotopy (canonicalBalls.comp ⟨centres, continuous_centres⟩)
        (linearisedLast a b) :=
      { toFun := fun q => ball ⟨(centres q.2,
          fun c => (1 - (q.1 : ℝ)) * canonicalRadius (centres q.2) c + q.1 * (small q.2).1.2 c),
          isRadii_convex (isRadii_canonicalRadius _) (isRadii_small q.2) q.1⟩
        continuous_toFun := continuous_ball.comp
          (((continuous_centres.comp continuous_snd).prodMk (continuous_pi fun c =>
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              ((continuous_apply c).comp (continuous_canonicalRadius.comp
                (continuous_centres.comp continuous_snd)))).add
              ((continuous_subtype_val.comp continuous_fst).mul
                ((continuous_small_radius c).comp (continuous_small.comp continuous_snd))))
            ).subtype_mk _)
        map_zero_left := fun e => congrArg ball (Subtype.ext (Prod.ext rfl (funext fun c => by
          simp)))
        map_one_left := fun e => by
          rw [linearisedLast_eq_ball e]
          exact congrArg ball (Subtype.ext (Prod.ext rfl (funext fun c => by simp))) }
    exact ⟨K.trans H.symm⟩
  · rw [show (ContinuousMap.comp ⟨centres, continuous_centres⟩ canonicalBalls :
        C(configs a b, configs a b)) = ContinuousMap.id _ from
      ContinuousMap.ext fun x => centres_ball _]

section Restrict

variable {S t : MarkedCubes d n} {inl : a ⟶ S} {inr : b ⟶ S}
  (e : Fin a.card ⊕ Fin b.card ≃ Fin S.card)
  (hl : ∀ c, inl.1.map (c, origin) = (e (Sum.inl c), origin))
  (hr : ∀ c, inr.1.map (c, origin) = (e (Sum.inr c), origin))

include hl in
/-- The centres of a restriction are some of the centres. -/
theorem centres_comp_inl (g : S ⟶ t) (c : Fin a.card) :
    (centres (inl ≫ g)).1 c = (centres g).1 (e (Sum.inl c)) :=
  congrArg g.1.map (hl c)

include hl in
/-- The marks of a part are those of the union. -/
theorem marked_inl (c : Fin a.card) : S.marked (e (Sum.inl c)) = a.marked c := by
  have h := inl.2.1 (c, origin)
  rw [hl c] at h
  exact Bool.eq_iff_iff.2 ⟨fun hc => (h.1 ⟨hc, origin_mem_axis⟩).1,
    fun hc => (h.2 ⟨hc, origin_mem_axis⟩).1⟩

/-- Configurations of a union of two parts with different marks are pairs of configurations. -/
def configsProdHomeomorph (hab : ∀ i j, a.marked i ≠ b.marked j)
    (hml : ∀ c, S.marked (e (Sum.inl c)) = a.marked c)
    (hmr : ∀ c, S.marked (e (Sum.inr c)) = b.marked c) :
    configs S t ≃ₜ configs a t × configs b t where
  toFun x := (⟨fun c => x.1 (e (Sum.inl c)),
      x.2.1.comp (e.injective.comp Sum.inl_injective),
      fun c => (x.2.2 _).trans (by rw [hml])⟩,
    ⟨fun c => x.1 (e (Sum.inr c)), x.2.1.comp (e.injective.comp Sum.inr_injective),
      fun c => (x.2.2 _).trans (by rw [hmr])⟩)
  invFun p := ⟨fun s => Sum.elim p.1.1 p.2.1 (e.symm s), by
    refine (Function.Injective.sumElim p.1.2.1 p.2.2.1 fun i j h => hab i j ?_).comp
      e.symm.injective
    exact Bool.eq_iff_iff.2 ((p.1.2.2 i).symm.trans ((by rw [h]) : _ ↔ _) |>.trans (p.2.2.2 j)),
    fun s => by
      obtain ⟨u, rfl⟩ := e.surjective s
      rcases u with c | c <;> simp [hml, hmr, p.1.2.2, p.2.2.2]⟩
  left_inv x := Subtype.ext (funext fun s => by
    obtain ⟨u, rfl⟩ := e.surjective s
    rcases u with c | c <;> simp)
  right_inv p := Prod.ext (Subtype.ext (funext fun c => by simp))
    (Subtype.ext (funext fun c => by simp))
  continuous_toFun := Continuous.prodMk
    (continuous_induced_rng.2 (continuous_pi fun c =>
      (continuous_apply (e (Sum.inl c))).comp continuous_subtype_val))
    (continuous_induced_rng.2 (continuous_pi fun c =>
      (continuous_apply (e (Sum.inr c))).comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
    rcases e.symm s with c | c
    · exact (continuous_apply c).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply c).comp (continuous_subtype_val.comp continuous_snd)

include hl hr in
/-- **Embeddings of a plain and a marked part are independent up to homotopy.**  When the two
parts of a union have different marks, restriction to them is a homotopy equivalence from the
embeddings of the union to the pairs of embeddings of the parts. -/
theorem exists_homotopyEquiv_restrict (hab : ∀ i j, a.marked i ≠ b.marked j) :
    ∃ E : ContinuousMap.HomotopyEquiv (S ⟶ t) ((a ⟶ t) × (b ⟶ t)),
      ∀ g, E.toFun g = (inl ≫ g, inr ≫ g) := by
  let r : C(S ⟶ t, (a ⟶ t) × (b ⟶ t)) :=
    ⟨fun g => (inl ≫ g, inr ≫ g),
      ((MarkedCubes.continuous_comp a S t).comp (continuous_const.prodMk continuous_id)).prodMk
        ((MarkedCubes.continuous_comp b S t).comp (continuous_const.prodMk continuous_id))⟩
  let h := configsProdHomeomorph (t := t) e hab (marked_inl e hl)
    (marked_inl (inl := inr) ((Equiv.sumComm _ _).trans e) hr)
  obtain ⟨eS, heS⟩ := exists_homotopyEquiv_configs S t
  obtain ⟨ea, hea⟩ := exists_homotopyEquiv_configs a t
  obtain ⟨eb, heb⟩ := exists_homotopyEquiv_configs b t
  let E := (eS.trans h.toHomotopyEquiv).trans (ea.prodCongr eb).symm
  have hk : (ea.prodCongr eb).toFun.comp r = (eS.trans h.toHomotopyEquiv).toFun :=
    ContinuousMap.ext fun g => by
      change (ea.toFun (inl ≫ g), eb.toFun (inr ≫ g)) = h (eS.toFun g)
      rw [heS, hea, heb]
      exact Prod.ext (Subtype.ext (funext (centres_comp_inl e hl g) :))
        (Subtype.ext (funext
          (centres_comp_inl (inl := inr) ((Equiv.sumComm _ _).trans e) hr g) :))
  have hE : E.toFun.Homotopic r := by
    have h1 : E.toFun = ((ea.prodCongr eb).invFun.comp (ea.prodCongr eb).toFun).comp r := by
      rw [ContinuousMap.comp_assoc, hk]
      rfl
    rw [h1]
    simpa only [ContinuousMap.id_comp] using
      (ea.prodCongr eb).left_inv.comp (ContinuousMap.Homotopic.refl r)
  exact ⟨⟨r, E.invFun, (((ContinuousMap.Homotopic.refl E.invFun).comp hE.symm).trans E.left_inv),
    ((hE.symm.comp (.refl E.invFun)).trans E.right_inv)⟩, fun _ => rfl⟩

end Restrict

end FieldTheoryResults.DefectTriple

end

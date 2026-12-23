/-
Round discs give the fundamental groupoid of all families of discs on a gluing pattern.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.RoundDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.ShadowEquivalence

/-!
# Round discs and all families of discs

On the surface of a gluing pattern, spread over the plane by the drawing, the inclusion of the
round families of discs into all families induces an equivalence of fundamental groupoids.  A
compact family of discs has a shadow of framed points, and small round discs follow it.

## Main definitions

* `FactorizationHomology.Bridge.planeShadow`: the centres framed by chords in the drawing.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_roundInclusion`.
-/

open Set CategoryTheory Topology Metric Function
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe v

variable {n : ℕ} (P : Surface.GluingPattern n) {r : ℕ}

/-- The drawing is injective on each sheet. -/
theorem injective_planeDevelop_of_sheetWeight_pos {U : Option (Fin n)}
    {x y : (ofPattern P).Surface} (hx : 0 < (ofPattern P).sheetWeight U x)
    (hy : 0 < (ofPattern P).sheetWeight U y) (h : planeDevelop P x = planeDevelop P y) : x = y := by
  cases U with
  | none =>
    obtain ⟨z, rfl⟩ := (ofPattern P).mem_range_discMap_of_sheetWeight_pos hx
    obtain ⟨z', rfl⟩ := (ofPattern P).mem_range_discMap_of_sheetWeight_pos hy
    rw [planeDevelop_discMap, planeDevelop_discMap] at h
    exact congrArg _ (Subtype.ext (injective_discPlane h))
  | some i =>
    obtain ⟨w, rfl⟩ := (ofPattern P).mem_range_bandMap_of_sheetWeight_pos hx
    obtain ⟨w', rfl⟩ := (ofPattern P).mem_range_bandMap_of_sheetWeight_pos hy
    rw [planeDevelop_bandMap, planeDevelop_bandMap] at h
    exact congrArg (fun v => (ofPattern P).bandMap (i, v))
      (Subtype.ext (injOn_bandPlane (place_add_one_le P i) w.2 w'.2 h))

theorem planeDevelop_chordEnd_ne (e : Canon.DiscEmbeddings (ofPattern P).orientation r)
    (i : Fin r) : planeDevelop P (e.1 (i, (ofPattern P).familyChordEnd e i)) -
      planeDevelop P (e.centres i) ≠ 0 := fun h => by
  have hc : Continuous fun w => e.1 (i, w) := e.1.continuous.comp (Continuous.prodMk_right i)
  obtain ⟨U, hU⟩ := (ofPattern P).exists_sheet hc
  have hpos := (ofPattern P).chordLength_pos hc
  have hx := hU ((ofPattern P).familyChordEnd e i)
    (by simp [Canon.GluingPattern.familyChordEnd, Canon.GluingPattern.chordEnd, abs_of_pos hpos])
  have hy := hU Canon.planeDiscCentre (by simp [Canon.planeDiscCentre, hpos.le])
  have := congrArg (fun q : Fin r × Canon.PlaneDisc => (q.2 : ℂ))
    (e.2.1.injective (injective_planeDevelop_of_sheetWeight_pos P hx hy (sub_eq_zero.1 h)))
  simp [Canon.GluingPattern.familyChordEnd, Canon.GluingPattern.chordEnd, Canon.planeDiscCentre,
    hpos.ne'] at this

/-- The shadow of embedded discs in the drawing: centres framed by chords. -/
def planeShadow (r : ℕ) : C(Canon.DiscEmbeddings (ofPattern P).orientation r,
    Canon.FramedPoints (ofPattern P).Surface r) where
  toFun e := ⟨fun i => (e.centres i,
      planeDevelop P (e.1 (i, (ofPattern P).familyChordEnd e i)) - planeDevelop P (e.centres i)),
    e.injective_centres, planeDevelop_chordEnd_ne P e⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hc : Continuous fun e : Canon.DiscEmbeddings (ofPattern P).orientation r =>
        e.centres i :=
      ((ofPattern P).continuous_eval_embedding i).comp (continuous_id.prodMk continuous_const)
    exact hc.prodMk (((planeDevelop P).continuous.comp
      (((ofPattern P).continuous_eval_embedding i).comp (continuous_id.prodMk
        ((Complex.continuous_ofReal.comp ((ofPattern P).continuous_chordLength i)).subtype_mk
          fun e => ((ofPattern P).familyChordEnd e i).2)))).sub
      ((planeDevelop P).continuous.comp hc))

theorem planeShadow_snd_of_round {e : Canon.DiscEmbeddings (ofPattern P).orientation r}
    {x : Fin r → (ofPattern P).Surface} {a : Fin r → ℂ}
    (h : e.IsRoundAt (planeDevelop P) x a) (i : Fin r) :
    ((planeShadow P r e).1 i).2 =
      ((ofPattern P).chordLength fun w => e.1 (i, w) : ℝ) * a i := by
  change planeDevelop P (e.1 (i, (ofPattern P).familyChordEnd e i)) -
    planeDevelop P (e.centres i) = _
  rw [(h i).2, (h i).1, add_sub_cancel_left, mul_comm]
  rfl

theorem chordLength_mem (e : Canon.DiscEmbeddings (ofPattern P).orientation r) (i : Fin r) :
    ((ofPattern P).chordLength fun w => e.1 (i, w)) ∈ Ioc (0 : ℝ) 1 :=
  ⟨(ofPattern P).chordLength_pos (e.1.continuous.comp (Continuous.prodMk_right i)),
    ((ofPattern P).chordLength_le _).trans (by norm_num)⟩

theorem isShadowFraming_planeShadow :
    Canon.IsShadowFraming (planeDevelop P) (planeShadow P r) where
  point_eq _ _ := rfl
  framing_of_round e _ _ h i :=
    ⟨_, (chordLength_mem P e i).1, planeShadow_snd_of_round P h i⟩

section Families

variable {S : Type v} [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {D : C(S, ℂ)}
  {X : Type*} [TopologicalSpace X]

/-- A continuous family of round discs with each disc shrunk by its own factor. -/
theorem exists_shrinkEach (f : C(X, RoundDiscs o D r)) (s : Fin r → C(X, ℝ))
    (hs : ∀ i x, s i x ∈ Ioc (0 : ℝ) 1) :
    ∃ g : C(X, RoundDiscs o D r), ∀ x, (g x).1.IsRoundAt D (f x).1.centres
      fun i => (s i x : ℂ) * (f x).factor i := by
  let m : X → Canon.DiscConfiguration r r := fun x =>
    { target := id
      centre := 0
      scale := fun i => (s i x : ℂ)
      scale_ne_zero := fun i => Complex.ofReal_ne_zero.2 (hs i x).1.ne'
      inside := fun i => by simp [Complex.norm_real, abs_of_pos (hs i x).1, (hs i x).2]
      separated := fun i j hij h => absurd h hij }
  have : LocallyCompactSpace Canon.PlaneDisc := isOpen_ball.locallyCompactSpace
  have hslice : ∀ i, Continuous fun q : X × Canon.PlaneDisc =>
      (f q.1).1.1 ((m q.1).toFun (i, q.2)) := fun i =>
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp
      (f.continuous.comp continuous_fst))).prodMk (continuous_const.prodMk
        (Continuous.subtype_mk (continuous_const.add
          ((Complex.continuous_ofReal.comp ((s i).continuous.comp continuous_fst)).mul
            (continuous_subtype_val.comp continuous_snd))) _)))
  have hall : Continuous fun q : Fin r × (X × Canon.PlaneDisc) =>
      (f q.2.1).1.1 ((m q.2.1).toFun (q.1, q.2.2)) := continuous_prod_of_discrete_left.2 hslice
  refine ⟨⟨fun x => RoundDiscs.precomp (m x) (f x), ((ContinuousMap.continuous_of_continuous_uncurry
    (fun x => ((m x).precomp (f x).1).1) (hall.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).subtype_mk _).subtype_mk _⟩,
    fun x i => ?_⟩
  have hc : (m x).toFun (i, Canon.planeDiscCentre) = (i, Canon.planeDiscCentre) :=
    Prod.ext rfl (Subtype.ext (by simp [Canon.DiscConfiguration.toFun, m, Canon.planeDiscCentre]))
  refine ⟨congrArg (f x).1.1 hc, fun z => ?_⟩
  change D ((f x).1.1 ((m x).toFun (i, z))) = _
  rw [Canon.DiscConfiguration.toFun, (f x).develop_apply]
  simp [m]
  ring

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space S]

/-- Small round discs follow a compact family of points. -/
theorem exists_roundFamily (hD : Canon.IsDevelopingMap o D) (c : T → Fin r → S)
    (hc : ∀ i, Continuous fun t => c t i) (hinj : ∀ t, Injective (c t)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (τ : C(X, T)) (a : Fin r → C(X, ℂ)), (∀ i x, a i x ≠ 0) →
      (∀ i x, ‖a i x‖ < R) →
      ∃ E : C(X, RoundDiscs o D r), ∀ x, (E x).1.IsRoundAt D (c (τ x)) fun i => a i x := by
  obtain ⟨W⟩ := Canon.exists_sheets hD.isLocalHomeomorph (c := c) hc hinj
  refine ⟨W.radius, W.radius_pos, fun τ a ha0 haR => ?_⟩
  obtain ⟨E, hE⟩ := hD.exists_discFamily W τ (fun i p => a i p.1 * p.2)
    (fun i => (((a i).continuous.comp continuous_fst).mul continuous_snd).continuousOn)
    (fun i x => (mul_right_injective₀ (ha0 i x)).injOn) (fun i x => mul_zero _)
    (fun i x z hz => mem_ball_zero_iff.2 <| (norm_mul_le _ _).trans_lt <|
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hz).le) (haR i x))
    fun i x z _ => (Canon.isPlaneOrientationPreservingAt_affine (ha0 i x) 0 z).congr
      (.of_forall fun w => by simp)
  have hE' : ∀ x, (E x).IsRoundAt D (c (τ x)) fun i => a i x := hE
  exact ⟨⟨fun x => ⟨E x, _, _, hE' x⟩, E.continuous.subtype_mk _⟩, hE'⟩

end Families

variable (r) in
/-- The inclusion of round families of discs into all families. -/
abbrev roundInclusion : C(RoundDiscs (ofPattern P).orientation (planeDevelop P) r,
    Canon.DiscEmbeddings (ofPattern P).orientation r) :=
  ⟨Subtype.val, continuous_subtype_val⟩

section Rounding

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  (f : C(T, Canon.DiscEmbeddings (ofPattern P).orientation r))

theorem exists_bound_shadow : ∃ M : ℝ, 0 ≤ M ∧ ∀ t i, ‖((planeShadow P r (f t)).1 i).2‖ ≤ M := by
  choose M hM using fun i => isCompact_univ.exists_bound_of_continuousOn
    ((Canon.FramedPoints.continuous_snd i).comp
      ((planeShadow P r).continuous.comp f.continuous)).continuousOn
  exact ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun t i =>
    ((hM i t (mem_univ t)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (M i)) (Finset.mem_univ i))⟩

/-- A compact family of discs is followed by small round discs turned as its shadow; where the
family is round these are shrinks of it. -/
theorem exists_rounding : ∃ δ ∈ Ioc (0 : ℝ) 1,
    ∃ E : C(T, RoundDiscs (ofPattern P).orientation (planeDevelop P) r), ∀ t,
      (E t).1.IsRoundAt (planeDevelop P) (f t).centres
        fun i => (δ : ℂ) * ((planeShadow P r (f t)).1 i).2 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_shadow P f
  obtain ⟨R, hR, hfam⟩ := exists_roundFamily (X := T) (isDevelopingMap_planeDevelop P)
    (fun t => (f t).centres)
    (fun i => (Canon.FramedPoints.continuous_fst i).comp
      ((planeShadow P r).continuous.comp f.continuous))
    fun t => (f t).injective_centres
  have hδ : min 1 (R / (M + 1)) ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  obtain ⟨E, hE⟩ := hfam (ContinuousMap.id T)
    (fun i => ⟨fun t => (min 1 (R / (M + 1)) : ℝ) * ((planeShadow P r (f t)).1 i).2,
      continuous_const.mul ((Canon.FramedPoints.continuous_snd i).comp
        ((planeShadow P r).continuous.comp f.continuous))⟩)
    (fun i t => mul_ne_zero (Complex.ofReal_ne_zero.2 hδ.1.ne') ((planeShadow P r (f t)).2.2 i))
    fun i t => by
      simp only [ContinuousMap.coe_mk, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ.1.le]
      calc min 1 (R / (M + 1)) * ‖((planeShadow P r (f t)).1 i).2‖
          ≤ R / (M + 1) * M :=
            mul_le_mul (min_le_right _ _) (hM t i) (norm_nonneg _) (by positivity)
        _ < R := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
  exact ⟨_, hδ, E, hE⟩

end Rounding

/-- The factor by which a round family is shrunk towards its rounding. -/
def shrinkTime (δ u : ℝ) (e : Canon.DiscEmbeddings (ofPattern P).orientation r) (i : Fin r) : ℝ :=
  1 - u + u * (δ * (ofPattern P).chordLength fun w => e.1 (i, w))

theorem shrinkTime_mem {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (u : I)
    (e : Canon.DiscEmbeddings (ofPattern P).orientation r) (i : Fin r) :
    shrinkTime P δ u e i ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := chordLength_mem P e i
  have h₃ := mul_pos hδ.1 h₁
  have h₄ : δ * ((ofPattern P).chordLength fun w => e.1 (i, w)) ≤ 1 :=
    mul_le_one₀ hδ.2 h₁.le h₂
  refine ⟨?_, by unfold shrinkTime; nlinarith [u.2.1]⟩
  unfold shrinkTime
  rcases u.2.1.eq_or_lt with e' | e'
  · simp [← e']
  · nlinarith [u.2.2, mul_pos e' h₃]

/-- Families of round discs shrunk towards their roundings. -/
theorem exists_shrink_to_rounding {X : Type*} [TopologicalSpace X] {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (f : C(X, RoundDiscs (ofPattern P).orientation (planeDevelop P) r)) :
    ∃ G : C(I × X, RoundDiscs (ofPattern P).orientation (planeDevelop P) r), ∀ u x,
      (G (u, x)).1.IsRoundAt (planeDevelop P) (f x).1.centres fun i =>
        (shrinkTime P δ u (f x).1 i : ℂ) * (f x).factor i :=
  (exists_shrinkEach (f.comp ContinuousMap.snd)
    (fun i => ⟨fun q : I × X => shrinkTime P δ q.1 (f q.2).1 i,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.mul
          (((ofPattern P).continuous_chordLength i).comp
            (continuous_subtype_val.comp (f.continuous.comp continuous_snd))))))⟩)
    fun i q => shrinkTime_mem P hδ q.1 _ i).imp fun _ h u x => h (u, x)

theorem shrinkTime_zero (δ : ℝ) (e : Canon.DiscEmbeddings (ofPattern P).orientation r) (i : Fin r) :
    shrinkTime P δ 0 e i = 1 := by
  simp [shrinkTime]

theorem shrinkTime_one_mul (δ : ℝ)
    (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) (i : Fin r) :
    (shrinkTime P δ 1 y.1 i : ℂ) * y.factor i =
      (δ : ℂ) * ((planeShadow P r y.1).1 i).2 := by
  rw [planeShadow_snd_of_round P y.isRoundAt i]
  simp [shrinkTime]
  ring

theorem eq_of_isRoundAt {y y' : RoundDiscs (ofPattern P).orientation (planeDevelop P) r}
    {x : Fin r → (ofPattern P).Surface} {a : Fin r → ℂ}
    (h : y.1.IsRoundAt (planeDevelop P) x a) (h' : y'.1.IsRoundAt (planeDevelop P) x a) : y = y' :=
  Subtype.ext (h.eq (isDevelopingMap_planeDevelop P).isLocalHomeomorph h')

/-- A loop of round discs that is null-homotopic among all discs is null-homotopic among round
discs. -/
theorem kills_of_homotopic_refl {y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r}
    (ℓ : Path y y) (h : (ℓ.map (roundInclusion P r).continuous).Homotopic (Path.refl y.1)) :
    Kills (𝟭 (FundamentalGroupoid (RoundDiscs (ofPattern P).orientation (planeDevelop P) r)))
      ℓ := by
  obtain ⟨Γ⟩ := h
  obtain ⟨δ, hδ, E, hE⟩ := exists_rounding P
    (⟨fun q : I × I => Γ (q.2, q.1), Γ.continuous.comp continuous_swap⟩ :
      C(I × I, Canon.DiscEmbeddings (ofPattern P).orientation r))
  obtain ⟨G, hG⟩ := exists_shrink_to_rounding P hδ (⟨ℓ, ℓ.continuous⟩ : C(I, RoundDiscs _ _ r))
  have hG0 : ∀ t, G (0, t) = ℓ t := fun t => by
    refine eq_of_isRoundAt P (hG 0 t) ?_
    simpa [shrinkTime_zero] using (ℓ t).isRoundAt
  have hG1 : ∀ t, G (1, t) = E (t, 0) := fun t => by
    refine eq_of_isRoundAt P (hG 1 t) ?_
    have h := hE (t, 0)
    simp only [ContinuousMap.coe_mk, Γ.apply_zero] at h
    simpa [shrinkTime_one_mul] using h
  have hGside : ∀ u, G (u, 0) = G (u, 1) := fun u => by
    refine eq_of_isRoundAt P (hG u 0) ?_
    simpa using hG u 1
  have hEside : ∀ s, E (0, s) = E (1, s) := fun s => by
    refine eq_of_isRoundAt P (hE (0, s)) ?_
    simpa [Path.Homotopy.source, Path.Homotopy.target] using hE (1, s)
  refine Kills.congr ?_ hG0
  rw [kills_iff_of_homotopy (𝟭 _) (fun q : I × I => G (q.2, q.1))
    (G.continuous.comp continuous_swap) hGside]
  refine Kills.congr (γ := fun t => E (t, 0)) ?_ fun t => (hG1 t).symm
  rw [kills_iff_of_homotopy (𝟭 _) E E.continuous hEside]
  have hconst : ∀ t, Path.refl (E (0, 1)) t = E (t, 1) := fun t => by
    refine eq_of_isRoundAt P (hE (0, 1)) ?_
    simpa [Γ.apply_one] using hE (t, 1)
  exact (kills_of_pathClass (Φ := 𝟭 _) (p := Path.refl (E (0, 1))) rfl).congr hconst

/-- Every isotopy between round families is, rel ends, one through round families. -/
theorem exists_path_map_homotopic
    {x y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r} (p : Path x.1 y.1) :
    ∃ q : Path x y, (q.map (roundInclusion P r).continuous).Homotopic p := by
  obtain ⟨δ, hδ, E, hE⟩ := exists_rounding P
    (⟨p, p.continuous⟩ : C(I, Canon.DiscEmbeddings (ofPattern P).orientation r))
  obtain ⟨Gx, hGx⟩ := exists_shrink_to_rounding P hδ (ContinuousMap.const Unit x)
  obtain ⟨Gy, hGy⟩ := exists_shrink_to_rounding P hδ (ContinuousMap.const Unit y)
  let kx : Path x (E 0) :=
    { toFun := fun u => Gx (u, ())
      continuous_toFun := Gx.continuous.comp (by fun_prop)
      source' := eq_of_isRoundAt P (hGx 0 ()) (by simpa [shrinkTime_zero] using x.isRoundAt)
      target' := eq_of_isRoundAt P (hGx 1 ())
        (by simpa [shrinkTime_one_mul] using hE 0) }
  let ky : Path y (E 1) :=
    { toFun := fun u => Gy (u, ())
      continuous_toFun := Gy.continuous.comp (by fun_prop)
      source' := eq_of_isRoundAt P (hGy 0 ()) (by simpa [shrinkTime_zero] using y.isRoundAt)
      target' := eq_of_isRoundAt P (hGy 1 ())
        (by simpa [shrinkTime_one_mul] using hE 1) }
  let mid : Path (E 0) (E 1) := ⟨E, rfl, rfl⟩
  refine ⟨kx.trans (mid.trans ky.symm), ?_⟩
  have := Canon.IsShadowFraming.isEquivalence_map (isDevelopingMap_planeDevelop P)
    (isShadowFraming_planeShadow P (r := r))
  refine Quotient.exact (Functor.map_injective (FundamentalGroupoid.map (planeShadow P r))
    (X := ⟨x.1⟩) (Y := ⟨y.1⟩) (a₁ := ⟦_⟧) (a₂ := ⟦p⟧) (Quotient.sound ?_))
  refine ((Canon.FramedPoints.homotopic_of_sameRay fun t i => ?_).symm.trans
    (((Path.Homotopic.refl _).hcomp ⟨Path.Homotopy.transRefl (p.map (planeShadow P r).continuous)⟩
      ).trans ⟨Path.Homotopy.reflTrans _⟩) :)
  have hray : ∀ {e : Canon.DiscEmbeddings (ofPattern P).orientation r}
      (d : Canon.DiscEmbeddings (ofPattern P).orientation r) {k : ℝ}, 0 < k →
      e.IsRoundAt (planeDevelop P) d.centres
        (fun i => (k : ℂ) * ((planeShadow P r d).1 i).2) →
      ((planeShadow P r e).1 i).1 = ((planeShadow P r d).1 i).1 ∧
        ∃ c : ℝ, 0 < c ∧ ((planeShadow P r e).1 i).2 = c * ((planeShadow P r d).1 i).2 :=
    fun {e} d {k} hk he => ⟨(he i).1, _, mul_pos (chordLength_mem P e i).1 hk, by
      rw [planeShadow_snd_of_round P he i]; push_cast; ring⟩
  have hside : ∀ {e : Canon.DiscEmbeddings (ofPattern P).orientation r}
      (d : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) {k : Fin r → ℝ},
      (∀ i, 0 < k i) →
      e.IsRoundAt (planeDevelop P) d.1.centres (fun i => (k i : ℂ) * d.factor i) →
      ((planeShadow P r e).1 i).1 = ((planeShadow P r d.1).1 i).1 ∧
        ∃ c : ℝ, 0 < c ∧ ((planeShadow P r e).1 i).2 = c * ((planeShadow P r d.1).1 i).2 :=
    fun {e} d {k} hk he => ⟨(he i).1,
      ((ofPattern P).chordLength fun w => e.1 (i, w)) * k i /
        (ofPattern P).chordLength fun w => d.1.1 (i, w),
      div_pos (mul_pos (chordLength_mem P e i).1 (hk i)) (chordLength_mem P d.1 i).1, by
        rw [planeShadow_snd_of_round P he i, planeShadow_snd_of_round P d.isRoundAt i]
        push_cast
        field_simp [Complex.ofReal_ne_zero.2 (chordLength_mem P d.1 i).1.ne']⟩
  simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.refl_apply,
    Path.symm_apply]
  split_ifs
  · exact hside x (fun i => (shrinkTime_mem P hδ _ x.1 i).1) (hGx _ ())
  · exact hray _ hδ.1 (hE _)
  · exact hside y (fun i => (shrinkTime_mem P hδ _ y.1 i).1) (hGy _ ())

/-- The inclusion of round families of discs is an equivalence of fundamental groupoids. -/
theorem isEquivalence_roundInclusion :
    (FundamentalGroupoid.map (roundInclusion P r)).IsEquivalence := by
  set F := FundamentalGroupoid.map (roundInclusion P r)
  have hfaithful : F.Faithful := ⟨fun {x y} f g hfg => by
    have hloop : ∀ L : x ⟶ x, F.map L = 𝟙 _ → L = 𝟙 _ := fun L hL => by
      obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective L
      exact kills_of_homotopic_refl P ℓ (Quotient.exact hL) _ ℓ fun _ => rfl
    have h1 := hloop (f ≫ inv g) (by simp [hfg])
    rwa [IsIso.comp_inv_eq, Category.id_comp] at h1⟩
  have hfull : F.Full := ⟨fun {x y} m => by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective m
    obtain ⟨q, hq⟩ := exists_path_map_homotopic P p
    exact ⟨⟦q⟧, Quotient.sound hq⟩⟩
  have hesurj : F.EssSurj := ⟨fun c => by
    have := Canon.pathConnectedSpace_discEmbeddings
      (isDevelopingMap_planeDevelop P).manifoldInterior_eq (ofPattern P).orientation r
    obtain ⟨δ, -, E, -⟩ := exists_rounding P (ContinuousMap.const Unit c.as)
    exact ⟨⟨E ()⟩, ⟨(Groupoid.isoEquivHom (F.obj ⟨E ()⟩) c).symm
      (FundamentalGroupoid.fromPath (.mk (PathConnectedSpace.somePath (E ()).1 c.as)))⟩⟩⟩
  exact ⟨hfaithful, hfull, hesurj⟩

end FactorizationHomology.Bridge

end

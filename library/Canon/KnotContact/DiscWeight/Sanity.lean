/-
Tests of Seifert normals, endpoint paths, classes of arcs, dual fields and weights of discs.
-/
import Canon.KnotContact.DiscWeight
import Canon.Knot.PairLinkingNumber.Sanity
import Canon.Knot.Standard
import Canon.KnotContact.PuncturedDisc.Sanity
import Canon.Lemmas.KnotContact.ConormalDGA.Coordinates
import Canon.Lemmas.KnotContact.DiscWeight.NormalField
import Canon.Lemmas.KnotContact.DiscWeight.OppositeRays
import Canon.Lemmas.KnotContact.DualField.TwoFields
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.KnotContact.UnknotTurn
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.KnotContact.DiscWeight.EndpointPaths
import Canon.Lemmas.KnotContact.DiscWeight.UnknotCrossing
import Canon.Lemmas.KnotContact.DualField.WeightUnique
import Canon.Lemmas.KnotContact.PuncturedDisc.CollinearDisc
import Canon.Lemmas.KnotContact.DiscWeight.TouchingField

/-!
# Tests of classes and weights of discs

Seifert fields of the round circle and fields that are not; the existence of such fields; the
coordinates on the lift and the sense of the meridian; the endpoint paths of a chord and their
turns; a field dual to the fibre sphere, fields that miss one condition each, and the existence of
dual fields.

The boundary arcs of a disc have one tuple of classes, for every Seifert field.  Every disc lies in
one moduli space, and the discs of a point are those that arise from one another by automorphisms of
the domain and translations.  The disc over a chord between three collinear points shows the order
of the chords and of the classes.  With three negative punctures a moduli space can be infinite.

Four discs over a diameter of the round circle have the weights `λ μ`, `λ`, `μ` and `U`, and the
last of them meets the 4-cycle as a fibre sphere does; a disc that touches the 4-cycle has no
weight; the cylinder over a chord has weight zero; other endpoint paths and other dual fields.
-/

noncomputable section

namespace KnotContact.DiscWeightSanity

open scoped RealInnerProductSpace ContDiff Topology Manifold
open Real RigidDiscs

/-- The value of the round circle. -/
theorem circle_apply (t : ℝ) : Knot.unknot 0 t = !₂[cos t, sin t, 0] := rfl

/-- The velocity of the round circle. -/
theorem deriv_circle (t : ℝ) : deriv (Knot.unknot 0) t = !₂[-sin t, cos t, 0] :=
  (Knot.hasDerivAt_unknotCurve t).deriv

/-! ### Seifert fields -/

/-- Every knot has a Seifert field. -/
theorem exists_isSeifertNormal (K : SpaceKnot) : ∃ N, IsSeifertNormal K N :=
  KnotContact.exists_isSeifertNormal K

/-- Two Seifert fields of a knot differ by a periodic angle, so by a homotopy. -/
theorem exists_periodic_angle {K : SpaceKnot} {N N' : ℝ → Space} (hN : IsSeifertNormal K N)
    (hN' : IsSeifertNormal K N') :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Function.Periodic φ (2 * π) ∧
      ∀ s θ, torusPoint K N' s θ = torusPoint K N s (θ + φ s) := by
  obtain ⟨φ, hφ, hp, h⟩ := hN.exists_periodic_angle hN'
  exact ⟨φ, hφ.continuous, hp, h⟩

/-- The vertical field is the Seifert framing of the round circle. -/
theorem isSeifertNormal_vertical :
    IsSeifertNormal Knot.unknot fun _ => (!₂[0, 0, 1] : Space) where
  contDiff := contDiff_const
  periodic _ := rfl
  norm_eq_one _ := norm_vec_eq_one (by ring)
  inner_deriv s := by rw [deriv_circle, inner_vec]; ring
  lk_eq_zero := by
    refine ⟨1, one_pos, fun ε hε => ?_⟩
    have h2 : ContDiff ℝ 2 (Knot.unknot 0) := (Knot.unknot.contDiff 0).of_le (by norm_cast)
    refine Knot.LkSanity.lk_eq_zero_of_inner_lt h2 (Knot.unknot.periodic 0)
      (h2.add contDiff_const) (fun t => by simp [Knot.unknot.periodic 0 t]) !₂[0, 0, 1] (ε / 2)
      (fun s => ?_) fun t => ?_
    · rw [circle_apply, inner_vec]
      linarith [hε.1]
    · rw [inner_add_right, real_inner_smul_right, circle_apply, inner_vec, inner_vec]
      linarith [hε.1]

/-- The radial field is one too. -/
theorem isSeifertNormal_radial : IsSeifertNormal Knot.unknot (Knot.unknot 0) where
  contDiff := Knot.unknot.contDiff 0
  periodic := Knot.unknot.periodic 0
  norm_eq_one s := by
    rw [circle_apply]
    exact norm_vec_eq_one (by linear_combination sin_sq_add_cos_sq s)
  inner_deriv s := by rw [deriv_circle, circle_apply, inner_vec]; ring
  lk_eq_zero := by
    refine ⟨1, one_pos, fun ε hε => ?_⟩
    have h2 : ContDiff ℝ 2 (Knot.unknot 0) := (Knot.unknot.contDiff 0).of_le (by norm_cast)
    refine Knot.LkSanity.lk_eq_zero_of_shrinks (h2.add (h2.const_smul ε))
      (fun t => by simp [Knot.unknot.periodic 0 t]) (H := fun u s => (1 - u) • Knot.unknot 0 s) ?_
      (fun u s => by simp [Knot.unknot.periodic 0 s]) (by funext s; simp) (fun s => by simp)
      fun u hu s t h => ?_
    · exact (contDiff_const.sub contDiff_fst).smul (h2.comp contDiff_snd)
    · have hn : ∀ r, ‖Knot.unknot 0 r‖ = 1 := fun r => by
        rw [circle_apply]
        exact norm_vec_eq_one (by linear_combination sin_sq_add_cos_sq r)
      have h' := congrArg (‖·‖) h
      rw [show Knot.unknot 0 t + ε • Knot.unknot 0 t = (1 + ε) • Knot.unknot 0 t from
        by rw [add_smul, one_smul]] at h'
      simp only [norm_smul, hn, mul_one,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith [hε.1]),
        Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - u by linarith [hu.2])] at h'
      linarith [hε.1, hu.1]

/-- The tangent field is not a Seifert framing. -/
theorem not_isSeifertNormal_tangent :
    ¬ IsSeifertNormal Knot.unknot (deriv (Knot.unknot 0)) := fun h => by
  have := h.inner_deriv 0
  rw [deriv_circle, inner_vec] at this
  simp at this

/-- A vertical field of length two is not. -/
theorem not_isSeifertNormal_double :
    ¬ IsSeifertNormal Knot.unknot fun _ => (!₂[0, 0, 2] : Space) := fun h => by
  have := h.norm_eq_one 0
  rw [norm_eq_sqrt_real_inner, inner_vec, Real.sqrt_eq_one] at this
  norm_num at this

/-- A field turning once about the circle is not. -/
theorem not_isSeifertNormal_twisted : ¬ IsSeifertNormal Knot.unknot
    fun t => (!₂[cos t * cos t, cos t * sin t, sin t] : Space) := fun h => by
  obtain ⟨ε₀, hε₀, hl⟩ := h.lk_eq_zero
  set ε := min (ε₀ / 2) (1 / 2)
  have hε : ε ∈ Set.Ioo 0 ε₀ :=
    ⟨lt_min (by linarith) (by norm_num), (min_le_left _ _).trans_lt (by linarith)⟩
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hpush : (fun t => Knot.unknot 0 t + ε • (!₂[cos t * cos t, cos t * sin t, sin t] : Space)) =
      fun t => !₂[(1 + ε * cos t) * cos t, (1 + ε * cos t) * sin t, ε * sin t] := by
    funext t
    ext i
    fin_cases i <;> simp [circle_apply] <;> ring
  have h0 := hl ε hε
  rw [hpush] at h0
  have hd : ∀ t, HasDerivAt
      (fun t => (!₂[(1 + ε * cos t) * cos t, (1 + ε * cos t) * sin t, ε * sin t] : Space))
      !₂[(ε * -sin t) * cos t + (1 + ε * cos t) * -sin t,
        (ε * -sin t) * sin t + (1 + ε * cos t) * cos t, ε * cos t] t := fun t =>
    hasDerivAt_vec ((((hasDerivAt_cos t).const_mul ε).const_add 1).mul (hasDerivAt_cos t))
      ((((hasDerivAt_cos t).const_mul ε).const_add 1).mul (hasDerivAt_sin t))
      ((hasDerivAt_sin t).const_mul ε)
  have hH : ∀ s u : ℝ, HasDerivAt (fun v => (1 - ε - v) • Knot.unknot 0 s)
      ((-1 : ℝ) • Knot.unknot 0 s) u := fun s u =>
    ((hasDerivAt_id u).const_sub (1 - ε)).smul_const _
  have hH' : ∀ s u : ℝ, HasDerivAt (fun r => (1 - ε - u) • Knot.unknot 0 r)
      ((1 - ε - u) • deriv (Knot.unknot 0) s) s := fun s u =>
    (((Knot.unknot.contDiff 0).differentiable (by simp) s).hasDerivAt).fun_const_smul _
  have key := Knot.LkSanity.lk_eq_sum_sign_of_disc
    (A := Knot.unknot 0)
    (B := fun t => (!₂[(1 + ε * cos t) * cos t, (1 + ε * cos t) * sin t, ε * sin t] : Space))
    (by rw [contDiff_euclidean]; intro i; fin_cases i <;> simp <;> fun_prop)
    (fun t => by simp)
    (H := fun u s => (1 - ε - u) • Knot.unknot 0 s) (a := -ε) (b := 1 - ε) (x₀ := 0) (y₀ := 0)
    (by linarith [hε.1]) (by linarith)
    ((contDiff_const.sub contDiff_fst).smul
      (((Knot.unknot.contDiff 0).of_le (by norm_cast)).comp contDiff_snd))
    (fun u s => by simp [Knot.unknot.periodic 0 s]) (by funext s; simp) (fun s => by simp)
    {(π, π)}
    (fun p hp => by
      rw [Finset.mem_singleton] at hp
      subst hp
      constructor <;> constructor <;> linarith [pi_pos])
    (fun p hp => by
      rw [Finset.mem_singleton] at hp
      subst hp
      ext i
      fin_cases i <;> simp [circle_apply]
      ring)
    (fun u hu s t e => by
      have a := congrArg (fun v : Space => v 0) e
      have b := congrArg (fun v : Space => v 1) e
      have c := congrArg (fun v : Space => v 2) e
      simp [circle_apply] at a b c
      have ht : sin t = 0 := c.resolve_left hε.1.ne'
      have hr : 0 ≤ 1 - ε - u ∧ 1 - ε - u ≤ 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [ht, mul_zero] at b
      have es := sin_sq_add_cos_sq s
      have et := sin_sq_add_cos_sq t
      rw [ht] at et
      have hc2 : cos t = 1 ∨ cos t = -1 := sq_eq_one_iff.1 (by linarith)
      have hsq : (1 - ε - u) ^ 2 = ((1 + ε * cos t) * cos t) ^ 2 := by
        rw [← a]
        linear_combination ((1 - ε - u) * sin s) * b - (1 - ε - u) ^ 2 * es
      have habs := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
      rcases hc2 with hc | hc <;> rw [hc] at a habs
      · rw [abs_of_nonneg hr.1, abs_of_pos (by linarith [hε.1])] at habs
        linarith [hε.1, hr.2]
      · rw [abs_of_nonneg hr.1, abs_of_neg (by linarith [hε.1])] at habs
        have hu0 : u = 0 := by linarith
        refine ⟨hu0, (π, π), Finset.mem_singleton_self _, ?_, ?_⟩
        · have hcs : cos s = -1 := by
            rw [hu0] at a
            have : (1 - ε) * (cos s + 1) = 0 := by linarith
            linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
          obtain ⟨k, hk⟩ := cos_eq_neg_one_iff.1 hcs
          exact ⟨k, hk.symm⟩
        · obtain ⟨k, hk⟩ := cos_eq_neg_one_iff.1 hc
          exact ⟨k, hk.symm⟩)
    (fun p hp => by
      rw [Finset.mem_singleton] at hp
      subst hp
      rw [(hH π 0).deriv, (hH' π 0).deriv, (hd π).deriv]
      simp [deriv_circle, circle_apply, Matrix.det_fin_three]
      exact ⟨by linarith, hε.1.ne'⟩)
  rw [h0, Finset.sum_singleton, (hH π 0).deriv, (hH' π 0).deriv, (hd π).deriv] at key
  simp [deriv_circle, circle_apply, Matrix.det_fin_three] at key
  simp [Real.sign] at key
  rw [if_pos (mul_pos (show (0 : ℝ) < 1 - ε by linarith) hε.1)] at key
  norm_num at key

/-! ### Coordinates on the lift -/

/-- The coordinates give points of the lift. -/
theorem torusPoint_mem {K : SpaceKnot} {N : ℝ → Space} (h : IsSeifertNormal K N) (s θ : ℝ) :
    torusPoint K N s θ ∈ unitConormal K :=
  KnotContact.torusPoint_mem h s θ

/-- Over the round circle with the vertical field every point of the lift has coordinates. -/
theorem exists_torusPoint_eq {x : Phase} (hx : x ∈ unitConormal Knot.unknot) :
    ∃ s θ, torusPoint Knot.unknot (fun _ => !₂[0, 0, 1]) s θ = x := by
  obtain ⟨s, hs, hn, hp⟩ := hx
  refine ⟨s, Complex.arg (⟨x.2 2, cos s * x.2 0 + sin s * x.2 1⟩ : ℂ), ?_⟩
  have ht : -sin s * x.2 0 + cos s * x.2 1 = 0 := by
    rw [deriv_circle] at hp
    simp [PiLp.inner_apply, Fin.sum_univ_three] at hp
    linarith
  have hsq : x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using this
  set z : ℂ := ⟨x.2 2, cos s * x.2 0 + sin s * x.2 1⟩ with hz
  have es := sin_sq_add_cos_sq s
  have hnz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hz, Real.sqrt_eq_one]
    linear_combination hsq + (x.2 0 ^ 2 + x.2 1 ^ 2) * es +
      (-(-sin s * x.2 0 + cos s * x.2 1)) * ht
  have hz0 : z ≠ 0 := fun e => by simp [e] at hnz
  have hc : cos (Complex.arg z) = x.2 2 := by rw [Complex.cos_arg hz0, hnz, div_one]
  have hsn : sin (Complex.arg z) = cos s * x.2 0 + sin s * x.2 1 := by
    rw [Complex.sin_arg, hnz, div_one]
  refine Prod.ext hs ?_
  ext i
  fin_cases i <;>
    simp [torusPoint, unitTangent, deriv_circle, cross, crossProduct,
      norm_vec_eq_one (show -sin s * -sin s + cos s * cos s + 0 * 0 = 1 by linear_combination es),
      hc, hsn]
  · linear_combination (sin s) * ht + x.2 0 * es
  · linear_combination -(cos s) * ht + x.2 1 * es

/-- With the radial field the meridian links the circle once. -/
theorem lk_meridian : Knot.lk (Knot.unknot 0)
    (fun θ => (torusPoint Knot.unknot (Knot.unknot 0) 0 θ).1 +
      (torusPoint Knot.unknot (Knot.unknot 0) 0 θ).2) = 1 := by
  rw [← Knot.LkSanity.lk_hopf_reversed]
  congr 1
  funext θ
  ext i
  fin_cases i <;>
    simp [torusPoint, unitTangent, deriv_circle, circle_apply, cross, crossProduct,
      norm_vec_eq_one (show (0 : ℝ) * 0 + 1 * 1 + 0 * 0 = 1 by norm_num)]

/-- Values of the coordinates over the round circle. -/
theorem torusPoint_circle :
    torusPoint Knot.unknot (fun _ => !₂[0, 0, 1]) 0 0 = (!₂[1, 0, 0], !₂[0, 0, 1]) ∧
      torusPoint Knot.unknot (fun _ => !₂[0, 0, 1]) 0 (π / 2) = (!₂[1, 0, 0], !₂[1, 0, 0]) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [torusPoint, circle_apply, unitTangent, deriv_circle, cross, crossProduct,
      norm_vec_eq_one (show (0 : ℝ) * 0 + 1 * 1 + 0 * 0 = 1 by norm_num)]

/-! ### Endpoint paths -/

/-- Every chord has endpoint paths to every base point. -/
theorem nonempty_cappingPath {K : SpaceKnot} (b : unitConormal K) (c : ReebChord K) :
    Nonempty (CappingPath b c) := by
  obtain ⟨N, hN⟩ := KnotContact.exists_isSeifertNormal K
  obtain ⟨v, hv⟩ := exists_coord hN b
  obtain ⟨s, hs⟩ := exists_coord hN ⟨c.start, c.start_mem⟩
  obtain ⟨f, hf⟩ := exists_coord hN ⟨c.finish, c.finish_mem⟩
  exact ⟨⟨(exists_path_changesBy hN hs hv).choose, (exists_path_changesBy hN hf hv).choose⟩⟩

/-- They leave the two ends of the chord and arrive at the base point. -/
theorem cappingPath_ends {K : SpaceKnot} {b : unitConormal K} {c : ReebChord K}
    (γ : CappingPath b c) : (γ.start 0 : Phase) = c.start ∧ (γ.finish 0 : Phase) = c.finish ∧
      γ.start 1 = b ∧ γ.finish 1 = b := by
  simp

/-- The coordinates on the lift change by one amount along an endpoint path. -/
theorem existsUnique_changesBy {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)
    {b : unitConormal K} {c : ReebChord K} (γ : CappingPath b c) :
    (∃! v, ChangesBy N γ.start v) ∧ ∃! v, ChangesBy N γ.finish v := by
  obtain ⟨v, hv⟩ := exists_changesBy hN γ.start
  obtain ⟨w, hw⟩ := exists_changesBy hN γ.finish
  exact ⟨⟨v, hv, fun _ h => h.eq hN hv⟩, w, hw, fun _ h => h.eq hN hw⟩

/-- The choices of the endpoint paths of a chord differ by whole turns along the knot and about it,
and any turns occur. -/
theorem exists_cappingPath_iff {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)
    {b : unitConormal K} {c : ReebChord K} (γ : CappingPath b c) {v w v' w' : Fin 2 → ℝ}
    (hv : ChangesBy N γ.start v) (hw : ChangesBy N γ.finish w) :
    (∃ γ' : CappingPath b c, ChangesBy N γ'.start v' ∧ ChangesBy N γ'.finish w') ↔
      ∀ l, (∃ m : ℤ, v' l - v l = m * (2 * π)) ∧ ∃ m : ℤ, w' l - w l = m * (2 * π) := by
  have key {x y : unitConormal K} {γ : Path x y} {v v' : Fin 2 → ℝ} (hv : ChangesBy N γ v) :
      (∃ γ' : Path x y, ChangesBy N γ' v') ↔ ∀ l, ∃ m : ℤ, v' l - v l = m * (2 * π) := by
    obtain ⟨a, ha⟩ := exists_coord hN x
    have h1 := (hv.torusPoint_eq_iff hN).1 ha
    have h2 := (ConeDisc.isAngleMap_torusPoint hN).eq_iff (v := a + v) (w := a + v')
    rw [add_sub_add_left_eq_sub, ConeDisc.mem_turnPairs] at h2
    refine ⟨fun ⟨γ', h⟩ => h2.1 (h1.trans ((h.torusPoint_eq_iff hN).1 ha).symm), fun h => ?_⟩
    obtain ⟨γ', h'⟩ := exists_path_changesBy hN ha ((h2.2 h).symm.trans h1)
    exact ⟨γ', by simpa using h'⟩
  rw [forall_and, ← key hv, ← key hw]
  exact ⟨fun ⟨γ', h⟩ => ⟨⟨_, h.1⟩, _, h.2⟩, fun ⟨⟨s, hs⟩, f, hf⟩ => ⟨⟨s, f⟩, hs, hf⟩⟩

/-- The endpoint paths of a chord of the round circle turn by a right angle about the circle, in
opposite senses, and the second goes half way further along the circle. -/
theorem exists_cappingPath_unknot {b : unitConormal Knot.unknot}
    (hb : (b : Phase) = (!₂[1, 0, 0], !₂[0, 0, 1])) (c : ReebChord Knot.unknot) :
    ∃ (γ : CappingPath b c) (a : ℝ), ChangesBy (fun _ => !₂[0, 0, 1]) γ.start ![a, π / 2] ∧
      ChangesBy (fun _ => !₂[0, 0, 1]) γ.finish ![a - π, -(π / 2)] := by
  obtain ⟨a, ha, hl⟩ := UnknotTurn.exists_diameter c
  have hT : ∀ s, unitTangent Knot.unknot s = !₂[-sin s, cos s, 0] := fun s => by
    rw [unitTangent, deriv_circle, norm_vec_eq_one (by linear_combination sin_sq_add_cos_sq s),
      inv_one, one_smul]
  have h0 : torusPoint Knot.unknot (fun _ => !₂[0, 0, 1]) ((0 : Fin 2 → ℝ) 0) ((0 : Fin 2 → ℝ) 1) =
      b := torusPoint_circle.1.trans hb.symm
  have h1 : torusPoint Knot.unknot (fun _ => !₂[0, 0, 1]) (![a, -(π / 2)] 0) (![a, -(π / 2)] 1) =
      c.start := by
    rw [ha]
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp [torusPoint, hT, cross, crossProduct]
  have h2 : torusPoint Knot.unknot (fun _ => !₂[0, 0, 1]) (![a + π, π / 2] 0) (![a + π, π / 2] 1) =
      c.finish := by
    rw [ReebChord.finish, ha, hl]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [torusPoint, circle_apply, hT, cross, crossProduct, reebFlow] <;> ring
  obtain ⟨s, hs⟩ := exists_path_changesBy (x := ⟨c.start, c.start_mem⟩) isSeifertNormal_vertical
    h1 h0
  obtain ⟨f, hf⟩ := exists_path_changesBy (x := ⟨c.finish, c.finish_mem⟩) isSeifertNormal_vertical
    h2 h0
  refine ⟨⟨s, f⟩, -a, ?_, ?_⟩
  · convert hs using 1
    ext l
    fin_cases l <;> simp
  · convert hf using 1
    ext l
    fin_cases l <;> simp
    ring

/-- The endpoint path from the beginning of a diameter does not stay there. -/
theorem not_changesBy_zero {b : unitConormal Knot.unknot}
    (hb : (b : Phase) = (!₂[1, 0, 0], !₂[0, 0, 1])) (γ : CappingPath b unknotDiameter) :
    ¬ ChangesBy (fun _ => !₂[0, 0, 1]) γ.start 0 := fun ⟨a, ha, h⟩ => by
  have h1 := (ha 1).symm.trans (sub_eq_zero.1 h ▸ ha 0)
  rw [γ.start.source, γ.start.target, hb] at h1
  simpa [unknotDiameter] using congrArg (fun x : Phase => x.2 2) h1

/-! ### Classes of the boundary arcs -/

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {b : unitConormal K}

/-- A loop once along the knot has the class `λ`, and half of it none. -/
theorem isTurnCount_examples :
    IsTurnCount (fun _ : Fin 1 => 0) (fun _ => ![2 * π, 0]) (fun _ => ![1, 0]) ∧
      ¬ ∃ A, IsTurnCount (fun _ : Fin 1 => 0) (fun _ => ![π, 0]) A := by
  refine ⟨fun j l => by fin_cases l <;> simp, fun ⟨A, h⟩ => ?_⟩
  have h1 : π * (2 * A 0 0 - 1) = 0 := by
    have := h 0 0
    simp at this
    linarith
  have h2 : (2 * A 0 0 - 1 : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_left pi_ne_zero
  have h3 : 2 * A 0 0 - 1 = 0 := by exact_mod_cast h2
  omega

/-- The boundary arcs of a disc represent one tuple of classes. -/
theorem existsUnique_hasArcClasses (hN : IsSeifertNormal K N) (path : ∀ c, CappingPath b c)
    (D : ConeDisc K J) : ∃! A, D.HasArcClasses hN path A :=
  D.existsUnique_hasArcClasses hN path

/-- The Seifert field does not matter. -/
theorem hasArcClasses_iff_of_isSeifertNormal {N' : ℝ → Space} (hN : IsSeifertNormal K N)
    (hN' : IsSeifertNormal K N') (path : ∀ c, CappingPath b c) (D : ConeDisc K J)
    (A : Fin (D.arity + 1) → Fin 2 → ℤ) :
    D.HasArcClasses hN path A ↔ D.HasArcClasses hN' path A :=
  ⟨fun h => h.of_isSeifertNormal hN', fun h => h.of_isSeifertNormal hN⟩

/-- The one boundary arc of a disc over a diameter of the round circle, for endpoint paths that end
half a turn apart in both coordinates, has the class `0`, `-λ`, `-μ` or `-λ - μ`. -/
theorem hasArcClasses_unknotDisc_iff {δ σ : ℝ} (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hN : IsSeifertNormal Knot.unknot fun _ => !₂[0, 0, 1]) {b : unitConormal Knot.unknot}
    (path : ∀ c, CappingPath b c) {v : Fin 2 → ℝ}
    (hs : ChangesBy (fun _ => !₂[0, 0, 1]) (path unknotDiameter).start v)
    (hf : ChangesBy (fun _ => !₂[0, 0, 1]) (path unknotDiameter).finish (v - ![π, π])) {m n : ℤ}
    (hm : δ = 1 - 2 * m) (hn : σ = 1 - 2 * n) {A : Fin 1 → Fin 2 → ℤ} :
    (unknotDisc hδ hσ).HasArcClasses hN path A ↔ A = fun _ => -![m, n] := by
  have key : (unknotDisc hδ hσ).HasArcClasses hN path fun _ => -![m, n] := by
    have hT : ∀ s, unitTangent Knot.unknot s = !₂[-sin s, cos s, 0] := fun s => by
      rw [unitTangent, deriv_circle, norm_vec_eq_one (by linear_combination sin_sq_add_cos_sq s),
        inv_one, one_smul]
    choose s hs' using fun c => exists_changesBy hN (path c).start
    choose f hf' using fun c => exists_changesBy hN (path c).finish
    refine ⟨discLift δ σ, _, _, Fin.elim0, Fin.elim0, s, f, fun x _ =>
      ⟨(continuous_discLift δ σ).continuousAt, ?_⟩, (tendsto_discLift δ σ).1,
      (tendsto_discLift δ σ).2, fun i => i.elim0, fun c => ⟨hs' c, hf' c⟩, fun j l => ?_⟩
    · refine Eq.trans ?_ (discMap_ofReal hδ hσ x).symm
      refine Prod.ext rfl ?_
      ext i
      fin_cases i <;> simp [torusPoint, hT, cross, crossProduct, discLift]
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      show (![δ * π, π / 2] + f unknotDiameter) l - (![0, (1 / 2 - σ) * π] + s unknotDiameter) l =
        2 * π * ((-![m, n]) l : ℤ)
      rw [(hs' _).eq hN hs, (hf' _).eq hN hf]
      fin_cases l
      · simp [hm, Matrix.vecHead]
        ring
      · simp [hn, Matrix.vecHead, Matrix.vecTail]
        ring
  exact ⟨fun h => ((unknotDisc hδ hσ).existsUnique_hasArcClasses hN path).unique h key,
    fun h => h ▸ key⟩

/-- Both boundary arcs of the cylinder over a chord stay at an end of the chord, so that with the
endpoint paths they close up to null homologous loops. -/
theorem hasArcClasses_trivialCylinder (hN : IsSeifertNormal K N) (path : ∀ c, CappingPath b c)
    (D : ConeDisc K J) (c : ReebChord K) (ha : D.arity = 1) (hp : D.positive = c)
    (hn : ∀ i, D.negative i = c ∧ D.puncture i = 0)
    (hu : ∀ z ∈ puncturedHalf D.puncture, D.toFun z = stripMap c 0 z) :
    D.HasArcClasses hN path 0 := by
  classical
  obtain ⟨p, hp'⟩ := exists_coord hN ⟨c.start, c.start_mem⟩
  obtain ⟨q, hq'⟩ := exists_coord hN ⟨c.finish, c.finish_mem⟩
  choose s hs using fun c => exists_changesBy hN (path c).start
  choose f hf using fun c => exists_changesBy hN (path c).finish
  have hfin : Fin D.arity := ⟨0, by omega⟩
  have hdir : ∀ z, direction (stripMap c 0 z) = c.start.2 := fun z => by
    obtain ⟨s, -, h1, -⟩ := c.start_mem
    simp [direction, stripMap, stripLine, norm_smul, h1, smul_smul]
  refine ⟨fun s => if 0 < s then p else q, p, q, fun _ => q, fun _ => p, s, f, ?_, ?_, ?_, ?_,
    fun c => ⟨hs c, hf c⟩, ?_⟩
  · intro s hs
    have h0 : s ≠ 0 := by simpa [(hn hfin).2] using hs hfin
    have hmem : (s : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i e => hs i (by exact_mod_cast e)⟩
    rcases lt_or_gt_of_ne h0 with h | h
    · refine ⟨ContinuousAt.congr (f := fun _ => q) continuousAt_const ?_, ?_⟩
      · filter_upwards [eventually_lt_nhds h] with v hv using (if_neg hv.le.not_gt).symm
      · simp only [if_neg h.le.not_gt, hq', hu _ hmem]
        exact Prod.ext (stripMap_fst_neg c 0 h).symm (hdir _).symm
    · refine ⟨ContinuousAt.congr (f := fun _ => p) continuousAt_const ?_, ?_⟩
      · filter_upwards [eventually_gt_nhds h] with v hv using (if_pos hv).symm
      · simp only [if_pos h, hp', hu _ hmem]
        exact Prod.ext (stripMap_fst_pos c 0 h).symm (hdir _).symm
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop 0] with v hv using (if_pos hv).symm)
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_lt_atBot 0] with v hv using (if_neg hv.le.not_gt).symm)
  · intro i
    rw [(hn i).2]
    exact ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv =>
        (if_neg (le_of_lt hv).not_gt).symm),
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv => (if_pos hv).symm)⟩
  · have e {n : ℕ} (hn : n = 1) (x y : Fin 2 → ℝ) : (Fin.cons x fun _ : Fin n => y :
        Fin (n + 1) → Fin 2 → ℝ) = Fin.snoc (fun _ => x) y := by
      subst hn
      ext j
      fin_cases j <;> rfl
    simp only [(hn _).1, hp, e ha]
    exact fun j l => by simp

/-- The halves of the chord between three collinear points make up the chord. -/
theorem ends_halfChords : nearChord.start = wholeChord.start ∧
    nearChord.finish = farChord.start ∧ farChord.finish = wholeChord.finish := by
  refine ⟨rfl, Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩ <;> ext i <;> fin_cases i <;>
    norm_num [ReebChord.finish, nearChord, farChord, wholeChord, reebFlow]

/-- The arcs of the disc over the chord between three collinear points, with negative punctures at
its halves, stay in place: the first at the beginning of the chord, the second in the middle and the
third at the end.  Each has the class of the loop made of the endpoint paths from its two ends. -/
theorem hasArcClasses_collinearDisc_iff (hJ : IsCylindrical J)
    (hN : IsSeifertNormal collinearKnot N) {b : unitConormal collinearKnot}
    (path : ∀ c, CappingPath b c)
    {s f : ReebChord collinearKnot → Fin 2 → ℝ} (hs : ∀ c, ChangesBy N (path c).start (s c))
    (hf : ∀ c, ChangesBy N (path c).finish (f c)) {A : Fin 3 → Fin 2 → ℤ} :
    (collinearDisc hJ).HasArcClasses hN path A ↔ ∀ l,
      s nearChord l - s wholeChord l = 2 * π * A 0 l ∧
      s farChord l - f nearChord l = 2 * π * A 1 l ∧
      f wholeChord l - f farChord l = 2 * π * A 2 l := by
  obtain ⟨-, e1, e2⟩ := ends_halfChords
  obtain ⟨p, hp⟩ := exists_coord hN ⟨wholeChord.start, wholeChord.start_mem⟩
  obtain ⟨q, hq⟩ := exists_coord hN ⟨farChord.start, farChord.start_mem⟩
  obtain ⟨r, hr⟩ := exists_coord hN ⟨wholeChord.finish, wholeChord.finish_mem⟩
  have key {A : Fin 3 → Fin 2 → ℤ} (h : ∀ l, s nearChord l - s wholeChord l = 2 * π * A 0 l ∧
      s farChord l - f nearChord l = 2 * π * A 1 l ∧
      f wholeChord l - f farChord l = 2 * π * A 2 l) :
      (collinearDisc hJ).HasArcClasses hN path A := by
    have hx {t : ℝ} (ht : ∀ i, t ≠ (![0, 1] : Fin 2 → ℝ) i) :
        (((collinearDisc hJ).toFun t).1, direction ((collinearDisc hJ).toFun t)) =
          reebFlow (if 1 < t then 0 else if 0 < t then 2 else 4) wholeChord.start := by
      have h1 := chainLog_im (d := ![farChord, nearChord]) (T := 0) ht
      have h2 : ‖wholeChord.start.2‖ = 1 := norm_vec_eq_one (by ring)
      refine Prod.ext ?_ ?_
      · show wholeChord.start.1 + (_ / π) • wholeChord.start.2 = _
        rw [h1, Finset.sum_filter, Fin.sum_univ_two]
        have h3 : t ≠ 0 := ht 0
        have h4 : t ≠ 1 := ht 1
        congr 2
        show (if t < 0 then (2 : ℝ) else 0) + (if t < 1 then 2 else 0) = _
        rcases lt_or_gt_of_ne h4 with h | h
        · rcases lt_or_gt_of_ne h3 with h' | h'
          · norm_num [h, h', h.not_gt, h'.not_gt]
          · simp [h, h', h.not_gt, h'.not_gt]
        · simp [h, h.not_gt, (one_pos.trans h).not_gt]
      · show direction (chordPlane wholeChord.start _) = _
        simp [direction, chordPlane, norm_smul, h2, smul_smul, reebFlow]
    let g (t : ℝ) : Fin 2 → ℝ := if 1 < t then p else if 0 < t then q else r
    have hl {t : ℝ} (h : t < 0) : g t = r := (if_neg (by linarith)).trans (if_neg h.not_gt)
    have hm {t : ℝ} (h : t ∈ Set.Ioo 0 1) : g t = q := (if_neg h.2.not_gt).trans (if_pos h.1)
    have hr' {t : ℝ} (h : 1 < t) : g t = p := if_pos h
    have hc {F : Filter ℝ} {g : ℝ → Fin 2 → ℝ} {x : Fin 2 → ℝ} (h : ∀ᶠ t in F, g t = x) :
        Filter.Tendsto g F (𝓝 x) := tendsto_const_nhds.congr' (h.mono fun _ h => h.symm)
    refine ⟨g, p, r, ![r, q], ![q, p], s, f, fun t ht => ?_,
      hc ((Filter.eventually_gt_atTop 1).mono fun t => hr'),
      hc ((Filter.eventually_lt_atBot 0).mono fun t => hl), fun i => ?_, fun c => ⟨hs c, hf c⟩,
      fun j l => ?_⟩
    · rw [hx ht]
      have h0 : t ≠ 0 := ht (0 : Fin 2)
      have h1 : t ≠ 1 := ht (1 : Fin 2)
      rcases lt_or_gt_of_ne h0 with h | h
      · refine ⟨continuousAt_const.congr ((eventually_lt_nhds h).mono fun _ h => (hl h).symm), ?_⟩
        rw [hl h, if_neg (by linarith), if_neg h.not_gt]
        exact hr
      rcases lt_or_gt_of_ne h1 with h' | h'
      · refine ⟨continuousAt_const.congr (Filter.mem_of_superset (Ioo_mem_nhds h h') fun _ h =>
          (hm h).symm), ?_⟩
        rw [hm ⟨h, h'⟩, if_neg h'.not_gt, if_pos h]
        exact hq.trans e1.symm
      · refine ⟨continuousAt_const.congr ((eventually_gt_nhds h').mono fun _ h => (hr' h).symm), ?_⟩
        rw [hr' h', if_pos h']
        exact hp.trans (by simp [reebFlow])
    · fin_cases i
      · exact ⟨hc (eventually_nhdsWithin_of_forall fun t => hl),
          hc (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t => hm)⟩
      · exact ⟨hc (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) fun t => hm),
          hc (eventually_nhdsWithin_of_forall fun t => hr')⟩
    · fin_cases j
      · show p l + s nearChord l - (p l + s wholeChord l) = 2 * π * (A 0 l : ℝ)
        linarith [(h l).1]
      · show q l + s farChord l - (q l + f nearChord l) = 2 * π * (A 1 l : ℝ)
        linarith [(h l).2.1]
      · show r l + f wholeChord l - (r l + f farChord l) = 2 * π * (A 2 l : ℝ)
        linarith [(h l).2.2]
  refine ⟨fun h => ?_, key⟩
  have turn {x x' : unitConormal collinearKnot} {γ : Path x b} {γ' : Path x' b} {v v' : Fin 2 → ℝ}
      (hv : ChangesBy N γ v) (hv' : ChangesBy N γ' v') (e : x = x') :
      ∀ l, ∃ m : ℤ, v l - v' l = m * (2 * π) := by
    subst e
    obtain ⟨a, ha⟩ := exists_coord hN x
    have := (exists_int_torusPoint hN (a := a + v) (b := a + v')
      (((hv.torusPoint_eq_iff hN).1 ha).trans ((hv'.torusPoint_eq_iff hN).1 ha).symm)).2
    simpa using this
  choose m₀ h₀ using turn (hs nearChord) (hs wholeChord) rfl
  choose m₁ h₁ using turn (hs farChord) (hf nearChord) (Subtype.ext e1.symm)
  choose m₂ h₂ using turn (hf wholeChord) (hf farChord) (Subtype.ext e2.symm)
  have h' (l) : s nearChord l - s wholeChord l = 2 * π * (![m₀, m₁, m₂] 0 l : ℤ) ∧
      s farChord l - f nearChord l = 2 * π * (![m₀, m₁, m₂] 1 l : ℤ) ∧
      f wholeChord l - f farChord l = 2 * π * (![m₀, m₁, m₂] 2 l : ℤ) :=
    ⟨(h₀ l).trans (mul_comm _ _), (h₁ l).trans (mul_comm _ _), (h₂ l).trans (mul_comm _ _)⟩
  rwa [((collinearDisc hJ).existsUnique_hasArcClasses hN path).unique h (key h')]

/-- Other endpoint paths change the class of each arc by what its two ends gain. -/
theorem hasArcClasses_change_path (hN : IsSeifertNormal K N) {path path' : ∀ c, CappingPath b c}
    {s f : ReebChord K → Fin 2 → ℝ} (hs : ∀ c, ChangesBy N (path c).start (s c))
    (hf : ∀ c, ChangesBy N (path c).finish (f c)) (m n : ReebChord K → Fin 2 → ℤ)
    (hs' : ∀ c, ChangesBy N (path' c).start fun l => s c l + 2 * π * m c l)
    (hf' : ∀ c, ChangesBy N (path' c).finish fun l => f c l + 2 * π * n c l) (D : ConeDisc K J)
    {A : Fin (D.arity + 1) → Fin 2 → ℤ} (h : D.HasArcClasses hN path A) :
    D.HasArcClasses hN path' (A +
      Fin.snoc (α := fun _ => Fin 2 → ℤ) (fun i => m (D.negative i.rev)) (n D.positive) -
      Fin.cons (α := fun _ => Fin 2 → ℤ) (m D.positive) fun i => n (D.negative i.rev)) := by
  obtain ⟨g, top, bot, left, right, s₁, f₁, h1, h2, h3, h4, h5, h6⟩ := h
  obtain rfl : s₁ = s := funext fun c => (h5 c).1.eq hN (hs c)
  obtain rfl : f₁ = f := funext fun c => (h5 c).2.eq hN (hf c)
  refine ⟨g, top, bot, left, right, _, _, h1, h2, h3, h4, fun c => ⟨hs' c, hf' c⟩, fun j l => ?_⟩
  have hc : (Fin.cons (top + fun l => s₁ D.positive l + 2 * π * m D.positive l)
      (fun i => left i.rev + fun l => f₁ (D.negative i.rev) l + 2 * π * n (D.negative i.rev) l) :
        Fin (D.arity + 1) → Fin 2 → ℝ) j l =
      (Fin.cons (top + s₁ D.positive) (fun i => left i.rev + f₁ (D.negative i.rev)) :
        Fin (D.arity + 1) → Fin 2 → ℝ) j l + 2 * π * (Fin.cons (α := fun _ => Fin 2 → ℤ)
          (m D.positive) (fun i => n (D.negative i.rev)) j l : ℤ) := by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [add_assoc]
  have hl : (Fin.snoc
      (fun i => right i.rev + fun l => s₁ (D.negative i.rev) l + 2 * π * m (D.negative i.rev) l)
      (bot + fun l => f₁ D.positive l + 2 * π * n D.positive l) :
        Fin (D.arity + 1) → Fin 2 → ℝ) j l =
      (Fin.snoc (fun i => right i.rev + s₁ (D.negative i.rev)) (bot + f₁ D.positive) :
        Fin (D.arity + 1) → Fin 2 → ℝ) j l + 2 * π * (Fin.snoc (α := fun _ => Fin 2 → ℤ)
          (fun i => m (D.negative i.rev)) (n D.positive) j l : ℤ) := by
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [add_assoc]
  rw [hc, hl]
  push_cast [Pi.add_apply, Pi.sub_apply]
  linarith [h6 j l]

end KnotContact.DiscWeightSanity

namespace Supplements.DiscWeightSanity

open scoped RealInnerProductSpace ContDiff Topology Manifold
open Real KnotContact KnotContact.RigidDiscs
open KnotContact.DiscWeightSanity hiding exists_isSeifertNormal
open KnotContact.StructureModels (standard isCylindrical_standard)

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {b : unitConormal K}

/-! ### Dual fields -/

/-- The opposite directions of skew lines that fill three-space are dual to the fibre sphere over
the round circle. -/
theorem isDualField_neg_lineField : IsDualField Knot.unknot fun q => -lineField q := by
  refine ⟨contDiff_lineField.neg, fun q => neg_ne_zero.2 (lineField_ne_zero q), fun s => ?_,
    fun c τ _ => ?_, lineNormal, contDiff_lineNormal,
    fun q => ⟨fun h => ?_, by rw [inner_neg_right, inner_lineNormal, neg_zero]⟩, 1, one_pos,
    fun _ hε => lk_lineNormal hε.1 hε.2⟩
  · rw [inner_neg_left, lineField_circle, deriv_circle, inner_vec]
    nlinarith [sin_sq_add_cos_sq s]
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs, -⟩ := UnknotTurn.exists_diameter c
    have h := congrArg (fun x : Phase => x.2 2) ha
    simp [rays, lineField, reebFlow, hs] at h
  · simpa [lineNormal] using congrArg (fun v : Space => v 0) h

/-- The field stays dual if its first coordinate is bent such that a disc touches its rays. -/
theorem isDualField_touchingField : IsDualField Knot.unknot touchingField := by
  refine ⟨contDiff_touchingField, fun q h => ?_, fun s => ?_, fun c τ _ => ?_, touchingNormal,
    contDiff_touchingNormal, fun q => ⟨fun h => ?_, ?_⟩, exists_pos_forall_lk_touchingNormal⟩
  · simpa [touchingField] using congrArg (fun v : Space => v 2) h
  · rw [touchingField, inner_neg_left, lineField_circle, deriv_circle, inner_vec]
    have h : 0 < 1 + 4 * (-sin s - 1 / 2) ^ 2 := by positivity
    have key : bend (-sin s) * -sin s + cos s * cos s + 1 * 0 =
        (1 + 4 * (-sin s - 1 / 2) ^ 2 - 5 / 2 * (-sin s - 1 / 2) * -sin s) /
          (1 + 4 * (-sin s - 1 / 2) ^ 2) := by
      rw [bend]
      field_simp
      linear_combination 4 * (1 + (2 * sin s + 1) ^ 2) * sin_sq_add_cos_sq s
    exact neg_lt_zero.2 (key ▸ div_pos (by nlinarith [sq_nonneg (sin s + 1)]) h)
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs, -⟩ := UnknotTurn.exists_diameter c
    have h := congrArg (fun x : Phase => x.2 2) ha
    simp [rays, touchingField, reebFlow, hs] at h
  · simpa [touchingNormal] using congrArg (fun v : Space => v 0) h
  · rw [touchingField, touchingNormal, inner_neg_right, inner_vec]
    ring

/-- The rays of a dual field miss the cone over the lift, so that a disc meets them only inside. -/
theorem rays_notMem_conormalCone {K : SpaceKnot} {w : Space → Space} (hw : IsDualField K w)
    (b : ℝ × Space) : rays w b ∉ conormalCone K := by
  rintro ⟨-, s, hs, h⟩
  have h1 : K 0 s = b.2 := hs
  rw [show (rays w b).2 = exp b.1 • w b.2 from rfl, real_inner_smul_left, ← h1] at h
  exact (mul_neg_of_pos_of_neg (exp_pos _) (hw.2.2.1 s)).ne h

/-- A knot with nondegenerate chords has a dual field with rays transverse to the discs of a
countable family. -/
theorem exists_isDualField {K : SpaceKnot} (hK : HasNondegenerateChords K)
    {J : Phase → Phase →L[ℝ] Phase} {ι : Type} [Countable ι] (D : ι → ConeDisc K J) :
    ∃ w, IsDualField K w ∧ ∀ i,
      Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (D i).interior (rays w) :=
  KnotContact.exists_isDualField hK D

/-- Every field normal to a dual field pushes the knot off to curves that link it `-1` times. -/
theorem lk_eq_of_isDualField {K : SpaceKnot} {w v : Space → Space} (hw : IsDualField K w)
    (hv : ContDiff ℝ ∞ v) (hvw : ∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      Knot.lk (K 0) (fun s => K 0 s + ε • v (K 0 s)) = -1 := by
  obtain ⟨hw1, hw2, hw3, -, v', hv', hvw', ε₁, hε₁, h1⟩ := hw
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_lk_eq hw1.neg (fun q => neg_ne_zero.2 (hw2 q))
    (fun s => by simpa using hw3 s) hv (fun q => ⟨(hvw q).1, by simp [(hvw q).2]⟩) hv'
    fun q => ⟨(hvw' q).1, by simp [(hvw' q).2]⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
  rw [h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩]
  exact h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩

/-- The directions of the skew lines themselves, which run along the circle, are not dual. -/
theorem not_isDualField_lineField : ¬ IsDualField Knot.unknot lineField := fun h => by
  have h1 := isDualField_neg_lineField.2.2.1 0
  rw [inner_neg_left] at h1
  linarith [h.2.2.1 0]

/-- The mirror image of the field in the plane of the circle is not dual, as normal fields push the
circle off to curves that link it once in the other sense. -/
theorem not_isDualField_mirror :
    ¬ IsDualField Knot.unknot fun q => !₂[-lineField q 0, -lineField q 1, 1] := fun h => by
  obtain ⟨ε₀, hε₀, h1⟩ := lk_eq_of_isDualField h (v := fun q => !₂[1, 0, lineField q 0])
    (contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [contDiff_const, contDiff_const, contDiff_euclidean.1 contDiff_lineField 0])
    fun q => ⟨fun h => by simpa using congrArg (fun v : Space => v 0) h, by
      rw [inner_vec]
      ring⟩
  set ε := min (ε₀ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have h2 := h1 ε ⟨hε, (min_le_left _ _).trans_lt (by linarith)⟩
  have hK : ContDiff ℝ 1 (Knot.unknot 0) := (Knot.unknot.contDiff 0).of_le (by norm_cast)
  have hB : ContDiff ℝ 1 fun s => Knot.unknot 0 s + ε • lineNormal (Knot.unknot 0 s) :=
    hK.add (((contDiff_lineNormal.of_le (by norm_cast)).comp hK).const_smul ε)
  have h3 := Knot.LkSanity.lk_mirror hK hB (Knot.unknot.periodic 0)
    (fun s => by simp only [Knot.unknot.periodic 0 s]) fun s t h => ?_
  · rw [lk_lineNormal hε ((min_le_right _ _).trans_lt (by norm_num))] at h3
    have e1 : (fun s => !₂[Knot.unknot 0 s 0, Knot.unknot 0 s 1, -Knot.unknot 0 s 2]) =
        Knot.unknot 0 := by
      funext s
      ext i
      fin_cases i <;> simp [circle_apply]
    have e2 : (fun s => !₂[(Knot.unknot 0 s + ε • lineNormal (Knot.unknot 0 s)) 0,
        (Knot.unknot 0 s + ε • lineNormal (Knot.unknot 0 s)) 1,
        -(Knot.unknot 0 s + ε • lineNormal (Knot.unknot 0 s)) 2]) = fun s => Knot.unknot 0 s +
          ε • (!₂[1, 0, lineField (Knot.unknot 0 s) 0] : Space) := by
      funext s
      ext i
      fin_cases i <;> simp [circle_apply, lineNormal]
    rw [e1, e2, h2] at h3
    norm_num at h3
  · have h0 := congrArg (fun v : Space => v 0) h
    have h1 := congrArg (fun v : Space => v 1) h
    have h2 := congrArg (fun v : Space => v 2) h
    simp [circle_apply, lineNormal] at h0 h1 h2
    have h3 := h2.resolve_left hε.ne'
    rw [← circle_apply, lineField_circle] at h3
    replace h3 : sin t = 0 := neg_eq_zero.1 h3
    have h4 := sin_sq_add_cos_sq s
    have h5 := sin_sq_add_cos_sq t
    rw [h1, h0, h3] at h4
    rw [h3] at h5
    have h6 : ε * (2 * cos t + ε) = 0 := by linarith
    have h7 := (mul_eq_zero.1 h6).resolve_left hε.ne'
    nlinarith [min_le_right (ε₀ / 2) (1 / 2)]

/-- A field with a ray along a diameter is not dual. -/
theorem not_isDualField_bent {g : Space → ℝ} (hg : g 0 = 1) : ¬ IsDualField Knot.unknot fun q =>
    !₂[-lineField q 0 - g q, -lineField q 1, g q - 1] := fun h => by
  refine h.2.2.2.1 unknotDiameter 1 ⟨zero_le_one, one_le_two⟩ ⟨(0, 0), ?_⟩
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [rays, reebFlow, unknotDiameter, lineField, lineBase, hg]

/-- A field that vanishes at a point is not dual. -/
theorem not_isDualField_vanishing :
    ¬ IsDualField Knot.unknot fun q => ‖q - !₂[0, 0, 1]‖ ^ 2 • -lineField q := fun h =>
  h.2.1 !₂[0, 0, 1] (by simp)

/-- For the orientations of the disc and of `T*ℝ³` by `J` the intersection number is the same. -/
theorem intersectionNumber_neg_neg (f : ℝ × ℝ → Phase) (g : ℝ × Space → Phase) :
    Manifold.intersectionNumber
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (-(lineOrientation.prod lineOrientation)))
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (-(spaceOrientation.prod spaceOrientation))) f g =
    Manifold.intersectionNumber
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineOrientation.prod lineOrientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (spaceOrientation.prod spaceOrientation)) f g := by
  rw [← Manifold.Orientation.neg_ofModel, ← Manifold.Orientation.neg_ofModel,
    Manifold.intersectionNumber_neg_left, Manifold.intersectionNumber_neg_target, neg_neg]

/-- The fibre sphere at the origin, oriented by its outward normal and without its highest point,
has the intersection number `1` with the 4-cycle, for the orientation of `T*ℝ³` by `-J`. -/
theorem intersectionNumber_sphere :
    Manifold.intersectionNumber
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineOrientation.prod lineOrientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (-(spaceOrientation.prod spaceOrientation)))
      (fun a : ℝ × ℝ => ((0, (1 + a.1 ^ 2 + a.2 ^ 2)⁻¹ •
        !₂[2 * a.1, -(2 * a.2), a.1 ^ 2 + a.2 ^ 2 - 1]) : Phase)) (rays fun q => -lineField q) =
          1 := by
  rw [← Manifold.Orientation.neg_ofModel, Manifold.intersectionNumber_neg_target, neg_eq_iff_eq_neg]
  have h0 : lineField 0 = !₂[0, 0, 1] := by
    ext i
    fin_cases i <;> simp [lineField, lineBase]
  have hv {s : ℝ → ℝ × ℝ} {x y : ℝ} (hs : HasDerivAt s (x, y) 0) (h : s 0 = 0) :
      HasDerivAt (fun t => ((0, (1 + (s t).1 ^ 2 + (s t).2 ^ 2)⁻¹ •
        !₂[2 * (s t).1, -(2 * (s t).2), (s t).1 ^ 2 + (s t).2 ^ 2 - 1]) : Phase))
          (0, !₂[2 * x, -(2 * y), 0]) 0 := by
    have h1 := hasFDerivAt_fst.comp_hasDerivAt 0 hs
    have h2 := hasFDerivAt_snd.comp_hasDerivAt 0 hs
    have h3 := (((h1.pow 2).const_add 1).add (h2.pow 2)).inv (by simp [h])
    refine (hasDerivAt_const (0 : ℝ) (0 : Space)).prodMk ((h3.smul (hasDerivAt_vec
      (h1.const_mul 2) (h2.const_mul 2).neg (((h1.pow 2).add (h2.pow 2)).sub_const 1))).congr_deriv
        ?_)
    ext i
    fin_cases i <;> simp [h]
  have hd : DifferentiableAt ℝ (fun a : ℝ × ℝ => ((0, (1 + a.1 ^ 2 + a.2 ^ 2)⁻¹ •
      !₂[2 * a.1, -(2 * a.2), a.1 ^ 2 + a.2 ^ 2 - 1]) : Phase)) 0 := by
    have h1 : DifferentiableAt ℝ (fun a : ℝ × ℝ => (1 + a.1 ^ 2 + a.2 ^ 2)⁻¹) 0 :=
      DifferentiableAt.inv (by fun_prop) (by simp)
    have h2 : DifferentiableAt ℝ (fun a : ℝ × ℝ =>
        (!₂[2 * a.1, -(2 * a.2), a.1 ^ 2 + a.2 ^ 2 - 1] : Space)) 0 :=
      differentiableAt_euclidean.2 fun i => by
        fin_cases i <;> simp
        fun_prop
    exact (differentiableAt_const _).prodMk (h1.smul h2)
  rw [Manifold.intersectionNumber_eq_single _ _ _ 0 (0, 0)]
  · refine (intersectionSign_rays hd.hasFDerivAt
      (contDiff_lineField.neg.differentiable (by simp) _).hasFDerivAt ?_ rfl).trans ?_
    · refine Prod.ext rfl ?_
      ext i
      fin_cases i <;> simp [h0]
    · have h1 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))) rfl).unique
          (hv ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))) rfl)
      have h2 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)) rfl).unique
          (hv ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)) rfl)
      rw [h1, h2]
      simp [h0, Matrix.det_fin_three]
  · rintro ⟨x, y⟩ ⟨t, q⟩ h
    obtain ⟨rfl, h1⟩ := Prod.ext_iff.1 h
    have h2 : 1 + x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have e0 := congrArg (fun v : Space => v 0) h1
    have e1 := congrArg (fun v : Space => v 1) h1
    have e2 := congrArg (fun v : Space => v 2) h1
    simp [rays, h0, h2] at e0 e1 e2
    subst e0 e1
    simpa using Real.exp_eq_one_iff t |>.1 (by simpa using e2.symm)

/-! ### Moduli spaces -/

variable {q₀ : ReebChord K} {q : List (ReebChord K)} {A : List (Fin 2 → ℤ)}
  {hN : IsSeifertNormal K N} {path : ∀ c : ReebChord K, CappingPath b c}

/-- An affine map of the half plane that matches the punctures keeps off them. -/
private theorem affine_mem {n : ℕ} {x x' : Fin n → ℝ} {a d : ℝ} (ha : 0 < a)
    (h : ∀ i, x i = a * x' i + d) {z : ℂ} (hz : z ∈ puncturedHalf x') :
    (a : ℂ) * z + (d : ℂ) ∈ puncturedHalf x := by
  obtain ⟨h0, h1⟩ := hz
  have h2 : ((a : ℂ) * z + (d : ℂ)).im = a * z.im := by simp
  refine ⟨(mul_nonneg ha.le h0).trans_eq h2.symm, fun i e => h1 i ?_⟩
  have h3 : (x i : ℂ) = (a : ℂ) * (x' i : ℂ) + (d : ℂ) := by exact_mod_cast h i
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_right_cancel (e.trans h3))

/-- Stretching a covector keeps its direction. -/
private theorem direction_stretch {c : ℝ} (hc : 0 < c) (y : Phase) :
    direction (y.1, c • y.2) = direction y := by
  show ‖c • y.2‖⁻¹ • c • y.2 = ‖y.2‖⁻¹ • y.2
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

private theorem isSame_refl (D : ConeDisc K J) : D.IsSame D :=
  ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, by simp⟩, fun z _ => by simp⟩

private theorem isSame_symm {D D' : ConeDisc K J} (h : D.IsSame D') : D'.IsSame D := by
  obtain ⟨k, x, hx, u, p, n⟩ := D
  obtain ⟨k', x', hx', u', p', n'⟩ := D'
  obtain ⟨a, ha, d, c, hc, hk, hp, hi, hf⟩ := h
  simp only at hk hp
  subst hk hp
  simp only [Fin.cast_eq_self] at hi hf
  have h' (i) : x' i = a⁻¹ * x i + -(a⁻¹ * d) := by
    rw [(hi i).2, mul_add, inv_mul_cancel_left₀ ha.ne']
    ring
  refine ⟨a⁻¹, inv_pos.2 ha, -(a⁻¹ * d), c⁻¹, inv_pos.2 hc, rfl, rfl,
    fun i => ⟨(hi i).1.symm, h' i⟩, fun z hz => ?_⟩
  have e := hf _ (affine_mem (inv_pos.2 ha) h' hz)
  have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hz' : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z + ((-(a⁻¹ * d) : ℝ) : ℂ)) + (d : ℂ) = z := by
    push_cast
    rw [mul_add, mul_neg, mul_inv_cancel_left₀ ha₀, mul_inv_cancel_left₀ ha₀]
    ring
  rw [hz'] at e
  simp only [e, inv_smul_smul₀ hc.ne', Prod.mk.eta]

private theorem isSame_trans {D D' D'' : ConeDisc K J} (h : D.IsSame D') (h' : D'.IsSame D'') :
    D.IsSame D'' := by
  obtain ⟨k, x, hx, u, p, n⟩ := D
  obtain ⟨k', x', hx', u', p', n'⟩ := D'
  obtain ⟨k'', x'', hx'', u'', p'', n''⟩ := D''
  obtain ⟨a, ha, d, c, hc, hk, hp, hi, hf⟩ := h
  obtain ⟨a', ha', d', c', hc', hk', hp', hi', hf'⟩ := h'
  simp only at hk hp hk' hp'
  subst hk hp hk' hp'
  simp only [Fin.cast_eq_self] at hi hf hi' hf'
  refine ⟨a * a', mul_pos ha ha', a * d' + d, c' * c, mul_pos hc' hc, rfl, rfl,
    fun i => ⟨(hi' i).1.trans (hi i).1, ?_⟩, fun z hz => ?_⟩
  · show x i = a * a' * x'' i + (a * d' + d)
    rw [(hi i).2, (hi' i).2]
    ring
  · have e := hf _ (affine_mem ha' (fun i => (hi' i).2) hz)
    have e' := hf' z hz
    have hz' : (a : ℂ) * ((a' : ℂ) * z + (d' : ℂ)) + (d : ℂ) =
        ((a * a' : ℝ) : ℂ) * z + ((a * d' + d : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hz'] at e
    simp only [e', e, mul_smul]

/-- Discs that are the same have the same chords and classes. -/
private theorem conditions_of_isSame {D D' : ConeDisc K J} (h : D.IsSame D')
    (hD : D.positive = q₀ ∧ List.ofFn D.negative = q.reverse ∧
      ∃ B, D.HasArcClasses hN path B ∧ List.ofFn B = A) :
    D'.positive = q₀ ∧ List.ofFn D'.negative = q.reverse ∧
      ∃ B, D'.HasArcClasses hN path B ∧ List.ofFn B = A := by
  obtain ⟨k, x, hx, u, p, n⟩ := D
  obtain ⟨k', x', hx', u', p', n'⟩ := D'
  obtain ⟨a, ha, d, c, hc, hk, hp, hi, hf⟩ := h
  simp only at hk hp
  subst hk hp
  simp only [Fin.cast_eq_self] at hi hf
  obtain rfl : n' = n := funext fun i => (hi i).1
  obtain ⟨h1, h2, B, ⟨g, top, bot, left, right, s, f, g1, g2, g3, g4, g5, g6⟩, h3⟩ := hD
  have hcont : Continuous fun t : ℝ => a * t + d := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => a * t + d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ d (Filter.tendsto_id.const_mul_atTop ha)
  have hb : Filter.Tendsto (fun t : ℝ => a * t + d) Filter.atBot Filter.atBot :=
    Filter.tendsto_atBot_add_const_right _ d (Filter.tendsto_id.const_mul_atBot ha)
  have hl (i) : Filter.Tendsto (fun t : ℝ => a * t + d) (nhdsWithin (x' i) (Set.Iio (x' i)))
      (nhdsWithin (x i) (Set.Iio (x i))) := by
    rw [(hi i).2]
    refine hcont.continuousWithinAt.tendsto_nhdsWithin fun t ht => ?_
    have h5 : t < x' i := ht
    have h6 := mul_lt_mul_of_pos_left h5 ha
    change a * t + d < a * x' i + d
    linarith
  have hr (i) : Filter.Tendsto (fun t : ℝ => a * t + d) (nhdsWithin (x' i) (Set.Ioi (x' i)))
      (nhdsWithin (x i) (Set.Ioi (x i))) := by
    rw [(hi i).2]
    refine hcont.continuousWithinAt.tendsto_nhdsWithin fun t ht => ?_
    have h5 : x' i < t := ht
    have h6 := mul_lt_mul_of_pos_left h5 ha
    change a * x' i + d < a * t + d
    linarith
  refine ⟨h1, h2, B, ⟨fun t => g (a * t + d), top, bot, left, right, s, f, fun t ht => ?_,
    g2.comp ht, g3.comp hb, fun i => ⟨(g4 i).1.comp (hl i), (g4 i).2.comp (hr i)⟩, g5, g6⟩, h3⟩
  have h := g1 (a * t + d) fun i e => ht i
    (mul_left_cancel₀ ha.ne' (add_right_cancel (e.trans (hi i).2)))
  refine ⟨h.1.comp (f := fun t => a * t + d) (x := t) hcont.continuousAt, h.2.trans ?_⟩
  have e := hf t ⟨by simp, fun i e => ht i (Complex.ofReal_inj.1 e)⟩
  have hz : (a : ℂ) * (t : ℂ) + (d : ℂ) = ((a * t + d : ℝ) : ℂ) := by simp
  rw [hz] at e
  show _ = ((u' t).1, direction (u' t))
  rw [e]
  exact Prod.ext rfl (direction_stretch hc _).symm

/-- Every point is represented by a disc. -/
theorem nonempty_discs (x : PuncturedDisc J hN path q₀ q A) : (discs x).Nonempty := by
  obtain ⟨⟨D, hD⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨D, hD, rfl⟩

/-- The discs that represent a point are those that arise from one of them by an automorphism of the
half plane and a translation in the symplectisation. -/
theorem mem_discs_iff {x : PuncturedDisc J hN path q₀ q A} {D D' : ConeDisc K J}
    (hD : D ∈ discs x) : D' ∈ discs x ↔ D.IsSame D' := by
  obtain ⟨hD, rfl⟩ := hD
  constructor
  · rintro ⟨hD', e⟩
    let F : PuncturedDisc J hN path q₀ q A → Prop :=
      Quot.lift (fun E => D.IsSame E.1) fun E E' h =>
        propext ⟨fun h' => isSame_trans h' h, fun h' => isSame_trans h' (isSame_symm h)⟩
    have h := congrArg F e
    exact h.mpr (isSame_refl D)
  · intro h
    exact ⟨conditions_of_isSame h hD, Eq.symm (Quot.sound h)⟩

/-- Every disc represents one point of one of the moduli spaces. -/
theorem existsUnique_point (hN : IsSeifertNormal K N) (path : ∀ c, CappingPath b c)
    (D : ConeDisc K J) : ∃! x : Σ (q₀ : ReebChord K) (q : List (ReebChord K))
      (A : List (Fin 2 → ℤ)), PuncturedDisc J hN path q₀ q A, D ∈ discs x.2.2.2 := by
  obtain ⟨B, hB, hu⟩ := D.existsUnique_hasArcClasses hN path
  have h : D.positive = D.positive ∧ List.ofFn D.negative = (List.ofFn D.negative).reverse.reverse ∧
      ∃ B', D.HasArcClasses hN path B' ∧ List.ofFn B' = List.ofFn B :=
    ⟨rfl, (List.reverse_reverse _).symm, B, hB, rfl⟩
  have key (q₀ : ReebChord K) (q : List (ReebChord K)) (A : List (Fin 2 → ℤ))
      (x : PuncturedDisc J hN path q₀ q A) (hx : D ∈ discs x) :
      (⟨q₀, q, A, x⟩ : Σ (q₀ : ReebChord K) (q : List (ReebChord K)) (A : List (Fin 2 → ℤ)),
        PuncturedDisc J hN path q₀ q A) =
          ⟨D.positive, (List.ofFn D.negative).reverse, List.ofFn B, Quot.mk _ ⟨D, h⟩⟩ := by
    obtain ⟨⟨rfl, h2, B', hB', rfl⟩, rfl⟩ := hx
    obtain rfl := hu B' hB'
    obtain rfl : q = (List.ofFn D.negative).reverse := by rw [h2, List.reverse_reverse]
    rfl
  exact ⟨_, ⟨h, rfl⟩, fun x hx => key _ _ _ x.2.2.2 hx⟩
/-- A disc lies in the moduli space of its chords, the negative ones from right to left, and of its
classes, and in no other. -/
theorem exists_mem_discs_iff {D : ConeDisc K J} {B : Fin (D.arity + 1) → Fin 2 → ℤ}
    (hB : D.HasArcClasses hN path B) :
    (∃ x : PuncturedDisc J hN path q₀ q A, D ∈ discs x) ↔
      q₀ = D.positive ∧ q = (List.ofFn D.negative).reverse ∧ A = List.ofFn B := by
  constructor
  · rintro ⟨x, ⟨h1, h2, B', hB', h3⟩, -⟩
    obtain rfl := (D.existsUnique_hasArcClasses hN path).unique hB hB'
    exact ⟨h1.symm, by rw [h2, List.reverse_reverse], h3.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨Quot.mk _ ⟨D, rfl, (List.reverse_reverse _).symm, B, hB, rfl⟩, _, rfl⟩

/-- There is one class more than there are negative punctures. -/
theorem length_eq (x : PuncturedDisc J hN path q₀ q A) : A.length = q.length + 1 := by
  obtain ⟨D, rfl⟩ := Quot.exists_rep x
  obtain ⟨D, -, h, B, -, rfl⟩ := D
  have h1 := congrArg List.length h
  rw [List.length_ofFn, List.length_reverse] at h1
  rw [List.length_ofFn, h1]

/-- For suitable endpoint paths the discs without negative punctures over a diameter of the round
circle have the classes `λ + μ`, `λ`, `μ` and `0`, one for each choice of the signs. -/
theorem exists_puncturedDisc_unknot : ∃ (hN : IsSeifertNormal Knot.unknot fun _ => !₂[0, 0, 1])
    (b : unitConormal Knot.unknot) (path : ∀ c, CappingPath b c),
    ∀ {δ σ : ℝ} (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) (c : ReebChord Knot.unknot)
      (q : List (ReebChord Knot.unknot)) (A : List (Fin 2 → ℤ)),
      (∃ x : PuncturedDisc (quadricStructure fun _ => 1) hN path c q A,
        unknotDisc hδ hσ ∈ discs x) ↔ c = unknotDiameter ∧ q = [] ∧
          A = [![if δ = 1 then 1 else 0, if σ = 1 then 1 else 0]] := by
  let b : unitConormal Knot.unknot := ⟨_, KnotContact.torusPoint_mem isSeifertNormal_vertical 0 0⟩
  choose near a ha ha' using exists_cappingPath_unknot (b := b) torusPoint_circle.1
  have far (c) := (exists_cappingPath_iff isSeifertNormal_vertical (near c) (ha c) (ha' c)
    (v' := ![a c, π / 2]) (w' := fun l => ![a c - π, -(π / 2)] l + 2 * π * (1 : ℤ))).2
      fun l => ⟨⟨0, by simp⟩, 1, by push_cast; ring⟩
  choose path hp hp' using far
  refine ⟨isSeifertNormal_vertical, b, path, fun {δ σ} hδ hσ c q A => ?_⟩
  have key : (unknotDisc hδ hσ).HasArcClasses isSeifertNormal_vertical path
      fun _ => ![if δ = 1 then 1 else 0, if σ = 1 then 1 else 0] := by
    have h1 := (hasArcClasses_unknotDisc_iff hδ hσ isSeifertNormal_vertical near
      (ha unknotDiameter) (by
        convert ha' unknotDiameter using 1
        ext l
        fin_cases l <;> simp
        ring) (m := if δ = 1 then 0 else 1) (n := if σ = 1 then 0 else 1)
      (by rcases sq_eq_one_iff.1 hδ with rfl | rfl <;> norm_num)
      (by rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> norm_num)).2 rfl
    convert hasArcClasses_change_path isSeifertNormal_vertical ha ha' (fun _ => 0) (fun _ => 1)
      (by simpa using hp) hp' _ h1 using 1
    ext j l
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    show _ = (-![if δ = 1 then 0 else 1, if σ = 1 then 0 else 1] l + 1 - 0 : ℤ)
    fin_cases l <;> simp <;> split_ifs <;> rfl
  exact exists_mem_discs_iff key

/-- The disc over the chord between three collinear points, with negative punctures at its halves,
lies in a space `M_A(q₀; q₁, q₂)` with `q₁` the half at the beginning of the chord `q₀`.  The first
class is that of the arc at the beginning, the second that of the arc in the middle and the third
that of the arc at the end. -/
theorem exists_mem_discs_collinearDisc_iff (hJ : IsCylindrical J)
    {hN : IsSeifertNormal collinearKnot N} {b : unitConormal collinearKnot}
    {path : ∀ c, CappingPath b c} {s f : ReebChord collinearKnot → Fin 2 → ℝ}
    (hs : ∀ c, ChangesBy N (path c).start (s c)) (hf : ∀ c, ChangesBy N (path c).finish (f c))
    {q₀ : ReebChord collinearKnot} {q : List (ReebChord collinearKnot)} {A : List (Fin 2 → ℤ)} :
    (∃ x : PuncturedDisc J hN path q₀ q A, collinearDisc hJ ∈ discs x) ↔
      q₀ = wholeChord ∧ q = [nearChord, farChord] ∧ ∃ u v w, A = [u, v, w] ∧ ∀ l,
        s nearChord l - s wholeChord l = 2 * π * u l ∧
        s farChord l - f nearChord l = 2 * π * v l ∧
        f wholeChord l - f farChord l = 2 * π * w l := by
  obtain ⟨B, hB, hu⟩ := (collinearDisc hJ).existsUnique_hasArcClasses hN path
  have key := fun {B : Fin 3 → Fin 2 → ℤ} =>
    hasArcClasses_collinearDisc_iff hJ hN path hs hf (A := B)
  refine (exists_mem_discs_iff hB).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
  constructor
  · rintro rfl
    exact ⟨B 0, B 1, B 2, rfl, key.1 hB⟩
  · rintro ⟨u, v, w, rfl, h⟩
    exact congrArg (List.ofFn (n := 3)) (hu ![u, v, w] (key.2 h))

/-- With endpoint paths that agree at the points where two chords meet, except that the path from
the end of the whole chord turns once more along the knot, that disc has the classes `0`, `0` and
`λ`, in this order. -/
theorem exists_puncturedDisc_collinear (hJ : IsCylindrical J) :
    ∃ (N : ℝ → Space) (hN : IsSeifertNormal collinearKnot N) (b : unitConormal collinearKnot)
      (path : ∀ c, CappingPath b c)
      (x : PuncturedDisc J hN path wholeChord [nearChord, farChord] [0, 0, ![1, 0]]),
      collinearDisc hJ ∈ discs x ∧
        ∃ v, ChangesBy N (path wholeChord).start v ∧ ChangesBy N (path nearChord).start v := by
  classical
  obtain ⟨N, hN⟩ := exists_isSeifertNormal collinearKnot
  let b : unitConormal collinearKnot := ⟨_, wholeChord.start_mem⟩
  choose v hv using exists_coord hN
  choose γ hγ using fun x => exists_path_changesBy hN (hv x) (hv b)
  let u (c : ReebChord collinearKnot) : Fin 2 → ℤ := if c = wholeChord then ![1, 0] else 0
  choose path hs hf using fun c : ReebChord collinearKnot =>
    (exists_cappingPath_iff hN ⟨γ ⟨c.start, c.start_mem⟩, γ ⟨c.finish, c.finish_mem⟩⟩ (hγ _) (hγ _)
      (v' := v b - v ⟨c.start, c.start_mem⟩)
      (w' := fun l => v b l - v ⟨c.finish, c.finish_mem⟩ l + 2 * π * u c l)).2
        fun l => ⟨⟨0, by simp⟩, u c l, by simp; ring⟩
  have e1 : (⟨nearChord.finish, nearChord.finish_mem⟩ : unitConormal collinearKnot) =
      ⟨farChord.start, farChord.start_mem⟩ := Subtype.ext ends_halfChords.2.1
  have e2 : (⟨farChord.finish, farChord.finish_mem⟩ : unitConormal collinearKnot) =
      ⟨wholeChord.finish, wholeChord.finish_mem⟩ := Subtype.ext ends_halfChords.2.2
  have h1 : u nearChord = 0 := if_neg fun h => by
    simpa [nearChord, wholeChord] using congrArg ReebChord.length h
  have h2 : u farChord = 0 := if_neg fun h => by
    simpa [farChord, wholeChord] using congrArg ReebChord.length h
  obtain ⟨x, hx⟩ := (exists_mem_discs_collinearDisc_iff hJ hs hf (q₀ := wholeChord)
    (q := [nearChord, farChord]) (A := [0, 0, ![1, 0]])).2 ⟨rfl, rfl, 0, 0, ![1, 0], rfl, fun l =>
      ⟨by simp [nearChord, wholeChord], by simp [e1, h1], by simp [e2, h2, u]⟩⟩
  exact ⟨N, hN, b, path, x, hx, _, hs wholeChord, hs nearChord⟩

/-- A point of a space `M_A(q₀; q₁, q₂)` with `q₁` and `q₂` the two parts of the chord `q₀`.  It is
represented by discs with these at any two points of the real line, and `q₁`, which begins where
`q₀` does, lies at the greater one. -/
theorem exists_forall_exists_mem_discs : ∃ (K : SpaceKnot) (N : ℝ → Space)
    (hN : IsSeifertNormal K N) (b : unitConormal K) (path : ∀ c, CappingPath b c)
    (q₀ q₁ q₂ : ReebChord K) (A : List (Fin 2 → ℤ))
    (x : PuncturedDisc standard hN path q₀ [q₁, q₂] A),
    q₁.start = q₀.start ∧ q₁.finish = q₂.start ∧ q₂.finish = q₀.finish ∧
      ∀ s t, s < t → ∃ D ∈ discs x, (∃ i, D.puncture i = s ∧ D.negative i = q₂) ∧
        ∃ i, D.puncture i = t ∧ D.negative i = q₁ := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal collinearKnot
  let b : unitConormal collinearKnot := ⟨_, wholeChord.start_mem⟩
  let path (c) : CappingPath b c := (nonempty_cappingPath b c).some
  obtain ⟨B, hB, -⟩ := (collinearDisc isCylindrical_standard).existsUnique_hasArcClasses hN path
  obtain ⟨x, hx⟩ := (exists_mem_discs_iff hB).2 ⟨rfl, rfl, rfl⟩
  refine ⟨_, N, hN, b, path, wholeChord, nearChord, farChord, _, x, ends_halfChords.1,
    ends_halfChords.2.1, ends_halfChords.2.2, fun s t h =>
    ⟨chainDisc isCylindrical_standard isChain_wholeChord (x := ![s, t])
      (by simpa [Fin.strictMono_iff_lt_succ] using h) 0, (mem_discs_iff hx).2 ?_,
      ⟨(0 : Fin 2), rfl, rfl⟩, (1 : Fin 2), rfl, rfl⟩⟩
  refine (PuncturedDiscSanity.isSame_chainDisc_iff _ _ _ _ _ _).2
    ⟨(t - s)⁻¹, inv_pos.2 (sub_pos.2 h), -((t - s)⁻¹ * s), ?_⟩
  have h1 : t - s ≠ 0 := (sub_pos.2 h).ne'
  simp [Fin.forall_fin_two]
  field_simp
  ring

/-- With three negative punctures their positions matter: some moduli space has infinitely many
points. -/
theorem exists_infinite : ∃ (K : SpaceKnot) (N : ℝ → Space) (hN : IsSeifertNormal K N)
    (b : unitConormal K) (path : ∀ c, CappingPath b c) (q₀ : ReebChord K) (q : List (ReebChord K))
    (A : List (Fin 2 → ℤ)), Infinite (PuncturedDisc standard hN path q₀ q A) := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal collinearKnot
  let b : unitConormal collinearKnot := ⟨_, wholeChord.start_mem⟩
  let path (c) : CappingPath b c := (nonempty_cappingPath b c).some
  have h (t : ℝ) : StrictMono ![0, 1, 1 + exp t] := by
    simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two, exp_pos]
  let D (t : ℝ) : ConeDisc collinearKnot standard :=
    chainDisc isCylindrical_standard isChain_fullChord (h t) 0
  let q : List (ReebChord collinearKnot) :=
    (List.ofFn ![farChord, nearChord, outerChord]).reverse
  choose B hB using fun t => ((D t).existsUnique_hasArcClasses hN path).exists
  have hx (t : ℝ) : ∃ x : PuncturedDisc standard hN path fullChord q (List.ofFn (B t)),
      D t ∈ discs x := (exists_mem_discs_iff (hB t)).2 ⟨rfl, rfl, rfl⟩
  choose x hx using hx
  by_contra! H
  have : ∀ A, Finite (PuncturedDisc standard hN path fullChord q A) := H _ N hN b path fullChord q
  refine not_countable (α := ℝ) (Function.Injective.countable
    (f := fun t => (⟨_, x t⟩ : Σ A, PuncturedDisc standard hN path fullChord q A)) fun t t' e => ?_)
  have he {p p' : Σ A, PuncturedDisc standard hN path fullChord q A} (h : p = p') :
      discs p'.2 = discs p.2 := by rw [h]
  obtain ⟨a, -, c, hi⟩ := (PuncturedDiscSanity.isSame_chainDisc_iff _ _ _ _ _ _).1
    ((mem_discs_iff (hx t)).1 (he e ▸ hx t'))
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  simp at h0 h1 h2
  rw [← h0, add_zero] at h1 h2
  rw [← h1, one_mul, add_right_inj, exp_eq_exp] at h2
  exact h2

/-! ### Weights -/

variable {w : Space → Space} {hw : IsDualField K w} {m : Fin 3 → ℤ}

/-- The weight of a point can be read off at one disc that represents it: neither an automorphism of
the half plane nor a translation in the symplectisation changes the intersection number. -/
theorem hasWeight_iff_of_mem {x : PuncturedDisc J hN path q₀ q A} {D : ConeDisc K J}
    (hD : D ∈ discs x) : x.HasWeight hw m ↔ A.sum = ![m 0, m 1] ∧
      Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) D.interior (rays w) ∧
      Manifold.intersectionNumber
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineOrientation.prod lineOrientation))
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
        (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (spaceOrientation.prod spaceOrientation))
        D.interior (rays w) = m 2 := by
  simp only [PuncturedDisc.HasWeight, intersectionNumber_neg_neg]
  refine and_congr_right fun _ => ⟨fun h => h D hD, fun h D' hD' => ?_⟩
  have hs := (mem_discs_iff hD).1 hD'
  exact ⟨hs.transverse_rays hw.1 h.1, (hs.intersectionNumber_rays hw.1 _ _ _).trans h.2⟩

/-- The four discs over a diameter of the round circle have the weights `λ μ`, `λ`, `μ` and `U`. -/
theorem exists_hasWeight_unknotDisc :
    ∃ (hN : IsSeifertNormal Knot.unknot fun _ => !₂[0, 0, 1]) (b : unitConormal Knot.unknot)
      (path : ∀ c, CappingPath b c) (hw : IsDualField Knot.unknot fun q => -lineField q),
      ∀ {δ σ : ℝ} (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1),
        ∃ (A : List (Fin 2 → ℤ))
          (x : PuncturedDisc (quadricStructure fun _ => 1) hN path unknotDiameter [] A),
          unknotDisc hδ hσ ∈ discs x ∧ x.HasWeight hw ![if δ = 1 then 1 else 0,
            if σ = 1 then 1 else 0, if δ = -1 ∧ σ = -1 then 1 else 0] := by
  obtain ⟨hN, b, path, h⟩ := exists_puncturedDisc_unknot
  refine ⟨hN, b, path, isDualField_neg_lineField, fun {δ σ} hδ hσ => ?_⟩
  obtain ⟨x, hx⟩ := (h hδ hσ unknotDiameter [] _).2 ⟨rfl, rfl, rfl⟩
  exact ⟨_, x, hx, (hasWeight_iff_of_mem hx).2 ⟨by simp, transverse_oppositeRay hδ hσ,
    intersectionNumber_oppositeRay hδ hσ rfl⟩⟩

/-- A disc that touches the 4-cycle has no weight. -/
theorem exists_forall_not_hasWeight :
    ∃ (hN : IsSeifertNormal Knot.unknot fun _ => !₂[0, 0, 1]) (b : unitConormal Knot.unknot)
      (path : ∀ c, CappingPath b c) (w : Space → Space) (hw : IsDualField Knot.unknot w)
      (A : List (Fin 2 → ℤ))
      (x : PuncturedDisc (quadricStructure fun _ => 1) hN path unknotDiameter [] A),
      ∀ m, ¬ x.HasWeight hw m := by
  obtain ⟨hN, b, path, h⟩ := exists_puncturedDisc_unknot
  obtain ⟨x, hx⟩ := (h (δ := -1) (σ := -1) (by norm_num) (by norm_num) unknotDiameter [] _).2
    ⟨rfl, rfl, rfl⟩
  exact ⟨hN, b, path, _, isDualField_touchingField, _, x, fun m hm =>
    not_transverse_touchingField ((hasWeight_iff_of_mem hx).1 hm).2.1⟩

/-- The same with formulas for the chord, the 4-cycle and the boundaries of the discs, which run
along a half of the circle, with covectors that point up or down. -/
theorem exists_hasWeight_circle :
    ∃ (J : Phase → Phase →L[ℝ] Phase) (N : ℝ → Space) (hN : IsSeifertNormal Knot.unknot N)
      (b : unitConormal Knot.unknot) (path : ∀ c, CappingPath b c)
      (hw : IsDualField Knot.unknot fun q =>
        (1 + q 2 ^ 2)⁻¹ • !₂[q 1 - q 0 * q 2, -q 0 - q 1 * q 2, -1 - q 2 ^ 2])
      (c : ReebChord Knot.unknot), c.start = (!₂[1, 0, 0], !₂[-1, 0, 0]) ∧
      ∀ k ∈ ({0, 1} : Set ℤ), ∀ l ∈ ({0, 1} : Set ℤ), ∃ (A : List (Fin 2 → ℤ))
        (x : PuncturedDisc J hN path c [] A), ∃ D ∈ discs x,
          (∀ s : ℝ, (D.toFun s).1 = (√(1 + s ^ 2))⁻¹ • !₂[s, 2 * k - 1, 0] ∧
            0 < (2 * l - 1) * (D.toFun s).2 2) ∧ x.HasWeight hw ![k, l, (1 - k) * (1 - l)] := by
  have hf : (fun q : Space => (1 + q 2 ^ 2)⁻¹ •
      (!₂[q 1 - q 0 * q 2, -q 0 - q 1 * q 2, -1 - q 2 ^ 2] : Space)) = fun q => -lineField q := by
    ext q i
    have h : 1 + q 2 ^ 2 ≠ 0 := by positivity
    fin_cases i <;> simp [lineField, lineBase] <;> field_simp <;> ring
  simp only [hf]
  obtain ⟨hN, b, path, hw, h⟩ := exists_hasWeight_unknotDisc
  refine ⟨quadricStructure fun _ => 1, _, hN, b, path, hw, unknotDiameter, rfl,
    fun k hk l hl => ?_⟩
  have h1 {k : ℤ} (hk : k ∈ ({0, 1} : Set ℤ)) : (2 * k - 1 : ℝ) ^ 2 = 1 := by
    rcases hk with rfl | rfl <;> norm_num
  obtain ⟨A, x, hx, hm⟩ := h (h1 hk) (h1 hl)
  refine ⟨A, x, _, hx, fun s => ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := quadricCovector_discPoint_ofReal (h1 hk) (h1 hl) s
      (exists_unknotHeight.choose_spec.2.2.1 s)
    refine ⟨h2.trans ?_, ?_⟩
    · rw [show liftedNorm s = √(1 + s ^ 2) by simp [liftedNorm]]
      ext i
      fin_cases i <;> simp [div_eq_inv_mul]
    · have h4 := congrArg (fun v : Space => v 2) h3
      refine pos_of_mul_pos_right (a := ‖(discMap (2 * k - 1) (2 * l - 1) s).2‖⁻¹) ?_
        (inv_nonneg.2 (norm_nonneg _))
      calc 0 < (2 * l - 1 : ℝ) ^ 2 / √(liftedNorm s) := by
            rw [h1 hl]
            exact one_div_pos.2 (Real.sqrt_pos.2 (liftedNorm_pos s))
        _ = (2 * l - 1) * ((2 * l - 1) / √(liftedNorm s)) := by ring
        _ = (2 * l - 1) * direction (discMap (2 * k - 1) (2 * l - 1) s) 2 :=
          congrArg ((2 * l - 1 : ℝ) * ·) h4.symm
        _ = _ := mul_left_comm _ _ _
  · convert hm using 1
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> norm_num

/-- The disc with the weight `U` meets the 4-cycle as the fibre sphere at the origin does, which is
oriented by its outward normal and lacks its highest point. -/
theorem exists_hasWeight_sphere :
    ∃ (hN : IsSeifertNormal Knot.unknot fun _ => !₂[0, 0, 1]) (b : unitConormal Knot.unknot)
      (path : ∀ c, CappingPath b c) (hw : IsDualField Knot.unknot fun q => -lineField q)
      (A : List (Fin 2 → ℤ))
      (x : PuncturedDisc (quadricStructure fun _ => 1) hN path unknotDiameter [] A),
      x.HasWeight hw ![0, 0, Manifold.intersectionNumber
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineOrientation.prod lineOrientation))
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
        (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (-(spaceOrientation.prod spaceOrientation)))
        (fun a : ℝ × ℝ => ((0, (1 + a.1 ^ 2 + a.2 ^ 2)⁻¹ •
          !₂[2 * a.1, -(2 * a.2), a.1 ^ 2 + a.2 ^ 2 - 1]) : Phase))
        (rays fun q => -lineField q)] := by
  obtain ⟨hN, b, path, hw, h⟩ := exists_hasWeight_unknotDisc
  obtain ⟨A, x, -, hx⟩ := h (δ := -1) (σ := -1) (by norm_num) (by norm_num)
  rw [intersectionNumber_sphere]
  exact ⟨hN, b, path, hw, A, x, by convert hx using 2 <;> norm_num⟩

/-- Four fields give no disc a weight: the opposite field, which is positive on the circle; the
mirror image, whose self-linking number has the other sign; a field with a ray along a diameter; and
one that vanishes at a point. -/
theorem not_hasWeight {g : Space → ℝ} (hg : g 0 = 1) {w : Space → Space}
    (h : w ∈ ({lineField, fun q => !₂[-lineField q 0, -lineField q 1, 1],
      fun q => !₂[-lineField q 0 - g q, -lineField q 1, g q - 1],
      fun q => ‖q - !₂[0, 0, 1]‖ ^ 2 • -lineField q} : Set (Space → Space)))
    {hN : IsSeifertNormal Knot.unknot N} {b : unitConormal Knot.unknot}
    {path : ∀ c, CappingPath b c} {q₀ : ReebChord Knot.unknot} {q : List (ReebChord Knot.unknot)}
    (x : PuncturedDisc J hN path q₀ q A) (m : Fin 3 → ℤ) :
    ¬ ∃ hw : IsDualField Knot.unknot w, x.HasWeight hw m := by
  rintro ⟨hw, -⟩
  rcases h with rfl | rfl | rfl | rfl
  exacts [not_isDualField_lineField hw, not_isDualField_mirror hw, not_isDualField_bent hg hw,
    not_isDualField_vanishing hw]

/-- A disc with a weight meets the 4-cycle only inside, and every field normal to `w` pushes the
knot off to curves that link it `-1` times. -/
theorem notMem_rays_of_hasWeight {x : PuncturedDisc J hN path q₀ q A} (_ : x.HasWeight hw m) :
    (∀ D ∈ discs x, ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → D.toFun s ∉ Set.range (rays w)) ∧
      ∀ v : Space → Space, ContDiff ℝ ∞ v → (∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) →
        ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, Knot.lk (K 0) (fun s => K 0 s + ε • v (K 0 s)) = -1 :=
  ⟨fun D _ s hs ⟨b, hb⟩ => rays_notMem_conormalCone hw b (hb ▸ D.boundary s hs),
    fun _ hv hvw => lk_eq_of_isDualField hw hv hvw⟩

/-- A disc has one weight for a given dual field. -/
theorem hasWeight_unique {x : PuncturedDisc J hN path q₀ q A} {m' : Fin 3 → ℤ}
    (h : x.HasWeight hw m) (h' : x.HasWeight hw m') : m = m' := by
  obtain ⟨D, hD⟩ := nonempty_discs x
  have h1 := h.1.symm.trans h'.1
  have h2 := (h.2 D hD).2.symm.trans (h'.2 D hD).2
  ext l
  fin_cases l
  exacts [congrFun h1 0, congrFun h1 1, h2]


/-- The cylinder over a chord has weight zero for every dual field. -/
theorem hasWeight_trivialCylinder (hw : IsDualField K w) {x : PuncturedDisc J hN path q₀ q A}
    {D : ConeDisc K J} (hD : D ∈ discs x) (c : ReebChord K) (ha : D.arity = 1) (hp : D.positive = c)
    (hn : ∀ i, D.negative i = c ∧ D.puncture i = 0)
    (hu : ∀ z ∈ puncturedHalf D.puncture, D.toFun z = stripMap c 0 z) : x.HasWeight hw 0 := by
  have h (a : ℝ × ℝ) (b : ℝ × Space) : D.interior a ≠ rays w b := fun hab => by
    set z : ℂ := ⟨a.1, exp a.2⟩
    have hz : 0 < z.im := exp_pos a.2
    have hz0 : z ≠ 0 := fun e => hz.ne' (by rw [e, Complex.zero_im])
    have h0 : 0 ≤ (Complex.log z).im := by
      rw [Complex.log_im]
      exact Complex.arg_nonneg_iff.2 hz.le
    have h1 : (Complex.log z).im ≤ π := by
      rw [Complex.log_im]
      exact Complex.arg_le_pi z
    rw [show D.interior a = stripMap c 0 z from hu z ⟨hz.le, fun i e => hz.ne' (by simp [e])⟩,
      ← Complex.exp_log hz0, stripMap_exp c 0 h0 h1] at hab
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hab
    set r := exp (c.length / π * 0) * exp (c.length / π * (Complex.log z).re)
    have hr : 0 < r := by positivity
    refine hw.2.2.2.1 c ((Complex.log z).im / π * c.length)
      ⟨mul_nonneg (div_nonneg h0 pi_pos.le) c.length_pos.le,
        mul_le_of_le_one_left c.length_pos.le (div_le_one_of_le₀ h1 pi_pos.le)⟩
      ⟨(b.1 - log r, b.2), Prod.ext e1.symm ?_⟩
    have e3 : r • c.start.2 = exp b.1 • w b.2 := e2
    show exp (b.1 - log r) • w b.2 = c.start.2
    rw [exp_sub, exp_log hr, div_eq_inv_mul, mul_smul, ← e3, inv_smul_smul₀ hr.ne']
  obtain ⟨-, -, rfl⟩ := (exists_mem_discs_iff
    (hasArcClasses_trivialCylinder hN path D c ha hp hn hu)).1 ⟨x, hD⟩
  refine (hasWeight_iff_of_mem hD).2 ⟨?_, fun a b hab => (h a b hab).elim,
    Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ h⟩
  rw [List.sum_ofFn]
  ext l
  fin_cases l <;> simp

/-- Endpoint paths that turn `a` times more round the lift from the beginning of each chord and `b'`
times more from its end change the weight of a disc by `b' - a` at each chord, which counts
positively at the positive puncture and negatively at the negative ones; the exponent of `U`
stays. -/
theorem hasWeight_change_path {path' : ∀ c, CappingPath b c} (a b' : ReebChord K → Fin 2 → ℤ)
    (hs : ∀ c, ∃ v, ChangesBy N (path c).start v ∧
      ChangesBy N (path' c).start fun l => v l + 2 * π * a c l)
    (hf : ∀ c, ∃ v, ChangesBy N (path c).finish v ∧
      ChangesBy N (path' c).finish fun l => v l + 2 * π * b' c l)
    {A' : List (Fin 2 → ℤ)} {x : PuncturedDisc J hN path q₀ q A}
    {x' : PuncturedDisc J hN path' q₀ q A'} {D : ConeDisc K J} (hD : D ∈ discs x)
    (hD' : D ∈ discs x') (h : x.HasWeight hw m) {n : Fin 2 → ℤ}
    (hn : n = (b' - a) q₀ - (q.map (b' - a)).sum) :
    x'.HasWeight hw ![m 0 + n 0, m 1 + n 1, m 2] := by
  choose s hs hs' using hs
  choose f hf hf' using hf
  obtain ⟨B, hB, -⟩ := D.existsUnique_hasArcClasses hN path
  obtain ⟨rfl, rfl, rfl⟩ := (exists_mem_discs_iff hB).1 ⟨x, hD⟩
  obtain ⟨-, -, rfl⟩ := (exists_mem_discs_iff
    (hasArcClasses_change_path hN hs hf a b' hs' hf' D hB)).1 ⟨x', hD'⟩
  rw [hasWeight_iff_of_mem hD] at h
  refine (hasWeight_iff_of_mem hD').2 ⟨?_, h.2⟩
  have hr (g : ReebChord K → Fin 2 → ℤ) (l : Fin 2) : ∑ i, g (D.negative (Fin.rev i)) l =
      ∑ i, g (D.negative i) l := Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  have hq : ((List.ofFn D.negative).reverse.map (b' - a)).sum =
      ∑ i, (b' - a) (D.negative i) := by
    rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]
    rfl
  have h1 := h.1
  rw [List.sum_ofFn] at h1 ⊢
  ext l
  have h2 := congrFun h1 l
  have h5 := congrFun hn l
  simp only [hq, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at h2 h5 ⊢
  have h3 : ∑ j, (Fin.snoc (fun i => a (D.negative i.rev)) (b' D.positive) :
      Fin (D.arity + 1) → Fin 2 → ℤ) j l = ∑ i, a (D.negative i) l + b' D.positive l := by
    simp [Fin.sum_univ_castSucc, hr]
  have h4 : ∑ j, (Fin.cons (a D.positive) (fun i => b' (D.negative i.rev)) :
      Fin (D.arity + 1) → Fin 2 → ℤ) j l = a D.positive l + ∑ i, b' (D.negative i) l := by
    simp [Fin.sum_univ_succ, hr]
  rw [h2, h3, h4]
  fin_cases l <;> simp at h5 ⊢ <;> linarith

/-- Countably many points have weights for one dual field if the chords of the knot are
nondegenerate. -/
theorem exists_hasWeight (hK : HasNondegenerateChords K) (hN : IsSeifertNormal K N)
    (path : ∀ c, CappingPath b c) {ι : Type} [Countable ι] (x : ι → Σ (q₀ : ReebChord K)
      (q : List (ReebChord K)) (A : List (Fin 2 → ℤ)), PuncturedDisc J hN path q₀ q A) :
    ∃ (w : Space → Space) (hw : IsDualField K w) (m : ι → Fin 3 → ℤ),
      ∀ i, (x i).2.2.2.HasWeight hw (m i) := by
  choose D hD using fun i => nonempty_discs (x i).2.2.2
  obtain ⟨w, hw, h⟩ := exists_isDualField hK D
  exact ⟨w, hw, fun i => ![(x i).2.2.1.sum 0, (x i).2.2.1.sum 1, _], fun i =>
    (hasWeight_iff_of_mem (hD i)).2 ⟨by ext l; fin_cases l <;> rfl, h i, rfl⟩⟩

/-- For another dual field the weights of all discs change as for other caps of the chords: the
exponents of `λ` and `μ` stay, and those of `U` change by integers `k` of the chords. -/
theorem hasWeight_change_field {w w' : Space → Space} (hw : IsDualField K w)
    (hw' : IsDualField K w') (hN : IsSeifertNormal K N) (path : ∀ c, CappingPath b c) :
    ∃ k : ReebChord K → ℤ, ∀ {J : Phase → Phase →L[ℝ] Phase} {q₀ : ReebChord K}
      {q : List (ReebChord K)} {A : List (Fin 2 → ℤ)} (x : PuncturedDisc J hN path q₀ q A)
      {m m' : Fin 3 → ℤ}, x.HasWeight hw m → x.HasWeight hw' m' →
        m' = m + ![0, 0, k q₀ - (q.map k).sum] := by
  obtain ⟨P, β, hP⟩ := exists_fits hN path
  obtain ⟨k, hk⟩ := hw.exists_hasWeight_eq hw' hN P
  refine ⟨k, fun {J q₀ q A} x {m m'} h h' => ?_⟩
  obtain ⟨D, hD⟩ := nonempty_discs x
  have key := hk D ((hasWeight_iff hP x hw).1 h D hD) ((hasWeight_iff hP x hw').1 h' D hD)
  obtain ⟨⟨rfl, h2, -⟩, -⟩ := hD
  have hq : (q.map k).sum = ∑ i, k (D.negative i) := by
    rw [← List.reverse_reverse q, ← h2, List.map_reverse, List.sum_reverse, List.map_ofFn,
      List.sum_ofFn]
    rfl
  rw [hq]
  have h0 := congrFun key 0
  have h1 := congrFun key 1
  have h2 := congrFun key 2
  ext l
  fin_cases l <;> simp [turnExponents] at h0 h1 h2 ⊢ <;> linarith

end Supplements.DiscWeightSanity

end

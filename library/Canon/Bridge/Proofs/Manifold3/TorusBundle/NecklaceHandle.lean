import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.SolidTori
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Star

/-!
# The covers of a handle

The exterior identification of a handle moves the level by an angle which is defined everywhere,
so it lifts to the `m`-fold covers in the direction of the circle: the plane times the circle less
a necklace of `2 * m` ellipses is the punctured torus times the circle less `2 * m` horizontal
circles, alternately in the two directions, the ring `k` at the level `exp (πik / m)`.

## Main definitions

* `Canon.SeifertHandle.levelShift`: the change of level;
* `Canon.SeifertHandle.liftTube`, `Canon.SeifertHandle.liftCore`: the rings and the circles;
* `Canon.SeifertHandle.liftExterior`: the lifted identification.

## Main results

* `Canon.SeifertHandle.liftExterior_liftTube`, `Canon.SeifertHandle.exists_forall_tube_mem`;
* `Canon.SeifertHandle.solid_zero_spec`, `Canon.SeifertHandle.image_tube_signs`: the senses in
  which the circle and its meridian are run through;
* `Canon.SeifertHandle.liftTube_eq_iff`;
* `Canon.SeifertHandle.liftExterior_endCoord`.
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon.SeifertHandle

/-- The change of the level between the two fundamental domains. -/
def levelJump (k : ↥sourceDomain) : ℝ :=
  (domainHomeomorph k : ℝ × ℝ × ℝ).2.2 - (k : ℝ × ℝ × ℝ).2.2

theorem abs_levelJump_le (k : ↥sourceDomain) : |levelJump k| ≤ 1 := by
  obtain ⟨h0, h1⟩ := k.2.1.2.2
  obtain ⟨g0, g1⟩ := (domainHomeomorph k).2.1.2.2.2
  exact abs_le.2 ⟨by rw [levelJump]; linarith, by rw [levelJump]; linarith⟩

theorem continuous_levelJump : Continuous levelJump := by
  unfold levelJump; fun_prop

/-- The domains are identified preserving the bottom and the top. -/
theorem levelJump_of_end {k : ↥sourceDomain}
    (hk : (k : ℝ × ℝ × ℝ).2.2 = 0 ∨ (k : ℝ × ℝ × ℝ).2.2 = 1) : levelJump k = 0 := by
  -- the centre of the slice and a point far out
  obtain ⟨o, hob, ho0, hos⟩ : ∃ o : ℝ × ℝ × ℝ, o ∈ box ∧ o.2.2 = (k : ℝ × ℝ × ℝ).2.2 ∧
      StarConvex ℝ o {p ∈ sourceDomain | p.2.2 = (k : ℝ × ℝ × ℝ).2.2} := by
    have hsize : ∀ u : ℝ, 4 / 3 ≤ ellipseSize u 1 := fun u => by
      refine le_trans (le_of_eq ?_)
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u)))
      rw [Real.sqrt_sq (by norm_num)]; norm_num
    rcases hk with hk | hk <;> rw [hk]
    · refine ⟨(0, 1, 0), ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩, rfl, ?_⟩
      rintro ⟨u, v, φ⟩ ⟨⟨⟨hu, hv, -⟩, hn⟩, hφ⟩ a b ha hb hab
      simp only at hu hv hφ
      subst hφ
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add, mul_one]
      refine ⟨⟨⟨by positivity, by positivity, le_rfl, zero_le_one⟩, ?_⟩, rfl⟩
      rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
      · simp only at h1 h2
        have : a = 0 := by nlinarith [mul_nonneg hb hv]
        subst this
        rw [zero_add] at hab
        subst hab
        exact hn (Or.inl ⟨by linarith, by simpa using h2⟩)
      · simp only [boxExchange, sub_zero] at h2
        linarith [hsize (a + b * v)]
    · refine ⟨(1, 0, 1), ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩, rfl, ?_⟩
      rintro ⟨u, v, φ⟩ ⟨⟨⟨hu, hv, -⟩, hn⟩, hφ⟩ a b ha hb hab
      simp only at hu hv hφ
      subst hφ
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add, mul_one, hab]
      refine ⟨⟨⟨by positivity, by positivity, zero_le_one, le_rfl⟩, ?_⟩, rfl⟩
      rintro (⟨-, h2⟩ | ⟨h1, h2⟩)
      · simp only at h2
        linarith [hsize (a + b * u)]
      · simp only [boxExchange, sub_self] at h1 h2
        have : a = 0 := by nlinarith [mul_nonneg hb hu]
        subst this
        rw [zero_add] at hab
        subst hab
        exact hn (Or.inr ⟨by show u = 0; linarith, by simpa [boxExchange] using h2⟩)
  set S := {p ∈ sourceDomain | p.2.2 = (k : ℝ × ℝ × ℝ).2.2} with hS
  set far : ℝ × ℝ × ℝ := (1 / 10, 1 / 10, (k : ℝ × ℝ × ℝ).2.2) with hfar
  have hfarm : far ∈ squareBox :=
    ⟨⟨by norm_num [hfar], by norm_num [hfar]⟩, ⟨by norm_num [hfar], by norm_num [hfar]⟩,
      by norm_num [hfar], k.2.1.2.2⟩
  have hfar8 : 8 ≤ max (toQuadrantFun far).1 (toQuadrantFun far).2.1 := by
    norm_num [hfar, toQuadrantFun]
  set K : ↥sourceDomain := ⟨_, notMem_arcs_of_far (toQuadrantFun_mem hfarm) hfar8⟩
  have hKS : (K : ℝ × ℝ × ℝ) ∈ S := ⟨K.2, rfl⟩
  have ho : o ∈ S := by
    refine ⟨⟨hob, ?_⟩, ho0⟩
    rintro hu
    have := hos ⟨k.2, rfl⟩ zero_le_one le_rfl (add_zero 1)
    rw [one_smul, zero_smul, add_zero] at this
    exact this.1.2 hu
  -- on it the new level is an end, hence constant
  have : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.1 (hos.isPathConnected ho).isConnected.isPreconnected
  let f : S → ℝ := fun p => (domainHomeomorph ⟨p, p.2.1⟩ : ℝ × ℝ × ℝ).2.2
  have hf : Continuous f := (continuous_snd.comp continuous_snd).comp
    (continuous_subtype_val.comp (domainHomeomorph.continuous.comp (by fun_prop)))
  have hval : ∀ p, f p = 0 ∨ f p = 1 := fun p =>
    (domainHomeomorph_mem_wall_iff ⟨p, p.2.1⟩ 2).2
      (show (p : ℝ × ℝ × ℝ).2.2 = 0 ∨ (p : ℝ × ℝ × ℝ).2.2 = 1 from p.2.2.symm ▸ hk)
  let g : S → Bool := fun p => decide (f p < 1 / 2)
  have hg : IsLocallyConstant g := by
    refine IsLocallyConstant.iff_continuous g |>.2 (continuous_bool_rng true |>.2 ⟨?_, ?_⟩)
    · have : g ⁻¹' {true} = f ⁻¹' Iic (1 / 4) := by
        ext p
        rcases hval p with h | h <;> simp only [g, mem_preimage, mem_singleton_iff, h, mem_Iic] <;>
          norm_num
      rw [this]
      exact isClosed_Iic.preimage hf
    · have : g ⁻¹' {true} = f ⁻¹' Iio (1 / 2) := by ext p; simp [g]
      rw [this]
      exact isOpen_Iio.preimage hf
  have hconst := hg.apply_eq_of_preconnectedSpace ⟨k, k.2, rfl⟩ ⟨K, hKS⟩
  have hKv : f ⟨K, hKS⟩ = (k : ℝ × ℝ × ℝ).2.2 := by
    show (domainHomeomorph K : ℝ × ℝ × ℝ).2.2 = far.2.2
    rw [coe_domainHomeomorph_of_far hfarm hfar8]
  have : f ⟨k, k.2, rfl⟩ = (k : ℝ × ℝ × ℝ).2.2 := by
    refine Eq.trans ?_ hKv
    rcases hval ⟨k, k.2, rfl⟩ with a | a <;> rcases hval ⟨K, hKS⟩ with b | b <;>
      simp [g, a, b] at hconst ⊢ <;> norm_num at hconst
  exact sub_eq_zero.2 this

/-- The angle by which the exterior identification moves the level. -/
def levelShift (x : ↥curvesᶜ) : ℝ :=
  if 0 ≤ ((x : ℂ × Circle).2 : ℂ).im then Real.pi * levelJump (planeFolding.fold x)
  else -(Real.pi * levelJump (planeFolding.fold x))

theorem abs_levelShift_le (x : ↥curvesᶜ) : |levelShift x| ≤ Real.pi := by
  have := mul_le_of_le_one_right Real.pi_pos.le (abs_levelJump_le (planeFolding.fold x))
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos] at this
  rw [levelShift]
  split_ifs
  · exact this
  · rwa [abs_neg]

theorem levelShift_sheet (σ : Fin 3 → Bool) (k : ↥sourceDomain) :
    levelShift (planeFolding.sheet σ k) = signed (σ 2) (Real.pi * levelJump k) := by
  obtain ⟨h0, h1⟩ := k.2.1.2.2
  rw [levelShift, planeFolding.fold_sheet]
  set φ := (k : ℝ × ℝ × ℝ).2.2
  by_cases hend : φ = 0 ∨ φ = 1
  · rw [levelJump_of_end hend]; simp [signed]
  rw [not_or] at hend
  have hs : 0 < Real.sin (Real.pi * φ) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (lt_of_le_of_ne h0 (Ne.symm hend.1)))
    (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne h1 hend.2))
  have him : (((planeFolding.sheet σ k : ↥curvesᶜ) : ℂ × Circle).2 : ℂ).im =
      Real.sin (signed (σ 2) (Real.pi * φ)) := by
    show (arcPoint (σ 2) φ : ℂ).im = _
    rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [him]
  cases σ 2
  · rw [if_pos (by simpa [signed] using hs.le)]
    rfl
  · rw [if_neg (by simpa [signed] using hs)]
    rfl

theorem continuous_levelShift : Continuous levelShift := by
  have hj : Continuous fun x : ↥curvesᶜ => Real.pi * levelJump (planeFolding.fold x) :=
    continuous_const.mul (continuous_levelJump.comp planeFolding.continuous_fold)
  refine continuous_if_le continuous_const (by fun_prop) hj.continuousOn hj.neg.continuousOn ?_
  intro x hx
  have hend : ((planeFolding.fold x : ↥sourceDomain) : ℝ × ℝ × ℝ).2.2 = 0 ∨
      ((planeFolding.fold x : ↥sourceDomain) : ℝ × ℝ × ℝ).2.2 = 1 := by
    show halfAngle (x : ℂ × Circle).2 = 0 ∨ halfAngle (x : ℂ × Circle).2 = 1
    have h := re_sq_add_im_sq (x : ℂ × Circle).2
    rw [← hx] at h
    rcases (mul_self_eq_one_iff.1 (by linarith : ((x : ℂ × Circle).2 : ℂ).re * _ = 1)) with e | e
    · exact Or.inl (by rw [halfAngle, e, Real.arccos_one, zero_div])
    · exact Or.inr (by rw [halfAngle, e, Real.arccos_neg_one, div_self Real.pi_pos.ne'])
  rw [levelJump_of_end hend]
  simp

theorem exteriorHomeomorph_snd (x : ↥curvesᶜ) :
    (exteriorHomeomorph x : Product).2 = (x : ℂ × Circle).2 * Circle.exp (levelShift x) := by
  obtain ⟨σ, hσ⟩ := planeFolding.exists_sheet x
  set k := planeFolding.fold x
  rw [← hσ, exteriorHomeomorph_sheet, levelShift_sheet]
  show arcPoint (σ 2) (domainHomeomorph k : ℝ × ℝ × ℝ).2.2 =
    arcPoint (σ 2) (k : ℝ × ℝ × ℝ).2.2 * _
  rw [arcPoint, arcPoint, ← Circle.exp_add, levelJump]
  congr 1
  cases σ 2 <;> simp [signed] <;> ring

/-- The covering of the handle of degree `m`. -/
def coverMap {X : Type*} (m : ℕ) (x : X × Circle) : X × Circle := (x.1, x.2 ^ m)

theorem continuous_coverMap {X : Type*} [TopologicalSpace X] (m : ℕ) :
    Continuous (coverMap (X := X) m) := by unfold coverMap; fun_prop

/-- The ellipse of a ring: the first for the rings of even number. -/
def ringIndex (k : ℤ) : Fin 2 := if Even k then 0 else 1

/-- The angle of a point of a tube of a ring from the middle level of the ring. -/
def ringAlpha (k : ℤ) (q : Circle × ℂ) : ℝ :=
  if Even k then 3 * Real.pi / 4 * ((1 + q.2.re) * (q.1 : ℂ).im)
  else -(3 * Real.pi / 4 * ((1 + q.2.re) * (q.1 : ℂ).im))

/-- The tube of a ring in the cover of degree `m`. -/
def liftTube (m : ℕ) (k : ℤ) (q : Circle × ℂ) : ℂ × Circle :=
  ((tube (ringIndex k) q).1, Circle.exp ((Real.pi * k + ringAlpha k q) / m))

/-- The circle of a ring in the product. -/
def liftCore (m : ℕ) (k : ℤ) (z : Circle) : Product :=
  ((core (ringIndex k) z).1, Circle.exp (Real.pi * k / m))

/-- The necklace. -/
def liftCurves (m : ℕ) : Set (ℂ × Circle) := coverMap m ⁻¹' curves

/-- The horizontal circles. -/
def liftCores (m : ℕ) : Set Product := coverMap m ⁻¹' cores

theorem exp_pi_mul_int (k : ℤ) :
    Circle.exp (Real.pi * k) = if Even k then 1 else Circle.exp Real.pi := by
  split_ifs with h
  · obtain ⟨l, rfl⟩ := h
    exact Circle.exp_eq_one.2 ⟨l, by push_cast; ring⟩
  · obtain ⟨l, rfl⟩ := Int.not_even_iff_odd.1 h
    exact Circle.exp_eq_exp.2 ⟨l, by push_cast; ring⟩

theorem ringIndex_of_even {k : ℤ} (h : Even k) : ringIndex k = 0 := if_pos h

theorem ringIndex_of_odd {k : ℤ} (h : Odd k) : ringIndex k = 1 :=
  if_neg (Int.not_even_iff_odd.2 h)

theorem exp_ringAngle (k : ℤ) (q : Circle × ℂ) :
    Circle.exp (Real.pi * k + ringAlpha k q) = (tube (ringIndex k) q).2 := by
  rw [Circle.exp_add, exp_pi_mul_int, ringAlpha, ringIndex]
  split_ifs with h
  · simp [tube, firstTube]
  · simp [tube, firstTube, exchange, Circle.exp_neg]

theorem core_snd (k : ℤ) (z : Circle) : (core (ringIndex k) z).2 = Circle.exp (Real.pi * k) := by
  rw [exp_pi_mul_int, ringIndex]
  split_ifs with h
  · simp [core, firstCore]
  · simp [core, firstCore, exchangeProduct]

variable (m : ℕ) [NeZero m]

theorem exp_div_pow (x : ℝ) : Circle.exp (x / m) ^ m = Circle.exp x := by
  rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne m))]

theorem coverMap_liftTube (k : ℤ) (q : Circle × ℂ) :
    coverMap m (liftTube m k q) = tube (ringIndex k) q :=
  Prod.ext rfl (by simp only [coverMap, liftTube]; rw [exp_div_pow, exp_ringAngle])

theorem coverMap_liftCore (k : ℤ) (z : Circle) :
    coverMap m (liftCore m k z) = core (ringIndex k) z :=
  Prod.ext rfl (by simp only [coverMap, liftCore]; rw [exp_div_pow, core_snd])

/-- Lifting an angle over a point. -/
theorem exists_lift_angle {t : Circle} {β : ℝ} (h : t ^ m = Circle.exp β) :
    ∃ l : ℤ, t = Circle.exp ((β + 2 * Real.pi * l) / m) := by
  obtain ⟨x, rfl⟩ : ∃ x, Circle.exp x = t := ⟨(t : ℂ).arg, Circle.exp_arg t⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul] at h
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h
  refine ⟨l, congrArg _ ?_⟩
  rw [eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne m) : (m : ℝ) ≠ 0)]
  linear_combination hl

theorem mem_liftCurves_iff (x : ℂ × Circle) :
    x ∈ liftCurves m ↔ ∃ k z, liftTube m k (z, 0) = x := by
  constructor
  · intro h
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 (h : coverMap m x ∈ curves)
    obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℤ, ringIndex k₀ = i := by
      fin_cases i
      exacts [⟨0, ringIndex_of_even Even.zero⟩, ⟨1, ringIndex_of_odd odd_one⟩]
    have hz' : tube (ringIndex k₀) (z, 0) = (x.1, x.2 ^ m) := hz
    have h1 : (tube (ringIndex k₀) (z, 0)).1 = x.1 := by rw [hz']
    have h2 : (tube (ringIndex k₀) (z, 0)).2 = x.2 ^ m := by rw [hz']
    rw [← exp_ringAngle] at h2
    obtain ⟨l, hl⟩ := exists_lift_angle m h2.symm
    refine ⟨k₀ + 2 * l, z, ?_⟩
    have he : Even (k₀ + 2 * l) ↔ Even k₀ := by simp [Int.even_add]
    refine Prod.ext ?_ ?_
    · simp only [liftTube, ringIndex, he]
      exact h1
    · simp only [liftTube, ringAlpha, he]
      rw [hl, ringAlpha]
      push_cast
      ring_nf
  · rintro ⟨k, z, rfl⟩
    show coverMap m _ ∈ curves
    rw [coverMap_liftTube]
    exact mem_iUnion.2 ⟨_, z, rfl⟩

theorem mem_liftCores_iff (p : Product) : p ∈ liftCores m ↔ ∃ k z, liftCore m k z = p := by
  constructor
  · intro h
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 (h : coverMap m p ∈ cores)
    obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℤ, ringIndex k₀ = i := by
      fin_cases i
      exacts [⟨0, ringIndex_of_even Even.zero⟩, ⟨1, ringIndex_of_odd odd_one⟩]
    have hz' : core (ringIndex k₀) z = (p.1, p.2 ^ m) := hz
    have h1 : (core (ringIndex k₀) z).1 = p.1 := by rw [hz']
    have h2 : (core (ringIndex k₀) z).2 = p.2 ^ m := by rw [hz']
    rw [core_snd] at h2
    obtain ⟨l, hl⟩ := exists_lift_angle m h2.symm
    have he : Even (k₀ + 2 * l) ↔ Even k₀ := by simp [Int.even_add]
    refine ⟨k₀ + 2 * l, z, Prod.ext ?_ ?_⟩
    · simp only [liftCore, ringIndex, he]
      exact h1
    · simp only [liftCore]
      rw [hl]
      push_cast
      ring_nf
  · rintro ⟨k, z, rfl⟩
    show coverMap m _ ∈ cores
    rw [coverMap_liftCore]
    exact mem_iUnion.2 ⟨_, z, rfl⟩

theorem coverMap_exterior (y : ↥curvesᶜ) {t : Circle} (ht : t ^ m = (y : ℂ × Circle).2) :
    coverMap m ((exteriorHomeomorph y : Product).1, t * Circle.exp (levelShift y / m)) =
      (exteriorHomeomorph y : Product) :=
  Prod.ext rfl (by simp only [coverMap]; rw [mul_pow, exp_div_pow, ht, exteriorHomeomorph_snd])

theorem coverMap_exterior_symm (c : ↥coresᶜ) {t : Circle} (ht : t ^ m = (c : Product).2) :
    coverMap m ((exteriorHomeomorph.symm c : ℂ × Circle).1,
        t * Circle.exp (-(levelShift (exteriorHomeomorph.symm c) / m))) =
      (exteriorHomeomorph.symm c : ℂ × Circle) := by
  refine Prod.ext rfl ?_
  simp only [coverMap]
  have e := exteriorHomeomorph_snd (exteriorHomeomorph.symm c)
  rw [Homeomorph.apply_symm_apply] at e
  rw [mul_pow, ← neg_div, exp_div_pow, ht, e, mul_assoc, ← Circle.exp_add, add_neg_cancel,
    Circle.exp_zero, mul_one]

/-- The point of the handle under a point of the cover. -/
def handlePoint (x : ↥(liftCurves m)ᶜ) : ↥curvesᶜ := ⟨coverMap m x.1, x.2⟩

/-- The point of the product under a point of the cover. -/
def productPoint (p : ↥(liftCores m)ᶜ) : ↥coresᶜ := ⟨coverMap m p.1, p.2⟩

omit [NeZero m] in
theorem continuous_handlePoint : Continuous (handlePoint m) :=
  ((continuous_coverMap m).comp continuous_subtype_val).subtype_mk _

omit [NeZero m] in
theorem continuous_productPoint : Continuous (productPoint m) :=
  ((continuous_coverMap m).comp continuous_subtype_val).subtype_mk _

/-- The identification of the complements in the cover of degree `m`. -/
def liftExterior : ↥(liftCurves m)ᶜ ≃ₜ ↥(liftCores m)ᶜ where
  toFun x :=
    ⟨((exteriorHomeomorph (handlePoint m x) : Product).1,
      (x : ℂ × Circle).2 * Circle.exp (levelShift (handlePoint m x) / m)), fun h =>
      (exteriorHomeomorph (handlePoint m x)).2
        (coverMap_exterior m (handlePoint m x) (t := (x : ℂ × Circle).2) rfl ▸ h)⟩
  invFun p :=
    ⟨((exteriorHomeomorph.symm (productPoint m p) : ℂ × Circle).1, (p : Product).2 *
        Circle.exp (-(levelShift (exteriorHomeomorph.symm (productPoint m p)) / m))), fun h =>
      (exteriorHomeomorph.symm (productPoint m p)).2
        (coverMap_exterior_symm m (productPoint m p) (t := (p : Product).2) rfl ▸ h)⟩
  left_inv x := by
    refine Subtype.ext ?_
    have e : ∀ h, productPoint m ⟨((exteriorHomeomorph (handlePoint m x) : Product).1,
        (x : ℂ × Circle).2 * Circle.exp (levelShift (handlePoint m x) / m)), h⟩ =
        exteriorHomeomorph (handlePoint m x) := fun h =>
      Subtype.ext (coverMap_exterior m (handlePoint m x) rfl)
    simp only [e, Homeomorph.symm_apply_apply]
    refine Prod.ext rfl ?_
    simp only
    rw [mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
  right_inv p := by
    refine Subtype.ext ?_
    have e : ∀ h, handlePoint m ⟨((exteriorHomeomorph.symm (productPoint m p) : ℂ × Circle).1,
        (p : Product).2 *
          Circle.exp (-(levelShift (exteriorHomeomorph.symm (productPoint m p)) / m))), h⟩ =
        exteriorHomeomorph.symm (productPoint m p) := fun h =>
      Subtype.ext (coverMap_exterior_symm m (productPoint m p) rfl)
    simp only [e, Homeomorph.apply_symm_apply]
    refine Prod.ext rfl ?_
    simp only
    rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
  continuous_toFun :=
    ((continuous_fst.comp (continuous_subtype_val.comp
      (exteriorHomeomorph.continuous.comp (continuous_handlePoint m)))).prodMk
        ((continuous_snd.comp continuous_subtype_val).mul
          (Circle.exp.continuous.comp
            ((continuous_levelShift.comp (continuous_handlePoint m)).div_const _)))).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp (continuous_subtype_val.comp
      (exteriorHomeomorph.symm.continuous.comp (continuous_productPoint m)))).prodMk
      ((continuous_snd.comp continuous_subtype_val).mul
        (Circle.exp.continuous.comp ((continuous_levelShift.comp (exteriorHomeomorph.symm.continuous.comp
          (continuous_productPoint m))).div_const _).neg))).subtype_mk _

/-- The angle of the image of a point of the tube of a ring from the level of its circle. -/
def ringBend (k : ℤ) (q : Circle × ℂ) (h : tube (ringIndex k) q ∈ curvesᶜ) : ℝ :=
  ringAlpha k q + levelShift ⟨_, h⟩

theorem exp_ringBend (k : ℤ) (q : Circle × ℂ) (h : tube (ringIndex k) q ∈ curvesᶜ) :
    Circle.exp (Real.pi * k) * Circle.exp (ringBend k q h) =
      (exteriorHomeomorph ⟨_, h⟩ : Product).2 := by
  rw [exteriorHomeomorph_snd, ringBend, Circle.exp_add, ← mul_assoc, ← Circle.exp_add,
    exp_ringAngle]

theorem abs_ringBend_le (k : ℤ) {q : Circle × ℂ} (hq : q.2 ≠ 0) (hq' : ‖q.2‖ ≤ 1 / 40)
    (h : tube (ringIndex k) q ∈ curvesᶜ) : |ringBend k q h| ≤ Real.pi := by
  obtain ⟨z, v⟩ := q
  obtain ⟨w, r, hr, rfl⟩ : ∃ (w : Circle) (r : ℝ), 0 < r ∧ v = r * w :=
    ⟨Circle.exp v.arg, ‖v‖, norm_pos_iff.2 hq, by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  have hr' : r ≤ 1 / 40 := by
    simpa [Circle.norm_coe, abs_of_pos hr] using hq'
  obtain ⟨σ, h0, h1, h2⟩ := exists_signs (z : ℂ).re (w : ℂ).im (z : ℂ).im
  obtain ⟨hk, -⟩ := tubePoint_spec z w hr hr' (ringIndex k)
  have e : (⟨_, h⟩ : ↥curvesᶜ) = planeFolding.sheet (signFlip (ringIndex k) σ) ⟨_, hk⟩ :=
    Subtype.ext (tube_eq_planeSheet h0 h1 h2 (ringIndex k))
  set φ := 3 / 4 * (1 + r * (w : ℂ).re) * |(z : ℂ).im| with hφ
  have hα : 3 * Real.pi / 4 * ((1 + ((r : ℂ) * w).re) * (z : ℂ).im) =
      signed (σ 2) (Real.pi * φ) := by
    conv_lhs => rw [← signed_abs h2]
    rw [Complex.re_ofReal_mul, hφ]
    cases σ 2 <;> simp [signed] <;> ring
  rw [ringBend, e, levelShift_sheet, levelJump, ringAlpha]
  obtain ⟨g0, g1⟩ := (domainHomeomorph ⟨_, hk⟩).2.1.2.2.2
  set ψ := (domainHomeomorph ⟨_, hk⟩ : ℝ × ℝ × ℝ).2.2
  have key : ∀ x : ℝ, |x| ≤ 1 → |signed (σ 2) (Real.pi * x)| ≤ Real.pi := fun x hx => by
    rw [abs_signed, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le hx
  by_cases he : Even k
  · rw [if_pos he, hα]
    simp only [ringIndex_of_even he]
    show |signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (ψ - φ))| ≤ _
    rw [show signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (ψ - φ)) =
      signed (σ 2) (Real.pi * ψ) by cases σ 2 <;> simp [signed] <;> ring]
    exact key ψ (abs_le.2 ⟨by linarith, g1⟩)
  · rw [if_neg he, hα]
    simp only [ringIndex_of_odd (Int.not_even_iff_odd.1 he)]
    show |-signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (ψ - (1 - φ)))| ≤ _
    rw [show -signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (ψ - (1 - φ))) =
      signed (σ 2) (Real.pi * (ψ - 1)) by cases σ 2 <;> simp [signed] <;> ring]
    exact key (ψ - 1) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A point of a tube of a ring goes to the level of the ring, bent. -/
theorem liftExterior_liftTube (k : ℤ) (q : Circle × ℂ)
    (h : liftTube m k q ∈ (liftCurves m)ᶜ) (h' : tube (ringIndex k) q ∈ curvesᶜ) :
    (liftExterior m ⟨_, h⟩ : Product) = ((exteriorHomeomorph ⟨_, h'⟩ : Product).1,
      Circle.exp ((Real.pi * k + ringBend k q h') / m)) := by
  have e : (⟨coverMap m (liftTube m k q), h⟩ : ↥curvesᶜ) = ⟨_, h'⟩ :=
    Subtype.ext (coverMap_liftTube m k q)
  show ((exteriorHomeomorph ⟨coverMap m (liftTube m k q), h⟩ : Product).1,
    (liftTube m k q).2 * Circle.exp (levelShift ⟨coverMap m (liftTube m k q), h⟩ / m)) = _
  rw [e]
  refine Prod.ext rfl ?_
  show Circle.exp ((Real.pi * k + ringAlpha k q) / m) * _ = _
  rw [← Circle.exp_add, ringBend]
  ring_nf

/-- Thin tubes go near the cores. -/
theorem exists_forall_tube_mem (i : Fin 2) {U : Set Product} (hU : IsOpen U)
    (hc : range (core i) ⊆ U) :
    ∃ ε > 0, ε ≤ 1 / 40 ∧ ∀ q : Circle × ℂ, q.2 ≠ 0 → ‖q.2‖ < ε →
      ∃ h : tube i q ∈ curvesᶜ, (exteriorHomeomorph ⟨_, h⟩ : Product) ∈ U := by
  set B := closedBall (0 : ℂ) (1 / 40)
  let f : B × Circle → Product := fun p => solid i (p.2, p.1)
  have hf : Continuous f := (continuousOn_solid i).comp_continuous (by fun_prop)
    fun p => ⟨mem_univ _, p.1.2⟩
  have h0 : ∀ z : Circle, ((⟨0, mem_closedBall_self (by norm_num)⟩ : B), z) ∈ f ⁻¹' U :=
    fun z => hc (filling.range_core i ▸ ⟨z, rfl⟩)
  have hev := IsCompact.eventually_forall_of_forall_eventually (X := B)
    (P := fun y z => f (y, z) ∈ U) (x₀ := ⟨0, mem_closedBall_self (by norm_num)⟩)
    (isCompact_univ (X := Circle)) fun z _ => (hU.preimage hf).mem_nhds (h0 z)
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε (1 / 40), lt_min hε (by norm_num), min_le_right _ _, fun q hq hlt => ?_⟩
  obtain ⟨z, v⟩ := q
  simp only at hq hlt
  have hn : ‖((‖v‖ : ℂ) * z)‖ = ‖v‖ := by simp [Circle.norm_coe]
  have hle : ‖v‖ ≤ 1 / 40 := hlt.le.trans (min_le_right _ _)
  obtain ⟨h, e⟩ := filling.gluing i z (Circle.exp v.arg) ‖v‖ (norm_pos_iff.2 hq) hle
  have ev : (‖v‖ : ℂ) * (Circle.exp v.arg : ℂ) = v := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have h' : tube i (z, v) ∈ curvesᶜ := by rw [← ev]; exact h
  refine ⟨h', ?_⟩
  rw [show (⟨_, h'⟩ : ↥curvesᶜ) = ⟨_, h⟩ from
    Subtype.ext (congrArg (fun u => tube i (z, u)) ev.symm)]
  refine Eq.subst (motive := (· ∈ U)) e.symm ?_
  refine hεU (y := ⟨_, mem_closedBall_zero_iff.2 (hn.le.trans hle)⟩) ?_ _ (mem_univ _)
  rw [Subtype.dist_eq, dist_zero_right, hn]
  exact hlt.trans_le (min_le_left _ _)

/-- The coordinate of the torus across a ring. -/
def crossCoord (i : Fin 2) (p : Product) : Circle := ![p.1.1.1, p.1.1.2] i

/-- The coordinate of the torus along a ring. -/
def alongCoord (i : Fin 2) (p : Product) : Circle := ![p.1.1.2, p.1.1.1] i

theorem crossCoord_core (i : Fin 2) (z : Circle) : crossCoord i (core i z) = Circle.exp Real.pi := by
  fin_cases i <;> rfl

theorem alongCoord_core (i : Fin 2) (z : Circle) : alongCoord i (core i z) = z := by
  fin_cases i <;> rfl

theorem continuous_crossCoord (i : Fin 2) : Continuous (crossCoord i) := by
  fin_cases i
  · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  · exact continuous_snd.comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_alongCoord (i : Fin 2) : Continuous (alongCoord i) := by
  fin_cases i
  · exact continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)

/-- The middle of a solid torus runs along the core in the sense of its parameter. -/
theorem solid_zero_spec (i : Fin 2) (w : Circle) :
    ∃ u : Circle, solid i (w, 0) = core i u ∧ (u : ℂ) ≠ -(w : ℂ) := by
  obtain ⟨σ, -, h1, -⟩ := exists_signs 0 (w : ℂ).im 0
  refine ⟨_, solid_zero i h1, fun e => ?_⟩
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp only [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.neg_re, Complex.neg_im] at hre him
  obtain ⟨c0, c1⟩ := coreHeight_mem w
  have hs : 0 ≤ Real.sin (Real.pi * coreHeight w) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (mul_le_of_le_one_right Real.pi_pos.le c1)
  have hzero : (w : ℂ).im = 0 := by
    cases hb : σ 1 <;> simp [hb, signed] at h1 him <;> linarith
  have hd : diamondNorm w = |(w : ℂ).re| := by rw [diamondNorm, hzero]; simp
  have h := re_sq_add_im_sq w
  rw [hzero] at h
  rcases (mul_self_eq_one_iff.1 (by linarith : (w : ℂ).re * (w : ℂ).re = 1)) with e' | e' <;>
    · rw [e'] at hre
      rw [coreHeight, acrossAngle, hd, e'] at hre
      cases hb : σ 1 <;> norm_num [hb, signed] at hre

/-- In the images of the tubes the coordinate across a core follows the real part of the
parameter of the ellipse, and the level the imaginary part, with the sign of the ring. -/
theorem image_tube_signs (k : ℤ) {q : Circle × ℂ} (hq : q.2 ≠ 0) (hq' : ‖q.2‖ ≤ 1 / 40)
    (h : tube (ringIndex k) q ∈ curvesᶜ) :
    0 ≤ (crossCoord (ringIndex k) (exteriorHomeomorph ⟨_, h⟩) : ℂ).im * (q.1 : ℂ).re ∧
      0 ≤ (if Even k then ringBend k q h else -ringBend k q h) * (q.1 : ℂ).im := by
  obtain ⟨z, v⟩ := q
  obtain ⟨w, r, hr, rfl⟩ : ∃ (w : Circle) (r : ℝ), 0 < r ∧ v = r * w :=
    ⟨Circle.exp v.arg, ‖v‖, norm_pos_iff.2 hq, by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  have hr' : r ≤ 1 / 40 := by simpa [Circle.norm_coe, abs_of_pos hr] using hq'
  obtain ⟨σ, h0, h1, h2⟩ := exists_signs (z : ℂ).re (w : ℂ).im (z : ℂ).im
  obtain ⟨hk, -⟩ := tubePoint_spec z w hr hr' (ringIndex k)
  set K : ↥sourceDomain := ⟨_, hk⟩ with hK
  have e : (⟨_, h⟩ : ↥curvesᶜ) = planeFolding.sheet (signFlip (ringIndex k) σ) K :=
    Subtype.ext (tube_eq_planeSheet h0 h1 h2 (ringIndex k))
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -, g0, g1⟩ := (domainHomeomorph K).2.1
  set φ := 3 / 4 * (1 + r * (w : ℂ).re) * |(z : ℂ).im| with hφ
  have hα : 3 * Real.pi / 4 * ((1 + ((r : ℂ) * w).re) * (z : ℂ).im) =
      signed (σ 2) (Real.pi * φ) := by
    conv_lhs => rw [← signed_abs h2]
    rw [Complex.re_ofReal_mul, hφ]
    cases σ 2 <;> simp [signed] <;> ring
  have key : ∀ (b : Bool) (x y : ℝ), 0 ≤ x → (if b then y ≤ 0 else 0 ≤ y) →
      0 ≤ signed b x * y := fun b x y hx hy => by
    cases b
    · exact mul_nonneg hx hy
    · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [signed] using hx) hy
  have him : ∀ (b : Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      (arcPoint b x : ℂ).im = signed b (Real.sin (Real.pi * x)) ∧ 0 ≤ Real.sin (Real.pi * x) :=
    fun b x hx => by
      refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
        (mul_le_of_le_one_right Real.pi_pos.le hx.2)⟩
      rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      cases b <;> simp [signed]
  rw [ringBend, e, levelShift_sheet, levelJump, ringAlpha, exteriorHomeomorph_sheet]
  by_cases he : Even k
  · rw [if_pos he, if_pos he, hα]
    simp only [hK, ringIndex_of_even he] at *
    refine ⟨?_, ?_⟩
    · show 0 ≤ (arcPoint (σ 0) _ : ℂ).im * (z : ℂ).re
      obtain ⟨e1, e2⟩ := him (σ 0) _ ⟨a0, a1⟩
      rw [e1]
      exact key _ _ _ e2 h0
    · show 0 ≤ (signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (_ - φ))) * (z : ℂ).im
      rw [show ∀ x, signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (x - φ)) =
        signed (σ 2) (Real.pi * x) from fun x => by cases σ 2 <;> simp [signed] <;> ring]
      exact key _ _ _ (mul_nonneg Real.pi_pos.le g0) h2
  · rw [if_neg he, if_neg he, hα]
    simp only [hK, ringIndex_of_odd (Int.not_even_iff_odd.1 he)] at *
    refine ⟨?_, ?_⟩
    · show 0 ≤ (arcPoint (σ 0) _ : ℂ).im * (z : ℂ).re
      obtain ⟨e1, e2⟩ := him (σ 0) _ ⟨b0, b1⟩
      rw [e1]
      exact key _ _ _ e2 h0
    · show 0 ≤ (-(-signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (_ - (1 - φ))))) *
        (z : ℂ).im
      rw [show ∀ x, -(-signed (σ 2) (Real.pi * φ) + signed (σ 2) (Real.pi * (x - (1 - φ)))) =
        signed (σ 2) (Real.pi * (1 - x)) from fun x => by cases σ 2 <;> simp [signed] <;> ring]
      exact key _ _ _ (mul_nonneg Real.pi_pos.le (by linarith)) h2

theorem continuous_liftTube (m : ℕ) (k : ℤ) : Continuous (liftTube m k) :=
  (continuous_fst.comp (continuous_tube _)).prodMk
    (Circle.exp.continuous.comp ((continuous_const.add (by unfold ringAlpha; split_ifs <;> fun_prop)
      ).div_const _))

/-- Near the necklace the tubes of the rings are disjoint and injective. -/
theorem liftTube_eq_iff {k l : ℤ} {p q : Circle × ℂ} (hp : ‖p.2‖ ≤ 1 / 40)
    (hq : ‖q.2‖ ≤ 1 / 40) :
    liftTube m k p = liftTube m l q ↔ p = q ∧ (k : ZMod (2 * m)) = l := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  constructor
  · intro e
    have e' := congrArg (coverMap m) e
    rw [coverMap_liftTube, coverMap_liftTube] at e'
    have hi : ringIndex k = ringIndex l := by
      have d : ∀ a b : Circle × ℂ, ‖a.2‖ ≤ 1 / 40 → ‖b.2‖ ≤ 1 / 40 → tube 0 a ≠ tube 1 b :=
        fun a b ha hb => tube_zero_ne_tube_one (by linarith) (by linarith)
      generalize ringIndex k = i at e' ⊢
      generalize ringIndex l = j at e' ⊢
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd e' (d p q hp hq), absurd e'.symm (d q p hq hp), rfl]
    rw [hi] at e'
    have hpq : p = q := injOn_tube _ ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩
      ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩ e'
    refine ⟨hpq, ?_⟩
    have he : Even k ↔ Even l := by
      constructor <;> intro h <;> by_contra h'
      · simp [ringIndex, h, h'] at hi
      · simp [ringIndex, h, h'] at hi
    have h2 : Circle.exp ((Real.pi * k + ringAlpha k p) / m) =
        Circle.exp ((Real.pi * l + ringAlpha l q) / m) := congrArg Prod.snd e
    have hα : ringAlpha k p = ringAlpha l q := by rw [hpq, ringAlpha, ringAlpha]; simp only [he]
    obtain ⟨t, ht⟩ := Circle.exp_eq_exp.1 h2
    rw [hα] at ht
    field_simp at ht
    have : (k : ℝ) = l + 2 * m * t := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination ht)
    have hk : k = l + 2 * m * t := by exact_mod_cast this
    have h0 : ((2 * (m : ℤ)) : ZMod (2 * m)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * m)
    rw [hk]
    push_cast
    push_cast at h0
    rw [h0, zero_mul, add_zero]
  · rintro ⟨rfl, hkl⟩
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k l (2 * m)).1 hkl
    have hl : l = k + 2 * m * t := by push_cast at ht; linarith
    have he : Even l ↔ Even k := by simp [hl, Int.even_add, mul_assoc]
    refine Prod.ext ?_ ?_
    · simp only [liftTube, ringIndex, he]
    · simp only [liftTube, ringAlpha, he]
      refine Circle.exp_eq_exp.2 ⟨-t, ?_⟩
      rw [hl]
      push_cast
      field_simp
      ring

/-- Near the puncture the lifted identification is the identity of the coordinates. -/
theorem liftExterior_endCoord {p : ℂ} (hp : p ≠ 0) (hs : ‖p‖ < 1 / 100) (ζ : Circle) :
    ∃ (h : (endCoord p, ζ) ∈ (liftCurves m)ᶜ)
      (h' : (Circle.exp (Real.pi * p.re), Circle.exp (Real.pi * p.im)) ≠ (1 : Circle × Circle)),
      (liftExterior m ⟨_, h⟩ : Product) = (⟨_, h'⟩, ζ) := by
  obtain ⟨h, h', e⟩ := exteriorHomeomorph_endCoord hp hs (ζ ^ m)
  refine ⟨h, h', ?_⟩
  have hshift : levelShift ⟨_, h⟩ = 0 := by
    have := exteriorHomeomorph_snd ⟨_, h⟩
    rw [e, left_eq_mul, Circle.exp_eq_one] at this
    obtain ⟨l, hl⟩ := this
    obtain ⟨a, b⟩ := abs_le.1 (abs_levelShift_le ⟨_, h⟩)
    rw [hl] at a b ⊢
    have l0 : (-1 : ℝ) < l := by nlinarith [Real.pi_pos]
    have l1 : (l : ℝ) < 1 := by nlinarith [Real.pi_pos]
    obtain rfl : l = 0 := by
      have : (-1 : ℤ) < l := by exact_mod_cast l0
      have : l < (1 : ℤ) := by exact_mod_cast l1
      omega
    simp
  show ((exteriorHomeomorph ⟨(endCoord p, ζ ^ m), h⟩ : Product).1,
    ζ * Circle.exp (levelShift ⟨(endCoord p, ζ ^ m), h⟩ / m)) = _
  rw [e, hshift, zero_div, Circle.exp_zero, mul_one]

end Canon.SeifertHandle

end

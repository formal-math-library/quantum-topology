/-
Tests for the juxtaposition of classes of Whitney disks.
-/
import Canon.FloerAnalysis.Juxtaposition
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk.Sanity
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.HeegaardFloer.HeightDisk
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# Tests for `FloerAnalysis.juxtapose`

* The link to the disks spliced on the square: read on the square, juxtaposition is composition
  of paths of arcs from the second subset to the first, the first class first.
* Values: the centre of the first disk is taken at `-i / √2`, that of the second at `i / √2`,
  and the whole real diameter goes to the middle point; in the circle the class that winds once,
  juxtaposed with itself, is neither the constant class nor the winding class.
* Value: for loops read through the height it is the disk of the composed loop, the first first.
* Values: in the plane and in a symmetric square two classes with the same ends give, the second
  reversed, a class that is not constant.
* Properties: juxtaposition is associative, the constant classes are units and the reflection in
  the real axis gives inverses; it commutes with continuous maps; in a symmetric product it
  juxtaposes products of disks factor by factor, and it adds multiplicities and Maslov indices, as
  the source's additive assignments ask; the periodic classes at a point form a subgroup.
* Non-example: the disks juxtaposed in the other order have the wrong value at `-i`.
-/

namespace FloerAnalysis

namespace JuxtapositionSanity

open Complex Metric Set Filter Topology HeegaardFloer

open scoped Real unitInterval ComplexConjugate

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z w : X}

/-! ### Composition of paths of arcs -/

/-- On the square the lower half map doubles the height. -/
theorem lowerHalf_strip {t t' : I} (s : I) (h : (t' : ℝ) = 2 * t) :
    lowerHalf (WhitneyPath.strip (t, s)) = WhitneyPath.strip (t', s) := by
  have e : π * ((t' : ℝ) - 1 / 2) = 2 * (π * ((t : ℝ) - 1 / 2)) + π / 2 := by rw [h]; ring
  refine Subtype.ext ?_
  rw [coe_lowerHalf, WhitneyPath.coe_strip, WhitneyPath.coe_strip, e, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, Real.sin_two_mul, Real.cos_two_mul']
  have := Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))
  refine Complex.ext ?_ ?_ <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;> nlinarith

/-- On the square the upper half map doubles the height above the diameter. -/
theorem upperHalf_strip {t t' : I} (s : I) (h : (t' : ℝ) = 2 * t - 1) :
    upperHalf (WhitneyPath.strip (t, s)) = WhitneyPath.strip (t', s) := by
  have e : π * ((t' : ℝ) - 1 / 2) = 2 * (π * ((t : ℝ) - 1 / 2)) - π / 2 := by rw [h]; ring
  refine Subtype.ext ?_
  rw [coe_upperHalf, WhitneyPath.coe_strip, WhitneyPath.coe_strip, e, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two, Real.sin_two_mul, Real.cos_two_mul']
  have := Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))
  refine Complex.ext ?_ ?_ <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;> nlinarith

/-- The link. The juxtaposed disk is the disk spliced on the square. -/
theorem juxtaposeDisk_eq_splice (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) :
    juxtaposeDisk u v = (WhitneyPath.splice u v hx hy hz).1 := by
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨⟨t, s⟩, rfl⟩ := WhitneyPath.surjective_strip p
  have him : (WhitneyPath.strip (t, s) : ℂ).im = Real.sin (π * ((t : ℝ) - 1 / 2)) := by
    rw [WhitneyPath.coe_strip]
  have ht0 := t.2.1
  have ht1 := t.2.2
  change (if (WhitneyPath.strip (t, s) : ℂ).im ≤ 0 then u.1 (lowerHalf (WhitneyPath.strip (t, s)))
    else v.1 (upperHalf (WhitneyPath.strip (t, s)))) = _
  by_cases h : (t : ℝ) ≤ 1 / 2
  · have hle : (WhitneyPath.strip (t, s) : ℂ).im ≤ 0 := by
      rw [him]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    rw [if_pos hle, WhitneyPath.splice_lower u v t s ⟨2 * (t : ℝ), by constructor <;> linarith⟩ rfl,
      lowerHalf_strip s (t' := ⟨2 * (t : ℝ), by constructor <;> linarith⟩) rfl]
  · have hlt : ¬ (WhitneyPath.strip (t, s) : ℂ).im ≤ 0 := by
      rw [him, not_le]
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, not_le.1 h])
        (by nlinarith [Real.pi_pos])
    rw [if_neg hlt,
      WhitneyPath.splice_upper u v t s ⟨2 * (t : ℝ) - 1, by constructor <;> linarith⟩ rfl,
      upperHalf_strip s (t' := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith⟩) rfl]

/-- The link. On classes juxtaposition is the composition of paths of arcs, the first class
first. -/
theorem classEquiv_juxtapose (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z) :
    WhitneyPath.classEquiv hx hz (juxtapose φ ψ) =
      Path.Homotopic.Quotient.trans (WhitneyPath.classEquiv hx hy φ)
        (WhitneyPath.classEquiv hy hz ψ) := by
  obtain ⟨u, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, rfl⟩ := Quot.exists_rep ψ
  refine Eq.trans ?_ (WhitneyPath.classEquiv_splice u v)
  exact congrArg (fun d => WhitneyPath.classEquiv hx hz (Quot.mk _ d))
    (Subtype.ext (juxtaposeDisk_eq_splice hx hy hz u v))

/-- The link. Juxtaposition agrees with the splicing of the tests of Whitney classes. -/
theorem juxtapose_eq_spliceClass (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z) :
    juxtapose φ ψ = spliceClass hx hy hz φ ψ :=
  (WhitneyPath.classEquiv hx hz).eq_symm_apply.2 (classEquiv_juxtapose hx hy hz φ ψ)

/-! ### The algebraic structure -/

/-- Property. Juxtaposition is associative. -/
theorem juxtapose_assoc (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z)
    (χ : WhitneyClass Tα Tβ z w) :
    juxtapose (juxtapose φ ψ) χ = juxtapose φ (juxtapose ψ χ) := by
  obtain ⟨u, hu⟩ := Quot.exists_rep φ
  obtain ⟨v, hv⟩ := Quot.exists_rep χ
  have hxy := u.2.mem_inter
  have hzw := v.2.mem_inter
  simp only [juxtapose_eq_spliceClass hxy.1 hxy.2 hzw.1,
    juxtapose_eq_spliceClass hxy.1 hzw.1 hzw.2, juxtapose_eq_spliceClass hxy.1 hxy.2 hzw.2,
    juxtapose_eq_spliceClass hxy.2 hzw.1 hzw.2]
  exact spliceClass_assoc φ ψ χ

/-- Property. The constant classes are units and the reflection in the real axis gives inverses,
so that the classes from a point to itself form a group. -/
theorem juxtapose_units_inverses (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (φ : WhitneyClass Tα Tβ x y) :
    juxtapose (constClass hx) φ = φ ∧ juxtapose φ (constClass hy) = φ ∧
      juxtapose φ (mirrorClass φ) = constClass hx ∧
      juxtapose (mirrorClass φ) φ = constClass hy := by
  simp only [juxtapose_eq_spliceClass hx hx hy, juxtapose_eq_spliceClass hx hy hy,
    juxtapose_eq_spliceClass hx hy hx, juxtapose_eq_spliceClass hy hx hy]
  exact spliceClass_units_inverses φ

/-- Value. In words with the disks only: the constant disk before or after a winding changes
nothing, so the juxtaposition depends on both classes. -/
theorem juxtapose_const_wind :
    ∀ (hu : IsWhitneyDisk (univ : Set Circle) univ 1 1 ModelDisk.wind)
      (hc : IsWhitneyDisk (univ : Set Circle) univ 1 1
        (ContinuousMap.const (closedBall (0 : ℂ) 1) 1)),
      juxtapose (Quot.mk _ ⟨_, hc⟩)
          (Quot.mk _ ⟨_, hu⟩ : WhitneyClass (univ : Set Circle) univ 1 1) = Quot.mk _ ⟨_, hu⟩ ∧
      juxtapose (Quot.mk _ ⟨_, hu⟩)
          (Quot.mk _ ⟨_, hc⟩ : WhitneyClass (univ : Set Circle) univ 1 1) = Quot.mk _ ⟨_, hu⟩ ∧
      juxtapose (Quot.mk _ ⟨_, hc⟩)
          (Quot.mk _ ⟨_, hc⟩ : WhitneyClass (univ : Set Circle) univ 1 1) = Quot.mk _ ⟨_, hc⟩ :=
  fun hu _ =>
    have h1 : (1 : Circle) ∈ (univ : Set Circle) ∩ univ := ⟨mem_univ _, mem_univ _⟩
    have h := juxtapose_units_inverses h1 h1 (Quot.mk _ ⟨_, hu⟩)
    ⟨h.1, h.2.1, (juxtapose_units_inverses h1 h1 (constClass h1)).1⟩

/-- Value. In the circle, between the whole circle and itself, the winding class juxtaposed with
itself is not the winding class. -/
theorem juxtapose_wind_ne_wind
    (hu : IsWhitneyDisk (univ : Set Circle) univ 1 1 ModelDisk.wind) :
    juxtapose (Quot.mk _ ⟨ModelDisk.wind, hu⟩)
        (Quot.mk _ ⟨ModelDisk.wind, hu⟩ : WhitneyClass (univ : Set Circle) univ 1 1) ≠
      Quot.mk _ ⟨ModelDisk.wind, hu⟩ := by
  set a : WhitneyClass (univ : Set Circle) univ 1 1 := Quot.mk _ ⟨ModelDisk.wind, hu⟩ with ha
  intro h
  have h1 : (1 : Circle) ∈ (univ : Set Circle) ∩ univ := ⟨mem_univ _, mem_univ _⟩
  have hw := juxtapose_units_inverses h1 h1 a
  refine whitneyClass_const_ne_wind ?_
  have h2 := congrArg (fun b => juxtapose (mirrorClass a) b) h
  simp only [← juxtapose_assoc, hw.2.2.2] at h2
  rw [hw.1] at h2
  exact h2.symm

/-- Value. The winding class juxtaposed with itself is not the constant class either: along the
right arc it winds twice. -/
theorem juxtapose_wind_ne_const :
    juxtapose (Quot.mk _ ⟨ModelDisk.wind, isWhitneyDisk_wind⟩)
        (Quot.mk _ ⟨ModelDisk.wind, isWhitneyDisk_wind⟩ :
          WhitneyClass (univ : Set Circle) univ 1 1) ≠
      constClass ⟨mem_univ _, mem_univ _⟩ := by
  intro h
  let F : WhitneyClass (univ : Set Circle) univ 1 1 →
      Path.Homotopic.Quotient (1 : Circle) 1 := Quot.lift
    (fun u => Path.Homotopic.Quotient.mk
      ⟨⟨fun s => u.1 (ModelDisk.rightArc s),
        u.1.continuous.comp ModelDisk.continuous_rightArc⟩,
        u.2.1 _ ModelDisk.coe_rightArc_zero, u.2.2.1 _ ModelDisk.coe_rightArc_one⟩)
    fun u v ⟨G⟩ => Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun p => G (p.1, ModelDisk.rightArc p.2)
      continuous_toFun := G.continuous.comp
        (continuous_fst.prodMk (ModelDisk.continuous_rightArc.comp continuous_snd))
      map_zero_left := fun s => G.apply_zero _
      map_one_left := fun s => G.apply_one _
      prop' := fun r s hs => by
        rcases hs with rfl | rfl
        · exact ((G.prop r).1 _ ModelDisk.coe_rightArc_zero).trans
            (u.2.1 _ ModelDisk.coe_rightArc_zero).symm
        · exact ((G.prop r).2.1 _ ModelDisk.coe_rightArc_one).trans
            (u.2.2.1 _ ModelDisk.coe_rightArc_one).symm }⟩
  have hF := congrArg F h
  obtain ⟨G⟩ := Path.Homotopic.Quotient.eq.1 hF
  have key := ModelDisk.apply_one_eq_of_homotopy_exp
    ⟨fun s : I => if (s : ℝ) ≤ 1 / 2 then π * (1 - Real.cos (2 * π * s))
      else π * (3 + Real.cos (2 * π * s)), by
        refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val
          continuous_const fun s hs => ?_
        rw [hs, show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi]
        ring⟩
    ⟨fun _ : I => 0, by fun_prop⟩ (by simp) ⟨G.toFun, G.continuous_toFun⟩
    (fun t t' => (G.source t).trans (G.source t').symm)
    (fun t t' => (G.target t).trans (G.target t').symm)
    (fun s => (G.apply_zero s).trans ?_) (fun s => (G.apply_one s).trans ?_)
  · norm_num at key
  · change juxtaposeDisk ⟨ModelDisk.wind, isWhitneyDisk_wind⟩
      ⟨ModelDisk.wind, isWhitneyDisk_wind⟩ (ModelDisk.rightArc s) = _
    have him : (ModelDisk.rightArc s : ℂ).im = -Real.cos (π * s) := by
      change (ModelDisk.circlePt (π * ((s : ℝ) - 1 / 2)) : ℂ).im = _
      rw [ModelDisk.im_circlePt, show π * ((s : ℝ) - 1 / 2) = π * s - π / 2 by ring,
        Real.sin_sub_pi_div_two]
    have hsin : ∀ r : ℝ, Real.cos (2 * π * r) = 2 * Real.cos (π * r) ^ 2 - 1 := fun r => by
      rw [mul_assoc, Real.cos_two_mul]
    change (if (ModelDisk.rightArc s : ℂ).im ≤ 0 then
      ModelDisk.wind (lowerHalf (ModelDisk.rightArc s)) else
      ModelDisk.wind (upperHalf (ModelDisk.rightArc s))) = _
    have hs0 := s.2.1
    have hs1 := s.2.2
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · have hc : 0 ≤ Real.cos (π * s) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [if_pos (by linarith [him])]
      simp only [ContinuousMap.coe_mk, if_pos hs, ModelDisk.wind_apply]
      congr 1
      rw [coe_lowerHalf, hsin]
      simp [him, -Complex.ofReal_cos]
      ring
    · have hc : Real.cos (π * s) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
        (by nlinarith [Real.pi_pos, not_le.1 hs]) (by nlinarith [Real.pi_pos])
      rw [if_neg (by linarith [him])]
      simp only [ContinuousMap.coe_mk, if_neg hs, ModelDisk.wind_apply]
      apply Circle.exp_eq_exp.2
      refine ⟨-1, ?_⟩
      rw [coe_upperHalf, hsin]
      simp [him, -Complex.ofReal_cos]
      ring
  · exact Circle.exp_zero.symm

/-- Value. In words with the disks only: two windings in a row are not the constant disk. -/
theorem juxtapose_wind_ne_trivial :
    ∀ (hu : IsWhitneyDisk (univ : Set Circle) univ 1 1 ModelDisk.wind)
      (hc : IsWhitneyDisk (univ : Set Circle) univ 1 1
        (ContinuousMap.const (closedBall (0 : ℂ) 1) 1)),
      juxtapose (Quot.mk _ ⟨ModelDisk.wind, hu⟩)
          (Quot.mk _ ⟨ModelDisk.wind, hu⟩ : WhitneyClass (univ : Set Circle) univ 1 1) ≠
        Quot.mk _ ⟨ContinuousMap.const (closedBall (0 : ℂ) 1) 1, hc⟩ :=
  fun _ _ => juxtapose_wind_ne_const

/-- Value. For loops `γ` and `δ` of any space, the disk that reads `γ` through the height
followed by the one that reads `δ` is the disk that reads `γ.trans δ`: the first class is run
first, from `-i`. -/
theorem juxtapose_height_loops :
    ∀ {X : Type} [TopologicalSpace X] {x : X} (γ δ : Path x x)
      (h : C(closedBall (0 : ℂ) 1, I)) (_ : ∀ p : closedBall (0 : ℂ) 1,
        (h p : ℝ) = (1 + (p : ℂ).im) / 2)
      (hu : IsWhitneyDisk (univ : Set X) univ x x (γ.toContinuousMap.comp h))
      (hv : IsWhitneyDisk (univ : Set X) univ x x (δ.toContinuousMap.comp h))
      (hw : IsWhitneyDisk (univ : Set X) univ x x ((γ.trans δ).toContinuousMap.comp h)),
      juxtapose (Quot.mk _ ⟨_, hu⟩) (Quot.mk _ ⟨_, hv⟩ : WhitneyClass (univ : Set X) univ x x) =
        Quot.mk _ ⟨_, hw⟩ := by
  intro X _ x γ δ h hh hu hv hw
  have hends : ∀ p : closedBall (0 : ℂ) 1,
      ((p : ℂ) = -Complex.I → h p = 0) ∧ ((p : ℂ) = Complex.I → h p = 1) := fun p =>
    ⟨fun hp => Subtype.ext (by rw [hh, hp]; simp),
      fun hp => Subtype.ext (by rw [hh, hp]; norm_num)⟩
  let g : C(closedBall (0 : ℂ) 1, I) := ⟨fun p => projIcc (0 : ℝ) 1 zero_le_one
      (if (p : ℂ).im ≤ 0 then (1 - (p : ℂ).im ^ 2) / 2 else (1 + (p : ℂ).im ^ 2) / 2),
    continuous_projIcc.comp (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop)
      continuous_const fun p hp => by simp [hp])⟩
  have hg : ∀ p : closedBall (0 : ℂ) 1,
      ((p : ℂ) = -Complex.I → g p = 0) ∧ ((p : ℂ) = Complex.I → g p = 1) := fun p =>
    ⟨fun hp => by simp [g, hp], fun hp => by simp [g, hp, not_le.2 (zero_lt_one (α := ℝ))]⟩
  refine Quot.sound ?_
  have e : juxtaposeDisk ⟨_, hu⟩ ⟨_, hv⟩ = (γ.trans δ).toContinuousMap.comp g := by
    refine ContinuousMap.ext fun p => ?_
    have hab := abs_le.1 ((Complex.abs_im_le_norm (p : ℂ)).trans (mem_closedBall_zero_iff.1 p.2))
    change (if (p : ℂ).im ≤ 0 then γ (h (lowerHalf p)) else δ (h (upperHalf p))) =
      (γ.trans δ) (g p)
    by_cases hs : (p : ℂ).im ≤ 0
    · have hgv : (g p : ℝ) = (1 - (p : ℂ).im ^ 2) / 2 := by
        simp only [g, ContinuousMap.coe_mk, if_pos hs]
        rw [projIcc_of_mem]
        constructor <;> nlinarith [hab.1]
      rw [if_pos hs, Path.trans_apply, dif_pos (by rw [hgv]; nlinarith)]
      congr 1
      refine Subtype.ext ?_
      rw [hh, coe_lowerHalf]
      simp [hgv]
      ring
    · have hgv : (g p : ℝ) = (1 + (p : ℂ).im ^ 2) / 2 := by
        simp only [g, ContinuousMap.coe_mk, if_neg hs]
        rw [projIcc_of_mem]
        constructor <;> nlinarith [hab.2, not_le.1 hs]
      rw [if_neg hs, Path.trans_apply, dif_neg (by rw [hgv]; nlinarith [not_le.1 hs])]
      congr 1
      refine Subtype.ext ?_
      rw [hh, coe_upperHalf]
      simp [hgv]
      ring
  change ContinuousMap.HomotopicWith (juxtaposeDisk _ _) _ _
  rw [e]
  exact HeightDisk.homotopicWith_comp (γ.trans δ) hg hends

/-! ### Values of the juxtaposed disk -/

variable (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
  (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v})

/-- Value. The class of two disks is that of a disk with their centres at `-i / √2` and `i / √2`
and with the real diameter at the middle point. -/
theorem juxtapose_mk_values :
    ∃ W : {W : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x z W},
      juxtapose (Quot.mk _ u) (Quot.mk _ v) = Quot.mk _ W ∧
      (∀ p o : closedBall (0 : ℂ) 1, (p : ℂ) = -(Complex.I * ((√2)⁻¹ : ℝ)) → (o : ℂ) = 0 →
        W.1 p = u.1 o) ∧
      (∀ p o : closedBall (0 : ℂ) 1, (p : ℂ) = Complex.I * ((√2)⁻¹ : ℝ) → (o : ℂ) = 0 →
        W.1 p = v.1 o) ∧
      ∀ p : closedBall (0 : ℂ) 1, (p : ℂ).im = 0 → W.1 p = y := by
  have h2 : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < (√2)⁻¹ := by positivity
  refine ⟨⟨juxtaposeDisk u v, isWhitneyDisk_juxtaposeDisk u v⟩, rfl, fun p o hp ho => ?_,
    fun p o hp ho => ?_, fun p hp => ?_⟩
  · generalize (√2)⁻¹ = r at hp h2 hpos
    refine (if_pos (by simp [hp]; linarith)).trans (congrArg u.1 (Subtype.ext ?_))
    rw [coe_lowerHalf, hp, ho]
    refine Complex.ext ?_ ?_ <;> simp <;> linarith
  · generalize (√2)⁻¹ = r at hp h2 hpos
    refine (if_neg (by simp [hp]; linarith)).trans (congrArg v.1 (Subtype.ext ?_))
    rw [coe_upperHalf, hp, ho]
    refine Complex.ext ?_ ?_ <;> simp <;> linarith
  · exact (if_pos hp.le).trans (u.2.2.1 _ (by simp [coe_lowerHalf, hp]))

/-- Non-example. The disk built in the other order starts at the middle point: when `x ≠ y` no
disk in the juxtaposed class sends `-i` to `y`. -/
theorem juxtapose_ne_mk_of_start (hxy : x ≠ y)
    (W : {W : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x z W})
    (p : closedBall (0 : ℂ) 1) (hp : (p : ℂ) = -Complex.I) : W.1 p ≠ y := fun h =>
  hxy ((W.2.1 p hp).symm.trans h)

/-- Property. Juxtaposition commutes with continuous maps. -/
theorem juxtapose_map {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) :
    (Quot.mk _ ⟨f.comp (juxtaposeDisk u v),
      IsWhitneyDisk.map (isWhitneyDisk_juxtaposeDisk u v) f⟩ :
        WhitneyClass (f '' Tα) (f '' Tβ) (f x) (f z)) =
      juxtapose (Quot.mk _ ⟨f.comp u.1, u.2.map f⟩) (Quot.mk _ ⟨f.comp v.1, v.2.map f⟩) := by
  refine congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun p => ?_))
  exact apply_ite f _ _ _

/-! ### Symmetric products and additivity of multiplicities -/

/-- Example. In the symmetric product the juxtaposition of two products of disks is the class
of the product of the juxtaposed disks. -/
theorem juxtapose_symmetricProduct {S : Type*} [TopologicalSpace S] {d : ℕ}
    {a b : Fin d → Set S} {p q r : Fin d → S}
    (f : ∀ k, {f : C(closedBall (0 : ℂ) 1, S) // IsWhitneyDisk (a k) (b k) (p k) (q k) f})
    (g : ∀ k, {g : C(closedBall (0 : ℂ) 1, S) // IsWhitneyDisk (a k) (b k) (q k) (r k) g}) :
    juxtapose (Quot.mk _ ⟨_, isWhitneyDisk_symmetricProduct fun k => (f k).2⟩)
        (Quot.mk _ ⟨_, isWhitneyDisk_symmetricProduct fun k => (g k).2⟩) =
      (Quot.mk _ ⟨_, isWhitneyDisk_symmetricProduct fun k =>
        isWhitneyDisk_juxtaposeDisk (f k) (g k)⟩ :
        WhitneyClass (torus a) (torus b) (SymmetricProductSpace.mk p)
          (SymmetricProductSpace.mk r)) := by
  refine congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun o => ?_))
  change (if (o : ℂ).im ≤ 0 then _ else _) = SymmetricProductSpace.mk fun k =>
    if (o : ℂ).im ≤ 0 then (f k).1 (lowerHalf o) else (g k).1 (upperHalf o)
  split_ifs with h <;> rfl

/-- The determinant of a real linear map of the plane. -/
theorem det_eq (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  have h := LinearMap.det_toMatrix Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ)
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp
  ring

/-- The lower half map has a derivative of positive determinant off the diameter, and so has the
upper half map, which is its negative. -/
theorem exists_hasFDerivAt_halves {o : ℂ} (ho : o.im ≠ 0) :
    ∃ A B : ℂ →L[ℝ] ℂ, HasFDerivAt (fun p : ℂ => Complex.I - 2 * (p.im : ℂ) * p) A o ∧
      HasFDerivAt (fun p : ℂ => -Complex.I + 2 * (p.im : ℂ) * p) B o ∧ 0 < A.det ∧ 0 < B.det := by
  have hm : HasFDerivAt (fun p : ℂ => 2 * (p.im : ℂ) * p)
      ((2 * (o.im : ℂ)) • ContinuousLinearMap.id ℝ ℂ +
        o • ((2 : ℂ) • Complex.ofRealCLM.comp Complex.imCLM)) o :=
    (((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt).const_mul (2 : ℂ)).mul
      (hasFDerivAt_id o)
  refine ⟨_, _, hm.const_sub _, hm.const_add _, ?_, ?_⟩ <;>
  · rw [det_eq]
    simp
    nlinarith [sq_pos_of_ne_zero ho]

/-- A transverse crossing is carried by a map of the disk with an invertible derivative to a
transverse crossing, whose sign is multiplied by that of the determinant. -/
theorem isTransverseCrossing_comp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {q : (Fin d → S) → X} {c : S} {W U : C(closedBall (0 : ℂ) 1, X)} {f : ℂ → ℂ}
    {A : ℂ →L[ℝ] ℂ} {o : ℂ} {ε δ : ℤ} (h : IsTransverseCrossing q c U (f o) ε)
    (hW : ∀ᶠ p in 𝓝 o, diskExtension W p = diskExtension U (f p))
    (hf : HasFDerivAt f A o) (hδ : δ = 1 ∨ δ = -1) (hA : 0 < δ * A.det) :
    IsTransverseCrossing q c W o (δ * ε) := by
  obtain ⟨huniq, r, L, hr, hrc, hev, hL, hε, hdet⟩ := h
  refine ⟨fun p hp => huniq p (hp.trans hW.self_of_nhds), r ∘ f, L.comp A, hr,
    hrc.comp hf.continuousAt, ?_, hL.comp o hf, ?_, ?_⟩
  · filter_upwards [hW, hf.continuousAt.eventually hev] with p hp hp'
    rw [hp]
    exact hp'
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  · have e : (L.comp A).det = L.det * A.det := LinearMap.det_comp _ _
    rw [e, Int.cast_mul, mul_comm (δ : ℝ), mul_assoc, mul_left_comm (δ : ℝ), ← mul_assoc]
    exact mul_pos hdet hA

/-- The inverse of the lower half map on the open disk. -/
noncomputable def lowerInv (p : ℂ) : ℂ :=
  ⟨p.re / (2 * √((1 - p.im) / 2)), -√((1 - p.im) / 2)⟩

/-- The lower half map carries the point given by the inverse to the point. -/
theorem lowerInv_spec {p : ℂ} (hp : ‖p‖ < 1) :
    (lowerInv p).im < 0 ∧ Complex.I - 2 * ((lowerInv p).im : ℂ) * lowerInv p = p ∧
      ‖lowerInv p‖ < 1 := by
  have him := (abs_le.1 (Complex.abs_im_le_norm p)).2
  have hpos : 0 < (1 - p.im) / 2 := by linarith
  have hr := Real.sqrt_pos.2 hpos
  have hsq := Real.mul_self_sqrt hpos.le
  have hval : Complex.I - 2 * ((lowerInv p).im : ℂ) * lowerInv p = p := by
    refine Complex.ext ?_ ?_ <;>
      simp [lowerInv, -Real.sqrt_div', -Real.sqrt_div]
    · field_simp
    · nlinarith
  refine ⟨neg_lt_zero.2 hr, hval, ?_⟩
  have h := congrArg Complex.normSq hval
  rw [normSq_lowerHalf, Complex.normSq_eq_norm_sq p] at h
  have h1 : Complex.normSq (lowerInv p) < 1 := by
    by_contra hge
    have h4 := mul_nonneg (sq_nonneg (lowerInv p).im) (sub_nonneg.2 (not_lt.1 hge))
    nlinarith [norm_nonneg p]
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (lowerInv p)]

/-- The lower half map is injective below the diameter. -/
theorem lowerHalf_injective {p o : ℂ} (hp : p.im < 0) (ho : o.im < 0)
    (h : Complex.I - 2 * (p.im : ℂ) * p = Complex.I - 2 * (o.im : ℂ) * o) : p = o := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have him : p.im = o.im := by nlinarith
  refine Complex.ext ?_ him
  rw [him] at h1
  exact mul_left_cancel₀ ho.ne (by linarith)

/-- Property (additive assignment). The multiplicity of juxtaposed disks is the sum of the
multiplicities. -/
theorem hasMultiplicity_juxtaposeDisk {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {q : (Fin d → S) → X} {c : S} {m n : ℤ} (hu : HasMultiplicity q c u.1 m)
    (hv : HasMultiplicity q c v.1 n) : HasMultiplicity q c (juxtaposeDisk u v) (m + n) := by
  classical
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := hu
  obtain ⟨Z', ε', hZ', hcr', rfl⟩ := hv
  let f : ℂ → ℂ := fun p => Complex.I - 2 * (p.im : ℂ) * p
  let g : ℂ → ℂ := fun p => -Complex.I + 2 * (p.im : ℂ) * p
  have hgf : ∀ p, g p = -f p := fun p => by simp only [f, g]; ring
  let lo : ℂ → ℂ := lowerInv
  let up : ℂ → ℂ := fun p => -lowerInv (-p)
  have hlo : ∀ p ∈ Z, (lo p).im < 0 ∧ f (lo p) = p ∧ ‖lo p‖ < 1 := fun p hp =>
    lowerInv_spec (hcr p hp).1
  have hfneg : ∀ p, f (-p) = f p := fun p => by simp [f]
  have hup : ∀ p ∈ Z', 0 < (up p).im ∧ g (up p) = p ∧ ‖up p‖ < 1 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := lowerInv_spec (p := -p) (by rw [norm_neg]; exact (hcr' p hp).1)
    refine ⟨by simp [up]; linarith, ?_, by simpa [up] using h3⟩
    rw [hgf, hfneg]
    simp only [f, h2, neg_neg]
  have hextU : ∀ p : ℂ, ‖p‖ ≤ 1 → p.im ≤ 0 →
      diskExtension (juxtaposeDisk u v) p = diskExtension u.1 (f p) := fun p hp him => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hp), diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 (norm_lowerHalf_le hp))]
    exact if_pos him
  have hextV : ∀ p : ℂ, ‖p‖ ≤ 1 → 0 < p.im →
      diskExtension (juxtaposeDisk u v) p = diskExtension v.1 (g p) := fun p hp him => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hp), diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 (norm_upperHalf_le hp))]
    exact if_neg (not_le.2 him)
  refine ⟨Z.image lo ∪ Z'.image up, fun p => if p.im < 0 then ε (f p) else ε' (g p),
    fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hp
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · intro hc
      rcases lt_trichotomy p.im 0 with hlt | heq | hgt
      · rw [hextU p hp hlt.le] at hc
        have hm := (hZ _ (mem_closedBall_zero_iff.2 (norm_lowerHalf_le hp))).1 hc
        exact Or.inl ⟨_, hm, lowerHalf_injective (hlo _ hm).1 hlt (hlo _ hm).2.1⟩
      · rw [hextU p hp heq.le] at hc
        have h1 := (hcr _ ((hZ _ (mem_closedBall_zero_iff.2 (norm_lowerHalf_le hp))).1 hc)).1
        simp [heq] at h1
      · rw [hextV p hp hgt] at hc
        have hm := (hZ' _ (mem_closedBall_zero_iff.2 (norm_upperHalf_le hp))).1 hc
        refine Or.inr ⟨_, hm, ?_⟩
        have e : lowerInv (-g p) = -p := by
          refine lowerHalf_injective (lowerInv_spec (by rw [norm_neg]; exact (hcr' _ hm).1)).1
            (by simpa using hgt) ?_
          change f _ = f (-p)
          rw [hfneg, ← neg_neg (f p), ← hgf]
          exact (lowerInv_spec (by rw [norm_neg]; exact (hcr' _ hm).1)).2.1
        change -lowerInv (-g p) = p
        rw [e, neg_neg]
    · rintro (⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩)
      · rw [hextU _ (hlo o ho).2.2.le (hlo o ho).1.le, (hlo o ho).2.1]
        exact (hZ o (mem_closedBall_zero_iff.2 (hcr o ho).1.le)).2 ho
      · rw [hextV _ (hup o ho).2.2.le (hup o ho).1, (hup o ho).2.1]
        exact (hZ' o (mem_closedBall_zero_iff.2 (hcr' o ho).1.le)).2 ho
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
    rcases hp with ⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hlo o ho
      obtain ⟨A, B, hA, -, hAd, -⟩ := exists_hasFDerivAt_halves h1.ne
      refine ⟨h3, ?_⟩
      beta_reduce
      rw [if_pos h1, h2, ← one_mul (ε o)]
      refine isTransverseCrossing_comp (f := f) (by rw [h2]; exact (hcr o ho).2) ?_ hA (Or.inl rfl)
        (by simpa using hAd)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3),
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1] with p hp hp'
      exact hextU p (mem_ball_zero_iff.1 hp).le (le_of_lt hp')
    · obtain ⟨h1, h2, h3⟩ := hup o ho
      obtain ⟨A, B, -, hB, -, hBd⟩ := exists_hasFDerivAt_halves h1.ne'
      refine ⟨h3, ?_⟩
      beta_reduce
      rw [if_neg h1.not_gt, h2, ← one_mul (ε' o)]
      refine isTransverseCrossing_comp (f := g) (by rw [h2]; exact (hcr' o ho).2) ?_ hB (Or.inl rfl)
        (by simpa using hBd)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3),
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1] with p hp hp'
      exact hextV p (mem_ball_zero_iff.1 hp).le hp'
  · have hdisj : Disjoint (Z.image lo) (Z'.image up) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨o', ho', he⟩ := Finset.mem_image.1 hp'
      have := (hlo o ho).1
      have h' := (hup o' ho').1
      rw [he] at h'
      linarith
    rw [Finset.sum_union hdisj, Finset.sum_image fun o ho o' ho' he => by
      rw [← (hlo o ho).2.1, he, (hlo o' ho').2.1],
      Finset.sum_image fun o ho o' ho' he => by
      rw [← (hup o ho).2.1, he, (hup o' ho').2.1]]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun o ho => by rw [if_pos (hlo o ho).1, (hlo o ho).2.1])
      (Finset.sum_congr rfl fun o ho => by rw [if_neg (hup o ho).1.not_gt, (hup o ho).2.1])

/-- Property (additive assignment). The multiplicity of juxtaposed classes is the sum of the
multiplicities. -/
theorem juxtapose_hasClassMultiplicity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {X : Type*} [TopologicalSpace X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {c : S}
    {x y z : X} {φ : WhitneyClass (torus.model q a) (torus.model q b) x y}
    {ψ : WhitneyClass (torus.model q a) (torus.model q b) y z} {m n : ℤ}
    (hφ : HasClassMultiplicity q a b c φ m) (hψ : HasClassMultiplicity q a b c ψ n) :
    HasClassMultiplicity q a b c (juxtapose φ ψ) (m + n) := by
  obtain ⟨u, hu, rfl, hm⟩ := hφ
  obtain ⟨v, hv, rfl, hn⟩ := hψ
  exact ⟨_, isWhitneyDisk_juxtaposeDisk ⟨u, hu⟩ ⟨v, hv⟩, rfl,
    hasMultiplicity_juxtaposeDisk ⟨u, hu⟩ ⟨v, hv⟩ hm hn⟩

/-- Property. A disk read upside down has the opposite multiplicity. -/
theorem hasMultiplicity_comp_conjDisk {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {q : (Fin d → S) → X} {c : S} {u : C(closedBall (0 : ℂ) 1, X)} {m : ℤ}
    (h : HasMultiplicity q c u m) : HasMultiplicity q c (u.comp ModelDisk.conjDisk) (-m) := by
  classical
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  have hext : ∀ p : ℂ, ‖p‖ ≤ 1 →
      diskExtension (u.comp ModelDisk.conjDisk) p = diskExtension u (conj p) := fun p hp => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hp), diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 (by rwa [RCLike.norm_conj]))]
    rfl
  refine ⟨Z.image conj, fun p => -1 * ε (conj p), fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hp
    rw [hext p hp, hZ _ (mem_closedBall_zero_iff.2 (by rwa [RCLike.norm_conj])), Finset.mem_image]
    exact ⟨fun h => ⟨_, h, conj_conj p⟩, fun ⟨o, ho, e⟩ => by rwa [← e, conj_conj]⟩
  · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := hcr o ho
    refine ⟨by rwa [RCLike.norm_conj], ?_⟩
    refine isTransverseCrossing_comp (f := conj) (A := (conjCLE : ℂ →L[ℝ] ℂ))
      (by rwa [conj_conj]) ?_ conjCLE.hasFDerivAt (Or.inr rfl) ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        (show ‖conj o‖ < 1 by rwa [RCLike.norm_conj]))] with p hp
      exact hext p (mem_ball_zero_iff.1 hp).le
    · rw [det_eq]
      simp
  · rw [Finset.sum_image fun o _ o' _ h => by simpa using congrArg conj h,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun o _ => by simp

/-- Property (additive assignment). For two crossing families of curves on a Riemann surface the
Maslov index of juxtaposed classes is the sum of the indices. -/
theorem juxtapose_isMaslovIndex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) {x y z : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x y}
    {ψ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) y z} {μ ν : ℤ}
    (hμ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ)
    (hν : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) ψ ν) :
    IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) (juxtapose φ ψ) (μ + ν) := by
  obtain ⟨u, -⟩ := Quot.exists_rep φ
  obtain ⟨v, -⟩ := Quot.exists_rep ψ
  obtain ⟨hta, htb, htr⟩ := ClassMaslov.tangentLines ha hb hab
  rw [juxtapose_eq_spliceClass u.2.mem_inter.1 u.2.mem_inter.2 v.2.mem_inter.2]
  exact MaslovSplice.hasClassMaslovIndex_trans
    (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) ha.disjoint hb.disjoint hta htb htr
    u.2.mem_inter.1 u.2.mem_inter.2 v.2.mem_inter.2 hμ hν

/-- Property (periodic classes). In a symmetric product, at a point `c` off the curves, the
classes from `x` to itself of multiplicity zero at `c` contain the constant class and are closed
under juxtaposition and under inverses: they form a subgroup. -/
theorem periodicClasses_subgroup {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b : Fin d → Set S} {c : S} (hc : ∀ k, c ∉ a k) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus a ∩ torus b) :
    HasClassMultiplicity SymmetricProductSpace.mk a b c (constClass hx) 0 ∧
      ∀ φ : WhitneyClass (torus a) (torus b) x x,
        HasClassMultiplicity SymmetricProductSpace.mk a b c φ 0 →
          HasClassMultiplicity SymmetricProductSpace.mk a b c (mirrorClass φ) 0 ∧
            ∀ ψ : WhitneyClass (torus a) (torus b) x x,
              HasClassMultiplicity SymmetricProductSpace.mk a b c ψ 0 →
                HasClassMultiplicity SymmetricProductSpace.mk a b c (juxtapose φ ψ) 0 := by
  refine ⟨⟨_, isWhitneyDisk_const hx.1 hx.2, rfl, ∅, fun _ => 0, fun p hp => ?_, by simp, by simp⟩,
    fun φ hφ => ⟨?_, fun ψ hψ => by simpa using juxtapose_hasClassMultiplicity hφ hψ⟩⟩
  · simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro p' hp' k hk
    rw [diskExtension, dif_pos hp] at hp'
    obtain ⟨p₀, hp₀, e⟩ := hx.1
    obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p₀).1 (hp'.trans e.symm)
    exact hc (τ.symm k) (by simpa [hk] using hp₀ (τ.symm k))
  · obtain ⟨u, hu, rfl, hm⟩ := hφ
    exact ⟨_, hu.comp_conjDisk, rfl, by simpa using hasMultiplicity_comp_conjDisk hm⟩

/-- Value. Between the unit circle and the imaginary axis the right bigon followed by the left
one read upside down is not the constant class. -/
theorem juxtapose_bigons_ne_const :
    juxtapose (Quot.mk _ ⟨ModelDisk.rightBigon, isWhitneyDisk_rightBigon⟩ :
          WhitneyClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-Complex.I) Complex.I)
        (mirrorClass (Quot.mk _ ⟨ModelDisk.leftBigon, isWhitneyDisk_leftBigon⟩ :
          WhitneyClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} (-Complex.I) Complex.I)) ≠
      constClass neg_I_mem_sphere_axis :=
  fun h => spliceClass_bigons_ne_const
    ((juxtapose_eq_spliceClass neg_I_mem_sphere_axis I_mem_sphere_axis neg_I_mem_sphere_axis
      _ _).symm.trans h)

/-- Value (`Sym²`, two tori of two curves each). Some class followed by the reverse of a second
one with the same ends is not the constant class. -/
theorem exists_juxtapose_symmetricSquare_ne_const :
    ∃ φ ψ : WhitneyClass (torus ![sphere (0 : ℂ) 1, sphere (5 : ℂ) 1])
        (torus ![{z : ℂ | z.re = 0}, {z : ℂ | z.re = 5}])
        (SymmetricProductSpace.mk ![-Complex.I, 5 + Complex.I])
        (SymmetricProductSpace.mk ![Complex.I, 5 + Complex.I]),
      ∀ hx, juxtapose φ (mirrorClass ψ) ≠ constClass hx := by
  have h := whitneyClass_symmetricSquare_not_subsingleton
  rw [not_subsingleton_iff_nontrivial] at h
  obtain ⟨φ, ψ, hne⟩ := h.exists_pair_ne
  refine ⟨φ, ψ, fun hx he => hne ?_⟩
  obtain ⟨u, -⟩ := Quot.exists_rep φ
  have hy := u.2.mem_inter.2
  have h2 := juxtapose_assoc φ (mirrorClass ψ) ψ
  rw [he, (juxtapose_units_inverses hx hy ψ).2.2.2, (juxtapose_units_inverses hx hy ψ).1,
    (juxtapose_units_inverses hx hy φ).2.1] at h2
  exact h2.symm

end JuxtapositionSanity

end FloerAnalysis

/-
The product of the compact Möbius band with the circle, a three-manifold with one torus as
boundary that is not orientable.
-/
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Manifold.Orientation.FlowCoordinates
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.Basic
import Canon.TopManifold.Orientation

/-!
# The Möbius band times a circle

The product of the compact Möbius band with the circle is a compact connected three-manifold
whose boundary is one torus.  Its interior contains the product of the open Möbius strip with the
circle, on which turning the core once reverses the orientation, so it is not orientable.
-/

open Set Topology Metric AlgebraicTopology Manifold
open scoped Manifold ContDiff Real

namespace BorderedFloer.MoebiusCircle

noncomputable section

/-- The compact Möbius band times the circle. -/
abbrev Space : Type := CompactMoebiusBand × Circle

/-- The real line squashed onto the open interval `(-1, 1)`. -/
def squash (y : ℝ) : ℝ := y / (1 + |y|)

/-- The inverse of `squash` on the open interval. -/
def unsquash (t : ℝ) : ℝ := t / (1 - |t|)

theorem abs_squash_lt (y : ℝ) : |squash y| < 1 := by
  rw [squash, abs_div, abs_of_pos (show 0 < 1 + |y| by positivity), div_lt_one (by positivity)]
  linarith

theorem squash_mem (y : ℝ) : squash y ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_squash_lt y).le

theorem unsquash_squash (y : ℝ) : unsquash (squash y) = y := by
  have h : 0 < 1 + |y| := by positivity
  rw [unsquash, squash, abs_div, abs_of_pos h]
  field_simp
  ring

theorem squash_unsquash {t : ℝ} (ht : |t| < 1) : squash (unsquash t) = t := by
  have h : 0 < 1 - |t| := by linarith
  rw [squash, unsquash, abs_div, abs_of_pos h]
  field_simp
  ring

theorem continuous_squash : Continuous squash :=
  continuous_id.div (by fun_prop) fun y => (show 0 < 1 + |y| by positivity).ne'

/-- The point at height `t` of the fibre reached after turning `x` times around the core. -/
def point (x : ℝ) (t : Icc (-1 : ℝ) 1) : CompactMoebiusBand :=
  CompactMoebiusBand.mk (Circle.exp (π * x)) t t.2

theorem continuous_point : Continuous fun p : ℝ × Icc (-1 : ℝ) 1 => point p.1 p.2 := by
  rw [CompactMoebiusBand.isInducing_val.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · exact (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).pow 2
  · exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_fst)))

theorem proj_point (x : ℝ) (t : Icc (-1 : ℝ) 1) :
    CompactMoebiusBand.proj (point x t) = Circle.exp (2 * π * x) := by
  rw [point, CompactMoebiusBand.proj_mk, sq, ← Circle.exp_add]
  congr 1
  ring

theorem snd_point (x : ℝ) (t : Icc (-1 : ℝ) 1) :
    (point x t).1.2 = (t : ℂ) * Circle.exp (π * x) := rfl

theorem norm_snd_point (x : ℝ) (t : Icc (-1 : ℝ) 1) : ‖(point x t).1.2‖ = |(t : ℝ)| := by
  rw [snd_point, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]

theorem exists_point (b : CompactMoebiusBand) :
    ∃ x ∈ Ico (0 : ℝ) 1, ∃ t : Icc (-1 : ℝ) 1, point x t = b := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (CompactMoebiusBand.proj b)
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have h : Circle.exp (π * Int.fract (θ / (2 * π))) ^ 2 = CompactMoebiusBand.proj b := by
    rw [sq, ← Circle.exp_add, ← hθ, Circle.exp_eq_exp]
    refine ⟨-⌊θ / (2 * π)⌋, ?_⟩
    simp only [Int.fract]
    push_cast
    field_simp
    ring
  exact ⟨⟨_, (CompactMoebiusBand.coord_mem_and_eq b _ h).1⟩,
    (CompactMoebiusBand.eq_mk b _ h).symm⟩

theorem point_shift (x : ℝ) (n : ℤ) (t t' : Icc (-1 : ℝ) 1) (h : (t' : ℝ) = (-1) ^ n * t) :
    point (x - n) t' = point x t := by
  have e : ((Circle.exp (π * (x - n)) : Circle) : ℂ) =
      (-1 : ℂ) ^ n * (Circle.exp (π * x) : ℂ) := by
    have e' : ((π * (x - n) : ℝ) : ℂ) * Complex.I =
        ((-n : ℤ) : ℂ) * ((π : ℂ) * Complex.I) + ((π * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Circle.coe_exp, Circle.coe_exp, e', Complex.exp_add, Complex.exp_int_mul,
      Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg_one]
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  apply Subtype.ext
  refine Prod.ext (Circle.ext ?_) ?_
  · show (((Circle.exp (π * (x - n))) ^ 2 : Circle) : ℂ) = ((Circle.exp (π * x)) ^ 2 : Circle)
    rw [sq, sq, Circle.coe_mul, Circle.coe_mul, e, mul_mul_mul_comm, hsq, one_mul]
  · show ((t' : ℝ) : ℂ) * _ = ((t : ℝ) : ℂ) * _
    rw [e, h]
    push_cast
    rw [mul_mul_mul_comm, hsq, one_mul]

/-- The open Möbius strip in the band. -/
def openStrip (p : MoebiusStrip) : CompactMoebiusBand :=
  point p.1.1 ⟨squash p.1.2, squash_mem _⟩

theorem openStrip_proj (q : ℝ × ℝ) :
    openStrip (MoebiusStrip.proj q) = point q.1 ⟨squash q.2, squash_mem _⟩ := by
  refine point_shift q.1 ⌊q.1⌋ _ _ ?_
  show squash ((-1) ^ ⌊q.1⌋ * q.2) = (-1) ^ ⌊q.1⌋ * squash q.2
  rcases Int.even_or_odd ⌊q.1⌋ with h | h <;>
    simp [h.neg_one_zpow, squash, neg_div]

theorem continuous_openStrip : Continuous openStrip := by
  rw [MoebiusStrip.isQuotientMap_proj.continuous_iff]
  exact (continuous_point.comp (continuous_fst.prodMk
    ((continuous_squash.comp continuous_snd).subtype_mk fun q => squash_mem q.2))).congr
      fun q => (openStrip_proj q).symm

theorem openStrip_injective : Function.Injective openStrip := fun p p' h => by
  have h1 := congrArg CompactMoebiusBand.proj h
  simp only [openStrip, proj_point, Circle.exp_eq_exp] at h1
  obtain ⟨m, hm⟩ := h1
  have hx : p.1.1 = p'.1.1 := by
    have h2 : p.1.1 = p'.1.1 + m := by
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hpi (by linarith)
    have h3 : (-1 : ℝ) < m := by linarith [p.2.1, p'.2.2]
    have h4 : (m : ℝ) < 1 := by linarith [p.2.2, p'.2.1]
    have h3' : -1 < m := by exact_mod_cast h3
    have h4' : m < 1 := by exact_mod_cast h4
    obtain rfl : m = 0 := by omega
    simpa using h2
  simp only [openStrip, point, hx] at h
  have h5 := CompactMoebiusBand.mk_right_injective _ (squash_mem _) (squash_mem _) h
  exact Subtype.ext (Prod.ext hx (by rw [← unsquash_squash p.1.2, h5, unsquash_squash]))

theorem range_openStrip : range openStrip = {b | ‖b.1.2‖ < 1} := by
  ext b
  constructor
  · rintro ⟨p, rfl⟩
    rw [mem_ofPred_eq, openStrip, norm_snd_point]
    exact abs_squash_lt _
  · intro hb
    obtain ⟨x, -, t, rfl⟩ := exists_point b
    rw [mem_ofPred_eq, norm_snd_point] at hb
    refine ⟨MoebiusStrip.proj (x, unsquash t), ?_⟩
    rw [openStrip_proj]
    exact congrArg (point x) (Subtype.ext (squash_unsquash hb))

theorem t2Space_band : T2Space CompactMoebiusBand :=
  inferInstanceAs (T2Space {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = (s : ℂ) * x.1})

/-- The band as an image of the square. -/
def square (p : Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1) : CompactMoebiusBand := point p.1 p.2

theorem continuous_square : Continuous square :=
  Continuous.comp (g := fun p : ℝ × Icc (-1 : ℝ) 1 => point p.1 p.2)
    (f := fun p : Icc (0 : ℝ) 1 × Icc (-1 : ℝ) 1 => ((p.1 : ℝ), p.2)) continuous_point
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem square_surjective : Function.Surjective square := fun b => by
  obtain ⟨x, hx, t, rfl⟩ := exists_point b
  exact ⟨(⟨x, hx.1, hx.2.le⟩, t), rfl⟩

theorem compactSpace_band : CompactSpace CompactMoebiusBand :=
  square_surjective.compactSpace continuous_square

theorem connectedSpace_band : ConnectedSpace CompactMoebiusBand := by
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  exact square_surjective.connectedSpace continuous_square

theorem isOpenEmbedding_openStrip : IsOpenEmbedding openStrip := by
  have := t2Space_band
  have hB : IsOpen {b : CompactMoebiusBand | ‖b.1.2‖ < 1} :=
    isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const
  have hq : IsQuotientMap square :=
    continuous_square.isClosedMap.isQuotientMap continuous_square square_surjective
  have hq' := hq.restrictPreimage_isOpen hB
  let e : MoebiusStrip ≃ {b : CompactMoebiusBand | ‖b.1.2‖ < 1} :=
    (Equiv.ofInjective openStrip openStrip_injective).trans (Equiv.setCongr range_openStrip)
  have he : ∀ p, (e p : CompactMoebiusBand) = openStrip p := fun _ => rfl
  have hinv : Continuous e.symm := by
    rw [hq'.continuous_iff]
    have hc : Continuous fun p : square ⁻¹' {b | ‖b.1.2‖ < 1} =>
        MoebiusStrip.proj ((p.1.1 : ℝ), unsquash (p.1.2 : ℝ)) := by
      refine MoebiusStrip.continuous_proj.comp (Continuous.prodMk (by fun_prop) ?_)
      refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
      have h : |(p.1.2 : ℝ)| < 1 := by
        have := p.2
        rwa [mem_preimage, mem_ofPred_eq, square, norm_snd_point] at this
      linarith
    refine hc.congr fun p => (e.symm_apply_eq.2 (Subtype.ext ?_)).symm
    rw [he, openStrip_proj]
    have h : |(p.1.2 : ℝ)| < 1 := by
      have := p.2
      rwa [mem_preimage, mem_ofPred_eq, square, norm_snd_point] at this
    exact congrArg (point _) (Subtype.ext (squash_unsquash h).symm)
  have hE : IsEmbedding fun p => (e p : CompactMoebiusBand) :=
    IsEmbedding.subtypeVal.comp (Homeomorph.mk e
      (continuous_openStrip.subtype_mk _) hinv).isEmbedding
  exact ⟨hE, range_openStrip ▸ hB⟩

theorem isOpenMap_proj : IsOpenMap MoebiusStrip.proj := fun U hU => by
  rw [← MoebiusStrip.isQuotientMap_proj.isOpen_preimage]
  have e : MoebiusStrip.proj ⁻¹' (MoebiusStrip.proj '' U) =
      ⋃ n : ℤ, (fun q : ℝ × ℝ => (q.1 + n, (-1 : ℝ) ^ n * q.2)) ⁻¹' U := by
    ext q
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨q', hq', h⟩
      obtain ⟨n, rfl⟩ := MoebiusStrip.proj_eq_proj_iff.1 h.symm
      exact ⟨n, hq'⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, hn, (MoebiusStrip.proj_eq_proj_iff.2 ⟨n, rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun n => hU.preimage (by fun_prop)

theorem isLocalHomeomorph_proj :
    IsLocalHomeomorph fun v : (ℝ × ℝ) × ℝ => (MoebiusStrip.proj v.1, Circle.exp v.2) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro v
  refine ⟨(Ioo (v.1.1 - 1 / 2) (v.1.1 + 1 / 2) ×ˢ univ) ×ˢ Ioo (v.2 - π) (v.2 + π),
    ((isOpen_Ioo.prod isOpen_univ).prod isOpen_Ioo).mem_nhds
      ⟨⟨⟨by linarith, by linarith⟩, trivial⟩, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (((MoebiusStrip.continuous_proj.comp continuous_fst).prodMk
      (Circle.exp.continuous.comp continuous_snd)).comp continuous_subtype_val) ?_
    ((isOpenMap_proj.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
      ((isOpen_Ioo.prod isOpen_univ).prod isOpen_Ioo).isOpenMap_subtype_val)
  rintro ⟨⟨⟨a, b⟩, c⟩, ⟨ha, hb⟩, hc⟩ ⟨⟨⟨a', b'⟩, c'⟩, ⟨ha', hb'⟩, hc'⟩ h
  obtain ⟨n, hn⟩ := MoebiusStrip.proj_eq_proj_iff.1
    (show MoebiusStrip.proj (a, b) = MoebiusStrip.proj (a', b') from congrArg Prod.fst h)
  simp only [Prod.mk.injEq] at hn
  simp only [mem_Ioo] at ha ha' hc hc'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (show Circle.exp c = Circle.exp c' from congrArg Prod.snd h)
  have hn1 : (-1 : ℝ) < n := by linarith [hn.1, ha.2, ha'.1]
  have hn2 : (n : ℝ) < 1 := by linarith [hn.1, ha.1, ha'.2]
  have hn1' : -1 < n := by exact_mod_cast hn1
  have hn2' : n < 1 := by exact_mod_cast hn2
  obtain rfl : n = 0 := by omega
  have hm1 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
  have hm2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hm1' : -1 < m := by exact_mod_cast hm1
  have hm2' : m < 1 := by exact_mod_cast hm2
  obtain rfl : m = 0 := by omega
  simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  exact Subtype.ext (Prod.ext (Prod.ext hn.1.symm hn.2.symm) hm)

/-- Turning the core of the strip by `t`. -/
def turn (t : ℝ) (p : MoebiusStrip) : MoebiusStrip := MoebiusStrip.proj (p.1.1 + t, p.1.2)

theorem turn_proj (t : ℝ) (q : ℝ × ℝ) :
    turn t (MoebiusStrip.proj q) = MoebiusStrip.proj (q.1 + t, q.2) := by
  refine MoebiusStrip.proj_eq_proj_iff.2 ⟨⌊q.1⌋, Prod.ext ?_ ?_⟩
  · show q.1 + t = q.1 - ⌊q.1⌋ + t + ⌊q.1⌋
    ring
  · show q.2 = (-1 : ℝ) ^ ⌊q.1⌋ * ((-1 : ℝ) ^ ⌊q.1⌋ * q.2)
    rw [← mul_assoc, ← mul_zpow]
    norm_num

theorem continuous_turn : Continuous fun p : ℝ × MoebiusStrip => turn p.1 p.2 := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) MoebiusStrip.proj) :=
    IsOpenQuotientMap.id.prodMap
      ⟨MoebiusStrip.proj_surjective, MoebiusStrip.continuous_proj, isOpenMap_proj⟩
  rw [hq.isQuotientMap.continuous_iff]
  exact (MoebiusStrip.continuous_proj.comp (by fun_prop : Continuous
    fun p : ℝ × ℝ × ℝ => (p.2.1 + p.1, p.2.2))).congr fun p => (turn_proj p.1 p.2).symm

/-- The open strip times the circle has no orientation in local homology. -/
theorem isEmpty_rOrientation_stripCircle :
    ¬ Nonempty (TopManifold.ROrientation ℤ 3 (MoebiusStrip × Circle)) := fun h => by
  have hfin : Module.finrank ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) = 3 := by simp
  have ho : Manifold.IsOrientableB (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) (MoebiusStrip × Circle) :=
    Manifold.isOrientableB_iff_nonempty_rOrientation.2 (by rw [hfin]; exact h)
  let L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)).prodMap
      (ContinuousLinearMap.id ℝ ℝ)
  refine Manifold.not_isOrientable_of_flow_of_isLocalHomeomorph (fun p => ?_)
    (fun t p => (turn t p.1, p.2))
    ((continuous_turn.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)) (fun p => ?_) (fun s t p => ?_)
    (by simp) isLocalHomeomorph_proj L ?_ (fun v => ?_) ho
  · exact ⟨(chartAt (ℝ × ℝ) p.1).prod (chartAt (EuclideanSpace ℝ (Fin 1)) p.2), by simp⟩
  · exact Prod.ext (by simp [turn, MoebiusStrip.proj_val]) rfl
  · refine Prod.ext ?_ rfl
    show turn (s + t) p.1 = turn s (turn t p.1)
    rw [turn.eq_def t, turn_proj, turn]
    exact congrArg MoebiusStrip.proj (Prod.ext (by ring) rfl)
  · show LinearMap.det ((LinearMap.id.prodMap (-LinearMap.id)).prodMap LinearMap.id :
      (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) < 0
    simp [LinearMap.det_prodMap, LinearMap.det_ring]
  · refine Prod.ext ?_ rfl
    show turn 1 (MoebiusStrip.proj v.1) = MoebiusStrip.proj (v.1.1, -v.1.2)
    rw [turn_proj]
    exact (MoebiusStrip.proj_eq_proj_iff.2 ⟨1, by simp⟩).symm

/-- The product is a three-manifold. -/
theorem isTopologicalManifold_space : TopManifold.IsTopologicalManifold 3 Space :=
  TopManifold.isTopologicalManifold_compactMoebiusBand.prod (k := 2) (m := 1)
    TopManifold.exists_chart_circle

/-- The boundary of the band is its edge. -/
theorem boundary_band :
    TopManifold.boundary 2 CompactMoebiusBand = {b | ‖b.1.2‖ = 1} := by
  ext b
  constructor
  · intro hb
    by_contra hne
    have hlt : ‖b.1.2‖ < 1 := by
      obtain ⟨x, -, t, rfl⟩ := exists_point b
      rw [mem_ofPred_eq, norm_snd_point] at hne
      rw [norm_snd_point]
      exact lt_of_le_of_ne (abs_le.2 t.2) hne
    obtain ⟨p, rfl⟩ : b ∈ range openStrip := range_openStrip ▸ hlt
    let E : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
    have : Nonempty MoebiusStrip := ⟨p⟩
    exact TopManifold.notMem_boundary_of_mem_source
      ((isOpenEmbedding_openStrip.toOpenPartialHomeomorph openStrip).symm.trans
        ((chartAt (ℝ × ℝ) p).trans E.toHomeomorph.toOpenPartialHomeomorph))
      (by simp [isOpenEmbedding_openStrip.toOpenPartialHomeomorph_left_inv]) hb
  · intro hb
    let z := CompactMoebiusBand.proj b
    let T := CompactMoebiusBand.trivAt z
    have hs : b ∈ T.source := (Circle.neg_ne_self z).symm
    have hmem : T b ∈ TopManifold.boundary 2 (Circle × unitInterval) := by
      refine (TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1) (x := (T b).1) (y := (T b).2)
        (TopManifold.exists_chart_circle _)
        (TopManifold.isTopologicalManifold_unitInterval.exists_halfSpace_chart _)).2 ?_
      rw [TopManifold.boundary_unitInterval]
      obtain ⟨h1, h2⟩ := CompactMoebiusBand.coord_mem_and_eq b
        (CompactMoebiusBand.sqrtAt z z) (CompactMoebiusBand.sqrtAt_sq _ _)
      have hc : |CompactMoebiusBand.coord b (CompactMoebiusBand.sqrtAt z z)| = 1 := by
        rw [mem_ofPred_eq, h2, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at hb
        exact hb
      show projIcc (0 : ℝ) 1 zero_le_one
        ((1 + CompactMoebiusBand.coord b (CompactMoebiusBand.sqrtAt z z)) / 2) ∈ _
      rcases (abs_eq zero_le_one).1 hc with h | h <;> rw [h] <;> norm_num [projIcc]
    obtain ⟨Φ, hΦ, h0⟩ := hmem
    exact ⟨T.toOpenPartialHomeomorph.trans Φ, by simp [hΦ, hs], h0⟩

/-- The boundary of the product is one torus, over the edge of the band. -/
theorem boundary_space : TopManifold.boundary 3 Space = {x | ‖x.1.1.2‖ = 1} := by
  ext ⟨b, u⟩
  refine (TopManifold.mem_boundary_prod_iff (k := 2) (m := 1)
    (TopManifold.isTopologicalManifold_compactMoebiusBand.exists_halfSpace_chart b)
    (TopManifold.exists_chart_circle u)).trans ?_
  rw [boundary_band]
  rfl

theorem compactSpace_space : CompactSpace Space :=
  have := compactSpace_band
  inferInstance

theorem connectedSpace_space : ConnectedSpace Space :=
  have := connectedSpace_band
  inferInstance

/-- The product is not orientable. -/
theorem not_nonempty_orientation : ¬ Nonempty (TopManifold.Orientation 3 Space) := by
  rintro ⟨o⟩
  have := t2Space_band
  obtain ⟨ρ, -⟩ : ∃ ρ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.manifoldInterior 3 Space),
      ∀ x, (ρ.toFun x).val = (o.toFun x).val := by
    refine TopManifold.ROrientation.exists_of_isLocallyConsistent _
      (fun x => (o.toFun x).span_eq_top) fun x => ?_
    obtain ⟨e, hx, het, r, hr, μB, -, h⟩ := o.locally_consistent x
    exact ⟨_, e.isOpen_image_symm_of_subset_target isOpen_ball (by simp [het]),
      ⟨e x, mem_ball_self hr, e.left_inv hx⟩, μB, h⟩
  have hmem : ∀ q : MoebiusStrip × Circle,
      (openStrip q.1, q.2) ∈ TopManifold.manifoldInterior 3 Space := fun q {_} h => by
    rw [boundary_space, mem_ofPred_eq] at h
    have h' : openStrip q.1 ∈ range openStrip := ⟨q.1, rfl⟩
    rw [range_openStrip, mem_ofPred_eq, h] at h'
    exact lt_irrefl _ h'
  let g : MoebiusStrip × Circle → ↥(TopManifold.manifoldInterior 3 Space) :=
    fun q => ⟨(openStrip q.1, q.2), hmem q⟩
  have hg : IsOpenEmbedding g := by
    have h0 : IsOpenEmbedding fun q : MoebiusStrip × Circle => (openStrip q.1, q.2) :=
      isOpenEmbedding_openStrip.prodMap IsOpenEmbedding.id
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk h0.continuous _) continuous_subtype_val
      h0.isEmbedding, ?_⟩
    have : range g = Subtype.val ⁻¹' range fun q : MoebiusStrip × Circle => (openStrip q.1, q.2) := by
      ext x
      exact ⟨fun ⟨q, e⟩ => ⟨q, congrArg Subtype.val e⟩, fun ⟨q, e⟩ => ⟨q, Subtype.ext e⟩⟩
    rw [this]
    exact h0.isOpen_range.preimage continuous_subtype_val
  have := compactSpace_space
  obtain ⟨μ, -⟩ := TopManifold.ROrientation.exists_map_eq g hg ρ
  exact isEmpty_rOrientation_stripCircle ⟨μ⟩

/-- The parametrisation of the boundary torus. -/
def param (x : ℝ × ℝ) : Space :=
  (CompactMoebiusBand.edge (Circle.exp (2 * π * x.1)), Circle.exp (2 * π * x.2))

theorem continuous_param : Continuous param := by
  refine Continuous.prodMk (CompactMoebiusBand.continuous_edge.comp ?_) ?_ <;> fun_prop

theorem range_param : range param = {x | ‖x.1.1.2‖ = 1} := by
  refine Subset.antisymm ?_ fun ⟨b, u⟩ hb => ?_
  · rintro _ ⟨x, rfl⟩
    simp [param, CompactMoebiusBand.edge, CompactMoebiusBand.mk, -Circle.coe_exp, Circle.norm_coe]
  · let w : Circle := ⟨b.1.2, mem_sphere_zero_iff_norm.2 hb⟩
    obtain ⟨s, hs0, -, hs⟩ := b.2
    have hs1 : s = 1 := by
      have h := congrArg norm hs
      rw [norm_pow, show ‖b.1.2‖ = 1 from hb, norm_mul, Complex.norm_real, Circle.norm_coe,
        Real.norm_of_nonneg hs0] at h
      linarith
    obtain ⟨a, ha⟩ := Circle.exp_surjective w
    obtain ⟨c, hc⟩ := Circle.exp_surjective u
    have e : ∀ θ : ℝ, 2 * π * (θ / (2 * π)) = θ := fun θ => by field_simp
    refine ⟨(a / (2 * π), c / (2 * π)), Prod.ext (Subtype.ext (Prod.ext (Circle.ext ?_) ?_)) ?_⟩
    · simp only [param, e, ha, CompactMoebiusBand.edge, CompactMoebiusBand.mk, Circle.coe_pow]
      rw [hs1] at hs
      simpa [w] using hs
    · simp [param, e, ha, CompactMoebiusBand.edge, CompactMoebiusBand.mk, w]
    · simp [param, e, hc]

theorem param_eq_iff (x y : ℝ × ℝ) :
    param x = param y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) := by
  constructor
  · intro h
    have h1 := congrArg (fun p : Space => p.1.1.2) h
    simp only [param, CompactMoebiusBand.edge, CompactMoebiusBand.mk, Complex.ofReal_one,
      one_mul] at h1
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (Circle.ext h1)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    refine ⟨i, j, Prod.ext ?_ ?_⟩ <;> simp <;> nlinarith [Real.pi_pos]
  · rintro ⟨i, j, rfl⟩
    have e : ∀ (θ : ℝ) (n : ℤ), Circle.exp (2 * π * (θ + n)) = Circle.exp (2 * π * θ) :=
      fun θ n => Circle.exp_eq_exp.2 ⟨n, by ring⟩
    simp [param, e]

end

end BorderedFloer.MoebiusCircle

/-
Cobordisms as proper submanifolds of the closed cylinder.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Basic
import Canon.Lemmas.BarNatan.DiscSystem.Product
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.TopManifold.Corner

/-!
# Cobordisms in the closed cylinder

## Main results

* `BarNatan.DiscSystem.isProperSubmanifold_incl`: a cobordism is a proper surface of the closed
  cylinder, a 3-manifold with boundary.
-/

open Set Metric Topology TopManifold
open scoped unitInterval

noncomputable section

namespace BarNatan.DiscSystem

open CylinderCobordism (solidCylinder)
open DiskCob3 (openCylinder IsCobordism)

/-- The closed cylinder over the closed unit disc. -/
abbrev Cylinder : Type := closedBall (0 : ℂ) 1 × I

/-- The closed cylinder in space. -/
def incl (p : Cylinder) : ℂ × ℝ := (p.1, p.2)

theorem continuous_incl : Continuous incl := by
  unfold incl
  fun_prop

theorem injective_incl : Function.Injective incl := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem isEmbedding_incl : IsEmbedding incl :=
  (continuous_incl.isClosedEmbedding injective_incl).isEmbedding

theorem incl_mem (p : Cylinder) : incl p ∈ solidCylinder := ⟨p.1.2, p.2.2⟩

/-- The nearest point of the closed disc on the ray. -/
def toDisc (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    have h : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
    exact le_max_right _ _⟩

theorem continuous_toDisc : Continuous toDisc := by
  have h : ∀ z : ℂ, max 1 ‖z‖ ≠ 0 := fun z => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  exact Continuous.subtype_mk (by fun_prop (disch := exact h _)) _

theorem toDisc_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : (toDisc z : ℂ) = z := by
  simp [toDisc, max_eq_left hz]

theorem toDisc_coe (z : closedBall (0 : ℂ) 1) : toDisc z = z :=
  Subtype.ext (toDisc_of_norm_le (mem_closedBall_zero_iff.1 z.2))

/-- The nearest point of the closed cylinder. -/
def toCylinder (p : ℂ × ℝ) : Cylinder := (toDisc p.1, projIcc 0 1 zero_le_one p.2)

theorem continuous_toCylinder : Continuous toCylinder :=
  (continuous_toDisc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

theorem toCylinder_incl (p : Cylinder) : toCylinder (incl p) = p :=
  Prod.ext (toDisc_coe p.1) (projIcc_val zero_le_one p.2)

theorem incl_toCylinder {p : ℂ × ℝ} (hp : p ∈ solidCylinder) : incl (toCylinder p) = p :=
  Prod.ext (toDisc_of_norm_le (mem_closedBall_zero_iff.1 hp.1))
    (congrArg Subtype.val (projIcc_of_mem zero_le_one hp.2))

/-- The inside of the cylinder as a part of space. -/
def insideChart : OpenPartialHomeomorph Cylinder (ℂ × ℝ) where
  toFun := incl
  invFun := toCylinder
  source := incl ⁻¹' openCylinder
  target := openCylinder
  map_source' _ hp := hp
  map_target' p hp := by
    rw [mem_preimage, incl_toCylinder (DiskCob3.openCylinder_subset hp)]
    exact hp
  left_inv' p _ := toCylinder_incl p
  right_inv' p hp := incl_toCylinder (DiskCob3.openCylinder_subset hp)
  open_source := DiskCob3.isOpen_openCylinder.preimage continuous_incl
  open_target := DiskCob3.isOpen_openCylinder
  continuousOn_toFun := continuous_incl.continuousOn
  continuousOn_invFun := continuous_toCylinder.continuousOn

/-- The cylinder off the wall. -/
def levelChart : OpenPartialHomeomorph Cylinder (I × ℂ) where
  toFun p := (p.2, p.1)
  invFun p := (toDisc p.2, p.1)
  source := {p | ‖(p.1 : ℂ)‖ < 1}
  target := {p | ‖p.2‖ < 1}
  map_source' _ hp := hp
  map_target' p hp := by
    rw [mem_ofPred_eq, toDisc_of_norm_le (mem_ofPred.1 hp).le]
    exact hp
  left_inv' p _ := Prod.ext (toDisc_coe p.1) rfl
  right_inv' p hp := Prod.ext rfl (toDisc_of_norm_le (mem_ofPred.1 hp).le)
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by fun_prop
  continuousOn_invFun :=
    ((continuous_toDisc.comp continuous_snd).prodMk continuous_fst).continuousOn

/-- The direction of slope `m` in the right half-plane. -/
def slopeDir (m : ℝ) : ℂ := (1 + m * Complex.I) / (‖1 + m * Complex.I‖ : ℝ)

theorem norm_slope_pos (m : ℝ) : 0 < ‖1 + m * Complex.I‖ := by
  refine norm_pos_iff.2 fun h => ?_
  simpa using congrArg Complex.re h

theorem continuous_slopeDir : Continuous slopeDir :=
  Continuous.div (by fun_prop) (by fun_prop) fun m => by
    exact_mod_cast (norm_slope_pos m).ne'

theorem norm_slopeDir (m : ℝ) : ‖slopeDir m‖ = 1 := by
  rw [slopeDir, norm_div, Complex.norm_real, norm_norm, div_self (norm_slope_pos m).ne']

theorem re_slopeDir (m : ℝ) : (slopeDir m).re = ‖1 + m * Complex.I‖⁻¹ := by
  rw [slopeDir, Complex.div_ofReal_re]
  simp

theorem im_slopeDir (m : ℝ) : (slopeDir m).im = m * ‖1 + m * Complex.I‖⁻¹ := by
  rw [slopeDir, Complex.div_ofReal_im]
  simp [div_eq_mul_inv]

theorem norm_mul_slopeDir {w : ℂ} (hw : 0 < w.re) : (‖w‖ : ℂ) * slopeDir (w.im / w.re) = w := by
  have h : 1 + ((w.im / w.re : ℝ) : ℂ) * Complex.I = w / (w.re : ℝ) := by
    refine Complex.ext ?_ ?_
    · rw [Complex.div_ofReal_re, div_self hw.ne']
      simp
    · rw [Complex.div_ofReal_im]
      simp
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h0 => ?_)
    simp [h0] at hw
  have hr : (w.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  rw [slopeDir, h, norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le, Complex.ofReal_div]
  field_simp

theorem toDisc_mul {b : ℂ} (hb : ‖b‖ = 1) (s : I) (m : ℝ) :
    (toDisc (s * slopeDir m * b) : ℂ) = s * slopeDir m * b :=
  toDisc_of_norm_le (by
    rw [norm_mul, norm_mul, norm_slopeDir, hb, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg s.2.1]
    exact s.2.2)

/-- The cylinder near the wall over the half-plane about the point `b` of the circle: the radius,
the height and the slope. -/
def wallChart {b : ℂ} (hb : ‖b‖ = 1) : OpenPartialHomeomorph Cylinder ((I × I) × ℝ) where
  toFun p := ((⟨‖(p.1 : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 p.1.2⟩, p.2),
    ((p.1 : ℂ) / b).im / ((p.1 : ℂ) / b).re)
  invFun q := (toDisc (q.1.1 * slopeDir q.2 * b), q.1.2)
  source := {p | 0 < ((p.1 : ℂ) / b).re}
  target := {q | 0 < (q.1.1 : ℝ)}
  map_source' p hp := by
    refine norm_pos_iff.2 fun h => ?_
    rw [mem_ofPred_eq, h, zero_div] at hp
    exact lt_irrefl 0 hp
  map_target' q hq := by
    have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
    rw [mem_ofPred_eq, toDisc_mul hb, mul_div_cancel_right₀ _ hb0, Complex.re_ofReal_mul,
      re_slopeDir]
    exact mul_pos hq (inv_pos.2 (norm_slope_pos _))
  left_inv' p hp := by
    have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
    have h : ‖(p.1 : ℂ)‖ = ‖(p.1 : ℂ) / b‖ := by rw [norm_div, hb, div_one]
    refine Prod.ext ?_ rfl
    change toDisc ((‖(p.1 : ℂ)‖ : ℂ) * slopeDir (((p.1 : ℂ) / b).im / ((p.1 : ℂ) / b).re) * b) = p.1
    rw [h, norm_mul_slopeDir hp, div_mul_cancel₀ _ hb0, toDisc_coe]
  right_inv' q hq := by
    have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
    have hq' : (q.1.1 : ℝ) ≠ 0 := (mem_ofPred.1 hq).ne'
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
    · change ‖(toDisc (q.1.1 * slopeDir q.2 * b) : ℂ)‖ = q.1.1
      rw [toDisc_mul hb, norm_mul, norm_mul, norm_slopeDir, hb, mul_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg q.1.1.2.1]
    · change ((toDisc (q.1.1 * slopeDir q.2 * b) : ℂ) / b).im /
        ((toDisc (q.1.1 * slopeDir q.2 * b) : ℂ) / b).re = q.2
      rw [toDisc_mul hb, mul_div_cancel_right₀ _ hb0, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        re_slopeDir, im_slopeDir, mul_div_mul_left _ _ hq',
        mul_div_cancel_right₀ _ (inv_pos.2 (norm_slope_pos _)).ne']
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    refine ContinuousOn.prodMk (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun p hp => hp.ne'
  continuousOn_invFun := by
    refine Continuous.continuousOn ((continuous_toDisc.comp ?_).prodMk (by fun_prop))
    exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_slopeDir.comp continuous_snd)).mul continuous_const

/-! ### Charts at the boundary -/

theorem exists_endChart {t : I} (ht : t = 0 ∨ t = 1) :
    ∃ ψ : OpenPartialHomeomorph I (EuclideanHalfSpace 1), t ∈ ψ.source ∧ (ψ t).1 0 = 0 := by
  have : t ∈ boundary 1 I := by
    rw [boundary_unitInterval]
    exact ht
  exact this

/-- The surface over a locally flat curve at the top and the bottom. -/
theorem hasBoundaryChartAt_level {S : Set ℂ} {p : Cylinder} (hp : ‖(p.1 : ℂ)‖ < 1)
    (ht : p.2 = 0 ∨ p.2 = 1) (h : HasFlatChartAt 2 1 S p.1) :
    HasBoundaryChartAt 3 2 {q : Cylinder | (q.1 : ℂ) ∈ S} p := by
  obtain ⟨ψ, hψ, hψ0⟩ := exists_endChart ht
  refine HasBoundaryChartAt.of_openPartialHomeomorph levelChart hp (fun q _ => ?_)
    (h.univ_prod ψ hψ hψ0)
  exact (and_iff_right (mem_univ q.2)).symm

/-- A ray is closed. -/
theorem isClosed_rays {B : Set ℂ} (hB : B.Finite) : IsClosed (rays B) := by
  have : rays B = ⋃ b ∈ B, {z : ℂ | z = ‖z‖ * b} := by
    ext z
    simp [rays]
  rw [this]
  exact hB.isClosed_biUnion fun b _ => isClosed_eq continuous_id (by fun_prop)

/-- The surface over the rays at the wall. -/
theorem hasBoundaryChartAt_wall {B : Set ℂ} (hB : B.Finite) {p : Cylinder} (hp : (p.1 : ℂ) ∈ B)
    (hp1 : ‖(p.1 : ℂ)‖ = 1) : HasBoundaryChartAt 3 2 {q : Cylinder | (q.1 : ℂ) ∈ rays B} p := by
  have hb0 : (p.1 : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hp1]; exact one_ne_zero)
  -- the wall, with the radius and the height as coordinates
  have hΘ : ((1 : I), p.2) ∈ boundary 2 (I × I) := by
    refine (mem_boundary_prod_iff_of_halfSpace_charts (k := 1)
      (exists_halfSpaceChart_unitInterval 1) (exists_halfSpaceChart_unitInterval p.2)).2 (Or.inl ?_)
    rw [boundary_unitInterval]
    exact Or.inr rfl
  obtain ⟨Θ, hΘ, hΘ0⟩ := hΘ
  let φ : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x => !₂[x]
      invFun := fun v => v 0
      left_inv := fun x => rfl
      right_inv := fun v => by
        ext i
        rw [Subsingleton.elim i 0]
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have key := hasBoundaryChartAt_prod_singleton Θ φ.toOpenPartialHomeomorph hΘ hΘ0
    (mem_univ (0 : ℝ)) (by
      ext i
      rw [Subsingleton.elim i 0]
      rfl)
  have hW : IsOpen {q : Cylinder | (q.1 : ℂ) ∉ rays (B \ {(p.1 : ℂ)})} :=
    (isClosed_rays (hB.subset sdiff_subset)).isOpen_compl.preimage (by fun_prop)
  have hpW : (p.1 : ℂ) ∉ rays (B \ {(p.1 : ℂ)}) := by
    rintro ⟨b, ⟨hb, hbp⟩, h⟩
    rw [hp1, Complex.ofReal_one, one_mul] at h
    exact hbp h.symm
  have hval : wallChart hp1 p = ((1, p.2), 0) := by
    refine Prod.ext (Prod.ext (Subtype.ext hp1) rfl) ?_
    change ((p.1 : ℂ) / p.1).im / ((p.1 : ℂ) / p.1).re = 0
    rw [div_self hb0]
    simp
  refine HasBoundaryChartAt.of_openPartialHomeomorph (S' := univ ×ˢ {0})
    ((wallChart hp1).restrOpen _ hW) ⟨?_, hpW⟩ (fun q hq => ?_) ?_
  · change 0 < ((p.1 : ℂ) / p.1).re
    rw [div_self hb0]
    simp
  · obtain ⟨hq, hqW⟩ := hq
    have hq : 0 < ((q.1 : ℂ) / p.1).re := hq
    have hqW : (q.1 : ℂ) ∉ rays (B \ {(p.1 : ℂ)}) := hqW
    have : (q.1 : ℂ) ∈ rays B ↔ ((q.1 : ℂ) / p.1).im = 0 := by
      constructor
      · rintro ⟨b, hb, h⟩
        obtain rfl : b = p.1 := by
          by_contra hne
          exact hqW ⟨b, ⟨hb, hne⟩, h⟩
        rw [h, mul_div_cancel_right₀ _ hb0, Complex.ofReal_im]
      · intro h
        have h1 : (q.1 : ℂ) / p.1 = (((q.1 : ℂ) / p.1).re : ℝ) := Complex.ext rfl (by simpa using h)
        have h2 : ‖(q.1 : ℂ)‖ = ((q.1 : ℂ) / p.1).re := by
          have := congrArg norm h1
          rwa [norm_div, hp1, div_one, Complex.norm_real, Real.norm_of_nonneg hq.le] at this
        exact ⟨_, hp, by rw [h2, ← h1, div_mul_cancel₀ _ hb0]⟩
    refine this.trans ?_
    change _ ↔ (wallChart hp1 q) ∈ univ ×ˢ {0}
    rw [mem_prod, and_iff_right (mem_univ _), mem_singleton_iff]
    exact (div_eq_zero_iff.trans (or_iff_left hq.ne')).symm
  · change HasBoundaryChartAt 3 2 (univ ×ˢ {0}) (wallChart hp1 p)
    rw [hval]
    exact key

/-- **A cobordism is a proper surface of the closed cylinder.** -/
theorem isProperSubmanifold_incl {B : Set ℂ} (hB : B.Finite) {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism S S' C) : IsProperSubmanifold 3 2 (incl ⁻¹' C) := by
  refine ⟨by norm_num, hC.isCompact.isClosed.preimage continuous_incl, fun p hp => ?_⟩
  have hp' : incl p ∈ C := hp
  rcases (mem_closedBall_zero_iff.1 p.1.2).lt_or_eq with hz | hz
  · -- a set that is a curtain at the levels of an open set
    have level : ∀ {T : DiskCob3 B} {W : Set I}, IsOpen W → p.2 ∈ W → (p.2 = 0 ∨ p.2 = 1) →
        (∀ (q : Cylinder), q.2 ∈ W → (incl q ∈ C ↔ (q.1 : ℂ) ∈ T.curve)) →
        HasBoundaryChartAt 3 2 (incl ⁻¹' C) p := fun {T W} hW hpW ht h =>
      (hasBoundaryChartAt_level hz ht (T.isFlat _ ((h p hpW).1 hp') hz)).of_inter_eq
        (hW.preimage continuous_snd) hpW (by
          ext q
          exact and_congr_left fun hq => (h q hq).symm)
    by_cases h1 : p.2 = 1
    · obtain ⟨ε, hε, h⟩ := hC.exists_top
      exact Or.inr (level (W := {t | 1 - ε < t}) (isOpen_lt continuous_const continuous_subtype_val)
        (by rw [h1]; exact sub_lt_self 1 hε) (Or.inr h1) fun q hq => h q.1 q.2 hq q.2.2.2)
    by_cases h0 : p.2 = 0
    · obtain ⟨ε, hε, h⟩ := hC.exists_bottom
      exact Or.inr (level (W := {t | t < ε}) (isOpen_lt continuous_subtype_val continuous_const)
        (by rw [h0]; exact hε) (Or.inl h0) fun q hq => h q.1 q.2 q.2.2.1 hq)
    have hin : incl p ∈ openCylinder := DiskCob3.mem_openCylinder.2
      ⟨hz, unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    exact Or.inl (HasFlatChartAt.of_openPartialHomeomorph insideChart hin (fun _ _ => Iff.rfl)
      (hC.isFlat _ hp' hin))
  · obtain ⟨r, hr, h⟩ := hC.exists_radial
    obtain ⟨b, hb, hbp⟩ := (h p.1 p.2 (by rw [hz]; exact hr) hz.le p.2.2.1 p.2.2.2).1 hp'
    rw [hz, Complex.ofReal_one, one_mul] at hbp
    refine Or.inr ((hasBoundaryChartAt_wall hB (by rwa [hbp]) hz).of_inter_eq
      (W := {q | r < ‖(q.1 : ℂ)‖}) (isOpen_lt continuous_const (by fun_prop))
      (by rw [mem_ofPred_eq, hz]; exact hr) ?_)
    ext q
    exact and_congr_left fun hq => (h q.1 q.2 hq (mem_closedBall_zero_iff.1 q.1.2) q.2.2.1
      q.2.2.2).symm

end BarNatan.DiscSystem

/-
The lifted arcs and the cores of the handles bound the vertical strips under the surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.DiagramCurves

/-!
# The rims of the cores

The landed arcs lifted to the surface of the diagram are the top of the finger over the cores
outside the marked disc, so with the cores of the handles on the boundary they are the top and
the bottom of the strips of columns over those cores.  The images of the marked disc and of its
complement on the boundary are also found.

## Main results

* `BorderedFloer.IsLanded.range_arcCurve_congr`.
* `BorderedFloer.image_markedDisc`, `BorderedFloer.image_markedComplement`.
* `BorderedFloer.IsMiddleSurface.capMap_rim`: the rim of a core.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {k : ℕ} {Z : PointedMatchedCircle k}
  {ψ : Z.Surface ≃ₜ M.carrier}

/-- A point of the plane in polar form with the turn. -/
theorem exists_turn_eq (z : ℂ) :
    ∃ t : ℝ, (‖z‖ : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) = z := by
  refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The marked disc on the boundary. -/
theorem image_markedDisc :
    (fun x => column W f δ c Θ 0 (ψ x)) '' PointedMatchedCircle.Surface.markedDisc Z =
      column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) := by
  ext q
  constructor
  · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
    refine ⟨_, ⟨(r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I), ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_of_nonneg hr.1]
      exact hr.2
    · simp only
      rw [Z.polar_eq_planePoint ⟨hr.1, hr.2.trans (by norm_num)⟩]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := exists_turn_eq z
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨_, ⟨‖z‖, t, ⟨norm_nonneg z, hz⟩, rfl⟩, ?_⟩
    simp only
    rw [Z.polar_eq_planePoint ⟨norm_nonneg z, hz.trans (by norm_num)⟩, ht]

/-- The closure of the rest of the boundary. -/
theorem image_markedComplement :
    (fun x => column W f δ c Θ 0 (ψ x)) '' PointedMatchedCircle.Surface.markedComplement Z =
      column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ := by
  ext q
  constructor
  · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
    refine ⟨_, fun ⟨z, hz, he⟩ => ?_, rfl⟩
    rw [Z.polar_eq_planePoint ⟨le_trans (by norm_num) hr.1, hr.2⟩] at he
    have hn := congrArg norm (Z.eq_of_planePoint_eq ((mem_ball_zero_iff.1 hz).trans (by norm_num))
      (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg (le_trans (by norm_num) hr.1)]
        exact hr.2) (ψ.injective he))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (le_trans (by norm_num) hr.1)] at hn
    linarith [mem_ball_zero_iff.1 hz, hr.1]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := exists_planePoint_eq (ψ.symm x)
    have hz' : 1 / 2 ≤ ‖z‖ := not_lt.1 fun hlt =>
      hx ⟨z, mem_ball_zero_iff.2 hlt, by simp [hzx]⟩
    obtain ⟨t, ht⟩ := exists_turn_eq z
    refine ⟨_, ⟨‖z‖, t, ⟨hz', hz⟩, rfl⟩, ?_⟩
    simp only
    rw [Z.polar_eq_planePoint ⟨norm_nonneg z, hz⟩, ht, hzx, ψ.apply_symm_apply]

namespace IsLanded

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (h : IsLanded W f v δ low high c Θ ψ)

include F h

/-- The arcs of the same pair have the same points. -/
theorem range_arcCurve_congr {p p' : Fin (4 * k)} (hp : Z.matching p = Z.matching p') :
    range (h.arcCurve F p) = range (h.arcCurve F p') := by
  have key : ∀ {a a' : Fin (4 * k)}, Z.matching a = Z.matching a' →
      range (h.arcCurve F a) ⊆ range (h.arcCurve F a') := fun {a a'} ha => by
    rintro _ ⟨u, rfl⟩
    obtain ⟨u', hu'⟩ : Z.coreLoop a u ∈ range (Z.coreLoop a') := by
      rw [Z.mem_range_coreLoop, ← ha, ← Z.mem_range_coreLoop]
      exact mem_range_self u
    exact ⟨u', Subtype.ext (by simp [arcCurve, hu'])⟩
  exact Subset.antisymm (key hp) (key hp.symm)

omit [IsEmpty N.carrier] F in
/-- The radii at the middles of the sides miss the feet. -/
theorem radius_notMem (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ψ (Z.planePoint ((r : ℂ) *
      Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I))) ∉
        columnFeet W f δ low Θ := by
  obtain ⟨u, hu⟩ := (Z.mem_range_coreLoop q _).2 (.inr ⟨q, r, rfl, hr, rfl⟩)
  exact hu ▸ h.coreLoop_notMem q u

/-- **The map on a radius**: the point at radius `r` is raised to the floor over the radius
`capRadius (16 r / 11)`. -/
theorem capMap_radius (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    let ε := Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I)
    capMap W f δ c Θ ψ (column W f δ c Θ c (ψ (Z.planePoint ((r : ℂ) * ε)))) =
      column W f δ c Θ (floorHeight c (capRadius (16 / 11 * r)))
        (ψ (Z.planePoint ((capRadius (16 / 11 * r) : ℂ) * ε))) := by
  intro ε
  have hn : ∀ {s : ℝ}, 0 ≤ s → ‖(s : ℂ) * ε‖ = s := fun hs => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hs]
  rcases lt_or_ge r (11 / 16) with hlt | hge
  · set u : ℂ := ((16 / 11 * r : ℝ) : ℂ) * conj ε with hudef
    have hun : ‖u‖ = 16 / 11 * r := by
      rw [norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_of_nonneg (by linarith [hr.1])]
    have hu : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by rw [hun]; linarith)
    have hconj : ∀ s : ℝ, conj ((s : ℂ) * conj ε) = s * ε := fun s => by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    have he : column W f δ c Θ c (ψ (Z.planePoint ((r : ℂ) * ε))) = levelDisc W f δ c Θ ψ u := by
      rw [levelDisc, landedPoint, hudef, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        hconj, show (11 / 16 : ℝ) * (16 / 11 * r) = r by ring]
    have hpolar : capPolar u = ((capRadius (16 / 11 * r) : ℝ) : ℂ) * conj ε := by
      rw [capPolar, hun, hudef, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ (by linarith [hr.1] : (16 / 11 * r : ℝ) ≠ 0)]
    rw [he, h.capMap_levelDisc F hu, capPoint, hun, landedPoint, hpolar, hconj,
      floorHeight_of_half_lt F.middle_pos
        (capRadius_mem ⟨by linarith [hr.1], by linarith⟩).1]
  · have hg : capRadius (16 / 11 * r) = r := by
      rw [capRadius_of_le (by linarith)]
      ring
    rw [hg, floorHeight_of_le F.middle_pos.le (by linarith), IsLanded.capMap_eq_self]
    rintro ⟨u, hu, he⟩
    rw [mem_closedBall_zero_iff] at hu
    have hnu : ‖conj ((11 / 16 : ℝ) • u)‖ = 11 / 16 * ‖u‖ := by
      rw [Complex.norm_conj, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := F.injOn_column
      (F.middle_mem_domain (h.disc_notMem (conj ((11 / 16 : ℝ) • u)) (by linarith))
        ⟨F.middle_pos.le, le_rfl⟩)
      (F.middle_mem_domain (h.radius_notMem q hr) ⟨F.middle_pos.le, le_rfl⟩) he
    have h2 := congrArg norm (Z.eq_of_planePoint_eq (by linarith)
      (by rw [hn hr.1.le]; exact hr.2) (ψ.injective (congrArg Prod.snd h1)))
    rw [hnu, hn hr.1.le] at h2
    linarith

end IsLanded

namespace IsMiddleSurface

variable [IsEmpty N.carrier] [ChartedSpace ℂ (middleLevel W f c)]
  {E : OpenPartialHomeomorph (middleLevel W f c) ℂ} (S : IsMiddleSurface W f v δ c Θ ψ E)
  (F : IsMiddleFlow W f v δ low high top c v' Θ) (h : IsLanded W f v δ low high c Θ ψ)

include S F h

/-- **The rim of a core**: the lifted arc and the core of the handle are the top and the bottom
of the strip of columns over the core. -/
theorem capMap_rim (p : Fin (4 * k)) :
    ((fun z : middleLevel W f c => capMap W f δ c Θ ψ z) ''
        (range (h.arcCurve F p) \ {E.symm 0})) ∪
      (fun x => column W f δ c Θ 0 (ψ x)) ''
        PointedMatchedCircle.Surface.handleCore Z (Z.matching p) =
    (fun x => column W f δ c Θ (fingerTop c ψ x) x) ''
        (ψ '' PointedMatchedCircle.Surface.handleCore Z (Z.matching p)) ∪
      column W f δ c Θ 0 '' (ψ '' PointedMatchedCircle.Surface.handleCore Z (Z.matching p)) := by
  have hmid : ∀ (q : Fin (4 * k)) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      PointedMatchedCircle.Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k)) =
        Z.planePoint ((r : ℂ) *
          Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I)) := fun q r hr => by
    rw [Z.polar_eq_planePoint hr, PointedMatchedCircle.midAngle, mul_div_assoc]
  have hnorm : ∀ (q : Fin (4 * k)) {r : ℝ}, 0 ≤ r →
      ‖(r : ℂ) * Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I)‖ = r :=
    fun q r hr => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]
  have hgr : ∀ {r : ℝ}, r ∈ Ioc (0 : ℝ) 1 → capRadius (16 / 11 * r) ∈ Ioc (1 / 2 : ℝ) 1 :=
    fun {r} hr => by
      refine ⟨capRadius_zero ▸ capRadius_strictMono (by linarith [hr.1]),
        (capRadius_strictMono.monotone (show 16 / 11 * r ≤ 16 / 11 by linarith [hr.2])).trans_eq ?_⟩
      rw [capRadius_of_le (by norm_num)]
      norm_num
  ext x
  constructor
  · rintro (⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩ | ⟨y, hy, rfl⟩)
    swap; · exact .inr ⟨ψ y, mem_image_of_mem ψ hy, rfl⟩
    rcases (Z.mem_range_coreLoop p _).1 (mem_range_self u) with h0 | ⟨q, r, hq, hr, he⟩
    · refine absurd (Subtype.ext ?_) hu
      rw [S.eq_levelDisc 0 (mem_ball_self one_pos), smul_zero]
      simp [IsLanded.arcCurve, levelDisc, landedPoint, h0]
    obtain ⟨h1, h2⟩ := hgr hr
    refine .inl ⟨_, mem_image_of_mem ψ
      ⟨q, capRadius (16 / 11 * r), hq, ⟨h1.le, h2⟩, rfl⟩, ?_⟩
    simp only [IsLanded.arcCurve]
    rw [he, h.capMap_radius F q hr, hmid q ⟨by linarith, h2⟩,
      fingerTop_planePoint c ψ (by rw [hnorm q (by linarith)]; exact h2),
      hnorm q (by linarith)]
  · rintro (⟨_, ⟨y, ⟨q, r, hq, hr, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    swap; · exact .inr ⟨y, hy, rfl⟩
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hr.1, hr.2⟩
    simp only
    rw [hmid q hr', fingerTop_planePoint c ψ (by rw [hnorm q hr'.1]; exact hr.2), hnorm q hr'.1]
    rcases hr.1.eq_or_lt with he | hlt
    · exact .inr ⟨_, ⟨q, r, hq, hr, rfl⟩, by
        simp only
        rw [hmid q hr', floorHeight_of_le_half F.middle_pos he.ge]⟩
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Ioc (f := fun s => capRadius (16 / 11 * s))
      (show (0 : ℝ) ≤ 1 by norm_num)
      (contDiff_capRadius.continuous.comp (continuous_const.mul continuous_id)).continuousOn
      (show r ∈ Ioc (capRadius (16 / 11 * 0)) (capRadius (16 / 11 * 1)) by
        rw [mul_zero, mul_one, capRadius_zero, capRadius_of_le (by norm_num)]
        norm_num
        exact ⟨hlt, hr.2⟩)
    dsimp only at hsr
    obtain ⟨u, hu⟩ := (Z.mem_range_coreLoop p (Z.planePoint ((s : ℂ) *
      Complex.exp ((PointedMatchedCircle.midAngle q : ℂ) * Complex.I)))).2
      (.inr ⟨q, s, hq, hs, rfl⟩)
    refine .inl ⟨_, ⟨mem_range_self u, fun h0 => ?_⟩, ?_⟩
    · have hu1 : u = 1 := h.injective_arcCurve F p (h0.trans (S.arcCurve_one F h p).symm)
      rw [hu1, PointedMatchedCircle.coreLoop, if_pos rfl] at hu
      have h3 := congrArg norm
        (Z.eq_of_planePoint_eq (by simp) (by rw [hnorm q hs.1.le]; exact hs.2) hu)
      rw [norm_zero, hnorm q hs.1.le] at h3
      exact hs.1.ne h3
    · simp only [IsLanded.arcCurve]
      rw [hu, h.capMap_radius F q hs, hsr]

end IsMiddleSurface

end BorderedFloer

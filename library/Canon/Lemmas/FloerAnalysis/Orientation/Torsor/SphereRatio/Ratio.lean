/-
The ratio of two systems over a disc with constant boundary.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Avoiding
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Disc
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Representatives
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Splicing

/-!
# Discs with constant boundary do not tell two systems apart

The class of a disc that is constant on the boundary circle is the class of the constant disc with
a sphere spliced in.  Over the constant disc two systems of orientations agree, and sums with
spheres keep their ratio, so they agree over such a class.

## Main results

* `FloerAnalysis.Orientation.isModelFraming_noBorder`: the constant operator is invertible.
* `FloerAnalysis.Orientation.eq_of_isInsertion`: inserted spheres keep the ratio.
* `FloerAnalysis.Orientation.hasSignRatio_one_of_const`: the ratio is one.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-! ### The constant operator -/

/-- The constant potential of the ends `a`, `a`. -/
theorem isPotential_diagI (a : Fin d → ℝ) : IsPotential a a (fun _ => diagI a) :=
  isPotential_of_endLimits contDiffOn_const (EndLimit.const _ _) (EndLimit.const _ _)

/-- **The operator of a constant generic potential is invertible**: it is framed by the border
with no unknown and no equation. -/
theorem isModelFraming_noBorder {a : Fin d → ℝ} (ha : IsGeneric a) :
    IsModelFraming (noBorder d) (fun _ => diagI a) := by
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun _ => diagI a
  have hR := (stripModel d).realises a a S ha ha (isPotential_diagI a)
  have hL := (stripModel d).isFredholm a a S ha ha (isPotential_diagI a)
  have hind : (modelMap d S).toLinearMap.index = 0 := by
    rw [modelMap, (isFredholm_index_modelOperator two_lt_four four_ne_top ha ha
      (isPotential_diagI a)).2, sub_self]
  have hinj : Function.Injective (modelMap d S) := by
    obtain ⟨C, hC⟩ := CR.exists_norm_le_crOperator_const (d := d) two_lt_four four_ne_top a ha
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
    rw [modelMap, TR.linOperator_eq_crOperator (fun _ _ v => by simp [Gauge.mulI])
      continuousOn_const
      ⟨‖diagI a‖, fun _ _ => le_rfl⟩] at hξ
    have h : ‖ξ‖ ≤ C * ‖CR.crOperator (CR.diagTerm fun k _ => a k) ξ‖ := hC ξ
    rw [show (CR.crOperator (CR.diagTerm fun k _ => a k) ξ) = 0 from hξ, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hsurj : Function.Surjective (modelMap d S) := by
    have : FiniteDimensional ℝ (StripE d ⧸ (modelMap d S).range) := hL.finite_coker
    have hker : (modelMap d S).toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.2 hinj
    rw [LinearMap.index, hker, finrank_bot, Nat.cast_zero, zero_sub, neg_eq_zero,
      Nat.cast_eq_zero] at hind
    have : Subsingleton (StripE d ⧸ (modelMap d S).toLinearMap.range) :=
      Module.finrank_zero_iff.1 hind
    exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 this)
  refine ((realisation d).isFraming_iff hR hL (noBorder d) (fun j => j.elim0) (fun i => i.elim0)
    (fun i => i.elim0) fun i => i.elim0).2 ⟨?_, fun z => ?_⟩
  · rintro ⟨x, p⟩ ⟨y, q⟩ h
    refine Prod.ext (hinj ?_) (funext fun j => j.elim0)
    have h1 : modelMap d S x + ∑ j : Fin 0, _ = modelMap d S y + ∑ j : Fin 0, _ :=
      congrArg Prod.fst ((bordered_apply _ _ _ _ (x, p)).symm.trans
        (h.trans (bordered_apply _ _ _ _ (y, q))))
    simpa using h1
  · obtain ⟨x, hx⟩ := hsurj z.1
    refine ⟨(x, Fin.elim0), Prod.ext ?_ (funext fun i => i.elim0)⟩
    rw [bordered_apply]
    show modelMap d S x + ∑ j : Fin 0, _ = z.1
    simpa using hx

/-! ### Inserted spheres keep the ratio -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o o' : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
  {φ φ' : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Inserted spheres keep the ratio.**  Two representatives in complex frames whose maps differ
by a sphere spliced into a disc and whose potentials differ by an insertion with the zeros in
this disc, equal to the change of frame outside it, have one ratio. -/
theorem eq_of_isInsertion (hJ : J ∈ 𝒥)
    (hJI : ∀ (s : ℝ) (y : X) (v : Fin d → ℂ), (show Fin d → ℂ from J s y v) = Complex.I • v)
    {w w' : ℝ × ℝ → X} {Ψ Ψ' S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hu : ∀ q, IsUnit (Ψ q) ∧ Commute (Ψ q) (Gauge.mulI d))
    (hu' : ∀ q, IsUnit (Ψ' q) ∧ Commute (Ψ' q) (Gauge.mulI d))
    (hr : (frameRep w Ψ S).IsOver φ) (hr' : (frameRep w' Ψ' S').IsOver φ') {n : ℕ}
    {a b : Fin d → ℝ} {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
    (h : IsInsertion a b S S' M p v) (ha : IsGeneric a) (hb : IsGeneric b)
    {Sph : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ} (hsp : StripRep.IsSpliced w w' Sph c ρ)
    (hp : ∀ k, StripRep.distFrom c (p k) < ρ)
    (hout : ∀ q ∈ HeegaardFloer.strip, ρ ≤ StripRep.distFrom c q →
      w' q = w q ∧ Ψ' q * M q = Ψ q)
    {ε ε' : ℤˣ} (hε : IsRatioAt o o' φ J (frameRep w Ψ S) ε)
    (hε' : IsRatioAt o o' φ' J (frameRep w' Ψ' S') ε') : ε = ε' := by
  obtain ⟨f, Q, hf, hQ⟩ := h.exists_framing_isLift ha hb
  have hJframe : ∀ {w₀ : ℝ × ℝ → X} {Φ S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      (∀ q, IsUnit (Φ q) ∧ Commute (Φ q) (Gauge.mulI d)) → ∀ q v',
        (frameRep w₀ Φ S₀).coframe q (show Fin d → ℂ from J q.1 ((frameRep w₀ Φ S₀).map q)
          ((frameRep w₀ Φ S₀).frame q v')) = Complex.I • v' := by
    intro w₀ Φ S₀ hΦ q v'
    show Ring.inverse (Φ q) (show Fin d → ℂ from J q.1 (w₀ q) (Φ q v')) = _
    rw [hJI, ← commute_mulI_iff.1 (hΦ q).2]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hΦ q).1) _
  have hs : (frameRep w Ψ S).IsSphereSum J (frameRep w' Ψ' S') M p v :=
    { almostComplex := fun s _ y v' => (hJI s y _).trans
        ((congrArg (Complex.I • ·) (hJI s y v')).trans (by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul]))
      isFramed := ⟨⟨hr.2.1, hr.2.2.1⟩, ⟨hr'.2.1, hr'.2.2.1⟩⟩
      exists_sphere := ⟨Sph, c, ρ, hsp, hp, fun q hq hd => ⟨(hout q hq hd).1, by
        show M q = Ring.inverse (Ψ' q) * Ψ q
        rw [← (hout q hq hd).2, ← mul_assoc, Ring.inverse_mul_cancel _ (hu' q).1, one_mul]⟩⟩
      injective := h.injective
      contDiffOn := h.contDiffOn
      map_complexStructure := fun q hq v' => by
        rw [hJframe hu, hJframe hu', h.map_smul_I q hq]
      bijective := h.bijective
      surjective := h.surjective
      eq_zero_iff := h.eq_zero_iff
      simpleZero := h.simpleZero
      apply_complexStructure := fun k v' => by
        rw [hJframe hu', h.apply_smul_I]
      operator_comp := fun ξ hξ => by
        rw [operator_frameRep hu hJI, operator_frameRep hu' hJI]
        exact h.operator_comp ξ hξ }
  have hf' : (StripRep.sphereSumBorder f M Q p v).IsFraming ((frameRep w' Ψ' S').operator J)
      (stripSections d) (stripTargets d) (stripForms d) := by
    rw [operator_frameRep hu' hJI]
    exact h.isFraming_of_isLift ha hb hf hQ
  exact (hε.sphereSum hJ hr hr' hs hQ.eq (by rw [operator_frameRep hu hJI]; exact hf)
    hf').unique hε' hJ hr' hf'

/-! ### The ratio -/

/-- On the edges the frames are not turned. -/
theorem turn_edge (k : ℤ) (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * k * turnAngle (0, t)) = 1 ∧
      Complex.exp (2 * Real.pi * Complex.I * k * turnAngle (1, t)) = 1 := by
  refine ⟨Complex.exp_eq_one_iff.2 ⟨0, ?_⟩,
    Complex.exp_eq_one_iff.2 ⟨if 0 < t then k else 0, ?_⟩⟩
  · simp only [turnAngle, phaseStep, scaled,
      blend_of_le (show (16 : ℝ) * (0 - 1 / 2) ≤ -1 by norm_num)]
    simp
  · simp only [turnAngle, phaseStep, scaled,
      blend_of_ge (show (1 : ℝ) ≤ 16 * (1 - 1 / 2) by norm_num)]
    split_ifs <;> push_cast <;> ring

/-- The frames of the crossing, rotated, carry `ℝ^d` to the tangent spaces on the edges. -/
theorem image_crossingFrame {Tα Tβ : Set X} (F : FramedTori (d := d) Tα Tβ) {x : X}
    (hx : x ∈ Tα ∩ Tβ) :
    (((F.frameβ x).restrictScalars ℝ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) *
        TR.endRotation (F.angle x) 1) '' realVectors d = tangentVectors Tα x ∧
      (((F.frameβ x).restrictScalars ℝ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) *
        TR.endRotation (F.angle x) 0) '' realVectors d = tangentVectors Tβ x := by
  constructor
  · rw [← F.image_α x hx.1]
    exact image_congr fun v _ => (F.rotation x hx v).symm
  · rw [← F.image_β x hx.2]
    refine image_congr fun v _ => ?_
    show F.frameβ x (TR.endRotation (F.angle x) 0 v) = F.frameβ x v
    congr 1
    funext i
    simp [TR.endRotation_apply]

variable [NeZero d] [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

set_option maxHeartbeats 800000 in
-- the representatives are large terms
/-- **A disc with constant boundary has ratio one.**  Two systems of orientations, with one ratio
over the class of a disc that is constant on the boundary circle, agree over this class. -/
theorem hasSignRatio_one_of_const (F : FramedTori (d := d) Tα Tβ) (hJ : J ∈ 𝒥)
    (hJI : ∀ (s : ℝ) (y : X) (v : Fin d → ℂ), (show Fin d → ℂ from J s y v) = Complex.I • v)
    {φ : WhitneyClass Tα Tβ (x : X) x}
    (hφ : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ (x : X) x u),
      Quot.mk _ ⟨u, h⟩ = φ ∧
        ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x)
    (hε : ∃ ε : ℤˣ, HasSignRatio o o' φ ε) : HasSignRatio o o' φ 1 := by
  obtain ⟨u, hu, hφu, hux⟩ := hφ
  obtain ⟨ε, hε⟩ := hε
  obtain ⟨v, hv, hvx, u', hu', hclass, hmap⟩ := exists_boxMap (d := d) hu hux
  set a : Fin d → ℝ := F.angle (x : X)
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (F.frameβ (x : X)).restrictScalars ℝ
  have ha : IsGeneric a := F.isGeneric _ x.2
  have hB : IsUnit B ∧ Commute B (Gauge.mulI d) :=
    ⟨ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β _ x.2.2),
      commute_mulI_iff.2 fun z => map_smul (F.frameβ (x : X)) Complex.I z⟩
  obtain ⟨k, Ψ, hΨu, hΨs, hΨout⟩ := exists_boxFrame hv hvx hB a
  set w : ℝ × ℝ → X := fun q => v (scaled q)
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ w :=
    hv.comp (contMDiff_iff_contDiff.2 contDiff_scaled)
  -- the constant representative
  set Ψ₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => B * TR.endRotation a q.1
  have hu₀ : ∀ q, IsUnit (Ψ₀ q) ∧ Commute (Ψ₀ q) (Gauge.mulI d) := fun q =>
    ⟨hB.1.mul (isUnit_endRotation _ _), hB.2.mul_left (commute_endRotation _ _)⟩
  set r₀ : StripRep d X := frameRep (fun _ => (x : X)) Ψ₀ (fun _ => diagI a)
  set u₀ : C(Metric.closedBall (0 : ℂ) 1, X) := ContinuousMap.const _ (x : X)
  have hu₀W : IsWhitneyDisk Tα Tβ (x : X) x u₀ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  set φ₀ : WhitneyClass Tα Tβ (x : X) x := Quot.mk _ ⟨u₀, hu₀W⟩
  have hend₀ : ∀ σ : ℤˣ, r₀.HasEnd (x : X) σ := fun σ =>
    hasEnd_frameRep (R := 0) hB.1 (chartDeriv_self _) (fun q _ _ => ⟨rfl, rfl⟩) (EndLimit.const _ σ)
  have hedge : ∀ t : ℝ, Ψ₀ (1, t) '' realVectors d = tangentVectors Tα (x : X) ∧
      Ψ₀ (0, t) '' realVectors d = tangentVectors Tβ (x : X) :=
    fun _ => image_crossingFrame F x.2
  have hr₀ : r₀.IsOver φ₀ :=
    isOver_frameRep hu₀ contMDiff_const
      (fun q z _ => (contDiff_const.clm_comp
        (contDiff_const.clm_comp ((TR.contDiff_endRotation a).comp contDiff_fst))).contDiffAt)
      contDiffOn_const
      ⟨u₀, hu₀W, rfl, fun q _ => by simp [u₀, diskExtension]⟩ hedge (hend₀ _) (hend₀ _)
  have hb₀ : (noBorder d).IsFraming (r₀.operator J) (stripSections d) (stripTargets d)
      (stripForms d) := by
    rw [operator_frameRep hu₀ hJI]
    exact isModelFraming_noBorder ha
  have h₀ : IsRatioAt o o' φ₀ J r₀ 1 := by
    refine isRatioAt_of_framing hJ hr₀ hb₀ ?_
    rw [sign_noBorder o hJ hr₀ (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hb₀,
      sign_noBorder o' hJ hr₀ (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hb₀]
    simp
  -- the representative with the sphere
  set n : ℕ := k.natAbs
  obtain ⟨cw, hcw, hcw'⟩ : ∃ cw : ℤ, cw * n = -k ∧ (cw = -1 ∨ cw = 1) := by
    rcases le_total 0 k with hk | hk
    · exact ⟨-1, by rw [Int.natCast_natAbs, abs_of_nonneg hk]; ring, Or.inl rfl⟩
    · exact ⟨1, by rw [Int.natCast_natAbs, abs_of_nonpos hk]; ring, Or.inr rfl⟩
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => diagI a + (cw : ℝ) • firstEntry d (logDbar (zeroFactor n) q)
  have hS : IsPotential a (shiftEnd k a) S := by
    have h := isPotential_logDbar n a cw
    rwa [hcw, neg_neg] at h
  set r : StripRep d X := frameRep w Ψ S
  have hwx : ∀ q : ℝ × ℝ, 1 ≤ |(scaled q).1| ∨ 1 ≤ |(scaled q).2| → w q = x := fun q h => hvx _ h
  have hleft : r.HasEnd (x : X) (-1) := by
    refine hasEnd_frameRep (R := 3) (a := a) hB.1 (chartDeriv_self _) (fun q _ hq => ?_)
      hS.endLimit_left
    simp at hq
    have h1 : (scaled q).2 ≤ -1 := by simp [scaled]; linarith
    refine ⟨hwx q (Or.inr (le_abs.2 (Or.inr (by linarith)))), ?_⟩
    rw [hΨout q (Or.inr (Or.inl h1)), turnAngle, phaseShare,
      Real.smoothTransition.zero_of_nonpos (by linarith), if_neg (by linarith)]
    simp [firstScale_one]
  have hright : r.HasEnd (x : X) 1 := by
    refine hasEnd_frameRep (R := 3) (a := shiftEnd k a) hB.1 (chartDeriv_self _) (fun q _ hq => ?_)
      hS.endLimit_right
    simp at hq
    have h1 : 3 ≤ (scaled q).2 := by simp [scaled]; linarith
    refine ⟨hwx q (Or.inr (le_abs.2 (Or.inl (by linarith)))), ?_⟩
    rw [hΨout q (Or.inr (Or.inr h1)), turnAngle, phaseShare,
      Real.smoothTransition.one_of_one_le (by linarith), if_pos (by linarith), mul_assoc,
      ← endRotation_mul_firstScale]
    simp
  have hr : r.IsOver φ := by
    refine isOver_frameRep hΨu hw hΨs hS.contDiffOn ⟨u', hu', hclass.trans hφu, hmap⟩
      (fun t => ?_) hleft hright
    have h0 : 1 ≤ |(scaled (0, t)).1| := by norm_num [scaled]
    have h1 : 1 ≤ |(scaled (1, t)).1| := by norm_num [scaled]
    rw [hwx _ (Or.inl h0), hwx _ (Or.inl h1), hΨout _ (Or.inl h0), hΨout _ (Or.inl h1),
      (turn_edge k t).1, (turn_edge k t).2, firstScale_one, mul_one, mul_one]
    exact hedge t
  -- the sphere
  have hhalf : ∀ q, StripRep.distFrom ((1 / 2 : ℝ), (0 : ℝ)) q ≤ 7 / 16 →
      q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun q h => by
    obtain ⟨z, rfl, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) q
    rw [distFrom_add] at h
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans h)
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp <;> linarith
  have hball : ∀ z : ℂ, 7 / 16 / 3 ≤ ‖z‖ →
      w (((1 / 2 : ℝ), (0 : ℝ)) + Complex.equivRealProdCLM z) = (x : X) := fun z hz => by
    refine hwx _ ?_
    by_contra h
    simp [scaled, abs_mul] at h
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hpts : ∀ j, StripRep.distFrom ((1 / 2 : ℝ), (0 : ℝ)) (zeroPoint n j) < 7 / 16 := fun j => by
    obtain ⟨h0, h1⟩ := zeroHeight_mem n j
    obtain ⟨z, hz, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) (zeroPoint n j)
    rw [hz, distFrom_add]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
    simp [zeroPoint] at hz
    obtain ⟨e1, e2⟩ := hz
    rw [show z.re = 0 by linarith, ← e2, abs_zero, abs_of_nonneg (by positivity)]
    linarith
  have hout : ∀ q : ℝ × ℝ, 7 / 16 ≤ StripRep.distFrom ((1 / 2 : ℝ), (0 : ℝ)) q →
      w q = x ∧ Ψ q = Ψ₀ q *
        firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * turnAngle q)) ∧
      zeroFactor n q = Complex.exp (-(2 * Real.pi * Complex.I) * n * turnAngle q) := fun q h => by
    obtain ⟨z, rfl, -⟩ := exists_eq_add ((1 / 2 : ℝ), (0 : ℝ)) q
    rw [distFrom_add] at h
    set q := ((1 / 2 : ℝ), (0 : ℝ)) + Complex.equivRealProdCLM z
    have hz := h.trans (Complex.norm_le_abs_re_add_abs_im z)
    have hbox : 1 ≤ |(scaled q).1| ∨ (scaled q).2 ≤ -1 ∨ 3 ≤ (scaled q).2 := by
      by_contra hc
      simp [q, scaled, abs_mul] at hc
      rcases abs_cases z.im with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hz <;> linarith
    exact ⟨hball z (by linarith), hΨout q hbox,
      zeroFactor_of_outside (hbox.imp_right (Or.imp_right fun h3 => by linarith))⟩
  have hgen := isGeneric_shiftEnd (d := d) k ha
  have hεr : IsRatioAt o o' φ J r ε := hε J r hJ hr
  have hsplit : ε = 1 := by
    rcases hcw' with hw1 | hw1
    · -- from the constant disc
      have hkn : (n : ℤ) = k := by rw [hw1] at hcw; linarith
      have hi : IsInsertion a a (fun _ => diagI a) S
          (fun q => firstScale d (zeroFactor n q)) (zeroPoint n)
          (fun _ => ContinuousLinearMap.proj (0 : Fin d)) := by
        simpa [S, hw1, shiftEnd_zero] using isInsertion_zeroFactor n a 0
      obtain ⟨Sph, hsp⟩ := exists_isSpliced_of_const hw.continuous (by norm_num) hball hhalf
      refine (eq_of_isInsertion hJ hJI hu₀ hΨu hr₀ hr hi ha ha hsp hpts (fun q _ hq => ?_)
        h₀ hεr).symm
      obtain ⟨h1, h2, h3⟩ := hout q hq
      refine ⟨h1, ?_⟩
      rw [h2, h3, mul_assoc, firstScale_mul, ← Complex.exp_add, ← hkn]
      simp [firstScale_one]
    · -- to the constant disc
      have hkn : (n : ℤ) = -k := by rw [hw1, one_mul] at hcw; exact hcw
      have hi : IsInsertion a (shiftEnd k a) S (fun _ => diagI a)
          (fun q => firstScale d (zeroFactor n q)) (zeroPoint n)
          (fun _ => ContinuousLinearMap.proj (0 : Fin d)) := by
        simpa [S, hw1, hkn] using isInsertion_zeroFactor n a 1
      obtain ⟨Sph, hsp⟩ := exists_isSpliced_to_const hw.continuous (by norm_num) hball hhalf
      refine eq_of_isInsertion hJ hJI hΨu hu₀ hr hr₀ hi ha hgen hsp hpts (fun q _ hq => ?_)
        hεr h₀
      obtain ⟨h1, h2, h3⟩ := hout q hq
      refine ⟨h1.symm, ?_⟩
      rw [h2, h3]
      congr 3
      rw [show (n : ℂ) = ((n : ℤ) : ℂ) by simp, hkn]
      push_cast
      ring
  exact hsplit ▸ hε

end FloerAnalysis.Orientation

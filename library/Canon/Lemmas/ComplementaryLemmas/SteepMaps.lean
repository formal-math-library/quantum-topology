/-
Homeomorphisms of the line and of the half-line which are smooth in one direction only.
-/
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.Maps
import Canon.Lemmas.Topology.Conical.Radial

/-!
# Homeomorphisms which are smooth in one direction only

The cube `x ↦ x³` of the line and the map `t ↦ (t - 1)³ + 1` of the half-line are smooth
homeomorphisms whose inverses are not differentiable everywhere. Both are read as maps of basics: the
line with empty link, the half-line as the cone of a point.

## Main definitions

* `ComplementaryLemmas.SteepMaps.cube`, `ComplementaryLemmas.SteepMaps.flat`: the two homeomorphisms.
* `ComplementaryLemmas.SteepMaps.onLine e`: a homeomorphism of the line as a map of basics.
* `ComplementaryLemmas.SteepMaps.steep`: the inverse of the second map, as a map of basics.
-/

open Set Filter Topology Topology.ConicalLevel
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.SteepMaps

/-! ### The line -/

/-- The homeomorphism `x ↦ x³` of the line. -/
def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide))
    ((continuous_pow 3).surjective (tendsto_pow_atTop three_ne_zero)
      ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop three_ne_zero).comp
        tendsto_neg_atBot_atTop)).congr fun x => by simp; ring))).toHomeomorph

theorem cube_apply (x : ℝ) : cube x = x ^ 3 := rfl

theorem contDiff_cube : ContDiff ℝ (⊤ : ℕ∞) cube := contDiff_id.pow 3

theorem cube_symm_zero : cube.symm 0 = 0 :=
  (Homeomorph.symm_apply_eq _).2 (by simp [cube_apply])

/-- The cube root has no one-sided derivative at `0`. -/
theorem not_tendsto_cube_symm (a : ℝ) :
    ¬ Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * cube.symm t) (𝓝[>] 0) (𝓝 a) := by
  intro h
  have h0 : Tendsto (fun t : ℝ≥0 => cube.symm t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    exact (((cube.symm.continuous.comp NNReal.continuous_coe).pow 2).tendsto' (0 : ℝ≥0) 0
      (by simp [cube_symm_zero])).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun _ : ℝ≥0 => (1 : ℝ)) (𝓝[>] 0) (𝓝 (a * 0)) := by
    refine (h.mul h0).congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
    have h3 : cube.symm t ^ 3 = t := cube.apply_symm_apply t
    rw [mul_assoc, ← pow_succ', h3, inv_mul_cancel₀ ht']
  simpa using tendsto_nhds_unique h1 tendsto_const_nhds

/-- A homeomorphism of the line as a map of the basic with empty link. -/
abbrev onLine (e : ℝ ≃ₜ ℝ)
    (z : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier) :
    EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier :=
  (EuclideanSpace.single (0 : Fin 1) (e (z.1 0)), OpenCone.apex)

theorem single_apply_zero (p : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (p 0) = p := by
  ext i
  fin_cases i
  simp

theorem onLine_symm_onLine (e : ℝ ≃ₜ ℝ)
    (z : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier) :
    onLine e.symm (onLine e z) = z :=
  Prod.ext (by simp [single_apply_zero]) (Subsingleton.elim _ _)

theorem contDiff_single :
    ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ => EuclideanSpace.single (0 : Fin 1) q := by
  have : (fun q : ℝ => EuclideanSpace.single (0 : Fin 1) q) =
      fun q => q • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext q
    ext i
    fin_cases i
    simp
  exact this ▸ contDiff_id.smul contDiff_const

theorem contDiff_apply_zero : ContDiff ℝ (⊤ : ℕ∞) fun p : EuclideanSpace ℝ (Fin 1) => p 0 :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff

theorem continuous_onLine (e : ℝ ≃ₜ ℝ) : Continuous (onLine e) :=
  (contDiff_single.continuous.comp (e.continuous.comp
    (contDiff_apply_zero.continuous.comp continuous_fst))).prodMk continuous_const

theorem isOpenEmbedding_onLine (e : ℝ ≃ₜ ℝ) : IsOpenEmbedding (onLine e) :=
  (Homeomorph.mk ⟨onLine e, onLine e.symm, onLine_symm_onLine e, onLine_symm_onLine e.symm⟩
    (continuous_onLine e) (continuous_onLine e.symm)).isOpenEmbedding

theorem isStratifiedOpenEmbedding_onLine (e : ℝ ≃ₜ ℝ) :
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin 1)) StratifiedSpace.empty.{0})
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin 1)) StratifiedSpace.empty.{0})
      (onLine e) :=
  Conical.isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_onLine e)
    (WithUpper.toUpper (⊥ : WithBot PEmpty.{1})) fun _ =>
      @Subsingleton.elim (WithUpper (WithBot PEmpty.{1}))
        (inferInstanceAs (Subsingleton (WithBot PEmpty.{1}))) _ _

/-- A left inverse of the map given by a homeomorphism with smooth inverse is conically smooth. -/
theorem smoothOn_inverse_onLine {e : ℝ ≃ₜ ℝ} (he : ContDiff ℝ (⊤ : ℕ∞) e.symm)
    {h : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier →
      EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier}
    (hh : Function.LeftInverse h (onLine e)) :
    conicallySmoothLevel.SmoothOn Conical.emptySpace.str Conical.emptySpace.str
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) (range (onLine e)) h := by
  have : IsEmpty Conical.emptySpace.toStratifiedSpace.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine smoothOn_of_contDiffOn _ _ (isOpenEmbedding_onLine e).isOpen_range
    ((contDiff_single.comp (he.comp contDiff_apply_zero)).contDiffOn.congr fun p _ => ?_)
  exact congrArg Prod.fst ((congrArg h (onLine_symm_onLine e.symm (p, OpenCone.apex))).symm.trans
    (hh (onLine e.symm (p, OpenCone.apex))))

/-! ### The line in the half-line -/

/-- The line in the half-line, off the end point, by `x ↦ exp (e x)`. -/
abbrev leg (e : ℝ ≃ₜ ℝ)
    (z : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier) :
    EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} :=
  (0, OpenCone.mk (Real.toNNReal (Real.exp (e (z.1 0)))) PUnit.unit)

theorem isOpenEmbedding_leg (e : ℝ ≃ₜ ℝ) : IsOpenEmbedding (leg e) := by
  have h := ((Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0))
    (OpenCone PUnit.{1})).symm.isOpenEmbedding.comp
      (Conical.isOpenEmbedding_legChart (PUnit.unit : PUnit.{1}) 0 0)).comp
        (isOpenEmbedding_onLine e)
  suffices heq : leg e = _ from heq ▸ h
  funext z
  refine Prod.ext (Subsingleton.elim _ _) ?_
  show OpenCone.mk (Real.toNNReal (Real.exp (e (z.1 0)))) PUnit.unit =
    OpenCone.mk (Real.toNNReal (Real.exp (OpenPartialHomeomorph.univBall
      (0 : EuclideanSpace ℝ (Fin 1)) 0 (EuclideanSpace.single (0 : Fin 1) (e (z.1 0))) 0)))
        PUnit.unit
  simp [OpenPartialHomeomorph.univBall]

theorem isStratifiedOpenEmbedding_leg (e : ℝ ≃ₜ ℝ) :
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin 1)) StratifiedSpace.empty.{0})
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin 0))
        (Conical.finiteStratifiedSpace PUnit.{1})) (leg e) :=
  Conical.isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_leg e)
    (WithUpper.toUpper ((PUnit.unit : PUnit.{1}) : WithBot PUnit.{1}))
    fun _ => if_neg (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'

theorem snd_leg_ne_apex (e : ℝ ≃ₜ ℝ)
    (z : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier) :
    (leg e z).2 ≠ OpenCone.apex := fun h =>
  (Real.toNNReal_pos.2 (Real.exp_pos _)).ne' (OpenCone.mk_eq_apex_iff.1 h)

theorem coneChart_eq_leg (e : ℝ ≃ₜ ℝ)
    (χ : BasicChart ConicallySmoothStructure (Conical.finiteSet PUnit.{1}).toStratifiedSpace)
    (z : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier) :
    χ.coneChart (EuclideanSpace ℝ (Fin 0)) ((0, e (z.1 0), 0), OpenCone.apex) = leg e z :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- The line in the half-line is conically smooth, if the homeomorphism is smooth. -/
theorem smoothOn_leg {e : ℝ ≃ₜ ℝ} (he : ContDiff ℝ (⊤ : ℕ∞) e) :
    conicallySmoothLevel.SmoothOn Conical.emptySpace.str (Conical.finiteSet PUnit.{1}).str
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0)) univ (leg e) := by
  refine .of_target (isOpenEmbedding_leg e).continuous.continuousOn
    (fun z _ => snd_leg_ne_apex e z) fun χ hχ =>
      ⟨fun z => ((0, e (z.1 0), 0), OpenCone.apex), fun z _ => coneChart_eq_leg e χ z, ?_⟩
  have : IsEmpty χ.link.carrier := Conical.isEmpty_link_of_mem hχ
  have : IsEmpty Conical.emptySpace.toStratifiedSpace.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine smoothOn_of_contDiffOn _ _ (isOpen_univ.inter ((isOpenEmbedding_coneChart χ
    ((Conical.finiteSet PUnit.{1}).str.isOpenEmbedding_map hχ)
      (EuclideanSpace ℝ (Fin 0))).isOpen_range.preimage (isOpenEmbedding_leg e).continuous)) ?_
  exact (contDiff_const.prodMk ((he.comp contDiff_apply_zero).prodMk contDiff_const)).contDiffOn

/-- A left inverse of the line in the half-line is conically smooth, if the inverse of the
homeomorphism is smooth. -/
theorem smoothOn_inverse_leg {e : ℝ ≃ₜ ℝ} (he : ContDiff ℝ (⊤ : ℕ∞) e.symm)
    {h : EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} →
      EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier}
    (hh : Function.LeftInverse h (leg e)) :
    conicallySmoothLevel.SmoothOn (Conical.finiteSet PUnit.{1}).str Conical.emptySpace.str
      (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 1)) (range (leg e)) h := by
  refine .of_source ((isOpenEmbedding_leg e).isEmbedding.continuousOn_iff.2
    (continuousOn_id.congr ?_)) ?_ fun ψ hψ => ?_
  · rintro _ ⟨z, rfl⟩
    exact congrArg (leg e) (hh z)
  · rintro p ⟨z, hz⟩
    exact snd_leg_ne_apex e z (congrArg Prod.snd hz)
  have : IsEmpty ψ.link.carrier := Conical.isEmpty_link_of_mem hψ
  have : IsEmpty Conical.emptySpace.toStratifiedSpace.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine smoothOn_of_contDiffOn _ _ ((isOpenEmbedding_leg e).isOpen_range.preimage
    (isOpenEmbedding_coneChart ψ ((Conical.finiteSet PUnit.{1}).str.isOpenEmbedding_map hψ)
      (EuclideanSpace ℝ (Fin 0))).continuous)
    ((contDiff_single.comp (he.comp (contDiff_fst.comp contDiff_snd))).contDiffOn.congr
      fun p _ => ?_)
  have hp : ψ.coneChart (EuclideanSpace ℝ (Fin 0)) (p, OpenCone.apex) =
      leg e (EuclideanSpace.single (0 : Fin 1) (e.symm p.2.1), OpenCone.apex) :=
    Prod.ext (Subsingleton.elim _ _) (by simp [BasicChart.coneChart]; rfl)
  exact congrArg Prod.fst ((congrArg h hp).trans (hh _))

/-! ### The half-line -/

/-- A map of the half-line as a map of the cone of a point. -/
abbrev onHalfLine (ρ : ℝ≥0 → ℝ≥0) (z : EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1}) :
    EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} :=
  (z.1, OpenCone.mk (ρ (OpenCone.radius z.2)) PUnit.unit)

theorem mk_radius (c : OpenCone PUnit.{1}) : OpenCone.mk (OpenCone.radius c) PUnit.unit = c := by
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, u, -, rfl⟩
  · exact OpenCone.mk_eq_apex_iff.2 OpenCone.radius_apex
  · rw [OpenCone.radius_mk]

theorem onHalfLine_eq_radial {ρ q : ℝ≥0 → ℝ≥0} (h : ∀ r, q r * r = ρ r) :
    onHalfLine ρ = fun z => (z.1, OpenCone.scale (q (OpenCone.radius z.2)) z.2) := by
  refine funext fun z => Prod.ext rfl ?_
  show OpenCone.mk (ρ (OpenCone.radius z.2)) PUnit.unit = _
  rw [← h, ← OpenCone.scale_mk, mk_radius]

theorem continuous_onHalfLine {ρ : ℝ≥0 → ℝ≥0} (hρ : Continuous ρ) : Continuous (onHalfLine ρ) :=
  continuous_fst.prodMk (OpenCone.continuous_mk.comp ((hρ.comp
    (OpenCone.continuous_radius.comp continuous_snd)).prodMk continuous_const))

theorem onHalfLine_symm_onHalfLine (ρ : ℝ≥0 ≃ₜ ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1}) :
    onHalfLine ρ.symm (onHalfLine ρ z) = z :=
  Prod.ext rfl (by simp [mk_radius])

theorem isOpenEmbedding_onHalfLine (ρ : ℝ≥0 ≃ₜ ℝ≥0) : IsOpenEmbedding (onHalfLine ρ) :=
  (Homeomorph.mk ⟨onHalfLine ρ, onHalfLine ρ.symm, onHalfLine_symm_onHalfLine ρ,
    onHalfLine_symm_onHalfLine ρ.symm⟩ (continuous_onHalfLine ρ.continuous)
      (continuous_onHalfLine ρ.symm.continuous)).isOpenEmbedding

/-- A homeomorphism of the half-line which fixes the end point keeps the strata. -/
theorem isStratifiedOpenEmbedding_onHalfLine (ρ : ℝ≥0 ≃ₜ ℝ≥0) (h0 : ρ 0 = 0) :
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin 0))
        (Conical.finiteStratifiedSpace PUnit.{1}))
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin 0))
        (Conical.finiteStratifiedSpace PUnit.{1})) (onHalfLine ρ) := by
  refine ⟨isOpenEmbedding_onHalfLine ρ, ⟨⟨_, (isOpenEmbedding_onHalfLine ρ).continuous⟩,
    ContinuousMap.id _, fun z => ?_⟩, rfl, Function.injective_id.injOn⟩
  show (Conical.finiteStratifiedSpace PUnit.{1}).openConeStrat
      (OpenCone.mk (ρ (OpenCone.radius z.2)) (PUnit.unit : PUnit.{1})) =
    (Conical.finiteStratifiedSpace PUnit.{1}).openConeStrat z.2
  rw [← mk_radius z.2, OpenCone.radius_mk]
  show (if ρ (OpenCone.radius z.2) = 0 then _ else _) =
    if OpenCone.radius z.2 = 0 then _ else _
  by_cases hz : OpenCone.radius z.2 = 0
  · rw [hz, h0]
  · rw [if_neg hz, if_neg fun h => hz (ρ.injective (h.trans h0.symm))]

theorem flat_nonneg (r : ℝ≥0) : 0 ≤ ((r : ℝ) - 1) ^ 3 + 1 := by
  nlinarith [r.coe_nonneg, sq_nonneg ((r : ℝ) - 3 / 2),
    mul_nonneg r.coe_nonneg (sq_nonneg ((r : ℝ) - 3 / 2))]

theorem flatFactor_pos (x : ℝ) : 0 < x ^ 2 - 3 * x + 3 := by
  nlinarith [sq_nonneg (2 * x - 3)]

/-- The homeomorphism `t ↦ (t - 1)³ + 1` of the half-line. -/
def flat : ℝ≥0 ≃ₜ ℝ≥0 :=
  (StrictMono.orderIsoOfSurjective (fun r : ℝ≥0 => Real.toNNReal (((r : ℝ) - 1) ^ 3 + 1))
    (fun a b h => (Real.toNNReal_lt_toNNReal_iff_of_nonneg (flat_nonneg a)).2
      (add_lt_add_left ((Odd.strictMono_pow (R := ℝ) (by decide : Odd 3))
        (sub_lt_sub_right (NNReal.coe_lt_coe.2 h) 1)) 1))
    fun y => by
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (f := fun t : ℝ => (t - 1) ^ 3 + 1)
        (show (0 : ℝ) ≤ (y : ℝ) + 2 by positivity) (by fun_prop)
        (show (y : ℝ) ∈ Icc (((0 : ℝ) - 1) ^ 3 + 1) ((((y : ℝ) + 2) - 1) ^ 3 + 1) by
          refine ⟨by norm_num, ?_⟩
          nlinarith [y.coe_nonneg, sq_nonneg (y : ℝ)])
      exact ⟨⟨x, hx.1⟩, NNReal.eq ((Real.coe_toNNReal _ (flat_nonneg ⟨x, hx.1⟩)).trans
        hxy)⟩).toHomeomorph

theorem coe_flat (r : ℝ≥0) : (flat r : ℝ) = ((r : ℝ) - 1) ^ 3 + 1 :=
  Real.coe_toNNReal _ (flat_nonneg r)

theorem flat_eq_mul (r : ℝ≥0) : flat r = Real.toNNReal ((r : ℝ) ^ 2 - 3 * r + 3) * r :=
  NNReal.eq (by rw [coe_flat, NNReal.coe_mul, Real.coe_toNNReal _ (flatFactor_pos r).le]; ring)

theorem flat_zero : flat 0 = 0 := by rw [flat_eq_mul, mul_zero]

theorem flat_symm_zero : flat.symm 0 = 0 := (Homeomorph.symm_apply_eq _).2 flat_zero.symm

theorem flat_symm_one : flat.symm 1 = 1 :=
  (Homeomorph.symm_apply_eq _).2 (NNReal.eq (by simp [coe_flat]))

/-- In the logarithmic coordinate the homeomorphism `flat` has derivative `0` at `0`. -/
theorem hasDerivAt_log_flat :
    HasDerivAt (fun s : ℝ => Real.log (flat (Real.toNNReal (Real.exp s)))) 0 0 := by
  have he : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have h3 := ((he.sub_const 1).pow 3).add_const 1
  refine ((h3.log (by norm_num)).congr_deriv (by norm_num)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  simp [coe_flat, Real.coe_toNNReal _ (Real.exp_pos s).le]

/-- The inverse of the homeomorphism `flat` is not conically smooth off the end point. -/
theorem not_smoothOn_flat_symm
    {ψ : BasicChart ConicallySmoothStructure (Conical.finiteSet PUnit.{1}).toStratifiedSpace}
    (hψ : ψ ∈ (Conical.finiteSet PUnit.{1}).charts) :
    ¬ conicallySmoothLevel.SmoothOn ψ.str (Conical.finiteSet PUnit.{1}).str
      (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) (EuclideanSpace ℝ (Fin 0))
      univ (onHalfLine flat.symm ∘ ψ.coneChart (EuclideanSpace ℝ (Fin 0))) := by
  intro hs
  have : IsEmpty ψ.link.carrier := Conical.isEmpty_link_of_mem hψ
  rw [ConicalLevel.SmoothOn.eq_1] at hs
  let L : ℝ → ℝ := fun s => Real.log (flat.symm (Real.toNNReal (Real.exp s)))
  have hpos : ∀ s : ℝ, (0 : ℝ) < flat.symm (Real.toNNReal (Real.exp s)) := fun s =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h => (Real.toNNReal_pos.2 (Real.exp_pos s)).ne'
      (flat.symm.injective (h.trans flat_symm_zero.symm)))
  let k : (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) × OpenCone ψ.link.carrier →
      (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) × OpenCone ψ.link.carrier :=
    fun z => ((0, L z.1.2.1, 0), OpenCone.apex)
  have hk : ∀ z, ψ.coneChart (EuclideanSpace ℝ (Fin 0)) (k z) =
      onHalfLine flat.symm (ψ.coneChart (EuclideanSpace ℝ (Fin 0)) z) := fun z => by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    show OpenCone.mk (Real.toNNReal (Real.exp (L z.1.2.1))) (PUnit.unit : PUnit.{1}) =
      OpenCone.mk (flat.symm (OpenCone.radius (OpenCone.mk (Real.toNNReal (Real.exp z.1.2.1))
        (PUnit.unit : PUnit.{1})))) PUnit.unit
    rw [OpenCone.radius_mk, Real.exp_log (hpos _), Real.toNNReal_coe]
  have hc := isOpenEmbedding_coneChart ψ ((Conical.finiteSet PUnit.{1}).str.isOpenEmbedding_map hψ)
    (EuclideanSpace ℝ (Fin 0))
  have hd := contDiffOn_of_smoothOn (isOpen_univ.inter (hc.isOpen_range.preimage
    ((continuous_onHalfLine flat.symm.continuous).comp hc.continuous)))
      (hs.2.2.2 ψ hψ k fun z _ => hk z)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    (contDiff_fst.comp contDiff_snd).comp (hd.comp_contDiff
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ =>
        ((0, s, 0) : EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)))
      fun s => ⟨mem_univ _, k ((0, s, 0), OpenCone.apex), hk _⟩)
  have hL0 : L 0 = 0 := by simp [L, flat_symm_one]
  have hid : (fun s : ℝ => Real.log (flat (Real.toNNReal (Real.exp s)))) ∘ L = id := by
    funext s
    simp only [Function.comp_apply, L]
    rw [Real.exp_log (hpos s), Real.toNNReal_coe, Homeomorph.apply_symm_apply,
      Real.coe_toNNReal _ (Real.exp_pos s).le, Real.log_exp, id]
  have hF : HasDerivAt (fun s : ℝ => Real.log (flat (Real.toNNReal (Real.exp s)))) 0 (L 0) := by
    rw [hL0]
    exact hasDerivAt_log_flat
  have hcomp := hF.comp (0 : ℝ) (hL.differentiable (by simp) 0).hasDerivAt
  rw [hid, zero_mul] at hcomp
  exact one_ne_zero ((hasDerivAt_id (0 : ℝ)).unique hcomp)

/-- The square root of the half-line has no derivative at the end point. -/
theorem not_tendsto_sqrt (a : OpenCone PUnit.{1}) :
    ¬ Tendsto (fun t : ℝ≥0 => (coneQuotient (onHalfLine NNReal.sqrt)
      (t, ((0, 0), OpenCone.mk 1 (PUnit.unit : PUnit.{1})))).2) (𝓝[>] 0) (𝓝 a) := by
  intro h
  have hr := (OpenCone.continuous_radius.tendsto a).comp h
  have h0 : Tendsto (fun t : ℝ≥0 => NNReal.sqrt t) (𝓝[>] 0) (𝓝 0) :=
    (NNReal.continuous_sqrt.tendsto' 0 0 NNReal.sqrt_zero).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun _ : ℝ≥0 => (1 : ℝ≥0)) (𝓝[>] 0) (𝓝 (OpenCone.radius a * 0)) := by
    refine (hr.mul h0).congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    have ht' : t ≠ 0 := (show 0 < t from ht).ne'
    simp [coneQuotient, coneRay, OpenCone.scale_mk, mul_assoc, ht']
  simpa using tendsto_nhds_unique h1 tendsto_const_nhds

/-- The homeomorphism `flat` is conically smooth on the half-line. -/
theorem smoothOn_flat :
    conicallySmoothLevel.SmoothOn (Conical.finiteSet PUnit.{1}).str
      (Conical.finiteSet PUnit.{1}).str (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))
      univ (onHalfLine flat) := by
  have : CompactSpace (Conical.finiteStratifiedSpace PUnit.{1}).carrier :=
    inferInstanceAs (CompactSpace PUnit.{1})
  have hq : Continuous fun r : ℝ≥0 => Real.toNNReal ((r : ℝ) ^ 2 - 3 * r + 3) :=
    continuous_real_toNNReal.comp (((NNReal.continuous_coe.pow 2).sub
      (continuous_const.mul NNReal.continuous_coe)).add continuous_const)
  have hs := Conical.smoothOn_radial (Conical.finiteSet PUnit.{1}).str
    (E := EuclideanSpace ℝ (Fin 0)) (U := univ) (S := univ) isOpen_univ hq.continuousOn
    (fun s _ _ => (Real.toNNReal_pos.2 (flatFactor_pos s)).ne') (ContDiff.contDiffOn ?_)
    (mapsTo_univ _ _)
  · rw [onHalfLine_eq_radial fun r => (flat_eq_mul r).symm]
    exact hs
  · have he : (fun s : ℝ => Real.log ((Real.toNNReal (((Real.toNNReal (Real.exp s) : ℝ≥0) : ℝ) ^ 2 -
        3 * (Real.toNNReal (Real.exp s) : ℝ≥0) + 3) : ℝ) * Real.exp s)) =
        fun s => Real.log ((Real.exp s ^ 2 - 3 * Real.exp s + 3) * Real.exp s) := by
      funext s
      simp only [Real.coe_toNNReal _ (Real.exp_pos s).le, Real.coe_toNNReal _ (flatFactor_pos _).le]
    rw [he]
    exact ((((Real.contDiff_exp.pow 2).sub (contDiff_const.mul Real.contDiff_exp)).add
      contDiff_const).mul Real.contDiff_exp).log fun s =>
        (mul_pos (flatFactor_pos _) (Real.exp_pos s)).ne'

/-- The inverse of the homeomorphism `flat` has all derivatives at the end point. -/
theorem along_flat_symm (k : ℕ) :
    ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) univ
      (onHalfLine flat.symm) := by
  have hq : Continuous fun r : ℝ≥0 =>
      (Real.toNNReal ((flat.symm r : ℝ) ^ 2 - 3 * flat.symm r + 3))⁻¹ :=
    (continuous_real_toNNReal.comp ((((NNReal.continuous_coe.comp flat.symm.continuous).pow 2).sub
      (continuous_const.mul (NNReal.continuous_coe.comp flat.symm.continuous))).add
        continuous_const)).inv₀ fun r => (Real.toNNReal_pos.2 (flatFactor_pos _)).ne'
  rw [onHalfLine_eq_radial fun r => show (Real.toNNReal ((flat.symm r : ℝ) ^ 2 -
    3 * flat.symm r + 3))⁻¹ * r = flat.symm r by
      rw [inv_mul_eq_iff_eq_mul₀ (Real.toNNReal_pos.2 (flatFactor_pos _)).ne', ← flat_eq_mul,
        Homeomorph.apply_symm_apply]]
  exact Conical.along_radial (S := univ) hq.continuousOn (mapsTo_univ _ _)

end ComplementaryLemmas.SteepMaps

end

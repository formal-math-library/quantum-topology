/-
Lemmas only: the sheets over the zero section and over the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.DiscPoint
import Canon.Lemmas.BareCurves.SpaceTube
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall

/-!
# Sheets over the zero section and over the shifted conormal

The zero section of the cotangent bundle of three-space and the shifted conormal of a knot bound
sheets.  Those over the zero section consist of the multiples of a field of covectors; those over
the conormal leave it in a direction normal to the knot, and they move with the time.

## Main results

* `BareCurves.contMDiff_zeroSheet`, `BareCurves.isProperMap_zeroSheet`,
  `BareCurves.mfderiv_zeroSheet`: the sheets over the zero section.
* `BareCurves.contMDiff_conormalSheet`, `BareCurves.isProperMap_conormalSheet`,
  `BareCurves.mfderiv_conormalSheet`: the sheets over the shifted conormal.
* `BareCurves.snd_conormalSheet_ne_zero`, `BareCurves.eq_zero_of_conormalSheet_eq`: where they meet
  the threefold.
-/

open Filter Function KnotContact Manifold Metric Set SkeinCount SkeinsOnBranes.Flat Topology
open Homfly (Annulus.region shadow)
open TopologicalSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The zero section -/

section Zero

variable {ξ : Space → Space} {U : Opens R3} (hU : ∀ p ∈ U, ‖shadow p‖ < 1 / 2)

/-- The sheets over the zero section in the coordinates of the half-space. -/
private def zeroCoord (ξ : Space → Space) (y : EuclideanSpace ℝ (Fin 4)) : Phase :=
  (discPoint (floor y), y 0 • ξ (discPoint (floor y)))

private theorem zeroSheet_eq (p : wall U) : zeroSheet ξ p = zeroCoord ξ p.1.1 := by
  rw [zeroSheet, zeroCoord, floor_val]

include hU

private theorem contDiffAt_zeroCoord (hξ : ContDiff ℝ ∞ ξ) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : floor y ∈ U) : ContDiffAt ℝ ∞ (zeroCoord ξ) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y => discPoint (floor y)) y :=
    (contDiffAt_discPoint (hU _ hy)).comp y floor.contDiff.contDiffAt
  exact h1.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.smul
    (hξ.contDiffAt.comp y h1))

/-- The sheets over the zero section are smooth. -/
theorem contMDiff_zeroSheet (hξ : ContDiff ℝ ∞ ξ) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, Phase) ∞ (zeroSheet ξ : wall U → Phase) := fun p => by
  rw [show (zeroSheet ξ : wall U → Phase) = fun p => zeroCoord ξ p.1.1 from funext zeroSheet_eq]
  exact ContMDiffAt.comp (g := zeroCoord ξ) p
    (contDiffAt_zeroCoord hU hξ (by rw [floor_val]; exact p.2)).contMDiffAt
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 4) (n := ∞)).comp contMDiff_subtype_val p)

omit hU in
/-- The edge of a sheet over the zero section. -/
theorem zeroSheet_wallEdge (m : U) : zeroSheet ξ (wallEdge U m) = (discPoint m, 0) := by
  have h : edgeInv (wallEdge U m).1 = m := edgeInv_edge _
  have h0 : (wallEdge U m).1.1 0 = 0 := congrFun (edgeLinear_apply _) 0
  rw [zeroSheet, h, h0, zero_smul]

/-- The direction in which a sheet leaves the zero section. -/
theorem mfderiv_zeroSheet (hξ : ContDiff ℝ ∞ ξ) (m : U) :
    (show Phase from mfderiv (𝓡∂ 4) 𝓘(ℝ, Phase) (zeroSheet ξ) (wallEdge U m)
      (EuclideanSpace.single 0 1)) = (0, ξ (discPoint m)) := by
  have hp : floor (wallEdge U m).1.1 = m := (floor_val _).trans (edgeInv_edge _)
  have h0 : (wallEdge U m).1.1 0 = 0 := congrFun (edgeLinear_apply _) 0
  have h1 := ((contDiffAt_zeroCoord hU hξ (y := (wallEdge U m).1.1) (by
    rw [hp]; exact m.2)).differentiableAt (by simp)).hasFDerivAt
  rw [show (zeroSheet ξ : wall U → Phase) = fun p => zeroCoord ξ p.1.1 from funext zeroSheet_eq,
    (hasMFDerivAt_wall h1).mfderiv]
  have h2 : HasDerivAt (fun s : ℝ => ((discPoint m, s • ξ (discPoint m)) : Phase))
      (0, ξ (discPoint m)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (discPoint m)).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const (ξ (discPoint m)))
  refine HasDerivAt.unique (F := Phase) (h1.hasLineDerivAt _)
    (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
  simp [zeroCoord, hp, h0, floor_single]

/-- The sheets over the zero section are proper. -/
theorem isProperMap_zeroSheet (hU' : ∀ p, ‖shadow p‖ < 1 / 2 → p ∈ U) (hξ : ContDiff ℝ ∞ ξ)
    (hξ0 : ∀ x, ξ x ≠ 0) : IsProperMap (zeroSheet ξ : wall U → Phase) := by
  have hc := (contMDiff_zeroSheet hU hξ).continuous
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    (f := fun x => ‖ξ x‖⁻¹)
    (hξ.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hξ0 x)).continuousOn
  let w : ℝ × Space → wall U := fun q => ⟨aboveEdge q.1 (discInverse q.2), by
    show edgeInv _ ∈ U
    rw [edgeInv_aboveEdge]
    exact hU' _ (norm_shadow_discInverse_lt _)⟩
  have hw : Continuous w := Continuous.subtype_mk (Continuous.subtype_mk
    ((edgeLinear.continuous.comp (contDiff_discInverse.continuous.comp continuous_snd)).add
      (continuous_fst.abs.smul continuous_const)) _) _
  refine ((isCompact_Icc (a := 0) (b := R * M)).prod
    (isCompact_closedBall (0 : Space) R)).image hw |>.of_isClosed_subset (hC.isClosed.preimage hc)
      fun p hp => ⟨(p.1.1 0, discPoint (edgeInv p.1)), ⟨⟨p.1.2, ?_⟩, ?_⟩, ?_⟩
  · have h1 := hR _ hp
    have h2 : ‖discPoint (edgeInv p.1)‖ ≤ R := (norm_fst_le _).trans h1
    have h3 : p.1.1 0 * ‖ξ (discPoint (edgeInv p.1))‖ ≤ R := by
      rw [← abs_of_nonneg p.1.2, ← Real.norm_eq_abs, ← norm_smul]
      exact (norm_snd_le _).trans h1
    have h4 : ‖ξ (discPoint (edgeInv p.1))‖⁻¹ ≤ M :=
      (le_abs_self _).trans (hM _ (mem_closedBall_zero_iff.2 h2))
    have h5 := norm_pos_iff.2 (hξ0 (discPoint (edgeInv p.1)))
    calc p.1.1 0 = p.1.1 0 * ‖ξ (discPoint (edgeInv p.1))‖ * ‖ξ (discPoint (edgeInv p.1))‖⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ h5.ne', mul_one]
      _ ≤ R * M := mul_le_mul h3 h4 (by positivity) ((norm_nonneg _).trans h2)
  · exact mem_closedBall_zero_iff.2 ((norm_fst_le _).trans (hR _ hp))
  · refine Subtype.ext ?_
    show aboveEdge (p.1.1 0) (discInverse (discPoint (edgeInv p.1))) = p.1
    rw [discInverse_discPoint (hU _ p.2), aboveEdge_edgeInv]

end Zero

/-! ### The shifted conormal -/

/-- Functions of the time, the height and the coordinates of the thickened annulus that are periodic
in the angle are smooth functions on a moving wall. -/
theorem contMDiff_torusCoord {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : ℝ × ℝ × ℝ × ℂ → V} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ t q, G (t, q + (0, 2 * Real.pi, 0)) = G (t, q)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, V) ∞ fun q : ℝ × wall (thickening Annulus.region) =>
      G (q.1, q.2.1.1 0, torusCoord 0 (edgeInv q.2.1)) := fun q => by
  obtain ⟨x, hx⟩ := torusPoint_surjective ⟨edgeInv q.2.1, q.2.2⟩
  have h1 : floor q.2.1.1 = torusPoint x := (floor_val _).trans (congrArg Subtype.val hx).symm
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 4) =>
      G (z.1, z.2 0, torusCoord x.1 (floor z.2))) (q.1, q.2.1.1) :=
    hG.contDiffAt.comp _ (contDiffAt_fst.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.comp _ contDiffAt_snd).prodMk
        (ContDiffAt.comp (g := torusCoord x.1) _ (by rw [h1]; exact contDiffAt_torusCoord x)
          (floor.contDiff.contDiffAt.comp _ contDiffAt_snd))))
  refine (ContMDiffAt.comp (g := fun z : ℝ × EuclideanSpace ℝ (Fin 4) =>
    G (z.1, z.2 0, torusCoord x.1 (floor z.2))) q h2.contMDiffAt
    (contMDiff_fst.contMDiffAt.prodMk_space (((ModelWithCorners.contMDiff (I := 𝓡∂ 4)
      (n := ∞)).comp (contMDiff_subtype_val.comp contMDiff_snd)) q))).congr_of_eventuallyEq
        (.of_forall fun q' => ?_)
  have h3 := apply_eq_of_periodic (G := fun z => G (q'.1, z)) (hper q'.1) (q'.2.1.1 0)
    ((torusPoint_torusCoord x.1 ⟨_, q'.2.2⟩).trans (torusPoint_torusCoord 0 ⟨_, q'.2.2⟩).symm)
  refine h3.trans ?_
  show _ = G (q'.1, q'.2.1.1 0, torusCoord x.1 (floor q'.2.1.1))
  rw [floor_val]

section Conormal

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space}

/-- The covectors near the shifted conormal in the coordinates of the tube around the knot. -/
theorem conormalPoint_eq (c l q : ℝ) (x : ℝ × ℂ) : conormalPoint K b g N N' c l q x =
    (tubeBase K N N' (x.1, ![c, 0]), tubeCovector K N N' (x.1, ![l * c, 0]) (b x.1 + q)
      ![g x.1 * x.2.re, g x.1 * x.2.im]) := by
  simp [conormalPoint, tubeBase, tubeCovector, tubeSpeed]

/-- The displacement of a sheet over the shifted conormal is small. -/
private theorem norm_displacement_le (r s : ℝ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ‖![l * (r * s / √(1 + s ^ 2)), 0]‖ ≤ |r| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg r)).2 fun j => ?_
  fin_cases j
  · show |l * (r * s / √(1 + s ^ 2))| ≤ |r|
    rw [abs_mul, abs_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans (abs_displacement_le r s)
  · simp

/-- The moving sheets in the coordinates of the thickened annulus. -/
private def conormalFlow (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space) (r : ℝ)
    (q : ℝ × ℝ × ℝ × ℂ) : Phase :=
  conormalPoint K b g N N' (r * q.2.1 / √(1 + q.2.1 ^ 2)) (Real.smoothTransition q.1) (q.2.1 ^ 2)
    q.2.2

variable (h : IsConormalFrame K b g N N')
include h

private theorem conormalFlow_periodic (r t : ℝ) (q : ℝ × ℝ × ℂ) :
    conormalFlow K b g N N' r (t, q + (0, 2 * Real.pi, 0)) = conormalFlow K b g N N' r (t, q) := by
  have h1 (x : Fin 2 → ℝ) := tube_add_int_mul h.toIsSpaceFrame q.2.1 1 x
  simp only [Int.cast_one, one_mul] at h1
  simp only [conormalFlow, conormalPoint_eq, Prod.fst_add, Prod.snd_add, add_zero,
    (h1 _).1, (h1 _).2.2, h.periodic_shift.1 q.2.1, h.periodic_shift.2 q.2.1]

variable {δ : ℝ}
  (hδ : ∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → 0 < ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫)
  {r : ℝ} (hr : |r| < δ)
include hδ hr

private theorem contDiff_conormalFlow : ContDiff ℝ ∞ (conormalFlow K b g N N' r) := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => r * q.2.1 / √(1 + q.2.1 ^ 2) :=
    ContDiff.div (by fun_prop) (ContDiff.sqrt (by fun_prop) fun q => by positivity)
      fun q => (Real.sqrt_pos.2 (by positivity)).ne'
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => q.2.2.1 := by fun_prop
  have hv : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => q.2.2.2 := by fun_prop
  have hx {f : ℝ × ℝ × ℝ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => (q.2.2.1, (![f q, 0] : Fin 2 → ℝ)) :=
    hθ.prodMk (contDiff_pi.2 fun j => by fin_cases j; exacts [hf, contDiff_const])
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rw [show conormalFlow K b g N N' r = fun q => _ from funext fun q => conormalPoint_eq _ _ _ _]
  refine ((contDiff_tubeBase h.toIsSpaceFrame).comp (hx hc)).contDiffAt.prodMk
    (contDiffAt_tubeCovector h.toIsSpaceFrame (hx (hl.mul hc)).contDiffAt
      (((h.contDiff_shift.1.comp hθ).add (by fun_prop)).contDiffAt)
      (contDiff_pi.2 fun j => ?_).contDiffAt (hδ _ ?_).ne').snd
  · fin_cases j
    exacts [(h.contDiff_shift.2.comp hθ).mul (Complex.reCLM.contDiff.comp hv),
      (h.contDiff_shift.2.comp hθ).mul (Complex.imCLM.contDiff.comp hv)]
  · exact (norm_displacement_le r q.2.1 ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩).trans_lt hr

/-- The moving sheets over the shifted conormal are smooth. -/
theorem contMDiff_conormalSheet : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Phase) ∞
    fun q : ℝ × wall (thickening Annulus.region) =>
      conormalSheet K b g N N' r (Real.smoothTransition q.1) q.2 :=
  contMDiff_torusCoord (contDiff_conormalFlow h hδ hr) (conormalFlow_periodic h r)

omit h hδ hr in
/-- The edge of a sheet over the shifted conormal. -/
theorem conormalSheet_wallEdge (r l : ℝ) (m : thickening Annulus.region) :
    conormalSheet K b g N N' r l (wallEdge _ m) =
      conormalPoint K b g N N' 0 0 0 (torusCoord 0 m) := by
  have h1 : edgeInv (wallEdge _ m).1 = m := edgeInv_edge _
  have h0 : (wallEdge _ m).1.1 0 = 0 := congrFun (edgeLinear_apply _) 0
  rw [conormalSheet, h1, h0, conormalPoint_eq, conormalPoint_eq]
  simp

/-- The values of the covectors of a sheet. -/
theorem inner_conormalSheet {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (p : wall (thickening Annulus.region))
    {x : ℝ × ℂ} (hx : x = torusCoord 0 (edgeInv p.1)) (v : ℝ × (Fin 2 → ℝ)) :
    ⟪(conormalSheet K b g N N' r l p).2, v.1 • tubeSpeed K N N'
      (x.1, ![l * (r * p.1.1 0 / √(1 + p.1.1 0 ^ 2)), 0]) + v.2 0 • N x.1 + v.2 1 • N' x.1⟫ =
      (b x.1 + p.1.1 0 ^ 2) * v.1 + g x.1 * x.2.re * v.2 0 + g x.1 * x.2.im * v.2 1 := by
  rw [conormalSheet, conormalPoint_eq, ← hx]
  exact inner_tubeCovector h.toIsSpaceFrame (x.1, ![l * (r * p.1.1 0 / √(1 + p.1.1 0 ^ 2)), 0])
    (hδ _ ((norm_displacement_le r _ hl).trans_lt hr)).ne' _ _ v

/-- The sheets over the shifted conormal do not meet the zero section. -/
theorem snd_conormalSheet_ne_zero {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (p : wall (thickening Annulus.region)) : (conormalSheet K b g N N' r l p).2 ≠ 0 := fun h0 => by
  have h1 := inner_conormalSheet h hδ hr hl p rfl (1, 0)
  rw [h0, inner_zero_left] at h1
  simp only [mul_one, Pi.zero_apply, mul_zero, add_zero] at h1
  nlinarith [sq_nonneg (p.1.1 0), (h.shift_pos (torusCoord 0 (edgeInv p.1)).1).1]

omit h hδ in
/-- The sheets over the shifted conormal meet it at their edges only. -/
theorem eq_zero_of_conormalSheet_eq (hδ' : ∀ q q' : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → ‖q'.2‖ < δ →
      tubeBase K N N' q = tubeBase K N N' q' → q.2 = q'.2 ∧ ∃ k : ℤ, q.1 - q'.1 = k * (2 * Real.pi))
    (hr0 : r ≠ 0) {l : ℝ} {p : wall (thickening Annulus.region)} {x : ℝ × ℂ}
    (hp : conormalSheet K b g N N' r l p = conormalPoint K b g N N' 0 0 0 x) : p.1.1 0 = 0 := by
  rw [conormalSheet, conormalPoint_eq, conormalPoint_eq] at hp
  have h1 := (hδ' _ _ ((one_mul (r * p.1.1 0 / √(1 + p.1.1 0 ^ 2)) ▸
    norm_displacement_le r (p.1.1 0) (right_mem_Icc.2 zero_le_one)).trans_lt hr)
    (by
      rw [show (![0, 0] : Fin 2 → ℝ) = 0 from funext fun j => by fin_cases j <;> rfl, norm_zero]
      exact (abs_nonneg r).trans_lt hr) (congrArg Prod.fst hp)).1
  have h2 : r * p.1.1 0 / √(1 + p.1.1 0 ^ 2) = 0 := by simpa using congrFun h1 0
  exact ((mul_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right
    (Real.sqrt_pos.2 (by positivity)).ne')).resolve_left hr0)

/-- The moving sheets over the shifted conormal are proper. -/
theorem isProperMap_conormalSheet : IsProperMap fun q : ℝ × wall (thickening Annulus.region) =>
    (q.1, conormalSheet K b g N N' r (Real.smoothTransition q.1) q.2) := by
  have hc := continuous_fst.prodMk (contMDiff_conormalSheet h hδ hr).continuous
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  -- bounds for the knot and its frame
  have hd {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) : Continuous (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    (f := fun θ => (‖deriv (K 0) θ‖ + |r| * ‖deriv N θ‖, (g θ)⁻¹))
    (((hd (K.contDiff 0)).norm.add ((hd h.contDiff.1).norm.const_mul _)).prodMk
      (h.contDiff_shift.2.continuous.inv₀ fun θ => (h.shift_pos θ).2.ne')).continuousOn
  obtain ⟨C', hC', h1⟩ := exists_isCompact_wall (1 + 2 * (R * M))
  refine ((isCompact_Icc (a := -R) (b := R)).prod hC').of_isClosed_subset (hC.isClosed.preimage hc)
    fun q hq => ?_
  have h2 := hR _ hq
  have hη : ‖(conormalSheet K b g N N' r (Real.smoothTransition q.1) q.2).2‖ ≤ R :=
    (norm_snd_le _).trans ((norm_snd_le _).trans h2)
  obtain ⟨x, hx⟩ : ∃ x, x = torusCoord 0 (edgeInv q.2.1) := ⟨_, rfl⟩
  have hθ : x.1 ∈ Icc (-Real.pi) Real.pi := by
    rw [hx, torusCoord, zero_add]
    exact Ioc_subset_Icc_self (Complex.arg_mem_Ioc _)
  have hM' := hM _ hθ
  have hl : Real.smoothTransition q.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h3 := inner_conormalSheet h hδ hr hl q.2 hx
  obtain ⟨η, hη'⟩ : ∃ η, η = (conormalSheet K b g N N' r (Real.smoothTransition q.1) q.2).2 :=
    ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = Real.smoothTransition q.1 * (r * q.2.1.1 0 / √(1 + q.2.1.1 0 ^ 2)) :=
    ⟨_, rfl⟩
  have hcr : |c| ≤ |r| := by
    rw [hc']
    exact (norm_le_pi_norm _ 0).trans (norm_displacement_le r (q.2.1.1 0) hl)
  rw [← hη'] at hη h3
  rw [← hc'] at h3
  have h4 := (Prod.norm_def _).symm.trans_le hM'
  have h5 : ‖deriv (K 0) x.1‖ + |r| * ‖deriv N x.1‖ ≤ M :=
    (le_abs_self _).trans ((le_max_left _ _).trans h4)
  have h6 : |(g x.1)⁻¹| ≤ M := (le_max_right _ _).trans h4
  have hg := (h.shift_pos x.1).2
  have h7 : q.2.1.1 0 ^ 2 ≤ R * M := by
    have h8 := h3 (1, 0)
    simp only [one_smul, Pi.zero_apply, zero_smul, add_zero, mul_one, mul_zero] at h8
    have h9 : ‖tubeSpeed K N N' (x.1, ![c, 0])‖ ≤ M := by
      have h10 : tubeSpeed K N N' (x.1, ![c, 0]) = deriv (K 0) x.1 + c • deriv N x.1 := by
        simp [tubeSpeed]
      rw [h10]
      refine (norm_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) h5)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hcr (norm_nonneg _)
    have h11 := (real_inner_le_norm η _).trans (mul_le_mul hη h9 (norm_nonneg _)
      ((norm_nonneg _).trans hη))
    rw [h8] at h11
    linarith [(h.shift_pos x.1).1]
  have h8 (a : ℝ) (u : Space) (hu : ‖u‖ = 1) (ha : ⟪η, u⟫ = g x.1 * a) : |a| ≤ R * M := by
    have h9 : |g x.1 * a| ≤ R := by
      rw [← ha]
      exact (abs_real_inner_le_norm η u).trans (by rw [hu, mul_one]; exact hη)
    calc |a| = |g x.1 * a| * |(g x.1)⁻¹| := by
          rw [← abs_mul, mul_comm (g x.1), mul_assoc, mul_inv_cancel₀ hg.ne', mul_one]
      _ ≤ R * M := mul_le_mul h9 h6 (abs_nonneg _) ((abs_nonneg _).trans h9)
  have hN := (h.orthonormal x.1).1
  have h9 := h8 x.2.re (N x.1) (hN 0) (by simpa using h3 (0, ![1, 0]))
  have h10 := h8 x.2.im (N' x.1) (hN 1) (by simpa using h3 (0, ![0, 1]))
  refine ⟨abs_le.1 ((norm_fst_le _).trans h2), h1 q.2 x ?_ ?_ ?_⟩
  · rw [hx]
    exact (congrArg Subtype.val (torusPoint_torusCoord 0 ⟨_, q.2.2⟩)).symm
  · nlinarith [sq_nonneg (q.2.1.1 0 - 1), abs_nonneg x.2.re]
  · linarith [Complex.norm_le_abs_re_add_abs_im x.2]

omit hr in
/-- The direction in which a sheet leaves the shifted conormal. -/
private theorem hasDerivAt_conormalPoint (hδ0 : 0 < δ) (r l : ℝ) (x : ℝ × ℂ) :
    HasDerivAt (fun s : ℝ => conormalPoint K b g N N' (r * s / √(1 + s ^ 2)) l (s ^ 2) x)
      (r • deriv (fun c => conormalPoint K b g N N' c l 0 x) 0) 0 := by
  have h0 : ‖(![l * 0, 0] : Fin 2 → ℝ)‖ < δ := by
    rw [show (![l * 0, 0] : Fin 2 → ℝ) = 0 from funext fun j => by fin_cases j <;> simp, norm_zero]
    exact hδ0
  have hx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (x.1, (![f z, 0] : Fin 2 → ℝ)) :=
    contDiff_const.prodMk (contDiff_pi.2 fun j => by fin_cases j; exacts [hf, contDiff_const])
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => conormalPoint K b g N N' z.1 l z.2 x) (0, 0) := by
    simp only [conormalPoint_eq]
    exact ((contDiff_tubeBase h.toIsSpaceFrame).comp (hx contDiff_fst)).contDiffAt.prodMk
      (contDiffAt_tubeCovector h.toIsSpaceFrame (hx (contDiff_const.mul contDiff_fst)).contDiffAt
        (contDiff_const.add contDiff_snd).contDiffAt contDiffAt_const (hδ _ h0).ne').snd
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => r * s / √(1 + s ^ 2)) r 0 := by
    have h4 : HasDerivAt (fun s : ℝ => √(1 + s ^ 2)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1).sqrt (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).fun_div h4 (by simp)
  have h4 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
  have h5 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (h3.prodMk h4) (by simp)
  have h6 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))) (by simp)
  refine h5.congr_deriv ?_
  rw [show (r, (0 : ℝ)) = r • (1, 0) from by simp, map_smul]
  exact congrArg (r • ·) h6.deriv.symm

/-- The direction in which a sheet leaves the shifted conormal. -/
theorem mfderiv_conormalSheet (t : ℝ) (m : thickening Annulus.region) :
    (show Phase from mfderiv (𝓡∂ 4) 𝓘(ℝ, Phase)
      (conormalSheet K b g N N' r (Real.smoothTransition t)) (wallEdge _ m)
        (EuclideanSpace.single 0 1)) = r • deriv (fun c => conormalPoint K b g N N' c
          (Real.smoothTransition t) 0 (torusCoord 0 m)) 0 := by
  obtain ⟨f, -, hf, hf'⟩ := exists_wallMap (e := (id : Phase → Phase)) (.id (I := 𝓘(ℝ, Phase)))
    ((contDiff_conormalFlow h hδ hr).comp (contDiff_const.prodMk contDiff_id))
    (fun q => conormalFlow_periodic h r t q) fun q => by simp
  have h1 : conormalSheet K b g N N' r (Real.smoothTransition t) = f := funext fun p =>
    (hf p _ (congrArg Subtype.val (torusPoint_torusCoord 0 ⟨_, p.2⟩)).symm).symm
  have h2 := hf' (torusCoord 0 m)
  rw [torusPoint_torusCoord, ← h1, mfderiv_id] at h2
  refine h2.trans (HasDerivAt.unique (F := Phase) ((((contDiff_conormalFlow h hδ hr).comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      (0, torusCoord 0 m)).hasFDerivAt.hasLineDerivAt (1, 0))
    ((hasDerivAt_conormalPoint h hδ ((abs_nonneg r).trans_lt hr) r (Real.smoothTransition t)
      (torusCoord 0 m)).congr_of_eventuallyEq (.of_forall fun s => ?_)))
  simp [conormalFlow]

end Conormal

end BareCurves

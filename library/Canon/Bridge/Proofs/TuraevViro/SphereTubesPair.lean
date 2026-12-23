/-
The two thin tubes about the opposite cores of the product of the circle and the sphere.
-/
import Canon.Bridge.Proofs.TQFT.CapCopies
import Canon.Bridge.Proofs.TQFT.ClosedFunctional
import Canon.Bridge.Proofs.TuraevViro.SphereCircleOdd
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubesOffCompact
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# Two thin tubes in the product of the circle and the sphere

Between the unit tubes about the two opposite cores of `S¹ × S²` lies a torus. Squeezing each
tube inside its unit tube gives two disjoint framed tubes with the same framed cores; the space
off the cores is the product of a torus and a line, and the squared values of the cores coloured
below `m` sum to `m` at the odd level `2 m + 1`.

## Main definitions

* `Canon.CircleSurgery.pairTubes`: the two thin tubes;
* `Canon.CircleSurgery.pairCylinder`: the torus times the line off their cores.

## Main results

* `Canon.CircleSurgery.isFramedLinkTubes_pairTubes`
* `Canon.CircleSurgery.isLocalDiffeomorphAt_pairCylinder`
* `Canon.CircleSurgery.exists_closedFunctional_pairTubes`
-/

noncomputable section

open Set Function Filter Topology Polynomial
open scoped Manifold ContDiff

namespace Canon.CircleSurgery

/-- The open solid torus squeezed into its unit tube, to first order the identity at the core. -/
def thinTorus (p : Circle × ℂ) : Circle × ℂ := (p.1, squeeze 1 p.2)

/-- The thin tubes about the two opposite cores. -/
def pairTubes : Fin 2 → Circle × ℂ → circleTimesSphereManifold.carrier :=
  ![nearTube ∘ thinTorus, farTube ∘ thinTorus]

theorem thinTorus_zero (z : Circle) : thinTorus (z, 0) = (z, 0) :=
  Prod.ext rfl (squeeze_zero 1)

theorem norm_snd_thinTorus_lt (p : Circle × ℂ) : ‖(thinTorus p).2‖ < 1 :=
  norm_squeeze_lt one_pos p.2

theorem coreCircle_pairTubes :
    coreCircle (pairTubes 0) = coreCircle nearTube ∧
      coreCircle (pairTubes 1) = coreCircle farTube :=
  ⟨congrArg range (funext fun z => congrArg nearTube (thinTorus_zero z)),
    congrArg range (funext fun z => congrArg farTube (thinTorus_zero z))⟩

/-- The two thin tubes are framed tubes. -/
theorem isFramedLinkTubes_pairTubes :
    IsFramedLinkTubes circleTimesSphereManifold.orientation pairTubes := by
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_, inferInstance⟩
  · exact coreCircle_pairTubes.1.symm ▸
      (TubeSplice.isFramedLinkTubes_nearTube.tube (0 : Fin 1)).comp_squeeze one_pos
  · exact coreCircle_pairTubes.2.symm ▸
      (TubeExterior.isFramedLinkTubes_farTube.tube (0 : Fin 1)).comp_squeeze one_pos
  have h : Disjoint (range (pairTubes 1)) (range (pairTubes 0)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨hp, e⟩ := farTube_eq_nearTube_iff.1
      (hq.symm : farTube (thinTorus p) = nearTube (thinTorus q))
    have hn := congrArg (fun x : Circle × ℂ => ‖x.2‖) e
    simp only [norm_inv] at hn
    have h1 := norm_snd_thinTorus_lt q
    rw [← hn] at h1
    exact absurd (norm_snd_thinTorus_lt p)
      (not_lt.2 ((inv_lt_one₀ (norm_pos_iff.2 hp)).1 h1).le)
  exact fun i j hij => by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h.symm, h, absurd rfl hij]

/-- Off the two cores the product is the first solid torus less its core. -/
theorem forall_notMem_coreCircle_pairTubes_iff {z : circleTimesSphereManifold.carrier} :
    (∀ i, z ∉ coreCircle (pairTubes i)) ↔ ∃ q : Circle × ℂ, q.2 ≠ 0 ∧ nearTube q = z := by
  rw [Fin.forall_fin_two, coreCircle_pairTubes.1, coreCircle_pairTubes.2]
  refine ⟨fun ⟨h₀, h₁⟩ => ?_, ?_⟩
  · rcases range_nearTube_union_range_farTube.ge (mem_univ z) with ⟨q, rfl⟩ | ⟨⟨c, w⟩, rfl⟩
    · exact ⟨q, fun h => h₀ ⟨q.1, congrArg nearTube (Prod.ext rfl h.symm)⟩, rfl⟩
    · have hw : w ≠ 0 := fun h => h₁ ⟨c, h ▸ rfl⟩
      exact ⟨(c, w⁻¹), inv_ne_zero hw, (farTube_eq_nearTube_inv c hw).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun ⟨c, hc⟩ => hq ?_, fun ⟨c, hc⟩ => (farTube_eq_nearTube_iff.1 hc).1 rfl⟩
    exact (congrArg Prod.snd (nearTube_injective hc)).symm

/-- The root `r` of `r⁻¹ - r = s`. -/
private def radiusOf (s : ℝ) : ℝ := (√(s ^ 2 + 4) - s) / 2

private theorem radiusOf_pos (s : ℝ) : 0 < radiusOf s := by
  have : |s| < √(s ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have := (abs_lt.1 this).2
  rw [radiusOf]
  linarith

private theorem inv_sub_radiusOf (s : ℝ) : (radiusOf s)⁻¹ - radiusOf s = s := by
  have hr := radiusOf_pos s
  have hs : √(s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
  field_simp
  rw [radiusOf]
  nlinarith

private theorem radiusOf_inv_sub {r : ℝ} (hr : 0 < r) : radiusOf (r⁻¹ - r) = r := by
  have : √((r⁻¹ - r) ^ 2 + 4) = r⁻¹ + r :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by field_simp; ring)
  rw [radiusOf, this]
  ring

/-- The punctured solid torus as the product of a torus and a line. -/
private def polarCylinder :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (Circle × ℂ) ((Circle × Circle) × ℝ) ∞ where
  toFun q := ((q.1, LensGluing.phase q.2), √2 * (‖q.2‖⁻¹ - ‖q.2‖))
  invFun p := (p.1.1, (radiusOf (p.2 / √2) : ℂ) * p.1.2)
  source := {q | q.2 ≠ 0}
  target := univ
  map_source' _ _ := trivial
  map_target' p _ := mul_ne_zero (Complex.ofReal_ne_zero.2 (radiusOf_pos _).ne')
    (Circle.coe_ne_zero _)
  left_inv' q hq := by
    refine Prod.ext rfl ?_
    show (radiusOf (√2 * (‖q.2‖⁻¹ - ‖q.2‖) / √2) : ℂ) * LensGluing.phase q.2 = q.2
    rw [mul_div_cancel_left₀ _ (by positivity : √(2 : ℝ) ≠ 0),
      radiusOf_inv_sub (norm_pos_iff.2 hq), mul_comm]
    exact LensGluing.phase_mul_norm q.2
  right_inv' p _ := by
    refine Prod.ext (Prod.ext rfl (LensGluing.phase_ofReal_mul (radiusOf_pos _) _)) ?_
    show √2 * (‖(radiusOf (p.2 / √2) : ℂ) * p.1.2‖⁻¹ - ‖(radiusOf (p.2 / √2) : ℂ) * p.1.2‖) = p.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (radiusOf_pos _).le, inv_sub_radiusOf,
      mul_div_cancel₀ _ (by positivity : √(2 : ℝ) ≠ 0)]
  open_source := isOpen_ne_fun continuous_snd continuous_const
  open_target := isOpen_univ
  contMDiffOn_toFun q hq := by
    have hn : ContDiffAt ℝ ∞ (fun w : ℂ => √2 * (‖w‖⁻¹ - ‖w‖)) q.2 :=
      contDiffAt_const.mul (((contDiffAt_norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).sub
        (contDiffAt_norm ℝ hq))
    exact ((contMDiffAt_fst.prodMk ((LensGluing.contMDiffAt_phase hq).comp q
      contMDiffAt_snd)).prodMk (hn.contMDiffAt.comp q contMDiffAt_snd)).contMDiffWithinAt
  contMDiffOn_invFun := by
    have hr : ContDiff ℝ ∞ fun s : ℝ => radiusOf (s / √2) :=
      (((((contDiff_id.div_const √2).pow 2).add contDiff_const).sqrt fun s => by positivity).sub
        (contDiff_id.div_const √2)).div_const 2
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
      contMDiff_coe_sphere (n := 1)
    exact ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        (((Complex.ofRealCLM.contDiff.comp hr).contMDiff.comp contMDiff_snd).prodMk_space
          (hcoe.comp (contMDiff_snd.comp contMDiff_fst))))).contMDiffOn

/-- The product of a torus and a line that the space off the two cores is. -/
def pairCylinder : circleTimesSphereManifold.carrier → (Circle × Circle) × ℝ :=
  polarCylinder ∘ invFun nearTube

theorem pairCylinder_nearTube (q : Circle × ℂ) :
    pairCylinder (nearTube q) = ((q.1, LensGluing.phase q.2), √2 * (‖q.2‖⁻¹ - ‖q.2‖)) :=
  congrArg polarCylinder (leftInverse_invFun nearTube_injective q)

/-- Off the two cores the product is a torus times a line. -/
theorem isLocalDiffeomorphAt_pairCylinder {z : circleTimesSphereManifold.carrier}
    (hz : ∀ i, z ∉ coreCircle (pairTubes i)) :
    IsLocalDiffeomorphAt (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ pairCylinder z := by
  obtain ⟨q, hq, rfl⟩ := forall_notMem_coreCircle_pairTubes_iff.1 hz
  refine (isLocalDiffeomorph_nearTube q).of_comp_right ?_
  exact (show IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    ∞ polarCylinder q from
    ⟨polarCylinder, hq, fun _ _ => rfl⟩).congr_of_eventuallyEq
    (Eventually.of_forall fun u => congrArg polarCylinder (leftInverse_invFun nearTube_injective u))

theorem injOn_pairCylinder : InjOn pairCylinder {z | ∀ i, z ∉ coreCircle (pairTubes i)} := by
  rintro _ hx _ hy e
  obtain ⟨q, hq, rfl⟩ := forall_notMem_coreCircle_pairTubes_iff.1 hx
  obtain ⟨q', hq', rfl⟩ := forall_notMem_coreCircle_pairTubes_iff.1 hy
  exact congrArg nearTube (polarCylinder.injOn hq hq'
    (((congrArg polarCylinder (leftInverse_invFun nearTube_injective q)).symm.trans e).trans
      (congrArg polarCylinder (leftInverse_invFun nearTube_injective q'))))

theorem surjOn_pairCylinder : SurjOn pairCylinder {z | ∀ i, z ∉ coreCircle (pairTubes i)} univ :=
  fun p _ => ⟨nearTube (polarCylinder.invFun p),
    forall_notMem_coreCircle_pairTubes_iff.2 ⟨_, polarCylinder.map_target trivial, rfl⟩,
    (congrArg polarCylinder (leftInverse_invFun nearTube_injective _)).trans
      (polarCylinder.right_inv trivial)⟩

/-- The thin tubes less their cores are the parts of positive and of negative height. -/
theorem mem_range_pairTubes_iff {z : circleTimesSphereManifold.carrier}
    (hz : ∀ i, z ∉ coreCircle (pairTubes i)) :
    (z ∈ range (pairTubes 0) ↔ 0 < (pairCylinder z).2) ∧
      (z ∈ range (pairTubes 1) ↔ (pairCylinder z).2 < 0) := by
  obtain ⟨q, hq, rfl⟩ := forall_notMem_coreCircle_pairTubes_iff.1 hz
  have hq0 := norm_pos_iff.2 hq
  have key : ∀ v : ℂ, v ∈ range (squeeze 1) ↔ ‖v‖ < 1 := fun v => by
    refine ⟨fun ⟨w, hw⟩ => hw ▸ norm_squeeze_lt one_pos w, fun hv => ?_⟩
    rw [squeeze, ← image_univ, ← OpenPartialHomeomorph.univBall_source (0 : ℂ) 1,
      (OpenPartialHomeomorph.univBall (0 : ℂ) 1).image_source_eq_target,
      OpenPartialHomeomorph.univBall_target _ one_pos]
    exact mem_ball_zero_iff.2 hv
  rw [pairCylinder_nearTube]
  constructor
  · refine Iff.trans ?_ ((mul_pos_iff_of_pos_left (by positivity)).trans sub_pos).symm
    rw [show ‖q.2‖ < ‖q.2‖⁻¹ ↔ ‖q.2‖ < 1 by
      constructor <;> intro h <;> nlinarith [mul_inv_cancel₀ hq0.ne', inv_pos.2 hq0], ← key]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.2, congrArg Prod.snd (nearTube_injective hp)⟩,
      fun ⟨w, hw⟩ => ⟨(q.1, w), congrArg nearTube (Prod.ext rfl hw)⟩⟩
  · refine Iff.trans ?_ ((smul_neg_iff_of_pos_left (α := ℝ) (β := ℝ)
      (by positivity : (0 : ℝ) < √2)).trans sub_neg).symm
    rw [show ‖q.2‖⁻¹ < ‖q.2‖ ↔ ‖q.2⁻¹‖ < 1 by
      rw [norm_inv, inv_lt_one₀ hq0, inv_lt_iff_one_lt_mul₀ hq0, ← sq, one_lt_sq_iff₀ hq0.le],
      ← key]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨-, e⟩ := farTube_eq_nearTube_iff.1 hp
      exact ⟨p.2, by rw [← e, inv_inv]; rfl⟩
    · rintro ⟨w, hw⟩
      refine ⟨(q.1, w), ?_⟩
      show farTube (q.1, squeeze 1 w) = _
      rw [hw, farTube_eq_nearTube_inv _ (inv_ne_zero hq), inv_inv]

/-- The height of a point of a thin tube less its core. -/
theorem abs_snd_pairCylinder_pairTubes (i : Fin 2) (z : Circle) {v : ℂ} (hv : v ≠ 0) :
    |(pairCylinder (pairTubes i (z, v))).2| = √2 / (‖v‖ * √(1 + ‖v‖ ^ 2)) := by
  have hv' := norm_pos_iff.2 hv
  have hs : 0 < √(1 + ‖v‖ ^ 2) := by positivity
  have hw : squeeze 1 v ≠ 0 := fun h => hv (squeeze_injective (h.trans (squeeze_zero 1).symm))
  have hn : ‖squeeze 1 v‖ = ‖v‖ / √(1 + ‖v‖ ^ 2) := by
    rw [squeeze_eq one_pos, one_mul, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div]
  have h : ‖squeeze 1 v‖⁻¹ - ‖squeeze 1 v‖ = (‖v‖ * √(1 + ‖v‖ ^ 2))⁻¹ := by
    rw [hn]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hd : |√2 * (‖squeeze 1 v‖⁻¹ - ‖squeeze 1 v‖)| = √2 / (‖v‖ * √(1 + ‖v‖ ^ 2)) := by
    rw [h, abs_of_pos (by positivity), div_eq_mul_inv]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show |(pairCylinder (nearTube (z, squeeze 1 v))).2| = _
    rw [pairCylinder_nearTube]
    exact hd
  · show |(pairCylinder (farTube (z, squeeze 1 v))).2| = _
    rw [farTube_eq_nearTube_inv z hw, pairCylinder_nearTube]
    dsimp only
    rw [norm_inv, inv_inv, ← neg_sub, mul_neg, abs_neg]
    exact hd

/-- The squeezing of the solid torus read in angles is the identity to first order at the core. -/
private theorem tangentMap_comp_thinTorus {g : Circle × ℂ → CircleTimesSphere}
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g) (u : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((g ∘ thinTorus) ∘ Link.tubeCover)
        ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  let S : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, squeeze 1 q.2)
  have hS : HasFDerivAt S (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (u, 0) := by
    have hc : HasFDerivAt (fun z : ℂ => (√(1 + ‖z‖ ^ 2))⁻¹)
        (0 : ℂ →L[ℝ] ℝ) 0 := by
      have h1 := ((((hasStrictFDerivAt_norm_sq (0 : ℂ)).hasFDerivAt.const_add 1).sqrt
        (by simp)).comp (0 : ℂ) (hasFDerivAt_id (0 : ℂ)))
      have h2 := (hasDerivAt_inv (x := √(1 + ‖(0 : ℂ)‖ ^ 2)) (by simp)).comp_hasFDerivAt (0 : ℂ) h1
      simpa [Function.comp_def] using h2
    have hq : HasFDerivAt (squeeze 1) (ContinuousLinearMap.id ℝ ℂ) 0 := by
      have h := hc.smul (hasFDerivAt_id (0 : ℂ))
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_one, inv_one, one_smul, id_eq, ContinuousLinearMap.smulRight_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => by
        rw [squeeze_eq one_pos, one_mul]; rfl)
    exact HasFDerivAt.prodMk (hasFDerivAt_fst (p := (u, (0 : ℂ))))
      ((hq.comp (f := Prod.snd) (u, (0 : ℂ))
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, (0 : ℂ))))).congr_fderiv
        (ContinuousLinearMap.id_comp _))
  rw [show (g ∘ thinTorus) ∘ Link.tubeCover = (g ∘ Link.tubeCover) ∘ S from rfl]
  refine (tangentMap_comp_at _ (((hg _).mdifferentiableAt (by simp)).comp _
    ((isLocalDiffeomorph_tubeCover _).mdifferentiableAt (by simp)))
    hS.differentiableAt.mdifferentiableAt).trans (congrArg _ (Bundle.TotalSpace.ext ?_ ?_))
  · exact Prod.ext rfl (squeeze_zero 1)
  · refine heq_of_eq ?_
    show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) S (u, 0) ((0 : ℝ), (1 : ℂ)) = _
    rw [mfderiv_eq_fderiv, hS.fderiv]
    rfl

/-- **The two thin tubes.**  At the level `2 m + 1` some functional of the product has the sum `m`
of squared values on their cores coloured below `m`. -/
theorem exists_closedFunctional_pairTubes {m : ℕ} (hm : 1 ≤ m) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    (C : FramedLink (𝓡 3) circleTimesSphereManifold.carrier) (e : Fin 2 ≃ Fin C.numComponents)
    (hC : ∀ j u, C.band (e j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (pairTubes j ∘ Link.tubeCover)
      ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) :
    ∃ Φ : SkeinModule circleTimesSphereManifold.orientation ℂ a →ₗ[ℂ] ℂ,
      IsClosedFunctional θ (2 * m + 1) Φ ∧
      ∑ c : Fin 2 → Fin m, ‖Φ (SkeinModule.threadEach circleTimesSphereManifold.orientation a C
        fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 = m := by
  have : ConnectedSpace circleTimesSphereManifold.carrier := connectedSpace_circleTimesSphere
  obtain ⟨Φ, hΦ, -⟩ :=
    circleTimesSphereManifold.exists_pairFunctional (a := a) (by omega : 3 ≤ 2 * m + 1) ha
  refine ⟨Φ, isClosedFunctional_of_isPairValue hθ hΦ, ?_⟩
  have hval : ∀ c : Fin 2 → Fin m, Φ (SkeinModule.threadEach circleTimesSphereManifold.orientation
      a C fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ)) =
      if c 0 = c 1 then 1 else 0 := fun c => by
    set P : Fin (nearFramedCore.union farFramedCore disjoint_image_framedCores).numComponents → ℂ[X] :=
      Fin.append (fun _ => Chebyshev.S ℂ ((c 0 : ℕ) : ℤ)) fun _ => Chebyshev.S ℂ ((c 1 : ℕ) : ℤ)
    have hP : ∀ j : Fin 2, P j = Chebyshev.S ℂ ((c j : ℕ) : ℤ) :=
      Fin.forall_fin_two.2 ⟨Fin.append_left (m := 1) (n := 1) _ _ 0,
        Fin.append_right (m := 1) (n := 1) _ _ 0⟩
    let e' : Fin (nearFramedCore.union farFramedCore disjoint_image_framedCores).numComponents ≃
        Fin C.numComponents := e
    refine (congrArg Φ ((congrArg
      (SkeinModule.threadEach circleTimesSphereManifold.orientation a C)
      (show (fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ)) = P ∘ e'.symm from
        funext fun i => (hP _).symm)).trans
      (SkeinModule.threadEach_of_band_eq e' (fun _ => false) (fun j u => ?_) P))).trans ?_
    rotate_left
    · exact (apply_threadEach_cores_chebyshev_of_odd ha Φ hΦ (c 0).2 (c 1).2).trans
        (if_congr Fin.val_inj rfl rfl)
    simp only [Bool.false_eq_true, if_false]
    refine (hC j u).trans ?_
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ((tangentMap_comp_thinTorus isLocalDiffeomorph_nearTube u).trans
        (band_nearFramedCore u (0 : Fin 1)).symm).trans
          (congrFun (Fin.append_left (m := 1) (n := 1) nearFramedCore.band farFramedCore.band 0) u).symm
    · exact ((tangentMap_comp_thinTorus isLocalDiffeomorph_farTube u).trans
        (band_farFramedCore u (0 : Fin 1)).symm).trans
          (congrFun (Fin.append_right (m := 1) (n := 1) nearFramedCore.band farFramedCore.band 0) u).symm
  simp only [hval]
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin m)) _
    (fun p => ‖(if p.1 = p.2 then 1 else 0 : ℂ)‖ ^ 2) fun c => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  simp [apply_ite norm, ite_pow]

end Canon.CircleSurgery

end

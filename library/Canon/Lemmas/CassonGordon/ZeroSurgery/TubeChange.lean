import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftTube
import Canon.Lemmas.Knot.TubeAmbient

/-!
# Change of zero-framed tube of the lift of a knot

Two zero-framed tubes about the lift of a knot differ, near the core, by a diffeomorphism of the
cover that preserves orientation, is supported in a tube and induces the identity on the first
homology of the complement of the lift.  Both tubes have the same meridian class there: the
deformations that straighten the change of tubes stay off the core, and no twist is left as both
parallels are null and the degree of the meridian is one.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_diffeomorph_tubeChange`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Metric Set Topology
open SingularHomology CassonGordon

noncomputable section

namespace Knot

/-- Shrinkings compose by adding their parameters. -/
theorem radialShrink_radialShrink {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℂ) :
    radialShrink a (radialShrink b w) = radialShrink (a + b) w := by
  have hn := Complex.normSq_nonneg w
  have h1 : 0 < 1 + b * Complex.normSq w := by nlinarith [mul_nonneg hb hn]
  have h2 : 0 < 1 + (a + b) * Complex.normSq w := by
    nlinarith [mul_nonneg ha hn, mul_nonneg hb hn]
  have h3 : 1 + a * Complex.normSq (radialShrink b w) =
      (1 + (a + b) * Complex.normSq w) / (1 + b * Complex.normSq w) := by
    rw [normSq_radialShrink hb, eq_div_iff h1.ne']
    field_simp
    ring
  conv_lhs => rw [radialShrink, h3, radialShrink, smul_smul]
  rw [radialShrink, ← mul_inv, Real.sqrt_div h2.le,
    div_mul_cancel₀ _ (Real.sqrt_pos.2 h1).ne']

/-- A point of a small enough disc is the image of one of the unit disc under a shrinking. -/
theorem exists_radialShrink_eq {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ (√(1 + s))⁻¹) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ radialShrink s w = z := by
  have hz2 : (1 + s) * Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [inv_pow, Real.sq_sqrt (by linarith)] at h
    have h4 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 + s)
    rwa [mul_inv_cancel₀ (by linarith)] at h4
  have hlt : s * Complex.normSq z < 1 := by
    rcases (Complex.normSq_nonneg z).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact zero_lt_one
    · nlinarith
  have h1 : 0 < 1 - s * Complex.normSq z := by linarith
  have hn : Complex.normSq (radialGrow s z) = Complex.normSq z / (1 - s * Complex.normSq z) := by
    rw [radialGrow, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
      inv_pow, Real.sq_sqrt h1.le]
    field_simp
  refine ⟨radialGrow s z, ?_, ?_⟩
  · have h : Complex.normSq (radialGrow s z) ≤ 1 := by
      rw [hn, div_le_one h1]
      linarith
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (radialGrow s z)]
  · have h3 : 1 + s * Complex.normSq (radialGrow s z) = (1 - s * Complex.normSq z)⁻¹ := by
      rw [hn]
      field_simp
      ring
    rw [radialShrink, h3, Real.sqrt_inv, inv_inv, radialGrow, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

namespace IsZeroSurgeryOfLift.IsZeroFramedTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν ν' : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}
  {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}

omit [T2Space M] in
/-- A core family in the half tube, read on the circle and the plane, is continuous. -/
theorem continuous_coreTube (hν : IsZeroFramedTube K o p ν) (hΓ : IsCoreFamily Γ) :
    Continuous fun x : ℝ × Circle × ℂ =>
      halfTubeMap ν (Γ x.1 (Complex.arg x.2.1, x.2.2)) := by
  have hq : IsQuotientMap (Prod.map id (Prod.map Circle.exp id) : ℝ × ℝ × ℂ → ℝ × Circle × ℂ) :=
    ((IsOpenMap.id).prodMap
      (((Manifold.isLocalDiffeomorph_circleExp (n := 1)).isOpenMap).prodMap IsOpenMap.id)
        ).isQuotientMap (by fun_prop) (Function.Surjective.prodMap Function.surjective_id
          (Function.Surjective.prodMap (fun z => ⟨_, Circle.exp_arg z⟩) Function.surjective_id))
  refine hq.continuous_iff.2 ((hν.contMDiff_halfTubeMap.1.continuous.comp
    hΓ.contDiff.continuous).congr fun x => ?_)
  obtain ⟨u, t, w⟩ := x
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  change halfTubeMap ν (Γ u (t, w)) =
    halfTubeMap ν (Γ u (Complex.arg (Circle.exp t : ℂ), w))
  rw [show Complex.arg (Circle.exp t : ℂ) = t + k * (2 * Real.pi) by linarith, hΓ.map_add_int]
  exact congrArg (fun v => ν (v, radialShrink 4 (Γ u (t, w)).2))
    (Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩)

omit [T2Space M] in
/-- A point of the half tube off the core lies in the complement of the lift. -/
theorem halfTubeMap_mem (hν : IsZeroFramedTube K o p ν) {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    halfTubeMap ν q ∈ (p ⁻¹' K.carrier)ᶜ :=
  hν.2.2.2.1 (Circle.exp q.1, radialShrink 4 q.2) (hν.shrink_mem_source _ _) fun h =>
    hq (radialShrink_injective (by norm_num) (h.trans (radialShrink_zero 4).symm))

/-- A member of a core family in the half tube, off the core. -/
def coreMap (hν : IsZeroFramedTube K o p ν) (hΓ : IsCoreFamily Γ) (u : ℝ) :
    C(PuncturedTube, ↥((p ⁻¹' K.carrier)ᶜ)) :=
  ⟨fun q => ⟨halfTubeMap ν (Γ u (Complex.arg (q.1.1 : ℂ), q.1.2)),
      hν.halfTubeMap_mem (hΓ.snd_ne_zero u q.2)⟩,
    ((hν.continuous_coreTube hΓ).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
      _⟩

omit [T2Space M] in
/-- The members of a core family are homotopic off the core. -/
theorem map_coreMap_eq (hν : IsZeroFramedTube K o p ν) (hΓ : IsCoreFamily Γ) :
    integralH1.map (hν.coreMap hΓ 0) = integralH1.map (hν.coreMap hΓ 1) :=
  integralH1.map_eq_of_homotopic ⟨⟨⟨fun x => hν.coreMap hΓ (x.1 : ℝ) x.2,
    ((hν.continuous_coreTube hΓ).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩, fun _ => rfl, fun _ => rfl⟩⟩

/-- The half tube off the core. -/
def halfPuncture (hν : IsZeroFramedTube K o p ν) : C(PuncturedTube, ↥((p ⁻¹' K.carrier)ᶜ)) :=
  hν.coreMap (isCoreFamily_radialShrink le_rfl) 0

omit [T2Space M] in
/-- The value of the half tube off the core. -/
theorem halfPuncture_apply (hν : IsZeroFramedTube K o p ν) (q : PuncturedTube) :
    (hν.halfPuncture q : M) = ν (q.1.1, radialShrink 4 q.1.2) := by
  simp [halfPuncture, coreMap, halfTubeMap, Circle.exp_arg]

/-- The twist of the punctured tube. -/
def twistPuncture (k : ℤ) : C(PuncturedTube, PuncturedTube) :=
  ⟨fun q => ⟨(q.1.1, ((Circle.zpowMap k q.1.1 : Circle) : ℂ) * q.1.2),
    mul_ne_zero (Circle.coe_ne_zero _) q.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk ((continuous_subtype_val.comp
      ((Circle.zpowMap k).continuous.comp (continuous_fst.comp continuous_subtype_val))).mul
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

/-- The radius to which the half tube squeezes the unit circle. -/
def halfRadius : ℝ := (√5)⁻¹

/-- The radius lies strictly between zero and one. -/
theorem halfRadius_mem_Ioo : halfRadius ∈ Ioo (0 : ℝ) 1 := by
  have h : (1 : ℝ) < √5 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  exact ⟨inv_pos.2 (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩

omit [T2Space M] in
/-- The meridian of the half tube. -/
theorem halfPuncture_comp_sliceRight (hν : IsZeroFramedTube K o p ν) :
    hν.halfPuncture.comp (torusIn.comp (FundamentalGroup.sliceRight 1)) =
      hν.roundCurve ⟨halfRadius, halfRadius_mem_Ioo⟩ :=
  ContinuousMap.ext fun v => Subtype.ext ((hν.halfPuncture_apply _).trans
    (by norm_num [torusIn, FundamentalGroup.sliceRight, roundCurve, radialShrink,
      Complex.normSq_eq_norm_sq, Circle.norm_coe, halfRadius]))

omit [T2Space M] in
/-- The parallel of the half tube. -/
theorem halfPuncture_comp_sliceLeft (hν : IsZeroFramedTube K o p ν) :
    hν.halfPuncture.comp (torusIn.comp (FundamentalGroup.sliceLeft 1)) =
      hν.sideCurve ⟨halfRadius, halfRadius_mem_Ioo⟩ :=
  ContinuousMap.ext fun v => Subtype.ext ((hν.halfPuncture_apply _).trans
    (by norm_num [torusIn, FundamentalGroup.sliceLeft, sideCurve, radialShrink,
      Complex.normSq_eq_norm_sq, Circle.norm_coe, halfRadius, Complex.real_smul]))

omit [T2Space M] in
/-- The classes of meridian and parallel of the half tube. -/
theorem map_halfPuncture (hν : IsZeroFramedTube K o p ν) :
    integralH1.map (hν.halfPuncture.comp (torusIn.comp (FundamentalGroup.sliceRight 1)))
        integralH1.circleGenerator =
      integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator ∧
    integralH1.map (hν.halfPuncture.comp (torusIn.comp (FundamentalGroup.sliceLeft 1)))
        integralH1.circleGenerator = 0 := by
  rw [halfPuncture_comp_sliceRight, halfPuncture_comp_sliceLeft, meridianCurve_eq,
    integralH1.map_eq_of_homotopic (hν.homotopic_roundCurve _ ⟨_, squeezedRadius_mem_Ioo⟩),
    integralH1.map_eq_of_homotopic (hν.homotopic_sideCurve _ ⟨_, squeezedRadius_mem_Ioo⟩),
    ← parallelCurve_eq]
  exact ⟨rfl, hν.chainClass_parallel_eq_zero⟩

omit [T2Space M] in
/-- A twist carries the meridian to itself and adds meridians to the parallel. -/
theorem map_halfPuncture_twist (hν : IsZeroFramedTube K o p ν) (k : ℤ) :
    integralH1.map ((hν.halfPuncture.comp (twistPuncture k)).comp
        (torusIn.comp (FundamentalGroup.sliceRight 1))) integralH1.circleGenerator =
      integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator ∧
    integralH1.map ((hν.halfPuncture.comp (twistPuncture k)).comp
        (torusIn.comp (FundamentalGroup.sliceLeft 1))) integralH1.circleGenerator =
      k • integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator := by
  obtain ⟨hm, hp⟩ := hν.map_halfPuncture
  refine ⟨?_, ?_⟩
  · rw [← hm]
    refine LinearMap.congr_fun (congrArg integralH1.map (ContinuousMap.ext fun v => ?_)) _
    refine congrArg hν.halfPuncture (Subtype.ext ?_)
    simp [twistPuncture, torusIn, FundamentalGroup.sliceRight, Circle.zpowMap]
  · let c : C(Circle, Circle × Circle) := (ContinuousMap.id Circle).prodMk (Circle.zpowMap k)
    have e : (hν.halfPuncture.comp (twistPuncture k)).comp
        (torusIn.comp (FundamentalGroup.sliceLeft 1)) =
        (hν.halfPuncture.comp torusIn).comp c := ContinuousMap.ext fun v =>
      congrArg hν.halfPuncture (Subtype.ext (by
        simp [twistPuncture, torusIn, c, FundamentalGroup.sliceLeft]))
    rw [e, integralH1.map_comp_apply,
      ← integralH1.map_fst_add_map_snd (integralH1.map c integralH1.circleGenerator),
      integralH1.map_comp_apply _ ContinuousMap.fst,
      integralH1.map_comp_apply _ ContinuousMap.snd, ← integralH1.map_comp_apply ContinuousMap.fst,
      ← integralH1.map_comp_apply ContinuousMap.snd]
    rw [show ContinuousMap.fst.comp c = ContinuousMap.id Circle from rfl,
      show ContinuousMap.snd.comp c = Circle.zpowMap k from rfl,
      integralH1.map_zpowMap_circleGenerator, integralH1.map_id, LinearMap.id_apply, map_zsmul,
      map_add, map_zsmul, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hm, hp, zero_add]

end IsZeroSurgeryOfLift.IsZeroFramedTube

namespace IsSmoothCyclicBranchedCover

open IsZeroSurgeryOfLift IsZeroFramedTube

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν ν' : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

/-- **The straightened change of tubes**: two zero-framed tubes differ by two core families
joining the change to the identity, and they have the same meridian class. -/
theorem exists_coreFamilies (h : IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (hν' : IsZeroFramedTube K o p ν') :
    ∃ (S : ℝ) (Γ₃ Γ₄ : ℝ → ℝ × ℂ → ℝ × ℂ), 0 ≤ S ∧ IsCoreFamily Γ₃ ∧ IsCoreFamily Γ₄ ∧
      (∀ q, Γ₄ 0 q = Γ₃ 0 q) ∧ (∀ q, Γ₄ 1 q = q) ∧
      (∀ q, halfTubeMap ν (Γ₃ 1 q) = halfTubeMap ν' (q.1, radialShrink S q.2)) ∧
      integralH1.map (meridianCurve hν'.openTube_mem_iff) integralH1.circleGenerator =
        integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator := by
  have hcore : ∀ i s, hν.liftLink i s = hν'.liftLink i s := fun _ s => by
    have hmem : ∀ {ν₀ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞},
        IsZeroFramedTube K o p ν₀ → ν₀ (Circle.exp s, 0) ∈ p ⁻¹' K.carrier := fun hν₀ => by
      rw [mem_preimage, hν₀.2.1]
      exact K.carrier_fin_one ▸ mem_range_self _
    exact h.injOn_preimage_carrier (hmem hν) (hmem hν') ((hν.2.1 s).trans (hν'.2.1 s).symm)
  let B : Tube hν.liftLink := hν'.halfTube.copy hν.liftLink hcore
  have hB : B.PreservesOrientation o := hν'.preservesOrientation_halfTube
  obtain ⟨S, G, k, ε, Γ₃, Γ₄, hS, hG, hAG, hε, hΓ₃, hΓ₄, h31, h40, h41⟩ :=
    hν.halfTube.exists_isCoreFamily_change B 0
  have hεt : ε = true :=
    hε.2 fun t => Tube.coreDet_pos_of_preservesOrientation hν.preservesOrientation_halfTube hB 0
      hG hAG t
  subst hεt
  -- on classes of the punctured tube
  have hAG' : ∀ q : ℝ × ℂ, halfTubeMap ν (G q) = halfTubeMap ν' (q.1, radialShrink S q.2) := hAG
  let hΓs := isCoreFamily_radialShrink hS
  have e1 : hν'.coreMap hΓs 0 = hν'.halfPuncture := ContinuousMap.ext fun q => Subtype.ext (by
    simp [coreMap, halfPuncture_apply, halfTubeMap, Circle.exp_arg])
  have e2 : hν'.coreMap hΓs 1 = hν.coreMap hΓ₃ 1 := ContinuousMap.ext fun q => Subtype.ext (by
    simp only [coreMap, ContinuousMap.coe_mk, h31, hAG', Real.smoothTransition.one, mul_one])
  have e3 : hν.coreMap hΓ₃ 0 = hν.coreMap hΓ₄ 0 := ContinuousMap.ext fun q => Subtype.ext (by
    simp only [coreMap, ContinuousMap.coe_mk, h40])
  have e4 : hν.coreMap hΓ₄ 1 = hν.halfPuncture.comp (twistPuncture k) :=
    ContinuousMap.ext fun q => Subtype.ext (by
      rw [ContinuousMap.comp_apply, halfPuncture_apply]
      simp only [coreMap, ContinuousMap.coe_mk, h41, if_pos, halfTubeMap, Circle.exp_arg,
        twistPuncture]
      congr 3
      rw [Circle.zpowMap, ContinuousMap.coe_mk, Circle.coe_zpow]
      conv_rhs => rw [← Circle.exp_arg q.1.1, Circle.coe_exp, ← Complex.exp_int_mul]
      ring_nf)
  have hmap : integralH1.map hν'.halfPuncture =
      integralH1.map (hν.halfPuncture.comp (twistPuncture k)) := by
    rw [← e1, map_coreMap_eq, e2, ← map_coreMap_eq, e3, map_coreMap_eq, e4]
  have hcomp : ∀ (γ : C(Circle, PuncturedTube)),
      integralH1.map (hν'.halfPuncture.comp γ) integralH1.circleGenerator =
        integralH1.map ((hν.halfPuncture.comp (twistPuncture k)).comp γ)
          integralH1.circleGenerator := fun γ => by
    rw [integralH1.map_comp_apply, hmap, ← integralH1.map_comp_apply]
  obtain ⟨hm', hp'⟩ := hν'.map_halfPuncture
  obtain ⟨hm, hp⟩ := hν.map_halfPuncture_twist k
  -- the degree of the meridian is one, so there is no twist
  obtain ⟨δ, hδ, -⟩ := h.exists_degree (isOpenEmbedding_squeezedTube _ hν.1) hν.openTube_mem_iff
    hν.chainClass_parallel_eq_zero
  have hk : k = 0 := by
    have h1 := congrArg δ (hp'.symm.trans ((hcomp _).trans hp))
    rwa [map_zero, map_zsmul, hδ, smul_eq_mul, mul_one, eq_comm] at h1
  subst hk
  refine ⟨S, Γ₃, Γ₄, hS, hΓ₃, hΓ₄, h40, fun q => ?_, fun q => ?_,
    hm'.symm.trans ((hcomp _).trans hm)⟩
  · simp [h41]
  · rw [h31, hAG']

/-- **The change of zero-framed tubes.** -/
theorem exists_diffeomorph_tubeChange (h : IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (hν' : IsZeroFramedTube K o p ν') :
    ∃ (Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (ρ : ℝ), ρ ∈ Ioo (0 : ℝ) 1 ∧ o.Preserves o Ξ ∧
      (∀ u (z : ℂ), ‖z‖ ≤ ρ → Ξ (ν (u, z)) = ν' (u, z)) ∧
      (∀ x, Ξ x ∈ p ⁻¹' K.carrier ↔ x ∈ p ⁻¹' K.carrier) ∧
      (∀ x, (∀ q, halfTubeMap ν q ≠ x) → Ξ x = x) ∧
      integralH1.map (meridianCurve hν'.openTube_mem_iff) integralH1.circleGenerator =
        integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator := by
  obtain ⟨S, Γ₃, Γ₄, hS, hΓ₃, hΓ₄, h40, h41, h31, hmer⟩ := h.exists_coreFamilies hν hν'
  obtain ⟨Ξ₀, ho₀, hΞ₀, hs₀⟩ := hν.halfTube.exists_diffeomorph_of_isCoreFamily_supported
    (Γ := fun _ => _) fun _ => isCoreFamily_radialShrink hS
  obtain ⟨Ξ₃, ho₃, hΞ₃, hs₃⟩ := hν.halfTube.exists_diffeomorph_of_isCoreFamily_supported
    (Γ := fun _ => Γ₃) fun _ => hΓ₃
  obtain ⟨Ξ₄, ho₄, hΞ₄, hs₄⟩ := hν.halfTube.exists_diffeomorph_of_isCoreFamily_supported
    (Γ := fun _ => Γ₄) fun _ => hΓ₄
  set Ξ := Ξ₀.symm.trans (Ξ₄.symm.trans Ξ₃) with hΞ
  have hr : 1 < √(1 + (4 + S)) := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have hkey : ∀ u (z : ℂ), ‖z‖ ≤ (√(1 + (4 + S)))⁻¹ → Ξ (ν (u, z)) = ν' (u, z) := by
    intro u z hz
    obtain ⟨w, hw, rfl⟩ := exists_radialShrink_eq (by linarith) hz
    rw [← radialShrink_radialShrink (by norm_num) hS, ← Circle.exp_arg u]
    set t := Complex.arg (u : ℂ)
    have e0 := hΞ₀ 0 (t, w) hw
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, mul_one,
      radialShrink_zero_left] at e0
    have e4 := hΞ₄ 0 (t, w) hw
    rw [h40, h41] at e4
    have e3 := hΞ₃ 0 (t, w) hw
    change Ξ₃ (Ξ₄.symm (Ξ₀.symm (hν.halfTube 0 (t, radialShrink S w)))) = _
    rw [← e0, Ξ₀.symm_apply_apply, ← e4, Ξ₄.symm_apply_apply, e3]
    exact h31 (t, w)
  have hsupp : ∀ x, (∀ q, halfTubeMap ν q ≠ x) → Ξ x = x := by
    intro x hx
    change Ξ₃ (Ξ₄.symm (Ξ₀.symm x)) = x
    have h0 : Ξ₀.symm x = x := (congrArg Ξ₀.symm (hs₀ x fun _ => hx).symm).trans
      (Ξ₀.symm_apply_apply x)
    have h4 : Ξ₄.symm x = x := (congrArg Ξ₄.symm (hs₄ x fun _ => hx).symm).trans
      (Ξ₄.symm_apply_apply x)
    rw [h0, h4, hs₃ x fun _ => hx]
  refine ⟨Ξ, _, ⟨inv_pos.2 (zero_lt_one.trans hr), inv_lt_one_of_one_lt₀ hr⟩,
    (ho₀ o).diffeomorph_symm.diffeomorph_trans
      ((ho₄ o).diffeomorph_symm.diffeomorph_trans (ho₃ o)), hkey, fun x => ?_, hsupp, hmer⟩
  -- the core is fixed
  have hfix : ∀ y ∈ p ⁻¹' K.carrier, Ξ y = y := by
    intro y hy
    obtain ⟨s, hs⟩ := K.carrier_fin_one.le hy
    have hy' : y = ν (Circle.exp s, 0) := h.injOn_preimage_carrier hy
      (by rw [mem_preimage, hν.2.1]; exact K.carrier_fin_one ▸ mem_range_self _)
      (hs.symm.trans (hν.2.1 s).symm)
    rw [hy', hkey _ 0 (by rw [norm_zero]; exact inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact (h.injOn_preimage_carrier (by rw [← hy']; exact hy)
      (by rw [mem_preimage, hν'.2.1]; exact K.carrier_fin_one ▸ mem_range_self _)
      ((hν.2.1 s).trans (hν'.2.1 s).symm)).symm
  exact ⟨fun hx => Ξ.injective (hfix _ hx) ▸ hx, fun hx => (hfix x hx).symm ▸ hx⟩

end IsSmoothCyclicBranchedCover

end Knot

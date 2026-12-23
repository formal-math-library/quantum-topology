import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.Sanity

open Set Manifold Filter Topology SphereConfigurationSpace
open scoped ContDiff Manifold

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

namespace HT.Witnesses.AlgebraicTopology.ConfigurationSpace.FultonMacPherson

/-- `C̄₂(S¹, ∞)` is nonempty: it contains the configuration `(0, 1)` of `S¹ − ∞ ≅ ℝ`. -/
theorem nonempty_fultonMacPherson_one_two : Nonempty (FultonMacPherson 1 2) :=
  ⟨ofConf (pairConf (EuclideanSpace.single 0 1) (by simp))⟩

/-- The centre `Σ₀ = {(∞, ∞)}` of the first blow-up, as the map from the point `𝔼 0`. -/
def pole (d : ℕ) : 𝔼 0 → 𝕊 d × 𝕊 d :=
  fun _ => (EuclideanSpace.northPole d, EuclideanSpace.northPole d)

theorem range_mfderiv_pole (d : ℕ) (p : 𝔼 0) :
    LinearMap.range (mfderiv 𝓘(ℝ, 𝔼 0) ((𝓡 d).prod (𝓡 d)) (pole d) p :
      TangentSpace 𝓘(ℝ, 𝔼 0) p →ₗ[ℝ] TangentSpace ((𝓡 d).prod (𝓡 d)) (pole d p)) = ⊥ := by
  rw [show pole d = fun _ => (EuclideanSpace.northPole d, EuclideanSpace.northPole d) from rfl,
    mfderiv_const]
  simp

/-- The exceptional fibre of `Bℓ(S^d × S^d, Σ₀)` (the target of `first.sphereEquiv`) is the
sphere of rays of `ℝ^d × ℝ^d`, i.e. `S^{2d-1}`. -/
def normalRayEquiv (d : ℕ) (p : 𝔼 0) :
    Module.Ray ℝ (TangentSpace ((𝓡 d).prod (𝓡 d)) (pole d p) ⧸
      LinearMap.range (mfderiv 𝓘(ℝ, 𝔼 0) ((𝓡 d).prod (𝓡 d)) (pole d) p :
        TangentSpace 𝓘(ℝ, 𝔼 0) p →ₗ[ℝ] TangentSpace ((𝓡 d).prod (𝓡 d)) (pole d p))) ≃
      Module.Ray ℝ (𝔼 d × 𝔼 d) :=
  Module.Ray.map (Submodule.quotEquivOfEqBot _ (range_mfderiv_pole d p))

/-- The half-line `[0, ∞)`, as the model half-space `{x ∈ 𝔼 1 | 0 ≤ x₀}`. -/
abbrev HL : Type := EuclideanHalfSpace 1

def hl (t : ℝ) (ht : 0 ≤ t) : HL := ⟨WithLp.toLp 2 fun _ => t, ht⟩

theorem HL.ext' {x y : HL} (h : x.1 0 = y.1 0) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  exact h

@[simp] theorem hl_apply (t : ℝ) (ht : 0 ≤ t) : (hl t ht).1 0 = t := rfl

/-- The origin of the half-line. -/
def o : HL := hl 0 le_rfl

def lineBlowDown : HL ⊕ HL → ℝ := Sum.elim (fun x => x.1 0) (fun x => -x.1 0)

theorem contMDiff_coord : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun x : HL => x.1 0) :=
  ((EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ).contMDiff).comp (𝓡∂ 1).contMDiff

theorem contMDiff_lineBlowDown : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ lineBlowDown :=
  ContMDiff.sumElim contMDiff_coord contMDiff_coord.neg

def lineCentre : 𝔼 0 → ℝ := fun _ => 0

theorem range_lineCentre : range lineCentre = {0} := range_const

theorem lineBlowDown_eq_zero (b : HL ⊕ HL) :
    lineBlowDown b = 0 ↔ b = .inl o ∨ b = .inr o := by
  rcases b with x | x
  · simp only [lineBlowDown, Sum.elim_inl, Sum.inl.injEq, reduceCtorEq, or_false]
    exact ⟨fun h => HL.ext' h, fun h => h ▸ rfl⟩
  · simp only [lineBlowDown, Sum.elim_inr, neg_eq_zero, reduceCtorEq, Sum.inr.injEq, false_or]
    exact ⟨fun h => HL.ext' h, fun h => h ▸ rfl⟩

theorem bijOn_lineBlowDown :
    BijOn lineBlowDown (lineBlowDown ⁻¹' (range lineCentre)ᶜ) (range lineCentre)ᶜ := by
  rw [range_lineCentre]
  refine ⟨fun b hb => hb, ?_, ?_⟩
  · rintro (x | x) hx (y | y) hy h <;>
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, lineBlowDown, Sum.elim_inl,
        Sum.elim_inr] at hx hy h
    · exact congrArg _ (HL.ext' h)
    · exact absurd (show x.1 0 = 0 by linarith [x.2, y.2]) hx
    · exact absurd (show x.1 0 = 0 by linarith [x.2, y.2]) (fun h' => hx (by rw [h', neg_zero]))
    · exact congrArg _ (HL.ext' (neg_injective h))
  · intro t ht
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
    · refine ⟨.inr (hl (-t) (by linarith)), ?_, ?_⟩
      · simp only [mem_preimage, lineBlowDown, Sum.elim_inr, hl_apply, neg_neg]
        exact ht
      · simp [lineBlowDown]
    · refine ⟨.inl (hl t h.le), ?_, ?_⟩
      · exact ht
      · simp [lineBlowDown]

/-- The smooth section `t ↦ max t 0` of the half-line. -/
def hlMax (t : ℝ) : HL := hl (max t 0) (le_max_right _ _)

theorem contMDiffOn_hlMax : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ hlMax (Ioi 0) := by
  have hc : Continuous hlMax := by
    unfold hlMax hl
    fun_prop
  rw [contMDiffOn_iff_target]
  refine ⟨hc.continuousOn, fun y => ?_⟩
  rw [extChartAt_self_eq, contMDiffOn_iff_contDiffOn]
  have : ContDiff ℝ ∞ (fun t : ℝ => t • (WithLp.toLp 2 fun _ => (1 : ℝ) : 𝔼 1)) :=
    contDiff_id.smul contDiff_const
  refine this.contDiffOn.congr fun t ht => ?_
  ext i
  simp [hlMax, hl, max_eq_left (le_of_lt (mem_Ioi.1 ht.1))]

/-- The blow-down restricted to the open positive half-line `inl (0, ∞)`: a diffeomorphism onto
`(0, ∞)`. -/
def posDiffeo : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) (HL ⊕ HL) ℝ ∞ where
  toFun := lineBlowDown
  invFun := fun t => .inl (hlMax t)
  source := Sum.inl '' {x : HL | 0 < x.1 0}
  target := Ioi 0
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  map_target' := fun t ht =>
    ⟨hlMax t, by simpa [hlMax, max_eq_left (le_of_lt (mem_Ioi.1 ht))] using ht, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg _ (HL.ext' (by simp [hlMax, lineBlowDown, max_eq_left x.2]))
  right_inv' := fun t ht => by
    simp [hlMax, lineBlowDown, max_eq_left (le_of_lt (mem_Ioi.1 ht))]
  open_source := isOpenMap_inl _ (isOpen_lt continuous_const contMDiff_coord.continuous)
  open_target := isOpen_Ioi
  contMDiffOn_toFun := contMDiff_lineBlowDown.contMDiffOn
  contMDiffOn_invFun := ContMDiff.inl.comp_contMDiffOn contMDiffOn_hlMax

/-- The blow-down restricted to the open negative half-line `inr (0, ∞)`: a diffeomorphism onto
`(-∞, 0)`. -/
def negDiffeo : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) (HL ⊕ HL) ℝ ∞ where
  toFun := lineBlowDown
  invFun := fun t => .inr (hlMax (-t))
  source := Sum.inr '' {x : HL | 0 < x.1 0}
  target := Iio 0
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [lineBlowDown] using hx
  map_target' := fun t ht => ⟨hlMax (-t), by
    simpa [hlMax, max_eq_left (le_of_lt (neg_pos.2 (mem_Iio.1 ht)))] using ht, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg _ (HL.ext' (by simp [hlMax, lineBlowDown, max_eq_left x.2]))
  right_inv' := fun t ht => by
    simp [hlMax, lineBlowDown, max_eq_left (le_of_lt (neg_pos.2 (mem_Iio.1 ht)))]
  open_source := isOpenMap_inr _ (isOpen_lt continuous_const contMDiff_coord.continuous)
  open_target := isOpen_Iio
  contMDiffOn_toFun := contMDiff_lineBlowDown.contMDiffOn
  contMDiffOn_invFun := ContMDiff.inr.comp_contMDiffOn
    (contMDiffOn_hlMax.comp (contMDiff_id (I := 𝓘(ℝ, ℝ))).neg.contMDiffOn
      fun t ht => neg_pos.2 (mem_Iio.1 ht))

theorem isLocalDiffeomorphAt_lineBlowDown (b : HL ⊕ HL) (hb : lineBlowDown b ∉ range lineCentre) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ lineBlowDown b := by
  rw [range_lineCentre, mem_singleton_iff] at hb
  rcases b with x | x
  · have hx : 0 < x.1 0 := lt_of_le_of_ne x.2 (Ne.symm hb)
    exact ⟨posDiffeo, ⟨x, hx, rfl⟩, fun _ _ => rfl⟩
  · have hx : 0 < x.1 0 := lt_of_le_of_ne x.2 (fun h => hb (by simp [lineBlowDown, ← h]))
    exact ⟨negDiffeo, ⟨x, hx, rfl⟩, fun _ _ => rfl⟩

theorem o_mem_boundary : o ∈ (𝓡∂ 1).boundary HL := by
  show (𝓡∂ 1).IsBoundaryPoint o
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) = (hl 0 le_rfl).1 0
  rfl

theorem subset_boundary_lineBlowDown :
    lineBlowDown ⁻¹' range lineCentre ⊆ (𝓡∂ 1).boundary (HL ⊕ HL) := by
  intro b hb
  rw [range_lineCentre, mem_preimage, mem_singleton_iff, lineBlowDown_eq_zero] at hb
  rw [ModelWithCorners.boundary_disjointUnion]
  rcases hb with rfl | rfl
  · exact Or.inl ⟨o, o_mem_boundary, rfl⟩
  · exact Or.inr ⟨o, o_mem_boundary, rfl⟩

/-- The image `dι(T_p 𝔼⁰)` of the tangent space of the centre. -/
abbrev lineNormal (p : 𝔼 0) : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ) (lineCentre p)) :=
  LinearMap.range (mfderiv 𝓘(ℝ, 𝔼 0) 𝓘(ℝ, ℝ) lineCentre p :
    TangentSpace 𝓘(ℝ, 𝔼 0) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) (lineCentre p))

theorem lineNormal_eq_bot (p : 𝔼 0) : lineNormal p = ⊥ := by
  rw [lineNormal, show lineCentre = fun _ => (0 : ℝ) from rfl, mfderiv_const]
  simp

/-- The normal space `T₀ℝ ⧸ dι(T𝔼⁰) ≅ ℝ`. -/
def lineQuot (p : 𝔼 0) : (TangentSpace 𝓘(ℝ, ℝ) (lineCentre p) ⧸ lineNormal p) ≃ₗ[ℝ] ℝ :=
  Submodule.quotEquivOfEqBot _ (lineNormal_eq_bot p)

/-- The positive ray of `ℝ`. -/
def ray1 : Module.Ray ℝ ℝ := rayOfNeZero ℝ 1 one_ne_zero

theorem ray_real (r : Module.Ray ℝ ℝ) : r = ray1 ∨ r = -ray1 := by
  induction r using Module.Ray.ind with | h v hv =>
  rcases lt_or_gt_of_ne hv with h | h
  · right
    rw [ray1, neg_rayOfNeZero, ray_eq_iff]
    have := SameRay.sameRay_pos_smul_left (R := ℝ) (-1 : ℝ) (neg_pos.2 h)
    simpa using this
  · left
    rw [ray1, ray_eq_iff]
    have := SameRay.sameRay_pos_smul_left (R := ℝ) (1 : ℝ) h
    simpa using this

theorem ray1_ne_neg : ray1 ≠ -ray1 := Module.Ray.ne_neg_self _

theorem inl_o_mem : (.inl o : HL ⊕ HL) ∈ lineBlowDown ⁻¹' range lineCentre :=
  ⟨0, by simp [lineCentre, lineBlowDown, o]⟩

theorem inr_o_mem : (.inr o : HL ⊕ HL) ∈ lineBlowDown ⁻¹' range lineCentre :=
  ⟨0, by simp [lineCentre, lineBlowDown, o]⟩

open scoped Classical in
/-- The exceptional fibre `{inl 0, inr 0}` is the normal sphere `S⁰` of rays of `ℝ`. -/
def lineSphereEquiv : ↥(lineBlowDown ⁻¹' range lineCentre) ≃
    Σ p : 𝔼 0, Module.Ray ℝ (TangentSpace 𝓘(ℝ, ℝ) (lineCentre p) ⧸ lineNormal p) where
  toFun b := ⟨0, (Module.Ray.map (lineQuot 0)).symm (if b.1.isLeft then ray1 else -ray1)⟩
  invFun s := if Module.Ray.map (lineQuot s.1) s.2 = ray1 then ⟨.inl o, inl_o_mem⟩
    else ⟨.inr o, inr_o_mem⟩
  left_inv b := by
    obtain ⟨b, hb⟩ := b
    have hb' := hb
    rw [range_lineCentre, mem_preimage, mem_singleton_iff, lineBlowDown_eq_zero] at hb'
    have key : ∀ r, Module.Ray.map (lineQuot 0) (Module.Ray.map (lineQuot 0).symm r) = r :=
      fun r => by rw [← Module.Ray.map_symm]; exact Equiv.apply_symm_apply _ r
    rcases hb' with rfl | rfl
    · simp [key]
    · simp [key, ray1_ne_neg.symm]
  right_inv s := by
    obtain ⟨p, r⟩ := s
    obtain rfl : p = 0 := Subsingleton.elim _ _
    rcases ray_real (Module.Ray.map (lineQuot 0) r) with h | h
    · simp only [h, if_true, Sum.isLeft_inl]
      rw [← h, Equiv.symm_apply_apply]
    · simp only [h, ray1_ne_neg.symm, if_false, Sum.isLeft_inr, Bool.false_eq_true]
      rw [← h, Equiv.symm_apply_apply]

theorem hasMFDerivAt_coord (x : HL) : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun x : HL => x.1 0) x
    (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) := by
  have := (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ).hasMFDerivAt.comp x
    ((𝓡∂ 1).hasMFDerivAt (x := x))
  exact this.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)

theorem mfderiv_lineBlowDown_inl (x : HL) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inl x) =
      (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) := by
  have h1 := (hasMFDerivAt_coord x).mfderiv
  have h2 := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ, ℝ)) x
    (contMDiff_lineBlowDown.mdifferentiableAt (by simp))
    ((ContMDiff.inl (M' := HL) (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_sumInl (p := Sum.inl x)] at h2
  exact ContinuousLinearMap.ext fun v => (congrArg (· v) h2).symm.trans (congrArg (· v) h1)

theorem mfderiv_lineBlowDown_inr (x : HL) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inr x) =
      -(EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) := by
  have h1 := (hasMFDerivAt_coord x).neg.mfderiv
  have h2 := mfderiv_comp (I := 𝓡∂ 1) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ, ℝ)) x
    (contMDiff_lineBlowDown.mdifferentiableAt (by simp))
    ((ContMDiff.inr (M := HL) (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_sumInr] at h2
  exact ContinuousLinearMap.ext fun v => (congrArg (· v) h2).symm.trans (congrArg (· v) h1)

theorem extChartAt_o_inl : extChartAt (𝓡∂ 1) (.inl o : HL ⊕ HL) (.inl o) = 0 := by
  rw [extChartAt_inl_apply, extChartAt_self_apply]
  ext i
  fin_cases i
  rfl

theorem extChartAt_o_inr : extChartAt (𝓡∂ 1) (.inr o : HL ⊕ HL) (.inr o) = 0 := by
  rw [extChartAt_inr_apply, extChartAt_self_apply]
  ext i
  fin_cases i
  rfl

theorem nonneg_of_inward {v : 𝔼 1}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : 𝔼 1) + t • v ∈ range (𝓡∂ 1)) : 0 ≤ v 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace] at h
  obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
  simp only [zero_add, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ht
  exact (mul_nonneg_iff_of_pos_left (mem_Ioi.1 ht0)).1 ht

/-- The unit inward vector `e₀` of the half-line. -/
def e0 : 𝔼 1 := WithLp.toLp 2 fun _ => 1

theorem inward_e0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : 𝔼 1) + t • e0 ∈ range (𝓡∂ 1) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [e0, le_of_lt (mem_Ioi.1 ht)]

/-- Rays in the normal space, read off through `lineQuot`. -/
theorem sameRay_someVector (x : TangentSpace 𝓘(ℝ, ℝ) (lineCentre 0) ⧸ lineNormal 0) {c : ℝ}
    (hc : c ≠ 0) (h : SameRay ℝ (lineQuot 0 x) c) :
    SameRay ℝ x ((Module.Ray.map (lineQuot 0)).symm (rayOfNeZero ℝ c hc)).someVector := by
  set w := (lineQuot 0).symm c
  have hw : w ≠ 0 := by simpa [w] using hc
  have hr : (Module.Ray.map (lineQuot 0)).symm (rayOfNeZero ℝ c hc) = rayOfNeZero ℝ w hw := by
    rw [Module.Ray.map_symm, Module.Ray.map_apply]
  have h1 : SameRay ℝ x w := by
    rw [← SameRay.sameRay_map_iff (lineQuot 0)]
    simpa [w] using h
  rw [hr]
  have h2 : SameRay ℝ w (rayOfNeZero ℝ w hw).someVector :=
    ((ray_eq_iff _ _).1 (Module.Ray.someVector_ray (rayOfNeZero ℝ w hw))).symm
  exact h1.trans h2 fun h0 => absurd h0 hw

theorem lineQuot_mkQ (y : TangentSpace 𝓘(ℝ, ℝ) (lineCentre 0)) :
    (lineQuot 0 ((lineNormal 0).mkQ y) : ℝ) = y :=
  rfl

theorem mfderiv_inl_apply (x : HL) (v : 𝔼 1) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inl x) v : ℝ) = v 0 :=
  congrArg (fun L : 𝔼 1 →L[ℝ] ℝ => L v) (mfderiv_lineBlowDown_inl x)

theorem mfderiv_inr_apply (x : HL) (v : 𝔼 1) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inr x) v : ℝ) = -v 0 :=
  congrArg (fun L : 𝔼 1 →L[ℝ] ℝ => L v) (mfderiv_lineBlowDown_inr x)

theorem inward_inl (v : 𝔼 1) (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt (𝓡∂ 1) (Sum.inl o : HL ⊕ HL) (Sum.inl o) + t • v ∈ range (𝓡∂ 1)) :
    SameRay ℝ ((lineNormal 0).mkQ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inl o) v))
      ((Module.Ray.map (lineQuot 0)).symm ray1).someVector := by
  rw [extChartAt_o_inl] at hv
  refine sameRay_someVector _ one_ne_zero ?_
  refine (congrArg (fun z : ℝ => SameRay ℝ z (1 : ℝ))
    ((lineQuot_mkQ _).trans (mfderiv_inl_apply o v))).mpr ?_
  simpa using SameRay.sameRay_nonneg_smul_left (R := ℝ) (1 : ℝ) (nonneg_of_inward hv)

theorem inward_inr (v : 𝔼 1) (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt (𝓡∂ 1) (Sum.inr o : HL ⊕ HL) (Sum.inr o) + t • v ∈ range (𝓡∂ 1)) :
    SameRay ℝ ((lineNormal 0).mkQ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inr o) v))
      ((Module.Ray.map (lineQuot 0)).symm (-ray1)).someVector := by
  rw [extChartAt_o_inr] at hv
  rw [ray1, neg_rayOfNeZero]
  refine sameRay_someVector _ (neg_ne_zero.2 one_ne_zero) ?_
  refine (congrArg (fun z : ℝ => SameRay ℝ z (-1 : ℝ))
    ((lineQuot_mkQ _).trans (mfderiv_inr_apply o v))).mpr ?_
  simpa using SameRay.sameRay_nonneg_smul_left (R := ℝ) (-1 : ℝ) (nonneg_of_inward hv)

theorem inward_e0_inl : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    extChartAt (𝓡∂ 1) (Sum.inl o : HL ⊕ HL) (Sum.inl o) + t • e0 ∈ range (𝓡∂ 1) := by
  rw [extChartAt_o_inl]
  exact inward_e0

theorem inward_e0_inr : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    extChartAt (𝓡∂ 1) (Sum.inr o : HL ⊕ HL) (Sum.inr o) + t • e0 ∈ range (𝓡∂ 1) := by
  rw [extChartAt_o_inr]
  exact inward_e0

theorem mkQ_e0_inl :
    (lineNormal 0).mkQ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inl o) e0) ≠ 0 := by
  intro h0
  have := ((lineQuot_mkQ _).trans (mfderiv_inl_apply o e0)).symm.trans
    ((congrArg (lineQuot 0) h0).trans (map_zero _))
  simp [e0] at this

theorem mkQ_e0_inr :
    (lineNormal 0).mkQ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) lineBlowDown (.inr o) e0) ≠ 0 := by
  intro h0
  have := ((lineQuot_mkQ _).trans (mfderiv_inr_apply o e0)).symm.trans
    ((congrArg (lineQuot 0) h0).trans (map_zero _))
  simp [e0] at this

theorem euclideanZero_eq (p q : 𝔼 0) : p = q := by
  ext i
  exact i.elim0

theorem lineCentre_eq (p : 𝔼 0) : lineCentre p = 0 := by
  have h := mem_range_self (f := lineCentre) p
  rw [range_lineCentre] at h
  exact h

/-- The inclusion of the origin in the line is a smooth embedding. -/
theorem isSmoothEmbedding_lineCentre :
    IsSmoothEmbedding 𝓘(ℝ, 𝔼 0) 𝓘(ℝ, ℝ) ∞ lineCentre := by
  have hc : Continuous lineCentre :=
    (continuous_const : Continuous fun _ : 𝔼 0 => (0 : ℝ)).congr fun p => (lineCentre_eq p).symm
  let L : (𝔼 0 × ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.snd ℝ (𝔼 0) ℝ) (ContinuousLinearMap.inr ℝ (𝔼 0) ℝ)
    (fun _ => Prod.ext (euclideanZero_eq _ _) rfl) (fun _ => rfl)
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun p => ?_⟩, ?_⟩
  · exact IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt L
      (chartAt (𝔼 0) p) (chartAt ℝ (lineCentre p)) (mem_chart_source _ p) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas _)
      (fun x _ => lineCentre_eq (((chartAt (𝔼 0) p).extend 𝓘(ℝ, 𝔼 0)).symm x))
  · have hl : Function.LeftInverse (fun _ : ℝ => (0 : 𝔼 0)) lineCentre :=
      fun _ => euclideanZero_eq _ _
    exact hl.isEmbedding continuous_const hc

/-- The exceptional fibre of the blow-up of the line is discrete. -/
theorem discreteTopology_lineExceptional :
    DiscreteTopology ↑(lineBlowDown ⁻¹' range lineCentre) := by
  have hfin : (lineBlowDown ⁻¹' range lineCentre).Finite := by
    refine (toFinite {Sum.inl o, Sum.inr o}).subset fun b hb => ?_
    rw [range_lineCentre, mem_preimage, mem_singleton_iff, lineBlowDown_eq_zero] at hb
    exact hb
  haveI : T2Space HL := inferInstanceAs (T2Space {x : 𝔼 1 // 0 ≤ x 0})
  haveI := hfin.to_subtype
  infer_instance

theorem sphereZero_sq (s : 𝕊 0) : s.1 0 ^ 2 = 1 := by
  have h : ‖s.1‖ ^ 2 = s.1 0 ^ 2 := (EuclideanSpace.real_norm_sq_eq s.1).trans
    (Fin.sum_univ_one fun i : Fin 1 => s.1 i ^ 2)
  rw [mem_sphere_zero_iff_norm.1 s.2, one_pow] at h
  exact h.symm

theorem sphereZero_ext {s t : 𝕊 0} (h : 0 < s.1 0 * t.1 0) : s = t := by
  have hs := sphereZero_sq s
  have ht := sphereZero_sq t
  have h1 : (s.1 0 * t.1 0 - 1) * (s.1 0 * t.1 0 + 1) = 0 := by
    linear_combination t.1 0 ^ 2 * hs + ht
  have h2 : s.1 0 = t.1 0 := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · linear_combination (-s.1 0) * ht + t.1 0 * h3
    · linarith
  apply Subtype.ext
  ext i
  have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  subst hi
  exact h2

/-- The point `a = ±1` of `S⁰`. -/
def sphereZeroPoint (a : ℝ) (ha : a ^ 2 = 1) : 𝕊 0 :=
  ⟨WithLp.toLp 2 fun _ => a, by
    have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 fun _ => a : 𝔼 1)
    rw [Fin.sum_univ_one] at h
    exact mem_sphere_zero_iff_norm.2
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h.trans ha))⟩

/-- The tubular coordinate of the line about the origin. -/
def linePolarMap : 𝔼 0 × 𝔼 (0 + 1) → ℝ := fun q => q.2 0

theorem isLocalDiffeomorphAt_linePolarMap (q : 𝔼 0 × 𝔼 (0 + 1)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, 𝔼 0).prod (𝓡 (0 + 1))) 𝓘(ℝ, ℝ) ∞ linePolarMap q := by
  let L : ℝ →L[ℝ] 𝔼 (0 + 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 fun _ => (1 : ℝ) : 𝔼 (0 + 1))
  have hL : ∀ t : ℝ, (L t) 0 = t := fun t => mul_one t
  have h1 : ContMDiff (𝓘(ℝ, 𝔼 0).prod (𝓡 (0 + 1))) 𝓘(ℝ, ℝ) ∞ linePolarMap :=
    ((EuclideanSpace.proj (0 : Fin (0 + 1)) : 𝔼 (0 + 1) →L[ℝ] ℝ).contMDiff).comp contMDiff_snd
  have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, 𝔼 0).prod (𝓡 (0 + 1))) ∞
      (fun t : ℝ => ((0 : 𝔼 0), L t)) := contMDiff_const.prodMk L.contMDiff
  exact ⟨{  toFun := linePolarMap
            invFun := fun t => (0, L t)
            source := univ
            target := univ
            map_source' := fun _ _ => mem_univ _
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun x _ => Prod.ext (euclideanZero_eq _ _) (by
              ext i
              have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
              subst hi
              exact hL (x.2 0))
            right_inv' := fun t _ => hL t
            open_source := isOpen_univ
            open_target := isOpen_univ
            contMDiffOn_toFun := h1.contMDiffOn
            contMDiffOn_invFun := h2.contMDiffOn }, mem_univ _, fun _ _ => rfl⟩

/-- Polar coordinates on the blow-up of the line: the radius and the sign. -/
def linePolarCoord : HL ⊕ HL → 𝔼 0 × (HL × 𝕊 0) :=
  Sum.elim (fun x => (0, (x, sphereZeroPoint 1 (by norm_num))))
    (fun x => (0, (x, sphereZeroPoint (-1) (by norm_num))))

theorem contMDiff_linePolarCoord :
    ContMDiff (𝓡∂ 1) (𝓘(ℝ, 𝔼 0).prod ((𝓡∂ 1).prod (𝓡 0))) ∞ linePolarCoord :=
  ContMDiff.sumElim (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const))
    (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const))

theorem isLocalDiffeomorphAt_linePolarCoord_aux (j : HL → HL ⊕ HL)
    (hj : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j) (hopen : IsOpen (range j)) (u : 𝕊 0)
    (hu : ∀ x, linePolarCoord (j x) = (0, (x, u))) (x : HL) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓘(ℝ, 𝔼 0).prod ((𝓡∂ 1).prod (𝓡 0))) ∞
      linePolarCoord (j x) := by
  have hmap : ∀ y, 0 < (linePolarCoord (j y)).2.2.1 0 * u.1 0 := fun y => by
    rw [hu]
    change 0 < u.1 0 * u.1 0
    nlinarith [sphereZero_sq u]
  have hcont : Continuous fun z : 𝔼 0 × (HL × 𝕊 0) => z.2.2.1 0 :=
    (EuclideanSpace.proj (0 : Fin (0 + 1)) : 𝔼 (0 + 1) →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hinv : ContMDiff (𝓘(ℝ, 𝔼 0).prod ((𝓡∂ 1).prod (𝓡 0))) (𝓡∂ 1) ∞
      (fun z : 𝔼 0 × (HL × 𝕊 0) => j z.2.1) :=
    hj.comp (contMDiff_fst.comp contMDiff_snd)
  exact ⟨{  toFun := linePolarCoord
            invFun := fun z => j z.2.1
            source := range j
            target := {z | 0 < z.2.2.1 0 * u.1 0}
            map_source' := by
              rintro _ ⟨y, rfl⟩
              exact hmap y
            map_target' := fun z _ => mem_range_self z.2.1
            left_inv' := by
              rintro _ ⟨y, rfl⟩
              exact congrArg (fun z : 𝔼 0 × (HL × 𝕊 0) => j z.2.1) (hu y)
            right_inv' := fun z hz => (hu z.2.1).trans
              (Prod.ext (euclideanZero_eq _ _) (Prod.ext rfl (sphereZero_ext hz).symm))
            open_source := hopen
            open_target := isOpen_lt continuous_const (hcont.mul continuous_const)
            contMDiffOn_toFun := contMDiff_linePolarCoord.contMDiffOn
            contMDiffOn_invFun := hinv.contMDiffOn }, mem_range_self x, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_linePolarCoord (b : HL ⊕ HL) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓘(ℝ, 𝔼 0).prod ((𝓡∂ 1).prod (𝓡 0))) ∞ linePolarCoord b := by
  rcases b with x | x
  · exact isLocalDiffeomorphAt_linePolarCoord_aux Sum.inl ContMDiff.inl isOpen_range_inl _
      (fun _ => rfl) x
  · exact isLocalDiffeomorphAt_linePolarCoord_aux Sum.inr ContMDiff.inr isOpen_range_inr _
      (fun _ => rfl) x

theorem linePolarCoord_radius {b : HL ⊕ HL} (hb : b = .inl o ∨ b = .inr o) :
    (linePolarCoord b).2.1 = 0 := by
  rcases hb with rfl | rfl
  · exact HL.ext' rfl
  · exact HL.ext' rfl

theorem lineBlowDown_eq_polar (c : HL ⊕ HL) : lineBlowDown c =
    linePolarMap ((linePolarCoord c).1,
      (linePolarCoord c).2.1.1 0 • (linePolarCoord c).2.2.1) := by
  rcases c with x | x
  · exact (mul_one (x.1 0)).symm
  · exact (mul_neg_one (x.1 0)).symm

theorem eq_zero_of_equiv_real {M : Type*} [AddCommMonoid M] [Module ℝ M] (e : M ≃ₗ[ℝ] ℝ)
    {x : M} (h : e x = 0) : x = 0 :=
  e.injective (h.trans (map_zero e).symm)

/-- Two nonzero vectors of a line whose coordinates have the same sign span the same ray. -/
theorem ray_eq_of_mul_pos {M : Type*} [AddCommMonoid M] [Module ℝ M] (e : M ≃ₗ[ℝ] ℝ)
    {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) (h : 0 < e x * e y) :
    rayOfNeZero ℝ x hx = rayOfNeZero ℝ y hy := by
  have hy' : e y ≠ 0 := fun h0 => hy (eq_zero_of_equiv_real e h0)
  refine (ray_eq_iff hx hy).2
    (Or.inr (Or.inr ⟨e y * e y, e x * e y, mul_self_pos.2 hy', h, e.injective ?_⟩))
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The total space of the normal bundle of the origin in the line. -/
abbrev LineNormalSpace : Type :=
  quotientNormalBundle.Space 𝓘(ℝ, ℝ) lineCentre
    (quotientNormalBundle 𝓘(ℝ, 𝔼 0) 𝓘(ℝ, ℝ) lineCentre).fst

/-- The coordinate of a normal vector of the origin in the line. -/
def lineNormalCoord (v : LineNormalSpace) : ℝ := lineQuot v.1 v.2

open Bundle in
theorem continuous_lineNormalCoord : Continuous lineNormalCoord := by
  refine continuous_coinduced_dom.2 ?_
  have h0 := (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).comp
    (tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ))).continuous
  have h1 : Continuous (fun z => z.2 : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) := h0
  have h2 := h1.comp (Pullback.continuous_lift (F := ℝ)
    (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)) (f := lineCentre))
  exact h2

/-- A function of nonzero normal vectors which depends only on the sign is continuous. -/
theorem continuous_of_lineNormalCoord {Z : Type} [TopologicalSpace Z] {p : LineNormalSpace → Prop}
    (g : Subtype p → Z) (hp : ∀ v, p v → lineNormalCoord v ≠ 0)
    (hg : ∀ v w : Subtype p, 0 < lineNormalCoord v.1 * lineNormalCoord w.1 → g v = g w) :
    Continuous g := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have hc : Continuous fun w : Subtype p => lineNormalCoord w.1 * lineNormalCoord v.1 :=
    (continuous_lineNormalCoord.comp continuous_subtype_val).mul continuous_const
  have ho : IsOpen {w : Subtype p | 0 < lineNormalCoord w.1 * lineNormalCoord v.1} :=
    isOpen_lt continuous_const hc
  have hv : 0 < lineNormalCoord v.1 * lineNormalCoord v.1 := mul_self_pos.2 (hp v.1 v.2)
  have hn : ∀ᶠ w in 𝓝 v, 0 < lineNormalCoord w.1 * lineNormalCoord v.1 := ho.mem_nhds hv
  have he : (fun _ : Subtype p => g v) =ᶠ[𝓝 v] g := hn.mono fun w hw => (hg w v hw).symm
  exact continuousAt_const.congr he

/-- The normal sphere bundle of the origin in the line is discrete: every function on it is
continuous. -/
theorem continuous_lineSphereBundle {Z : Type} [TopologicalSpace Z]
    (g : ComplementaryLemmas.NormalSphereBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 0) lineCentre → Z) :
    Continuous g := by
  refine continuous_coinduced_dom.2 ?_
  refine continuous_of_lineNormalCoord _ ?_ ?_
  · intro v hv h0
    exact hv (eq_zero_of_equiv_real (lineQuot v.1) h0)
  · rintro ⟨⟨a, x⟩, hx⟩ ⟨⟨b, y⟩, hy⟩ h
    obtain rfl : a = b := euclideanZero_eq a b
    have hr := ray_eq_of_mul_pos (lineQuot a) (x := x) (y := y) hx hy h
    have hs := congrArg (fun r => g (Sigma.mk a r)) hr
    exact hs

/-- The exceptional fibre of the blow-up of the line is homeomorphic to the normal sphere bundle
of the origin. -/
def lineSphereHomeomorph : ↑(lineBlowDown ⁻¹' range lineCentre) ≃ₜ
    ComplementaryLemmas.NormalSphereBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 0) lineCentre where
  toEquiv := lineSphereEquiv
  continuous_toFun := by
    haveI := discreteTopology_lineExceptional
    exact continuous_of_discreteTopology
  continuous_invFun := continuous_lineSphereBundle _

/-- The boundary of the blow-up of the line is exactly the exceptional fibre. -/
theorem boundary_lineBlowDown : (𝓡∂ 1).boundary (HL ⊕ HL) =
    lineBlowDown ⁻¹' (range lineCentre ∪ 𝓘(ℝ, ℝ).boundary ℝ) := by
  have hempty : 𝓘(ℝ, ℝ).boundary ℝ = ∅ := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
  rw [hempty, union_empty]
  refine Subset.antisymm ?_ subset_boundary_lineBlowDown
  rw [ModelWithCorners.boundary_disjointUnion, range_lineCentre]
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · have h : (𝓡∂ 1) y ∈ frontier (range (𝓡∂ 1)) := hy
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    have h0 : 0 = y.1 0 := h
    exact h0.symm
  · have h : (𝓡∂ 1) y ∈ frontier (range (𝓡∂ 1)) := hy
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    have h0 : 0 = y.1 0 := h
    change -y.1 0 = 0
    rw [← h0, neg_zero]

/-- `Bℓ(ℝ, {0}) = [0, ∞) ⊔ [0, ∞)`: the real blow-up of the line at the origin, the exceptional
fibre being the two endpoints, one for each ray of the normal line. -/
def lineRealBlowUp : RealBlowUp.{0} 𝓘(ℝ, ℝ) (𝓡∂ 1) 𝓘(ℝ, 𝔼 0) lineCentre where
  carrier := HL ⊕ HL
  blowDown := lineBlowDown
  contMDiff_blowDown := contMDiff_lineBlowDown
  bijOn_blowDown := bijOn_lineBlowDown
  isLocalDiffeomorphAt := isLocalDiffeomorphAt_lineBlowDown
  isSmoothEmbedding := isSmoothEmbedding_lineCentre
  boundary_eq := boundary_lineBlowDown
  sphereEquiv := lineSphereHomeomorph
  exists_polarCoordinates := by
    rintro ⟨b, hb⟩
    have hb' := hb
    rw [range_lineCentre, mem_preimage, mem_singleton_iff, lineBlowDown_eq_zero] at hb'
    exact ⟨0, linePolarMap, linePolarCoord, isLocalDiffeomorphAt_linePolarMap _,
      Filter.Eventually.of_forall fun y => (lineCentre_eq y).symm,
      isLocalDiffeomorphAt_linePolarCoord b, euclideanZero_eq _ _, linePolarCoord_radius hb',
      Filter.Eventually.of_forall lineBlowDown_eq_polar⟩
  blowDown_eq := by
    rintro ⟨b, hb⟩
    obtain ⟨p, hp⟩ := hb
    exact hp.symm
  mfderiv_inward := by
    rintro ⟨b, hb⟩
    have hb' := hb
    rw [range_lineCentre, mem_preimage, mem_singleton_iff, lineBlowDown_eq_zero] at hb'
    rcases hb' with rfl | rfl
    · exact ⟨fun v hv => inward_inl v hv, e0, inward_e0_inl, mkQ_e0_inl⟩
    · exact ⟨fun v hv => inward_inr v hv, e0, inward_e0_inr, mkQ_e0_inr⟩

/-- `stereoEquatorSymm` is a left inverse of `stereoEquator` on the open lower hemisphere. -/
theorem stereoEquatorSymm_stereoEquator {d : ℕ} (x : 𝕊 d)
    (hx : (x : 𝔼 (d + 1)) (Fin.last d) < 0) :
    EuclideanSpace.stereoEquatorSymm d (EuclideanSpace.stereoEquator d x) = x := by
  set a := (x : 𝔼 (d + 1)) (Fin.last d) with ha
  have h1a : 0 < 1 - a := by linarith
  have hx1 : ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 + a ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : 𝔼 (d + 1))
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_castSucc] at h
    linarith
  have hy : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 = (1 - a ^ 2) / (1 - a) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [EuclideanSpace.stereoEquator, PiLp.smul_apply, smul_eq_mul,
      mul_pow, ← Finset.mul_sum, ← ha]
    rw [show ∑ i : Fin d, (x : 𝔼 (d + 1)) (Fin.castSucc i) ^ 2 = 1 - a ^ 2 by linarith,
      inv_pow, div_eq_inv_mul]
  have hne : 1 - a ≠ 0 := h1a.ne'
  have hy' : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 = (1 + a) / (1 - a) := by
    rw [hy, show 1 - a ^ 2 = (1 + a) * (1 - a) by ring, pow_two, mul_div_mul_right _ _ hne]
  have hp : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1 = 2 / (1 - a) := by
    rw [hy', div_add_one hne]
    ring
  have hm : ‖EuclideanSpace.stereoEquator d x‖ ^ 2 - 1 = 2 * a / (1 - a) := by
    rw [hy', div_sub_one hne]
    ring
  have hs : 2 / (‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1) = 1 - a := by
    rw [hp, div_div_eq_mul_div, mul_div_assoc]
    ring
  have hl : (‖EuclideanSpace.stereoEquator d x‖ ^ 2 - 1) /
      (‖EuclideanSpace.stereoEquator d x‖ ^ 2 + 1) = a := by
    rw [hp, hm, div_div_div_cancel_right₀ hne, mul_div_assoc]
    ring
  apply Subtype.ext
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_last]
    exact hl
  | cast j =>
    simp only [EuclideanSpace.stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_castSucc]
    rw [hs]
    simp only [EuclideanSpace.stereoEquator, PiLp.smul_apply, smul_eq_mul, ← ha]
    field_simp

/-- The identity of `Diff(D^d, ∂)` acts trivially on `S^d`. -/
theorem sphereAct_one {d : ℕ} (x : 𝕊 d) : diffDiskBoundary.sphereAct 1 x = x := by
  unfold diffDiskBoundary.sphereAct
  split_ifs with h
  · exact stereoEquatorSymm_stereoEquator x h
  · rfl

/-- The product `(D^d, ∂)`-bundle `ℝ × D^d → ℝ`: one chart, identity transitions. -/
def productDiskBundle (d : ℕ) : DiskBundle 𝓘(ℝ, ℝ) ℝ d where
  ι := Unit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := trivial
  coordChange _ _ _ := 1
  coordChange_self _ _ _ := rfl
  coordChange_comp _ _ _ _ _ := mul_one 1
  contMDiffOn_coordChange _ _ := contMDiff_snd.contMDiffOn
  collarRadius _ := 0
  collarRadius_lt_one _ := zero_lt_one
  coordChange_collar _ _ _ _ _ _ := rfl

/-- The associated bundle `C̄^n(π)` of the product `(D^d, ∂)`-bundle over `ℝ`: the product bundle
`ℝ × C̄_n(S^d, ∞) → ℝ`, whose transitions are the diagonal action of the identity cocycle. -/
def productFultonMacPhersonBundleCore (d n : ℕ) :
    DiskBundle.FultonMacPhersonBundleCore (productDiskBundle d) n where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := trivial
  coordChange _ _ _ p := p
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuous_snd.continuousOn
  coordChange_comp _ _ _ _ _ _ := rfl
  baseSet_eq := rfl
  indexAt_eq := rfl
  coordChange_position _ _ _ _ _ := (sphereAct_one _).symm

/-- The fibre `C̄₂(S⁴, ∞)` is nonempty: it contains the configuration `(0, e₀)` of
`S⁴ − ∞ ≅ ℝ⁴`. -/
theorem nonempty_fultonMacPherson_four_two : Nonempty (FultonMacPherson 4 2) :=
  ⟨ofConf (pairConf (EuclideanSpace.single 0 1) (by simp))⟩

/-- Watanabe's associated `C̄₂(S⁴, ∞)`-bundle `EC̄²(π) → ℝ` of the product `(D⁴, ∂)`-bundle
`π : ℝ × D⁴ → ℝ`: the product bundle `ℝ × C̄₂(S⁴, ∞)` (nonempty fibre,
`nonempty_fultonMacPherson_four_two`). -/
def fmBundleCore_four_two : DiskBundle.FultonMacPhersonBundleCore (productDiskBundle 4) 2 :=
  productFultonMacPhersonBundleCore 4 2

end HT.Witnesses.AlgebraicTopology.ConfigurationSpace.FultonMacPherson

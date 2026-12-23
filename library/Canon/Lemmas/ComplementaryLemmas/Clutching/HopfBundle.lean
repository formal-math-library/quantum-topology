import Canon.Lemmas.ComplementaryLemmas.Clutching.Hopf
import Canon.Lemmas.ComplementaryLemmas.Clutching.Loops

/-!
# The Hopf bundle times a manifold

The product of the Hopf fibration with a manifold `M` is a smooth circle bundle over the product of
the two-sphere with `M`. It has a connection and is glued along the constant family at the identity
of the circle.
-/

open Set MulOpposite Manifold Metric Bundle
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The local trivialisation of a principal bundle along a section. -/
def sectionTrivialization {G E B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace E]
    [TopologicalSpace B] [MulAction Gᵐᵒᵖ E] [ContinuousSMul Gᵐᵒᵖ E] {q : E → B} (hq : Continuous q)
    (hinv : ∀ (g : Gᵐᵒᵖ) p, q (g • p) = q p) {U : Set B} (hU : IsOpen U) {σ : B → E}
    (hσ : ContinuousOn σ U) (hqσ : ∀ b ∈ U, q (σ b) = b) {κ : E → G}
    (hκ : ContinuousOn κ (q ⁻¹' U)) (hκσ : ∀ p, q p ∈ U → op (κ p) • σ (q p) = p)
    (hfree : ∀ (g g' : G) (p : E), op g • p = op g' • p → g = g') : Trivialization G q where
  toFun p := (q p, κ p)
  invFun y := op y.2 • σ y.1
  source := q ⁻¹' U
  target := U ×ˢ univ
  map_source' p hp := ⟨hp, mem_univ _⟩
  map_target' y hy := by
    show q _ ∈ U
    rw [hinv, hqσ _ hy.1]
    exact hy.1
  left_inv' p hp := hκσ p hp
  right_inv' y hy := by
    have h : q (op y.2 • σ y.1) = y.1 := by rw [hinv, hqσ _ hy.1]
    exact Prod.ext h (hfree _ _ (σ y.1) (by
      have h1 := hκσ (op y.2 • σ y.1) (h.symm ▸ hy.1)
      rwa [h] at h1))
  open_source := hU.preimage hq
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := hq.continuousOn.prodMk hκ
  continuousOn_invFun := (continuous_op.comp continuous_snd).continuousOn.smul
    (hσ.comp continuousOn_fst fun y hy => hy.1)
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

attribute [local instance] finrank_complexPlane

variable (M : Type) [TopologicalSpace M]

/-- The action of the circle on the product of the three-sphere with a space. -/
@[reducible]
def sphereAction : MulAction Circleᵐᵒᵖ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × M) where
  smul g p := (turnPoint g.unop p.1, p.2)
  one_smul p := Prod.ext (Subtype.ext (one_smul ℂ p.1.1)) rfl
  mul_smul g h p := Prod.ext (Subtype.ext (by
    show ((g * h).unop : ℂ) • p.1.1 = (g.unop : ℂ) • (h.unop : ℂ) • p.1.1
    rw [unop_mul, Circle.coe_mul, mul_comm, mul_smul])) rfl

attribute [local instance] sphereAction

variable {M}

/-- The domain of the section with a positive coordinate. -/
def hopfDomain (j : Fin 2) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) :=
  {b | column j b.1.1 ≠ 0}

/-- The columns depend smoothly on the point. -/
theorem contDiff_column (j : Fin 2) : ContDiff ℝ ∞ (column j) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (x i : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff
  have hh : ContDiff ℝ ∞ horizontal := by
    have e (x : EuclideanSpace ℝ (Fin 3)) : horizontal x = x 0 + x 1 * Complex.I :=
      Complex.mk_eq_add_mul_I _ _
    simp only [funext e]
    exact (h 0).add ((h 1).mul contDiff_const)
  have hc : ContDiff ℝ ∞ fun x => conj (horizontal x) := Complex.conjCLE.contDiff.comp hh
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases j <;> fin_cases i
  · exact contDiff_const.add (h 2)
  · exact hc
  · exact hh
  · exact contDiff_const.sub (h 2)

/-- The domain of the section is open. -/
theorem isOpen_hopfDomain (j : Fin 2) : IsOpen (hopfDomain (M := M) j) :=
  isOpen_ne_fun ((contDiff_column j).continuous.comp (by fun_prop)) continuous_const

omit [TopologicalSpace M] in
/-- The domains of the two sections cover the base. -/
theorem exists_mem_hopfDomain (b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) :
    ∃ j, b ∈ hopfDomain j := by
  by_contra! h
  have h0 : (1 : ℂ) + b.1.1 2 = 0 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) (not_not.1 (h 0))
  have h1 : (1 : ℂ) - b.1.1 2 = 0 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) (not_not.1 (h 1))
  exact two_ne_zero (α := ℂ) (by linear_combination h0 + h1)

/-- A point over the domain of a section has a coordinate that is not zero. -/
theorem ne_zero_of_mem_hopfDomain {j : Fin 2} {p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : column j (hopf p).1 ≠ 0) : p.1 j ≠ 0 := fun h0 => h (by
  rw [column_hopf, h0, map_zero, mul_zero, zero_smul])

/-- The direction is smooth. -/
theorem contMDiffOn_direction : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ direction {0}ᶜ := by
  have := finrank_real_complex_fact'
  refine (SphereCone.contMDiffOn_radial (E := ℂ) (n := 1) ⟨1, by simp⟩).congr fun z hz => ?_
  refine Circle.ext ((coe_direction hz).trans ?_)
  refine Eq.trans ?_ (SphereCone.coe_radial _ hz).symm
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.real_smul]

/-- The Hopf map is smooth. -/
theorem contDiff_hopfMap : ContDiff ℝ ∞ Published3.hopfMap := by
  have h (j : Fin 2) : ContDiff ℝ ∞ fun z : EuclideanSpace ℂ (Fin 2) => z j :=
    ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have hm : ContDiff ℝ ∞ fun z : EuclideanSpace ℂ (Fin 2) => z 0 * conj (z 1) :=
    (h 0).mul (Complex.conjCLE.contDiff.comp (h 1))
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp hm)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp hm)
  · exact ((contDiff_norm_sq ℝ).comp (h 0)).sub ((contDiff_norm_sq ℝ).comp (h 1))

/-- The Hopf fibration is smooth. -/
theorem contMDiff_hopf : ContMDiff (𝓡 3) (𝓡 2) ∞ hopf := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contDiff_hopfMap.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere fun p =>
    (hopf p).2

variable (M)

/-- The continuity of the action. -/
theorem continuousSMul_sphereAction :
    ContinuousSMul Circleᵐᵒᵖ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × M) := by
  refine ⟨Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)⟩
  exact (continuous_subtype_val.comp (continuous_unop.comp continuous_fst)).smul (by fun_prop)

attribute [local instance] continuousSMul_sphereAction

/-- The local trivialisation of the Hopf bundle along a section. -/
def hopfTrivialization (j : Fin 2) : Trivialization Circle
    fun p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × M => (hopf p.1, p.2) :=
  sectionTrivialization (contMDiff_hopf.continuous.prodMap continuous_id)
    (fun g p => Prod.ext (hopf_turnPoint _ _) rfl) (isOpen_hopfDomain j)
    (σ := fun b => (hopfSection j b.1, b.2))
    (((SphereCone.continuousOn_radial pole).comp
      ((contDiff_column j).continuous.comp (by fun_prop)).continuousOn fun b hb => hb).prodMk
        continuousOn_snd)
    (fun b hb => Prod.ext (hopf_hopfSection hb) rfl) (κ := fun p => direction (p.1.1 j))
    (continuousOn_direction.comp (by fun_prop) fun p hp => ne_zero_of_mem_hopfDomain hp)
    (fun p hp => Prod.ext (turnPoint_hopfSection (ne_zero_of_mem_hopfDomain hp)) rfl)
    (fun g g' p h => by
      have h1 : (g : ℂ) • p.1.1 = (g' : ℂ) • p.1.1 := congrArg (fun p => p.1.1) h
      exact Circle.ext (smul_left_injective ℂ (ne_zero_of_mem_unit_sphere p.1) h1))

variable {M}

/-- The trivialisations commute with the action of the circle. -/
theorem hopfTrivialization_smul (j : Fin 2) {p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × M}
    (hp : p ∈ (hopfTrivialization M j).source) (g : Circle) :
    (hopfTrivialization M j (op g • p)).2 = (hopfTrivialization M j p).2 * g := by
  show direction ((g : ℂ) * p.1.1 j) = direction (p.1.1 j) * g
  have h : p.1.1 j ≠ 0 := ne_zero_of_mem_hopfDomain hp
  have hg : (g : ℂ) ≠ 0 := Circle.coe_ne_zero g
  refine Circle.ext ?_
  rw [coe_direction (mul_ne_zero hg h), Circle.coe_mul, coe_direction h, norm_mul, Circle.norm_coe,
    one_mul]
  ring

variable (M)

/-- **The Hopf bundle** times a space, as a principal bundle of the circle. -/
abbrev hopfBundle : PrincipalBundle.{0} Circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) where
  E := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × M
  proj p := (hopf p.1, p.2)
  proj_smul g p := Prod.ext (hopf_turnPoint _ _) rfl
  exists_trivialization b := by
    obtain ⟨j, hj⟩ := exists_mem_hopfDomain b
    exact ⟨hopfTrivialization M j, hj, fun p hp g => hopfTrivialization_smul j hp g⟩

variable {M} {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The action of the circle on the three-sphere is smooth. -/
theorem contMDiff_turnPoint : ContMDiff ((𝓡 3).prod (𝓡 1)) (𝓡 3) ∞
    fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × Circle => turnPoint x.2 x.1 := by
  refine ContMDiff.codRestrict_sphere (n := 3)
    (f := fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × Circle => (x.2 : ℂ) • x.1.1)
    ?_ fun x => (turnPoint x.2 x.1).2
  exact (isBoundedBilinearMap_smul (𝕜 := ℝ)).contDiff.contMDiff.comp
    ((contMDiff_circle_coe.comp contMDiff_snd).prodMk_space
      ((contMDiff_coe_sphere (E := EuclideanSpace ℂ (Fin 2)) (n := 3)).comp contMDiff_fst))

variable (M IM) in
/-- The Hopf bundle is smooth. -/
theorem isSmooth_hopfBundle :
    (hopfBundle M).IsSmooth ((𝓡 2).prod IM) (𝓡 1) ((𝓡 3).prod IM) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨(contMDiff_hopf.comp contMDiff_fst).prodMk contMDiff_snd, fun b => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_mem_hopfDomain b
    refine ⟨hopfTrivialization M j, hj, fun p hp g => hopfTrivialization_smul j hp g, ?_, ?_⟩
    · have h : ContMDiff ((𝓡 3).prod IM) 𝓘(ℝ, ℂ) ∞
          fun p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × M => p.1.1 j :=
        (((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
          ℝ).contDiff.contMDiff.comp contMDiff_coe_sphere).comp contMDiff_fst
      exact ((contMDiff_hopf.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn.prodMk
        (contMDiffOn_direction.comp h.contMDiffOn fun p hp => ne_zero_of_mem_hopfDomain hp)
    · have h : ContMDiffOn (((𝓡 2).prod IM).prod (𝓡 1)) (𝓡 3) ∞
          (fun y : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) × Circle => hopfSection j y.1.1)
          (hopfDomain j ×ˢ univ) :=
        (SphereCone.contMDiffOn_radial pole).comp (((contDiff_column j).contMDiff.comp
          contMDiff_coe_sphere).comp (contMDiff_fst.comp contMDiff_fst)).contMDiffOn
          fun y hy => hy.1
      exact (contMDiff_turnPoint.comp_contMDiffOn (h.prodMk contMDiffOn_snd)).prodMk
        (contMDiff_snd.comp contMDiff_fst).contMDiffOn
  · exact (contMDiff_turnPoint.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_fst)

/-- The Hopf bundle has a connection. -/
theorem isConnection_hopfBundle : (hopfBundle M).IsConnection (𝓡 1) ((𝓡 3).prod IM)
    (isSmooth_hopfBundle M IM) fun p => phaseForm p.1.1 ∘L mfderiv ((𝓡 3).prod IM)
      𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) (fun p : (hopfBundle M).E => p.1.1) p :=
  isConnection_phaseForm (isSmooth_hopfBundle M IM)
    ((contMDiff_coe_sphere (n := 3)).comp contMDiff_fst) (fun _ _ => rfl)
    fun p => norm_eq_of_mem_sphere p.1

/-- The based loop of degree one. -/
def idLoop : basedLoops Circle := ⟨.id Circle, rfl⟩

/-- On the equator the two sections differ by the point of the circle. -/
theorem turnPoint_hopfSection_zero {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {u : Circle}
    (hu : (u : ℂ) = horizontal x.1) (hx : x.1 2 = 0) :
    turnPoint u (hopfSection 0 x) = hopfSection 1 x := by
  have h : (u : ℂ) • column 0 x.1 = column 1 x.1 := by
    ext i
    have h1 := Complex.mul_conj' (u : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_pow] at h1
    fin_cases i
    · simp [column, hx, hu]
    · simpa [column, hx, ← hu] using h1
  have h0 : column 0 x.1 ≠ 0 := fun h0 => by
    simpa [column, hx] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
  have h1 : column 1 x.1 ≠ 0 := fun h1 => by
    simpa [column, hx] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h1
  refine Subtype.ext ?_
  show (u : ℂ) • (hopfSection 0 x).1 = (hopfSection 1 x).1
  rw [hopfSection, hopfSection, SphereCone.coe_radial _ h0, SphereCone.coe_radial _ h1, smul_comm,
    h, ← h, norm_smul, Circle.norm_coe, one_mul]

omit [ChartedSpace HM M] [IsManifold IM ∞ M] in
/-- **The Hopf bundle is glued along the loop of degree one.** -/
theorem isGluedAlong_hopfBundle : IsGluedAlong (.const M idLoop) (hopfBundle M) := by
  have hc (j : Fin 2) {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M)}
      (hA : A ⊆ hopfDomain j) : ContinuousOn (fun p => ((hopfSection j p.1, p.2) : _ × M)) A :=
    ((SphereCone.continuousOn_radial pole).comp
      ((contDiff_column j).continuous.comp (by fun_prop)).continuousOn fun b hb => hA hb).prodMk
        continuousOn_snd
  have h0 (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) (hp : 0 ≤ p.1.1 2) :
      p ∈ hopfDomain 0 := fun h => by
    have h1 : (1 : ℂ) + p.1.1 2 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
    have h2 := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at h2
    linarith
  have h1 (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) (hp : p.1.1 2 ≤ 0) :
      p ∈ hopfDomain 1 := fun h => by
    have h1 : (1 : ℂ) - p.1.1 2 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
    have h2 := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at h2
    linarith
  refine ⟨fun p => (hopfSection 0 p.1, p.2), fun p => (hopfSection 1 p.1, p.2), hc 0 h0,
    fun p hp => Prod.ext (hopf_hopfSection (h0 p hp)) rfl, hc 1 h1,
    fun p hp => Prod.ext (hopf_hopfSection (h1 p hp)) rfl, fun p u hu => ?_⟩
  have hu' : (u : ℂ) = horizontal p.1.1 := hu.trans (Complex.mk_eq_add_mul_I _ _).symm
  have hx := norm_horizontal_sq p.1
  rw [← hu', Circle.norm_coe, one_pow, add_eq_left] at hx
  exact Prod.ext (turnPoint_hopfSection_zero hu' (sq_eq_zero_iff.1 hx)).symm rfl

end ComplementaryLemmas.Clutching

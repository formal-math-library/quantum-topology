import Canon.Geometry.Manifold.Teichmuller.Shear

noncomputable section

open Set Topology Matrix UpperHalfPlane CombinatorialTriangulation
open scoped MatrixGroups

namespace TeichmullerShearSanity

variable {Δ : CombinatorialTriangulation}

/-- The left turn matrix `L`. -/
theorem coe_turn_left : (Turn.left.matrix : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := rfl

/-- The word of a crossing sequence, one step peeled off. -/
theorem coe_crossingWord_cons (X : Δ.ShearParameters) (P : Turn) (e : {e // Δ.IsInteriorEdge e})
    (c : List (Turn × {e // Δ.IsInteriorEdge e})) :
    (crossingWord X ((P, e) :: c) : Matrix (Fin 2) (Fin 2) ℝ) =
      (P.matrix : Matrix (Fin 2) (Fin 2) ℝ) * !![√(X e : ℝ), 0; 0, (√(X e : ℝ))⁻¹] *
        (crossingWord X c : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp only [crossingWord, List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul]
  rfl

/-- Punctured-torus trace: a curve crossing `λ_a` after a left turn and `λ_b` after a right turn
has `tr(L S(x_a) R S(x_b)) = √(x_a x_b) + √(x_b / x_a) + 1/√(x_a x_b)`.
Catalogue: qt-con-left-right-turn-matrices-and-shear-matrix-s-x. -/
theorem trace_crossingWord_left_right (X : Δ.ShearParameters) (a b : {e // Δ.IsInteriorEdge e}) :
    trace (crossingWord X [(Turn.left, a), (Turn.right, b)] : Matrix (Fin 2) (Fin 2) ℝ) =
      √(X a : ℝ) * √(X b : ℝ) + √(X b : ℝ) / √(X a : ℝ) + (√(X a : ℝ) * √(X b : ℝ))⁻¹ := by
  have ha := (Real.sqrt_pos.2 (X a).2).ne'
  have hb := (Real.sqrt_pos.2 (X b).2).ne'
  rw [coe_crossingWord_cons, coe_crossingWord_cons]
  simp only [crossingWord, List.map_nil, List.prod_nil, SpecialLinearGroup.coe_one, Turn.matrix,
    mul_one]
  change trace (!![(1 : ℝ), 1; 0, 1] * _ * (!![(1 : ℝ), 0; 1, 1] * _)) = _
  simp only [mul_fin_two, trace_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  field_simp
  ring

/-- The all-left word is upper triangular with diagonal `(q, q⁻¹)`, `q = ∏ √xᵢ`. -/
theorem allLeft_entries (X : Δ.ShearParameters) (l : List {e // Δ.IsInteriorEdge e}) :
    (crossingWord X (l.map fun e => (Turn.left, e)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
    (crossingWord X (l.map fun e => (Turn.left, e)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (l.map fun e => √(X e : ℝ)).prod ∧
    (crossingWord X (l.map fun e => (Turn.left, e)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      ((l.map fun e => √(X e : ℝ)).prod)⁻¹ := by
  induction l with
  | nil =>
    simp only [crossingWord, List.map_nil, List.prod_nil, Fin.isValue,
      SpecialLinearGroup.coe_one, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne,
      one_apply_eq, inv_one, and_self]
  | cons e l ih =>
    obtain ⟨h10, h00, h11⟩ := ih
    have he := (Real.sqrt_pos.2 (X e).2).ne'
    rw [List.map_cons, coe_crossingWord_cons,
      eta_fin_two (crossingWord X (l.map fun e => (Turn.left, e)) : Matrix (Fin 2) (Fin 2) ℝ),
      h10, h00, h11, coe_turn_left]
    simp only [mul_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, List.map_cons, List.prod_cons, mul_inv]
    refine ⟨by ring, by ring, by ring⟩

/-- A loop around a puncture turns left at every edge: its word has trace `q + q⁻¹`,
`q = ∏ √xᵢ`, so it is parabolic (`|tr| = 2`) exactly when `∏ xᵢ = 1`.
Catalogue: qt-con-left-right-turn-matrices-and-shear-matrix-s-x. -/
theorem trace_crossingWord_allLeft (X : Δ.ShearParameters) (l : List {e // Δ.IsInteriorEdge e}) :
    trace (crossingWord X (l.map fun e => (Turn.left, e)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (l.map fun e => √(X e : ℝ)).prod + ((l.map fun e => √(X e : ℝ)).prod)⁻¹ := by
  obtain ⟨-, h00, h11⟩ := allLeft_entries X l
  rw [trace_fin_two, h00, h11]

/-- Test (matrix form): the hyperbolic element `z ↦ e^ℓ z` of translation length `ℓ` has
`|tr| = 2 cosh(ℓ/2)`.
Catalogue: qt-def-trace-function-on-teichm-ller-space. -/
theorem absTrace_diagonalShear_exp (ℓ : ℝ) :
    ProjectiveSpecialLinearGroup.absTrace
      (QuotientGroup.mk (diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩)) = 2 * Real.cosh (ℓ / 2) := by
  have h : √(Real.exp ℓ) = Real.exp (ℓ / 2) := by
    rw [show Real.exp ℓ = Real.exp (ℓ / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
      Real.sqrt_sq (Real.exp_pos _).le]
  change |trace !![√(Real.exp ℓ), 0; 0, (√(Real.exp ℓ))⁻¹]| = _
  rw [trace_fin_two, h, Real.cosh_eq, ← Real.exp_neg]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  rw [abs_of_pos (by positivity)]
  ring

/-- The class of `diag(e^{ℓ/2}, e^{-ℓ/2})` in `PGL(2, ℝ)` acts on `ℍ` as `z ↦ e^ℓ z`. -/
theorem coe_toPGL_diagonalShear_exp_smul (ℓ : ℝ) (z : ℍ) :
    ((ProjectiveSpecialLinearGroup.toPGL
      (QuotientGroup.mk (diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩)) • z : ℍ) : ℂ) =
      Real.exp ℓ * z := by
  rw [ProjectiveSpecialLinearGroup.toPGL_mk, pglMk_smul]
  change ((diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩ • z : ℍ) : ℂ) = _
  rw [coe_specialLinearGroup_apply]
  simp only [diagonalShear, Algebra.algebraMap_self, RingHom.id_apply, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Complex.ofReal_zero, zero_mul,
    add_zero, zero_add, Complex.ofReal_inv]
  rw [div_inv_eq_mul, mul_right_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Real.exp_pos ℓ).le]

/-- `z ↦ e^ℓ z` has displacement length `ℓ` for `ℓ ≥ 0` (attained on the axis `Re z = 0`,
a lower bound everywhere through `|log Im (e^ℓ z) - log Im z| = ℓ`). -/
theorem displacementLength_diagonalShear_exp {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    displacementLength (ProjectiveSpecialLinearGroup.toPGL
      (QuotientGroup.mk (diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩))) = ℓ := by
  set g := ProjectiveSpecialLinearGroup.toPGL
    (QuotientGroup.mk (diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩))
  have hre (z : ℍ) : (g • z).re = Real.exp ℓ * z.re := by
    rw [← coe_re, coe_toPGL_diagonalShear_exp_smul, Complex.re_ofReal_mul, coe_re]
  have him (z : ℍ) : (g • z).im = Real.exp ℓ * z.im := by
    rw [← coe_im, coe_toPGL_diagonalShear_exp_smul, Complex.im_ofReal_mul, coe_im]
  have hlog (z : ℍ) : dist (Real.log (g • z).im) (Real.log z.im) = ℓ := by
    rw [him, Real.log_mul (Real.exp_pos ℓ).ne' z.im_pos.ne', Real.log_exp, Real.dist_eq,
      add_sub_cancel_right, abs_of_nonneg hℓ]
  refine le_antisymm ?_ (le_ciInf fun z => hlog z ▸ dist_log_im_le _ _)
  refine (ciInf_le ⟨0, forall_mem_range.2 fun _ => dist_nonneg⟩ I).trans_eq ?_
  rw [dist_of_re_eq (by rw [hre, I_re, mul_zero]), hlog]

/-- Test (length form): at the hyperbolic element `g = diag(e^{ℓ/2}, e^{-ℓ/2})`, `ℓ ≥ 0`,
`|tr g| = 2 cosh(l(g)/2)` for `l` the library's displacement length, so `absTrace` is normalised
against `geodesicLength` as `T_α = 2 cosh(ℓ_α/2)`.
Catalogue: qt-def-trace-function-on-teichm-ller-space. -/
theorem absTrace_eq_two_mul_cosh_displacementLength {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ProjectiveSpecialLinearGroup.absTrace
        (QuotientGroup.mk (diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩)) =
      2 * Real.cosh (displacementLength (ProjectiveSpecialLinearGroup.toPGL
        (QuotientGroup.mk (diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩))) / 2) := by
  rw [displacementLength_diagonalShear_exp hℓ, absTrace_diagonalShear_exp]

/-- `|tr g⁻¹| = |tr g|` on `PSL(2, ℝ)`. -/
theorem absTrace_inv (g : PSL(2, ℝ)) :
    ProjectiveSpecialLinearGroup.absTrace g⁻¹ = ProjectiveSpecialLinearGroup.absTrace g := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    rw [← QuotientGroup.mk_inv]
    change |trace ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)| =
      |trace (A : Matrix (Fin 2) (Fin 2) ℝ)|
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two, trace_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rw [add_comm]

/-- Gluing: Bonahon–Wong's `S(X)` carries the triangle `(0, ∞, -1)` to the far side of its side
`0∞`, so adjacent triangles of the development do not overlap.
Catalogue: qt-con-hyperbolic-metric-associated-to-a-system-of-shear-weights. -/
theorem re_shearMatrix_smul_nonneg (X : {x : ℝ // 0 < x}) {z : ℍ}
    (hz : z ∈ standardIdealTriangle) : 0 ≤ (shearMatrix X • z).re := by
  have hs : 0 < √(X : ℝ) := Real.sqrt_pos.2 X.2
  have hre : z.re ≤ 0 := hz.2.1
  rw [← coe_re, coe_specialLinearGroup_apply]
  simp only [shearMatrix, Algebra.algebraMap_self, RingHom.id_apply, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Complex.ofReal_zero,
    zero_mul, zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_inv]
  rw [Complex.div_re]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    zero_mul, add_zero, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal,
    coe_re, coe_im, sub_zero, zero_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have h1 : √(X : ℝ) / (√(X : ℝ) * √(X : ℝ)) = (√(X : ℝ))⁻¹ := by
    rw [div_mul_eq_div_div, div_self hs.ne', one_div]
  rw [h1, show -√(X : ℝ) * ((√(X : ℝ))⁻¹ * z.re) = -z.re by field_simp]
  linarith

/-- The ideal strip `0 ≤ Re z ≤ 1` of `ℍ`, bounded by two geodesics asymptotic at `∞`. -/
def strip : Set ℍ := {z | 0 ≤ z.re ∧ z.re ≤ 1}

instance : Nonempty strip :=
  ⟨⟨I, by simp only [strip, mem_ofPred_eq, I_re, Std.le_refl, zero_le_one, and_self]⟩⟩

/-- The inclusion chart of the strip, its target the (non-open) strip. -/
def stripChart : PartialHomeomorph strip ℍ :=
  IsEmbedding.subtypeVal.toPartialHomeomorph _

/-- The strip as a hyperbolic surface with geodesic boundary (one chart). -/
def stripStructure : GXStructure PGL(2, ℝ) ℍ strip where
  atlas := {stripChart}
  isOpen_source := by
    rintro φ rfl
    simp only [stripChart, IsEmbedding.toPartialHomeomorph_source, isOpen_univ]
  target_subset_closure_interior := by
    rintro φ rfl
    simp only [stripChart, IsEmbedding.toPartialHomeomorph_target, Subtype.range_coe_subtype,
      ofPred_mem_eq]
    have hI : re ⁻¹' Ioo 0 1 ⊆ interior strip :=
      interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩) (isOpen_Ioo.preimage continuous_re)
    calc strip = re ⁻¹' closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; rfl
      _ = closure (re ⁻¹' Ioo 0 1) := isOpenMap_re.preimage_closure_eq_closure_preimage
          continuous_re _
      _ ⊆ closure (interior strip) := closure_mono hI
  exists_mem_source x := ⟨stripChart, rfl, by
    simp only [stripChart, IsEmbedding.toPartialHomeomorph_source, mem_univ]⟩
  transition := by
    rintro φ rfl ψ rfl x -
    exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩

/-- The strip has a spike end at `∞`: the model half-strip, bounded on each side by `∂M`.
Catalogue: qt-def-types-of-ends-of-a-complete-hyperbolic-surface. -/
theorem nonempty_hyperbolicEnd_strip_spike :
    Nonempty (stripStructure.HyperbolicEnd HyperbolicEndKind.spike) := by
  have hclosed : IsClosed (HyperbolicEndKind.spike.region) :=
    ((isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter
        (isClosed_le continuous_const continuous_im)))
  let f : C(HyperbolicEndKind.spike.region, strip) :=
    ⟨fun z => ⟨z.1, z.2.1, z.2.2.1⟩, by fun_prop⟩
  refine ⟨⟨f, fun z w => ?_, fun s hs => ?_, fun z φ hφ _ => ?_, ?_⟩⟩
  · simp only [HyperbolicEndKind.generator, one_zpow, one_smul, exists_const]
    exact ⟨fun h => (congrArg (fun u : strip => (u : ℍ)) h).symm,
      fun h => Subtype.ext (h.symm : (z : ℍ) = w)⟩
  · have h := hclosed.isClosedEmbedding_subtypeVal.isClosedMap s hs
    convert h.preimage continuous_subtype_val using 1
    ext ⟨w, hw⟩
    simp only [mem_image, mem_preimage, f, ContinuousMap.coe_mk]
    exact ⟨fun ⟨z, hz, hzw⟩ => ⟨z, hz, congrArg Subtype.val hzw⟩,
      fun ⟨z, hz, hzw⟩ => ⟨z, hz, Subtype.ext hzw⟩⟩
  · rw [mem_singleton_iff.1 hφ]
    exact ⟨1, Filter.Eventually.of_forall fun w => by
      simp only [stripChart, ContinuousMap.coe_mk, IsEmbedding.toPartialHomeomorph_apply,
        one_smul, f]⟩
  · convert (isOpen_lt continuous_const (continuous_im.comp continuous_subtype_val) :
      IsOpen {w : strip | 1 < (w : ℍ).im}) using 1
    ext ⟨w, hw⟩
    simp only [mem_image, mem_ofPred_eq, f, ContinuousMap.coe_mk,
      HyperbolicEndKind.frontierCurve]
    constructor
    · rintro ⟨z, hz, hzw⟩
      obtain rfl : (z : ℍ) = w := congrArg Subtype.val hzw
      exact lt_of_le_of_ne z.2.2.2 fun h => hz ⟨z.2.1, z.2.2.1, h.symm⟩
    · intro h
      exact ⟨⟨w, hw.1, hw.2, h.le⟩, fun h' => h.ne' h'.2.2, rfl⟩

/-- Degenerate case: the empty surface has no end of any kind (every model region contains `i`).
Catalogue: qt-def-types-of-ends-of-a-complete-hyperbolic-surface. -/
theorem isEmpty_hyperbolicEnd {M : Type*} [TopologicalSpace M] [IsEmpty M]
    (𝒢 : GXStructure PGL(2, ℝ) ℍ M) (k : HyperbolicEndKind) : IsEmpty (𝒢.HyperbolicEnd k) := by
  have hI : I ∈ k.region := by
    cases k <;> simp only [HyperbolicEndKind.region, mem_ofPred_eq, I_re, I_im, le_refl,
      zero_le_one, and_self]
  exact ⟨fun E => isEmptyElim (E.toFun ⟨I, hI⟩)⟩

/-- The cusp generator is parabolic (`|tr| = 2`) and the funnel generator of boundary
length `ℓ` is hyperbolic with `|tr| = 2 cosh(ℓ/2)` (translation length `ℓ`).
Catalogue: qt-def-types-of-ends-of-a-complete-hyperbolic-surface. -/
theorem absTrace_generator_cusp_funnel (ℓ : {ℓ : ℝ // 0 < ℓ}) :
    ProjectiveSpecialLinearGroup.absTrace (QuotientGroup.mk HyperbolicEndKind.cusp.generator) = 2 ∧
    ProjectiveSpecialLinearGroup.absTrace
      (QuotientGroup.mk (HyperbolicEndKind.funnel ℓ).generator) = 2 * Real.cosh (ℓ / 2) := by
  refine ⟨?_, absTrace_diagonalShear_exp ℓ⟩
  change |trace !![(1 : ℝ), 1; 0, 1]| = 2
  rw [trace_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    one_add_one_eq_two, abs_two]

/-- The spike end of the strip `0 ≤ Re z ≤ 1` at `∞`, as a closed term: the model half-strip
`0 ≤ Re z ≤ 1, Im z ≥ 1` mapped into the strip by inclusion. The two sides `Re z = 0`,
`Re z = 1` are boundary geodesics of the strip, asymptotic at `∞`. The strip is the disc with two
boundary points removed, which Hiatt excludes (printed page 3, pdf page 3); its other end, over
`[0, 1]`, is none of his three types. At the spike kind the generator is `1`, so the orbit clause
is injectivity; here the chart element is `g = 1`. The source does not treat the strip; only its
description of a spike is used.
See more: Hiatt, Quantum traces in quantum Teichmüller theory, §3, unnumbered, prose
(printed page 4, pdf page 4).
Catalogue: qt-def-types-of-ends-of-a-complete-hyperbolic-surface. -/
def stripSpikeEnd : stripStructure.HyperbolicEnd HyperbolicEndKind.spike where
  toFun := ⟨fun z => ⟨z.1, z.2.1, z.2.2.1⟩, by fun_prop⟩
  apply_eq_apply_iff z w := by
    simp only [HyperbolicEndKind.generator, one_zpow, one_smul, exists_const]
    exact ⟨fun h => (congrArg (fun u : strip => (u : ℍ)) h).symm,
      fun h => Subtype.ext (h.symm : (z : ℍ) = w)⟩
  isClosedMap s hs := by
    have hclosed : IsClosed (HyperbolicEndKind.spike.region) :=
      ((isClosed_le continuous_const continuous_re).inter
        ((isClosed_le continuous_re continuous_const).inter
          (isClosed_le continuous_const continuous_im)))
    have h := hclosed.isClosedEmbedding_subtypeVal.isClosedMap s hs
    convert h.preimage continuous_subtype_val using 1
    ext ⟨w, hw⟩
    simp only [mem_image, mem_preimage, ContinuousMap.coe_mk]
    exact ⟨fun ⟨z, hz, hzw⟩ => ⟨z, hz, congrArg Subtype.val hzw⟩,
      fun ⟨z, hz, hzw⟩ => ⟨z, hz, Subtype.ext hzw⟩⟩
  isLocalIsometry z φ hφ _ := by
    rw [mem_singleton_iff.1 hφ]
    exact ⟨1, Filter.Eventually.of_forall fun w => by
      simp only [stripChart, ContinuousMap.coe_mk, IsEmbedding.toPartialHomeomorph_apply,
        one_smul]⟩
  isOpen_image := by
    convert (isOpen_lt continuous_const (continuous_im.comp continuous_subtype_val) :
      IsOpen {w : strip | 1 < (w : ℍ).im}) using 1
    ext ⟨w, hw⟩
    simp only [mem_image, mem_ofPred_eq, ContinuousMap.coe_mk, HyperbolicEndKind.frontierCurve]
    constructor
    · rintro ⟨z, hz, hzw⟩
      obtain rfl : (z : ℍ) = w := congrArg Subtype.val hzw
      exact lt_of_le_of_ne z.2.2.2 fun h => hz ⟨z.2.1, z.2.2.1, h.symm⟩
    · intro h
      exact ⟨⟨w, hw.1, hw.2, h.le⟩, fun h' => h.ne' h'.2.2, rfl⟩

/-- Helper (`rfl` on the constructor): the spike end is the inclusion of the half-strip, on every
point of the model. -/
theorem stripSpikeEnd_apply (z : HyperbolicEndKind.spike.region) :
    ((stripSpikeEnd.toFun z : strip) : ℍ) = z := rfl

/-- A point of the interior of the strip has real part strictly between `0` and `1`. -/
theorem re_mem_Ioo_of_mem_interior_strip {w : ℍ} (hw : w ∈ interior strip) :
    w.re ∈ Ioo (0 : ℝ) 1 := by
  have hsub : re '' interior strip ⊆ Icc (0 : ℝ) 1 :=
    fun _ ⟨v, hv, hvr⟩ => hvr ▸ ⟨(interior_subset hv : v ∈ strip).1, (interior_subset hv).2⟩
  have h := interior_maximal hsub (isOpenMap_re _ isOpen_interior) (mem_image_of_mem re hw)
  rwa [interior_Icc] at h

/-- The source's description of a spike, checked at the term, in part: each side lands on `∂M`.
After `stripSpikeEnd_apply` this is a fact about the strip; it uses no field of the structure. The
two sides `Re z = 0` and `Re z = 1` of the model land outside the interior of the chart target,
that is on the boundary of the strip. -/
theorem stripSpikeEnd_sides_boundary (z : HyperbolicEndKind.spike.region)
    (hz : (z : ℍ).re = 0 ∨ (z : ℍ).re = 1) :
    stripChart (stripSpikeEnd.toFun z) ∉ interior stripChart.target := by
  intro h
  simp only [stripChart, IsEmbedding.toPartialHomeomorph_target, Subtype.range_coe_subtype,
    ofPred_mem_eq, IsEmbedding.toPartialHomeomorph_apply, stripSpikeEnd_apply] at h
  have h' := re_mem_Ioo_of_mem_interior_strip h
  rcases hz with hz | hz <;> rw [hz] at h' <;> simp only [mem_Ioo, lt_self_iff_false,
    false_and, and_false] at h'

/-- Separation from the identity model (the half-strip as its own surface): the end is a proper
part of the strip, missing the point `i / 2`. This does not test `isOpen_image`. -/
theorem stripSpikeEnd_separation :
    ∃ w : strip, w ∉ range stripSpikeEnd.toFun := by
  let v : ℍ := ⟨Complex.I / 2, by norm_num⟩
  have hv : v ∈ strip := ⟨by simp [v, re], by simp [v, re]⟩
  refine ⟨⟨v, hv⟩, ?_⟩
  rintro ⟨z, hz⟩
  have him : (z : ℍ).im = v.im := by rw [← stripSpikeEnd_apply z, hz]
  have h1 := z.2.2.2
  rw [him] at h1
  simp [v, im] at h1
  norm_num at h1

/-- The cusp generator `z ↦ z + 1`, iterated `n` times: the translation by `n`. -/
theorem cusp_generator_zpow_smul (n : ℤ) (z : ℍ) :
    HyperbolicEndKind.cusp.generator ^ n • z = (n : ℝ) +ᵥ z := by
  have hT : HyperbolicEndKind.cusp.generator =
      SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T := by
    ext i j
    rw [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ModularGroup.coe_T]
    fin_cases i <;> fin_cases j <;> simp [HyperbolicEndKind.generator, Turn.matrix]
  rw [hT, ← map_zpow, ← modular_T_zpow_smul]
  rfl

/-- A point of the upper half-plane on the imaginary axis, at height `1 + 1 / (m + 1)`. -/
def cuspProbe (m : ℕ) : ℍ :=
  ⟨((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity⟩

/-- The height of the `m`-th cusp probe. -/
theorem cuspProbe_im (m : ℕ) : (cuspProbe m).im = 1 + 1 / ((m : ℝ) + 1) := by
  simp only [cuspProbe, ← coe_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]

/-- The cusp probes lie on the imaginary axis. -/
theorem cuspProbe_re (m : ℕ) : (cuspProbe m).re = 0 := by
  simp only [cuspProbe, ← coe_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

/-- The probes tend to `i` in the upper half-plane. -/
theorem tendsto_cuspProbe : Filter.Tendsto cuspProbe Filter.atTop (𝓝 I) := by
  have h : Filter.Tendsto (fun m : ℕ => ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
      Filter.atTop (𝓝 (((1 + 0 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const _
  rw [add_zero, Complex.ofReal_one, one_mul] at h
  exact (isEmbedding_coe.tendsto_nhds_iff).2 h

/-- The
orbit clause makes `toFun` identify `z` with `z + n`, and the closed-map clause then fails on the
closed set `Re z ≥ 1, Im z = 1 + 1 / Re z` of the horoball: its image contains the images of
`i (1 + 1 / (m + 1))`, which tend to the image of `i`, a point whose orbit (on `Im z = 1`) does
not meet the set. -/
theorem isEmpty_hyperbolicEnd_cusp {M : Type*} [TopologicalSpace M]
    (𝒢 : GXStructure PGL(2, ℝ) ℍ M) : IsEmpty (𝒢.HyperbolicEnd HyperbolicEndKind.cusp) := by
  refine ⟨fun E => ?_⟩
  let R := HyperbolicEndKind.cusp.region
  have hR (z : ℍ) (hz : 1 ≤ z.im) : z ∈ R := hz
  let v : ℕ → R := fun m => ⟨cuspProbe m, hR _ (by
    rw [cuspProbe_im]; exact le_add_of_nonneg_right (by positivity))⟩
  let w : ℕ → R := fun m => ⟨((m : ℝ) + 1) +ᵥ cuspProbe m, hR _ (by
    rw [vadd_im, cuspProbe_im]; exact le_add_of_nonneg_right (by positivity))⟩
  let i0 : R := ⟨I, hR _ (by rw [I_im])⟩
  let s : Set R := {z | 1 ≤ (z : ℍ).re ∧ (z : ℍ).im * (z : ℍ).re = (z : ℍ).re + 1}
  have hs : IsClosed s := by
    have hre : Continuous fun z : R => (z : ℍ).re := continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : R => (z : ℍ).im := continuous_im.comp continuous_subtype_val
    exact (isClosed_le continuous_const hre).inter
      (isClosed_eq (him.mul hre) (hre.add continuous_const))
  have hws (m : ℕ) : w m ∈ s := by
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨?_, ?_⟩ <;>
      simp only [w, vadd_re, vadd_im, cuspProbe_re, cuspProbe_im, add_zero]
    · exact le_add_of_nonneg_left (Nat.cast_nonneg m)
    · field_simp
  have hwv (m : ℕ) : E.toFun (w m) = E.toFun (v m) := by
    refine (E.apply_eq_apply_iff _ _).2 ⟨-((m : ℤ) + 1), ?_⟩
    rw [cusp_generator_zpow_smul, vadd_vadd]
    push_cast
    rw [neg_add_cancel, zero_vadd]
  have hv : Filter.Tendsto v Filter.atTop (𝓝 i0) :=
    tendsto_subtype_rng.2 tendsto_cuspProbe
  have hmem : E.toFun i0 ∈ E.toFun '' s :=
    (E.isClosedMap s hs).mem_of_tendsto ((E.toFun.continuous.tendsto _).comp hv)
      (Filter.Eventually.of_forall fun m => ⟨w m, hws m, hwv m⟩)
  obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := hmem
  obtain ⟨n, hn⟩ := (E.apply_eq_apply_iff _ _).1 hz
  rw [cusp_generator_zpow_smul] at hn
  have him : (z : ℍ).im = 1 := by
    rw [← vadd_im (n : ℝ), ← hn]
    exact I_im
  rw [him, one_mul] at hz2
  linarith

/-- The funnel generator acts on the upper half-plane as the dilation `z ↦ e^ℓ z`. -/
theorem coe_funnel_generator_smul (ℓ : {ℓ : ℝ // 0 < ℓ}) (z : ℍ) :
    (((HyperbolicEndKind.funnel ℓ).generator • z : ℍ) : ℂ) = Real.exp ℓ * z := by
  change ((diagonalShear ⟨Real.exp ℓ, Real.exp_pos ℓ⟩ • z : ℍ) : ℂ) = _
  rw [coe_specialLinearGroup_apply]
  simp only [diagonalShear, Algebra.algebraMap_self, RingHom.id_apply, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Complex.ofReal_zero, zero_mul,
    add_zero, zero_add, Complex.ofReal_inv]
  rw [div_inv_eq_mul, mul_right_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Real.exp_pos ℓ).le]

/-- The funnel generator, iterated `k` times: the dilation `z ↦ e^{kℓ} z`. -/
theorem coe_funnel_generator_pow_smul (ℓ : {ℓ : ℝ // 0 < ℓ}) (k : ℕ) (z : ℍ) :
    (((HyperbolicEndKind.funnel ℓ).generator ^ k • z : ℍ) : ℂ) = Real.exp (k * ℓ) * z := by
  induction k generalizing z with
  | zero => simp only [pow_zero, one_smul, Nat.cast_zero, zero_mul, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  | succ k ih =>
    rw [pow_succ, mul_smul, ih, coe_funnel_generator_smul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    push_cast
    ring_nf

/-- Real and imaginary parts under the `k`-th power of the funnel generator. -/
theorem funnel_generator_pow_smul_re_im (ℓ : {ℓ : ℝ // 0 < ℓ}) (k : ℕ) (z : ℍ) :
    ((HyperbolicEndKind.funnel ℓ).generator ^ k • z).re = Real.exp (k * ℓ) * z.re ∧
      ((HyperbolicEndKind.funnel ℓ).generator ^ k • z).im = Real.exp (k * ℓ) * z.im := by
  rw [← coe_re, ← coe_im, coe_funnel_generator_pow_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, coe_re, coe_im]
  exact ⟨rfl, rfl⟩

/-- A point `(1 + a⁻²) + i` of the upper half-plane, for `a = e^{mℓ}`. -/
def funnelProbe (ℓ : {ℓ : ℝ // 0 < ℓ}) (m : ℕ) : ℍ :=
  ⟨((1 + (Real.exp (m * ℓ))⁻¹ ^ 2 : ℝ) : ℂ) + Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, zero_lt_one]⟩

/-- Real and imaginary parts of the `m`-th funnel probe. -/
theorem funnelProbe_re_im (ℓ : {ℓ : ℝ // 0 < ℓ}) (m : ℕ) :
    (funnelProbe ℓ m).re = 1 + (Real.exp (m * ℓ))⁻¹ ^ 2 ∧ (funnelProbe ℓ m).im = 1 := by
  simp only [funnelProbe, ← coe_re, ← coe_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    add_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, and_self]

/-- The probes tend to `1 + i` in the upper half-plane. -/
theorem tendsto_funnelProbe (ℓ : {ℓ : ℝ // 0 < ℓ}) :
    Filter.Tendsto (funnelProbe ℓ) Filter.atTop
      (𝓝 ⟨((1 + 0 ^ 2 : ℝ) : ℂ) + Complex.I, by simp⟩) := by
  have hexp : Filter.Tendsto (fun m : ℕ => (Real.exp (m * ℓ))⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const ℓ.2))
  have h : Filter.Tendsto (fun m : ℕ => ((1 + (Real.exp (m * ℓ))⁻¹ ^ 2 : ℝ) : ℂ) + Complex.I)
      Filter.atTop (𝓝 (((1 + 0 ^ 2 : ℝ) : ℂ) + Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.add (hexp.pow 2))).add_const _
  exact (isEmbedding_coe.tendsto_nhds_iff).2 h

/-- The
orbit clause makes `toFun` identify `z` with `e^{nℓ} z`, and the closed-map clause then fails on
the closed set `Re z · Im z = Im z ^ 2 + 1` of the half-plane `Re z ≥ 0`: its image contains the
images of the points `(1 + e^{-2mℓ}) + i`, which tend to the image of `1 + i`, a point whose
orbit (on the ray `Re z = Im z`) does not meet the set. -/
theorem isEmpty_hyperbolicEnd_funnel {M : Type*} [TopologicalSpace M]
    (𝒢 : GXStructure PGL(2, ℝ) ℍ M) (ℓ : {ℓ : ℝ // 0 < ℓ}) :
    IsEmpty (𝒢.HyperbolicEnd (HyperbolicEndKind.funnel ℓ)) := by
  refine ⟨fun E => ?_⟩
  set g := (HyperbolicEndKind.funnel ℓ).generator
  let R := (HyperbolicEndKind.funnel ℓ).region
  have hR (z : ℍ) (hz : 0 ≤ z.re) : z ∈ R := hz
  have hv0 (m : ℕ) : 0 ≤ (funnelProbe ℓ m).re := by
    rw [(funnelProbe_re_im ℓ m).1]; positivity
  let v : ℕ → R := fun m => ⟨funnelProbe ℓ m, hR _ (hv0 m)⟩
  let w : ℕ → R := fun m => ⟨g ^ m • funnelProbe ℓ m, hR _ (by
    rw [(funnel_generator_pow_smul_re_im ℓ m _).1]; exact mul_nonneg (Real.exp_pos _).le (hv0 m))⟩
  let p : R := ⟨⟨((1 + 0 ^ 2 : ℝ) : ℂ) + Complex.I, by simp⟩, hR _ (by
    simp only [← coe_re, Complex.add_re, Complex.ofReal_re, Complex.I_re]; norm_num)⟩
  have hpre : (p : ℍ).re = 1 ∧ (p : ℍ).im = 1 := by
    simp only [p, ← coe_re, ← coe_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      Complex.add_im, Complex.ofReal_im, Complex.I_im]
    norm_num
  let s : Set R := {z | (z : ℍ).re * (z : ℍ).im = (z : ℍ).im ^ 2 + 1}
  have hs : IsClosed s := by
    have hre : Continuous fun z : R => (z : ℍ).re := continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : R => (z : ℍ).im := continuous_im.comp continuous_subtype_val
    exact isClosed_eq (hre.mul him) ((him.pow 2).add continuous_const)
  have hws (m : ℕ) : w m ∈ s := by
    obtain ⟨h1, h2⟩ := funnel_generator_pow_smul_re_im ℓ m (funnelProbe ℓ m)
    obtain ⟨h3, h4⟩ := funnelProbe_re_im ℓ m
    change (g ^ m • funnelProbe ℓ m).re * (g ^ m • funnelProbe ℓ m).im =
      (g ^ m • funnelProbe ℓ m).im ^ 2 + 1
    have ha := (Real.exp_pos ((m : ℝ) * ℓ)).ne'
    rw [h1, h2, h3, h4]
    field_simp
  have hwv (m : ℕ) : E.toFun (w m) = E.toFun (v m) := by
    refine (E.apply_eq_apply_iff _ _).2 ⟨-(m : ℤ), ?_⟩
    change funnelProbe ℓ m = g ^ (-(m : ℤ)) • g ^ m • funnelProbe ℓ m
    rw [← mul_smul, zpow_neg, zpow_natCast, inv_mul_cancel, one_smul]
  have hv : Filter.Tendsto v Filter.atTop (𝓝 p) :=
    tendsto_subtype_rng.2 (tendsto_funnelProbe ℓ)
  have hmem : E.toFun p ∈ E.toFun '' s :=
    (E.isClosedMap s hs).mem_of_tendsto ((E.toFun.continuous.tendsto _).comp hv)
      (Filter.Eventually.of_forall fun m => ⟨w m, hws m, hwv m⟩)
  obtain ⟨z, hzs, hz⟩ := hmem
  obtain ⟨n, hn⟩ := (E.apply_eq_apply_iff _ _).1 hz
  have hdiag : (z : ℍ).re = (z : ℍ).im := by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [zpow_natCast] at hn
      obtain ⟨h1, h2⟩ := funnel_generator_pow_smul_re_im ℓ k z
      rw [← hn, hpre.1] at h1
      rw [← hn, hpre.2] at h2
      have ha := (Real.exp_pos ((k : ℝ) * ℓ)).ne'
      exact mul_left_cancel₀ ha (h1.symm.trans h2)
    · rw [zpow_neg, zpow_natCast, eq_inv_smul_iff] at hn
      obtain ⟨h1, h2⟩ := funnel_generator_pow_smul_re_im ℓ k p
      rw [hn, hpre.1] at h1
      rw [hn, hpre.2] at h2
      rw [h1, h2]
  have h := hzs
  change (z : ℍ).re * (z : ℍ).im = (z : ℍ).im ^ 2 + 1 at h
  rw [hdiag] at h
  nlinarith

/-- Each element of `PGL(2, ℝ)` acts continuously on the upper half-plane. -/
theorem continuous_pgl_smul (g : PGL(2, ℝ)) : Continuous fun w : ℍ => g • w := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  simp only [pglMk_smul]
  exact continuous_const_smul A

/-- A spike end is injective, its generator being `1`. -/
theorem injective_toFun_spike {M : Type*} [TopologicalSpace M] {𝒢 : GXStructure PGL(2, ℝ) ℍ M}
    (E : 𝒢.HyperbolicEnd HyperbolicEndKind.spike) : Function.Injective E.toFun := by
  intro z w h
  obtain ⟨n, hn⟩ := (E.apply_eq_apply_iff z w).1 h
  simp only [HyperbolicEndKind.generator, one_zpow, one_smul] at hn
  exact Subtype.ext hn.symm

/-- The sides of every spike end lie on `∂M`: on any hyperbolic surface, a point of a side
`Re z = 0` or `Re z = 1` of the model, above the arc (`Im z > 1`), lands outside the interior of
the target of every chart at its image. -/
theorem spikeEnd_side_notMem_interior_target {M : Type*} [TopologicalSpace M]
    {𝒢 : GXStructure PGL(2, ℝ) ℍ M} (E : 𝒢.HyperbolicEnd HyperbolicEndKind.spike)
    (z : HyperbolicEndKind.spike.region) (hz : (z : ℍ).re = 0 ∨ (z : ℍ).re = 1)
    (him : 1 < (z : ℍ).im) {φ : PartialHomeomorph M ℍ} (hφ : φ ∈ 𝒢.atlas)
    (hzφ : E.toFun z ∈ φ.source) : φ (E.toFun z) ∉ interior φ.target := by
  intro hint
  obtain ⟨g, hg⟩ := E.isLocalIsometry z φ hφ hzφ
  have hemb : IsClosedEmbedding E.toFun :=
    .of_continuous_injective_isClosedMap E.toFun.continuous (injective_toFun_spike E)
      E.isClosedMap
  obtain ⟨B, hBsub, hBo, hzB⟩ := mem_nhds_iff.1 hg
  obtain ⟨O, hOo, hOB⟩ := hemb.isInducing.isOpen_iff.1 hBo
  have hzU : E.toFun z ∈ E.toFun '' {w | (w : ℍ) ∉ HyperbolicEndKind.spike.frontierCurve} :=
    ⟨z, fun h => him.ne' h.2.2, rfl⟩
  have hzO : E.toFun z ∈ O := by
    rw [← mem_preimage, hOB]
    exact hzB
  have hW : O ∩ E.toFun '' {w | (w : ℍ) ∉ HyperbolicEndKind.spike.frontierCurve} ∩ φ.source ∈
      𝓝 (E.toFun z) :=
    ((hOo.inter E.isOpen_image).inter (𝒢.isOpen_source φ hφ)).mem_nhds ⟨⟨hzO, hzU⟩, hzφ⟩
  have htgt : φ.target ∈ 𝓝 (φ (E.toFun z)) := mem_interior_iff_mem_nhds.1 hint
  have hcont : Filter.Tendsto φ.symm (𝓝 (φ (E.toFun z))) (𝓝 (E.toFun z)) := by
    have h := (φ.continuousOn_symm.continuousAt htgt).tendsto
    rwa [φ.left_inv hzφ] at h
  have hz0 : φ (E.toFun z) = g • (z : ℍ) := hg.self_of_nhds
  have hev := (hcont.eventually_mem hW).and htgt
  rw [hz0] at hev
  have hV := (continuous_pgl_smul g).continuousAt.eventually hev
  have hcl : (z : ℍ) ∈ closure (re ⁻¹' (Iio 0 ∪ Ioi 1)) := by
    rw [← isOpenMap_re.preimage_closure_eq_closure_preimage continuous_re, closure_union,
      closure_Iio, closure_Ioi]
    rcases hz with hz | hz
    · exact Or.inl (le_of_eq hz)
    · exact Or.inr (ge_of_eq hz)
  obtain ⟨w, hwV, hwre⟩ := mem_closure_iff_nhds.1 hcl _ hV
  obtain ⟨⟨⟨hwO, v, hv, hvw⟩, _⟩, hwt⟩ := hwV
  have hvB : v ∈ B := by
    rw [← hOB, mem_preimage, hvw]
    exact hwO
  have h1 : φ (E.toFun v) = g • (v : ℍ) := hBsub hvB
  rw [hvw, φ.right_inv hwt] at h1
  have hvw' : (v : ℍ) = w := (MulAction.injective g) h1.symm
  have hvr := v.2
  rw [hvw'] at hvr
  rcases hwre with hw | hw
  · exact absurd hvr.1 (not_le.2 hw)
  · exact absurd hvr.2.1 (not_le.2 hw)

/-- No spike end exists on a surface whose chart targets are all open (a surface without
boundary): a side point of the model would land in the interior of a chart target. -/
theorem isEmpty_spikeEnd_of_isOpen_target {M : Type*} [TopologicalSpace M]
    (𝒢 : GXStructure PGL(2, ℝ) ℍ M) (h : ∀ φ ∈ 𝒢.atlas, IsOpen φ.target) :
    IsEmpty (𝒢.HyperbolicEnd HyperbolicEndKind.spike) := by
  refine ⟨fun E => ?_⟩
  have him : (cuspProbe 0).im = 2 := by rw [cuspProbe_im]; norm_num
  let z : HyperbolicEndKind.spike.region :=
    ⟨cuspProbe 0, by rw [cuspProbe_re], by rw [cuspProbe_re]; exact zero_le_one,
      by rw [him]; exact one_le_two⟩
  obtain ⟨φ, hφ, hzφ⟩ := 𝒢.exists_mem_source (E.toFun z)
  refine spikeEnd_side_notMem_interior_target E z (Or.inl (cuspProbe_re 0))
    (by rw [show ((z : ℍ)) = cuspProbe 0 from rfl, him]; exact one_lt_two) hφ hzφ ?_
  rw [(h φ hφ).interior_eq]
  exact φ.map_source hzφ

/-- The upper half-plane as a hyperbolic surface without boundary, one identity chart. -/
def halfPlaneStructure : GXStructure PGL(2, ℝ) ℍ ℍ where
  atlas := {PartialHomeomorph.refl ℍ}
  isOpen_source := by
    rintro φ rfl
    exact isOpen_univ
  target_subset_closure_interior := by
    rintro φ rfl
    rw [PartialHomeomorph.refl_target, interior_univ]
    exact subset_closure
  exists_mem_source x := ⟨PartialHomeomorph.refl ℍ, rfl, mem_univ x⟩
  transition := by
    rintro φ rfl ψ rfl x -
    exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩

/-- Non-instance: the upper half-plane (no boundary) has no spike end. -/
theorem isEmpty_hyperbolicEnd_halfPlane_spike :
    IsEmpty (halfPlaneStructure.HyperbolicEnd HyperbolicEndKind.spike) :=
  isEmpty_spikeEnd_of_isOpen_target _ fun φ hφ => by
    rw [mem_singleton_iff.1 hφ, PartialHomeomorph.refl_target]
    exact isOpen_univ

/-- The translation `z ↦ r + z` of the upper half-plane is continuous. -/
theorem continuous_vadd_upperHalfPlane (r : ℝ) : Continuous fun z : ℍ => r +ᵥ z := by
  refine isEmbedding_coe.continuous_iff.2 ?_
  simp only [Function.comp_def, coe_vadd]
  exact continuous_const.add continuous_coe

/-- The standard ideal triangle with every inequality strict. -/
def openIdealTriangle : Set ℍ :=
  {z | -1 < z.re ∧ z.re < 0 ∧ 1 / 4 < (z.re + 1 / 2) ^ 2 + z.im ^ 2}

/-- The strict standard ideal triangle is open. -/
theorem isOpen_openIdealTriangle : IsOpen openIdealTriangle :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt continuous_const (((continuous_re.add continuous_const).pow 2).add
        (continuous_im.pow 2))))

/-- A point of the strict triangle moved in from `z`, at step `t = 1 / (n + 1)`. -/
def triangleProbe (z : ℍ) (n : ℕ) : ℍ :=
  ⟨((z.re - 1 / ((n : ℝ) + 1) * (z.re + 1 / 2) : ℝ) : ℂ) +
      ((√(z.im ^ 2 + 1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
    exact Real.sqrt_pos.2 (by positivity)⟩

/-- The probes from a point of the standard ideal triangle lie in the strict triangle. -/
theorem triangleProbe_mem {z : ℍ} (hz : z ∈ standardIdealTriangle) (n : ℕ) :
    triangleProbe z n ∈ openIdealTriangle := by
  obtain ⟨h1, h2, h3⟩ := hz
  have ht : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  set t := 1 / ((n : ℝ) + 1)
  have hre : (triangleProbe z n).re = z.re - t * (z.re + 1 / 2) := by
    simp only [triangleProbe, ← coe_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero, t]
  have him : (triangleProbe z n).im ^ 2 = z.im ^ 2 + t := by
    simp only [triangleProbe, ← coe_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_add, t]
    exact Real.sq_sqrt (by positivity)
  have ha : (z.re + 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) (show 0 ≤ z.re + 1 by linarith)]
  · rw [hre]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 h2)]
  · rw [hre, him]
    nlinarith [mul_nonneg ht.le (sq_nonneg (z.re + 1 / 2)), mul_pos ht ht]

/-- The probes from `z` tend to `z`. -/
theorem tendsto_triangleProbe (z : ℍ) :
    Filter.Tendsto (triangleProbe z) Filter.atTop (𝓝 z) := by
  have ht : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hre : Filter.Tendsto (fun n : ℕ => z.re - 1 / ((n : ℝ) + 1) * (z.re + 1 / 2))
      Filter.atTop (𝓝 (z.re - 0 * (z.re + 1 / 2))) :=
    tendsto_const_nhds.sub (ht.mul tendsto_const_nhds)
  have him : Filter.Tendsto (fun n : ℕ => √(z.im ^ 2 + 1 / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 (√(z.im ^ 2 + 0))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add ht)
  have h := (((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I))
  have hz : ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I = (z : ℂ) :=
    Complex.re_add_im (z : ℂ)
  rw [zero_mul, sub_zero, add_zero, Real.sqrt_sq z.im_pos.le, hz] at h
  exact (isEmbedding_coe.tendsto_nhds_iff).2 h

/-- The standard ideal triangle contains `i`. -/
scoped instance : Nonempty standardIdealTriangle :=
  ⟨⟨I, by refine ⟨?_, ?_, ?_⟩ <;> simp only [I_re, I_im] <;> norm_num⟩⟩

/-- The inclusion chart of the standard ideal triangle, its target the (closed)
triangle. -/
def triangleChart : PartialHomeomorph standardIdealTriangle ℍ :=
  IsEmbedding.subtypeVal.toPartialHomeomorph _

/-- The standard ideal triangle `(0, ∞, -1)` as a hyperbolic surface with geodesic
boundary (one chart). -/
def triangleStructure : GXStructure PGL(2, ℝ) ℍ standardIdealTriangle where
  atlas := {triangleChart}
  isOpen_source := by
    rintro φ rfl
    simp only [triangleChart, IsEmbedding.toPartialHomeomorph_source, isOpen_univ]
  target_subset_closure_interior := by
    rintro φ rfl
    simp only [triangleChart, IsEmbedding.toPartialHomeomorph_target, Subtype.range_coe_subtype,
      ofPred_mem_eq]
    intro z hz
    have hsub : openIdealTriangle ⊆ interior standardIdealTriangle :=
      interior_maximal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) isOpen_openIdealTriangle
    exact closure_mono hsub (mem_closure_of_tendsto (tendsto_triangleProbe z)
      (Filter.Eventually.of_forall (triangleProbe_mem hz)))
  exists_mem_source x := ⟨triangleChart, rfl, by
    simp only [triangleChart, IsEmbedding.toPartialHomeomorph_source, mem_univ]⟩
  transition := by
    rintro φ rfl ψ rfl x -
    exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩

/-- The class in `PGL(2, ℝ)` of the inverse cusp generator acts as `z ↦ z - 1`. -/
theorem toPGL_cusp_generator_inv_smul (z : ℍ) :
    ProjectiveSpecialLinearGroup.toPGL
      (QuotientGroup.mk (HyperbolicEndKind.cusp.generator ^ (-1 : ℤ))) • z = (-1 : ℝ) +ᵥ z := by
  rw [ProjectiveSpecialLinearGroup.toPGL_mk, pglMk_smul]
  change HyperbolicEndKind.cusp.generator ^ (-1 : ℤ) • z = _
  rw [cusp_generator_zpow_smul]
  push_cast
  rfl

/-- The translate `z - 1` of a point `z` of the model half-strip lies in the standard
ideal triangle. -/
theorem neg_one_vadd_mem_standardIdealTriangle (z : HyperbolicEndKind.spike.region) :
    (-1 : ℝ) +ᵥ (z : ℍ) ∈ standardIdealTriangle := by
  obtain ⟨h1, h2, h3⟩ := z.2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vadd_re, vadd_im]
  · linarith
  · linarith
  · nlinarith [sq_nonneg ((-1 : ℝ) + (z : ℍ).re + 1 / 2)]

/-- A spike of the standard ideal triangle `(0, ∞, -1)` at its vertex `∞`: the model half-strip
`0 ≤ Re z ≤ 1, Im z ≥ 1` carried into the triangle by `z ↦ z - 1`, so that the chart element is
the translation by `-1`, not `1`. The two sides land on the sides `Re z = -1`, `Re z = 0`.
At the spike kind the generator is `1`, so the orbit clause is injectivity; one chart, one
constant element.
See more: Hiatt, Quantum traces in quantum Teichmüller theory, §5, unnumbered, prose
(printed page 5, pdf page 5).
Catalogue: qt-def-types-of-ends-of-a-complete-hyperbolic-surface. -/
def triangleSpikeEnd : triangleStructure.HyperbolicEnd HyperbolicEndKind.spike where
  toFun := ⟨fun z => ⟨(-1 : ℝ) +ᵥ (z : ℍ), neg_one_vadd_mem_standardIdealTriangle z⟩,
    ((continuous_vadd_upperHalfPlane _).comp continuous_subtype_val).subtype_mk _⟩
  apply_eq_apply_iff z w := by
    simp only [HyperbolicEndKind.generator, one_zpow, one_smul, exists_const,
      ContinuousMap.coe_mk, Subtype.mk.injEq, vadd_left_cancel_iff]
    exact eq_comm
  isClosedMap s hs := by
    have hclosed : IsClosed (HyperbolicEndKind.spike.region) :=
      ((isClosed_le continuous_const continuous_re).inter
        ((isClosed_le continuous_re continuous_const).inter
          (isClosed_le continuous_const continuous_im)))
    have h := hclosed.isClosedEmbedding_subtypeVal.isClosedMap s hs
    convert h.preimage ((continuous_vadd_upperHalfPlane 1).comp continuous_subtype_val) using 1
    ext ⟨w, hw⟩
    simp only [mem_image, mem_preimage, ContinuousMap.coe_mk, Function.comp_apply,
      Subtype.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [vadd_vadd]; norm_num⟩
    · rintro ⟨z, hz, hzw⟩
      exact ⟨z, hz, by rw [hzw, vadd_vadd]; norm_num⟩
  isLocalIsometry z φ hφ _ := by
    rw [mem_singleton_iff.1 hφ]
    exact ⟨_, Filter.Eventually.of_forall fun w => by
      rw [toPGL_cusp_generator_inv_smul]
      simp only [triangleChart, ContinuousMap.coe_mk, IsEmbedding.toPartialHomeomorph_apply]⟩
  isOpen_image := by
    convert (isOpen_lt continuous_const (continuous_im.comp continuous_subtype_val) :
      IsOpen {w : standardIdealTriangle | 1 < (w : ℍ).im}) using 1
    ext ⟨w, hw⟩
    simp only [mem_image, mem_ofPred_eq, ContinuousMap.coe_mk, HyperbolicEndKind.frontierCurve,
      Subtype.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [vadd_im]
      exact lt_of_le_of_ne z.2.2.2 fun h => hz ⟨z.2.1, z.2.2.1, h.symm⟩
    · intro h
      refine ⟨⟨(1 : ℝ) +ᵥ w, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [vadd_re]; linarith [hw.1]
      · rw [vadd_re]; linarith [hw.2.1]
      · rw [vadd_im]; exact h.le
      · exact fun h' => h.ne' ((vadd_im 1 w).symm.trans h'.2.2)
      · change (-1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ w) = w
        rw [vadd_vadd]
        norm_num

/-- The triangle's spike end is not the inclusion: every point of the model is moved by `-1`. -/
theorem triangleSpikeEnd_apply (z : HyperbolicEndKind.spike.region) :
    ((triangleSpikeEnd.toFun z : standardIdealTriangle) : ℍ) = (-1 : ℝ) +ᵥ (z : ℍ) ∧
      ((triangleSpikeEnd.toFun z : standardIdealTriangle) : ℍ) ≠ z := by
  refine ⟨rfl, fun h => ?_⟩
  have h' := congrArg UpperHalfPlane.re h
  change ((-1 : ℝ) +ᵥ (z : ℍ)).re = (z : ℍ).re at h'
  rw [vadd_re] at h'
  linarith

end TeichmullerShearSanity

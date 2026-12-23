import Canon.Geometry.Manifold.Foliation.MorseSmale

open Set Filter Topology Manifold Real

namespace MorseSmaleSanity

/-- Scaling `x ↦ c • x` of `ℝ²` by `c ≠ 0`, as a dilation equivalence. -/
noncomputable def scaleDilation (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2) where
  toEquiv := (Homeomorph.smulOfNeZero c hc).toEquiv
  edist_eq' := ⟨‖c‖₊, by simpa using hc, fun x y => by
    show edist (c • x) (c • y) = _
    rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul]⟩

/-- The atlas `{id, x ↦ 2x}` of `ℝ²`. -/
noncomputable def refScaleAtlas : Set (PartialHomeomorph (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))) :=
  {PartialHomeomorph.refl _, (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toPartialHomeomorph}

/-- The atlas `{id, x ↦ 2x}` of `ℝ²` is a similarity structure: the transition `x ↦ 2x` is a
similarity but not an isometry. -/
theorem exists_similarityStructure_refScaleAtlas :
    ∃ S : SimilarityStructure 2 (EuclideanSpace ℝ (Fin 2)), S.atlas = refScaleAtlas :=
  ⟨{ atlas := refScaleAtlas
     isOpen_source := by rintro φ (rfl | rfl) <;> exact isOpen_univ
     target_subset_closure_interior := by
       rintro φ (rfl | rfl)
       · simp only [PartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_target, interior_univ,
           isClosed_univ, IsClosed.closure_eq, Std.le_refl]
       · simp only [Homeomorph.toPartialHomeomorph_target, interior_univ, isClosed_univ,
           IsClosed.closure_eq, Std.le_refl]
     exists_mem_source := fun x => ⟨_, Or.inl rfl, mem_univ x⟩
     transition := by
       rintro φ (rfl | rfl) ψ (rfl | rfl) x -
       · exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩
       · exact ⟨⟨DilationEquiv.toPerm (scaleDilation 2 two_ne_zero), _, rfl⟩,
           Eventually.of_forall fun y => rfl⟩
       · refine ⟨⟨DilationEquiv.toPerm (scaleDilation 2⁻¹ (by norm_num)), _, rfl⟩,
           Eventually.of_forall fun y => ?_⟩
         show y = (2 : ℝ)⁻¹ • (2 : ℝ) • y
         rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
       · exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩ }, rfl⟩

/-- Near each point of an overlap, two charts of a similarity structure differ by one constant
ratio of distances `c > 0`. -/
theorem SimilarityStructure.exists_dist_eq_mul {d : ℕ} {M : Type*} [TopologicalSpace M]
    (S : SimilarityStructure d M) {φ ψ : PartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hφ : φ ∈ S.atlas) (hψ : ψ ∈ S.atlas) {x : M} (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 x, dist (ψ y) (ψ z) = c * dist (φ y) (φ z) := by
  obtain ⟨⟨_, e, rfl⟩, hg⟩ := S.transition φ hφ ψ hψ x hx
  refine ⟨Dilation.ratio e, Dilation.ratio_pos e, hg.mono fun y hy => hg.mono fun z hz => ?_⟩
  rw [hy, hz]
  exact Dilation.dist_eq e _ _

/-- Degenerate case: the similarity group of `ℝ⁰` is trivial (`ℝ⁰` is a point). -/
theorem similarityGroup_zero : similarityGroup 0 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g _ => Equiv.ext fun x => ?_
  ext i
  exact i.elim0

/-- The radial line field (leaves: rays from `0`), direction `z/‖z‖`, square `e^{2i arg z}`. -/
noncomputable def radialField : PlaneLineField := fun z => Circle.exp (2 * Complex.arg z)

/-- The line field of concentric circles about `0`, direction `iz/‖z‖`, square `-e^{2i arg z}`. -/
noncomputable def concentricField : PlaneLineField := fun z => Circle.exp (2 * Complex.arg z + π)

/-- The saddle line field of the hyperbolas `xy = const`, direction `z̄/‖z‖`. -/
noncomputable def saddleField : PlaneLineField := fun z => Circle.exp (-(2 * Complex.arg z))

lemma circleExp_two_arg {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Circle.exp (2 * Complex.arg (0 + r * Complex.exp (t * Complex.I))) = Circle.exp (2 * t) := by
  rw [zero_add]
  set z : ℂ := r * Complex.exp (t * Complex.I)
  have h1 : Complex.exp (z.arg * Complex.I) = Complex.exp (t * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  calc Complex.exp (((2 * z.arg : ℝ) : ℂ) * Complex.I)
      = Complex.exp (z.arg * Complex.I) ^ 2 := by
        rw [sq, ← Complex.exp_add]
        exact congrArg Complex.exp (by push_cast; ring)
    _ = Complex.exp (t * Complex.I) ^ 2 := by rw [h1]
    _ = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
        rw [sq, ← Complex.exp_add]
        exact congrArg Complex.exp (by push_cast; ring)

/-- The radial foliation has winding number `+1` at the puncture. -/
theorem radialField_hasWindingNumberAt : radialField.HasWindingNumberAt 0 1 := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact ⟨fun t => 2 * t, continuous_const.mul continuous_id, fun t => circleExp_two_arg hr t,
    by ring⟩

/-- The foliation by concentric circles has winding number `+1` at the puncture. -/
theorem concentricField_hasWindingNumberAt : concentricField.HasWindingNumberAt 0 1 := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine ⟨fun t => 2 * t + π, (continuous_const.mul continuous_id).add continuous_const,
    fun t => ?_, by ring⟩
  show Circle.exp (_ + π) = Circle.exp (2 * t + π)
  rw [Circle.exp_add, Circle.exp_add, circleExp_two_arg hr t]

/-- The saddle (hyperbolas `xy = const`, a 4-prong singularity) has winding number `-1`. -/
theorem saddleField_hasWindingNumberAt : saddleField.HasWindingNumberAt 0 (-1) := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine ⟨fun t => -(2 * t), (continuous_const.mul continuous_id).neg, fun t => ?_, by ring⟩
  show Circle.exp (-_) = Circle.exp (-(2 * t))
  rw [Circle.exp_neg, Circle.exp_neg, circleExp_two_arg hr t]

lemma eq_of_intValued {f : ℝ → ℝ} (hf : Continuous f) (hint : ∀ t, ∃ n : ℤ, f t = n)
    (a b : ℝ) : f a = f b := by
  have key : ∀ a b, f a < f b → False := by
    intro a b hab
    obtain ⟨n, hn⟩ := hint a
    obtain ⟨m, hm⟩ := hint b
    have hnm' : (n : ℝ) < m := by rw [← hn, ← hm]; exact hab
    have hnm : n + 1 ≤ m := by exact_mod_cast hnm'
    have hnm'' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmem : (n : ℝ) + 1 / 2 ∈ Icc (f a) (f b) :=
      ⟨by rw [hn]; linarith, by rw [hm]; linarith⟩
    obtain ⟨s, hs⟩ := intermediate_value_univ a b hf hmem
    obtain ⟨k, hk⟩ := hint s
    have h2 : ((2 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : 2 * k = 2 * n + 1 := by exact_mod_cast h2
    omega
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · exact (key a b h).elim
  · exact h
  · exact (key b a h).elim

/-- The winding number along a circle is unique: two continuous lifts differ by a constant. -/
theorem isWindingNumberAlong_unique {L : PlaneLineField} {c : ℂ} {r w w' : ℝ}
    (h : L.IsWindingNumberAlong c r w) (h' : L.IsWindingNumberAlong c r w') : w = w' := by
  obtain ⟨θ, hθ, hL, hw⟩ := h
  obtain ⟨θ', hθ', hL', hw'⟩ := h'
  have hπ : (2 * π) ≠ 0 := by positivity
  have hint : ∀ t, ∃ n : ℤ, (θ t - θ' t) / (2 * π) = n := by
    intro t
    obtain ⟨m, hm⟩ := AddCommGroup.modEq_iff_zsmul'.1
      (Circle.exp_inj.1 ((hL' t).symm.trans (hL t)))
    refine ⟨m, ?_⟩
    rw [hm, zsmul_eq_mul, mul_div_assoc, div_self hπ, mul_one]
  have hc := eq_of_intValued ((hθ.sub hθ').div_const (2 * π)) hint (2 * π) 0
  rw [div_left_inj' hπ] at hc
  simp only [Pi.sub_apply] at hc
  have h4 : (4 * π) ≠ 0 := by positivity
  exact mul_left_cancel₀ h4 (by linarith)

/-- The winding number at a point is unique. -/
theorem hasWindingNumberAt_unique {L : PlaneLineField} {c : ℂ} {w w' : ℝ}
    (h : L.HasWindingNumberAt c w) (h' : L.HasWindingNumberAt c w') : w = w' := by
  obtain ⟨r, hr, hr'⟩ := (h.and h').exists
  exact isWindingNumberAlong_unique hr hr'

/-- Non-instance: the radial foliation does not have winding number `-1` at the puncture. -/
theorem radialField_not_hasWindingNumberAt_neg_one :
    ¬ radialField.HasWindingNumberAt 0 (-1) := fun h => by
  have := hasWindingNumberAt_unique radialField_hasWindingNumberAt h
  norm_num at this

/-- Degenerate case: the constant line field has winding number `0` at every point. -/
theorem hasWindingNumberAt_one (c : ℂ) : PlaneLineField.HasWindingNumberAt 1 c 0 :=
  Eventually.of_forall fun _ => ⟨fun _ => 0, continuous_const,
    fun _ => Circle.exp_zero.symm, by ring⟩

/-- The chart `z ↦ (Re z, Im z)` of `ℂ`, as a foliated chart. -/
noncomputable def reImChart : OpenPartialHomeomorph ℂ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.funUnique (Fin 1) ℝ).symm.prodCongr
      (Homeomorph.funUnique (Fin 1) ℝ).symm)).toOpenPartialHomeomorph

lemma reImChart_symm_apply (y : ℂ) (s : ℝ) :
    reImChart.symm (fun _ => s, (reImChart y).2) = ⟨s, y.im⟩ := by
  simp only [reImChart, Homeomorph.trans_toOpenPartialHomeomorph, OpenPartialHomeomorph.coe_trans,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_prodCongr,
    Homeomorph.funUnique_symm_apply, ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_apply,
    Complex.equivRealProdCLM_apply, Prod.map_apply, OpenPartialHomeomorph.coe_trans_symm,
    Homeomorph.prodCongr_symm, Homeomorph.symm_symm, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    ContinuousLinearEquiv.coe_symm_toHomeomorph, Homeomorph.funUnique_apply,
    Fin.default_eq_zero, Fin.isValue, uniqueElim_const]
  exact Complex.ext (by simp only [Complex.equivRealProdCLM_symm_apply_re])
    (by simp only [Complex.equivRealProdCLM_symm_apply_im])

/-- The foliation of `ℂ` by horizontal lines, with the single chart `reImChart`. -/
noncomputable def horizontalFoliation : Lamination ℂ 1 1 where
  support := univ
  isClosed_support := isClosed_univ
  atlas := {reImChart}
  exists_mem_source x _ := ⟨_, rfl, mem_univ x⟩
  image_eq_prod := by
    rintro φ rfl
    refine ⟨univ, ?_⟩
    simp only [reImChart, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, univ_inter, univ_prod_univ]
    exact image_univ_of_surjective (Homeomorph.surjective _)
  transverse := by
    rintro φ rfl ψ rfl x - y - h
    exact h

/-- The horizontal foliation of `ℂ`, in the coordinate `z ↦ z`, has the constant field `1` (the
square of the direction `1`) as a tangent line field on all of `ℂ`. -/
theorem horizontalFoliation_isTangentLineField :
    horizontalFoliation.IsTangentLineField univ id 1 := by
  rintro φ rfl y -
  refine ⟨1, one_ne_zero, ?_, by
    simp only [Pi.one_apply, Circle.coe_one, norm_one, Complex.ofReal_one, ne_eq, one_ne_zero,
      not_false_eq_true, div_self, one_pow]⟩
  have : (fun s : ℝ => id (reImChart.symm (fun _ => s, (reImChart y).2))) =
      fun s : ℝ => (s : ℂ) + (y.im : ℂ) * Complex.I := by
    funext s
    rw [reImChart_symm_apply]
    apply Complex.ext
    · simp only [id_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    · exact congrArg Complex.im (Complex.mk_eq_add_mul_I s y.im)
  rw [this]
  exact ((hasDerivAt_id _).ofReal_comp).add_const _

/-- The horizontal foliation of `ℂ` has winding number `0` at every point (no singularity). -/
theorem horizontalFoliation_hasWindingNumberAt (c : ℂ) :
    horizontalFoliation.HasWindingNumberAt univ id c 0 :=
  ⟨1, horizontalFoliation_isTangentLineField, hasWindingNumberAt_one c⟩

/-- Degenerate case: on the empty region every line field is tangent, so every foliation has
winding number `0` there at every point (the value is meaningful only when `κ '' U` contains a
punctured neighbourhood of the point). -/
theorem Lamination.hasWindingNumberAt_empty {Y : Type*} [TopologicalSpace Y]
    (F : Lamination Y 1 1) (κ : Y → ℂ) (c : ℂ) : F.HasWindingNumberAt ∅ κ c 0 :=
  ⟨1, fun _ _ _ hy => hy.2.elim, hasWindingNumberAt_one c⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- At each singular point of a Morse–Smale foliation, some chart carries a tangent line field
which has neither winding number `0` (a regular point) nor `1` (a centre or a radial node). -/
theorem MorseSmaleFoliation.exists_tangent_not_regular_not_centre (F : MorseSmaleFoliation S)
    {p : S} (hp : p ∈ F.singularPoints) :
    ∃ (κ : OpenPartialHomeomorph S ℂ) (L : PlaneLineField), p ∈ κ.source ∧ κ p = 0 ∧
      F.foliation.IsTangentLineField {y | (y : S) ∈ κ.source} (fun y => κ y) L ∧
      ¬ L.HasWindingNumberAt 0 0 ∧ ¬ L.HasWindingNumberAt 0 1 := by
  obtain ⟨κ, w, hpκ, hκ, hw, L, hL, hLw⟩ := F.winding_neg p hp
  refine ⟨κ, L, hpκ, hκ, hL, fun h0 => ?_, fun h1 => ?_⟩
  · have := hasWindingNumberAt_unique hLw h0; linarith
  · have := hasWindingNumberAt_unique hLw h1; linarith

/-- Degenerate case: an empty surface carries a Morse–Smale foliation (no leaves, no singular
points). -/
theorem MorseSmaleFoliation.nonempty_of_isEmpty [IsEmpty S] :
    Nonempty (MorseSmaleFoliation S) :=
  ⟨{ singularPoints := ∅
     singularPoints_subset := fun p => isEmptyElim p
     foliation :=
       { support := univ
         isClosed_support := isClosed_univ
         atlas := ∅
         exists_mem_source := fun x => isEmptyElim x.1
         image_eq_prod := fun _ h => (notMem_empty _ h).elim
         transverse := fun _ h => (notMem_empty _ h).elim }
     support_eq := rfl
     transverseMeasure :=
       { measure := fun φ => (notMem_empty _ φ.2).elim
         measure_compl := fun φ => (notMem_empty _ φ.2).elim
         measure_lt_top := fun φ => (notMem_empty _ φ.2).elim
         measure_image_eq := fun φ => (notMem_empty _ φ.2).elim }
     transverseMeasure_pos := fun φ => (notMem_empty _ φ.2).elim
     transverse_boundary := fun x => isEmptyElim x
     winding_neg := fun p => isEmptyElim p }⟩

/-- Degenerate case: a Morse–Smale foliation without singular points has no singular leaf. -/
theorem MorseSmaleFoliation.not_isSingularLeaf_of_singularPoints_eq_empty
    (F : MorseSmaleFoliation S) (h : F.singularPoints = ∅)
    (ℓ : Set {x : S // x ∈ (𝓡∂ 2).interior S ∧ x ∉ F.singularPoints}) :
    ¬ F.IsSingularLeaf ℓ := by
  rintro ⟨-, p, hp, -⟩
  simp only [h, Finset.notMem_empty] at hp

/-- A singular leaf accumulates, in `S`, on a singular point. -/
theorem MorseSmaleFoliation.IsSingularLeaf.exists_mem_closure {F : MorseSmaleFoliation S}
    {ℓ : Set {x : S // x ∈ (𝓡∂ 2).interior S ∧ x ∉ F.singularPoints}} (h : F.IsSingularLeaf ℓ) :
    ∃ p ∈ F.singularPoints, p ∈ closure (Subtype.val '' ℓ) := by
  obtain ⟨-, p, hp, γ, hγ, hℓ, rfl⟩ := h
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have hsub : γ '' Ico 0 1 ⊆ Subtype.val '' ℓ := image_subset_iff.2 hℓ
  exact ⟨γ 1, hp, closure_mono hsub
    (((hγ 1 ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self).mem_closure_image h1)⟩

/-- Full support of the transverse measure bites: as soon as `S` has a regular point (an interior
point that is not singular), the transverse measure of some chart is not zero, so the zero measure
is not a real transverse measure. -/
theorem MorseSmaleFoliation.exists_measure_ne_zero (F : MorseSmaleFoliation S) {x : S}
    (hx : x ∈ (𝓡∂ 2).interior S) (hxP : x ∉ F.singularPoints) :
    ∃ φ : F.foliation.atlas, F.transverseMeasure.measure φ ≠ 0 := by
  obtain ⟨φ, hφ, hxφ⟩ := F.foliation.exists_mem_source ⟨x, hx, hxP⟩ (F.support_eq ▸ mem_univ _)
  refine ⟨⟨φ, hφ⟩, fun h0 => ?_⟩
  have hpos := F.transverseMeasure_pos ⟨φ, hφ⟩ univ isOpen_univ
    ⟨(φ ⟨x, hx, hxP⟩).2, mem_univ _, ⟨_, φ.map_source hxφ, rfl⟩⟩
  rw [h0, MeasureTheory.Measure.coe_zero, Pi.zero_apply] at hpos
  exact lt_irrefl _ hpos

lemma mem_interior_halfPlane_iff (x : EuclideanHalfSpace 2) :
    x ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ↔ 0 < x.1 0 := by
  show (x.1 : EuclideanSpace ℝ (Fin 2)) ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

lemma mem_boundary_halfPlane_iff (x : EuclideanHalfSpace 2) :
    x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0 := by
  show (x.1 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The interior of the half-plane `{x | 0 ≤ x 0}` without singular points. -/
abbrev HalfPlaneReg : Type :=
  {x : EuclideanHalfSpace 2 //
    x ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ∧ x ∉ (∅ : Finset (EuclideanHalfSpace 2))}

/-- The foliated chart `x ↦ (log x₀, x₁)` of the open half-plane, whose plaques are the lines
perpendicular to the boundary. -/
noncomputable def halfPlaneChart : HalfPlaneReg ≃ₜ (Fin 1 → ℝ) × (Fin 1 → ℝ) where
  toFun x := (fun _ => Real.log (x.1.1 0), fun _ => x.1.1 1)
  invFun q := ⟨⟨!₂[Real.exp (q.1 0), q.2 0], by
      simp only [Fin.isValue, Matrix.cons_val_zero, (exp_pos _).le]⟩,
    (mem_interior_halfPlane_iff _).2 (by simp only [Fin.isValue, Matrix.cons_val_zero, exp_pos]),
    Finset.notMem_empty _⟩
  left_inv x := by
    have hx := (mem_interior_halfPlane_iff _).1 x.2.1
    ext i
    fin_cases i
    · simp only [Fin.isValue, exp_log hx, Fin.zero_eta, Matrix.cons_val_zero]
    · simp only [Fin.isValue, exp_log hx, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
  right_inv q := by
    ext i
    · simp only [Fin.isValue, Matrix.cons_val_zero, log_exp, Subsingleton.elim i 0]
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Subsingleton.elim i 0]
  continuous_toFun := by
    have h0 : Continuous fun x : HalfPlaneReg => x.1.1 0 := by fun_prop
    have h1 : Continuous fun x : HalfPlaneReg => x.1.1 1 := by fun_prop
    refine Continuous.prodMk (continuous_pi fun _ => h0.log fun x => ?_)
      (continuous_pi fun _ => h1)
    exact ((mem_interior_halfPlane_iff _).1 x.2.1).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

/-- The foliation of the open half-plane by the lines perpendicular to the boundary. -/
noncomputable def perpendicularFoliation : Lamination HalfPlaneReg 1 1 where
  support := univ
  isClosed_support := isClosed_univ
  atlas := {halfPlaneChart.toOpenPartialHomeomorph}
  exists_mem_source x _ := ⟨_, rfl, mem_univ x⟩
  image_eq_prod := by
    rintro φ rfl
    refine ⟨univ, ?_⟩
    simp only [Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, univ_inter, univ_prod_univ]
    exact image_univ_of_surjective (Homeomorph.surjective _)
  transverse := by
    rintro φ rfl ψ rfl x - y - h
    exact h

/-- The boundary chart `x ↦ (x₁, x₀)` of the half-plane onto the closed upper half-plane. -/
noncomputable def halfPlaneBoundaryChart :
    PartialHomeomorph (EuclideanHalfSpace 2) (ℝ × ℝ) where
  toFun y := (y.1 1, y.1 0)
  invFun q := ⟨!₂[max q.2 0, q.1], by
    simp only [Fin.isValue, Matrix.cons_val_zero, le_sup_right]⟩
  source := univ
  target := {q | 0 ≤ q.2}
  map_source' y _ := y.2
  map_target' _ _ := mem_univ _
  left_inv' y _ := by
    ext i
    fin_cases i
    · simp only [Fin.isValue, max_eq_left y.2, Fin.zero_eta, Matrix.cons_val_zero]
    · simp only [Fin.isValue, max_eq_left y.2, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
  right_inv' q hq := by
    simp only [max_eq_left (show 0 ≤ q.2 from hq), Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Prod.mk.eta]
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := Continuous.continuousOn (by
    refine Continuous.subtype_mk ?_ _
    fun_prop)

/-- The half-plane `{x | 0 ≤ x₀}` carries a Morse–Smale foliation: the foliation by the lines
perpendicular to the boundary, with no singular points and the Lebesgue transverse measure. The
source (Fock–Goncharov §14.2, p. 204) exhibits no particular example, so this is the smallest
genuine instance: a non-empty surface with boundary, uncountably many leaves (`halfPlaneMorseSmale_exists_leaves_ne`), the transverse measure positive on every open transversal.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §14.2,
unnumbered (p. 204). -/
noncomputable def halfPlaneMorseSmale : MorseSmaleFoliation (EuclideanHalfSpace 2) :=
  {  singularPoints := ∅
     singularPoints_subset := fun p hp => absurd hp (Finset.notMem_empty p)
     foliation := perpendicularFoliation
     support_eq := rfl
     transverseMeasure :=
       { measure := fun _ => MeasureTheory.volume
         measure_compl := by
           rintro ⟨φ, rfl⟩
           simp only [perpendicularFoliation, Homeomorph.toOpenPartialHomeomorph_source,
             Homeomorph.toOpenPartialHomeomorph_apply, univ_inter,
             image_univ_of_surjective (Homeomorph.surjective _), image_univ, Prod.range_snd,
             compl_univ, MeasureTheory.measure_empty]
         measure_lt_top := fun _ _ hK _ => hK.measure_lt_top
         measure_image_eq := by
           rintro ⟨φ, rfl⟩ ⟨ψ, rfl⟩ P -
           rfl }
     transverseMeasure_pos := by
       rintro ⟨φ, rfl⟩ V hV hne
       simp only [Homeomorph.toOpenPartialHomeomorph_target, image_univ, Prod.range_snd,
         inter_univ] at hne ⊢
       exact hV.measure_pos _ hne
     transverse_boundary := fun x _ => ⟨halfPlaneBoundaryChart, mem_univ x, isOpen_univ, rfl,
       fun y _ => (mem_boundary_halfPlane_iff y).symm, fun y _ => Finset.notMem_empty y, by
         rintro φ rfl y - -
         exact Eventually.of_forall fun z =>
           ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩⟩
     winding_neg := fun p hp => absurd hp (Finset.notMem_empty p) }

/-- The half-plane carries a Morse–Smale foliation (the model `halfPlaneMorseSmale`). -/
theorem nonempty_morseSmaleFoliation_halfPlane :
    Nonempty (MorseSmaleFoliation (EuclideanHalfSpace 2)) :=
  ⟨halfPlaneMorseSmale⟩

/-- Non-instance exercising (ii): no Morse–Smale foliation of the half-plane has as leaves the
lines parallel to the boundary (the vertical half-line of a boundary chart would lie in one leaf,
at constant height `c > 0`, yet reach the boundary). -/
theorem not_exists_morseSmaleFoliation_halfPlane_parallel :
    ¬ ∃ F : MorseSmaleFoliation (EuclideanHalfSpace 2), F.foliation.leaves =
      {ℓ | ∃ c : ℝ, 0 < c ∧ ℓ = {x | (x.1.1 : EuclideanSpace ℝ (Fin 2)) 0 = c}} := by
  rintro ⟨F, hF⟩
  have hplaque : ∀ φ ∈ F.foliation.atlas, ∀ y z, y ∈ φ.source → z ∈ φ.source →
      (φ y).2 = (φ z).2 → z.1.1 0 = y.1.1 0 := by
    intro φ hφ y z hy hz h
    have hl : {x | Relation.EqvGen F.foliation.SamePlaque y x} ∈ F.foliation.leaves :=
      ⟨y, F.support_eq ▸ mem_univ y, rfl⟩
    rw [hF] at hl
    obtain ⟨c, -, hc⟩ := hl
    have h1 : y ∈ {x | Relation.EqvGen F.foliation.SamePlaque y x} := Relation.EqvGen.refl y
    have h2 : z ∈ {x | Relation.EqvGen F.foliation.SamePlaque y x} :=
      Relation.EqvGen.rel _ _ ⟨φ, hφ, ⟨F.support_eq ▸ mem_univ y, hy⟩,
        ⟨F.support_eq ▸ mem_univ z, hz⟩, h⟩
    rw [hc] at h1 h2
    exact h2.trans h1.symm
  let x0 : EuclideanHalfSpace 2 := ⟨0, le_rfl⟩
  obtain ⟨ψ, -, -, htarget, hbdy, hsing, hcompat⟩ :=
    F.transverse_boundary x0 ((mem_boundary_halfPlane_iff x0).2 rfl)
  let a := (ψ x0).1
  let γ : ℝ → EuclideanHalfSpace 2 := fun s => ψ.symm (a, s)
  have hmem : ∀ s, 0 ≤ s → (a, s) ∈ ψ.target := fun s hs => htarget ▸ hs
  have hγsrc : ∀ s, 0 ≤ s → γ s ∈ ψ.source := fun s hs => ψ.map_target (hmem s hs)
  have hψγ : ∀ s, 0 ≤ s → ψ (γ s) = (a, s) := fun s hs => ψ.right_inv (hmem s hs)
  have hγcont : ContinuousOn γ (Ici 0) :=
    ψ.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) fun s hs => hmem s hs
  let h : ℝ → ℝ := fun s => (γ s).1 0
  have hc0 : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 := by fun_prop
  have hcont : ContinuousOn h (Icc 0 1) := (hc0.comp_continuousOn hγcont).mono Icc_subset_Ici_self
  have hint : ∀ s, 0 < s → γ s ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := fun s hs => by
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (γ s) with hi | hb
    · exact hi
    · have := (hbdy _ (hγsrc s hs.le)).2 hb
      rw [hψγ s hs.le] at this
      exact absurd this hs.ne'
  have h0 : h 0 = 0 :=
    (mem_boundary_halfPlane_iff _).1 ((hbdy _ (hγsrc 0 le_rfl)).1 (by rw [hψγ 0 le_rfl]))
  have h1 : 0 < h 1 := (mem_interior_halfPlane_iff _).1 (hint 1 one_pos)
  have hloc : ∀ t, 0 < t → ∀ᶠ s in 𝓝 t, h s = h t := by
    intro t ht
    let R : Set (EuclideanHalfSpace 2) :=
      {x | x ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ∧ x ∉ F.singularPoints}
    let yt : {x : EuclideanHalfSpace 2 //
        x ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ∧ x ∉ F.singularPoints} :=
      ⟨γ t, hint t ht, hsing _ (hγsrc t ht.le)⟩
    obtain ⟨φ, hφ, hyφ⟩ := F.foliation.exists_mem_source yt (F.support_eq ▸ mem_univ _)
    have hev : ∀ᶠ z : {x : EuclideanHalfSpace 2 //
        x ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ∧ x ∉ F.singularPoints} in 𝓝 yt,
        (ψ z.1).1 = a → z.1.1 0 = h t := by
      filter_upwards [hcompat φ hφ yt hyφ (hγsrc t ht.le), φ.open_source.mem_nhds hyφ]
        with z hz hzφ hza
      refine hplaque φ hφ yt z hyφ hzφ (hz.2 ?_).symm
      rw [hza]
      exact (congrArg Prod.fst (hψγ t ht.le)).symm
    have htend : Tendsto γ (𝓝 t) (𝓝[R] (γ t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hγcont.continuousAt (Ici_mem_nhds ht)).tendsto, by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ⟨hint s hs, hsing _ (hγsrc s hs.le)⟩⟩
    filter_upwards [htend.eventually
      ((eventually_nhds_subtype_iff R yt (fun x => (ψ x).1 = a → x.1 0 = h t)).1 hev),
      Ioi_mem_nhds ht] with s hs hs0
    exact hs (by rw [hψγ s hs0.le])
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) zero_lt_one hcont
    fun t ht => (hasDerivAt_const t (h t)).congr_of_eventuallyEq (hloc t ht.1)
  rw [h0, sub_zero, sub_zero, div_one] at hc'
  linarith

/-- The regular point `(1, c)` of the half-plane. -/
def regPt (c : ℝ) : HalfPlaneReg :=
  ⟨⟨!₂[1, c], by simp only [Fin.isValue, Matrix.cons_val_zero, zero_le_one]⟩,
    (mem_interior_halfPlane_iff _).2
      (by simp only [Fin.isValue, Matrix.cons_val_zero, zero_lt_one]),
    Finset.notMem_empty _⟩

lemma regPt_snd (c : ℝ) : (regPt c).1.1 1 = c := by
  simp only [regPt, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Two points on a common plaque of the perpendicular foliation have the same coordinate `x₁`. -/
lemma perpendicularFoliation_samePlaque {x y : HalfPlaneReg}
    (h : perpendicularFoliation.SamePlaque x y) : x.1.1 1 = y.1.1 1 := by
  obtain ⟨φ, rfl, -, -, hxy⟩ := h
  exact congrFun hxy 0

/-- Two points on a common leaf of the perpendicular foliation have the same coordinate `x₁`. -/
lemma perpendicularFoliation_eqvGen {x y : HalfPlaneReg}
    (h : Relation.EqvGen perpendicularFoliation.SamePlaque x y) : x.1.1 1 = y.1.1 1 := by
  induction h with
  | rel _ _ h => exact perpendicularFoliation_samePlaque h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The foliation of the model is the perpendicular foliation. -/
theorem halfPlaneMorseSmale_foliation : halfPlaneMorseSmale.foliation = perpendicularFoliation :=
  rfl

/-- The model has no singular points. -/
theorem halfPlaneMorseSmale_singularPoints : halfPlaneMorseSmale.singularPoints = ∅ := rfl

/-- Test (non-degeneracy): the regular points `(1, 0)` and `(1, 1)` of the half-plane lie on
different leaves of the model (the perpendicular lines `x₁ = 0` and `x₁ = 1`), so the foliation
has at least two leaves. -/
theorem halfPlaneMorseSmale_exists_leaves_ne :
    ∃ ℓ₁ ∈ halfPlaneMorseSmale.foliation.leaves, ∃ ℓ₂ ∈ halfPlaneMorseSmale.foliation.leaves,
      ℓ₁ ≠ ℓ₂ := by
  rw [halfPlaneMorseSmale_foliation]
  refine ⟨_, ⟨regPt 0, mem_univ _, rfl⟩, _, ⟨regPt 1, mem_univ _, rfl⟩, fun h => ?_⟩
  have h1 : Relation.EqvGen perpendicularFoliation.SamePlaque (regPt 0) (regPt 1) :=
    (Set.ext_iff.1 h (regPt 1)).2 (Relation.EqvGen.refl _)
  have h01 := perpendicularFoliation_eqvGen h1
  rw [regPt_snd, regPt_snd] at h01
  exact zero_ne_one h01

/-- Test (non-degeneracy): the model's surface has a boundary point and a regular interior
point, so both conditions (ii) and (i) of the definition bite. -/
theorem halfPlaneMorseSmale_exists_boundary_interior :
    (∃ x : EuclideanHalfSpace 2, x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ∧
      ∃ x : EuclideanHalfSpace 2, x ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ∧
        x ∉ halfPlaneMorseSmale.singularPoints :=
  ⟨⟨⟨0, le_rfl⟩, (mem_boundary_halfPlane_iff _).2 rfl⟩,
    (regPt 0).1, (regPt 0).2.1, Finset.notMem_empty _⟩

end MorseSmaleSanity

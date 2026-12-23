/-
The net of the symmetric squares of half-densities.
-/
import Canon.Lemmas.FurtherNotions.FockNet.Operators

/-!
# A net that is not strongly additive

The symmetric square of a real Hilbert space has a total family of squares, one for each vector,
and the inner product of two of them is the square of the inner product. The square of an
orthogonal sum is larger than the sum of the squares. So the operators on the Fock spaces of the
symmetric squares of the half-densities of intervals form a net in which two halves of an interval
do not generate its algebra.

## Main definitions

* `ConformalNet.SquareNet.SymmetricSquare`: the symmetric square of a real Hilbert space.
* `ConformalNet.SquareNet.net`: the net.

## Main results

* `ConformalNet.SquareNet.not_isGeneratedBy`: strong additivity fails for the two halves of an
  interval.
-/

open ConformalNet Filter GroupVonNeumann Interval Topology VonNeumannAlgebra FurtherNotions.FockNet
open PairNet (orient)
open SmallNets (reverses)
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet.SquareNet

section Square

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The square of the inner product, as a kernel of operators on the line. -/
def kernel : Matrix H H (ℝ →L[ℝ] ℝ) := .of fun x y => ⟪x, y⟫_ℝ ^ 2 • 1

instance : Fact (kernel H).PosSemidef := by
  refine ⟨((RKHS.posSemidef_tfae (K := kernel H)).out 0 2).2 ?_⟩
  refine ⟨?_, fun f => ?_⟩
  · ext x y
    simp [kernel, Matrix.conjTranspose_apply, real_inner_comm]
  · refine ((posSemidef_inner_pow (H := H) 2).2 f).trans_eq ?_
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp [kernel, real_inner_comm]
    ring

/-- The symmetric square of a real Hilbert space. -/
abbrev SymmetricSquare : Type := RKHS.OfKernel (kernel H)

variable {H}

/-- The square of a vector. -/
def square (f : H) : SymmetricSquare H := RKHS.kerFun (SymmetricSquare H) f 1

/-- The inner product of two squares is the square of the inner product. -/
theorem inner_square (f g : H) : ⟪square f, square g⟫_ℝ = ⟪f, g⟫_ℝ ^ 2 := by
  refine (RKHS.kernel_inner (SymmetricSquare H) g f 1 1).symm.trans ?_
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp [kernel, real_inner_comm]

/-- The squares are total. -/
theorem dense_span_square :
    Dense (Submodule.span ℝ (Set.range (square : H → SymmetricSquare H)) :
      Set (SymmetricSquare H)) := by
  refine (Submodule.dense_iff_topologicalClosure_eq_top.2
    (RKHS.kerFun_dense (SymmetricSquare H))).mono (Submodule.span_le.2 ?_)
  rintro _ ⟨x, v, rfl⟩
  rw [← mul_one v, ← smul_eq_mul, map_smul]
  exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)

/-- Operators that agree at all squares are equal. -/
theorem ext_square {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : SymmetricSquare H →L[ℝ] E} (h : ∀ f, S (square f) = T (square f)) : S = T :=
  ContinuousLinearMap.ext_on dense_span_square (by rintro _ ⟨f, rfl⟩; exact h f)

/-- A family of vectors with the inner products of the squares gives an isometry. -/
theorem exists_isometry {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : H → E) (h : ∀ f g, ⟪b f, b g⟫_ℝ = ⟪f, g⟫_ℝ ^ 2) :
    ∃ T : SymmetricSquare H →ₗᵢ[ℝ] E, ∀ f, T (square f) = b f := by
  classical
  let e := Finsupp.linearCombination ℝ (square : H → SymmetricSquare H)
  let f := Finsupp.linearCombination ℝ b
  have hd : DenseRange e := by
    show Dense (Set.range e)
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact dense_span_square
  have hn : ∀ x, ‖f x‖ = ‖e x‖ := fun x => by
    rw [@norm_eq_sqrt_re_inner ℝ, @norm_eq_sqrt_re_inner ℝ]
    congr 2
    simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h, inner_square]
  have hle : ∀ x, ‖f x‖ ≤ 1 * ‖e x‖ := fun x => by rw [one_mul, hn]
  refine ⟨⟨(f.extendOfNorm e).toLinearMap, fun x => ?_⟩, fun i => ?_⟩
  · refine hd.induction_on x (isClosed_eq (f.extendOfNorm e).continuous.norm continuous_norm)
      fun y => ?_
    show ‖f.extendOfNorm e (e y)‖ = _
    rw [LinearMap.extendOfNorm_eq hd ⟨1, hle⟩, hn]
  · show f.extendOfNorm e (square i) = b i
    have hi := LinearMap.extendOfNorm_eq hd ⟨1, hle⟩ (Finsupp.single i (1 : ℝ))
    simpa [e, f, Finsupp.linearCombination_single] using hi

variable {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup L]
  [InnerProductSpace ℝ L]

/-- An isometry gives an isometry of the symmetric squares. -/
theorem exists_squareMap (V : H →ₗᵢ[ℝ] L) :
    ∃ T : SymmetricSquare H →ₗᵢ[ℝ] SymmetricSquare L, ∀ f, T (square f) = square (V f) :=
  exists_isometry _ fun f g => by rw [inner_square, V.inner_map_map]

/-- The isometry of the symmetric squares of an isometry. -/
def squareMap (V : H →ₗᵢ[ℝ] L) : SymmetricSquare H →ₗᵢ[ℝ] SymmetricSquare L :=
  (exists_squareMap V).choose

/-- It takes the square of a vector to the square of its image. -/
theorem squareMap_square (V : H →ₗᵢ[ℝ] L) (f : H) : squareMap V (square f) = square (V f) :=
  (exists_squareMap V).choose_spec f

/-- Isometries that agree at all squares are equal. -/
theorem ext_isometry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : SymmetricSquare H →ₗᵢ[ℝ] E} (h : ∀ f, S (square f) = T (square f)) : S = T :=
  LinearIsometry.ext fun x => DFunLike.congr_fun
    (ext_square (S := S.toContinuousLinearMap) (T := T.toContinuousLinearMap) h) x

/-- The identity gives the identity. -/
theorem squareMap_id : squareMap (LinearIsometry.id : H →ₗᵢ[ℝ] H) = LinearIsometry.id :=
  ext_isometry (squareMap_square _)

/-- Composites go to composites. -/
theorem squareMap_comp (V : K →ₗᵢ[ℝ] L) (W : H →ₗᵢ[ℝ] K) :
    squareMap (V.comp W) = (squareMap V).comp (squareMap W) :=
  ext_isometry fun f => (squareMap_square _ f).trans <| by
    show _ = squareMap V (squareMap W (square f))
    rw [squareMap_square, squareMap_square]
    rfl

end Square

/-! ### The net -/

variable {I J K : Interval}

/-- The symmetric square of the half-densities of an interval. -/
abbrev Pairs (I : Interval) : Type := SymmetricSquare (Square I)

/-- The isometry of an embedding. -/
def pairs (f : Emb I J) : Pairs I →ₗᵢ[ℝ] Pairs J := squareMap (halfDensity f)

/-- The operators on the Fock space of the symmetric square. -/
abbrev Op (I : Interval) : Type := Fock (Pairs I) →L[ℂ] Fock (Pairs I)

/-- The action of an embedding on operators; a reversing one transposes them as well. -/
def op (f : Emb I J) (x : Op I) : Op J := quant (pairs f) (orient (reverses f) x)

/-- Moving an operator first and transposing it then, if at all, gives the same action. -/
theorem op_eq (f : Emb I J) (x : Op I) : op f x = orient (reverses f) (quant (pairs f) x) := by
  rw [op]
  cases reverses f
  exacts [rfl, quant_transpose _ x]

/-- An embedding that preserves the orientation moves operators and does not transpose them. -/
theorem op_of_isPreserving {f : Emb I J} (hf : f.IsPreserving) (x : Op I) :
    op f x = quant (pairs f) x := by
  rw [op, SmallNets.reverses_eq_false hf]
  rfl

/-- An embedding that reverses the orientation transposes operators before it moves them. -/
theorem op_of_not_isPreserving {f : Emb I J} (hf : ¬ f.IsPreserving) (x : Op I) :
    op f x = quant (pairs f) (transpose (EllTwo.conj _) x) := by
  rw [op, SmallNets.reverses_eq_true hf]
  rfl

/-- The identity acts as the identity. -/
theorem op_id (x : Op I) : op (Emb.id I) x = x := by
  rw [op_of_isPreserving Emb.isPreserving_id, pairs, halfDensity_id, squareMap_id, quant_id]

/-- A composite acts as the composite. -/
theorem op_comp (g : Emb J K) (f : Emb I J) (x : Op I) : op (g.comp f) x = op g (op f x) := by
  rw [op_eq f, op, op, orient_orient, ← SmallNets.reverses_comp, pairs, halfDensity_comp,
    squareMap_comp, quant_comp]
  cases reverses (g.comp f)
  exacts [rfl, congrArg _ (quant_transpose _ x)]

/-- The unit is preserved. -/
theorem op_one (f : Emb I J) : op f 1 = 1 := by
  rw [op]
  cases reverses f
  · exact map_one (quant _)
  · exact (congrArg (quant _) (transpose_one EllTwo.conj_conj)).trans (map_one (quant _))

/-- Adjoints are preserved. -/
theorem op_star (f : Emb I J) (x : Op I) : op f (star x) = star (op f x) := by
  rw [op, op, ← map_star]
  cases reverses f
  · rfl
  · exact congrArg (quant _) (transpose_star EllTwo.conj_conj x)

/-- The action is injective. -/
theorem op_injective (f : Emb I J) : Function.Injective (op f) := fun x y h => by
  have h' := congrArg (orient (reverses f)) (quant_injective _ h)
  rw [orient_orient, orient_orient, Bool.xor_self] at h'
  exact h'

/-- The action of an embedding that preserves the orientation respects products. -/
theorem op_mul {f : Emb I J} (hf : f.IsPreserving) (x y : Op I) :
    op f (x * y) = op f x * op f y := by
  rw [op_of_isPreserving hf, op_of_isPreserving hf, op_of_isPreserving hf, map_mul]

/-- The action of an embedding that reverses the orientation reverses the order in products. -/
theorem op_mul_rev {f : Emb I J} (hf : ¬ f.IsPreserving) (x y : Op I) :
    op f (x * y) = op f y * op f x := by
  rw [op_of_not_isPreserving hf, op_of_not_isPreserving hf, op_of_not_isPreserving hf,
    transpose_mul EllTwo.conj_conj, map_mul]

/-- The action is normal. -/
theorem isNormalMap_op (f : Emb I J) :
    IsNormalMap fun x : (allOperators (Fock (Pairs I))).toStarSubalgebra => op f x.1 := by
  simp only [op_eq]
  have h := isNormalMap_quant (pairs f) (allOperators (Fock (Pairs I)))
  cases reverses f
  exacts [h, h.transpose EllTwo.conj_conj]

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The algebra of an interval. -/
def alg (I : Interval) : VonNeumannAlgCat.{0} :=
  { space := Fock (Pairs I), alg := allOperators (Fock (Pairs I)) }

/-- The map of an embedding. -/
def map (f : Emb I J) : (alg I).Elements →ₗ[ℂ] (alg J).Elements where
  toFun x := ⟨op f x.1, mem_allOperators _⟩
  map_add' x y := Subtype.ext
    ((congrArg (quant _) (map_add (orient (reverses f)) x.1 y.1)).trans (map_add (quant _) _ _))
  map_smul' c x := Subtype.ext
    ((congrArg (quant _) (map_smul (orient (reverses f)) c x.1)).trans (map_smul (quant _) _ _))

/-- **The net of the symmetric squares.** -/
def net : Net where
  alg := alg
  map := map
  map_one f := Subtype.ext (op_one f)
  map_star f x := Subtype.ext (op_star f x.1)
  map_mul _ hf x y := Subtype.ext (op_mul hf x.1 y.1)
  map_mul_rev _ hf x y := Subtype.ext (op_mul_rev hf x.1 y.1)
  map_normal := isNormalMap_op
  map_injective f _ _ h := Subtype.ext (op_injective f (congrArg Subtype.val h))
  map_id _ x := Subtype.ext (op_id x.1)
  map_comp g f x := Subtype.ext (op_comp g f x.1)

/-! ### Two halves do not generate everything -/

/-- An interval has nonzero half-densities. -/
theorem exists_square_ne_zero (J : Interval) : ∃ k : Square J, k ≠ 0 := by
  have hm : (J.lo + J.hi) / 2 < J.hi := by linarith [J.lt]
  let I : Interval := ⟨J.lo, (J.lo + J.hi) / 2, by linarith [J.lt]⟩
  obtain ⟨k, hk, -⟩ := exists_ne_zero (Emb.incl (I := I) (J := J) le_rfl hm.le) fun h =>
    hm.not_ge ((show (Emb.incl (I := I) (J := J) le_rfl hm.le).range =
      Set.Icc J.lo ((J.lo + J.hi) / 2) from Subtype.range_coe) ▸ h ▸ J.hi_mem).2
  exact ⟨k, hk⟩

/-- Two subintervals with disjoint interiors leave a direction of the symmetric square free. -/
theorem exists_orthogonal (f : Emb I K) (g : Emb J K)
    (h : Disjoint (interior f.range) (interior g.range)) :
    ∃ k : Pairs K, ‖k‖ = 1 ∧ (∀ x, ⟪pairs f x, k⟫_ℝ = 0) ∧ ∀ y, ⟪pairs g y, k⟫_ℝ = 0 := by
  obtain ⟨u, hu⟩ := exists_square_ne_zero I
  obtain ⟨v, hv⟩ := exists_square_ne_zero J
  set p := halfDensity f u
  set q := halfDensity g v
  have hpq : ∀ a b, ⟪halfDensity f a, halfDensity g b⟫_ℝ = 0 := inner_halfDensity f g h
  have hqp : ∀ a b, ⟪halfDensity g b, halfDensity f a⟫_ℝ = 0 := fun a b => by
    rw [real_inner_comm, hpq]
  set k := square (p + q) - square p - square q with hk
  have h0 : k ≠ 0 := fun hk0 => by
    have h1 : ⟪square (p + q), k⟫_ℝ = 0 := by rw [hk0, inner_zero_right]
    have hp : ⟪p, p⟫_ℝ ≠ 0 := fun e => hu ((halfDensity f).injective
      ((inner_self_eq_zero.1 e).trans (map_zero _).symm))
    have hq : ⟪q, q⟫_ℝ ≠ 0 := fun e => hv ((halfDensity g).injective
      ((inner_self_eq_zero.1 e).trans (map_zero _).symm))
    have e1 : ⟪p, q⟫_ℝ = 0 := hpq u v
    have e2 : ⟪q, p⟫_ℝ = 0 := hqp u v
    simp only [hk, inner_sub_right, inner_square, inner_add_left, inner_add_right, e1, e2] at h1
    exact mul_ne_zero hp hq (by linarith)
  have hf : ∀ x, ⟪pairs f x, k⟫_ℝ = 0 := fun x => by
    have := ext_square (S := (innerSL ℝ k).comp (pairs f).toContinuousLinearMap) (T := 0) fun a => by
      show ⟪k, squareMap (halfDensity f) (square a)⟫_ℝ = 0
      rw [squareMap_square]
      have e1 : ⟪q, halfDensity f a⟫_ℝ = 0 := hqp a v
      simp only [hk, inner_sub_left, inner_square, inner_add_left, e1]
      ring
    exact (real_inner_comm _ _).trans (DFunLike.congr_fun this x)
  have hg : ∀ y, ⟪pairs g y, k⟫_ℝ = 0 := fun y => by
    have := ext_square (S := (innerSL ℝ k).comp (pairs g).toContinuousLinearMap) (T := 0) fun b => by
      show ⟪k, squareMap (halfDensity g) (square b)⟫_ℝ = 0
      rw [squareMap_square]
      have e1 : ⟪p, halfDensity g b⟫_ℝ = 0 := hpq u b
      simp only [hk, inner_sub_left, inner_square, inner_add_left, e1]
      ring
    exact (real_inner_comm _ _).trans (DFunLike.congr_fun this y)
  refine ⟨‖k‖⁻¹ • k, ?_, fun x => ?_, fun y => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · rw [inner_smul_right, hf, mul_zero]
  · rw [inner_smul_right, hg, mul_zero]

/-- The projection onto the vacuum of a line is not a scalar. -/
theorem rankOne_ne_smul_one (c : ℂ) :
    (InnerProductSpace.rankOne ℂ (exponential 0) (exponential 0) : Fock ℝ →L[ℂ] Fock ℝ) ≠
      c • 1 := fun hP => by
  have e : ∀ r : ℝ, (1 : ℂ) = c * Real.exp ⟪r, r⟫_ℝ := fun r => by
    have h := congrArg (fun T : Fock ℝ →L[ℂ] Fock ℝ => ⟪exponential r, T (exponential r)⟫_ℂ) hP
    have hr : (c • (1 : Fock ℝ →L[ℂ] Fock ℝ)) (exponential r) = c • exponential r := rfl
    simpa only [InnerProductSpace.rankOne_apply, hr, inner_smul_right, inner_exponential,
      inner_zero_left, inner_zero_right, Real.exp_zero, Complex.ofReal_one, mul_one] using h
  have h0 := e 0
  have h1 := e 1
  rw [inner_zero_left, Real.exp_zero, Complex.ofReal_one, mul_one] at h0
  rw [← h0, one_mul] at h1
  have h2 := (Real.exp_eq_one_iff ⟪(1 : ℝ), 1⟫_ℝ).1 (by exact_mod_cast h1.symm)
  exact one_ne_zero (inner_self_eq_zero.1 h2)

/-- **Strong additivity fails**: the algebras of two subintervals with disjoint interiors do not
generate that of the interval. -/
theorem not_isGeneratedBy (f : Emb I K) (g : Emb J K)
    (h : Disjoint (interior f.range) (interior g.range)) :
    ¬ (net.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (net.map f x).1) ∪ Set.range (fun y => (net.map g y).1)) := fun hg => by
  obtain ⟨k, hk, h1, h2⟩ := exists_orthogonal f g h
  let W : ℝ →ₗᵢ[ℝ] Pairs K := LinearIsometry.toSpanSingleton ℝ (Pairs K) hk
  have o1 : ∀ x c, ⟪pairs f x, W c⟫_ℝ = 0 := fun x c => by
    rw [LinearIsometry.toSpanSingleton_apply, inner_smul_right, h1, mul_zero]
  have o2 : ∀ y c, ⟪pairs g y, W c⟫_ℝ = 0 := fun y c => by
    rw [LinearIsometry.toSpanSingleton_apply, inner_smul_right, h2, mul_zero]
  let S : Set (Op K) := Set.range (quant W)
  have hS : ∀ z ∈ S, star z ∈ S := by
    rintro _ ⟨y, rfl⟩
    exact ⟨star y, map_star _ _⟩
  have hQ := hg.2 (show _ ⊆ (ofCommutant S : Set (Op K)) from ?_)
  · obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_rankOne
      (quant W (InnerProductSpace.rankOne ℂ (exponential 0) (exponential 0))) fun u v =>
        ((mem_ofCommutant_of_star_mem hS).1 (hQ (mem_allOperators _)) _ ⟨_, rfl⟩).symm
    refine rankOne_ne_smul_one c (quant_injective W (hc.trans ?_))
    exact ((map_smul (quant W) c 1).trans (congrArg (c • ·) (map_one (quant W)))).symm
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · refine (mem_ofCommutant_of_star_mem hS).2 ?_
      rintro _ ⟨w, rfl⟩
      exact (quant_commute (pairs f) W o1 _ w).symm
    · refine (mem_ofCommutant_of_star_mem hS).2 ?_
      rintro _ ⟨w, rfl⟩
      exact (quant_commute (pairs g) W o2 _ w).symm

end ConformalNet.SquareNet

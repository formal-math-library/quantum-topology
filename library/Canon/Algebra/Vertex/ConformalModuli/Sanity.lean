import Canon.Algebra.Vertex.ConformalModuli
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Covariance
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Duality
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.GaussianLine
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.TwoPoint
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Variation
import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Powers
import Canon.Lemmas.ComplementaryLemmas.RadialQuantization.Realise
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

namespace ConformalModuliSanity

open Filter MeasureTheory Topology CFT VirasoroAlgebra ComplementaryLemmas

/-- The trivial `Vir × Vir`-module `ℂ`. -/
abbrev TrivH : Type := TrivialLieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) ℂ

lemma toEnd_trivH (x : VirasoroAlgebra × VirasoroAlgebra) :
    LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) TrivH x = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LieModule.toEnd_apply_apply, LinearMap.zero_apply]
  exact trivial_lie_zero _ _ _ _

/-- The identity field `1` (the mode `z⁰ z̄⁰` only) on the trivial module. -/
def identityField : ℝ → ℝ → Module.End ℂ TrivH := fun a b => if a = 0 ∧ b = 0 then 1 else 0

/-- On the trivial representation every marginal operator vanishes (a nonzero field there has
weights `(0, 0)`).
Catalogue: qt-def-marginal-operator-weight-1-1-primary-field. -/
theorem eq_zero_of_isMarginalOperator_trivial (ψ : ℝ → ℝ → Module.End ℂ TrivH)
    (h : IsMarginalOperator ψ) : ψ = 0 := by
  have h : IsPrimaryField ψ 1 1 := h
  have key : ∀ (m : ℤ) (a b : ℝ), ((a - m + 1 * (m + 1) : ℝ) : ℂ) • ψ (a - m) b = 0 := by
    intro m a b
    have := (h m a b).1
    simp only [toEnd_trivH, zero_mul, mul_zero, sub_zero] at this
    exact this.symm
  funext a b
  by_cases ha : a = -1
  · have := key 1 0 b
    subst ha
    norm_num at this
    simpa using this
  · have := key 0 a b
    have hne : ((a + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast fun h' => ha (by linarith)
    simp only [Int.cast_zero, sub_zero, zero_add, one_mul] at this
    rcases smul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact h'

/-- The identity field on the trivial module is primary of weights `(0, 0)` but not marginal.
Catalogue: qt-def-marginal-operator-weight-1-1-primary-field. -/
theorem identityField_primary_not_marginal :
    IsPrimaryField identityField 0 0 ∧ ¬ IsMarginalOperator identityField := by
  refine ⟨fun m a b => ?_, fun h => ?_⟩
  · simp only [toEnd_trivH, zero_mul, mul_zero, sub_self, mul_zero, add_zero, identityField]
    constructor
    · by_cases h1 : a - m = 0 ∧ b = 0
      · simp [h1.1]
      · simp [h1]
    · by_cases h1 : a = 0 ∧ b - m = 0
      · simp [h1.2]
      · simp [h1]
  · have h0 := congrFun (congrFun (eq_zero_of_isMarginalOperator_trivial _ h) 0) 0
    have h1 := LinearMap.congr_fun h0 (1 : ℂ)
    simp only [identityField, and_self, if_true, Pi.zero_apply] at h1
    exact absurd h1 (one_ne_zero (α := ℂ))

/-- Two-point functions `δᵢⱼ / |z - w|⁴` have the identity Zamolodchikov metric (orthonormal).
Catalogue: qt-def-zamolodchikov-metric. -/
theorem zamolodchikovMetric_orthonormal :
    zamolodchikovMetric (fun (i j : Fin 2) (z w : ℂ) =>
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j / ((‖z - w‖ ^ 4 : ℝ) : ℂ)) = 1 := by
  have hex : ∃ G, HasZamolodchikovMetric (fun (i j : Fin 2) (z w : ℂ) =>
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j / ((‖z - w‖ ^ 4 : ℝ) : ℂ)) G :=
    ⟨1, fun _ _ _ _ _ _ _ => rfl⟩
  rw [zamolodchikovMetric, dif_pos hex]
  ext i j
  have := hex.choose_spec i j 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this
  exact this.symm

/-- Two-point functions `1 / |z - w|²` (weights `(½, ½)`) have no Zamolodchikov metric form:
junk `0`.
Catalogue: qt-def-zamolodchikov-metric. -/
theorem zamolodchikovMetric_weight_half :
    zamolodchikovMetric (fun (_ _ : Fin 1) (z w : ℂ) => 1 / ((‖z - w‖ ^ 2 : ℝ) : ℂ)) = 0 := by
  rw [zamolodchikovMetric, dif_neg]
  rintro ⟨G, hG⟩
  have h1 := hG 0 0 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hG 0 0 3 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  rw [← h1] at h2
  norm_num at h2

/-- The scalar theory on `H = ℂ`: vacuum `1`, the field `i` at `z` acting by the number `s i z`. -/
def scalarTheory {Φ : Type*} (s : Φ → ℂ → ℂ) : RadialQuantization Φ ℂ where
  vacuum := 1
  norm_vacuum := norm_one
  op i z := algebraMap ℂ (Module.End ℂ ℂ) (s i z)
  corr l := (l.map fun p => s p.1 p.2).prod
  corr_eq l _ _ := by
    have key : ∀ L : List (Φ × ℂ), (L.map fun p => algebraMap ℂ (Module.End ℂ ℂ) (s p.1 p.2)).prod =
        algebraMap ℂ (Module.End ℂ ℂ) (L.map fun p => s p.1 p.2).prod := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih => simp [ih]
    rw [RCLike.inner_apply', map_one, one_mul, key, Module.algebraMap_end_apply, smul_eq_mul,
      mul_one]
    exact ((List.mergeSort_perm l _).map fun p : Φ × ℂ => s p.1 p.2).prod_eq.symm

/-- Scalar theories whose fields are constants are conformal: the weights are zero. -/
theorem isConformal_scalar {Φ : Type*} (s : Φ → ℂ) : IsConformal (scalarTheory fun i _ => s i) := by
  refine ⟨0, fun φ => ⟨0, by simp⟩, fun g l _ _ => ?_⟩
  simp [transformedCorr, conformalFactor, scalarTheory, moveInsertions, Function.comp_def]

/-- The theory with the one-point function `|z|` is not conformal: it is not even invariant under
translations. -/
theorem not_isConformal_norm : ¬IsConformal (scalarTheory fun (_ : Unit) z => (‖z‖ : ℂ)) := by
  rintro ⟨w, -, h⟩
  have h1 := h ⟨!![1, 1; 0, 1], by simp⟩ [((), 1)] (by simp [IsConfiguration])
    (by norm_num [IsConfiguration, moveInsertions])
  norm_num [transformedCorr, conformalFactor, scalarTheory, moveInsertions] at h1

/-- A field acting by a nonzero constant `c` (for `c = 1`, the identity) is not exactly marginal:
its two-point function `c²` is not of the form `G / |z - w|⁴`.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem not_isExactlyMarginal_const (c : ℂ) (hc : c ≠ 0) :
    ¬ IsExactlyMarginal (scalarTheory fun (_ : Unit) _ => c) () := by
  rintro ⟨Q, hQ0, hQ⟩
  obtain ⟨⟨G, -, hG⟩, -⟩ := hQ.self_of_nhds
  rw [hQ0] at hG
  have h1 := hG () () 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hG () () 3 1 (by norm_num) (by norm_num) (by norm_num)
  simp only [RadialQuantization.twoPoint, scalarTheory, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at h1 h2
  norm_num at h1 h2
  rw [← h1] at h2
  have : c * c = 0 := by linear_combination (16 / 15 : ℂ) * h2
  exact hc (mul_self_eq_zero.mp this)

/-- The zero field is not exactly marginal: its two-point function vanishes, so it has no
nonzero Zamolodchikov metric (a null field is not a weight-`(1, 1)` primary).
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem not_isExactlyMarginal_zero :
    ¬ IsExactlyMarginal (scalarTheory fun (_ : Unit) _ => (0 : ℂ)) () := by
  rintro ⟨Q, hQ0, hQ⟩
  obtain ⟨⟨G, hG0, hG⟩, -⟩ := hQ.self_of_nhds
  rw [hQ0] at hG
  have h1 := hG () () 2 1 (by norm_num) (by norm_num) (by norm_num)
  simp only [RadialQuantization.twoPoint, scalarTheory, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, zero_mul] at h1
  norm_num at h1
  exact hG0 (Matrix.ext fun i j => by cases i; cases j; exact h1.symm)

/-- The finite part is unique. -/
theorem hasFinitePart_unique {F : ℝ → ℂ} {c c' : ℂ} (h : HasFinitePart F c)
    (h' : HasFinitePart F c') : c = c' := by
  obtain ⟨a, s, b, hs, h⟩ := h
  obtain ⟨a', s', b', hs', h'⟩ := h'
  exact PlaneIntegral.constantTerm_unique hs hs' h h'

/-- A limit is the finite part. -/
theorem hasFinitePart_of_tendsto {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F (𝓝[>] 0) (𝓝 c)) :
    HasFinitePart F c :=
  ⟨0, ∅, 0, by simp, by simpa using h⟩

/-- Where the integral of the variation formula converges, no regularisation is needed.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem hasDerivAt_of_hasMarginalVariation {Φ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : ℝ → RadialQuantization Φ H} {ψ : Φ} {g : ℝ}
    (h : HasMarginalVariation Q ψ g) {l : List (Φ × ℂ)} (hl : IsConfiguration l) {I : ℂ}
    (hI : Tendsto (fun δ => ∫ z in truncatedPlane l δ, (Q g).corr ((ψ, z) :: l)) (𝓝[>] 0) (𝓝 I)) :
    HasDerivAt (fun t => (Q t).corr l) (I / Real.pi) g := by
  obtain ⟨D, hD, -, hf⟩ := h l hl
  rwa [hasFinitePart_unique (hasFinitePart_of_tendsto hI) hf,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]

/-- Nothing jumps in a family with the variation formula.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem HasMarginalVariation.continuousAt {Φ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : ℝ → RadialQuantization Φ H} {ψ : Φ} {g : ℝ}
    (h : HasMarginalVariation Q ψ g) {l : List (Φ × ℂ)} (hl : IsConfiguration l) :
    ContinuousAt (fun t => (Q t).corr l) g :=
  (h l hl).choose_spec.1.continuousAt

/-- The curve of scalar theories on `Bool` with `ψ = false` acting by `0` and `φ = true` acting by
`1 + t`: every truncated integral of `⟨ψ(z) O⟩` is `0`, yet `∂_t ⟨φ(1)⟩_t = 1`, so the variation
formula (2.52) fails.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem not_hasMarginalVariation_shift (g : ℝ) :
    ¬ HasMarginalVariation
      (fun t => scalarTheory fun (b : Bool) _ => if b then 1 + (t : ℂ) else 0) false g := by
  intro h
  have hl : IsConfiguration [(true, (1 : ℂ))] := by simp [IsConfiguration]
  have hd := hasDerivAt_of_hasMarginalVariation h hl (I := 0) (by simp [scalarTheory])
  simp only [scalarTheory, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    if_true, zero_div] at hd
  have h1 : HasDerivAt (fun t : ℝ => 1 + (t : ℂ)) 1 g := by
    have h0 : HasDerivAt (fun t : ℝ => ((id t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) g :=
      HasDerivAt.ofReal_comp (hasDerivAt_id g)
    simpa using (hasDerivAt_const_add_iff (1 : ℂ)).mpr h0
  exact one_ne_zero (h1.unique hd)

/-- The one-point configuration `ψ(1)`. -/
def config₁ : {l : List (Unit × ℂ) // IsConfiguration l} := ⟨[((), 1)], by simp [IsConfiguration]⟩

/-- The line of scalar theories whose single field acts by `x ∈ ℝ`. -/
def lineSpace : ModuliSpace ℝ Unit ℂ where
  theory x := scalarTheory fun _ _ => (x : ℂ)
  isConformal _ := isConformal_scalar _
  isInducing := by
    refine IsInducing.of_comp (g := fun F => F config₁) ?_ (continuous_apply _) ?_
    · refine continuous_pi fun l => ?_
      simp only [RadialQuantization.correlators, scalarTheory, List.map_const', List.prod_replicate]
      fun_prop
    · simpa [Function.comp_def, RadialQuantization.correlators, scalarTheory, config₁] using
        Complex.isometry_ofReal.isEmbedding.isInducing
  eq_of_relabel x y σ h := by
    have := h [((), 1)] config₁.2
    simp [scalarTheory] at this
    exact_mod_cast this.symm

/-- In a moduli space, convergence of points is pointwise convergence of the correlators.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem ModuliSpace.tendsto_iff {Φ H M ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace M] (S : ModuliSpace M Φ H) {f : ι → M} {F : Filter ι} {x : M} :
    Tendsto f F (𝓝 x) ↔ ∀ l : {l : List (Φ × ℂ) // IsConfiguration l},
      Tendsto (fun i => (S.theory (f i)).corr l.1) F (𝓝 ((S.theory x).corr l.1)) := by
  rw [S.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- The theory with the one-point function `|z|` is no point of a moduli space.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem ModuliSpace.theory_ne_norm {M : Type*} [TopologicalSpace M] (S : ModuliSpace M Unit ℂ)
    (x : M) : S.theory x ≠ scalarTheory fun _ z => (‖z‖ : ℂ) :=
  fun h => not_isConformal_norm (h ▸ S.isConformal x)

/-- Distinct points of a moduli space carry distinct correlators.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem ModuliSpace.correlators_injective {Φ H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace M] (S : ModuliSpace M Φ H) :
    Function.Injective fun x => (S.theory x).correlators := by
  intro x y h
  refine S.eq_of_relabel x y (Equiv.refl Φ) fun l hl => ?_
  have := congrFun h ⟨l, hl⟩
  simpa [RadialQuantization.correlators] using this.symm

/-- The line of scalar theories is a moduli space (an inhabitant with a non-discrete topology).
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem nonempty_moduliSpace_line : Nonempty (ModuliSpace ℝ Unit ℂ) := ⟨lineSpace⟩

/-- `ℝ` with the discrete topology. -/
def DiscreteLine : Type := ℝ

instance : TopologicalSpace DiscreteLine := ⊥

instance : DiscreteTopology DiscreteLine := ⟨rfl⟩

/-- `ℝ` with the discrete topology, carrying the theories of `lineSpace`, is not a moduli space:
its topology is not the one induced by the correlators.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem not_moduliSpace_discreteLine :
    ¬ ∃ S : ModuliSpace DiscreteLine Unit ℂ, S.theory = lineSpace.theory := by
  rintro ⟨S, hS⟩
  obtain ⟨t, ht, hst⟩ :=
    S.isInducing.isOpen_iff.mp (isOpen_discrete ({(0 : ℝ)} : Set DiscreteLine))
  refine not_isOpen_singleton (0 : ℝ) (lineSpace.isInducing.isOpen_iff.mpr ⟨t, ht, ?_⟩)
  rw [← hS]
  exact hst

/-- The zero variation is an infinitesimal deformation of every conformal theory (the constant
curve; degenerate case).
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem isInfinitesimalDeformation_zero {Φ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q₀ : RadialQuantization Φ H} (h : IsConformal Q₀) :
    IsInfinitesimalDeformation Q₀ 0 := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨fun _ => Q₀, rfl, fun _ => hasDerivAt_const _ _, fun _ => w, fun _ => hw,
    fun g l hl hl' => ?_⟩
  simp only [h g l hl hl', sub_self]
  exact Asymptotics.isLittleO_zero _ _

/-- Only conformal theories have infinitesimal deformations.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem IsInfinitesimalDeformation.isConformal {Φ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q₀ : RadialQuantization Φ H}
    {v : {l : List (Φ × ℂ) // IsConfiguration l} → ℂ} (h : IsInfinitesimalDeformation Q₀ v) :
    IsConformal Q₀ := by
  obtain ⟨Q, rfl, -, w, hw, h⟩ := h
  refine ⟨w 0, hw 0, fun g l hl hl' => sub_eq_zero.1 ?_⟩
  have h1 := ((h g l hl hl').bound one_pos).self_of_nhds
  simpa using h1

/-- An infinitesimal deformation vanishes at the empty configuration: the empty correlator is
`⟨1⟩ = ‖|0⟩‖² = 1` along every curve, so it cannot vary.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem IsInfinitesimalDeformation.apply_nil {Φ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q₀ : RadialQuantization Φ H}
    {v : {l : List (Φ × ℂ) // IsConfiguration l} → ℂ} (h : IsInfinitesimalDeformation Q₀ v) :
    v ⟨[], by simp [IsConfiguration]⟩ = 0 := by
  obtain ⟨Q, -, hQ, -⟩ := h
  have hc : (fun t => (Q t).correlators ⟨[], by simp [IsConfiguration]⟩) = fun _ => 1 := by
    funext t
    rw [RadialQuantization.correlators, (Q t).corr_eq [] (by simp) List.Pairwise.nil]
    simp [inner_self_eq_norm_sq_to_K, (Q t).norm_vacuum]
  have := hQ ⟨[], by simp [IsConfiguration]⟩
  rw [hc] at this
  exact this.unique (hasDerivAt_const _ _)

/-- No field of a scalar theory is exactly marginal: its two-point function `s(z) s(w)` is a
product, never `G / |z - w|⁴` with `G ≠ 0`. -/
lemma not_isExactlyMarginal_scalar {Φ : Type*} (s : Φ → ℂ → ℂ) (ψ : Φ) :
    ¬ IsExactlyMarginal (scalarTheory s) ψ := by
  rintro ⟨Q, hQ0, hQ⟩
  obtain ⟨⟨G, hG0, hG⟩, -⟩ := hQ.self_of_nhds
  rw [hQ0] at hG
  have e : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → ‖z‖ ≠ ‖w‖ →
      s ψ z * s ψ w = G () () / ((‖z - w‖ ^ 4 : ℝ) : ℂ) := by
    intro z w hz hw hzw
    simpa [RadialQuantization.twoPoint, scalarTheory] using hG () () z w hz hw hzw
  have h21 := e 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h31 := e 3 1 (by norm_num) (by norm_num) (by norm_num)
  have h32 := e 3 2 (by norm_num) (by norm_num) (by norm_num)
  have h41 := e 4 1 (by norm_num) (by norm_num) (by norm_num)
  have h42 := e 4 2 (by norm_num) (by norm_num) (by norm_num)
  have h43 := e 4 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h21 h31 h32 h41 h42 h43
  have key : G () () * (G () () / 81) = (G () () / 16) * (G () () / 16) :=
    calc _ = (s ψ 3 * s ψ 2) * (s ψ 4 * s ψ 1) := by rw [h32, h41]
      _ = (s ψ 3 * s ψ 1) * (s ψ 4 * s ψ 2) := by ring
      _ = _ := by rw [h31, h42]
  have hG00 : G () () = 0 := by
    have : G () () * G () () = 0 := by linear_combination (20736 / 175 : ℂ) * key
    exact mul_self_eq_zero.mp this
  exact hG0 (Matrix.ext fun i j => by cases i; cases j; exact hG00)

lemma lineSpace_marginalCount (x : ℝ) : lineSpace.marginalCount x = 0 := by
  refine le_antisymm (iSup₂_le fun n ψ => iSup_le fun ⟨hψ, hdet⟩ => ?_) bot_le
  cases n with
  | zero => exact le_of_eq (by simp)
  | succ n => exact absurd (hψ 0) (not_isExactlyMarginal_scalar _ _)

/-- The Zamolodchikov metric, when it exists, is the one given (read off at `z = 2`, `w = 1`). -/
lemma zamolodchikovMetric_eq {ι : Type*} {F : ι → ι → ℂ → ℂ → ℂ} {G : Matrix ι ι ℂ}
    (h : HasZamolodchikovMetric F G) : zamolodchikovMetric F = G := by
  have hex : ∃ G, HasZamolodchikovMetric F G := ⟨G, h⟩
  rw [zamolodchikovMetric, dif_pos hex]
  ext i j
  have h1 := hex.choose_spec i j 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := h i j 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  exact h1.symm.trans h2

/-- Equal rows of two-point functions give equal rows of the Zamolodchikov metric. -/
lemma zamolodchikovMetric_row_eq {ι : Type*} {F : ι → ι → ℂ → ℂ → ℂ} {i j : ι}
    (hij : F i = F j) : zamolodchikovMetric F i = zamolodchikovMetric F j := by
  rw [zamolodchikovMetric]
  split_ifs with hex
  · have key : ∀ k l, hex.choose k l = F k l 2 1 := fun k l => by
      have := hex.choose_spec k l 2 1 (by norm_num) (by norm_num) (by norm_num)
      norm_num at this
      exact this.symm
    funext l
    rw [key, key, hij]
  · rfl

/-- An exactly marginal field is one independent direction: its `1 × 1` Zamolodchikov metric is
`G ≠ 0`, so the count is at least `1`.
Catalogue: qt-def-multi-critical-point-of-cft-moduli-space. -/
theorem one_le_marginalCount {Φ H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace M] (S : ModuliSpace M Φ H) (x : M) (ψ : Φ)
    (h : IsExactlyMarginal (S.theory x) ψ) : 1 ≤ S.marginalCount x := by
  obtain ⟨Q, hQ0, hQ⟩ := h
  obtain ⟨⟨G, hG0, hG⟩, -⟩ := hQ.self_of_nhds
  rw [hQ0] at hG
  have hG' : HasZamolodchikovMetric ((S.theory x).twoPoint fun _ : Fin 1 => ψ)
      (Matrix.of fun _ _ => G () ()) := fun _ _ z w hz hw hzw => hG () () z w hz hw hzw
  have hne : G () () ≠ 0 := fun h0 => hG0 (Matrix.ext fun i j => by cases i; cases j; exact h0)
  refine le_iSup₂_of_le 1 (fun _ => ψ) (le_iSup_of_le ⟨fun _ => ⟨Q, hQ0, hQ⟩, ?_⟩ (by simp))
  rw [zamolodchikovMetric_eq hG', Matrix.det_unique]
  exact hne

/-- With finitely many labels, the count is at most their number: a repeated label gives two
equal rows of the Zamolodchikov metric, hence `det = 0`.
Catalogue: qt-def-multi-critical-point-of-cft-moduli-space. -/
theorem marginalCount_le_card {Φ H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace M] [Finite Φ] (S : ModuliSpace M Φ H) (x : M) :
    S.marginalCount x ≤ Nat.card Φ := by
  refine iSup₂_le fun n ψ => iSup_le fun hψ => ?_
  have hinj : Function.Injective ψ := by
    intro i j hij
    by_contra hne
    refine hψ.2 (Matrix.det_zero_of_row_eq hne (zamolodchikovMetric_row_eq ?_))
    funext k z w
    simp only [RadialQuantization.twoPoint]
    rw [hij]
  have := Nat.card_le_card_of_injective ψ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact_mod_cast this

/-- Multi-critical points are not isolated: the count drops at points other than `x` arbitrarily
close to it.
Catalogue: qt-def-multi-critical-point-of-cft-moduli-space. -/
theorem ModuliSpace.IsMultiCritical.frequently_ne {Φ H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace M] {S : ModuliSpace M Φ H} {x : M}
    (h : S.IsMultiCritical x) : ∃ᶠ y in 𝓝 x, y ≠ x :=
  h.mono fun _ hy hyx => (hyx ▸ hy).false

/-- On the line of scalar theories, `x = 0` is not multi-critical: the null field acting by `0`
there is not an exactly marginal direction, so the count does not jump.
Catalogue: qt-def-multi-critical-point-of-cft-moduli-space. -/
theorem lineSpace_not_isMultiCritical_zero : ¬ lineSpace.IsMultiCritical 0 := by
  rw [ModuliSpace.IsMultiCritical, lineSpace_marginalCount 0]
  simp

/-- On the line of scalar theories, `x = 1` (no exactly marginal field) is not multi-critical.
Catalogue: qt-def-multi-critical-point-of-cft-moduli-space. -/
theorem lineSpace_not_isMultiCritical_one : ¬ lineSpace.IsMultiCritical 1 := by
  rw [ModuliSpace.IsMultiCritical, lineSpace_marginalCount 1]
  simp

/-- An isolated point has an orbifold chart `ℝ⁰/Γ` (a rigid theory).
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
theorem orbifoldChart_of_isOpen_singleton {Φ H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace M] (S : ModuliSpace M Φ H) (x : M)
    (hx : IsOpen ({x} : Set M)) : Nonempty (S.OrbifoldChart x 0 ℤˣ) := by
  refine ⟨{
    ψ := Fin.elim0
    U := Set.univ
    isOpen_U := isOpen_univ
    zero_mem := Set.mem_univ _
    smul_mem := fun _ _ _ => Set.mem_univ _
    point := fun _ => x
    point_zero := rfl
    continuousOn := continuousOn_const
    isOpenMap := ?_
    point_eq_iff := ?_
    lift := fun _ => S.theory x
    lift_relabel := fun _ _ => ⟨1, fun l _ => by simp⟩
    relabel := 1
    relabel_symm := fun _ l _ => by simp
    lift_smul := fun _ _ _ l _ => by simp
    deformation := fun _ _ i => i.elim0 }⟩
  · intro V _ _
    rcases V.eq_empty_or_nonempty with hV | hV
    · simp [hV]
    · rw [hV.image_const]
      exact hx
  · intro g _ g' _
    simp only [true_iff]
    exact ⟨1, Subsingleton.elim _ _⟩

/-- A point with a `0`-dimensional orbifold chart is isolated.
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
theorem OrbifoldChart.isOpen_singleton_of_dim_zero {Φ H M Γ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace M] [Group Γ] [Finite Γ]
    [DistribMulAction Γ (Fin 0 → ℝ)] [SMulCommClass Γ ℝ (Fin 0 → ℝ)] {S : ModuliSpace M Φ H}
    {x : M} (c : S.OrbifoldChart x 0 Γ) : IsOpen ({x} : Set M) := by
  have hU : c.U = Set.univ := Set.eq_univ_of_forall fun g => Subsingleton.elim 0 g ▸ c.zero_mem
  have himg : c.point '' c.U = {x} := by
    rw [hU, Set.image_univ]
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      rw [Subsingleton.elim g 0, c.point_zero]
    · rintro rfl
      exact ⟨0, c.point_zero⟩
  rw [← himg]
  exact c.isOpenMap c.U le_rfl c.isOpen_U

/-- With the trivial group, an orbifold chart is injective on its couplings (an ordinary chart).
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
theorem OrbifoldChart.injOn_of_subsingleton {Φ H M Γ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace M] [Group Γ] [Finite Γ] [Subsingleton Γ] {n : ℕ}
    [DistribMulAction Γ (Fin n → ℝ)] [SMulCommClass Γ ℝ (Fin n → ℝ)] {S : ModuliSpace M Φ H}
    {x : M} (c : S.OrbifoldChart x n Γ) : Set.InjOn c.point c.U := by
  intro g hg g' hg' h
  obtain ⟨γ, hγ⟩ := (c.point_eq_iff g hg g' hg').mp h
  rw [← hγ, Subsingleton.elim γ 1, one_smul]

/-- The one-point moduli space of the scalar theory on `Bool` with the fields acting by `s`. -/
def pointSpace (s : Bool → ℂ) : ModuliSpace Unit Bool ℂ where
  theory _ := scalarTheory fun b _ => s b
  isConformal _ := isConformal_scalar _
  isInducing := ⟨Subsingleton.elim _ _⟩
  eq_of_relabel _ _ _ _ := rfl

/-- `ℤˣ` acting on `Bool` by swapping the two labels. -/
def swapHom : ℤˣ →* Equiv.Perm Bool where
  toFun u := if u = 1 then 1 else Equiv.swap true false
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      decide

lemma swapHom_injective : Function.Injective swapHom := by
  intro u v huv
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | (revert huv; decide)

/-- A nontrivial `Γ = ℤˣ` acting faithfully on the fields: at the theory with two identical fields,
swapping them is a symmetry, and it gives a `0`-dimensional orbifold chart.
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
theorem exists_orbifoldChart_swap :
    ∃ c : (pointSpace fun _ => 1).OrbifoldChart () 0 ℤˣ, Function.Injective c.relabel := by
  have hsym : ∀ (σ : Equiv.Perm Bool) (l : List (Bool × ℂ)),
      ((pointSpace fun _ => 1).theory ()).corr (l.map (Prod.map σ id)) =
        ((pointSpace fun _ => 1).theory ()).corr l := by
    intro σ l
    simp [pointSpace, scalarTheory]
  refine ⟨{
    ψ := Fin.elim0
    U := Set.univ
    isOpen_U := isOpen_univ
    zero_mem := Set.mem_univ _
    smul_mem := fun _ _ _ => Set.mem_univ _
    point := fun _ => ()
    point_zero := rfl
    continuousOn := continuousOn_const
    isOpenMap := fun V _ _ => isOpen_discrete _
    point_eq_iff := fun g _ g' _ => by
      simp only [true_iff]
      exact ⟨1, Subsingleton.elim _ _⟩
    lift := fun _ => (pointSpace fun _ => 1).theory ()
    lift_relabel := fun _ _ => ⟨1, fun l _ => hsym 1 l⟩
    relabel := swapHom
    relabel_symm := fun γ l _ => hsym _ l
    lift_smul := fun γ _ _ l _ => hsym _ l
    deformation := fun _ _ i => i.elim0 }, swapHom_injective⟩

/-- When the two fields act by different numbers (`1` and `2`), swapping them is not a symmetry of
the theory, and no orbifold chart has `ℤˣ` acting faithfully on the fields.
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
theorem not_exists_orbifoldChart_swap :
    ¬ ∃ c : (pointSpace fun b => if b then 1 else 2).OrbifoldChart () 0 ℤˣ,
      Function.Injective c.relabel := by
  rintro ⟨c, hc⟩
  have hne : c.relabel (-1) ≠ 1 := fun h => by
    have := hc (h.trans c.relabel.map_one.symm)
    exact absurd this (by decide)
  have ht : c.relabel (-1) true = false := by
    by_contra ht
    have ht' : c.relabel (-1) true = true := by simpa using ht
    refine hne (Equiv.ext fun b => ?_)
    cases b
    · have hf : c.relabel (-1) false ≠ true := fun hf =>
        absurd ((c.relabel (-1)).injective (hf.trans ht'.symm)) (by decide)
      simpa using hf
    · exact ht'
  have := c.relabel_symm (-1) [(true, 1)] (by simp [IsConfiguration])
  simp [pointSpace, scalarTheory, ht] at this

/-- The two fields of `twoFieldLine` at the coupling `x`: `φ₀` acts by `x`, `φ₁` by `x + 1`. -/
def twoField (x : ℝ) : Bool → ℂ
  | false => x
  | true => x + 1

lemma continuous_twoField (b : Bool) : Continuous fun x : ℝ => twoField x b := by
  cases b
  · exact Complex.continuous_ofReal
  · exact Complex.continuous_ofReal.add continuous_const

/-- The one-point configuration `φ₀(1)`. -/
def configFalse : {l : List (Bool × ℂ) // IsConfiguration l} :=
  ⟨[(false, 1)], by simp [IsConfiguration]⟩

/-- The line of two-field scalar theories: at the coupling `x ∈ ℝ` the fields `φ₀`, `φ₁` act on
`H = ℂ` by `x` and `x + 1`. Theories at distinct couplings are inequivalent, also after swapping
the two labels, and the topology of the line is the one induced by the correlators.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
def twoFieldLine : ModuliSpace ℝ Bool ℂ where
  theory x := scalarTheory fun b _ => twoField x b
  isConformal _ := isConformal_scalar _
  isInducing := by
    refine IsInducing.of_comp (g := fun F => F configFalse) ?_ (continuous_apply _) ?_
    · refine continuous_pi fun l => ?_
      simp only [RadialQuantization.correlators, scalarTheory]
      exact continuous_list_prod _ fun p _ => continuous_twoField p.1
    · simpa [Function.comp_def, RadialQuantization.correlators, scalarTheory, configFalse,
        twoField] using Complex.isometry_ofReal.isEmbedding.isInducing
  eq_of_relabel x y σ h := by
    have h0 := h [(false, 1)] configFalse.2
    have h1 := h [(true, 1)] (by simp [IsConfiguration])
    simp [scalarTheory] at h0 h1
    cases hσ0 : σ false <;> cases hσ1 : σ true <;> simp only [hσ0, hσ1, twoField] at h0 h1 <;>
      norm_cast at h0 h1 <;> linarith

/-- On the two-field line the two fields differ at every coupling: `⟨φ₁(1)⟩ - ⟨φ₀(1)⟩ = 1`.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem twoFieldLine_corr_true_sub_false (x : ℝ) :
    (twoFieldLine.theory x).corr [(true, 1)] - (twoFieldLine.theory x).corr [(false, 1)] = 1 := by
  simp [twoFieldLine, scalarTheory, twoField]

/-- The `0`-dimensional orbifold chart of `exists_orbifoldChart_swap` as a term: `Γ = ℤˣ` swaps
the two identical fields of the one-point space `pointSpace fun _ => 1`. The degenerate witness
of `OrbifoldChart` (`n = 0`, a one-point moduli space).
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
def swapChart : (pointSpace fun _ => 1).OrbifoldChart () 0 ℤˣ where
  ψ := Fin.elim0
  U := Set.univ
  isOpen_U := isOpen_univ
  zero_mem := Set.mem_univ _
  smul_mem _ _ _ := Set.mem_univ _
  point _ := ()
  point_zero := rfl
  continuousOn := continuousOn_const
  isOpenMap _ _ _ := isOpen_discrete _
  point_eq_iff g _ g' _ := by
    simp only [true_iff]
    exact ⟨1, Subsingleton.elim _ _⟩
  lift _ := (pointSpace fun _ => 1).theory ()
  lift_relabel _ _ := ⟨1, fun l _ => by simp [pointSpace, scalarTheory]⟩
  relabel := swapHom
  relabel_symm _ l _ := by simp [pointSpace, scalarTheory]
  lift_smul _ _ _ l _ := by simp [pointSpace, scalarTheory]
  deformation _ _ i := i.elim0

section Boson

open ComplementaryLemmas.RadialQuantization (StdH realiseStd realiseStd_corr)
open CompactBoson (Label correlator)

/-- The fields of the free boson on a circle: `none` is the product `J J̄` of its two currents,
`some (n, m)` the vertex operator with momentum number `n` and winding number `m`.  All of them are
taken with both signs. -/
abbrev Fld : Type := ℤˣ × Label

/-- The product of the signs. -/
def signs (l : List (Fld × ℂ)) : ℂ := (l.map fun q => ((q.1.1 : ℤ) : ℂ)).prod

/-- The insertions without their signs. -/
def labels (l : List (Fld × ℂ)) : List (Label × ℂ) := l.map fun q => (q.1.2, q.2)

lemma norm_signs (l : List (Fld × ℂ)) : ‖signs l‖ = 1 := by
  induction l with
  | nil => simp [signs]
  | cons q l ih =>
    have h : signs (q :: l) = ((q.1.1 : ℤ) : ℂ) * signs l := rfl
    rw [h, norm_mul, ih]
    rcases Int.units_eq_one_or q.1.1 with h | h <;> simp [h]

lemma signs_cons_one (f : Label) (z : ℂ) (l : List (Fld × ℂ)) :
    signs (((1, f), z) :: l) = signs l := by
  simp [signs]

/-- The correlators of the free boson on a circle of radius `R`. -/
def bosonCorr (R : ℝ) (l : List (Fld × ℂ)) : ℂ := signs l * correlator R (labels l)

lemma bosonCorr_nil (R : ℝ) : bosonCorr R [] = 1 := by
  simp [bosonCorr, signs, labels, CompactBoson.correlator_nil]

lemma bosonCorr_perm (R : ℝ) (l l' : List (Fld × ℂ)) (h : l.Perm l') :
    bosonCorr R l = bosonCorr R l' :=
  congrArg₂ (· * ·) (h.map _).prod_eq (CompactBoson.correlator_perm R (h.map _))

/-- **The free boson on a circle of radius `R`.** -/
def boson (R : ℝ) : RadialQuantization Fld (StdH Fld) := realiseStd (bosonCorr R) (bosonCorr_nil R)

lemma boson_corr (R : ℝ) (l : List (Fld × ℂ)) :
    (boson R).corr l = signs l * correlator R (labels l) :=
  realiseStd_corr _ _ (bosonCorr_perm R) l

/-- The product `J J̄` of the two currents. -/
def currents : Fld := (1, none)

lemma pairwise_labels {l : List (Fld × ℂ)} (hl : IsConfiguration l) :
    (labels l).Pairwise fun q r => q.2 ≠ r.2 :=
  List.pairwise_map.2 (hl.2.imp fun h e => h (congrArg radialTime e))

/-- The free boson is conformal.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem isConformal_boson {R : ℝ} (hR : R ≠ 0) : IsConformal (boson R) := by
  refine ⟨fun f => CompactBoson.weights R f.2, fun f => ?_, fun g l hl hl' => ?_⟩
  · rcases f with ⟨ε, _ | n⟩
    · exact ⟨0, by simp [CompactBoson.weights]⟩
    · refine ⟨2 * (n.1 * n.2), ?_⟩
      simp only [CompactBoson.weights, Option.elim_some, FreeBoson.conformalWeight,
        FreeBoson.momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      push_cast
      field_simp
      ring
  · have hg : ∀ q ∈ labels l, CompactBoson.denom g q.2 ≠ 0 := fun q hq h0 => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      refine hl'.1 _ (List.mem_map_of_mem hp) ?_
      show _ / CompactBoson.denom g p.2 = 0
      rw [h0, div_zero]
    have h1 : labels (moveInsertions g l) = CompactBoson.move g (labels l) := by
      simp [labels, moveInsertions, CompactBoson.move, CompactBoson.mobius, CompactBoson.denom,
        Function.comp_def]
    have h2 : signs (moveInsertions g l) = signs l := by
      simp [signs, moveInsertions, Function.comp_def]
    rw [transformedCorr, boson_corr, boson_corr, h1, h2,
      CompactBoson.correlator_covariant hR (pairwise_labels hl) hg, labels, List.map_map]
    simp only [Function.comp_def]
    ring

lemma truncatedPlane_eq (l : List (Fld × ℂ)) (δ : ℝ) :
    truncatedPlane l δ = PlaneIntegral.region 0 (CompactBoson.points (labels l)) δ := by
  ext z
  simp only [truncatedPlane, PlaneIntegral.region, CompactBoson.points, labels]
  simp
  exact fun _ => ⟨fun h w ε f => h ε f w, fun h ε f w => h w ε f⟩

/-- The radius changes by the variation formula for the product of the currents.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem hasMarginalVariation_boson (t : ℝ) :
    HasMarginalVariation (fun s => boson (Real.exp s)) currents t := by
  intro l hl
  obtain ⟨D, a, b, hD, h⟩ := CompactBoson.exists_hasDerivAt_correlator (pairwise_labels hl) t
  have h1 : ∀ z, (boson (Real.exp t)).corr ((currents, z) :: l) =
      signs l * correlator (Real.exp t) ((none, z) :: labels l) := fun z => by
    rw [boson_corr, currents, signs_cons_one]
    rfl
  refine ⟨signs l * D, ?_, fun δ hδ => ?_, -(signs l * a), {2}, fun _ => -(signs l * b), by simp,
    ?_⟩
  · simp only [boson_corr]
    exact hD.const_mul _
  · simp only [h1]
    rw [truncatedPlane_eq]
    exact (CompactBoson.integrableOn_correlator _ _ hδ).const_mul _
  · simp only [h1, truncatedPlane_eq, integral_const_mul, Finset.sum_singleton]
    have h2 := h.const_mul (signs l)
    rw [mul_left_comm] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [Real.rpow_neg hδ.le, Real.rpow_two]
    ring

/-- The two-point function of the product of the currents.
Catalogue: qt-def-zamolodchikov-metric. -/
theorem hasZamolodchikovMetric_boson (R : ℝ) :
    HasZamolodchikovMetric ((boson R).twoPoint fun _ : Unit => currents) 1 := by
  intro i j z w _ _ hzw
  have h : z ≠ w := fun h => hzw (congrArg _ h)
  rw [RadialQuantization.twoPoint, boson_corr]
  simp [signs, labels, currents, CompactBoson.correlator_none_none R h]

/-- **The radius of the circle is an exactly marginal coupling.**
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem isMarginalDeformation_boson (a : ℝ) :
    IsMarginalDeformation (fun s => boson (Real.exp (a + s))) currents := by
  refine Eventually.of_forall fun t => ⟨⟨1, one_ne_zero, hasZamolodchikovMetric_boson _⟩,
    fun l hl => ?_, isConformal_boson (Real.exp_ne_zero _)⟩
  obtain ⟨D, hD, h⟩ := hasMarginalVariation_boson (a + t) l hl
  exact ⟨D, hD.comp_const_add a t, h⟩

/-- The product of the currents is exactly marginal at every radius.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem isExactlyMarginal_boson {R : ℝ} (hR : 0 < R) : IsExactlyMarginal (boson R) currents :=
  ⟨_, by simp [Real.exp_log hR], isMarginalDeformation_boson (Real.log R)⟩

lemma isConfiguration_pair {Φ : Type*} (f f' : Φ) : IsConfiguration [(f, (1 : ℂ)), (f', 3)] := by
  have h : radialTime 1 ≠ radialTime 3 := by
    rw [radialTime, radialTime, norm_one, Real.log_one]
    exact (Real.log_pos (by norm_num)).ne
  simpa [IsConfiguration] using h

/-- The two-point function of the electric vertex operators changes with the radius. -/
lemma exists_hasDerivAt_electric (t : ℝ) : ∃ D ≠ 0, HasDerivAt (fun s => (boson (Real.exp s)).corr
    [((1, some (1, 0)), 1), ((1, some (-1, 0)), 3)]) D t := by
  have h1 : ∀ s : ℝ, (boson (Real.exp s)).corr [((1, some (1, 0)), 1), ((1, some (-1, 0)), 3)] =
      ((2 ^ (-2 * Real.exp (-2 * s)) : ℝ) : ℂ) := fun s => by
    have h := CompactBoson.correlator_electric (Real.exp s) 1 1 3
    rw [show ‖(1 : ℂ) - 3‖ = 2 by norm_num] at h
    rw [boson_corr]
    simp only [signs, labels, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [h, show (-2 * s) = -(s + s) by ring, Real.exp_neg, Real.exp_add]
    norm_num
    ring_nf
  have h2 : HasDerivAt (fun s : ℝ => -2 * Real.exp (-2 * s)) (4 * Real.exp (-2 * t)) t := by
    refine ((((hasDerivAt_id t).const_mul (-2)).exp).const_mul (-2)).congr_deriv ?_
    simp only [id]
    ring
  simp only [h1]
  refine ⟨_, ?_, (h2.const_rpow two_pos).ofReal_comp⟩
  exact Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero (Real.log_pos one_lt_two).ne'
    (by positivity)) (by positivity))

/-- The constant family is no deformation by the currents: the radius has to change.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem not_isMarginalDeformation_const {R : ℝ} (hR : 0 < R) :
    ¬IsMarginalDeformation (fun _ => boson R) currents := by
  intro h
  have hl := isConfiguration_pair ((1, some (1, 0)) : Fld) (1, some (-1, 0))
  obtain ⟨t, rfl⟩ : ∃ t, Real.exp t = R := ⟨Real.log R, Real.exp_log hR⟩
  obtain ⟨-, h1, -⟩ := h.self_of_nhds
  obtain ⟨D, hD, -, hf⟩ := h1 _ hl
  obtain ⟨D', hD', -, hf'⟩ := hasMarginalVariation_boson t _ hl
  have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    (hasFinitePart_unique hf hf')
  obtain ⟨D'', h0, hD''⟩ := exists_hasDerivAt_electric t
  exact h0 (by rw [hD''.unique hD', ← h2, hD.unique (hasDerivAt_const _ _)])

/-- The finite part of the integral of a three-point function of weight `(1, 1)`. -/
lemma hasFinitePart_threePoint {Φ : Type*} {ψ : Φ} {F : ℂ → ℂ} {C x y : ℂ}
    (hxy : x ≠ y) (hF : ∀ z, z ≠ 0 → ‖z‖ ≠ ‖x‖ → ‖z‖ ≠ ‖y‖ →
      F z = C / (((‖z - x‖ * ‖z - y‖ * ‖x - y‖) ^ 2 : ℝ) : ℂ)) :
    HasFinitePart (fun δ => ∫ z in truncatedPlane [(ψ, x), (ψ, y)] δ, F z)
      (Real.pi * (4 * C * Real.log ‖x - y‖ / (‖x - y‖ ^ 4 : ℝ))) := by
  have h1 : ∀ᵐ z, F z = C / ((‖x - y‖ ^ 2 : ℝ) : ℂ) *
      (((‖z - x‖ ^ 2 * ‖z - y‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hs : ∀ r : ℝ, ∀ᵐ z : ℂ, ‖z‖ ≠ r := fun r => by
      refine (measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : ℂ) r)).mono ?_
      simp
    filter_upwards [hs 0, hs ‖x‖, hs ‖y‖] with z h0 hx hy
    rw [hF z (norm_ne_zero_iff.1 h0) hx hy]
    push_cast
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
    ring_nf
  have h2 := (PlaneIntegral.tendsto_inv_mul_inv (P := {x, y}) (by simp) (by simp) hxy).const_mul
    (C / ((‖x - y‖ ^ 2 : ℝ) : ℂ))
  refine ⟨-(C / ((‖x - y‖ ^ 2 : ℝ) : ℂ) * (4 * Real.pi / ‖x - y‖ ^ 2 : ℝ)), ∅, 0, by simp, ?_⟩
  have h3 : ∀ δ, truncatedPlane [(ψ, x), (ψ, y)] δ = PlaneIntegral.region 0 {x, y} δ := fun δ => by
    ext z
    simp [truncatedPlane, PlaneIntegral.region]
  have h4 : Real.pi * (4 * C * Real.log ‖x - y‖ / (‖x - y‖ ^ 4 : ℝ)) =
      C / ((‖x - y‖ ^ 2 : ℝ) : ℂ) * ((4 * Real.pi * Real.log ‖x - y‖ / ‖x - y‖ ^ 2 : ℝ) : ℂ) := by
    have : (‖x - y‖ : ℂ) ≠ 0 := by simpa [sub_eq_zero] using hxy
    push_cast
    field_simp
  rw [h4]
  refine h2.congr fun δ => ?_
  beta_reduce
  rw [h3, integral_congr_ae (ae_restrict_of_ae h1), integral_const_mul, Finset.sum_empty]
  ring

/-- **A coupling that runs.** A field with a three-point function is not exactly marginal.
Catalogue: qt-def-exactly-integrable-marginal-operator. -/
theorem threePoint_eq_zero_of_isExactlyMarginal {Φ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : RadialQuantization Φ H} {ψ : Φ} (h : IsExactlyMarginal Q ψ) {C : ℂ}
    (hC : ∀ z x y, IsConfiguration [(ψ, z), (ψ, x), (ψ, y)] → Q.corr [(ψ, z), (ψ, x), (ψ, y)] =
      C / (((‖z - x‖ * ‖z - y‖ * ‖x - y‖) ^ 2 : ℝ) : ℂ)) : C = 0 := by
  obtain ⟨P, rfl, hP⟩ := h
  have hlog : ∀ {z w : ℂ}, z ≠ 0 → w ≠ 0 → ‖z‖ ≠ ‖w‖ → radialTime z ≠ radialTime w :=
    fun {z w} hz hw hzw h => hzw (Real.log_injOn_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw) h)
  have key : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → ‖x‖ ≠ ‖y‖ →
      HasDerivAt (fun t => (P t).corr [(ψ, x), (ψ, y)])
        (4 * C * Real.log ‖x - y‖ / (‖x - y‖ ^ 4 : ℝ)) 0 := fun x y hx hy hxy => by
    obtain ⟨D, hD, -, hf⟩ := hP.self_of_nhds.2.1 [(ψ, x), (ψ, y)]
      ⟨by simp [hx, hy], by simpa using hlog hx hy hxy⟩
    have h1 := hasFinitePart_threePoint (ψ := ψ) (F := fun z => (P 0).corr [(ψ, z), (ψ, x), (ψ, y)])
      (fun h => hxy (congrArg _ h)) fun z hz hzx hzy => hC z x y ⟨by simp [hx, hy, hz],
        by simpa using ⟨⟨hlog hz hx hzx, hlog hz hy hzy⟩, hlog hx hy hxy⟩⟩
    rwa [mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (hasFinitePart_unique hf h1)]
      at hD
  have h1 := key 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h2 := (key 1 3 (by norm_num) (by norm_num) (by norm_num)).const_mul 16
  have h3 : (fun t => (P t).corr [(ψ, 2), (ψ, 3)]) =ᶠ[𝓝 0]
      fun t => 16 * (P t).corr [(ψ, 1), (ψ, 3)] := by
    filter_upwards [hP] with t ht
    obtain ⟨⟨G, -, hG⟩, -⟩ := ht
    have h4 := hG () () 2 3 (by norm_num) (by norm_num) (by norm_num)
    have h5 := hG () () 1 3 (by norm_num) (by norm_num) (by norm_num)
    simp only [RadialQuantization.twoPoint] at h4 h5
    rw [h4, h5]
    norm_num
    ring
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  norm_num at h4
  refine h4.resolve_right fun h => ?_
  have h5 := Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [h, Complex.exp_zero] at h5
  norm_num at h5

/-- A finite deformation has a first-order variation, which is an infinitesimal deformation.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem exists_isInfinitesimalDeformation {Φ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : ℝ → RadialQuantization Φ H} {ψ : Φ}
    (h : IsMarginalDeformation Q ψ) : ∃ v, IsInfinitesimalDeformation (Q 0) v ∧
      ∀ l, HasFinitePart (fun δ => ∫ z in truncatedPlane l.1 δ, (Q 0).corr ((ψ, z) :: l.1))
        (Real.pi * v l) := by
  have h0 := h.self_of_nhds.2.1
  choose v hv _ hf using fun l : {l : List (Φ × ℂ) // IsConfiguration l} => h0 l.1 l.2
  have hw : ∀ t, ∃ w : Φ → ℝ × ℝ, AreWeights w ∧ (IsConformal (Q t) → ∀ g l, IsConfiguration l →
      IsConfiguration (moveInsertions g l) → transformedCorr (Q t) w g l = (Q t).corr l) :=
    fun t => by
      by_cases ht : IsConformal (Q t)
      · exact ht.imp fun w hw => ⟨hw.1, fun _ => hw.2⟩
      · exact ⟨0, fun _ => ⟨0, by simp⟩, fun h => absurd h ht⟩
  choose w hw hw' using hw
  refine ⟨v, ⟨Q, rfl, hv, w, hw, fun g l hl hl' => ?_⟩, hf⟩
  refine (Asymptotics.isLittleO_zero (fun t : ℝ => t) (𝓝 0)).congr' ?_ .rfl
  filter_upwards [h] with t ht
  exact (sub_eq_zero.2 (hw' t ht.2.2 g l hl hl')).symm

/-- The free boson has an infinitesimal deformation that is not zero.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem exists_isInfinitesimalDeformation_boson {R : ℝ} (hR : 0 < R) :
    ∃ v ≠ 0, IsInfinitesimalDeformation (boson R) v := by
  obtain ⟨t, rfl⟩ : ∃ t, Real.exp t = R := ⟨Real.log R, Real.exp_log hR⟩
  obtain ⟨v, hv, hf⟩ := exists_isInfinitesimalDeformation (isMarginalDeformation_boson t)
  rw [add_zero] at hv
  refine ⟨v, fun h0 => ?_, hv⟩
  obtain ⟨D, hD0, hD⟩ := exists_hasDerivAt_electric t
  have hl := isConfiguration_pair ((1, some (1, 0)) : Fld) (1, some (-1, 0))
  obtain ⟨D', hD', -, hf'⟩ := hasMarginalVariation_boson t _ hl
  have h1 := hasFinitePart_unique hf' (by simpa using hf ⟨_, hl⟩)
  rw [h0, Pi.zero_apply, mul_zero, ← hD.unique hD'] at h1
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hD0 h1

/-- A change of the correlators that is not invariant under translations is no infinitesimal
deformation, such as `|z|` for the one-point function.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
theorem not_isInfinitesimalDeformation_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q₀ : RadialQuantization Unit H}
    {v : {l : List (Unit × ℂ) // IsConfiguration l} → ℂ}
    (hv : ∀ z hz, v ⟨[((), z)], hz⟩ = (‖z‖ : ℝ)) : ¬IsInfinitesimalDeformation Q₀ v := by
  rintro ⟨Q, -, hQ, w, -, h⟩
  have h1 : ∀ z : ℂ, z ≠ 0 → IsConfiguration [((), z)] := fun z hz => by simp [IsConfiguration, hz]
  have h2 := h ⟨!![1, 1; 0, 1], by simp⟩ [((), 1)] (h1 1 one_ne_zero)
    (by norm_num [IsConfiguration, moveInsertions])
  have h3 := (hQ ⟨_, h1 2 two_ne_zero⟩).sub (hQ ⟨_, h1 1 one_ne_zero⟩)
  have h4 : ∀ t, transformedCorr (Q t) (w t) ⟨!![1, 1; 0, 1], by simp⟩ [((), 1)] -
      (Q t).corr [((), 1)] = (Q t).corr [((), 2)] - (Q t).corr [((), 1)] := fun t => by
    norm_num [transformedCorr, conformalFactor, moveInsertions]
  simp only [h4] at h2
  have h5 : HasDerivAt (fun t => (Q t).corr [((), 2)] - (Q t).corr [((), 1)]) 0 0 := by
    have h6 := h2.bound one_pos |>.self_of_nhds
    simp only [norm_zero, mul_zero, norm_le_zero_iff] at h6
    rw [hasDerivAt_iff_isLittleO]
    simpa [h6] using h2
  have h6 := h3.unique h5
  rw [hv, hv] at h6
  norm_num at h6

/-- The sign of a field under the duality. -/
def dualUnit (f : Label) : ℤˣ := f.elim (-1) fun n => (-1) ^ (n.1 * n.2)

lemma dualUnit_swap (f : Label) : dualUnit (f.map Prod.swap) = dualUnit f := by
  rcases f with _ | n
  · rfl
  · simp [dualUnit, mul_comm]

lemma coe_dualUnit (f : Label) : ((dualUnit f : ℤ) : ℂ) = CompactBoson.dualSign f := by
  rcases f with _ | n
  · simp [dualUnit, CompactBoson.dualSign]
  · simp only [dualUnit, CompactBoson.dualSign, Option.elim_some]
    rcases Int.even_or_odd (n.1 * n.2) with h | h <;> simp [h.neg_one_zpow]

/-- **T-duality** exchanges momentum and winding. -/
def dual : Equiv.Perm Fld :=
  Function.Involutive.toPerm (fun f => (dualUnit f.2 * f.1, f.2.map Prod.swap)) fun f => by
    refine Prod.ext ?_ ?_
    · show dualUnit (f.2.map Prod.swap) * (dualUnit f.2 * f.1) = f.1
      rw [dualUnit_swap, ← mul_assoc, Int.units_mul_self, one_mul]
    · show (f.2.map Prod.swap).map Prod.swap = f.2
      rw [Option.map_map, Prod.swap_swap_eq, Option.map_id, id]

/-- The free boson at the radius `2 / R` is that at `R` with other names for the fields. -/
theorem boson_dual {R : ℝ} (hR : R ≠ 0) {l : List (Fld × ℂ)} (hl : IsConfiguration l) :
    (boson (2 / R)).corr (l.map (Prod.map dual id)) = (boson R).corr l := by
  have h1 : signs (l.map (Prod.map dual id)) =
      ((labels l).map fun q => CompactBoson.dualSign q.1).prod * signs l := by
    rw [signs, signs, labels, List.map_map, List.map_map, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
    simp only [Function.comp_apply, ← coe_dualUnit]
    exact mod_cast rfl
  have h2 : labels (l.map (Prod.map dual id)) =
      (labels l).map fun q => (q.1.map Prod.swap, q.2) := by
    rw [labels, labels, List.map_map, List.map_map]
    rfl
  have h3 : ((labels l).map fun q => CompactBoson.dualSign q.1).prod *
      ((labels l).map fun q => CompactBoson.dualSign q.1).prod = 1 := by
    rw [← List.prod_map_mul]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    rw [← coe_dualUnit, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one]
  rw [boson_corr, boson_corr, h1, h2, CompactBoson.correlator_swap hR (pairwise_labels hl)]
  linear_combination signs l * correlator R (labels l) * h3

lemma isConfiguration_map {Φ Φ' : Type*} {l : List (Φ × ℂ)} (hl : IsConfiguration l)
    (σ : Φ → Φ') : IsConfiguration (l.map (Prod.map σ id)) := by
  refine ⟨fun p hp => ?_, List.pairwise_map.2 hl.2⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact hl.1 q hq

/-- Theories with different radii stay different when the fields get other names. -/
lemma radius_le_of_relabel {R R' : ℝ} (hR : √2 ≤ R) (hR' : √2 ≤ R') (σ : Fld ≃ Fld)
    (h : ∀ l, IsConfiguration l → (boson R').corr (l.map (Prod.map σ id)) = (boson R).corr l) :
    R ≤ R' := by
  have hpos : ∀ {S : ℝ}, √2 ≤ S → 0 < S := fun hS => lt_of_lt_of_le (by positivity) hS
  have hsq : ∀ {S : ℝ}, √2 ≤ S → 2 ≤ S ^ 2 := fun hS => by
    rw [← Real.sq_sqrt zero_le_two]
    gcongr
  have h1 := congrArg norm (h _ (isConfiguration_pair (1, some (1, 0)) (1, some (-(1, 0)))))
  rw [boson_corr, boson_corr, norm_mul, norm_mul, norm_signs, norm_signs, one_mul, one_mul] at h1
  have h2 := CompactBoson.le_of_norm_correlator_eq (hsq hR') (div_pos two_pos (pow_pos (hpos hR) 2))
    ((div_lt_iff₀ (pow_pos (hpos hR) 2)).2 (by linarith [hsq hR]))
    (h1.trans (CompactBoson.norm_correlator_electric (hpos hR).ne'))
  rw [div_le_div_iff_of_pos_left two_pos (pow_pos (hpos hR') 2) (pow_pos (hpos hR) 2)] at h2
  exact (pow_le_pow_iff_left₀ (hpos hR).le (hpos hR').le two_ne_zero).1 h2

/-- **The moduli space of the free boson on a circle**: the half-line of the radii that are not
smaller than the self-dual one.
Catalogue: qt-def-moduli-space-of-conformal-field-theories. -/
def radii : ModuliSpace (Set.Ici √2) Fld (StdH Fld) where
  theory R := boson R
  isConformal R := isConformal_boson (lt_of_lt_of_le (by positivity : 0 < √2) R.2).ne'
  isInducing := by
    let C : Set (List (Label × ℂ)) := {m | IsConfiguration (m.map fun q => (((1 : ℤˣ), q.1), q.2))}
    have hC : ∀ m ∈ C, m.Pairwise fun q r => q.2 ≠ r.2 := fun m hm => by
      simpa [labels, Function.comp_def] using pairwise_labels hm
    have h1 := CompactBoson.isInducing_correlator hC
      (isConfiguration_pair (1, some (1, 0)) (1, some (-(1, 0))))
    refine IsInducing.of_comp (g := fun F (m : C) => F ⟨_, m.2⟩) ?_ (by fun_prop) ?_
    · refine continuous_pi fun l => ?_
      simp only [RadialQuantization.correlators, boson_corr]
      exact continuous_const.mul ((CompactBoson.continuousOn_correlator
        (pairwise_labels l.2)).comp_continuous continuous_subtype_val
          fun R => lt_of_lt_of_le (by positivity : 0 < √2) R.2)
    · convert h1 using 3 with R m
      simp [RadialQuantization.correlators, boson_corr, signs, labels, Function.comp_def]
  eq_of_relabel R R' σ h := by
    refine Subtype.ext (le_antisymm (radius_le_of_relabel R.2 R'.2 σ h)
      (radius_le_of_relabel R'.2 R.2 σ.symm fun l hl => ?_))
    rw [← h _ (isConfiguration_map hl σ.symm), List.map_map, Prod.map_comp_map, σ.self_comp_symm]
    simp

/-- A relabelling of order two as an action of `ℤˣ`. -/
def signAction {α : Type*} (σ : Equiv.Perm α) (hσ : σ * σ = 1) : ℤˣ →* Equiv.Perm α where
  toFun u := if u = 1 then 1 else σ
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hσ]

lemma signAction_neg_one {α : Type*} (σ : Equiv.Perm α) (hσ : σ * σ = 1) :
    signAction σ hσ (-1) = σ :=
  show (if (-1 : ℤˣ) = 1 then 1 else σ) = σ from if_neg (by decide)

lemma dual_mul_self : dual * dual = 1 := Equiv.ext fun f => dual.symm_apply_apply f

/-- The radius with the logarithm `|t|` over the self-dual one. -/
def foldedRadius (t : ℝ) : Set.Ici √2 :=
  ⟨√2 * Real.exp |t|, Set.mem_Ici.2 <|
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (abs_nonneg t))⟩

lemma foldedRadius_eq_iff {s t : ℝ} : foldedRadius s = foldedRadius t ↔ s = t ∨ s = -t := by
  rw [Subtype.ext_iff]
  show √2 * Real.exp |s| = √2 * Real.exp |t| ↔ _
  rw [mul_right_inj' (by positivity), Real.exp_eq_exp, abs_eq_abs]

lemma continuous_foldedRadius : Continuous foldedRadius := by
  unfold foldedRadius
  fun_prop

lemma isOpenMap_foldedRadius : IsOpenMap foldedRadius := by
  have hq : Topology.IsQuotientMap foldedRadius := by
    refine Topology.IsQuotientMap.of_inverse (f := fun R : Set.Ici √2 => Real.log (R / √2)) ?_
      continuous_foldedRadius fun R => Subtype.ext ?_
    · refine Continuous.log (by fun_prop) fun R => ?_
      exact (div_pos (lt_of_lt_of_le (by positivity : 0 < √2) R.2) (by positivity)).ne'
    · have h1 : 1 ≤ (R : ℝ) / √2 := (one_le_div (by positivity)).2 R.2
      simp only [foldedRadius]
      rw [abs_of_nonneg (Real.log_nonneg h1), Real.exp_log (by positivity), mul_div_cancel₀]
      positivity
  intro W hW
  rw [← hq.isOpen_preimage]
  have h1 : foldedRadius ⁻¹' (foldedRadius '' W) = W ∪ Neg.neg ⁻¹' W := by
    ext t
    constructor
    · rintro ⟨s, hs, hst⟩
      rcases foldedRadius_eq_iff.1 hst with rfl | rfl
      · exact Or.inl hs
      · exact Or.inr hs
    · rintro (ht | ht)
      · exact ⟨t, ht, rfl⟩
      · exact ⟨-t, ht, foldedRadius_eq_iff.2 (Or.inr rfl)⟩
  rw [h1]
  exact hW.union (hW.preimage continuous_neg)

lemma boson_dual_exp (t : ℝ) {l : List (Fld × ℂ)} (hl : IsConfiguration l) :
    (boson (√2 * Real.exp (-t))).corr (l.map (Prod.map dual id)) =
      (boson (√2 * Real.exp t)).corr l := by
  have h : √2 * Real.exp (-t) = 2 / (√2 * Real.exp t) := by
    rw [Real.exp_neg, eq_div_iff (by positivity), mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two,
      inv_mul_cancel₀ (Real.exp_ne_zero t), mul_one]
  rw [h, boson_dual (by positivity) hl]

/-- **The orbifold point of the moduli space of the free boson.** At the self-dual radius the space
is the quotient of the line of the couplings `g` by `g ↦ -g`, as T-duality exchanges the radii
`√2 e^g` and `√2 e^(-g)`.
Catalogue: qt-con-orbifold-structure-of-cft-moduli-space-at-a-multi-critical-p. -/
def selfDualChart : radii.OrbifoldChart ⟨√2, Set.self_mem_Ici⟩ 1 ℤˣ where
  ψ _ := currents
  U := Set.univ
  isOpen_U := isOpen_univ
  zero_mem := Set.mem_univ _
  smul_mem _ _ _ := Set.mem_univ _
  point g := foldedRadius (g 0)
  point_zero := by simp [foldedRadius]
  continuousOn := (continuous_foldedRadius.comp (continuous_apply 0)).continuousOn
  isOpenMap V _ hV := by
    rw [← Set.image_image foldedRadius fun g : Fin 1 → ℝ => g 0]
    exact isOpenMap_foldedRadius _ (isOpenMap_eval (X := fun _ : Fin 1 => ℝ) 0 _ hV)
  point_eq_iff g _ g' _ := by
    rw [foldedRadius_eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, funext fun i => by rw [Fin.fin_one_eq_zero i, one_smul, h]⟩
      · exact ⟨-1, funext fun i => by
          rw [Fin.fin_one_eq_zero i, Units.neg_smul, one_smul, Pi.neg_apply, h, neg_neg]⟩
    · rintro ⟨γ, rfl⟩
      rcases Int.units_eq_one_or γ with rfl | rfl <;> simp [Units.neg_smul]
  lift g := boson (√2 * Real.exp (g 0))
  lift_relabel g _ := by
    rcases le_or_gt 0 (g 0) with hg | hg
    · refine ⟨1, fun l _ => ?_⟩
      show (boson (√2 * Real.exp |g 0|)).corr _ = _
      simp [abs_of_nonneg hg]
    · refine ⟨dual, fun l hl => ?_⟩
      show (boson (√2 * Real.exp |g 0|)).corr _ = _
      rw [abs_of_neg hg, boson_dual_exp _ hl]
  relabel := signAction dual dual_mul_self
  relabel_symm γ l hl := by
    rcases Int.units_eq_one_or γ with rfl | rfl
    · simp
    · have h := boson_dual_exp 0 hl
      rw [neg_zero, Real.exp_zero, mul_one] at h
      rw [signAction_neg_one]
      exact h
  lift_smul γ g _ l hl := by
    rcases Int.units_eq_one_or γ with rfl | rfl
    · simp
    · rw [Units.neg_smul, one_smul, signAction_neg_one]
      exact boson_dual_exp (g 0) hl
  deformation g _ i := by
    have h : ∀ t, √2 * Real.exp ((g + Pi.single i t : Fin 1 → ℝ) 0) =
        Real.exp (Real.log √2 + g 0 + t) := fun t => by
      rw [Fin.fin_one_eq_zero i, Pi.add_apply, Pi.single_eq_same, add_assoc,
        Real.exp_add (Real.log √2), Real.exp_log (by positivity)]
    simp only [h]
    exact isMarginalDeformation_boson _

end Boson

end ConformalModuliSanity

end

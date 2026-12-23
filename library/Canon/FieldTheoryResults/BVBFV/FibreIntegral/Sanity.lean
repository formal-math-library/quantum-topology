import Canon.FieldTheoryResults.BVBFV.FibreIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Comparison
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.AcyclicComplement
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.DualClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction
import Canon.Lemmas.QuantisationTheory.BVBFV.FibreIntegralVariants
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFibre
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.FieldTheory.BVBFV.ResidualPushforward.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Symplectic
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Independence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique
import Canon.FieldTheoryResults.BVBFV.DisjointUnion
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFunctions

/-!
# Tests for fibre integrals and smaller residual spaces

* a fibre integral along a compatible identification is the library's residual pushforward, and it
  splits the coordinates: the image of `M` is symplectic and `L` a Lagrangian subspace of its
  orthogonal; over a given `L` the integral is unique; a reduction keeps the pairing;
* matrices are a reduction exactly if they are the section of a hedgehog fibration that splits the
  action and keeps the classes, and exactly if they embed the smaller odd symplectic complex, with
  an acyclic orthogonal complement, and keep the classes; a linear map is a hedgehog fibration of
  odd symplectic vector spaces exactly if it is one of odd symplectic manifolds;
* every space reduces to cohomological fields with a fibre integral, and its torsion factor passes
  to smaller spaces by the constant of the integral;
* the torsion factor of any space does not depend on the choices, for cohomological fields it is
  that of their coordinates and it changes with them by the inverse Berezinian;
* the two seam coordinates of two glued intervals give the factor `i / ħ`;
* the constant one has no integral over coordinates that the smaller space lacks, and no series has
  one over coordinates whose degrees do not add up to zero, as on the sphere of dimension six;
* scaling the constant of the interval by `a` is a reduction with factor `|a|⁻¹`, doubling it
  without rescaling the classes is none, and the torsion factor of the interval's residual fields
  is the phase, through every reduction;
* a reduction commutes with a non-zero differential, and the Gaussian integral over the fields
  `t`, `dt` of the acyclic interval is `i / ħ` for every choice of lines, so that their torsion
  factor is `- i ħ` and no other.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.FibreIntegralSanity

open scoped Manifold ContDiff Classical
open Module Manifold _root_.BVBFV

set_option maxSynthPendingDepth 3

/-! ### Values of the factors -/

/-- Without lines the factor is the square root of the Berezinian. -/
theorem gaussianFactor_empty (q : Matrix (Fin 0) (Fin 0) ℝ) :
    gaussianFactor (fun i : Fin 0 => i.elim0) q 4 = HahnSeries.single 0 2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp [gaussianFactor, gaussianNormalisation, Matrix.signature, h, Matrix.posInertia,
    Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty]

/-- Two odd lines paired by one give `i / ħ`. -/
theorem gaussianFactor_odd :
    gaussianFactor ResidualPushforwardSanity.oddLines ResidualPushforwardSanity.oddMatrix 1 =
      HahnSeries.single (-1) Complex.I := by
  have he : IsEmpty {r : Fin 2 // Even (ResidualPushforwardSanity.oddLines r)} :=
    ⟨fun r => by rcases r with ⟨r, h⟩; fin_cases r <;> simp_all [Int.even_iff]⟩
  have ho : Fintype.card {r : Fin 2 // Odd (ResidualPushforwardSanity.oddLines r)} = 2 := by
    rw [Fintype.card_subtype]; decide
  have hd : (ResidualPushforwardSanity.oddMatrix.submatrix
      (fun r : {r : Fin 2 // Odd (ResidualPushforwardSanity.oddLines r)} => r.1)
      (fun r => r.1)).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun r => by
      fin_cases r <;> simp).symm]
    simp [Matrix.det_fin_two]
  simp only [gaussianFactor, gaussianNormalisation, Fintype.card_eq_zero, ho, hd]
  norm_num [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly,
    Matrix.det_isEmpty]

/-- Two even lines with the unit form give `2πiħ`. -/
theorem gaussianFactor_even :
    gaussianFactor (fun _ : Fin 2 => 0) 1 1 =
      HahnSeries.single 1 (2 * (Real.pi : ℂ) * Complex.I) := by
  have he : Fintype.card {r : Fin 2 // Even ((fun _ => (0 : ℤ)) r)} = 2 := by
    rw [Fintype.card_subtype]; simp
  have ho : IsEmpty {r : Fin 2 // Odd ((fun _ => (0 : ℤ)) r)} :=
    ⟨fun r => by simpa [Int.odd_iff] using r.2⟩
  simp only [gaussianFactor, gaussianNormalisation, Matrix.submatrix_one _ Subtype.val_injective,
    Fintype.card_eq_zero, he, Matrix.signature]
  rw [← Matrix.diagonal_one, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  norm_num [Fintype.card_subtype, he, show Complex.I * Real.pi / 4 * 2 = (Real.pi / 2 : ℂ) *
    Complex.I by ring, Complex.exp_mul_I]

/-- An odd coordinate scaled by `2` and its even conjugate by `1/2` have Berezinian `1/4`. -/
theorem frameBerezinian_scaled :
    frameBerezinian (fun _ : Unit => 0) (fun i : Fin 0 => i.elim0)
      (Equiv.sumEmpty (Bool × Unit × Unit) (Fin 0 ⊕ Fin 0))
      (fun x y => if x = y then (if x.1 then (2 : ℝ) else 1 / 2) else 0)
      (fun i => i.elim0) (fun i => i.elim0) = 1 / 4 := by
  have hE : ∀ x : {x : (Bool × Unit × Unit) ⊕ Fin 0 ⊕ Fin 0 //
      Even (frameDegree (fun _ : Unit => 0) (fun i : Fin 0 => i.elim0) x)},
      x.1 = Sum.inl (false, (), ()) := by
    rintro ⟨(⟨_ | _, _, _⟩ | i | i), h⟩
    · rfl
    · simp [frameDegree, coordinateDegree] at h
    · exact i.elim0
    · exact i.elim0
  have hO : ∀ x : {x : (Bool × Unit × Unit) ⊕ Fin 0 ⊕ Fin 0 //
      Odd (frameDegree (fun _ : Unit => 0) (fun i : Fin 0 => i.elim0) x)},
      x.1 = Sum.inl (true, (), ()) := by
    rintro ⟨(⟨_ | _, _, _⟩ | i | i), h⟩
    · simp [frameDegree, coordinateDegree, Int.odd_iff] at h
    · rfl
    · exact i.elim0
    · exact i.elim0
  let uE : Unique {x : (Bool × Unit × Unit) ⊕ Fin 0 ⊕ Fin 0 //
      Even (frameDegree (fun _ : Unit => 0) (fun i : Fin 0 => i.elim0) x)} :=
    { default := ⟨Sum.inl (false, (), ()), by simp [frameDegree, coordinateDegree]⟩
      uniq := fun x => Subtype.ext (hE x) }
  let uO : Unique {x : (Bool × Unit × Unit) ⊕ Fin 0 ⊕ Fin 0 //
      Odd (frameDegree (fun _ : Unit => 0) (fun i : Fin 0 => i.elim0) x)} :=
    { default := ⟨Sum.inl (true, (), ()), by simp [frameDegree, coordinateDegree]⟩
      uniq := fun x => Subtype.ext (hO x) }
  have key : ∀ {α : Type} {i₁ : Fintype α} {i₂ : DecidableEq α} [Subsingleton α] (A : Matrix α α ℝ)
      (k : α) (a : ℝ), A k k = a → @Matrix.det α i₂ i₁ ℝ _ A = a :=
    fun A k a h => (Matrix.det_eq_elem_of_subsingleton A k).trans h
  rw [frameBerezinian, key _ uE.default (1 / 2), key _ uO.default 2]
  · norm_num
  · simp [hO]
  · simp [hE]

/-! ### The library's pushforward -/

/-- The linear map of a fibre integral along a glued manifold is the library's reduction map. -/
theorem fibreMap_eq_reductionMap {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
    (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) (ι : Type)
    [Fintype ι] {m : ℕ} (de : Fin m → ℤ)
    (e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    fibreMap n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg de e M =
      reductionMap G c₁ c₂ c ι de e M := by
  unfold fibreMap reductionMap
  congr 1
  funext a
  rcases a with (x | a) | r <;> simp only [] <;> congr

/-- **A fibre integral along a compatible identification is a residual pushforward.** -/
theorem isResidualPushforward_of_isFibreIntegral {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
    {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf} {ι : Type}
    [Fintype ι] {b₁ b₂ b Φ} (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ) :
    IsResidualPushforward G c₁ c₂ c F Ψ₀ := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, h1, h2, h3, h4, -, -, h5, h6, h7, h8, h9, h10, -⟩ := h
  rw [fibreMap_eq_reductionMap] at h9
  exact ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10⟩

/-- **Non-example:** the constant one has no integral over coordinates that the smaller space
lacks. -/
theorem not_isFibreIntegral_one {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] (aPart : Set N)
    {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] [IsEmpty ρ'] (deg : ρ → ℕ)
    (deg' : ρ' → ℕ) (y : Bool × ι × ρ)
    (Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing) (κ : LaurentSeries ℂ) :
    ¬ ∃ L, IsFibreIntegral n aPart deg deg' (fun x => isEmptyElim x.2.2) L one Ψ₀ κ := by
  rintro ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, hdet, -, hg₀, heq, -, -⟩
  rw [IntervalWitness.comap_one] at heq
  have hg : g [] = 1 := by
    simpa [one, mul, splits, exp, pow] using (congrFun heq []).symm
  have hq : q = 0 := by
    ext r s
    have h := congrArg (PowerSeries.coeff 0)
      (congrFun heq [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩])
    have hc₀ : PowerSeries.constantCoeff (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0 := by
      simpa using hg₀ r s
    simp [mul, splits, exp, pow, one, Finset.sum_range_succ, seriesQuadratic, hg,
      constantCoefficient, hbarMonomial] at h
    rw [hc₀, mul_zero, add_zero] at h
    simpa [(LaurentPolynomial.isUnit_T (R := ℂ) (-1)).ne_zero] using h.symm
  obtain rfl : m = 0 := by
    rcases m with _ | m
    · rfl
    · exact absurd (by rw [hq]; exact Matrix.det_zero) hdet
  rcases σ.symm y with x | r | r
  · exact isEmptyElim x.2.2
  · exact r.elim0
  · exact r.elim0

/-- **A single even line has no fibre integral:** one conjugate pair of degrees `0` and `-1` cannot
be integrated out, whatever the functional, as the power of `ħ` would be half-integral. -/
theorem not_isFibreIntegral_oneEvenLine
    (F : List (compositeSpace 0 (IntervalModel.interval ∅).N Unit Unit
      (IntervalModel.interval ∅).aPart fun _ => 1).Point → StateRing)
    (Ψ₀ : List (compositeSpace 0 (IntervalModel.interval ∅).N Unit Empty
      (IntervalModel.interval ∅).aPart Empty.elim).Point → StateRing) (κ : LaurentSeries ℂ) :
    ¬ ∃ L, IsFibreIntegral 0 (IntervalModel.interval ∅).aPart (fun _ : Unit => 1) Empty.elim
      (fun x => isEmptyElim x.2.2) L F Ψ₀ κ := by
  rintro ⟨_, m, de, e, f, σ, q, g, -, hhom, -, hpair, -, -, hcard, hq, hdet, -⟩
  exact QuantisationTheory.FibreIntegralVariants.not_even_card_of_lineFrame σ
    (fun r y => (hhom r y).1) (fun r => ((hpair r r).2).trans (if_pos rfl))
    (fun r s => (hq r s).2) hdet hcard

/-- **An action has degree zero:** the residual fields of the sphere of dimension six, of form
degrees `0` and `6`, have coordinates of degrees `1`, `-5`, `-2` and `4`, no two of which add up to
zero, so that they cannot be integrated out, whatever the functional. -/
theorem not_isFibreIntegral_sixSphere {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 5)) N] [IsManifold (𝓡 5) ∞ N] (aPart : Set N)
    (F : List (compositeSpace 5 N Unit (Fin 2) aPart ![0, 6]).Point → StateRing)
    (Ψ₀ : List (compositeSpace 5 N Unit Empty aPart Empty.elim).Point → StateRing)
    (κ : LaurentSeries ℂ) :
    ¬ ∃ L, IsFibreIntegral 5 aPart ![0, 6] Empty.elim (fun x => isEmptyElim x.2.2) L F Ψ₀ κ := by
  rintro ⟨_, m, de, e, f, σ, q, g, -, hhom, -, hpair, -, -, -, hq, hdet, -⟩
  have hde : ∀ r, de r = 1 ∨ de r = -5 ∨ de r = -2 ∨ de r = 4 := fun r => by
    obtain ⟨y, hy⟩ : ∃ y, e r y ≠ 0 := by
      by_contra! h
      have h1 := (hpair r r).2
      simp [coordinatePairing, h] at h1
    have hdeg : coordinateDegree ![0, 6] y = de r := by
      by_contra h
      exact hy ((hhom r y).1 h)
    rcases y with ⟨_ | _, ⟨⟩, i⟩ <;> fin_cases i <;> simp [coordinateDegree] at hdeg <;> omega
  obtain rfl : m = 2 := by
    have := Nat.card_congr σ
    rw [Nat.card_sum, Nat.card_sum] at this
    simp at this
    omega
  refine hdet ?_
  rw [show q = 0 from Matrix.ext fun r s => (hq r s).2 (by
    have := hde r
    have := hde s
    omega)]
  exact Matrix.det_zero

/-! ### The class law of the dual forms -/

/-- **The class law of the dual forms is no extra demand:** matrices with the laws of the form
degree, of the pairing and of the differentials that move no class of the forms are a reduction. -/
theorem isResidualReduction_of_classA {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
    {M : Bool → W'.Res → W.Res → ℝ}
    (hdeg : ∀ b t r, W.deg r ≠ W'.deg t → M b t r = 0)
    (hpair : ∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0)
    (hD : ∀ t s, ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s)
    (hD' : ∀ u s, ∑ r, M false u r * W.differential s r = ∑ t, W'.differential t u * M false t s)
    (hA : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, a t * M true t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
      P.classA q β = P.classA q β') :
    IsResidualReduction W W' M :=
  ⟨hdeg, hpair, hD, hD', hA, fun q b β' β _ hval =>
    QuantisationTheory.BVBFV.classB_eq_of_classA_eq M (hdeg true) hpair hD hA q b β' β hval⟩

/-! ### The splitting -/

open QuantisationTheory.BVBFV in
/-- **The splitting is odd-symplectic:** the image of `M` meets its orthogonal in zero, and `L` is a
Lagrangian subspace of this orthogonal: those of its vectors that are orthogonal to `L`. -/
theorem isFibreIntegral_splitting {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {aPart : Set N}
    {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
    {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (h : IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ) :
    (∀ v ∈ Submodule.span ℝ (Set.range M), (∀ x, coordinatePairing n deg v (M x) = 0) → v = 0) ∧
      ∀ v, v ∈ L ↔ (∀ x, coordinatePairing n deg v (M x) = 0) ∧
        ∀ w ∈ L, coordinatePairing n deg v w = 0 := by
  obtain ⟨m, de, e, f, σ, q, g, rfl, -, horth, hdual, hspan, -⟩ := h
  refine ⟨fun v hv h' => eq_zero_of_mem_image_of_orthogonal horth hspan hv h', fun v =>
    (mem_lagrangian_iff horth hspan hdual v).trans (and_congr_right fun _ =>
      ⟨fun h w hw => ?_, fun h r => h _ (Submodule.subset_span ⟨r, rfl⟩)⟩)⟩
  have hle : Submodule.span ℝ (Set.range e) ≤ LinearMap.ker (pairingForm deg n v) :=
    Submodule.span_le.2 fun _ ⟨r, hr⟩ => hr ▸ LinearMap.mem_ker.2 (h r)
  exact LinearMap.mem_ker.1 (hle hw)

/-- **The fibre integral over `L` is unique**, for functionals whose constant does not vanish at
order zero: neither the series nor the factor depends on the frame. -/
theorem isFibreIntegral_unique {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {aPart : Set N}
    {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
    {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Ψ Ψ' : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {κ κ' : LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals _ StateRing) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsFibreIntegral n aPart deg deg' M L F Ψ κ)
    (h' : IsFibreIntegral n aPart deg deg' M L F Ψ' κ') : Ψ = Ψ' ∧ κ = κ' :=
  QuantisationTheory.BVBFV.isFibreIntegral_unique hF h0 h h'

open QuantisationTheory.BVBFV in
/-- The image of a reduction has the pairing of the smaller space. -/
theorem coordinatePairing_of_isResidualReduction {n : ℕ} {P : PolarisedManifold n}
    {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι]
    (hM : IsResidualReduction W W' M) (x x' : Bool × ι × W'.Res) :
    coordinatePairing n W.deg (componentMatrix ι M x) (componentMatrix ι M x') =
      coordinatePairing n W'.deg (componentVector x.1 x.2.1 (Pi.single x.2.2 1))
        (componentVector x'.1 x'.2.1 (Pi.single x'.2.2 1)) :=
  coordinatePairing_reduction hM x x'

/-! ### Hedgehog fibrations -/

open QuantisationTheory.BVBFV in
open scoped Matrix in
/-- **A smaller space of residual fields is the base of a hedgehog fibration:** matrices `M` exhibit
`W'` inside `W` if and only if they are the section, orthogonal to the fibres, of a hedgehog
fibration `π` of the odd symplectic space of residual fields of `W` over that of `W'`, such that the
action is the sum of that of `W'` and one on the fibre, and closed residual fields and their images
under `π` have the same classes. -/
theorem isResidualReduction_iff_hedgehog {n : ℕ} {P : PolarisedManifold n}
    {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι] [Nonempty ι] :
    IsResidualReduction W W' M ↔ ∃ π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g,
      IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
      (∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M ∧ π g v = x ∧
        ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
      (∀ g h (x : residualPart W' ι g) (y : residualPart W' ι h) u w, π g u = 0 → π h w = 0 →
        actionValue W (x.1 ᵥ* reductionMatrix W W' ι M + u.1)
            (y.1 ᵥ* reductionMatrix W W' ι M + w.1) =
          actionValue W' x.1 y.1 + actionValue W u.1 w.1) ∧
      ∀ (q : ℕ) (i : ι),
        (∀ (v : residualPart W ι (1 - q)) (α α' : P.closedA q),
          α.1 = formA W q (fun r => v.1 (true, i, r)) →
          α'.1 = formA W' q (fun t => (π _ v).1 (true, i, t)) → P.classA q α = P.classA q α') ∧
        ∀ (v : residualPart W ι (n - 1 - q)) (β β' : P.closedB q),
          β.1 = formB W q (fun r => v.1 (false, i, r)) →
          β'.1 = formB W' q (fun t => (π _ v).1 (false, i, t)) →
            P.classB q β = P.classB q β' :=
  QuantisationTheory.BVBFV.isResidualReduction_iff_isHedgehog

section Manifolds

open QuantisationTheory.BVBFV Supermanifold TopologicalSpace

variable {V V' : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
  {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}

/-- Every odd symplectic vector space is an odd symplectic manifold. -/
theorem exists_manifold (hb : IsOddSymplectic b) :
    ∃ (Y : Supermanifold.{0}) (s : OddSymplecticStructure Y)
      (l : ∀ g, Dual ℝ (V g) →ₗ[ℝ] Y.functions ⊤), IsVectorSpace b s l :=
  let ⟨_, _, l, h, _⟩ := exists_isVectorSpace hb
  ⟨_, _, l, h⟩

/-- **Hedgehog fibrations are those of odd symplectic manifolds:** let `f` be the morphism that a
linear map `π` of odd symplectic vector spaces gives between them as odd symplectic manifolds.  Then
`π` is a hedgehog fibration if and only if `f` is one: over the members of an open cover it is the
projection of a product with an odd symplectic manifold, by any change of coordinates, and the
changes between these products are connected to the identity. -/
theorem isHedgehog_iff_isHedgehogFibration (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    {Y Y' : Supermanifold.{0}} {s : OddSymplecticStructure Y} {s' : OddSymplecticStructure Y'}
    {l : ∀ g, Dual ℝ (V g) →ₗ[ℝ] Y.functions ⊤} {l' : ∀ g, Dual ℝ (V' g) →ₗ[ℝ] Y'.functions ⊤}
    (hY : IsVectorSpace b s l) (hY' : IsVectorSpace b' s' l') {π : ∀ g, V g →ₗ[ℝ] V' g}
    {f : Supermanifold.Hom Y Y'} (hf : ∀ g a, f.onGlobal (l' g a) = l g (a ∘ₗ π g)) :
    IsHedgehog b b' π ↔ IsHedgehogFibration s s' f :=
  QuantisationTheory.BVBFV.isHedgehog_iff_isHedgehogFibration hb hb' hY hY' hf

end Manifolds

open QuantisationTheory.BVBFV in
open scoped Matrix in
/-- **A smaller space of residual fields is one with an acyclic complement:** matrices `M` exhibit
`W'` inside `W` if and only if

* they embed the residual fields of `W'` into those of `W`, keeping the degrees, the odd symplectic
  form and the differential;
* the residual fields of `W` are the sum of the image and of an orthogonal complement `C`, on which
  the differential is acyclic;
* closed residual fields of `W'` and their images in `W` have the same classes. -/
theorem isResidualReduction_iff_acyclic_complement {n : ℕ} {P : PolarisedManifold n}
    {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι] [Nonempty ι] :
    IsResidualReduction W W' M ↔
      ((∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0) ∧
        (∀ x y : Bool × ι × W'.Res → ℝ, coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M)
          (y ᵥ* reductionMatrix W W' ι M) = coordinatePairing n W'.deg x y) ∧
        reductionMatrix W W' ι M * differentialMatrix W ι =
          differentialMatrix W' ι * reductionMatrix W W' ι M) ∧
      (∃ C : Submodule ℝ (Bool × ι × W.Res → ℝ),
        IsCompl (LinearMap.range (reductionMatrix W W' ι M).vecMulLinear) C ∧
        (∀ u ∈ C, ∀ x, coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) u = 0) ∧
        (∀ u ∈ C, u ᵥ* differentialMatrix W ι ∈ C) ∧
        ∀ u ∈ C, u ᵥ* differentialMatrix W ι = 0 → ∃ v ∈ C, v ᵥ* differentialMatrix W ι = u) ∧
      ∀ (q : ℕ) (a : W'.Res → ℝ) (α α' : P.closedA q), IsHomogeneous W' q a →
        α.1 = formA W q (fun r => ∑ t, a t * M true t r) → α'.1 = formA W' q a →
          P.classA q α = P.classA q α' :=
  QuantisationTheory.BVBFV.isResidualReduction_iff_exists_acyclic

/-! ### The torsion factor -/

/-- **The torsion factor of any space of residual fields does not depend on the gauge fixing, the
coordinates, the reduction or the fibre integral.** -/
theorem isTorsionFactor_residualSpace_unique {n : ℕ} {P : PolarisedManifold n}
    (W : ResidualSpace P) (ι : Type) [Fintype ι] {κ κ' : LaurentSeries ℂ}
    (h : W.IsTorsionFactor ι κ) (h' : W.IsTorsionFactor ι κ') : κ = κ' :=
  QuantisationTheory.BVBFV.isTorsionFactor_unique h h'

/-- **For cohomological residual fields it is the factor in their coordinates.** -/
theorem isTorsionFactor_ofBases {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) (ι : Type) [Fintype ι] (κ : LaurentSeries ℂ) :
    (ResidualSpace.ofBases c).IsTorsionFactor ι κ ↔
      FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) κ :=
  QuantisationTheory.BVBFV.isTorsionFactor_ofBases_iff (c := c) ι

open QuantisationTheory.BVBFV in
/-- **Existence:** every space reduces to the cohomological fields of any gauge fixing and the
Gaussian integral along the reduction exists. -/
theorem exists_reduction_and_integral {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
    {gf : GaugeFixing P} (c : ResidualBases gf) (ι : Type) [Fintype ι] :
    ∃ M Ψ₀ κ₀, IsResidualReduction W (ResidualSpace.ofBases c) M ∧
      ∃ L, IsFibreIntegral n P.aPart W.deg c.gaugeData.deg (componentMatrix ι M) L
        (exp W.residualAction) Ψ₀ κ₀ := by
  obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
  obtain ⟨Ψ₀, κ₀, h⟩ := exists_isFibreIntegral_exp (ι := ι) hM
  exact ⟨M, Ψ₀, κ₀, hM, h⟩

open QuantisationTheory.BVBFV in
/-- **A further reduction:** the torsion factor of a space times the constant of the fibre
integral of its state is the torsion factor of the smaller space. -/
theorem isTorsionFactor_further_reduction {n : ℕ} {P : PolarisedManifold n}
    {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {V : Interaction n P.M ι} (hM : IsResidualReduction W W' M)
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing} {κ κ₀ : LaurentSeries ℂ}
    (hκ : W.IsTorsionFactor ι κ)
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ κ₀) :
    W'.IsTorsionFactor ι (κ * κ₀) :=
  isTorsionFactor_mul_fibreConstant hM hκ h

open QuantisationTheory.BVBFV in
/-- **Berezinian law:** a change of the classes of `H(M, ∂₁M)` by `θ` multiplies it by
`∏ p, |det θ p| ^ ((-1) ^ (p + 1))` for each component. -/
theorem isTorsionFactor_change {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P}
    (c : ResidualBases gf) (c' : ResidualBases gf') (ι : Type) [Fintype ι]
    {κ κ' : LaurentSeries ℂ} (h : (ResidualSpace.ofBases c).IsTorsionFactor ι κ)
    (h' : (ResidualSpace.ofBases c').IsTorsionFactor ι κ') :
    κ' = HahnSeries.single 0 ((basisFactor c c' ^ Fintype.card ι : ℝ) : ℂ) * κ :=
  torsionFactor_change c c' ((isTorsionFactor_ofBases_iff (c := c) ι).1 h)
    ((isTorsionFactor_ofBases_iff (c := c') ι).1 h')

/-! ### Two glued intervals -/

section Mixed

open Set IntervalModel ResidualPushforwardSanity FeynmanDataSanity

/-- The frame of the two seam lines and their conjugates. -/
def seamFrame : (Bool × Unit × rightBases.gaugeData.Res) ⊕ Fin 2 ⊕ Fin 2 ≃
    Bool × Unit × PairRes where
  toFun
    | Sum.inl x => (x.2.2.2 : Fin 0).elim0
    | Sum.inr (Sum.inl r) => ![y₀, y₁] r
    | Sum.inr (Sum.inr r) => ![y₀', y₁'] r
  invFun y := if y = y₀ then Sum.inr (Sum.inl 0) else if y = y₁ then Sum.inr (Sum.inl 1)
    else if y = y₀' then Sum.inr (Sum.inr 0) else Sum.inr (Sum.inr 1)
  left_inv := by
    rintro (x | r | r)
    · exact (x.2.2.2 : Fin 0).elim0
    · fin_cases r <;> simp
    · fin_cases r <;> simp
  right_inv y := by
    rcases coord_cases y with rfl | rfl | rfl | rfl <;> simp

/-- The identification of the glued interval, which has no residual fields. -/
def seamMatrix : Bool × Unit × rightBases.gaugeData.Res → Bool × Unit × PairRes → ℝ :=
  fun x => (x.2.2.2 : Fin 0).elim0

/-- **Example:** the seam weight of two glued intervals integrates to one plus the vertex, with the
factor `i / ħ` of its two odd lines. -/
theorem isFibreIntegral_mixed :
    IsFibreIntegral (ι := Unit) 0 (interval rightEnd).aPart pairDeg rightBases.gaugeData.deg
      seamMatrix (Submodule.span ℝ (Set.range seamLines)) seamWeight
      (one + (PowerSeries.X : StateRing) • one) (HahnSeries.single (-1) Complex.I) := by
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := degree_values
  have hB : frameBerezinian rightBases.gaugeData.deg oddLines seamFrame seamMatrix seamLines
      conjugateLines = 1 := by
    have key : ∀ (p : ℤ → Prop) [DecidablePred p],
        |(Matrix.of fun (x y : {x // p (frameDegree rightBases.gaugeData.deg oddLines x)}) =>
          Sum.elim seamMatrix (Sum.elim seamLines conjugateLines) x.1 (seamFrame y.1)).det| =
            1 := by
      intro p _
      have hd : (Matrix.of fun (x y : {x // p (frameDegree rightBases.gaugeData.deg oddLines x)}) =>
          Sum.elim seamMatrix (Sum.elim seamLines conjugateLines) x.1 (seamFrame y.1)) =
            Matrix.diagonal fun x => if x.1.elim (fun _ => true) Sum.isLeft then 1 else -1 := by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        rcases x with x | x | x
        · exact (x.2.2.2 : Fin 0).elim0
        all_goals rcases y with y | y | y
        all_goals first
          | exact (y.2.2.2 : Fin 0).elim0
          | (fin_cases x <;> fin_cases y <;>
              simp [seamFrame, seamLines, conjugateLines, Matrix.diagonal])
      rw [hd, Matrix.det_diagonal, Finset.abs_prod]
      exact Finset.prod_eq_one fun x _ => by split <;> simp
    rw [frameBerezinian]
    erw [key Even, key Odd]
    rw [div_one]
  refine ⟨2, oddLines, seamLines, conjugateLines, seamFrame, oddMatrix,
    one + (PowerSeries.X : StateRing) • seriesQuadratic oddLines oddMatrix _, rfl, fun r y => ?_,
    fun r x => (x.2.2.2 : Fin 0).elim0, fun r s => ?_, ?_, ?_, ?_, ?_, ?_,
    Submodule.add_mem _ one_mem (Submodule.smul_mem _ _ seriesQuadratic_mem_odd), fun r s => ?_, ?_,
    isSeriesExpectation_add _ _ _ (isSeriesExpectation_one _ _ _)
      (isSeriesExpectation_X _ _ _ (isSeriesExpectation_odd _)), ?_⟩
  · fin_cases r <;> rcases coord_cases y with rfl | rfl | rfl | rfl <;>
      simp [seamLines, conjugateLines, d₀, d₀', d₁, d₁']
  · rw [pairing_eval, pairing_eval]
    fin_cases r <;> fin_cases s <;> simp [seamLines, conjugateLines]
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × PairRes)).span_eq, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [Pi.basisFun_apply]
    rcases coord_cases y with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨0, by simp [seamLines]⟩))
    · rw [← neg_neg (Pi.single _ _), ← Pi.single_neg]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨0, by simp [conjugateLines]⟩))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨1, by simp [seamLines]⟩))
    · rw [← neg_neg (Pi.single _ _), ← Pi.single_neg]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨1, by simp [conjugateLines]⟩))
  · rintro (x | r | r)
    · exact (x.2.2.2 : Fin 0).elim0
    all_goals fin_cases r <;> simp [seamFrame, frameDegree, d₀, d₀', d₁, d₁']
  · rw [Fintype.card_subtype]; decide
  · intro r s
    fin_cases r <;> fin_cases s <;> simp [koszulSign]
  · simp [Matrix.det_fin_two]
  · simp [one]
  · rw [fibreMap_eq_reductionMap (G := mixed) intervalBases univBases rightBases]
    exact comap_seamWeight seamMatrix
  · rw [hB]; exact gaussianFactor_odd.symm

/-- The constant one has no fibre integral there: it has no exponent. -/
theorem not_isFibreIntegral_mixed_one
    (Ψ₀ : List (rightBases.gaugeData.variables Unit).Point → StateRing) (κ : LaurentSeries ℂ) :
    ¬ ∃ L, IsFibreIntegral (ι := Unit) 0 (interval rightEnd).aPart pairDeg rightBases.gaugeData.deg
      (identificationMatrix intervalBases univBases rightBases Unit fun _ => 0) L one Ψ₀ κ :=
  fun h => not_isResidualPushforward_mixed_one Ψ₀
    (isResidualPushforward_of_isFibreIntegral mixed
      (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)
      (isResidualPairing_residualPairing _) (isCompatibleIdentification_mixed _ _ _) h)

end Mixed

/-! ### Scaled coordinates of the interval -/

section Scaled

open IntervalModel IntervalEdge IntervalWitness

/-- **Example:** a change of the coordinate is a reduction. -/
theorem isResidualReduction_scaling (a : ℝˣ) :
    IsResidualReduction (space 1) (space a) (scaling a) :=
  IntervalWitness.isResidualReduction_scaling a

/-- Doubling the coordinate and halving the dual one keeps the pairing but is no reduction: the
classes differ. -/
theorem not_isResidualReduction_doubled :
    ¬ IsResidualReduction (space 1) (space 1) (fun b _ _ => if b then 2 else 2⁻¹) := fun h => by
  have e := h.2.2.2.2.1 0 (fun _ => (1:ℝ)) ((1 : ℝ) • gauge.repA 0 unitClass)
    ((2 : ℝ) • gauge.repA 0 unitClass) (fun t ht => absurd (deg_point 1 t) ht) fun x w => by
      refine ⟨?_, ?_⟩
      · refine (smul_repA_apply 1 x w).trans ?_
        refine Eq.trans ?_ (sum_res 1 _).symm
        exact congrArg ((1:ℝ) * ·) (wedgeValue_chi_one x w).symm
      · refine (smul_repA_apply 2 x w).trans ?_
        refine Eq.trans ?_ (sum_res 1 _).symm
        refine congrArg₂ (· * ·) ?_ (wedgeValue_chi_one x w).symm
        refine Eq.trans ?_ (sum_res 1 _).symm
        exact (one_mul _).symm
  have e2 : (2 : ℝ) • unitClass = (1 : ℝ) • unitClass :=
    (classA_smul 2).symm.trans (e.trans (classA_smul 1))
  have e' : ((2 : ℝ) - 1) • unitClass = 0 := by
    rw [sub_smul]; exact sub_eq_zero.2 e2
  exact ((bases 1).basisA 0).ne_zero _ ((smul_eq_zero.1 e').resolve_left (by norm_num))

/-- **Example:** a change of the coordinate has the factor `|a|⁻¹`. -/
theorem isFibreIntegral_scaling (a : ℝˣ) :
    ∃ L, IsFibreIntegral 0 (interval ∅).aPart (space 1).deg (bases a).gaugeData.deg
      (componentMatrix Unit (scaling a)) L one (scaledRestriction a one)
      (HahnSeries.single 0 ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) :=
  IntervalWitness.isFibreIntegral_scaling a one_mem

/-- **Example:** the torsion factor in the coordinate of one is the phase. -/
theorem isTorsionFactor_space :
    (space 1).IsTorsionFactor Unit (HahnSeries.single 0 (phase 1 1 bettiNone)) :=
  IntervalWitness.isTorsionFactor_space 1

/-- Zero is no torsion factor. -/
theorem not_isTorsionFactor_space_zero : ¬ (space 1).IsTorsionFactor Unit 0 := by
  rintro ⟨gf, c, M, Ψ₀, κ₀, -, -, k, h, t, -, ht, e⟩
  rw [zero_mul, eq_comm, HahnSeries.single_eq_zero_iff] at e
  refine pow_ne_zero _ (mul_ne_zero ?_ (Complex.ofReal_ne_zero.2 ht.pos.ne')) e
  exact mul_ne_zero
    ((Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity))))
    ((Complex.cpow_ne_zero_iff).2 (Or.inl (by simp)))

/-- **The torsion factor of the interval does not depend on the reduction.** -/
theorem isTorsionFactor_space_unique {κ : LaurentSeries ℂ}
    (H : (space 1).IsTorsionFactor Unit κ) : κ = HahnSeries.single 0 (phase 1 1 bettiNone) :=
  IntervalWitness.isTorsionFactor_space_unique H

end Scaled

/-- Every space of residual fields is a smaller space of itself. -/
theorem isResidualReduction_refl {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) :
    IsResidualReduction W W (fun _ t r => if t = r then 1 else 0) := by
  refine ⟨fun b t r h => if_neg fun e => h (by rw [e]), fun t t' => ?_, fun t s => ?_,
    fun u s => ?_, fun q a β' β _ h => ?_, fun q a β' β _ h => ?_⟩
  · simp
  · simp [ite_mul, mul_ite]
  · simp [ite_mul, mul_ite]
  all_goals
    refine congrArg _ (Subtype.ext (Subtype.ext (funext fun x =>
      ContinuousAlternatingMap.ext fun w => ?_)))
    rw [(h x w).1, (h x w).2]
    simp [mul_ite, Finset.sum_ite_eq']

/-! ### A differential -/

section Acyclic

open IntervalModel IntervalPropagator ResidualPushforwardSanity

/-- The space of `t` and `dt` on the mixed interval. -/
abbrev W₂ : ResidualSpace (interval leftEnd) := IntervalWitness.residual

/-- The empty bases of the mixed interval. -/
abbrev c₀ : ResidualBases mixedGauge := IntervalWitness.acyclicBases

/-- The coordinate of `t`. -/
def atT : W₂.Res := (0 : Fin 2)

/-- The coordinate of `dt`. -/
def atDt : W₂.Res := (1 : Fin 2)

/-- They are different. -/
theorem atT_ne_atDt : atT ≠ atDt := fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one

/-- There are no others. -/
theorem residual_cases (r : W₂.Res) : r = atT ∨ r = atDt :=
  match r with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- A sum over the two coordinates. -/
theorem sum_residual (f : W₂.Res → ℝ) : ∑ r, f r = f atT + f atDt := by
  rw [← Finset.sum_pair atT_ne_atDt]
  exact (Finset.sum_congr (Finset.eq_univ_iff_forall.2 fun r => by
    rcases residual_cases r with rfl | rfl <;> simp).symm fun _ _ => rfl)

/-- The differential sends `t` to `dt` and `dt` to zero. -/
theorem differential_residual :
    W₂.differential atT atT = 0 ∧ W₂.differential atT atDt = 1 ∧
      W₂.differential atDt atT = 0 ∧ W₂.differential atDt atDt = 0 :=
  ⟨IntervalWitness.residualDifferential_zero.1, IntervalWitness.residualDifferential_zero.2,
    IntervalWitness.residualDifferential_one 0, IntervalWitness.residualDifferential_one 1⟩

/-- The form degrees. -/
theorem deg_residual : W₂.deg atT = 0 ∧ W₂.deg atDt = 1 := ⟨rfl, rfl⟩

/-- The matrices multiplying the form of the coordinate `r` by `c r` and dividing its dual by it. -/
def rescaling (c : W₂.Res → ℝ) : Bool → W₂.Res → W₂.Res → ℝ :=
  fun b t r => if t = r then (if b then c t else (c t)⁻¹) else 0

/-- **Example:** the same multiple of `t` and `dt` is a reduction. -/
theorem isResidualReduction_rescaling {a : ℝ} (ha : a ≠ 0) :
    IsResidualReduction W₂ W₂ (rescaling fun _ => a) := by
  refine ⟨fun b t r h => if_neg fun e => h (by rw [e]), fun t t' => ?_, fun t s => ?_,
    fun u s => ?_, fun q c β' β _ _ => @Subsingleton.elim _ (subsingleton_left q).1 _ _,
    fun q c β' β _ _ => @Subsingleton.elim _ (subsingleton_left q).2 _ _⟩
  · simp [rescaling, ite_mul, ha]
  · simp [rescaling, ite_mul, mul_comm]
  · simp [rescaling, ite_mul, mul_comm]

/-- Doubling `t` without `dt` keeps the pairing and the classes but is no reduction. -/
theorem not_isResidualReduction_rescaling :
    ¬ IsResidualReduction W₂ W₂ (rescaling fun r => if r = atT then 2 else 1) := fun h => by
  have e := h.2.2.1 atT atDt
  rw [sum_residual, sum_residual] at e
  simp [rescaling, atT_ne_atDt, atT_ne_atDt.symm, differential_residual.2.1] at e

/-- A shear of `t` towards `dt` keeps pairing, differential and classes, but not the form degree:
it is no reduction. -/
theorem not_isResidualReduction_shear {c : ℝ} (hc : c ≠ 0) :
    ¬ IsResidualReduction W₂ W₂ (QuantisationTheory.FibreIntegralVariants.shear c) := fun h => by
  obtain ⟨t, r, hdeg, hne⟩ := QuantisationTheory.FibreIntegralVariants.exists_shear_mixes_degree hc
  exact hne (h.1 true t r hdeg)

/-- **The dual forms:** among the fields `t`, `t²` and their differentials, `t` and `dt` with dual
forms corrected by `c` times the dual of `t²` and `c'` times that of its differential keep form
degree, pairing and classes and commute with the differential of the forms.  They are a smaller
space exactly for `c = c'`, when they commute with the differential of the dual forms as well. -/
theorem isResidualReduction_powers_iff (c c' : ℝ) :
    IsResidualReduction IntervalWitness.powers.space W₂ (IntervalWitness.powersMatrix c c') ↔
      c = c' :=
  ⟨fun h => (IntervalWitness.powersMatrix_differential_dual_iff c c').1 h.2.2.2.1, fun h =>
    ⟨IntervalWitness.powersMatrix_eq_zero c c',
      fun t t' => (IntervalWitness.powersMatrix_pairing c c' t t').trans (by congr),
      IntervalWitness.powersMatrix_differential c c',
      (IntervalWitness.powersMatrix_differential_dual_iff c c').2 h,
      fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).1 _ _,
      fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).2 _ _⟩⟩

/-- **Example:** the empty space is a reduction of that of `t` and `dt`. -/
theorem isResidualReduction_acyclic :
    IsResidualReduction W₂ (ResidualSpace.ofBases c₀) IntervalWitness.acyclicMatrix :=
  ⟨fun _ t => isEmptyElim (α := c₀.gaugeData.Res) t,
    fun t => isEmptyElim (α := c₀.gaugeData.Res) t,
    fun t => isEmptyElim (α := c₀.gaugeData.Res) t,
    fun u => isEmptyElim (α := c₀.gaugeData.Res) u,
    fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).1 _ _,
    fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).2 _ _⟩

/-- The coordinates of the two lines: `z` of `t` and `z⁺` of `dt`. -/
def lineCoordinate : Fin 2 → Bool × Unit × W₂.Res := ![(true, (), atT), (false, (), atDt)]

/-- Their conjugates. -/
def conjugateCoordinate : Fin 2 → Bool × Unit × W₂.Res := ![(false, (), atT), (true, (), atDt)]

/-- The four coordinates. -/
theorem residual_coord_cases (y : Bool × Unit × W₂.Res) :
    y = (true, (), atT) ∨ y = (false, (), atT) ∨ y = (true, (), atDt) ∨ y = (false, (), atDt) := by
  obtain ⟨b, ⟨⟩, r⟩ := y
  rcases residual_cases r with rfl | rfl <;> cases b <;> simp

/-- Their degrees. -/
theorem residual_degree_values :
    coordinateDegree (ι := Unit) W₂.deg (true, (), atT) = 1 ∧
      coordinateDegree (ι := Unit) W₂.deg (false, (), atT) = -2 ∧
      coordinateDegree (ι := Unit) W₂.deg (true, (), atDt) = 0 ∧
      coordinateDegree (ι := Unit) W₂.deg (false, (), atDt) = -1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The lines. -/
def actionLines : Fin 2 → Bool × Unit × W₂.Res → ℝ := fun r => Pi.single (lineCoordinate r) 1

/-- Their conjugates. -/
def actionConjugates : Fin 2 → Bool × Unit × W₂.Res → ℝ :=
  fun r => Pi.single (conjugateCoordinate r) (-1)

/-- The four coordinates as lines and conjugates. -/
def actionFrame : (Bool × Unit × c₀.gaugeData.Res) ⊕ Fin 2 ⊕ Fin 2 ≃
    Bool × Unit × W₂.Res where
  toFun := Sum.elim (fun x => isEmptyElim x.2.2) (Sum.elim lineCoordinate conjugateCoordinate)
  invFun y := if y = lineCoordinate 0 then Sum.inr (Sum.inl 0)
    else if y = lineCoordinate 1 then Sum.inr (Sum.inl 1)
    else if y = conjugateCoordinate 0 then Sum.inr (Sum.inr 0) else Sum.inr (Sum.inr 1)
  left_inv := by
    rintro (x | r | r)
    · exact isEmptyElim x.2.2
    all_goals fin_cases r <;>
      simp [lineCoordinate, conjugateCoordinate, atT_ne_atDt, atT_ne_atDt.symm]
  right_inv y := by
    rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
      simp [lineCoordinate, conjugateCoordinate, atT_ne_atDt, atT_ne_atDt.symm]

/-- Their Berezinian is one. -/
theorem berezinian_action (M : Bool × Unit × c₀.gaugeData.Res → Bool × Unit × W₂.Res → ℝ) :
    frameBerezinian c₀.gaugeData.deg oddLines actionFrame M actionLines actionConjugates = 1 := by
  have key : ∀ (p : ℤ → Prop) [DecidablePred p],
      |(Matrix.of fun (x y : {x // p (frameDegree c₀.gaugeData.deg oddLines x)}) =>
        Sum.elim M (Sum.elim actionLines actionConjugates) x.1 (actionFrame y.1)).det| = 1 := by
    intro p _
    have hd : (Matrix.of fun (x y : {x // p (frameDegree c₀.gaugeData.deg oddLines x)}) =>
        Sum.elim M (Sum.elim actionLines actionConjugates) x.1 (actionFrame y.1)) =
          Matrix.diagonal fun x => if x.1.elim (fun _ => true) Sum.isLeft then 1 else -1 := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      rcases x with x | x | x
      · exact isEmptyElim x.2.2
      all_goals rcases y with y | y | y
      all_goals first
        | exact isEmptyElim y.2.2
        | (fin_cases x <;> fin_cases y <;>
            simp [actionFrame, actionLines, actionConjugates, Matrix.diagonal, lineCoordinate,
              conjugateCoordinate, atT_ne_atDt, atT_ne_atDt.symm])
    rw [hd, Matrix.det_diagonal, Finset.abs_prod]
    exact Finset.prod_eq_one fun x _ => by split <;> simp
  rw [frameBerezinian]
  erw [key Even, key Odd]
  rw [div_one]

/-- The image of a variable under the map of the fibre integral. -/
theorem apply_fibreMap_action
    (M : Bool × Unit × c₀.gaugeData.Res → Bool × Unit × W₂.Res → ℝ)
    (x : ((compositeSpace 0 (interval leftEnd).N Unit c₀.gaugeData.Res
      (interval leftEnd).aPart c₀.gaugeData.deg).prod (lineSpace oddLines)).Point) :
    (fibreMap 0 (interval leftEnd).aPart W₂.deg c₀.gaugeData.deg oddLines
        actionLines M).apply x =
      [match x with
        | ⟨Sum.inl (Sum.inl y), _⟩ => isEmptyElim y.2.2
        | ⟨Sum.inl (Sum.inr a), α⟩ => ⟨Sum.inr a, α⟩
        | ⟨Sum.inr r, v⟩ => ⟨Sum.inl (lineCoordinate r), v⟩] := by
  obtain ⟨(y | a) | r, v⟩ := x
  · exact isEmptyElim y.2.2
  · rfl
  · obtain ⟨d₀, d₀', d₁, d₁'⟩ := residual_degree_values
    have hf : ∀ r : Fin 2, (Finset.univ.filter fun y : Bool × Unit × W₂.Res =>
        coordinateDegree W₂.deg y = oddLines r) = {lineCoordinate r} := by
      intro r
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases r <;> rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
        simp [lineCoordinate, d₀, d₀', d₁, d₁', atT_ne_atDt, atT_ne_atDt.symm]
    show List.map _ (List.map _ (Finset.univ.filter fun y : Bool × Unit × W₂.Res =>
      coordinateDegree W₂.deg y = oddLines r).toList) = _
    rw [hf r, Finset.toList_singleton]
    have h1 : actionLines r (lineCoordinate r) = 1 := Pi.single_eq_same _ _
    simp [h1]
    rfl

/-- The residual action on the two lines. -/
theorem residualAction_lines (r s : Fin 2) (v w : ℝ) :
    W₂.residualAction (ι := Unit)
        [⟨Sum.inl (lineCoordinate r), v⟩, ⟨Sum.inl (lineCoordinate s), w⟩] =
      constantCoefficient (Complex.I * ((v * w * oddMatrix r s : ℝ) : ℂ)) (-1) := by
  obtain ⟨-, D₀₁, -, -⟩ := differential_residual
  obtain ⟨g₀, g₁⟩ := deg_residual
  fin_cases r <;> fin_cases s <;>
    simp [lineCoordinate, ResidualSpace.residualAction, ResidualSpace.actionCoefficient,
      koszulSign, constantCoefficient, hbarMonomial, D₀₁, g₀, g₁]

/-- On the lines the residual action is the quadratic exponent. -/
theorem comap_residualAction
    (M : Bool × Unit × c₀.gaugeData.Res → Bool × Unit × W₂.Res → ℝ) :
    comap (fibreMap 0 (interval leftEnd).aPart W₂.deg c₀.gaugeData.deg oddLines
        actionLines M) (W₂.residualAction (ι := Unit)) =
      seriesQuadratic oddLines oddMatrix _ := by
  funext l
  match l with
  | [] => simp [comap, GradedMap.choices, ResidualSpace.residualAction, seriesQuadratic]
  | [x] =>
    simp [comap, GradedMap.choices, apply_fibreMap_action, ResidualSpace.residualAction,
      seriesQuadratic]
  | [x, y] =>
    obtain ⟨(x | a) | r, v⟩ := x
    · exact isEmptyElim x.2.2
    · simp [comap, GradedMap.choices, apply_fibreMap_action, ResidualSpace.residualAction,
        seriesQuadratic]
    · obtain ⟨(y | a) | s, w⟩ := y
      · exact isEmptyElim y.2.2
      · simp [comap, GradedMap.choices, apply_fibreMap_action, ResidualSpace.residualAction,
          seriesQuadratic]
      · simp only [comap, GradedMap.choices, apply_fibreMap_action, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        exact residualAction_lines r s v w
  | x :: y :: z :: l =>
    refine (List.sum_eq_zero fun u hu => ?_).trans (by simp [seriesQuadratic])
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    match k, length_of_mem_choices _ _ hk with
    | _ :: _ :: _ :: _, _ => simp [ResidualSpace.residualAction]

/-- The residual action of `t` and `dt` is even. -/
theorem hasDegree_residualAction : HasDegree 0 (W₂.residualAction (ι := Unit)) := by
  obtain ⟨D₀₀, D₀₁, D₁₀, D₁₁⟩ := differential_residual
  obtain ⟨g₀, g₁⟩ := deg_residual
  intro l hl
  match l with
  | [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =>
    rcases residual_coord_cases x with rfl | rfl | rfl | rfl <;>
      rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
        simp_all [ResidualSpace.residualAction, ResidualSpace.actionCoefficient,
          constantCoefficient, hbarMonomial, GradedSpace.listDegree, GaugeData.variables,
          compositeSpace, ResidualSpace.gaugeData]
  | [] => rfl
  | [_] => simp [ResidualSpace.residualAction]
  | [⟨Sum.inr _, _⟩, _] => simp [ResidualSpace.residualAction]
  | [⟨Sum.inl _, _⟩, ⟨Sum.inr _, _⟩] => simp [ResidualSpace.residualAction]
  | _ :: _ :: _ :: _ => simp [ResidualSpace.residualAction]

/-- The pairing on the four coordinates. -/
theorem pairing_residual (v w : Bool × Unit × W₂.Res → ℝ) :
    coordinatePairing 0 W₂.deg v w =
      -(v (false, (), atT) * w (true, (), atT) + v (true, (), atT) * w (false, (), atT)) -
      (v (false, (), atDt) * w (true, (), atDt) + v (true, (), atDt) * w (false, (), atDt)) := by
  refine (Fintype.sum_unique _).trans ((sum_residual _).trans ?_)
  simp [koszulSign]
  ring

/-- **Example:** the Gaussian integral of the residual action over the acyclic fields is
`i / ħ`. -/
theorem isFibreIntegral_acyclic :
    IsFibreIntegral 0 (interval leftEnd).aPart W₂.deg c₀.gaugeData.deg
      (componentMatrix Unit IntervalWitness.acyclicMatrix)
      (Submodule.span ℝ (Set.range actionLines)) (exp W₂.residualAction) one
      (HahnSeries.single (-1) Complex.I) := by
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := residual_degree_values
  refine ⟨2, oddLines, actionLines, actionConjugates, actionFrame, oddMatrix, one, rfl,
    fun r y => ?_, fun r x => isEmptyElim x.2.2, fun r s => ?_, ?_, ?_, ?_, ?_, ?_, one_mem,
    fun r s => by simp [one], ?_, isSeriesExpectation_one _ _ _, ?_⟩
  · fin_cases r <;> rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
      simp [actionLines, actionConjugates, lineCoordinate, conjugateCoordinate, d₀, d₀', d₁, d₁',
        atT_ne_atDt, atT_ne_atDt.symm]
  · rw [pairing_residual, pairing_residual]
    fin_cases r <;> fin_cases s <;>
      simp [actionLines, actionConjugates, lineCoordinate, conjugateCoordinate, atT_ne_atDt,
        atT_ne_atDt.symm]
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × W₂.Res)).span_eq, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [Pi.basisFun_apply]
    rcases residual_coord_cases y with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [← neg_neg (Pi.single _ _), ← Pi.single_neg]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
    · rw [← neg_neg (Pi.single _ _), ← Pi.single_neg]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨1, rfl⟩))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨1, rfl⟩))
  · rintro (x | r | r)
    · exact isEmptyElim x.2.2
    all_goals fin_cases r <;>
      simp [actionFrame, lineCoordinate, conjugateCoordinate, frameDegree, d₀, d₀', d₁, d₁']
  · rw [Fintype.card_subtype]; decide
  · intro r s
    fin_cases r <;> fin_cases s <;> simp [koszulSign]
  · simp [Matrix.det_fin_two]
  · rw [BVBFV.comap_exp _ fun b => ?_, comap_residualAction, mul_one']
    exact (twist_of_hasDegree hasDegree_residualAction b).trans (by simp [koszulSign])
  · rw [berezinian_action]; exact gaussianFactor_odd.symm

/-- **Example:** the torsion factor of the space of `t` and `dt` is `- i ħ`: its Gaussian integral
gives back the torsion one of the acyclic interval. -/
theorem isTorsionFactor_residual :
    W₂.IsTorsionFactor Unit (HahnSeries.single 1 (-Complex.I)) := by
  refine ⟨mixedGauge, c₀, IntervalWitness.acyclicMatrix, one, HahnSeries.single (-1) Complex.I,
    isResidualReduction_acyclic, ?_, IntervalEdge.bettiOne,
    IntervalWitness.acyclicClasses, 1, IntervalWitness.acyclicClasses_match,
    IntervalWitness.isRelativeTorsion_acyclic, ?_⟩
  · rw [Subsingleton.elim (fun a b : Unit => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq Unit)]
    exact ⟨_, isFibreIntegral_acyclic⟩
  refine HahnSeries.single_mul_single.trans ?_
  simp [torsionOrder, IntervalEdge.bettiOne, phase, phaseExponent]

/-- Two vectors on two different coordinates: up to sign their determinant is the product of
their values. -/
theorem abs_det_monomial {α : Type} [DecidableEq α] {z : Fin 2 → α} (hz : Function.Injective z)
    {v : Fin 2 → α → ℝ} {p π : Fin 2 → Fin 2} (hp : Function.Injective p)
    (hπ : Function.Injective π) {c : Fin 2 → ℝ} (hv : ∀ r, v r = Pi.single (z (p r)) (c r)) :
    |(Matrix.of fun r s => v r (z (π s))).det| = |c 0 * c 1| := by
  have hp1 : p 1 = if p 0 = 0 then 1 else 0 := by
    have := hp.ne (zero_ne_one (α := Fin 2))
    split <;> omega
  have hπ1 : π 1 = if π 0 = 0 then 1 else 0 := by
    have := hπ.ne (zero_ne_one (α := Fin 2))
    split <;> omega
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, hv, hp1, hπ1]
  generalize p 0 = a
  generalize π 0 = b
  fin_cases a <;> fin_cases b <;> simp [hz.eq_iff, abs_mul]

/-- A coordinate is determined by its degree. -/
theorem coordinate_eq_of_degree {y y' : Bool × Unit × W₂.Res}
    (h : coordinateDegree (ι := Unit) W₂.deg y = coordinateDegree (ι := Unit) W₂.deg y') :
    y = y' := by
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := residual_degree_values
  rcases residual_coord_cases y with rfl | rfl | rfl | rfl <;>
    rcases residual_coord_cases y' with rfl | rfl | rfl | rfl <;>
      simp_all

/-- **The fibre factor of the acyclic fields does not depend on the lines, their conjugates or
the frame:** it is `i / ħ`. -/
theorem fibreFactor_acyclic {ρ' : Type} [Fintype ρ'] [IsEmpty ρ'] {deg' : ρ' → ℕ}
    {M : Bool × Unit × ρ' → Bool × Unit × W₂.Res → ℝ}
    {Ψ₀ : List (compositeSpace 0 (interval leftEnd).N Unit ρ' (interval leftEnd).aPart deg').Point →
      StateRing} {κ₀ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral 0 (interval leftEnd).aPart W₂.deg deg' M L
      (exp W₂.residualAction) Ψ₀ κ₀) :
    κ₀ = HahnSeries.single (-1) Complex.I := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, hhom, -, hpr, -, hσ, -, hq, hdet, -, hg₀, heq, -, rfl⟩ := h
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := residual_degree_values
  obtain rfl : m = 2 := by
    have := Fintype.card_congr σ
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      show Fintype.card W₂.Res = 2 from Fintype.card_fin 2,
      Fintype.card_eq_zero (α := ρ')] at this
    simp at this
    omega
  -- the supports of the lines
  have hne : ∀ r, ∃ y, e r y ≠ 0 := fun r => by
    by_contra hcon
    push Not at hcon
    have := (hpr r r).2
    rw [pairing_residual, if_pos rfl] at this
    simp [hcon] at this
  choose y hy using hne
  have hdeg : ∀ r, coordinateDegree (ι := Unit) W₂.deg (y r) = de r := fun r =>
    not_not.1 fun hc => hy r ((hhom r (y r)).1 hc)
  have hrow : ∀ r, ∃ s, de r + de s = 0 := fun r => by
    by_contra hcon
    push Not at hcon
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero r fun s => (hq r s).2 (hcon s))
  have he : ∀ r, e r = Pi.single (y r) (e r (y r)) := fun r => funext fun z => by
    rcases eq_or_ne z (y r) with rfl | hz
    · simp
    · rw [Pi.single_eq_of_ne hz]
      exact (hhom r z).1 fun hd => hz (coordinate_eq_of_degree (hd.trans (hdeg r).symm))
  have hde : de 0 ≠ de 1 := fun hc => by
    have h01 := (hpr 1 0).2
    have h00 := (hpr 0 0).2
    have h11 := (hpr 1 1).2
    have hy01 : y 0 = y 1 := coordinate_eq_of_degree ((hdeg 0).trans (hc.trans (hdeg 1).symm))
    rw [pairing_residual] at h01 h00 h11
    rw [he 0] at h00
    rw [he 1, ← hy01] at h01 h11
    rcases residual_coord_cases (y 0) with h' | h' | h' | h' <;>
      (rw [h'] at h01 h00 h11
       simp [atT_ne_atDt, atT_ne_atDt.symm] at h01 h00 h11
       rcases h01 with h01 | h01 <;> simp [h01] at h00 h11)
  have hval : ∀ r, de r = 1 ∨ de r = -2 ∨ de r = 0 ∨ de r = -1 := fun r => by
    rw [← hdeg r]
    rcases residual_coord_cases (y r) with h' | h' | h' | h' <;> simp [h', d₀, d₀', d₁, d₁']
  obtain ⟨p, hp, hpd⟩ : ∃ p : Fin 2 → Fin 2, Function.Injective p ∧
      ∀ r, de r = oddLines (p r) := by
    have h0 := hval 0
    have h1 := hval 1
    obtain ⟨s₀, hs₀⟩ := hrow 0
    obtain ⟨s₁, hs₁⟩ := hrow 1
    have hc : de 0 = 1 ∧ de 1 = -1 ∨ de 0 = -1 ∧ de 1 = 1 := by
      fin_cases s₀ <;> fin_cases s₁ <;> simp at hs₀ hs₁ <;> omega
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨id, fun _ _ => id, fun r => by fin_cases r <;> simp [a, b]⟩
    · refine ⟨![1, 0], fun r s => ?_, fun r => by fin_cases r <;> simp [a, b]⟩
      fin_cases r <;> fin_cases s <;> simp
  have hline : ∀ j : Fin 2, coordinateDegree (ι := Unit) W₂.deg (lineCoordinate j) = oddLines j ∧
      coordinateDegree (ι := Unit) W₂.deg (conjugateCoordinate j) = -1 - oddLines j := fun j => by
    fin_cases j <;> simp [lineCoordinate, conjugateCoordinate, d₀, d₀', d₁, d₁']
  have hel : ∀ r, e r = Pi.single (lineCoordinate (p r)) (e r (lineCoordinate (p r))) := fun r => by
    have : y r = lineCoordinate (p r) :=
      coordinate_eq_of_degree ((hdeg r).trans ((hpd r).trans (hline _).1.symm))
    rw [← this]; exact he r
  have hfl : ∀ r, f r = Pi.single (conjugateCoordinate (p r)) (f r (conjugateCoordinate (p r))) :=
    fun r => funext fun z => by
      rcases eq_or_ne z (conjugateCoordinate (p r)) with rfl | hz
      · simp
      · rw [Pi.single_eq_of_ne hz]
        exact (hhom r z).2 fun hd => hz (coordinate_eq_of_degree
          (hd.trans ((congrArg (-1 - ·) (hpd r)).trans (hline _).2.symm)))
  let a : Fin 2 → ℝ := fun r => e r (lineCoordinate (p r))
  let b : Fin 2 → ℝ := fun r => f r (conjugateCoordinate (p r))
  have hab : ∀ r, a r * b r = -1 := fun r => by
    have hrr := (hpr r r).2
    rw [pairing_residual, hel r, hfl r, if_pos rfl] at hrr
    show e r _ * f r _ = -1
    generalize p r = j at hrr ⊢
    fin_cases j <;> simp [lineCoordinate, conjugateCoordinate, atT_ne_atDt, atT_ne_atDt.symm]
      at hrr ⊢ <;> linarith
  -- the quadratic form
  have hqv : ∀ r s, q r s = a r * a s * oddMatrix (p r) (p s) := fun r s => by
    have hF : ∀ z : (W₂.gaugeData.variables Unit).Point, W₂.residualAction [z] = 0 := fun z => by
      obtain ⟨i | i, v⟩ := z <;> rfl
    have hE : ∀ z z' : (W₂.gaugeData.variables Unit).Point,
        exp W₂.residualAction [z, z'] = W₂.residualAction [z, z'] := fun z z' => by
      simp [exp, pow, mul, splits, one, Finset.sum_range_succ, hF]
    have hap : ∀ r, (fibreMap 0 (interval leftEnd).aPart W₂.deg deg' de e M).apply
        ⟨Sum.inr r, (1 : ℝ)⟩ = [⟨Sum.inl (lineCoordinate (p r)), a r⟩] := fun r => by
      have hf : (Finset.univ.filter fun z : Bool × Unit × W₂.Res =>
          coordinateDegree W₂.deg z = de r) = {lineCoordinate (p r)} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hz => coordinate_eq_of_degree (hz.trans ((hpd r).trans (hline _).1.symm)),
          fun hz => hz ▸ (hline _).1.trans (hpd r).symm⟩
      show List.map _ (List.map _ (Finset.univ.filter fun z : Bool × Unit × W₂.Res =>
        coordinateDegree W₂.deg z = de r).toList) = _
      rw [hf, Finset.toList_singleton]
      refine congrArg (fun v : ℝ => [(⟨Sum.inl (lineCoordinate (p r)), v⟩ :
        (W₂.gaugeData.variables Unit).Point)]) ?_
      exact mul_one (e r (lineCoordinate (p r)))
    have hnil : g [] = 1 := by
      simpa [comap, GradedMap.choices, mul, splits, exp, pow, one] using (congrFun heq []).symm
    have h := congrArg (PowerSeries.coeff 0)
      (congrFun heq [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩])
    have hc₀ : PowerSeries.constantCoeff (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0 := by
      simpa using hg₀ r s
    simp only [comap, GradedMap.choices] at h
    erw [hap r, hap s] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at h
    erw [hE, residualAction_lines] at h
    generalize oddMatrix (p r) (p s) = o at h ⊢
    simp [mul, splits, exp, pow, one, Finset.sum_range_succ, seriesQuadratic, hnil,
      constantCoefficient, -Complex.ofReal_mul] at h
    rw [hc₀, mul_zero, add_zero] at h
    have hinj : ∀ u v : ℝ, hbarMonomial (Complex.I * (u : ℂ)) (-1) =
        hbarMonomial (Complex.I * (v : ℂ)) (-1) → u = v := fun u v huv => by
      simp only [hbarMonomial] at huv
      have := mul_right_cancel₀ (LaurentPolynomial.isUnit_T (R := ℂ) (-1)).ne_zero huv
      exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero
        ((LaurentPolynomial.C (R := ℂ)).injective this)
    exact (hinj _ _ h).symm
  -- the determinants
  have hodd : ∀ j : Fin 2, Odd (oddLines j) := fun j => by fin_cases j <;> simp
  have hdo : ∀ r, Odd (de r) := fun r => hpd r ▸ hodd (p r)
  let fd := frameDegree (ι := Unit) deg' de
  have hev : ∀ r, Even (-1 - de r) := fun r => odd_neg_one.sub_odd (hdo r)
  let eO : Fin 2 ≃ {x // Odd (fd x)} := Equiv.ofBijective
    (fun r => ⟨Sum.inr (Sum.inl r), hdo r⟩)
    ⟨fun r s h => Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)), by
      rintro ⟨x | r | r, hx⟩
      · exact isEmptyElim x.2.2
      · exact ⟨r, rfl⟩
      · exact absurd hx (Int.not_odd_iff_even.2 (hev r))⟩
  let eE : Fin 2 ≃ {x // Even (fd x)} := Equiv.ofBijective
    (fun r => ⟨Sum.inr (Sum.inr r), hev r⟩)
    ⟨fun r s h => Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)), by
      rintro ⟨x | r | r, hx⟩
      · exact isEmptyElim x.2.2
      · exact absurd hx (Int.not_even_iff_odd.2 (hdo r))
      · exact ⟨r, rfl⟩⟩
  have hjl : ∀ z : Bool × Unit × W₂.Res,
      (Odd (coordinateDegree W₂.deg z) → ∃ j, z = lineCoordinate j) ∧
      (Even (coordinateDegree W₂.deg z) → ∃ j, z = conjugateCoordinate j) := fun z => by
    rcases residual_coord_cases z with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => ⟨0, rfl⟩, fun hc => absurd hc (by rw [d₀]; decide)⟩
    · exact ⟨fun hc => absurd hc (by rw [d₀']; decide), fun _ => ⟨0, rfl⟩⟩
    · exact ⟨fun hc => absurd hc (by rw [d₁]; decide), fun _ => ⟨1, rfl⟩⟩
    · exact ⟨fun _ => ⟨1, rfl⟩, fun hc => absurd hc (by rw [d₁']; decide)⟩
  choose πO hπO using fun r : Fin 2 => (hjl (σ (eO r).1)).1
    (Int.not_even_iff_odd.1 fun hc => Int.not_even_iff_odd.2 (eO r).2 ((hσ _).1 hc))
  choose πE hπE using fun r : Fin 2 => (hjl (σ (eE r).1)).2 ((hσ _).2 (eE r).2)
  have hinjO : Function.Injective πO := fun r s h =>
    eO.injective (Subtype.ext (σ.injective ((hπO r).trans ((congrArg _ h).trans (hπO s).symm))))
  have hinjE : Function.Injective πE := fun r s h =>
    eE.injective (Subtype.ext (σ.injective ((hπE r).trans ((congrArg _ h).trans (hπE s).symm))))
  have hlinj : Function.Injective lineCoordinate ∧ Function.Injective conjugateCoordinate := by
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [lineCoordinate, conjugateCoordinate]
  have hB : frameBerezinian deg' de σ M e f = |b 0 * b 1| / |a 0 * a 1| := by
    have key : ∀ {α : Type} {i₁ : Fintype α} {i₂ : DecidableEq α} (eq : Fin 2 ≃ α)
        (A : Matrix α α ℝ), @Matrix.det α i₂ i₁ ℝ _ A = (A.submatrix eq eq).det :=
      fun eq A => (Matrix.det_submatrix_equiv_self eq A).symm
    rw [frameBerezinian, key eE, key eO]
    congr 1
    · rw [← abs_det_monomial hlinj.2 hp hinjE hfl]
      refine congrArg abs (congrArg Matrix.det (Matrix.ext fun r s => ?_))
      show f r (σ (eE s).1) = f r (conjugateCoordinate (πE s))
      rw [← hπE s]
    · rw [← abs_det_monomial hlinj.1 hp hinjO hel]
      refine congrArg abs (congrArg Matrix.det (Matrix.ext fun r s => ?_))
      show e r (σ (eO s).1) = e r (lineCoordinate (πO s))
      rw [← hπO s]
  let eF : Fin 2 ≃ {r : Fin 2 // Odd (de r)} := (Equiv.subtypeUnivEquiv hdo).symm
  have hA : (q.submatrix (fun r : {r // Odd (de r)} => r.1) (fun r => r.1)).det =
      (a 0 * a 1) ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self eF, Matrix.det_fin_two]
    show q 0 0 * q 1 1 - q 0 1 * q 1 0 = _
    rw [hqv 0 0, hqv 1 1, hqv 0 1, hqv 1 0]
    have hp01 := hp.ne (zero_ne_one (α := Fin 2))
    generalize p 0 = i at hp01 ⊢
    generalize p 1 = j at hp01 ⊢
    fin_cases i <;> fin_cases j <;> simp at hp01 ⊢ <;> ring
  have hE0 : IsEmpty {r : Fin 2 // Even (de r)} :=
    ⟨fun r => Int.not_even_iff_odd.2 (hdo r.1) r.2⟩
  have hO2 : Fintype.card {r : Fin 2 // Odd (de r)} = 2 :=
    (Fintype.card_congr eF).symm.trans (Fintype.card_fin 2)
  have ha : a 0 * a 1 ≠ 0 := mul_ne_zero (fun h0 => by simpa [h0] using hab 0)
    (fun h0 => by simpa [h0] using hab 1)
  have hb : b 0 * b 1 = (a 0 * a 1)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (a 1 * b 1) * hab 0 - hab 1
  rw [hB, hb, abs_inv, show |a 0 * a 1|⁻¹ / |a 0 * a 1| = (|a 0 * a 1|⁻¹) ^ 2 by
    rw [div_eq_mul_inv, sq], gaussianFactor, Real.sqrt_sq (inv_nonneg.2 (abs_nonneg _))]
  simp only [gaussianNormalisation, Fintype.card_eq_zero, hO2, hA, Real.sqrt_sq_eq_abs, abs_pow]
  simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly,
    Matrix.det_isEmpty]
  have n₀ : ((|a 0| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (abs_ne_zero.2 (left_ne_zero_of_mul ha))
  have n₁ : ((|a 1| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (abs_ne_zero.2 (right_ne_zero_of_mul ha))
  congr 1
  field_simp

/-- **The torsion factor of the space of `t` and `dt` does not depend on the choices.** -/
theorem isTorsionFactor_residual_unique {κ : LaurentSeries ℂ}
    (H : W₂.IsTorsionFactor Unit κ) : κ = HahnSeries.single 1 (-Complex.I) := by
  obtain ⟨gf, c, M, Ψ₀, κ₀, -, hF, k, b, t, -, ht, hκ⟩ := H
  have hc : IsEmpty c.gaugeData.Res := ⟨fun x => by
    have := (subsingleton_left (x.1 : ℕ)).1
    exact (c.basisA x.1).ne_zero x.2 (Subsingleton.elim _ _)⟩
  obtain rfl : k = IntervalEdge.bettiOne := funext fun p =>
    not_not.1 fun h0 => by
      have := (subsingleton_left p).1
      exact (b p).ne_zero ⟨0, Nat.pos_of_ne_zero h0⟩ (Subsingleton.elim _ _)
  obtain rfl : b = IntervalWitness.acyclicClasses := funext fun p =>
    Basis.eq_of_apply_eq fun j => j.elim0
  obtain rfl := ht.unique IntervalWitness.isRelativeTorsion_acyclic
  rw [Subsingleton.elim (fun a b : Unit => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq Unit)] at hF
  rw [fibreFactor_acyclic hF] at hκ
  refine mul_right_cancel₀ (b := HahnSeries.single (-1 : ℤ) Complex.I)
    (HahnSeries.single_ne_zero Complex.I_ne_zero) (hκ.trans ?_)
  refine Eq.trans ?_ HahnSeries.single_mul_single.symm
  simp [torsionOrder, IntervalEdge.bettiOne, phase, phaseExponent]

end Acyclic

end FieldTheoryResults.BVBFV.FibreIntegralSanity

end

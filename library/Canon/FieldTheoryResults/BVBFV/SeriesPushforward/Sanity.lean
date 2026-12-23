/-
Tests for BV pushforwards of series.
-/
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.AcyclicPair
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Scaling
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalReduction
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.EvenPart
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.LineParity
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.OddPower
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.Unique
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward.Witnesses.FresnelLine

/-!
# Tests for BV pushforwards of series

* The image of the smaller coordinates is a symplectic subspace and `L` is Lagrangian in its
  orthogonal.  The pushforward over `L` is unique and again a formal function.
* Without a complement it is a change of coordinates of a half-density: scaled coordinates give the
  square root of the Berezinian.
* An acyclic pair with the weight `exp ((i/ħ) a z z⁺)` gives `2πħ / |a|` or `(i/ħ) |a|`, and the
  moments of this weight.
* From a space of residual fields to itself nothing changes; the fields `t` and `dt` on the interval
  are integrated out with the value `i/ħ`; a map that is symplectic but not one of complexes is not
  allowed.  A state that solves the modified quantum master equation has a pushforward that solves it.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.SeriesPushforwardSanity

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N}

/-! ### General laws -/

section Laws

variable {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
  {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Φ Φ' : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {p : ℕ}

/-- **The splitting is odd symplectic:** `M` is injective, its image meets its orthogonal in zero,
and `L` is a Lagrangian subspace of this orthogonal. -/
theorem isSeriesPushforward_splitting (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) :
    (∀ v : Bool × ι × ρ' → ℝ, ∑ x, v x • M x = 0 → v = 0) ∧
      (∀ v ∈ Submodule.span ℝ (Set.range M), (∀ x, coordinatePairing n deg v (M x) = 0) → v = 0) ∧
      ∀ v, v ∈ L ↔ (∀ x, coordinatePairing n deg v (M x) = 0) ∧
        ∀ w ∈ L, coordinatePairing n deg v w = 0 := by
  obtain ⟨-, hM, m, de, e, f, σ, q, g, z, d, Ψ, ⟨rfl, -, horth, hdual, hspan⟩, -⟩ := h
  refine ⟨fun v hv => eq_zero_of_coordinatePairing_eq_zero (n := n) deg' fun w => ?_,
    fun v hv h' => eq_zero_of_mem_image_of_orthogonal horth hspan hv h', fun v =>
    (mem_lagrangian_iff horth hspan hdual v).trans (and_congr_right fun _ =>
      ⟨fun h w hw => ?_, fun h r => h _ (Submodule.subset_span ⟨r, rfl⟩)⟩)⟩
  · rw [← hM.2, hv]
    simp [coordinatePairing]
  · have hle : Submodule.span ℝ (Set.range e) ≤ LinearMap.ker (pairingForm deg n v) :=
      Submodule.span_le.2 fun _ ⟨r, hr⟩ => hr ▸ LinearMap.mem_ker.2 (h r)
    exact LinearMap.mem_ker.1 (hle hw)

/-- **The pushforward over a Lagrangian subspace is unique**, for functions whose constant does not
vanish at order zero: it does not depend on the frame. -/
theorem isSeriesPushforward_unique (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ p)
    (h' : IsSeriesPushforward n aPart deg deg' M L F Φ' p) : Φ = Φ' :=
  Supplements.SeriesPushforward.eq_of_isSeriesPushforward h0 h h'

/-- **Formal functions are pushed forward to formal functions.** -/
theorem isSeriesPushforward_mem (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) :
    F ∈ formalFunctions _ StateRing ∧ Φ ∈ formalFunctions _ StateRing :=
  ⟨h.1, Supplements.SeriesPushforward.mem_of_isSeriesPushforward h⟩

/-- **Without a complement the pushforward is a change of coordinates:** the function is multiplied
by the square root of the Berezinian. -/
theorem isSeriesPushforward_of_equiv (hM : IsSymplecticEmbedding n deg deg' M)
    (hspan : Submodule.span ℝ (Set.range M) = ⊤) {de : Fin 0 → ℤ} {e f : Fin 0 → Bool × ι × ρ → ℝ}
    (σ : (Bool × ι × ρ') ⊕ Fin 0 ⊕ Fin 0 ≃ Bool × ι × ρ)
    (hσ : ∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x))
    (hF : F ∈ formalFunctions _ StateRing) :
    IsSeriesPushforward n aPart deg deg' M ⊥ F
      (PowerSeries.C (hbarMonomial (Real.sqrt (frameBerezinian deg' de σ M e f) : ℂ) 0) • fun l =>
        (frameMap n aPart deg deg' M de e).comap F (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) := by
  refine ⟨hF, hM, 0, de, e, f, σ, 1, (frameMap n aPart deg deg' M de e).comap F, _, 0, _,
    isLagrangianFrame_noLines hspan, hσ, fun r => r.elim0, ?_, fun r => r.elim0,
    (mul_exponential_noLines _).symm, fun ħ hħ => ?_, fun l => ?_, rfl⟩
  · rw [comap_frameMap M de e hF]
    exact comap_mem _ hF
  · rw [gaussianIntegral_noLines hħ]
    simp
  · rw [expectationValue_noLines]
    exact isValueAtHbar_C _

open Classical in
/-- **Along the identity a function is pushed forward to itself.** -/
theorem isSeriesPushforward_refl (hF : F ∈ formalFunctions _ StateRing) :
    IsSeriesPushforward n aPart deg deg (fun x => Pi.single x 1) ⊥ F F := by
  have hv : ∀ v : Bool × ι × ρ → ℝ, ∑ x, v x • (Pi.single x 1 : Bool × ι × ρ → ℝ) = v := fun v => by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  have hc : (fun l : List (compositeSpace n N ι ρ aPart deg).Point =>
      (frameMap n aPart deg deg (fun x => Pi.single x 1) (fun r : Fin 0 => r.elim0)
        fun r => r.elim0).comap F (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) = F := funext fun l =>
    (comap_frameMap_single (κ := Sum.elim id fun r : Fin 0 => r.elim0) (fun x => rfl)
      (fun r => r.elim0) (fun x => rfl) (fun r => r.elim0) hF _).trans (congrArg F
        (List.map_map.trans ((List.map_congr_left fun x _ => by
          rcases x with ⟨x | x, v⟩ <;> rfl).trans l.map_id)))
  have hB : frameBerezinian deg (fun r : Fin 0 => r.elim0)
      (Equiv.sumEmpty (Bool × ι × ρ) (Fin 0 ⊕ Fin 0)) (fun x => Pi.single x 1) (fun r => r.elim0)
        (fun r => r.elim0) = 1 := by
    rw [frameBerezinian_diagonal (c := fun _ => 1)]
    · simp
    · rintro (x | r | r)
      · exact Pi.single_eq_same _ _
      · exact r.elim0
      · exact r.elim0
    · rintro (x | r | r) (y | s | s) h
      all_goals first
        | exact r.elim0
        | exact s.elim0
        | exact Pi.single_eq_of_ne (fun e => h (congrArg Sum.inl e.symm)) _
  have h := isSeriesPushforward_of_equiv (aPart := aPart) (deg := deg) (deg' := deg)
    (M := fun x => Pi.single x 1) (F := F) ⟨fun x y h => ?_, fun v w => ?_⟩ ?_
    (de := fun r => r.elim0) (e := fun r => r.elim0) (f := fun r => r.elim0)
    (Equiv.sumEmpty (Bool × ι × ρ) (Fin 0 ⊕ Fin 0)) (fun x => ?_) hF
  · rw [hB, hc, Real.sqrt_one, show hbarMonomial ((1 : ℝ) : ℂ) 0 = 1 by simp [hbarMonomial],
      map_one, one_smul] at h
    exact h
  · exact Pi.single_eq_of_ne (fun e => h (by rw [e])) _
  · rw [hv, hv]
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × ι × ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span ⟨y, (Pi.basisFun_apply _ _ _).symm⟩
  · rcases x with x | r | r
    · rfl
    · exact r.elim0
    · exact r.elim0

end Laws

/-! ### Scaled coordinates -/

/-- **Only symplectic changes of coordinates are allowed:** one that multiplies a coordinate and its
conjugate by the same number changes the pairing. -/
theorem not_isSeriesPushforward_dilation {d : ℕ} {c : ℝ} (hc : c ^ 2 ≠ 1)
    {L : Submodule ℝ (Bool × Unit × Unit → ℝ)}
    {F Φ : List (compositeSpace n N Unit Unit aPart fun _ => d).Point → StateRing} :
    ¬ IsSeriesPushforward n aPart (fun _ : Unit => d) (fun _ : Unit => d)
      (fun x y => if x = y then c else 0) L F Φ := fun h => hc (by
  have h1 := h.2.1.2 (Pi.single (true, (), ()) 1) (Pi.single (false, (), ()) 1)
  have h2 : ∀ k : ℤ, koszulSign ℝ 1 k ≠ 0 := fun k => by simp [koszulSign]
  simpa [coordinatePairing, ← pow_two, h2] using h1)

section Scaling

variable {a : ℝ} (ha : a ≠ 0) (d : ℕ)

include ha in
/-- **Half-densities change by the square root of the Berezinian:** an even coordinate `z` scaled by
`a`, and its odd conjugate by `a⁻¹`, give the factor `|a|`, and an odd one `|a|⁻¹`. -/
theorem isSeriesPushforward_scaling
    {Φ : List (compositeSpace n N Unit Unit aPart fun _ => d).Point → StateRing} :
    IsSeriesPushforward n aPart (fun _ : Unit => d) (fun _ : Unit => d) (scaling a) ⊥ one Φ ↔
      Φ = PowerSeries.C (hbarMonomial ((if Even d then |a|⁻¹ else |a| : ℝ) : ℂ) 0) • one := by
  have h : IsSeriesPushforward n aPart (fun _ : Unit => d) (fun _ : Unit => d) (scaling a) ⊥ one
      (PowerSeries.C (hbarMonomial ((if Even d then |a|⁻¹ else |a| : ℝ) : ℂ) 0) • one) := by
    have h := isSeriesPushforward_of_equiv (aPart := aPart)
      (isSymplecticEmbedding_scaling (n := n) ha d) (span_scaling ha) (de := fun r => r.elim0)
      (e := fun r => r.elim0) (f := fun r => r.elim0)
      (Equiv.sumEmpty (Bool × Unit × Unit) (Fin 0 ⊕ Fin 0)) (even_sumEmpty d) one_mem
    rw [sqrt_berezinian_scaling, comap_frameMap_one] at h
    convert h using 2
    funext l
    simp [one]
  refine ⟨fun h' => isSeriesPushforward_unique ?_ h' h, fun e => e ▸ h⟩
  simp [one]

end Scaling

/-! ### An acyclic pair -/

section Pair

open AcyclicPair

variable {ρ' : Type} [Fintype ρ'] [IsEmpty ρ'] {deg' : ρ' → ℕ} (p : ℕ) {a : ℝ} (ha : a ≠ 0)

include ha in
/-- **An acyclic pair is integrated out.**  For the weight `exp ((i/ħ) a z z⁺)` the Gaussian
integral is `2πħ / |a|` when `z` and `z⁺` are even and `(i/ħ) |a|` when they are odd, and the
expectation value of `1 + λ (i/ħ) b z z⁺` is `1 ∓ λ b / a`, as `a + λ b` takes the place of `a`. -/
theorem isSeriesPushforward_pair (b : ℝ)
    {Φ : List (compositeSpace n N Unit ρ' aPart deg').Point → StateRing} :
    IsSeriesPushforward n aPart (deg p) deg' noImage plane (weight p a b) Φ ↔
      Φ = PowerSeries.C (hbarMonomial
          (if Odd p then ((2 * Real.pi / |a| : ℝ) : ℂ) else Complex.I * (|a| : ℝ))
          (if Odd p then 1 else -1)) •
        (1 + PowerSeries.X * PowerSeries.C (hbarMonomial ((-1) ^ p * b / a : ℝ) 0) : StateRing) •
          one := by
  have h : IsSeriesPushforward n aPart (deg p) deg' noImage plane (weight p a b)
      (PowerSeries.C (hbarMonomial
          (if Odd p then ((2 * Real.pi / |a| : ℝ) : ℂ) else Complex.I * (|a| : ℝ))
          (if Odd p then 1 else -1)) •
        (1 + PowerSeries.X * PowerSeries.C (hbarMonomial ((-1) ^ p * b / a : ℝ) 0) : StateRing) •
          one) := by
    refine ⟨weight_mem p a b, ⟨fun x => isEmptyElim x.2.2, fun v w => ?_⟩, 2, lineDegree p, e,
      f n p, frame, unitMatrix p ha, lineFactor p b, _, _, _, isLagrangianFrame n p,
      even_frame p deg', fun r s => ⟨(matrix_spec p a r s).1, fun h => ?_⟩, lineFactor_mem p b,
      coeff_lineFactor p b,
      comap_weight p a b, fun ħ hħ => ?_, isValueAtHbar_factor p ha b, rfl⟩
    · simp [coordinatePairing]
    · exact by_contra fun h' => h ((matrix_spec p a r s).2 h')
    · rw [frameBerezinian_eq_one, Real.sqrt_one, Complex.ofReal_one, mul_one]
      refine (gaussianIntegral_matrix p ha hħ).trans ?_
      split_ifs with hp
      · push_cast
        rw [zpow_one]
        ring
      · rw [zpow_neg_one]
        ring
  exact ⟨fun h' => isSeriesPushforward_unique (by rw [weight_nil]; simp) h' h, fun e => e ▸ h⟩

end Pair

/-! ### Spaces of residual fields -/

section Spaces

variable {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type} [Fintype ι]

open Classical in
/-- **From a space to itself a function is pushed forward to itself.** -/
theorem isPushforward_refl {Ψ Φ : List (W.fields ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctions _ StateRing) (h0 : PowerSeries.coeff 0 (Ψ []) ≠ 0) :
    W.IsPushforward W (fun _ t r => if t = r then 1 else 0) ⊥ Ψ Φ ↔ Φ = Ψ := by
  have hM : IsResidualReduction W W fun _ t r => if t = r then 1 else 0 := by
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
  have h1 : componentMatrix ι (fun _ t r : _ => if t = r then (1 : ℝ) else 0) =
      fun x : Bool × ι × W.Res => Pi.single x 1 := by
    funext x y
    obtain ⟨b, i, r⟩ := x
    obtain ⟨b', i', r'⟩ := y
    by_cases h : (b, i, r) = (b', i', r')
    · rw [← h, Pi.single_eq_same]
      simp [componentMatrix]
    · rw [Pi.single_eq_of_ne (Ne.symm h)]
      simp only [componentMatrix, Prod.mk.injEq] at h ⊢
      split_ifs with h1 h2
      · exact absurd ⟨h1.1, h1.2, h2⟩ h
      · rfl
      · rfl
  have h : W.IsPushforward W (fun _ t r => if t = r then 1 else 0) ⊥ Ψ Ψ :=
    ⟨hM, by rw [h1]; exact isSeriesPushforward_refl hΨ⟩
  exact ⟨fun h' => isSeriesPushforward_unique h0 h'.2 h.2, fun e => e ▸ h⟩

open Classical in
/-- **The modified quantum master equation is kept:** where the state of a theory solves it, as the
hidden faces vanish, a pushforward of the state solves it for the propagator of the larger space. -/
theorem masterOperator_of_isPushforward (V : Interaction n P.M ι) (hn : n ≠ 0)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    {W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {Φ : List (W'.fields ι).Point → StateRing}
    (h : W.IsPushforward W' M L (W.state V) Φ) :
    masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation Φ = 0 := by
  obtain ⟨Ψ, z, d, hΨ, rfl⟩ := (isSeriesPushforward_iff.1 h.2).2.2
  exact (StateScaling.masterOperator_smul _ _).trans (by
    rw [masterOperator_eq_zero_of_isFibreIntegral V hn hcme hV hhidden h.1 ⟨L, hΨ⟩, smul_zero])

end Spaces

/-! ### The master equation -/

section Master

open Classical

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι} {M : Bool → W'.Res → W.Res → ℝ}

/-- **Solutions of the modified quantum master equation are pushed forward to solutions:** the
operator `ħ² Δ + Ω` kills the pushforward of the state of a theory without hidden faces. -/
theorem masterOperator_eq_zero_of_isPushforward (hn : n ≠ 0) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {Φ : List (W'.fields ι).Point → StateRing}
    (h : W.IsPushforward W' M L (W.state V) Φ) :
    masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation Φ = 0 := by
  obtain ⟨hM, -, Ψ₀, z, d, hΨ, rfl⟩ := isPushforward_iff.1 h
  have h1 := masterOperator_eq_zero_of_isFibreIntegral V hn hcme hV hhidden hM ⟨L, hΨ⟩
  rw [StateScaling.masterOperator_smul, h1, smul_zero]

/-- **Another Lagrangian subspace changes the pushforward by an exact term**, for the state of a
theory without hidden faces. -/
theorem exists_masterOperator_eq_sub (hn : n ≠ 0) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    {L₀ L₁ : Submodule ℝ (Bool × ι × W.Res → ℝ)} {Φ₀ Φ₁ : List (W'.fields ι).Point → StateRing}
    (h₀ : W.IsPushforward W' M L₀ (W.state V) Φ₀) (h₁ : W.IsPushforward W' M L₁ (W.state V) Φ₁) :
    ∃ Ψ, masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation Ψ =
      Φ₁ - Φ₀ := by
  obtain ⟨hM, -, Ψ₀, z₀, d₀, hL₀, rfl⟩ := isPushforward_iff.1 h₀
  obtain ⟨-, -, Ψ₁, z₁, d₁, hL₁, rfl⟩ := isPushforward_iff.1 h₁
  obtain ⟨c₀, hc₀, he₀⟩ := exists_homotopyTensor_eventually hM ⟨L₀, hL₀⟩
  obtain ⟨c₁, hc₁, he₁⟩ := exists_homotopyTensor_eventually hM ⟨L₁, hL₁⟩
  obtain ⟨ξ, -, -, -, -, hξ⟩ :=
    exists_primitive_sub_contractionExp hn hcme hV hhidden hM hc₀ hc₁ he₀ he₁
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨M', hM'⟩ := exists_isResidualReduction_ofBases W' c
  obtain ⟨Mc, hMc⟩ := exists_isResidualReduction_ofBases W c
  obtain ⟨Ψ', κ', hκ'⟩ := exists_isFibreIntegral_exp (ι := ι) hM'
  obtain ⟨Ψc, κc, hκc⟩ := exists_isFibreIntegral_exp (ι := ι) hMc
  have hne : κ' ≠ 0 := fibreConstant_ne_zero (isSymplecticEmbedding_componentMatrix hM').1 hκ'
  have hz := mul_right_cancel₀ hne
    ((fibreConstant_eq_mul_of_reduction hM hM' hMc ⟨_, hL₀⟩ hκ' hκc).symm.trans
      (fibreConstant_eq_mul_of_reduction hM hM' hMc ⟨_, hL₁⟩ hκ' hκc))
  have hm : hbarMonomial z₀ d₀ = hbarMonomial z₁ d₁ := by
    ext i
    have h := congrArg (fun x : LaurentSeries ℂ => x.coeff i) hz
    simpa [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, HahnSeries.coeff_single,
      Pi.single_apply, Finsupp.single_apply, eq_comm] using h
  exact ⟨PowerSeries.C (hbarMonomial z₀ d₀) • ξ, by
    rw [StateScaling.masterOperator_smul, hξ, smul_sub, hm]⟩

end Master

/-! ### The interval -/

section Interval

open IntervalModel IntervalPropagator IntervalWitness AcyclicPair ResidualSpace

instance : IsEmpty (ofBases acyclicBases).Res :=
  inferInstanceAs (IsEmpty acyclicBases.gaugeData.Res)

/-- **The acyclic interval:** the residual fields `t` and `dt` have the free action `(i/ħ) z z⁺`,
and its exponential is pushed forward to the constant `i/ħ`. -/
theorem isPushforward_interval {Φ : List ((ofBases acyclicBases).fields Unit).Point → StateRing} :
    residual.IsPushforward (ofBases acyclicBases) acyclicMatrix plane (weight 0 1 0) Φ ↔
      Φ = PowerSeries.C (hbarMonomial Complex.I (-1)) • one := by
  have hM : IsResidualReduction residual (ofBases acyclicBases) acyclicMatrix :=
    ⟨fun _ t => isEmptyElim t, fun t => isEmptyElim t, fun t => isEmptyElim t,
      fun u => isEmptyElim u, fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).1 _ _,
      fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).2 _ _⟩
  have h1 : componentMatrix Unit acyclicMatrix = noImage := funext fun x => isEmptyElim x.2.2
  refine (and_iff_right hM).trans ?_
  rw [h1]
  refine (isSeriesPushforward_pair (p := 0) one_ne_zero 0).trans ?_
  simp [hbarMonomial]

/-- The matrix that doubles the form `t` but not `dt`, and halves its dual. -/
def doubling : Bool → Fin 2 → Fin 2 → ℝ :=
  fun b t r => if t = r then (if t = 0 then (if b then 2 else 2⁻¹) else 1) else 0

/-- **Residual fields are pushed forward along maps of complexes only:** doubling `t` without `dt`
is symplectic, but does not commute with the differential. -/
theorem not_isPushforward_doubling (L : Submodule ℝ (Bool × Unit × Fin 2 → ℝ))
    (Ψ Φ : List (residual.fields Unit).Point → StateRing) :
    IsSymplecticEmbedding 0 residual.deg residual.deg (componentMatrix Unit doubling) ∧
      ¬ residual.IsPushforward residual doubling L Ψ Φ := by
  have h1 : ∀ x : Bool × Unit × Fin 2, componentMatrix Unit doubling x =
      Pi.single x (doubling x.1 x.2.2 x.2.2) := fun ⟨b, ⟨⟩, r⟩ => funext fun ⟨b', ⟨⟩, r'⟩ => by
    cases b <;> cases b' <;> fin_cases r <;> fin_cases r' <;> simp [componentMatrix, doubling]
  have h2 : ∀ v : Bool × Unit × Fin 2 → ℝ, ∑ x, v x • componentMatrix Unit doubling x =
      fun x => v x * doubling x.1 x.2.2 x.2.2 := fun v => funext fun y => by
    simp [h1, Finset.sum_apply, Pi.single_apply]
  refine ⟨⟨fun x y h => ?_, fun v w => ?_⟩, fun h => ?_⟩
  · exact (congrFun (h1 x) y).trans (Pi.single_eq_of_ne (fun e => h (by rw [e])) _)
  · refine (congrArg₂ (coordinatePairing 0 (deg 0)) (h2 v) (h2 w)).trans ?_
    refine (coordinatePairing_eq 0 0 _ _).trans (Eq.trans ?_ (coordinatePairing_eq 0 0 v w).symm)
    simp only [line, conjugate, doubling, Matrix.cons_val_zero, Matrix.cons_val_one, if_true,
      one_ne_zero, if_false, Bool.false_eq_true]
    ring
  · have e := h.1.2.2.1 (0 : Fin 2) (1 : Fin 2)
    have e' : ∑ r : Fin 2, doubling true 0 r * residualDifferential r 1 =
      ∑ u : Fin 2, residualDifferential 0 u * doubling true u 1 := e
    simp [doubling, residualDifferential_zero] at e'

end Interval

end FieldTheoryResults.BVBFV.SeriesPushforwardSanity

/-! ### Roots of `ħ` -/

namespace Supplements.SeriesPushforwardTests

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.SeriesPushforwardSanity

set_option maxSynthPendingDepth 3

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι : Type} [Fintype ι]

/-- **The root of `ħ`** has an odd power exactly if `L` has oddly many even coordinates. -/
theorem even_finrank_iff {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
    {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Φ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {p : ℕ}
    (h : IsSeriesPushforward n aPart deg deg' M L F Φ p) :
    Even (Module.finrank ℝ ↥(L ⊓ Submodule.pi {y | Odd (coordinateDegree deg y)} fun _ => ⊥)) ↔
      Even p :=
  SeriesPushforward.even_finrank_iff h

open EvenLine in
/-- **One even coordinate gives `√ħ`.**  For the weight `exp ((i/ħ) a t² / 2)` the Gaussian integral
is `√(2πħ / |a|)` times `exp (iπ/4)` or its conjugate, with the sign of `a`, and the expectation
value of `1 + λ (i/ħ) b t² / 2` is `1 - λ b / 2a`. -/
theorem isSeriesPushforward_evenLine {ρ' : Type} [Fintype ρ'] [IsEmpty ρ'] {deg' : ρ' → ℕ} {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) {Φ : List (compositeSpace n N Unit ρ' aPart deg').Point → StateRing} :
    IsSeriesPushforward n aPart deg deg' noImage (Submodule.span ℝ (Set.range e)) (weight a b) Φ 1 ↔
      Φ = PowerSeries.C (hbarMonomial (Real.sqrt (2 * Real.pi / |a|) *
          Complex.exp (Complex.I * Real.pi / 4 * (SignType.sign a : ℤ))) 0) •
        (1 + PowerSeries.X * PowerSeries.C (hbarMonomial (-(b / (2 * a)) : ℝ) 0) : StateRing) •
          one :=
  ⟨fun h => isSeriesPushforward_unique (by rw [weight_nil]; simp) h
    (isSeriesPushforward_weight ha b), fun h => h ▸ isSeriesPushforward_weight ha b⟩

/-- **Between spaces of residual fields no root of `ħ` occurs:** the complement is acyclic. -/
theorem isPushforward_of_isSeriesPushforward {P : PolarisedManifold n} {W W' : ResidualSpace P}
    {M : Bool → W'.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M)
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)} {Ψ : List (W.fields ι).Point → StateRing}
    {Φ : List (W'.fields ι).Point → StateRing} {p : ℕ}
    (h : IsSeriesPushforward n P.aPart W.deg W'.deg (componentMatrix ι M) L Ψ Φ p) :
    Even p ∧ W.IsPushforward W' M L Ψ (PowerSeries.C (hbarMonomial 1 (p / 2 : ℕ)) • Φ) :=
  SeriesPushforward.isPushforward_of_isSeriesPushforward hM h

end Supplements.SeriesPushforwardTests

end

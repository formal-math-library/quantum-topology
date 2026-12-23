/-
The infinitesimal rule for changes of data gives changes of data.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# The infinitesimal rule for changes of data

In the source the boundary operator and the state change along a family of data by
`dΩ/dt = [Ω, τ]` and `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`.  Here the families are polynomials in the time
`t` in each order of the vertex variable.  The states at the two ends of such a family are related by
a change of data, whose operator is the path ordered exponential of `-τ`.
-/

open scoped Manifold ContDiff Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ChangeOfDataSanity

open _root_.BVBFV StatementNotions.BVBFV QuantisationTheory.BVBFV

/-- Series in the vertex variable with polynomials in the time `t` as coefficients. -/
abbrev TimeRing : Type := PowerSeries (LaurentPolynomial ℂ)[X]

section Extension

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {τ Ω : (List ((G.boundaryData G.eta).variables ι).Point → TimeRing) →ₗ[TimeRing]
    List ((G.boundaryData G.eta).variables ι).Point → TimeRing}
  {F : List (G.variables ι).Point → TimeRing}

/-- An extended family of operators at one time. -/
theorem evalTime_extendTime (a : LaurentPolynomial ℂ) : evalTime a ∘ extendTime G.eta τ F =
    extendToResidual G G.eta (timeValue τ a) (evalTime a ∘ F) :=
  funext fun l => (map_mul (evalTime a) _ _).trans (congrArg₂ (· * ·) (map_intCast _ _)
    (congrFun (timeValue_evalTime τ a (F ∘ withResidualTail G.eta l)).symm _))

/-- The dependence of a family on boundary variables. -/
theorem comp_withResidualTail_mem (hF : F ∈ timeFunctionals ι G) (l : List (G.variables ι).Point) :
    F ∘ withResidualTail G.eta l ∈ timeFunctionals ι (G.boundaryData G.eta) :=
  mem_timeFunctionals_of_evalTime fun r =>
    have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
    have h' := isSymmetricFunctional_comp_withResidualTail (G := G) ⟨h.1, h.2⟩ l
    ⟨h'.1, h'.2⟩

/-- The derivative of an extended family of operators. -/
theorem timeDeriv_extendTime (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = τ (Ω F) - Ω (τ F)) (hF : F ∈ timeFunctionals ι G) :
    timeDeriv ∘ extendTime G.eta Ω F - extendTime G.eta Ω (timeDeriv ∘ F) =
      extendTime G.eta τ (extendTime G.eta Ω F) - extendTime G.eta Ω (extendTime G.eta τ F) := by
  rw [extendTime_extendTime, extendTime_extendTime]
  funext l
  have hc : timeDeriv (boundarySortingSign G.eta l : TimeRing) = 0 :=
    (congrArg timeDeriv (map_intCast (constTime (A := LaurentPolynomial ℂ)) _).symm).trans
      (timeDeriv_constTime _)
  have e : ∀ Y F, extendTime G.eta Y F l = (boundarySortingSign G.eta l : TimeRing) *
    Y (F ∘ withResidualTail G.eta l) (l.filterMap (boundaryPart? G G.eta)) := fun Y F => rfl
  have h := congrFun (hΩ _ (comp_withResidualTail_mem hF l))
    (l.filterMap (boundaryPart? G G.eta))
  simp only [Pi.sub_apply, Function.comp_apply] at h ⊢
  rw [e, e, e, e, LinearMap.comp_apply, LinearMap.comp_apply, timeDeriv_mul, hc, zero_mul,
    zero_add, ← mul_sub, ← mul_sub]
  exact congrArg _ h

variable (hτ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
  τ F ∈ timeFunctionals ι (G.boundaryData G.eta))

include hτ

/-- A family of operators at one time. -/
theorem isFunctionalOperator_timeValue (a : LaurentPolynomial ℂ) :
    IsFunctionalOperator G (timeValue τ a) where
  map_symmetric hF :=
    have h := evalTime_mem (hτ _ (constTime_mem_timeFunctionals hF.1 hF.2)) a
    ⟨h.1, h.2⟩
  map_add _ _ := map_add _ _ _
  map_smul b _ _ := map_smul _ b _

/-- An extended family of operators keeps the families. -/
theorem extendTime_mem (hF : F ∈ timeFunctionals ι G) :
    extendTime G.eta τ F ∈ timeFunctionals ι G :=
  mem_timeFunctionals_of_evalTime fun r => by
    have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
    have h' := (isFunctionalOperator_timeValue hτ (r : LaurentPolynomial ℂ)).isSymmetricFunctional
      ⟨h.1, h.2⟩
    rw [evalTime_extendTime]
    exact ⟨h'.1, h'.2⟩

variable (hdeg : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta), ∀ m, HasDegree m F →
  HasDegree m (τ F))

include hdeg

omit hτ in
/-- A family of operators of degree zero at one time. -/
theorem hasDegree_timeValue (a : LaurentPolynomial ℂ)
    {f : List ((G.boundaryData G.eta).variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional (G := G.boundaryData G.eta) f) {m : ℤ} (hm : HasDegree m f) :
    HasDegree m (timeValue τ a f) := fun l hl =>
  (congrArg (evalTime a) (hdeg _ (constTime_mem_timeFunctionals hf.1 hf.2) m
    (fun l hl => (congrArg constTime (hm l hl)).trans (map_zero _)) l hl)).trans (map_zero _)

omit hτ in
/-- Its extension keeps degrees. -/
theorem hasDegree_extendTime (hF : F ∈ timeFunctionals ι G) {m : ℤ} (hm : HasDegree m F) :
    HasDegree m (extendTime G.eta τ F) := fun l hl => eq_of_evalTime_eq fun r => by
  have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
  refine (congrFun (evalTime_extendTime (r : LaurentPolynomial ℂ)) l).trans
    (Eq.trans (IsFunctionalOperator.hasDegree (G := G)
      (fun hf _ hm => hasDegree_timeValue hdeg (r : LaurentPolynomial ℂ) hf hm) ⟨h.1, h.2⟩
      (fun l hl => (congrArg _ (hm l hl)).trans (map_zero _)) l hl) (map_zero _).symm)

variable [Fintype ι]

/-- Its extension commutes with the Laplacian of the residual fields. -/
theorem extendTime_laplacianFamily (hF : F ∈ timeFunctionals ι G) {m : ℤ} (hm : HasDegree m F) :
    extendTime G.eta τ (laplacianFamily G F) = laplacianFamily G (extendTime G.eta τ F) :=
  funext_evalTime fun r => by
    have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
    have e : ∀ F : List (G.variables ι).Point → TimeRing,
        evalTime (r : LaurentPolynomial ℂ) ∘ laplacianFamily G F =
          residualLaplacian G (evalTime (r : LaurentPolynomial ℂ) ∘ F) :=
      fun F => funext (evalTime_laplacianFamily G _ F)
    rw [evalTime_extendTime, e, e, evalTime_extendTime]
    exact (isFunctionalOperator_timeValue hτ _).extendToResidual_residualLaplacian
      (fun hf _ hm => hasDegree_timeValue hdeg (r : LaurentPolynomial ℂ) hf hm) ⟨h.1, h.2⟩
      (k := m) fun l hl => (congrArg _ (hm l hl)).trans (map_zero _)

variable (G Ω) in
/-- The family `ħ² Δ + Ω`. -/
def timeMaster :
    (List (G.variables ι).Point → TimeRing) →ₗ[TimeRing] List (G.variables ι).Point → TimeRing :=
  constTime (constantCoefficient 1 2) • laplacianFamily G + extendTime G.eta Ω

/-- **The family `ħ² Δ + Ω` follows the same rule as `Ω`.** -/
theorem timeDeriv_timeMaster (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = τ (Ω F) - Ω (τ F)) (hF : F ∈ timeFunctionals ι G)
    {m : ℤ} (hm : HasDegree m F) :
    timeDeriv ∘ timeMaster G Ω F - timeMaster G Ω (timeDeriv ∘ F) =
      extendTime G.eta τ (timeMaster G Ω F) - timeMaster G Ω (extendTime G.eta τ F) := by
  have h := timeDeriv_extendTime hΩ hF
  have hd : timeDeriv ∘ laplacianFamily G F = laplacianFamily G (timeDeriv ∘ F) := by
    funext l
    simp only [laplacianFamily, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, map_sum,
      koszulSign, ← zsmul_eq_mul, map_zsmul]
  have hc : timeDeriv ∘ (constTime (constantCoefficient 1 2) • laplacianFamily G F) =
      constTime (constantCoefficient 1 2) • laplacianFamily G (timeDeriv ∘ F) := by
    rw [← hd]
    funext l
    simp [timeDeriv_mul, timeDeriv_constTime]
  have ha : ∀ F' F'' : List (G.variables ι).Point → TimeRing,
      timeDeriv ∘ (F' + F'') = timeDeriv ∘ F' + timeDeriv ∘ F'' := fun F' F'' =>
    funext fun l => map_add _ _ _
  simp only [timeMaster, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [ha, hc, extendTime_laplacianFamily hτ hdeg hF hm, add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub, h]

/-- **The end of a family of states**: up to a value of `ħ² Δ + Ω` the operators transport it. -/
theorem exists_evalTime_one (hτ₀ : ∀ F l, (τ F l).constantCoeff = 0)
    (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = τ (Ω F) - Ω (τ F))
    {ψ χ : List (G.variables ι).Point → TimeRing} (hψ : ψ ∈ timeFunctionals ι G)
    (hχ : χ ∈ timeFunctionals ι G) {m : ℤ} (hm : HasDegree m χ)
    (h : timeDeriv ∘ ψ = extendTime G.eta τ ψ + timeMaster G Ω χ) :
    ∃ ξ ∈ timeFunctionals ι G, HasDegree m ξ ∧ evalTime 1 ∘ ψ =
      extendToResidual G G.eta (pathExponential τ) (evalTime 0 ∘ ψ) +
        evalTime 1 ∘ timeMaster G Ω ξ := by
  obtain ⟨ξ, hξ, he⟩ := exists_evalTime_one_eq (M := timeMaster G Ω)
    (fun F l => by simp [extendTime, hτ₀])
    (isPathInvariant_timeFunctionals_inf (fun F hF => extendTime_mem hτ hF)
      fun F hF hm => hasDegree_extendTime hdeg hF hm)
    (fun F hF => timeDeriv_timeMaster hτ hdeg hΩ hF.1 hF.2) ⟨hχ, hm⟩ h
  exact ⟨ξ, hξ.1, hξ.2, he.trans
    (congrArg (· + _) (pathExponential_extendTime hτ₀ (evalTime_mem hψ 0).1))⟩

omit hτ hdeg in
/-- The family `ħ² Δ + Ω` at one time. -/
theorem evalTime_timeMaster [T2Space N] [CompactSpace N] {V : Interaction n M ι}
    {oN : Manifold.Orientation (𝓡 n) N} (hn : n ≠ 0) (hA : IsClopen G.aPart)
    {a : LaurentPolynomial ℂ} (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      evalTime a ∘ Ω F = boundaryOperator V (G.boundaryData G.eta) oN (evalTime a ∘ F))
    (hF : F ∈ timeFunctionals ι G) :
    evalTime a ∘ timeMaster G Ω F = masterOperator V G oN (evalTime a ∘ F) := by
  funext l
  have h := congrFun (hΩ _ (comp_withResidualTail_mem hF l))
    (l.filterMap (boundaryPart? G G.eta))
  refine (map_add (evalTime a) _ _).trans (congrArg₂ (· + ·)
    ((map_mul (evalTime a) _ _).trans (congrArg₂ (· * ·) (evalTime_constTime _ _)
      (evalTime_laplacianFamily G a F l))) ((map_mul (evalTime a) _ _).trans ?_))
  rw [boundaryOperator_eq_extend G hA V oN hn (evalTime_mem hF a).1 l]
  exact congrArg₂ (· * ·) (map_intCast _ _) h

end Extension

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} [Fintype ι] [Fintype ρ] {deg : ρ → ℕ}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W' : ResidualSpace P}

/-- The BV Laplacian of the residual fields on families. -/
def timeLaplacian (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → TimeRing)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) : TimeRing :=
  ∑ i : ι, ∑ r : ρ, koszulSign TimeRing 1 (1 + n * (1 - deg r)) *
    F (⟨Sum.inl (false, i, r), (1 : ℝ)⟩ :: ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ :: l)

omit [Fintype ι] in
-- the matchers of the two definitions agree only by unfolding
set_option smartUnfolding false in
/-- The two extensions of a family of operators agree. -/
theorem onBoundaryFields_eq_extendTime (η : P.PairForm n)
    (u : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing) →ₗ[TimeRing]
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing)
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → TimeRing) :
    onBoundaryFields u F = extendTime (G := coordinateData P deg η) η u F :=
  rfl

/-- The equation for a family of states in terms of `ħ² Δ + Ω`. -/
theorem timeDeriv_eq_timeMaster (η : P.PairForm n)
    {Ω τ : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing) →ₗ[TimeRing]
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing}
    {ψ χ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → TimeRing}
    (h : timeDeriv ∘ ψ = constTime (hbarPower 1 2) • timeLaplacian χ + onBoundaryFields Ω χ -
      onBoundaryFields τ ψ) :
    timeDeriv ∘ ψ = extendTime (G := coordinateData P deg η) η (-τ) ψ +
      timeMaster (coordinateData P deg η) Ω χ := by
  rw [h, onBoundaryFields_eq_extendTime η, onBoundaryFields_eq_extendTime η]
  have e : extendTime (G := coordinateData P deg η) η (-τ) ψ =
      -extendTime (G := coordinateData P deg η) η τ ψ := funext fun l => mul_neg _ _
  rw [e, sub_eq_neg_add]
  rfl

/-- **The infinitesimal rule gives changes of data.**  Let `Ω_t` be a family with
`dΩ/dt = Ω τ - τ Ω` that joins the boundary operators of `W` and `W'`, with `τ` of degree zero and
without a term of order zero in the vertex variable, and let `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`, with `χ`
of degree `-1`.  Then the path ordered exponential of `-τ` relates the states `ψ₀` and `ψ₁`. -/
theorem isChangeOfData_of_family (hn : n ≠ 0)
    {Ω τ : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing) →ₗ[TimeRing]
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing}
    (hτ₀ : ∀ F l, (τ F l).constantCoeff = 0)
    (hτ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      τ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing ∧
        ∀ m, HasDegree m F → HasDegree m (τ F))
    (hΩ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = Ω (τ F) - τ (Ω F))
    (h₀ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      evalTime 0 ∘ Ω F = W.boundaryOperator V (evalTime 0 ∘ F))
    (h₁ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      evalTime 1 ∘ Ω F = W'.boundaryOperator V (evalTime 1 ∘ F))
    {ψ χ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → TimeRing}
    (hψ : ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg TimeRing)
    (hχ : χ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg TimeRing) (hdeg : HasDegree (-1) χ)
    (h : timeDeriv ∘ ψ = constTime (hbarPower 1 2) • timeLaplacian χ + onBoundaryFields Ω χ -
      onBoundaryFields τ ψ) :
    W.IsChangeOfData V W' (pathExponential (-τ)) (evalTime 0 ∘ ψ) (evalTime 1 ∘ ψ) := by
  have hZ₀ : ∀ F l, PowerSeries.constantCoeff ((-τ) F l) = 0 := fun F l => by simp [hτ₀]
  have hZ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      (-τ) F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing := fun F hF =>
    neg_mem (hτ F hF).1
  have hZd : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing, ∀ m,
      HasDegree m F → HasDegree m ((-τ) F) := fun F hF m hm l hl =>
    neg_eq_zero.2 ((hτ F hF).2 m hm l hl)
  have hZΩ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = (-τ) (Ω F) - Ω ((-τ) F) := fun F hF => by
    rw [hΩ F hF, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    abel
  have hu : IsBoundaryConjugation W.gaugeData W'.propagator V.toInteraction P.boundaryOrientation
      (pathExponential (-τ)) :=
    isBoundaryConjugation_pathExponential V.toInteraction W'.propagator P.boundaryOrientation
      (G := W.gaugeData) hZ₀ (fun F hF => ⟨(hZ F ⟨hF.1, hF.2⟩).1, (hZ F ⟨hF.1, hF.2⟩).2⟩)
      (fun m F hF => hZd F ⟨hF.1, hF.2⟩ m) (fun F hF => hZΩ F ⟨hF.1, hF.2⟩)
      (fun F hF => (h₀ F ⟨hF.1, hF.2⟩).trans
        (W.boundaryOperator_eq_of_mem V (evalTime_mem hF 0).1 _ _))
      (fun F hF => (h₁ F ⟨hF.1, hF.2⟩).trans
        (W'.boundaryOperator_eq_of_mem V (evalTime_mem hF 1).1 _ _))
  obtain ⟨ξ, hξ, hm, he⟩ := exists_evalTime_one (G := coordinateData P deg W'.propagator)
    (τ := -τ) (Ω := Ω) (ψ := ψ) (χ := χ) (m := -1)
    (fun F hF => ⟨(hZ F ⟨hF.1, hF.2⟩).1, (hZ F ⟨hF.1, hF.2⟩).2⟩)
    (fun F hF => hZd F ⟨hF.1, hF.2⟩) hZ₀ (fun F hF => hZΩ F ⟨hF.1, hF.2⟩) ⟨hψ.1, hψ.2⟩
    ⟨hχ.1, hχ.2⟩ hdeg (timeDeriv_eq_timeMaster W'.propagator h)
  have hψ₀ := evalTime_mem (G := coordinateData P deg W'.propagator) ⟨hψ.1, hψ.2⟩ 0
  have hξ₁ := evalTime_mem hξ 1
  have e₁ : evalTime 1 ∘ timeMaster (coordinateData P deg W'.propagator) Ω ξ =
      W'.coordinateMaster V (evalTime 1 ∘ ξ) :=
    (evalTime_timeMaster (G := coordinateData P deg W'.propagator) (V := V.toInteraction)
      (oN := P.boundaryOrientation) hn P.isClopen_aPart (fun F hF => (h₁ F ⟨hF.1, hF.2⟩).trans
        (W'.boundaryOperator_eq_of_mem V (evalTime_mem hF 1).1 _ _)) hξ).trans
      (W'.coordinateMaster_eq_of_mem V hξ₁.1).symm
  exact ResidualSpace.isChangeOfData_of_isBoundaryConjugation hu ⟨hψ₀.1, hψ₀.2⟩ ⟨hξ₁.1, hξ₁.2⟩
    (fun l hl => (congrArg (evalTime 1) (hm l hl)).trans (map_zero _)) (he.trans
      (congrArg₂ (· + ·) (onBoundaryFields_eq W'.propagator W'.propagator _ _).symm e₁))

end FieldTheoryResults.BVBFV.ChangeOfDataSanity

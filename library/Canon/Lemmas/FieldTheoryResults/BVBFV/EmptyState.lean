/-
The state of the empty manifold without interaction.
-/
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyModel
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptySpace
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFibre
import Canon.FieldTheoryResults.BVBFV.FibreIntegral

/-!
# The empty manifold without interaction

All variables are zero, so a functional is its constant term: the state is the constant one, the
torsion is one, and the pairing of two constants along nothing is their product.

## Main results

* `FieldTheoryResults.BVBFV.EmptyStateModel.isTorsionFactor_space`
* `FieldTheoryResults.BVBFV.EmptyStateModel.isFibreIntegral_one`
* `FieldTheoryResults.BVBFV.EmptyStateModel.isCompositeSeamPairing_one`
* `FieldTheoryResults.BVBFV.EmptyStateModel.isCompositeSeamPairing_mul`: without seam the pairing is the
  product, and `seamPairing_nil`: on no variables every pairing is.
-/

open scoped Manifold ContDiff
open Module Manifold Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.EmptyStateModel

open _root_.BVBFV _root_.BVBFV.EmptyModel EmptyPieceModel FreeModel

/-- The residual fields of nothing. -/
abbrev space : ResidualSpace (emptyPiece 0) := FieldTheoryResults.BVBFV.EmptyModel.emptySpace 0

instance : IsEmpty space.Res := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptyBases.gaugeData.Res :=
  inferInstanceAs (IsEmpty (ResidualSpace.ofBases emptyBases).Res)

/-- Variables over no points are zero. -/
theorem point_eq_zero {ι ρ : Type} [IsEmpty ρ] {s : Set (emptyPiece 0).N} {deg : ρ → ℕ}
    (x : (compositeSpace 0 (emptyPiece 0).N ι ρ s deg).Point) : x.2 = 0 := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact isEmptyElim r
  · exact Subtype.ext (funext fun y => (y : Empty).elim)

/-- A functional of such variables is its constant term times one. -/
theorem eq_smul_one {ι ρ : Type} [IsEmpty ρ] {s : Set (emptyPiece 0).N} {deg : ρ → ℕ}
    {R : Type} [CommRing R] [Algebra ℝ R]
    {F : List (compositeSpace 0 (emptyPiece 0).N ι ρ s deg).Point → R}
    (hF : F ∈ formalFunctionals _ R) (h : F [] = 1) : F = one := by
  funext l
  rcases l with _ | ⟨⟨i, v⟩, post⟩
  · simpa [one] using h
  · obtain rfl : v = 0 := point_eq_zero ⟨i, v⟩
    rw [show one (⟨i, (0 : (compositeSpace 0 (emptyPiece 0).N ι ρ s deg).space i)⟩ :: post) =
      (0 : R) by simp [one]]
    simpa using hF.2.1 [] post i 0 0

/-- The series of nothing is one. -/
theorem feynmanState_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : GaugeData 0 (emptyPiece 0).M (emptyPiece 0).N) [IsEmpty G.Res]
    (oM : Manifold.Orientation (𝓡∂ (0 + 1)) (emptyPiece 0).M)
    (oN : Manifold.Orientation (𝓡 0) (emptyPiece 0).N) :
    feynmanState (freeFamily 0 ι (emptyPiece 0)) G oM oN = one := by
  refine eq_smul_one (feynmanState_mem_formalFunctionals (fun r => isEmptyElim r)
    (feynmanStateConverges _ _ _ _)) (PowerSeries.ext fun k => ?_)
  rcases k with _ | k
  · rw [coeff_zero_feynmanState_empty, PowerSeries.coeff_one, if_pos rfl]
  · rw [coeff_feynmanState_succ, PowerSeries.coeff_one, if_neg k.succ_ne_zero]

/-- The residual action of nothing is zero. -/
theorem residualAction_eq_zero {inst : DecidableEq Unit} :
    @ResidualSpace.residualAction _ _ Unit space inst = 0 := by
  funext l
  match l with
  | [⟨Sum.inl (_, _, r), _⟩, _] => exact isEmptyElim r
  | [] => rfl
  | [_] => simp [ResidualSpace.residualAction]
  | [⟨Sum.inr _, _⟩, _] => simp [ResidualSpace.residualAction]
  | _ :: _ :: _ :: _ => simp [ResidualSpace.residualAction]

/-- The state series of nothing is one. -/
theorem state_eq_one {inst : DecidableEq Unit} :
    @ResidualSpace.state 0 (emptyPiece 0) Unit (freeFamily 0 Unit _) space _ inst = one := by
  rw [ResidualSpace.state, residualAction_eq_zero, IntervalWitness.exp_zero, one_mul',
    feynmanState_eq_one]

/-- The bases of no classes. -/
def noClasses (p : ℕ) : Basis (Fin 0) ℝ ((emptyPiece 0).cohomologyA p) :=
  have := (subsingleton_empty p).1
  Basis.empty _

/-- The triangulation of nothing. -/
def noSimplices : TriangulationB (emptyPiece 0).M where
  numVertices := 0
  faces := ∅
  nonempty_of_mem _ h := h.elim
  down_closed _ h := h.elim
  singleton_mem v := v.elim0
  toHomeomorph :=
    haveI : IsEmpty (⋃ s ∈ (∅ : Set (Finset (Fin 0))),
        AbstractSimplicialComplex.closedFace (ι := Fin 0) s : Set (Fin 0 → ℝ)) :=
      ⟨fun x => by simpa using x.2⟩
    haveI : IsEmpty (emptyPiece 0).M := inferInstanceAs (IsEmpty Empty)
    Homeomorph.empty

/-- The torsion of nothing is one. -/
theorem isTorsionFactor_bases (N : ℕ) : FieldTheoryResults.BVBFV.IsTorsionFactor emptyBases N 1 := by
  refine ⟨fun _ => 0, noClasses, 1, fun p => ⟨rfl, fun j => j.elim0⟩,
    ⟨noSimplices, fun p => Matrix.of fun _ j => j.elim0, ?_, fun x => (x : Empty).elim,
      fun p => ⟨fun m => ⟨Matrix.ext fun _ j => j.elim0, Matrix.ext fun _ j => j.elim0⟩,
        fun j => j.elim0⟩, fun p => ⟨?_, by simp [Matrix.det_isEmpty]⟩, ?_⟩, ?_⟩
  · exact ⟨le_rfl, fun s hs => absurd hs (Set.notMem_empty s)⟩
  · classical
    have : IsEmpty (Face (relativeFaces (emptyPiece 0) noSimplices) p × Fin 1) :=
      ⟨fun x => absurd ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 x.1.2.1).1) (Set.notMem_empty x.1.1)⟩
    simp [Matrix.det_isEmpty]
  · simp [Gauge.IsReidemeisterTorsion.value, relativeFaces, faces, noSimplices]
  · simp [torsionOrder, phase, phaseExponent, HahnSeries.single_zero_one]

variable {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] [IsEmpty ρ] [IsEmpty ρ'] {deg : ρ → ℕ}
  {deg' : ρ' → ℕ}

/-- Between no coordinates the fibre integral of one is one. -/
theorem isFibreIntegral_one (M : Bool × Unit × ρ' → Bool × Unit × ρ → ℝ) :
    ∃ L, IsFibreIntegral 0 (emptyPiece 0).aPart deg deg' M L
      (one : List (compositeSpace 0 (emptyPiece 0).N Unit ρ (emptyPiece 0).aPart deg).Point →
        StateRing) one 1 := by
  have : IsEmpty (Bool × Unit × ρ) := ⟨fun x => isEmptyElim x.2.2⟩
  have : IsEmpty (Bool × Unit × ρ') := ⟨fun x => isEmptyElim x.2.2⟩
  refine ⟨_, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Equiv.equivOfIsEmpty _ _,
    Matrix.of fun i => i.elim0, one, rfl, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_,
    fun x => ?_, by simp [Fintype.card_eq_zero], fun r => r.elim0, by simp [Matrix.det_isEmpty],
    one_mem, fun r => r.elim0, ?_, ?_, ?_⟩
  · exact eq_top_iff.2 fun v _ => by
      rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _
  · rcases x with x | i | i
    · exact isEmptyElim x
    · exact i.elim0
    · exact i.elim0
  · rw [IntervalWitness.comap_one, IntervalWitness.seriesQuadratic_noLines,
      IntervalWitness.exp_zero, one_mul']
  · have e : (one : List (compositeSpace 0 (emptyPiece 0).N Unit ρ' (emptyPiece 0).aPart deg').Point →
        StateRing) = fun l => one (l.map fun x =>
          (⟨Sum.inl x.1, x.2⟩ : ((compositeSpace 0 (emptyPiece 0).N Unit ρ'
            (emptyPiece 0).aPart deg').prod (lineSpace fun i : Fin 0 => i.elim0)).Point)) := by
      funext l; simp [one]
    rw [e]
    exact isSeriesExpectation_noLines _ _ _ _
  · simp [gaussianFactor, frameBerezinian, gaussianNormalisation, Matrix.signature,
      Matrix.posInertia, Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty,
      HahnSeries.single_zero_one]

/-- Between no coordinates every matrix is a reduction. -/
theorem isResidualReduction_empty {W W' : ResidualSpace (emptyPiece 0)} [IsEmpty W.Res]
    [IsEmpty W'.Res] (M : Bool → W'.Res → W.Res → ℝ) : IsResidualReduction W W' M := by
  refine ⟨fun b t => isEmptyElim t, fun t => isEmptyElim t, fun t => isEmptyElim t,
    fun u => isEmptyElim u, fun q c β' β hc h => ?_, fun q c β' β hc h => ?_⟩
  · exact @Subsingleton.elim _ (subsingleton_empty _).1 _ _
  · exact @Subsingleton.elim _ (subsingleton_empty _).2 _ _

/-- The torsion factor of nothing. -/
theorem isTorsionFactor_space : space.IsTorsionFactor Unit 1 := by
  refine ⟨emptyGauge, emptyBases, fun _ r => isEmptyElim r, one, 1,
    isResidualReduction_empty _, ?_, by simpa using isTorsionFactor_bases _⟩
  rw [residualAction_eq_zero, IntervalWitness.exp_zero]
  exact isFibreIntegral_one _

instance {P : PolarisedManifold 0} : IsEmpty (emptyGluing P).S :=
  inferInstanceAs (IsEmpty Empty)

section Seam

variable {P₁ P₂ P : PolarisedManifold 0}

/-- The complex number as a kernel on no points. -/
def numberKernel (G : BoundaryGluing P₁ P₂ P) (z : ℂ) :
    SeamKernel G 0 :=
  ⟨0, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) z.re,
    fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) z.im⟩

/-- The value of such a kernel. -/
theorem kernelIntegrand_number (G : BoundaryGluing P₁ P₂ P)
    (z : ℂ) (fs : (Fin 0 → G.S) → List (HomForm (PowerVector 0 0))) (hfs : ∀ y, fs y = []) {x y w} :
    kernelIntegrand G fs (numberKernel G z) x y w = z := by
  simp [kernelIntegrand, hfs, numberKernel, wedgeValue_singleton_apply, Complex.re_add_im,
    mul_comm Complex.I]

/-- The value of the product of two. -/
theorem kernelProduct_number (G : BoundaryGluing P₁ P₂ P)
    (z z' : ℂ) {x y w} : kernelProduct G (numberKernel G z) (numberKernel G z') x y w = z * z' := by
  have h : ∀ p q : ℝ, wedgeValue
      ([(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector 0 0) (Fin 0) p⟩ :
        HomForm (PowerVector 0 0))] ++
        [⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector 0 0) (Fin 0) q⟩])
        (fun a => (w a).2) = p * q := fun p q => by
    rw [List.singleton_append, wedgeValue_cons _ _ (d := 0) (N := 0) rfl rfl]
    simp [wedgeValue_singleton_apply]
  simp only [kernelProduct, kernelIntegrand, numberKernel, h]
  conv_rhs => rw [← Complex.re_add_im z, ← Complex.re_add_im z']
  push_cast
  ring

/-- Every kernel on no points has every degree. -/
theorem isBlockHomogeneous_number (G : BoundaryGluing P₁ P₂ P)
    (z : ℂ) (deg : Fin 0 → ℕ) : IsBlockHomogeneous G (numberKernel G z) deg := fun y c w => by
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact ⟨congrArg _ (Subsingleton.elim _ _), congrArg _ (Subsingleton.elim _ _)⟩

/-- The coefficients of one. -/
theorem coeff_one_series (K : ℕ) (e : ℤ) :
    (if K = 0 then 1 else 0 : LaurentPolynomial ℂ).coeff e = if K = 0 ∧ e = 0 then 1 else 0 := by
  split_ifs with hK h h
  · exact Finsupp.single_apply.trans (by simp [h.2])
  · exact Finsupp.single_apply.trans (if_neg fun h' => h ⟨hK, h'.symm⟩)
  · exact absurd h.1 hK
  · rfl

/-- Kernels on no points, and zero on more. -/
def constantKernels (G : BoundaryGluing P₁ P₂ P)
    (z : ℕ → ℤ → ℂ) : ∀ k, (Fin k → Unit) → (Fin k → Fin (0 + 1)) → ℕ → ℤ → SeamKernel G k
  | 0, _, _, K, e => numberKernel G (z K e)
  | _ + 1, _, _, _, _ => ⟨0, 0, 0⟩

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
  {c₂ : ResidualBases gf₂}

/-- Without seam a formal functional vanishes when a seam field is inserted. -/
theorem seamVariableB_eq_zero {G : BoundaryGluing P₁ P₂ P} [IsEmpty G.S]
    {f₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    (hf : f₁ ∈ formalFunctionals _ StateRing) {k : ℕ} (hk : k ≠ 0) (i : Fin k → Unit)
    (q : Fin k → Fin (0 + 1)) (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ))
    (a : List (c₁.gaugeData.variables Unit).Point) :
    f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [List.ofFn_succ]
  set x := seamVariableB (c₁ := c₁) G (i 0) (β 0) with hx
  have hv : x.2 = 0 := Subtype.ext (funext fun y =>
    (β 0).2.2 y fun h => isEmptyElim h.choose)
  have hx0 : x = ⟨x.1, 0⟩ := by rw [← hv]
  rw [List.cons_append, hx0]
  simpa using hf.2.1 [] _ x.1 0 0

/-- **Without seam the contraction is the product.** -/
theorem isCompositeSeamContraction_empty (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]
    {f₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    (hf : f₁ ∈ formalFunctionals _ StateRing)
    (f₂ : List (c₂.gaugeData.variables Unit).Point → StateRing)
    (a : List (c₁.gaugeData.variables Unit).Point) (c : List (c₂.gaugeData.variables Unit).Point) :
    IsCompositeSeamContraction G f₁ f₂ a c (f₁ a * f₂ c) := by
  intro K
  let z₁ : ℕ → ℤ → ℂ := fun K e => (PowerSeries.coeff K (f₁ a)).coeff e
  let z₂ : ℕ → ℤ → ℂ := fun K e => (PowerSeries.coeff K (f₂ c)).coeff e
  refine ⟨0, constantKernels G z₁, constantKernels G z₂, fun k hk K' _ i q β => ?_,
    fun k hk i q K' _ e => ?_, fun k hk i K' _ e e' => isConfigurationIntegrable_of_dim_zero _ _ _,
    fun e => ?_⟩
  · rw [seamVariableB_eq_zero hf (by omega) i q β a, map_zero]
  · obtain rfl := Nat.le_zero.1 hk
    refine ⟨⟨isBlockHomogeneous_number G _ _, fun β => ⟨isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩,
      ⟨isBlockHomogeneous_number G _ _, fun β => ⟨isConfigurationIntegrable_of_dim_zero _ _ _, ?_⟩⟩⟩ <;>
    · rw [configurationIntegral_empty]
      exact ((kernelIntegrand_number G _ _ fun _ => List.ofFn_zero).trans (by simp [z₁, z₂])).symm
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Fintype.sum_unique, Nat.cast_zero, sub_zero]
    have hs : ∀ (i : Fin 0 → Unit) (K' : ℕ) (e₁ e₂ : ℤ),
        configurationIntegral P.orientation G.seamOrientation
          (signedKernelSum G ((c₁.gaugeData.variables Unit).listDegree a)
            (fun q => constantKernels G z₁ 0 i q K' e₁)
            fun q => constantKernels G z₂ 0 i q (K - K') e₂) =
          z₁ K' e₁ * z₂ (K - K') e₂ := fun i K' e₁ e₂ => by
      rw [configurationIntegral_empty, signedKernelSum, Fintype.sum_unique]
      simp [constantKernels, kernelProduct_number, contractionSign, interleavingSign]
    simp only [hs]
    exact coeff_coeff_mul _ _ K e

/-- **Without seam the pairing of two functionals is their product**, composed with maps `L₁`,
`L₂` that send a variable to its restriction where it has one. -/
theorem isCompositeSeamPairing_mul (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]
    {f₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}
    (hf₁ : f₁ ∈ formalFunctionals _ StateRing) (hf₂ : f₂ ∈ formalFunctionals _ StateRing)
    (L₁ : GradedMap (gluedVariables c₁ c₂ G Unit) (c₁.gaugeData.variables Unit) 0)
    (L₂ : GradedMap (gluedVariables c₁ c₂ G Unit) (c₂.gaugeData.variables Unit) 0)
    {r₁ : (gluedVariables c₁ c₂ G Unit).Point → Option (c₁.gaugeData.variables Unit).Point}
    {r₂ : (gluedVariables c₁ c₂ G Unit).Point → Option (c₂.gaugeData.variables Unit).Point}
    (h₁ : ∀ x, L₁.apply x = (r₁ x).toList) (h₂ : ∀ x, L₂.apply x = (r₂ x).toList)
    (hr : ∀ x, IsVariableRestriction G x (r₁ x) (r₂ x)) :
    IsCompositeSeamPairing G f₁ f₂ (mul (comap L₁ f₁) (comap L₂ f₂)) := by
  refine ⟨mul_mem (comap_mem _ hf₁) (comap_mem _ hf₂), r₁, r₂, hr, fun l =>
    ⟨fun u v => if (∀ x ∈ u, (r₁ x).isSome) ∧ ∀ x ∈ v, (r₂ x).isSome
      then f₁ (u.filterMap r₁) * f₂ (v.filterMap r₂) else 0,
    fun s _ hs => by beta_reduce; rw [if_pos hs]; exact isCompositeSeamContraction_empty _ hf₁ _ _ _,
    fun s _ hs => if_neg hs, congrArg List.sum (List.map_congr_left fun s _ =>
      congrArg (s.2.2 * ·) ?_)⟩⟩
  beta_reduce
  split_ifs with hs
  · rw [comap_restriction L₁ h₁ f₁ s.1, if_pos hs.1, comap_restriction L₂ h₂ f₂ s.2.1, if_pos hs.2]
  · rw [comap_restriction L₁ h₁ f₁ s.1, comap_restriction L₂ h₂ f₂ s.2.1]
    by_cases ha : ∀ x ∈ s.1, (r₁ x).isSome
    · rw [if_neg (fun hb => hs ⟨ha, hb⟩), mul_zero]
    · rw [if_neg ha, zero_mul]
where
  comap_restriction {W' W : GradedSpace.{0}} (L : GradedMap W' W 0) {r : W'.Point → Option W.Point}
      (h : ∀ x, L.apply x = (r x).toList) (f : List W.Point → StateRing) (l : List W'.Point) :
      comap L f l = if ∀ x ∈ l, (r x).isSome then f (l.filterMap r) else 0 := by
    have hc : L.choices l = if ∀ x ∈ l, (r x).isSome then [l.filterMap r] else [] := by
      induction l with
      | nil => simp [GradedMap.choices]
      | cons x l ih =>
        rw [GradedMap.choices, h, ih]
        cases hx : r x with
        | none => simp [hx]
        | some y => split_ifs with h1 h2 h2 <;> simp_all
    simp only [comap, hc]
    split_ifs <;> simp

section Union

variable {gf : GaugeFixing P} (c₀ : ResidualBases gf)

/-- The zero field on nothing in place of a field. -/
def onNothing : (gluedVariables emptyBases c₀ (emptyGluing P) Unit).Point →
    Option (emptyBases.gaugeData.variables Unit).Point
  | ⟨Sum.inl (_, _, Sum.inl r), _⟩ => isEmptyElim r
  | ⟨Sum.inl (_, _, Sum.inr _), _⟩ => none
  | ⟨Sum.inr c, _⟩ => some ⟨Sum.inr c, (0 : sideForms 0 (emptyPiece 0).N
      (bif c.1 then (emptyPiece 0).aPart else (emptyPiece 0).aPartᶜ) c.2.2)⟩

/-- A variable of the union as one of the piece that is not empty. -/
def onPiece : (gluedVariables emptyBases c₀ (emptyGluing P) Unit).Point →
    Option (c₀.gaugeData.variables Unit).Point
  | ⟨Sum.inl (_, _, Sum.inl r), _⟩ => isEmptyElim r
  | ⟨Sum.inl (b, i, Sum.inr r), v⟩ => some ⟨Sum.inl (b, i, r), v⟩
  | ⟨Sum.inr c, α⟩ => some ⟨Sum.inr c, α⟩

/-- They are the restrictions of the variables. -/
theorem isVariableRestriction_onPiece
    (x : (gluedVariables emptyBases c₀ (emptyGluing P) Unit).Point) :
    IsVariableRestriction (emptyGluing P) x (onNothing c₀ x) (onPiece c₀ x) := by
  obtain ⟨⟨b, i, r | r⟩ | ⟨b, I, q⟩, α⟩ := x
  · exact isEmptyElim r
  · exact ⟨rfl, rfl⟩
  refine ⟨0, α, rfl, rfl, fun s => (s : Empty).elim, ?_⟩
  rcases q with _ | q
  · funext y
    exact ContinuousAlternatingMap.ext fun v => congrArg _ (Subsingleton.elim _ _)
  · funext y
    exact ContinuousAlternatingMap.ext fun v =>
      ((α.1 y).map_coord_zero (0 : Fin (q + 1))
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)).trans
      ((Manifold.pullback (𝓡 0) (𝓡 0) (emptyGluing P).outer _ y).map_coord_zero (0 : Fin (q + 1))
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)).symm

/-- The relabelling to nothing. -/
def nothingMap : GradedMap (gluedVariables emptyBases c₀ (emptyGluing P) Unit)
    (emptyBases.gaugeData.variables Unit) 0 where
  components
    | Sum.inl (_, _, Sum.inl r) => isEmptyElim r
    | Sum.inl (_, _, Sum.inr _) => []
    | Sum.inr a => [⟨Sum.inr a, (0 : sideForms 0 P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2 →ₗ[ℝ]
        sideForms 0 (emptyPiece 0).N
          (bif a.1 then (emptyPiece 0).aPart else (emptyPiece 0).aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (_, _, Sum.inl r), _, _ => isEmptyElim r
    | Sum.inl (_, _, Sum.inr _), _, h => absurd h List.not_mem_nil
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

/-- The relabelling to the piece that is not empty. -/
def pieceMap : GradedMap (gluedVariables emptyBases c₀ (emptyGluing P) Unit)
    (c₀.gaugeData.variables Unit) 0 where
  components
    | Sum.inl (_, _, Sum.inl r) => isEmptyElim r
    | Sum.inl (b, i, Sum.inr r) => [⟨Sum.inl (b, i, r), LinearMap.id (R := ℝ) (M := ℝ)⟩]
    | Sum.inr a => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms 0 P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (_, _, Sum.inl r), _, _ => isEmptyElim r
    | Sum.inl (b, i, Sum.inr r), _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

/-- **Paired along nothing with the constant one a functional is itself.** -/
theorem isCompositeSeamPairing_pieceMap {f₂ : List (c₀.gaugeData.variables Unit).Point → StateRing}
    (hf : f₂ ∈ formalFunctionals _ StateRing) :
    IsCompositeSeamPairing (c₁ := emptyBases) (c₂ := c₀) (ι := Unit) (emptyGluing P) one f₂
      (comap (pieceMap c₀) f₂) := by
  rw [← one_mul' (comap (pieceMap c₀) f₂), ← IntervalWitness.comap_one (nothingMap c₀)]
  refine isCompositeSeamPairing_mul _ one_mem hf _ _ (r₁ := onNothing c₀) (r₂ := onPiece c₀) ?_ ?_
    (isVariableRestriction_onPiece c₀) <;> rintro ⟨⟨b, i, r | r⟩ | a, v⟩ <;>
    first | exact isEmptyElim r | rfl

end Union

/-- The constant one paired with itself along nothing is one. -/
theorem isCompositeSeamPairing_one :
    IsCompositeSeamPairing (c₁ := emptyBases) (c₂ := emptyBases) (ι := Unit)
      (emptyGluing (emptyPiece 0)) one one one := by
  simpa [IntervalWitness.comap_one] using isCompositeSeamPairing_pieceMap emptyBases one_mem

/-- Integrals over configurations of at least one point of nothing vanish. -/
theorem configurationIntegral_noPoints {k : ℕ} (hk : k ≠ 0)
    (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]
    (F : (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (0 + 1) + k * 0) → ConfigurationVector 0 0 k) → ℂ) :
    configurationIntegral P.orientation G.seamOrientation F = 0 := by
  have : IsEmpty (Fin k → G.S) := ⟨fun y => isEmptyElim (y ⟨0, Nat.pos_of_ne_zero hk⟩)⟩
  obtain rfl : F = fun _ _ _ => 0 := funext fun _ => funext fun y => (this.false y).elim
  simp [configurationIntegral]
  exact fun _ => finsum_eq_zero_of_forall_eq_zero fun ce => (this.false ce.2).elim

/-- A kernel on no points is a number or of positive degree. -/
theorem kernel_cases {G : BoundaryGluing P₁ P₂ P}
    (κ : SeamKernel G 0) : (∃ z, κ = numberKernel G z) ∨ κ.1 ≠ 0 := by
  obtain ⟨r, a, b⟩ := κ
  rcases eq_or_ne r 0 with rfl | hr
  · refine .inl ⟨⟨a Fin.elim0 ![], b Fin.elim0 ![]⟩, Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))⟩ <;>
      funext y <;> refine ContinuousAlternatingMap.ext fun v => ?_ <;>
      rw [Subsingleton.elim y Fin.elim0, Subsingleton.elim v ![]] <;> rfl
  · exact .inr hr

/-- The product of two kernels on no points has the product of their values. -/
theorem kernelProduct_eq {G : BoundaryGluing P₁ P₂ P}
    (κ κ' : SeamKernel G 0) (fs : (Fin 0 → G.S) → List (HomForm (PowerVector 0 0)))
    (hfs : ∀ y, fs y = []) {x y w} :
    kernelProduct G κ κ' x y w = kernelIntegrand G fs κ x y w * kernelIntegrand G fs κ' x y w := by
  rcases kernel_cases κ with ⟨z, rfl⟩ | hκ
  · rcases kernel_cases κ' with ⟨z', rfl⟩ | hκ'
    · rw [kernelProduct_number, kernelIntegrand_number _ _ _ hfs, kernelIntegrand_number _ _ _ hfs]
    · have h1 : ∀ v, wedgeValue [(⟨κ'.1, v⟩ : HomForm (PowerVector 0 0))] (fun a => (w a).2) = 0 :=
        fun v => dif_neg (by simp [degreeSum]; omega)
      have h2 : ∀ v u, wedgeValue [u, (⟨κ'.1, v⟩ : HomForm (PowerVector 0 0))] (fun a => (w a).2) =
          0 := fun v u => dif_neg (by simp [degreeSum]; omega)
      simp [kernelProduct, kernelIntegrand, hfs, h1, h2]
  · have h0 : ∀ c v, wedgeValue ((⟨κ.1, v⟩ : HomForm (PowerVector 0 0)) :: c)
        (fun a => (w a).2) = 0 := fun c v =>
      dif_neg (by simp [degreeSum]; omega)
    simp [kernelProduct, kernelIntegrand, hfs, h0]

/-- On no variables a pairing without seam is the product of the values. -/
theorem seamPairing_nil {G : BoundaryGluing P₁ P₂ P} [IsEmpty G.S]
    {f₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}
    {F : List (gluedVariables c₁ c₂ G Unit).Point → StateRing}
    (h : IsCompositeSeamPairing G f₁ f₂ F) : F [] = f₁ [] * f₂ [] := by
  obtain ⟨-, r₁, r₂, -, hw⟩ := h
  obtain ⟨w, hc, -, hl⟩ := hw []
  have hw0 := hc ([], [], 1) (by simp [splits]) ⟨by simp, by simp⟩
  rw [hl]
  simp only [splits, List.map_singleton, List.sum_singleton, one_mul]
  refine PowerSeries.ext fun K => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun e => ?_)
  obtain ⟨m, κ₁, κ₂, -, hk, -, hsum⟩ := hw0 K
  refine (hsum e).trans ?_
  rw [Finset.sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Fintype.sum_unique,
      Nat.cast_zero, sub_zero]
    let fs : (Fin 0 → G.S) → List (HomForm (PowerVector 0 0)) := fun _ => []
    have hv : ∀ (i : Fin 0 → Unit) (q : Fin 0 → Fin (0 + 1)) (K' : ℕ), K' ≤ K → ∀ e' : ℤ,
        kernelIntegrand G fs (κ₁ 0 i q K' e') Fin.elim0 Fin.elim0 (fun a => absurd a.2 (by simp)) =
          (PowerSeries.coeff K' (f₁ [])).coeff e' ∧
        kernelIntegrand G fs (κ₂ 0 i q K' e') Fin.elim0 Fin.elim0 (fun a => absurd a.2 (by simp)) =
          (PowerSeries.coeff K' (f₂ [])).coeff e' := fun i q K' hK' e' => by
      obtain ⟨⟨-, h₁⟩, -, h₂⟩ := hk 0 (Nat.zero_le _) i q K' hK' e'
      obtain ⟨-, h₁⟩ := h₁ fun r => r.elim0
      obtain ⟨-, h₂⟩ := h₂ fun r => r.elim0
      rw [configurationIntegral_empty] at h₁ h₂
      simp only [List.ofFn_zero, List.filterMap_nil, List.append_nil] at h₁ h₂
      exact ⟨h₁.symm, h₂.symm⟩
    refine (Finset.sum_congr rfl fun K' hK' => finsum_congr fun e₁ => ?_).trans
      (coeff_coeff_mul (f₁ []) (f₂ []) K e).symm
    rw [configurationIntegral_empty, signedKernelSum, Fintype.sum_unique,
      kernelProduct_eq _ _ fs fun _ => rfl,
      (hv _ _ K' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')) _).1,
      (hv _ _ (K - K') (Nat.sub_le _ _) _).2]
    simp [contractionSign, interleavingSign]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun K' _ => ?_)
    exact finsum_eq_zero_of_forall_eq_zero fun e₁ => configurationIntegral_noPoints hk _ _

end Seam

/-- The torsion factor in no bases is one. -/
theorem isTorsionFactor_bases_unique {N : ℕ} {κ : LaurentSeries ℂ}
    (h : FieldTheoryResults.BVBFV.IsTorsionFactor emptyBases N κ) : κ = 1 := by
  obtain ⟨k, b, t, -, ht, rfl⟩ := h
  obtain rfl : k = fun _ => 0 := funext fun p => by
    simpa using Fintype.card_congr ((b p).indexEquiv (noClasses p))
  obtain rfl : b = noClasses := funext fun p => Basis.eq_of_apply_eq fun j => j.elim0
  obtain ⟨k', b', t', -, ht', h'⟩ := isTorsionFactor_bases 1
  obtain rfl : k' = fun _ => 0 := funext fun p => by
    simpa using Fintype.card_congr ((b' p).indexEquiv (noClasses p))
  obtain rfl : b' = noClasses := funext fun p => Basis.eq_of_apply_eq fun j => j.elim0
  obtain rfl := ht.unique ht'
  have : HahnSeries.single ((1 : ℕ) * torsionOrder (0 + 1) fun _ => 0)
      ((phase (0 + 1) 1 (fun _ => 0) * (t : ℂ)) ^ 1) = (1 : LaurentSeries ℂ) := h'.symm
  simp [torsionOrder, phase, phaseExponent] at this ⊢
  have ht1 : (t : ℂ) = 1 := by
    simpa [HahnSeries.coeff_one] using congrArg (fun z : LaurentSeries ℂ => z.coeff 0) this
  simp [ht1, HahnSeries.single_zero_one]

/-- A fibre integral between no coordinates has factor one and keeps the constant term. -/
theorem fibreIntegral_nil {M : Bool × Unit × ρ' → Bool × Unit × ρ → ℝ}
    {F : List (compositeSpace 0 (emptyPiece 0).N Unit ρ (emptyPiece 0).aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace 0 (emptyPiece 0).N Unit ρ' (emptyPiece 0).aPart deg').Point →
      StateRing} {κ₀ : LaurentSeries ℂ}
    (hF : ∃ L, IsFibreIntegral 0 (emptyPiece 0).aPart deg deg' M L F Ψ₀ κ₀) :
    κ₀ = 1 ∧ Ψ₀ [] = F [] := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, hF, hexp, rfl⟩ := hF
  obtain rfl : m = 0 := by
    rcases m with _ | m
    · rfl
    · exact isEmptyElim (σ (Sum.inr (Sum.inl 0))).2.2
  refine ⟨by simp [gaussianFactor, frameBerezinian, gaussianNormalisation, Matrix.signature,
    Matrix.posInertia, Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty,
    HahnSeries.single_zero_one], PowerSeries.ext fun K => ?_⟩
  have hg : g [] = F [] := by
    have e := congrFun hF []
    rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul'] at e
    exact e.symm.trans (by simp [comap, GradedMap.choices])
  rw [(hexp [] K).2, finsum_eq_single _ 0 fun j hj => ?_]
  · simp [hg, hbarMonomial]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [Function.iterate_succ_apply', seriesContraction]

end FieldTheoryResults.BVBFV.EmptyStateModel

end

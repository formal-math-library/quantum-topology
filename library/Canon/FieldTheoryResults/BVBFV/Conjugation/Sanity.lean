import Canon.FieldTheoryResults.BVBFV.Conjugation
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptySpace
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalPoints
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorDerivation
import Canon.Lemmas.FieldTheoryResults.BVBFV.Rescaling
import Canon.Lemmas.FieldTheoryResults.BVBFV.Spectators
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.ConstantChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange
import Canon.Lemmas.QuantisationTheory.BVBFV.FramingGroup
import Canon.Lemmas.FieldTheoryResults.BVBFV.SimpleOperator
import Canon.Lemmas.FieldTheoryResults.BVBFV.LetterOperators
import Canon.Lemmas.FieldTheoryResults.BVBFV.ClosedEquivalence
import Canon.Lemmas.FieldTheoryResults.BVBFV.ConstantFactor
import Canon.Lemmas.FieldTheoryResults.BVBFV.LeadingTerms
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamIndependence
import Canon.Lemmas.FieldTheory.BVBFV.CylinderCohomology
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.PowerSeries.LogOf
import Canon.Lemmas.FieldTheoryResults.BVBFV.EndProduct

noncomputable section

namespace FieldTheoryResults.BVBFV.ConjugationSanity

open scoped Manifold ContDiff Classical
open _root_.BVBFV

set_option maxSynthPendingDepth 3

section Generators

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ} {T : StateOperator P ι deg}

/-- A multiple of a simple operator is a series of simple operators. -/
theorem isSimpleSeries_of_eq (z : LaurentSeries ℂ) (inA : Bool) (J : List ι)
    (L : List (List ι) → SideForm n P.N (bif inA then P.aPart else P.aPartᶜ))
    (h : ∀ F l, (T F).1 l = z * simpleOperator P.boundaryOrientation inA J L F.1 l) :
    IsSimpleSeries T := by
  refine ⟨Unit, fun _ => z, fun _ => inA, fun _ => J, fun _ => L, fun F l e =>
    ⟨Set.toFinite _, ?_⟩⟩
  rw [h, finsum_unique]

/-- **The operator that puts in a field generates changes of data.** -/
theorem isGenerator_derivative (inA : Bool) (J : {J : List ι // J ≠ []})
    (f : SideForm n P.N (bif inA then P.aPart else P.aPartᶜ))
    (h : ∀ F l, (T F).1 l = F.1 (fieldVariable inA J f :: l)) : IsGenerator T := by
  refine NonUnitalAlgebra.subset_adjoin _ (Or.inr (isSimpleSeries_of_eq 1 inA J.1
    (oneTerm [] f) fun F l => ?_))
  rw [h, simpleOperator_derivative _ inA J (field_zero F.2.1.1 inA J), one_mul]

/-- **The operator that counts the fields of a letter generates changes of data.** -/
theorem isGenerator_count (inA : Bool) (i : ι) :
    IsGenerator (countOperator (deg := deg) P.boundaryOrientation inA i) := by
  have hs : IsClopen (bif inA then P.aPart else P.aPartᶜ) := by
    cases inA
    exacts [P.isClopen_aPart.compl, P.isClopen_aPart]
  refine NonUnitalAlgebra.subset_adjoin _ (Or.inr (isSimpleSeries_of_eq 1 inA [i]
    (oneTerm [[i]] (unitForm hs)) fun F l => ?_))
  rw [one_mul, simpleOperator_count _ inA F.2.1.1 hs ⟨[i], List.cons_ne_nil _ _⟩ l,
    ← letterCount_eq_countP]
  rfl

/-- **The operator `∑ |I| ∫ [𝔸^I] δ^{|I|}/δ𝔸^I`**, a series in which all composite fields occur,
generates changes of data: it counts their letters. -/
theorem isGenerator_letterNumber (inA : Bool) :
    IsGenerator (letterNumberOperator (ι := ι) (deg := deg) P.boundaryOrientation inA) := by
  have hs : IsClopen (bif inA then P.aPart else P.aPartᶜ) := by
    cases inA
    exacts [P.isClopen_aPart.compl, P.isClopen_aPart]
  refine NonUnitalAlgebra.subset_adjoin _ (Or.inr ⟨{I : List ι // I ≠ []}, fun I => I.1.length,
    fun _ => inA, fun I => I.1, fun I => oneTerm [I.1] (unitForm hs), fun F l e => ?_⟩)
  obtain ⟨h1, h2⟩ := finsum_length_mul_countP inA l
  have h : ∀ I : {I : List ι // I ≠ []}, ((I.1.length : LaurentSeries ℂ) *
      simpleOperator P.boundaryOrientation inA I.1 (oneTerm [I.1] (unitForm hs)) F.1 l).coeff e =
        (I.1.length * l.countP (IsFieldOf inA I ·) : ℕ) * (F.1 l).coeff e := fun I => by
    rw [simpleOperator_count _ inA F.2.1.1 hs, ← mul_assoc, ← Nat.cast_mul, ← nsmul_eq_mul,
      HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul]
  simp only [h]
  refine ⟨h1.subset fun I hI h0 => hI ?_, ?_⟩
  · beta_reduce at h0
    rw [h0, Nat.cast_zero, zero_mul]
  · refine Eq.trans ?_ (((AddMonoidHom.mulRight ((F.1 l).coeff e)).comp
      (Nat.castAddMonoidHom ℂ)).map_finsum h1)
    rw [h2]
    show ((letterNumber inA l : LaurentSeries ℂ) * F.1 l).coeff e = _
    rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul]
    rfl

/-- **`Ω₀` generates changes of data.**  It takes the functional `∫ m [𝔸^{I¹}] ⋯ [𝔸^{Iʳ}]` to
`± i ħ` times that of `dm` (p.56). -/
theorem isGenerator_deRhamOperator :
    IsGenerator (deRhamOperator P ι deg) ∧
    ∀ (inA : Bool) (Is : List (List ι)) (m : SideForm n P.N (bif inA then P.aPart else P.aPartᶜ))
      (φ : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation), n ≠ 0 →
      φ.1 = simpleOperator P.boundaryOrientation inA [] (oneTerm Is m) one →
      (deRhamOperator P ι deg φ).1 = (HahnSeries.single 1 ((-1) ^ n * Complex.I) :
        LaurentSeries ℂ) • simpleOperator P.boundaryOrientation inA []
          (oneTerm Is (derivativeSide P.isClopen_aPart m)) one := by
  refine ⟨NonUnitalAlgebra.subset_adjoin _ (Or.inl fun F =>
    (congrArg (_ • ·) (derivation_deRhamField F.2.1.1).symm)), fun inA Is m φ hn hφ => ?_⟩
  show HahnSeries.single (1 : ℤ) _ • fieldDerivation φ.1 = _
  rw [hφ, fieldDerivation_simpleOperator_one _ inA hn P.isClopen_aPart, smul_neg, ← neg_smul,
    ← HahnSeries.single_neg, pow_succ, mul_neg_one, neg_mul, neg_neg]

/-- **On a boundary with points the identity generates changes of data**: it multiplies by the
integral of a form, without derivative and field. -/
theorem isGenerator_one [Nonempty P.N] (hn : n ≠ 0) : IsGenerator (1 : StateOperator P ι deg) :=
  NonUnitalAlgebra.subset_adjoin _ (Or.inr (QuantisationTheory.BVBFV.isSimpleSeries_one hn))

/-- **The operators that generate changes of data are an algebra**: two of them may act one after
the other. -/
theorem isGenerator_mul {T' : StateOperator P ι deg} (h : IsGenerator T) (h' : IsGenerator T') :
    IsGenerator (T * T') :=
  mul_mem h h'

/-- **Factors that act independently** (p.57): the derivative `D = ∫ f δ/δ𝔸^i` and the
multiplication `M = ∫ v [𝔸^i]` do so in `M D`, which generates changes of data.  The composite `D M`
is `± M D` with the constant `± ∫ v f` added. -/
theorem isGenerator_multiplication_mul_derivative (hn : n ≠ 0) (inA : Bool) (i : ι)
    (v f : SideForm n P.N (bif inA then P.aPart else P.aPartᶜ)) {D M : StateOperator P ι deg}
    (hD : ∀ F l, (D F).1 l = F.1 (fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ f :: l))
    (hM : ∀ F, (M F).1 = simpleOperator P.boundaryOrientation inA [] (oneTerm [[i]] v) F.1) :
    IsGenerator (M * D) ∧ D * M =
      (koszulSign _ (compositeDegree n inA 1 - f.1) (compositeDegree n inA 1 + n - v.1) :
        LaurentSeries ℂ) • (M * D) +
      (koszulSign _ v.1 (compositeDegree n inA 1 - f.1) *
        HahnSeries.C ((Manifold.integral (𝓡 n) P.boundaryOrientation (wedgeSide v f).2.1 : ℝ) : ℂ) :
        LaurentSeries ℂ) • 1 := by
  refine ⟨mul_mem (NonUnitalAlgebra.subset_adjoin _ (Or.inr (isSimpleSeries_of_eq 1 inA []
    (oneTerm [[i]] v) fun F l => by rw [hM, one_mul]))) (isGenerator_derivative inA _ f hD),
    LinearMap.ext fun F => Subtype.ext (funext fun l => (hD (M F) l).trans ?_)⟩
  rw [hM, simpleOperator_fieldVariable _ inA hn F.2.1.1 ⟨[i], List.cons_ne_nil _ _⟩ fun _ => rfl,
    simpleOperator_constant _ inA hn F.2.1.1, add_comm]
  have h0 : wordsDegree n inA [[i]] + compositeDegree n inA ([] : List ι).length - v.1 =
      compositeDegree n inA 1 + n - v.1 := by
    cases inA <;> simp [wordsDegree, compositeDegree]
  have hD' : insertion (fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ f) F.1 = (D F).1 :=
    funext fun k => (hD F k).symm
  rw [h0, hD', ← hM]
  refine congrArg₂ (· + ·) rfl ?_
  show _ = _ * F.1 l
  rw [mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul]
  rfl

/-- **Factors that act independently**: the product of two operators that count the fields of a
letter, neither of which sees the field of the other, counts the ordered pairs of different fields.
It is `E² - E`, so it generates changes of data. -/
theorem isGenerator_pairs (inA : Bool) (i : ι)
    (h : ∀ F l, (T F).1 l =
      ((letterCount inA i l * (letterCount inA i l - 1) : ℕ) : LaurentSeries ℂ) * F.1 l) :
    IsGenerator T := by
  have hE := isGenerator_count (P := P) (deg := deg) inA i
  set E := countOperator (deg := deg) P.boundaryOrientation inA i
  have hT : T = E * E - E := by
    refine LinearMap.ext fun F => Subtype.ext (funext fun l => (h F l).trans ?_)
    show _ = (letterCount inA i l : LaurentSeries ℂ) * (letterCount inA i l * F.1 l) -
      letterCount inA i l * F.1 l
    rcases letterCount inA i l with _ | m
    · simp
    · push_cast
      ring
  rw [hT]
  exact sub_mem (mul_mem hE hE) hE

/-- **On a closed manifold only zero generates changes of data**, whatever the residual fields. -/
theorem isGenerator_of_isEmpty [IsEmpty P.N] : IsGenerator T ↔ T = 0 :=
  ⟨Supplements.eq_zero_of_isGenerator, fun h => h ▸ zero_mem _⟩

/-- The functional vanishes on boundary fields alone. -/
def VanishesOnFields (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ) :
    Prop :=
  ∀ l, (∀ x ∈ l, ∃ c, x.1 = Sum.inr c) → F l = 0

theorem vanishesOnFields_simpleOperator (inA : Bool) (J : List ι)
    (L : List (List ι) → SideForm n P.N (bif inA then P.aPart else P.aPartᶜ))
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ}
    (hF : VanishesOnFields F) :
    VanishesOnFields (simpleOperator P.boundaryOrientation inA J L F) := by
  intro l hl
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  have hr : ∀ x ∈ s.2.1, ∃ c, x.1 = Sum.inr c := fun x hx =>
    hl x ((QuantisationTheory.BVBFV.sublist_of_mem_splits hs).2.subset hx)
  have hv : ∀ (J : List ι) σ, valueAtField P.boundaryOrientation inA J σ F s.2.1 = 0 := by
    intro J σ
    unfold valueAtField
    split_ifs with hJ hn
    · rw [finsum_eq_zero_of_forall_eq_zero, mul_zero]
      intro y
      rw [hF, smul_zero]
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨c, hc⟩ := hr z hz
      obtain ⟨_ | c', α⟩ := z
      · simp at hc
      · exact ⟨_, rfl⟩
    · rw [hF _ hr, smul_zero, mul_zero]
    · rw [hF, mul_zero]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [⟨_, rfl⟩, hr x hx]
  split_ifs
  · simp [multipliedValue, hv]
  · exact mul_zero _

theorem vanishesOnFields_derivation
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ}
    (hF : VanishesOnFields F) : VanishesOnFields (fieldDerivation F) := by
  intro l hl
  rw [QuantisationTheory.BVBFV.fieldDerivation_eq_derivation_fieldMap P.isClopen_aPart]
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨⟨inA, I, q⟩, hc⟩ := hl x List.mem_cons_self
    have hl' := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [derivation_cons, ih (F := insertion x F) (fun m hm => hF _ fun y hy => ?_) hl', mul_zero,
      add_zero]
    · refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      refine hF _ fun y hy => ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨i, α⟩ := x
        obtain rfl := hc
        obtain rfl := List.mem_singleton.1 hz
        exact ⟨_, rfl⟩
      · exact hl' y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [⟨_, hc⟩, hm y hy]

/-- **Residual fields are spectators**: an operator that generates changes of data takes no residual
field away, so a state each term of which has one goes to such a state. -/
theorem vanishesOnFields_of_isGenerator (hT : IsGenerator T) :
    ∀ F, VanishesOnFields F.1 → VanishesOnFields (T F).1 := by
  induction hT using NonUnitalAlgebra.adjoin_induction with
  | mem S hS =>
    intro F hF l hl
    rcases hS with hS | ⟨α, z, inA, J, L, hS⟩
    · rw [hS, derivation_deRhamField F.2.1.1, Pi.smul_apply, vanishesOnFields_derivation hF l hl,
        smul_zero]
    · ext e
      rw [(hS F l e).2]
      refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
      rw [vanishesOnFields_simpleOperator (inA a) (J a) (L a) hF l hl, mul_zero]
      rfl
  | add x y _ _ hx hy =>
    intro F hF l hl
    show (x F).1 l + (y F).1 l = 0
    rw [hx F hF l hl, hy F hF l hl, add_zero]
  | zero => exact fun F hF l hl => rfl
  | mul x y _ _ hx hy => exact fun F hF => hx _ (hy F hF)
  | smul r x _ hx =>
    intro F hF l hl
    show r * (x F).1 l = 0
    rw [hx F hF l hl, mul_zero]

/-- **It is `τ ⊗ id`** (p.23), with `τ` on the boundary fields: residual variables `w` behind them
stay where they are. -/
theorem isGenerator_append (hT : IsGenerator T)
    {w : List (compositeSpace n P.N ι ρ P.aPart deg).Point} (hw : ∀ x ∈ w, ∃ r, x.1 = Sum.inl r)
    {F G : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}
    (h : ∀ l, G.1 l = F.1 (l ++ w)) (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    (T G).1 l = (T F).1 (l ++ w) :=
  hT.apply_append hw h l

/-- **It commutes with the BV Laplacian** if it has degree zero. -/
theorem isGenerator_laplacian [Fintype ι] [Fintype ρ] (hT : IsGenerator T) {m : ℤ}
    {F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation} (hF : HasDegree m F.1)
    (hTF : HasDegree m (T F).1) : T (laplacianOperator F) = laplacianOperator (T F) :=
  hT.apply_laplacianOperator hF hTF

end Generators

section Conjugations

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

/-- **Multiplication by `ħ` stays where it is**: a constant path, moved by zero. -/
theorem isConjugation_constant :
    IsConjugation (fun _ => (HahnSeries.single 1 1 : LaurentSeries ℂ) • (1 : StateOperator P ι deg))
      fun _ => 0 := by
  refine fun t _ => ⟨zero_mem _, fun _ _ _ _ _ => rfl, fun c F hF l e he => ?_,
    fun c F _ l e _ => rfl, fun F l e => ?_⟩
  · show ((HahnSeries.single 1 1 : LaurentSeries ℂ) * F.1 l).coeff e = 0
    rw [HahnSeries.coeff_single_mul, hF l _ (by linarith), mul_zero]
  · simpa using hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) _

/-- A function with derivative zero on the unit interval is constant there. -/
theorem eq_of_hasDerivWithinAt_zero {g : ℝ → ℂ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Set.Icc 0 1) t) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : g t = g 0 := by
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
    (fun _ _ => norm_zero.le) (Set.left_mem_Icc.2 zero_le_one) ht
  simpa [sub_eq_zero] using this

/-- **The operators `τ` and the start determine the path.** -/
theorem isConjugation_unique {Ω Ω' τ : ℝ → StateOperator P ι deg} (h : IsConjugation Ω τ)
    (h' : IsConjugation Ω' τ) (h0 : Ω 0 = Ω' 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Ω t = Ω' t := by
  have key : ∀ (m : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (c : ℤ)
      (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation),
      (∀ l e, 2 * e + listWeight l < c → (F.1 l).coeff e = 0) →
        ∀ l e, 2 * e + listWeight l < c + m → (((Ω t - Ω' t) F).1 l).coeff e = 0 := by
    intro m
    induction m with
    | zero =>
      intro t ht c F hF l e he
      have h1 := (h t ht).2.2.1 c F hF l e (by simpa using he.le)
      have h2 := (h' t ht).2.2.1 c F hF l e (by simpa using he.le)
      show ((Ω t F).1 l - (Ω' t F).1 l).coeff e = 0
      rw [HahnSeries.coeff_sub, h1, h2, sub_zero]
    | succ m ih =>
      intro t ht c F hF l e he
      have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun r => (((Ω r - Ω' r) F).1 l).coeff e) 0 (Set.Icc 0 1) s := by
        intro s hs
        have h1 := ((h s hs).2.2.2.2 F l e).sub ((h' s hs).2.2.2.2 F l e)
        have h2 := ih s hs (c + 1) (τ s F)
          (fun l e he => (h s hs).2.2.2.1 c F hF l e (by linarith)) l e
          (by push_cast at he ⊢; linarith)
        have h3 := (h s hs).2.2.2.1 (c + m) ((Ω s - Ω' s) F) (ih s hs c F hF) l e
          (by push_cast at he ⊢; linarith)
        refine (h1.congr_deriv ?_).congr (fun _ _ => rfl) rfl
        have h4 : ((Ω s * τ s - τ s * Ω s) F) - ((Ω' s * τ s - τ s * Ω' s) F) =
            (Ω s - Ω' s) (τ s F) - τ s ((Ω s - Ω' s) F) := by
          simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
          abel
        have h5 := congrArg (fun G : boundedOrderStates ι ρ P.aPart deg
          P.boundaryOrientation => (G.1 l).coeff e) h4
        refine Eq.trans ?_ (h5.trans ?_)
        · rfl
        · show ((((Ω s - Ω' s) (τ s F)).1 l) - ((τ s ((Ω s - Ω' s) F)).1 l)).coeff e = 0
          rw [HahnSeries.coeff_sub, h2, h3, sub_zero]
      rw [eq_of_hasDerivWithinAt_zero hd ht, h0, sub_self]
      rfl
  refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
  ext e
  obtain ⟨-, c, hc⟩ := F.2
  have := key (2 * e + listWeight l - c + 1).toNat t ht c F hc l e (by
    have := Int.self_le_toNat (2 * e + listWeight l - c + 1)
    linarith)
  rw [← sub_eq_zero, ← this]
  rfl

/-- **Only the times from zero to one count.** -/
theorem isConjugation_congr {Ω Ω' τ τ' : ℝ → StateOperator P ι deg} (h : IsConjugation Ω τ)
    (hΩ : Set.EqOn Ω' Ω (Set.Icc 0 1)) (hτ : Set.EqOn τ' τ (Set.Icc 0 1)) :
    IsConjugation Ω' τ' := by
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5⟩ := h t ht
  have h6 : ∀ F l e, ∀ s ∈ Set.Icc (0 : ℝ) 1, ((Ω' s F).1 l).coeff e = ((Ω s F).1 l).coeff e :=
    fun F l e s hs => by rw [hΩ hs]
  rw [hΩ ht, hτ ht]
  exact ⟨h1, h2, h3, h4, fun F l e => (h5 F l e).congr (h6 F l e) (h6 F l e t ht)⟩

/-- **Conjugation by `1 + t τ`**, where `τ` has square zero: the operators `(1 - t τ) Ω (1 + t τ)`
move by conjugation with `τ`. -/
theorem isConjugation_conjugate {Ω τ : StateOperator P ι deg} (hτ : IsGenerator τ)
    (hdeg : ∀ m F, HasDegree m F.1 → HasDegree m (τ F).1) (hord : RaisesOrder τ)
    (hsq : τ * τ = 0) (hΩ : RaisesOrder Ω) :
    IsConjugation (fun t => (1 - (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ) * Ω *
      (1 + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ)) fun _ => τ :=
  FieldTheoryResults.BVBFV.isConjugation_conjugate hτ hdeg hord hsq hΩ

/-- Counting the fields of a letter, times a series without constant term, moves data. -/
theorem smul_countOperator (inA : Bool) (i : ι) {z : LaurentSeries ℂ} (hz : ∀ e < 1, z.coeff e = 0)
    {T : StateOperator P ι deg}
    (hT : T = z • (countOperator P.boundaryOrientation inA i : StateOperator P ι deg)) :
    IsGenerator T ∧ (∀ m F, HasDegree m F.1 → HasDegree m (T F).1) ∧ RaisesOrder T := by
  have h : ∀ F l, (T F).1 l = z * (letterCount inA i l * F.1 l) := fun F l => by rw [hT]; rfl
  refine ⟨hT ▸ SMulMemClass.smul_mem z (isGenerator_count inA i), fun m F hF l hl => ?_,
    fun c F hF l e he => ?_⟩
  · rw [h, hF l hl, mul_zero, mul_zero]
  · rw [h]
    refine coeff_mul_eq_zero hz (m := e) (fun j hj => ?_) (by linarith)
    rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, hF l j (by linarith), smul_zero]

/-- **Rescaling a field**: if `D` puts in a field of the letter `i` and `E` counts the fields of
this letter then `[D, E] = D`, and `ħ (1 + t ħ) D` moves by conjugation with `ħ (1 + t ħ)⁻¹ E`. -/
theorem isConjugation_scaling (inA : Bool) (i : ι)
    (f : SideForm n P.N (bif inA then P.aPart else P.aPartᶜ)) {D : StateOperator P ι deg}
    (hD : ∀ F l, (D F).1 l = F.1 (fieldVariable inA ⟨[i], List.cons_ne_nil _ _⟩ f :: l)) :
    IsConjugation
      (fun t : ℝ =>
        (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ)) : LaurentSeries ℂ) • D)
      fun t : ℝ => (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹ :
        LaurentSeries ℂ) • (countOperator P.boundaryOrientation inA i : StateOperator P ι deg) := by
  intro t _
  obtain ⟨hne, hlow, hinv⟩ := scalingSeries t
  obtain ⟨h1, h2, h3⟩ := smul_countOperator (P := P) (deg := deg) inA i hinv rfl
  obtain ⟨E, hE', hE⟩ : ∃ E : StateOperator P ι deg, countOperator P.boundaryOrientation inA i = E ∧
      ∀ F l, (E F).1 l = letterCount inA i l * F.1 l := ⟨_, rfl, fun _ _ => rfl⟩
  rw [hE'] at h1 h2 h3 ⊢
  have hcomm : D * E - E * D = D := by
    refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
    show (D (E F)).1 l - (E (D F)).1 l = (D F).1 l
    rw [hD, hE, hE, hD, letterCount_field]
    push_cast
    ring
  refine ⟨h1, h2, fun c F hF l e he => ?_, h3, fun F l e => ?_⟩
  · show (_ * (D F).1 l).coeff e = 0
    rw [hD]
    refine coeff_mul_eq_zero hlow (m := e) (fun j hj => hF _ _ ?_) (by linarith)
    simp only [listWeight, List.map_cons, List.sum_cons, fieldVariable] at he ⊢
    simp
    linarith
  · have h1 : ((HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ)) : LaurentSeries ℂ) • D *
        (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹ : LaurentSeries ℂ) • E -
        (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹ : LaurentSeries ℂ) • E *
        (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ)) : LaurentSeries ℂ) • D) =
        (HahnSeries.single 2 1 : LaurentSeries ℂ) • D := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (HahnSeries.single 1 1 * _⁻¹)]
      refine (smul_sub _ _ _).symm.trans ?_
      rw [hcomm, mul_mul_mul_comm, mul_inv_cancel₀ hne, mul_one, HahnSeries.single_mul_single,
        one_mul]
      rfl
    rw [h1]
    have h2 : ∀ s : ℝ, ((((HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (s : ℂ)) :
        LaurentSeries ℂ) • D) F).1 l).coeff e =
        ((D F).1 l).coeff (e - 1) + (s : ℂ) * ((D F).1 l).coeff (e - 2) := fun s => by
      show ((HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (s : ℂ)) : LaurentSeries ℂ) *
        (D F).1 l).coeff e = _
      rw [mul_assoc, HahnSeries.coeff_single_mul, one_mul, add_mul, one_mul, HahnSeries.coeff_add,
        HahnSeries.coeff_single_mul, sub_sub]
      rfl
    have h3 : ((((HahnSeries.single 2 1 : LaurentSeries ℂ) • D) F).1 l).coeff e =
        1 * ((D F).1 l).coeff (e - 2) := HahnSeries.coeff_single_mul
    simp only [h2, h3]
    exact ((Complex.ofRealCLM.hasDerivWithinAt (x := t) (s := Set.Icc (0 : ℝ) 1)).mul_const
      _).const_add _

end Conjugations

section Rejected

variable {ι ρ : Type} {deg : ρ → ℕ}

/-- **On a closed manifold nothing moves.** -/
theorem isConjugation_of_isEmpty {n : ℕ} {P : PolarisedManifold n} [IsEmpty P.N]
    {Ω τ : ℝ → StateOperator P ι deg} (h : IsConjugation Ω τ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    τ t = 0 ∧ Ω t = Ω 0 := by
  have hτ := fun s hs => isGenerator_of_isEmpty.1 (h s hs).1
  refine ⟨hτ t ht, LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)⟩
  ext e
  refine eq_of_hasDerivWithinAt_zero (g := fun t => ((Ω t F).1 l).coeff e) (fun s hs => ?_) ht
  simpa [hτ s hs] using (h s hs).2.2.2.2 F l e

variable {P : PolarisedManifold 0}

/-- **The identity does not raise the order**, so it is no boundary operator that moves. -/
theorem not_isConjugation_one (τ : ℝ → StateOperator P ι deg) : ¬ IsConjugation (fun _ => 1) τ := by
  intro h
  have h1 := (h 0 (Set.left_mem_Icc.2 zero_le_one)).2.2.1 0 constantOne ?_ [] 0 le_rfl
  · simp [constantOne, BVBFV.one] at h1
  · intro l e he
    rcases l with _ | ⟨x, l⟩
    · have : e ≠ 0 := fun h => by simp [h, listWeight] at he
      simp [constantOne, BVBFV.one, this]
    · simp [constantOne, BVBFV.one]

variable [DiscreteTopology P.N] [Finite P.N]

/-- **An operator of another degree does not move data**: putting in a field has the degree of the
field. -/
theorem not_isConjugation_insertion (i : ι) {z : P.N} (hz : z ∈ P.aPart) :
    ¬ IsConjugation (fun _ => 0) fun _ => (HahnSeries.single (1 : ℤ) (1 : ℂ) : LaurentSeries ℂ) •
      insertionOperator P.boundaryOrientation
        (fieldVariable true ⟨[i], List.cons_ne_nil _ _⟩ ⟨0, pointField P.aPart z⟩) := by
  intro h
  have h1 := (h 0 (Set.left_mem_Icc.2 zero_le_one)).2.1 1 (letterState _ i z)
    (hasDegree_letterState _ i hz) [] (by simp [GradedSpace.listDegree])
  have h2 := insertionOperator_letterState P.boundaryOrientation i hz
  have h3 := congrArg (HahnSeries.coeff · 1)
      (((congrArg (HahnSeries.single (1 : ℤ) (1 : ℂ) * ·) h2).symm).trans h1)
  simp at h3

/-- **An operator that keeps the order does not move data**: counting the fields of a letter takes
the value of the letter to itself. -/
theorem not_isConjugation_count (i : ι) {z : P.N} (hz : z ∈ P.aPart) :
    ¬ IsConjugation (fun _ => 0) fun _ =>
      countOperator (ρ := Empty) (deg := Empty.elim) P.boundaryOrientation true i := by
  intro h
  obtain ⟨-, c, hc⟩ := (letterState (aPart := P.aPart) P.boundaryOrientation i z).2
  have key : ∀ m : ℕ, ∀ l e, 2 * e + listWeight l < c + m →
      ((letterState (aPart := P.aPart) P.boundaryOrientation i z).1 l).coeff e = 0 := by
    intro m
    induction m with
    | zero => simpa using hc
    | succ m ih =>
      intro l e he
      have h1 := (h 0 (Set.left_mem_Icc.2 zero_le_one)).2.2.2.1 (c + m) _ ih l e
        (by push_cast at he; linarith)
      exact (congrArg (HahnSeries.coeff · e) (letterCount_mul_letterState _ i hz l)).symm.trans h1
  have h2 := insertionOperator_letterState P.boundaryOrientation i hz
  have h3 := congrArg (HahnSeries.coeff · 0) h2
  simp only [HahnSeries.coeff_one, if_true] at h3
  refine one_ne_zero (h3.symm.trans (key (listWeight [fieldVariable (n := 0) (N := P.N) (ρ := Empty)
    (deg := Empty.elim) true ⟨[i], List.cons_ne_nil _ _⟩ ⟨0, pointField P.aPart z⟩] - c + 1).toNat
      _ 0 ?_))
  have := Int.self_le_toNat (listWeight [fieldVariable (n := 0) (N := P.N) (ρ := Empty)
    (deg := Empty.elim) true ⟨[i], List.cons_ne_nil _ _⟩ ⟨0, pointField P.aPart z⟩] - c + 1)
  linarith

/-- The value of a letter at a point has order one. -/
theorem coeff_letterState_eq_zero (i : ι) (z : P.N) {l : List (boundarySpace 0 P.N ι P.aPart).Point}
    {e : ℤ} (he : 2 * e + listWeight l ≠ 1) :
    ((letterState (aPart := P.aPart) P.boundaryOrientation i z).1 l).coeff e = 0 := by
  by_cases hl : l.length = 1
  · obtain ⟨⟨j | ⟨b, I, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 hl
    · exact j.2.2.elim
    · have h : (letterState (aPart := P.aPart) P.boundaryOrientation i z).1
          [⟨Sum.inr (b, I, q), α⟩] = if I.1 = [i] then
            HahnSeries.single 0 (1 * ((α.1 z fun _ => 0 : ℝ) : ℂ)) else 0 := rfl
      rw [h]
      split_ifs with hI
      · exact HahnSeries.coeff_single_of_ne fun h0 => he (by simp [listWeight, h0, hI])
      · rfl
  · rw [show (letterState (aPart := P.aPart) P.boundaryOrientation i z).1 l = 0 from
      PointFunctional.endValue_of_length i z 0 1 hl]
    rfl

end Rejected

section FreeOperator

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

/-- The de Rham operator raises the order. -/
theorem raisesOrder_deRhamOperator : RaisesOrder (deRhamOperator P ι deg) := fun c F hF l e he => by
  refine HahnSeries.coeff_single_mul.trans ?_
  rw [coeff_fieldDerivation_eq_zero hF (by linarith), mul_zero]

/-- Its square is zero. -/
theorem deRhamOperator_deRhamOperator
    (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation) :
    deRhamOperator P ι deg (deRhamOperator P ι deg F) = 0 := by
  have hA := P.isClopen_aPart
  have h : fieldDerivation (fieldDerivation F.1) = 0 := by
    simp only [QuantisationTheory.BVBFV.fieldDerivation_eq_derivation_fieldMap hA]
    refine derivation_derivation odd_neg_one _ (fun i c hc c' hc' => ?_) F.2.1.1
    rcases i with i | ⟨inA, I, q⟩
    · exact absurd hc List.not_mem_nil
    obtain rfl := List.mem_singleton.1 hc
    obtain rfl := List.mem_singleton.1 hc'
    exact signedDerivativeLinear_comp (by cases inA; exacts [hA.compl.1, hA.1]) _ _ q
  refine Subtype.ext ?_
  show _ • fieldDerivation (_ • fieldDerivation F.1) = 0
  rw [fieldDerivation_smul, h, smul_zero, smul_zero]

end FreeOperator

section EquivalentStates

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

/-- A path run backwards has minus the derivative. -/
theorem hasFunctionalDerivAt_reverse {α : Type} {f f' : ℝ → α → LaurentSeries ℂ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFunctionalDerivAt f (f' t) t) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasFunctionalDerivAt (fun s => f (1 - s)) (-f' (1 - t)) t := by
  have hm : Set.MapsTo (fun s : ℝ => 1 - s) (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  intro l e
  have h1 : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Set.Icc 0 1) t :=
    (hasDerivWithinAt_id t _).const_sub 1
  refine ((h (1 - t) (hm ht) l e).scomp t h1 hm).congr_deriv ?_
  simp

/-- **Changes of data can be run backwards.** -/
theorem isConjugation_reverse {Ω τ : ℝ → StateOperator P ι deg} (h : IsConjugation Ω τ) :
    IsConjugation (fun t => Ω (1 - t)) fun t => -τ (1 - t) := by
  intro t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := h _ ht'
  refine ⟨neg_mem h1, fun m F hF l hl => ?_, h3, fun c F hF l e he => ?_, fun F => ?_⟩
  · show -((τ (1 - t) F).1 l) = 0
    rw [h2 m F hF l hl, neg_zero]
  · show (-((τ (1 - t) F).1 l)).coeff e = 0
    rw [HahnSeries.coeff_neg, h4 c F hF l e he, neg_zero]
  · have h5 := hasFunctionalDerivAt_reverse (fun s hs => (h s hs).2.2.2.2 F) ht
    have h6 : Ω (1 - t) * -τ (1 - t) - -τ (1 - t) * Ω (1 - t) =
        -(Ω (1 - t) * τ (1 - t) - τ (1 - t) * Ω (1 - t)) := by
      refine LinearMap.ext fun G => ?_
      show Ω (1 - t) (-τ (1 - t) G) - -τ (1 - t) (Ω (1 - t) G) =
        -(Ω (1 - t) (τ (1 - t) G) - τ (1 - t) (Ω (1 - t) G))
      rw [map_neg]
      abel
    show HasFunctionalDerivAt _ ((Ω (1 - t) * -τ (1 - t) - -τ (1 - t) * Ω (1 - t)) F).1 t
    rw [h6]
    exact h5

variable [Fintype ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W₀ W : ResidualSpace P}
  {φ φ' φ'' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}

/-- **Equivalence of states of the same data is symmetric.** -/
theorem areEquivalentStates_symm (h : AreEquivalentStates V W W φ φ') :
    AreEquivalentStates V W W φ' φ := by
  obtain ⟨Ω, τ, ψ, χ, h0, h1, hc, rfl, rfl, hψ⟩ := h
  refine ⟨_, _, fun t => ψ (1 - t), fun t => -χ (1 - t), fun F => by simpa using h1 F,
    fun F => by simpa using h0 F, isConjugation_reverse hc, by simp, by simp, fun t ht => ?_⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨h2, h3, -⟩ := hψ _ ht'
  refine ⟨h2, fun l hl => ?_, ?_⟩
  · show -((χ (1 - t)).1 l) = 0
    rw [h3 l hl, neg_zero]
  · have h4 := hasFunctionalDerivAt_reverse (fun s hs => (hψ s hs).2.2) ht
    have h5 := coordinateLaplacian_smul (χ (1 - t)).1 (-1)
    rw [neg_one_smul, neg_one_smul] at h5
    refine cast (congrArg (fun g => HasFunctionalDerivAt _ g t) ?_) h4
    have h6 : ∀ a b c : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ,
        -(a + b - c) = -a + -b - -c := fun a b c => by abel
    refine (h6 _ _ _).trans ?_
    rw [← smul_neg, ← h5]
    show _ = _ + (Ω (1 - t) (-χ (1 - t))).1 - _
    rw [map_neg]
    rfl

/-- **It is transitive.** -/
theorem areEquivalentStates_trans (h : AreEquivalentStates V W₀ W φ φ')
    (h' : AreEquivalentStates V W W φ' φ'') : AreEquivalentStates V W₀ W φ φ'' :=
  QuantisationTheory.BVBFV.areEquivalentStates_trans h h'

/-- **Equivalent states solve the modified quantum master equation.** -/
theorem closed_of_areEquivalentStates (h : AreEquivalentStates V W₀ W φ φ') :
    IsFormalImage (W.masterOperator V) φ' 0 := by
  obtain ⟨Ω, τ, ψ, χ, -, h1, -, -, rfl, hψ⟩ := h
  rw [← (hψ 1 (Set.right_mem_Icc.2 zero_le_one)).1]
  exact isFormalImage_add (isFormalImage_coordinateLaplacian _) (h1 (ψ 1))

open QuantisationTheory.BVBFV (stateLaplacian)

/-- The operator of the modified quantum master equation on states. -/
theorem masterOperator_apply {Ω : StateOperator P ι W.deg}
    (hΩ : ∀ F, IsFormalImage (W.boundaryOperator V) F.1 (Ω F).1)
    {F F' : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation}
    (h : IsFormalImage (W.masterOperator V) F.1 F'.1) :
    ((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W + Ω) F = F' :=
  Subtype.ext (funext fun l => HahnSeries.ext (funext fun e => (isFormalImage_add
    (isFormalImage_coordinateLaplacian F.1) (hΩ F) l e).2.trans (h l e).2.symm))

/-- **Exact terms may be added**: closed states that differ by `(ħ² Δ + Ω) χ` are equivalent, where
both data have the boundary operator `Ω`. -/
theorem areEquivalentStates_exact {Ω : StateOperator P ι W.deg}
    (h0 : ∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω F).1)
    (h1 : ∀ F, IsFormalImage (W.boundaryOperator V) F.1 (Ω F).1) (hΩ : RaisesOrder Ω)
    {φ φ' χ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation}
    (hφ : IsFormalImage (W.masterOperator V) φ.1 0)
    (hφ' : IsFormalImage (W.masterOperator V) φ'.1 0) (hχ : HasDegree (-1) χ.1)
    (h : IsFormalImage (W.masterOperator V) χ.1 (φ' - φ).1) :
    AreEquivalentStates V W₀ W φ.1 φ'.1 := by
  obtain ⟨A, τ, Ψ, χ', -, hA, -, hA0, hA1, rfl, rfl⟩ := QuantisationTheory.BVBFV.areJoined_of_exact hΩ
    (masterOperator_apply h1 (F' := 0) hφ) (masterOperator_apply h1 (F' := 0) hφ') hχ
    (masterOperator_apply h1 h)
  exact QuantisationTheory.BVBFV.areEquivalentStates_iff.2 ⟨A, τ, Ψ, χ', fun F => hA0 ▸ h0 F,
    fun F => hA1 ▸ h1 F, hA, rfl, rfl⟩

/-- **The two equations of a change of data keep a closed state closed**: let the operators `U t`
solve `dU/dt = -τ U` and carry `Ω 0` to `Ω t`, with `dΩ/dt = [Ω, τ]`.  Then a closed state `φ` moves
along the closed states `U t φ`, so it is equivalent to the last of them. -/
theorem areEquivalentStates_flow {Ω τ U : ℝ → StateOperator P ι W.deg}
    (h : ∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω 0 F).1 ∧
      IsFormalImage (W.boundaryOperator V) F.1 (Ω 1 F).1) (hΩ : IsConjugation Ω τ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ω t * U t = U t * Ω 0 ∧ Commute (stateLaplacian ι W) (U t) ∧
      ∀ F, HasFunctionalDerivAt (fun s => (U s F).1) (-(τ t * U t) F).1 t)
    {φ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation}
    (hφ : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian φ.1 + (Ω 0 φ).1 = 0) :
    AreEquivalentStates V W₀ W φ.1 (U 1 φ).1 := by
  refine QuantisationTheory.BVBFV.areEquivalentStates_iff.2 ⟨Ω, τ, fun t => U t φ, fun _ => 0,
    fun F => (h F).1, fun F => (h F).2, ⟨hΩ, fun t ht => ⟨?_, fun _ _ => rfl, fun l e => ?_⟩⟩,
    congrArg (fun T => (T φ).1) hU0, rfl⟩
  · have h2 : ((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W + Ω t) * U t =
        U t * ((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W + Ω 0) := by
      rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hU t ht).2.1, (hU t ht).1]
    exact (congrArg (· φ) h2).trans ((congrArg (U t) (Subtype.ext hφ)).trans (map_zero _))
  · rw [map_zero, zero_sub]
    exact (hU t ht).2.2 φ l e

/-- **Conjugation moves a state `φ` to `φ - τ φ`**, if `τ` has square zero: where the boundary
operators of the data are `Ω` and `(1 - τ) Ω (1 + τ)` these two are equivalent. -/
theorem areEquivalentStates_sub {Ω τ : StateOperator P ι W.deg} (hτ : IsGenerator τ)
    (hdeg : ∀ m F, HasDegree m F.1 → HasDegree m (τ F).1) (hord : RaisesOrder τ)
    (hsq : τ * τ = 0) (hΩ : RaisesOrder Ω)
    (h : ∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω F).1 ∧
      IsFormalImage (W.boundaryOperator V) F.1 (((1 - τ) * Ω * (1 + τ)) F).1) {m : ℤ}
    {φ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation} (hφ : HasDegree m φ.1)
    (hc : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian φ.1 + (Ω φ).1 = 0) :
    AreEquivalentStates V W₀ W φ.1 (φ - τ φ).1 :=
  FieldTheoryResults.BVBFV.areEquivalentStates_sub hτ hdeg hord hsq hΩ (fun F => (h F).1) (fun F => (h F).2)
    hφ hc

/-- **Rescaling a boundary field is a change of data of abelian BF theory**: a closed state is
equivalent to its product with `1 + ħ` for each field of one letter. -/
theorem areEquivalentStates_rescale (inA : Bool) (i : ι)
    {φ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation}
    (hφ : IsFormalImage (W.masterOperator (freeTheory P ι)) φ.1 0) :
    AreEquivalentStates (freeTheory P ι) W₀ W φ.1
      fun l => (1 + HahnSeries.single 1 1) ^ letterCount inA i l * φ.1 l := by
  have hz : ∀ t : ℝ, ∀ e < 1, (-(HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹) :
      LaurentSeries ℂ).coeff e = 0 := fun t e he => by
    rw [HahnSeries.coeff_neg, (scalingSeries t).2.2 e he, neg_zero]
  have hcomm := commute_deRhamOperator_factorOperator (P := P) (deg := W.deg)
    (fun s : Multiset (Bool × Multiset ι) => (s.count (inA, {i}) : LaurentSeries ℂ))
    fun _ _ => coeff_natCast_eq_zero _
  have h := areEquivalentStates_flow (V := freeTheory P ι) (W₀ := W₀) (W := W)
    (Ω := fun _ => deRhamOperator P ι W.deg)
    (τ := fun t => (-(HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹) :
      LaurentSeries ℂ) • (countOperator P.boundaryOrientation inA i : StateOperator P ι W.deg))
    (U := rescaleOperator P.boundaryOrientation inA i)
    (fun F => ⟨isFormalImage_deRhamOperator W₀ F, isFormalImage_deRhamOperator W F⟩)
    (fun t ht => ?_) ?_ (fun t ht => ⟨commute_deRhamOperator_factorOperator _ _,
      commute_stateLaplacian_factorOperator _ _ _, fun F l e => ?_⟩)
    (congrArg Subtype.val (masterOperator_apply (isFormalImage_deRhamOperator W) (F' := 0) hφ))
  · refine (congrArg (AreEquivalentStates _ W₀ W φ.1) (funext fun l => ?_)).mp h
    show (1 + HahnSeries.single 1 ((1 : ℝ) : ℂ)) ^ letterCount inA i l * φ.1 l = _
    rw [Complex.ofReal_one]
  · obtain ⟨h1, h2, h3⟩ := smul_countOperator (P := P) (deg := W.deg) inA i (hz t) rfl
    refine ⟨h1, h2, raisesOrder_deRhamOperator, h3, fun F l e => ?_⟩
    exact (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) _).congr_deriv
      (congrArg (fun T : StateOperator P ι W.deg => ((T F).1 l).coeff e)
        (sub_eq_zero.2 (hcomm.smul_right _).eq)).symm
  · refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
    show (1 + HahnSeries.single 1 ((0 : ℝ) : ℂ)) ^ letterCount inA i l * F.1 l = F.1 l
    simp
  · refine (hasDerivWithinAt_scalingPower (letterCount inA i l) (F.1 l) e t _).congr_deriv
      (congrArg (HahnSeries.coeff · e) ?_)
    show _ = -(-(HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹) * _)
    rw [neg_mul, neg_neg]
    rfl

end EquivalentStates

section StatePaths

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} [Fintype ι] [Fintype ρ] {deg : ρ → ℕ}
  {φ : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}

/-- **A constant `χ` adds an exact term**: the states `φ + t (ħ² Δ + Ω) χ` follow it. -/
theorem isStatePath_exact {Ω : StateOperator P ι deg}
    {χ κ : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}
    (hφ : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian φ.1 + (Ω φ).1 = 0)
    (hχ : HasDegree (-1) χ.1)
    (hκ : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian χ.1 + (Ω χ).1 = κ.1)
    (hκ' : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian κ.1 + (Ω κ).1 = 0) :
    IsStatePath (fun _ => Ω) (fun _ => 0)
      (fun t : ℝ => φ + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • κ) fun _ => χ := by
  refine fun t _ => ⟨?_, hχ, fun l e => ?_⟩
  · have h := coordinateLaplacian_add φ.1 ((HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • κ.1)
    rw [coordinateLaplacian_smul] at h
    have h' : (Ω (φ + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • κ)).1 =
        (Ω φ).1 + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • (Ω κ).1 := by
      rw [map_add, map_smul]
      rfl
    refine (congrArg₂ (HahnSeries.single (2 : ℤ) (1 : ℂ) • · + ·) h h').trans ?_
    rw [smul_add, add_add_add_comm, hφ, zero_add, smul_comm, ← smul_add, hκ', smul_zero]
  · have h : ∀ s : ℝ, ((φ + (HahnSeries.C (s : ℂ) : LaurentSeries ℂ) • κ).1 l).coeff e =
        (φ.1 l).coeff e + s * (κ.1 l).coeff e := fun s => by
      show (φ.1 l + HahnSeries.C (s : ℂ) * κ.1 l).coeff e = _
      rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    simp only [h, hκ]
    refine HasDerivWithinAt.congr_deriv (((Complex.ofRealCLM.hasDerivWithinAt (x := t)
      (s := Set.Icc (0 : ℝ) 1)).mul_const ((κ.1 l).coeff e)).const_add _) ?_
    simp

/-- **Conjugation by `1 + t τ` moves a closed state `φ` to `φ - t τ φ`**, if `τ` has square zero:
these states are closed for the operators `(1 - t τ) Ω (1 + t τ)` at the same time. -/
theorem isStatePath_conjugate {Ω τ : StateOperator P ι deg} (hτ : IsGenerator τ)
    (hdeg : ∀ m F, HasDegree m F.1 → HasDegree m (τ F).1) (hord : RaisesOrder τ)
    (hsq : τ * τ = 0) (hΩ : RaisesOrder Ω) {m : ℤ}
    {φ : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation} (hφ : HasDegree m φ.1)
    (hc : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian φ.1 + (Ω φ).1 = 0) :
    IsStatePath (fun t => (1 - (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ) * Ω *
      (1 + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ)) (fun _ => τ)
      (fun t : ℝ => φ - (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ φ) fun _ => 0 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFunctionalDerivAt
      (fun s : ℝ => (φ - (HahnSeries.C (s : ℂ) : LaurentSeries ℂ) • τ φ).1)
      (-τ (φ - (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ φ)).1 t := fun t _ l e => by
    have h : ∀ s : ℝ, ((φ - (HahnSeries.C (s : ℂ) : LaurentSeries ℂ) • τ φ).1 l).coeff e =
        (φ.1 l).coeff e + s * (-((τ φ).1 l).coeff e) - s * (s * 0) := fun s => by
      simp [sub_eq_add_neg]
    refine ((hasDerivWithinAt_quadratic _ _ _ _ t).congr_deriv ?_).congr (fun s _ => h s) (h t)
    rw [map_sub, map_smul, show τ (τ φ) = 0 from LinearMap.congr_fun hsq φ]
    simp
  refine fun t ht => ⟨?_, fun _ _ => rfl, ?_⟩
  · have h := (FieldTheoryResults.BVBFV.isConjugation_conjugate hτ hdeg hord hsq hΩ).closed (φ := ![φ, τ φ])
      (m := m) (by simp [Fin.forall_fin_two, hφ, hdeg m φ hφ]) (a := ![fun _ => 1, fun t => -t])
      (Fin.forall_fin_two.2 ⟨differentiableOn_const _,
        Complex.ofRealCLM.differentiable.neg.differentiableOn⟩)
      (ψ := fun t => φ - (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ φ)
      (fun t => by simp [sub_eq_add_neg]) hd (Subtype.ext ?_) ht
    · exact (congrArg (· + _) (coe_laplacianOperator _).symm).trans (congrArg Subtype.val h)
    · refine (congrArg (· + _) (coe_laplacianOperator _)).trans ?_
      simpa using hc
  · refine (congrArg (HasFunctionalDerivAt _ · t) ?_).mp (hd t ht)
    funext l
    simp [coordinateLaplacian_zero]

/-- Let `φ` have one field of the letter `i`, and let `x` be a series without constant term.  The
states `(1 + t x) φ` follow `-x (1 + t x)⁻¹ E`, where `E` counts these fields. -/
theorem isStatePath_series (inA : Bool) (i : ι) {x : LaurentSeries ℂ} (hx : ∀ e ≤ 0, x.coeff e = 0)
    (hφ : coordinateLaplacian φ.1 = 0) (hi : ∀ l, letterCount inA i l * φ.1 l = φ.1 l) :
    IsStatePath (fun _ => 0)
      (fun t : ℝ => (-(x * (1 + HahnSeries.C (t : ℂ) * x)⁻¹) : LaurentSeries ℂ) •
        (countOperator P.boundaryOrientation inA i : StateOperator P ι deg))
      (fun t : ℝ => (1 + HahnSeries.C (t : ℂ) * x : LaurentSeries ℂ) • φ) fun _ => 0 := by
  refine fun t _ => ⟨?_, fun _ _ => rfl, fun l e => ?_⟩
  · have h := coordinateLaplacian_smul φ.1 (1 + HahnSeries.C (t : ℂ) * x)
    rw [hφ, smul_zero] at h
    exact (congrArg (HahnSeries.single (2 : ℤ) (1 : ℂ) • · + 0) h).trans (by simp)
  · have h : ∀ s : ℝ, (((1 + HahnSeries.C (s : ℂ) * x : LaurentSeries ℂ) • φ).1 l).coeff e =
        (φ.1 l).coeff e + s * (x * φ.1 l).coeff e := fun s => by
      show ((1 + HahnSeries.C (s : ℂ) * x) * φ.1 l).coeff e = _
      rw [add_mul, one_mul, HahnSeries.coeff_add, mul_assoc, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul]
    have h' : (HahnSeries.single (2 : ℤ) (1 : ℂ) * coordinateLaplacian
        (0 : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ) l + 0 -
          -(x * (1 + HahnSeries.C (t : ℂ) * x)⁻¹) * ((letterCount inA i l : LaurentSeries ℂ) *
            ((1 + HahnSeries.C (t : ℂ) * x) * φ.1 l))).coeff e = 1 * (x * φ.1 l).coeff e := by
      rw [coordinateLaplacian_zero, Pi.zero_apply, mul_zero, zero_add, zero_sub,
        mul_left_comm (letterCount inA i l : LaurentSeries ℂ), hi, neg_mul, neg_neg, mul_assoc,
        inv_mul_cancel_left₀ (QuantisationTheory.BVBFV.coeff_rate hx t).1, one_mul]
    simp only [h]
    refine HasDerivWithinAt.congr_deriv ?_ h'.symm
    exact ((Complex.ofRealCLM.hasDerivWithinAt (x := t) (s := Set.Icc (0 : ℝ) 1)).mul_const
      _).const_add _

/-- **The operator `τ` acts with a minus sign**: if `φ` has one field of the letter `i` the states
`(1 + t ħ) φ` follow `-ħ (1 + t ħ)⁻¹ E`, where `E` counts these fields. -/
theorem isStatePath_scaling (inA : Bool) (i : ι) (hφ : coordinateLaplacian φ.1 = 0)
    (hi : ∀ l, letterCount inA i l * φ.1 l = φ.1 l) :
    IsStatePath (fun _ => 0)
      (fun t : ℝ => (-(HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹) :
        LaurentSeries ℂ) • (countOperator P.boundaryOrientation inA i : StateOperator P ι deg))
      (fun t : ℝ => (1 + HahnSeries.single 1 (t : ℂ) : LaurentSeries ℂ) • φ) fun _ => 0 := by
  have h : ∀ t : ℂ, HahnSeries.C t * HahnSeries.single (1 : ℤ) (1 : ℂ) = HahnSeries.single 1 t :=
    fun t => by rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have h' := isStatePath_series (x := HahnSeries.single 1 1) inA i
    (fun e he => HahnSeries.coeff_single_of_ne (by omega)) hφ hi
  simpa only [h] using h'

/-- **Without operators only terms of degree zero are added.** -/
theorem hasDegree_sub_of_isStatePath
    {ψ χ : ℝ → boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}
    (h : IsStatePath (fun _ => 0) (fun _ => 0) ψ χ) : HasDegree 0 ((ψ 1).1 - (ψ 0).1) := by
  intro l hl
  ext e
  have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, coordinateLaplacian (χ t).1 l = 0 := fun t ht =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
      ((h t ht).2.1 _ fun hd => hl (by
        simp only [GradedSpace.listDegree, List.map_cons, List.sum_cons] at hd ⊢
        simp [compositeSpace] at hd ⊢
        omega))
  have h1 := eq_of_hasDerivWithinAt_zero (g := fun t => ((ψ t).1 l).coeff e) (fun t ht => ?_)
    (Set.right_mem_Icc.2 zero_le_one)
  · rw [Pi.sub_apply, HahnSeries.coeff_sub, h1, sub_self]
    rfl
  · refine ((h t ht).2.2 l e).congr_deriv ?_
    simp [h0 t ht]

end StatePaths

section ExactTerms

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W₀ W : ResidualSpace P} {Ω : StateOperator P ι W.deg}

/-- **Exact terms may be added**: when `Ω` is the boundary operator, a closed state `φ` is
equivalent to `φ + (ħ² Δ + Ω) χ`. -/
theorem areEquivalentStates_add_exact
    (h₀ : ∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω F).1)
    (h₁ : ∀ F, IsFormalImage (W.boundaryOperator V) F.1 (Ω F).1) (hΩ : RaisesOrder Ω)
    {φ χ κ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation}
    (hφ : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian φ.1 + (Ω φ).1 = 0)
    (hχ : HasDegree (-1) χ.1)
    (h : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian χ.1 + (Ω χ).1 = κ.1)
    (hκ : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian κ.1 + (Ω κ).1 = 0) :
    AreEquivalentStates V W₀ W φ.1 (φ.1 + κ.1) := by
  refine ⟨_, _, _, _, h₀, h₁, fun t _ => ⟨zero_mem _, fun _ _ _ _ _ => rfl, hΩ,
    fun _ _ _ _ _ _ => rfl, fun F l e => ?_⟩, by simp, by simp, isStatePath_exact hφ hχ h hκ⟩
  exact (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (((Ω F).1 l).coeff e)).congr_deriv (by simp)

end ExactTerms

section Cylinder

/-- Residual fields without coordinates, with the empty type for them. -/
def withoutCoordinates {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) [IsEmpty W.Res] :
    ResidualSpace P where
  Res := Empty
  deg := Empty.elim
  deg_le r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  duality r := r.elim
  differential r := r.elim
  differential_eq_zero r := r.elim
  extDeriv_chi r := r.elim
  extDeriv_chiDual s := s.elim
  exists_cycle q α := by
    obtain ⟨a, -, -, β, hβ, h⟩ := W.exists_cycle q α
    exact ⟨Empty.elim, fun r => r.elim, fun s => s.elim, β, hβ, fun x w => (h x w).trans (by simp)⟩
  exists_primitive q a β _ _ _ := ⟨Empty.elim, fun s => s.elim⟩
  propagator := W.propagator
  smooth_propagator := W.smooth_propagator
  propagator_aPart := W.propagator_aPart
  propagator_bPart := W.propagator_bPart
  extDeriv_propagator x hx w := (W.extDeriv_propagator x hx w).trans (by simp)
  propagator_sphere := W.propagator_sphere

/-- **`Ω₀` is needed**: on a cylinder it generates changes of data, and series of simple operators
alone do not generate it. -/
theorem exists_isGenerator_notMem_simpleSeries : ∃ (P : PolarisedManifold 1)
    (T : StateOperator P Unit (Empty.elim : Empty → ℕ)), IsGenerator T ∧
      T ∉ NonUnitalAlgebra.adjoin (LaurentSeries ℂ) {S | IsSimpleSeries S} := by
  let P : PolarisedManifold 1 := ofBordism (BordismB.cylinder BordismB.circle)
  have : Nonempty P.N := ⟨Sum.inr (1 : Circle)⟩
  exact ⟨P, deRhamOperator P Unit Empty.elim, isGenerator_deRhamOperator.1,
    deRhamOperator_notMem_adjoin one_ne_zero fun _ hS => hS⟩

/-- **The boundary operator makes states exact**: on a cylinder without residual fields zero is
equivalent to a state `Ω ∫ λ ∧ 𝔹` that is not zero. -/
theorem exists_areEquivalentStates_zero : ∃ (P : PolarisedManifold 1) (W : ResidualSpace P),
    IsEmpty W.Res ∧ ∃ φ ≠ 0, AreEquivalentStates (freeTheory P Unit) W W 0 φ := by
  let P : PolarisedManifold 1 := ofBordism (BordismB.cylinder BordismB.circle)
  have hP := subsingleton_cohomology_cylinder BordismB.circle
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨r, eA, eB, hd⟩ := P.exists_dualBases gf.classA_repA gf.classB_repB
  let W₀ : ResidualSpace P := .ofBases (gf := gf) ⟨r, eA, eB, hd⟩
  have hW : IsEmpty W₀.Res := ⟨fun x => (eA x.1).ne_zero x.2 (@Subsingleton.elim _ (hP x.1).1 _ _)⟩
  let W := withoutCoordinates W₀
  have hne : ∃ (γ : sideForms 1 P.N (Set.univ : Set P.N) 0) (α : sideForms 1 P.N P.aPartᶜ 0),
      QuantisationTheory.BVBFV.formPairing P.boundaryOrientation γ.1
        (Manifold.extDeriv (𝓡 1) α.1) ≠ 0 := by
    let y₀ : P.N := Sum.inr (1 : Circle)
    have hy₀ : y₀ ∈ P.aPartᶜ := fun ⟨_, h⟩ => Sum.inl_ne_inr h
    let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    obtain ⟨f, hf⟩ := Manifold.exists_contMDiffMap_mfderiv_eq (E := EuclideanSpace ℝ (Fin 1)) y₀ p₀
    let α : sideForms 1 P.N P.aPartᶜ 0 := ⟨_, QuantisationTheory.BVBFV.Union.isSmoothForm_indicator
      P.isClopen_aPart.compl ((Manifold.isSmoothForm_constOfIsEmpty_iff f).2 f.contMDiff),
      fun _ hy => if_neg hy⟩
    have hα : Manifold.extDeriv (𝓡 1) α.1 ≠ 0 := fun h => by
      have h1 := (Manifold.extDeriv_constOfIsEmpty_apply f y₀
        (f.contMDiff.mdifferentiable (by simp) y₀) (EuclideanSpace.single 0 1)).symm.trans
          (DFunLike.congr_fun ((Manifold.extDeriv_congr_of_eqOn P.isClopen_aPart.compl.isOpen
            (fun y hy => (if_pos hy).symm) hy₀).trans (congrFun h y₀)) _)
      rw [hf] at h1
      have h2 : p₀ (EuclideanSpace.single 0 1) = 1 := by simp [p₀]
      exact one_ne_zero (h2.symm.trans h1)
    by_contra! H
    exact hα (QuantisationTheory.BVBFV.eq_zero_of_forall_formPairing_eq_zero _ (zero_add 1)
      α.2.1.extDeriv fun γ hγ => H ⟨γ, hγ, fun y hy => absurd (Set.mem_univ y) hy⟩ α)
  obtain ⟨γ, α, h⟩ := hne
  let χ : boundedOrderStates Unit W.Res P.aPart W.deg P.boundaryOrientation :=
    letterIntegral false () γ
  have h0 : ∀ F : boundedOrderStates Unit W.Res P.aPart W.deg P.boundaryOrientation,
      coordinateLaplacian F.1 = 0 := fun F => funext fun l =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun r _ => r.elim
  refine ⟨P, W, inferInstanceAs (IsEmpty Empty), (deRhamOperator P Unit W.deg χ).1, fun h1 => ?_,
    ?_⟩
  · have h2 := coeff_deRhamOperator false () γ α
    rw [show (deRhamOperator P Unit Empty.elim (letterIntegral false () γ)).1 = 0 from h1] at h2
    simp [h] at h2
  · have := areEquivalentStates_add_exact (W₀ := W) (W := W) (φ := 0) (χ := χ)
      (κ := deRhamOperator P Unit W.deg χ) (isFormalImage_deRhamOperator W)
      (isFormalImage_deRhamOperator W) raisesOrder_deRhamOperator ?_ ?_ ?_ ?_
    · simpa using this
    · rw [h0, map_zero, smul_zero, zero_add]
      rfl
    · intro l hl
      by_cases hl1 : l.length = 1
      · obtain ⟨⟨⟨_, _, r⟩ | ⟨b, I, q⟩, β⟩, rfl⟩ := List.length_eq_one_iff.1 hl1
        · exact r.elim
        · refine (congrArg HahnSeries.C ?_).trans (map_zero _)
          by_cases hq : q = 1
          · subst hq
            refine mul_eq_zero_of_left (if_neg fun h => hl ?_) _
            obtain ⟨rfl, hI⟩ := Prod.mk_inj.1 h
            simp [GradedSpace.listDegree, W, withoutCoordinates, compositeSpace, compositeDegree,
              show I.1 = [()] from hI]
          · exact mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2
              (QuantisationTheory.BVBFV.formPairing_of_degree_ne _
                (fun h => hq ((zero_add q).symm.trans h)) _ _))
      · exact QuantisationTheory.BVBFV.singleFunctional_of_length_ne _ _ hl1
    · rw [h0, smul_zero, zero_add]
    · rw [h0, deRhamOperator_deRhamOperator, smul_zero, zero_add]
      rfl

end Cylinder

section FreeTheory

variable {P : PolarisedManifold 0} {ι : Type} [Fintype ι]

/-- **States of the theory without vertices in dimension one** are equivalent when a path without
boundary operators joins them. -/
theorem areEquivalentStates_free_iff {W₀ W : ResidualSpace P}
    {φ φ' : List (compositeSpace 0 P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ} :
    AreEquivalentStates (freeTheory P ι) W₀ W φ φ' ↔
      ∃ (τ : ℝ → StateOperator P ι W.deg)
        (ψ χ : ℝ → boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation),
        IsConjugation (fun _ => 0) τ ∧ ψ 0 = φ ∧ ψ 1 = φ' ∧ IsStatePath (fun _ => 0) τ ψ χ := by
  constructor
  · rintro ⟨Ω, τ, ψ, χ, h0, -, hc, hφ, hφ', hψ⟩
    have hz : IsConjugation (fun _ => 0) τ := fun t ht => ⟨(hc t ht).1, (hc t ht).2.1,
      fun _ _ _ _ _ _ => rfl, (hc t ht).2.2.2.1, fun F l e => by
        simpa using hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℂ)⟩
    have h : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ω t = 0 := fun t ht => isConjugation_unique hc hz
      (LinearMap.ext fun F => Subtype.ext
        (isFormalImage_zero.1 (boundaryOperator_free W₀ ▸ h0 F))) ht
    exact ⟨τ, ψ, χ, hz, hφ, hφ', fun t ht => h t ht ▸ hψ t ht⟩
  · rintro ⟨τ, ψ, χ, h⟩
    exact ⟨fun _ => 0, τ, ψ, χ, fun F => boundaryOperator_free W₀ ▸ isFormalImage_zero.2 rfl,
      fun F => boundaryOperator_free W ▸ isFormalImage_zero.2 rfl, h⟩

/-- The operator of the master equation of this theory is the Laplacian. -/
theorem isFormalImage_master_free {W : ResidualSpace P}
    (F : List (compositeSpace 0 P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) :
    IsFormalImage (W.masterOperator (freeTheory P ι)) F
      (HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian F) := by
  have h := isFormalImage_add (isFormalImage_coordinateLaplacian F)
    (boundaryOperator_free W ▸ isFormalImage_zero.2 rfl :
      IsFormalImage (W.boundaryOperator (freeTheory P ι)) F 0)
  rwa [add_zero] at h

end FreeTheory

section ClosedManifold

variable {ι : Type} [Fintype ι]

/-- **On a closed manifold equivalent states differ by an exact term** `ħ² Δ ξ`. -/
theorem areEquivalentStates_closed_iff {n : ℕ} {P : PolarisedManifold n} [IsEmpty P.N]
    {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W₀ W : ResidualSpace P}
    {φ φ' : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation} :
    AreEquivalentStates V W₀ W φ.1 φ'.1 ↔
      coordinateLaplacian φ.1 = 0 ∧ coordinateLaplacian φ'.1 = 0 ∧
        ∃ ξ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation, HasDegree (-1) ξ.1 ∧
          φ'.1 = φ.1 + HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian ξ.1 := by
  refine Supplements.areEquivalentStates_iff_exact.trans ⟨?_, ?_⟩
  · rintro ⟨ψ, ψ', ξ, h, h', h1, h2, h3, h4⟩
    exact ⟨h1, h2, ξ, h3, eq_add_of_sub_eq' h4⟩
  · rintro ⟨h1, h2, ξ, h3, h4⟩
    exact ⟨φ, φ', ξ, rfl, rfl, h1, h2, h3, sub_eq_of_eq_add' h4⟩

open _root_.BVBFV.EmptyModel EmptyModel

/-- **On the empty manifold equivalent states are equal.** -/
theorem areEquivalentStates_empty_iff
    {φ φ' : List (compositeSpace 0 (emptyPiece 0).N ι (emptySpace 0).Res (emptyPiece 0).aPart
      (emptySpace 0).deg).Point → LaurentSeries ℂ} :
    AreEquivalentStates (freeTheory (emptyPiece 0) ι) (emptySpace 0) (emptySpace 0) φ φ' ↔
      φ ∈ boundedOrderStates ι (emptySpace 0).Res (emptyPiece 0).aPart (emptySpace 0).deg
        (emptyPiece 0).boundaryOrientation ∧ φ = φ' := by
  have : IsEmpty (emptyPiece 0).N := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptySpace 0).Res := inferInstanceAs (IsEmpty Empty)
  have hΔ : ∀ F : List (compositeSpace 0 (emptyPiece 0).N ι (emptySpace 0).Res
      (emptyPiece 0).aPart (emptySpace 0).deg).Point → LaurentSeries ℂ,
      coordinateLaplacian F = 0 := fun F => by
    funext l
    simp [coordinateLaplacian]
  refine Supplements.areEquivalentStates_iff_exact.trans ⟨?_, ?_⟩
  · rintro ⟨ψ, ψ', ξ, rfl, rfl, -, -, -, h⟩
    rw [hΔ, smul_zero, sub_eq_zero] at h
    exact ⟨ψ.2, h.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨φ, h⟩, ⟨φ, h⟩, 0, rfl, rfl, hΔ _, hΔ _, fun _ _ => rfl, by
      rw [hΔ, smul_zero, sub_self]⟩

end ClosedManifold

section Interval

open IntervalWitness
open _root_.BVBFV.IntervalModel (interval)
open _root_.BVBFV.IntervalPropagator (leftEnd)

/-- **A change of data relates different states**: the value of a field at the left end of the
interval is equivalent to its multiple by a series in `ħ` exactly if the series starts with one. -/
theorem areEquivalentStates_endState (w : LaurentSeries ℂ) :
    AreEquivalentStates (freeTheory (interval leftEnd) Unit) noCoordinates noCoordinates
      endState.1 (w • endState.1) ↔ (∀ e < 0, w.coeff e = 0) ∧ w.coeff 0 = 1 := by
  have hΔ : ∀ F : List (compositeSpace 0 (interval leftEnd).N Unit noCoordinates.Res
      (interval leftEnd).aPart noCoordinates.deg).Point → LaurentSeries ℂ,
      coordinateLaplacian F = 0 := fun F => funext fun l => by simp [coordinateLaplacian]
  refine areEquivalentStates_free_iff.trans ⟨?_, fun ⟨hw, hw₀⟩ => ?_⟩
  · rintro ⟨τ, ψ, χ, hτ, h0, h1, h⟩
    have hψ := Supplements.leadingTerms_eq (ψ := ψ) (c := 1) (fun t ht => (hτ t ht).2.2.2.1)
      (fun t ht => by simpa [hΔ] using (h t ht).2.2)
      (fun l e he => h0 ▸ coeff_letterState_eq_zero () _ he.ne) (Set.right_mem_Icc.2 zero_le_one)
    have hv : ∀ e, ((ψ 1).1 [leftField]).coeff e = w.coeff e := fun e => by
      rw [h1, Pi.smul_apply, endState_leftField, smul_eq_mul, mul_one]
    have hl : listWeight [leftField] = 1 := rfl
    refine ⟨fun e he => (hv e).symm.trans (hψ.1 _ e (by omega)), (hv 0).symm.trans
      ((hψ.2 _ 0 (by omega)).trans ?_)⟩
    rw [h0, endState_leftField, HahnSeries.coeff_one, if_pos rfl]
  · have hx : ∀ e ≤ 0, (w - 1).coeff e = 0 := fun e he => by
      rcases he.lt_or_eq with he | rfl
      · rw [HahnSeries.coeff_sub, hw e he, HahnSeries.coeff_one, if_neg he.ne, sub_zero]
      · rw [HahnSeries.coeff_sub, hw₀, HahnSeries.coeff_one, if_pos rfl, sub_self]
    refine ⟨_, _, _, fun t _ => ?_, ?_, ?_, isStatePath_series true () hx (hΔ _)
      (letterCount_mul_letterState _ () leftPoint_mem)⟩
    · obtain ⟨h1, h2, h3⟩ := smul_countOperator (P := interval leftEnd) (deg := noCoordinates.deg)
        true () (z := -((w - 1) * (1 + HahnSeries.C (t : ℂ) * (w - 1))⁻¹)) (fun e he => by
          rw [HahnSeries.coeff_neg, (QuantisationTheory.BVBFV.coeff_rate hx t).2 e (by omega),
            neg_zero]) rfl
      exact ⟨h1, h2, fun _ _ _ _ _ _ => rfl, h3, fun F l e => by
        simpa using hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℂ)⟩
    · simp
    · simp

/-- **Exact terms may be added**: on the mixed interval with the coordinates of `t` and `dt` the
constant one is equivalent to `1 - ħ²`. -/
theorem areEquivalentStates_one (W₀ : ResidualSpace (interval leftEnd)) :
    AreEquivalentStates (freeTheory (interval leftEnd) Unit) W₀ residual one
      ((1 - HahnSeries.single (2 : ℤ) (1 : ℂ)) • one) := by
  have hc : ∀ z : LaurentSeries ℂ, IsFormalImage
      (residual.masterOperator (freeTheory (interval leftEnd) Unit)) (z • one :
        List (compositeSpace 0 (interval leftEnd).N Unit residual.Res (interval leftEnd).aPart
          residual.deg).Point → LaurentSeries ℂ) 0 := fun z => by
    have h := isFormalImage_master_free (z • one : List (compositeSpace 0 (interval leftEnd).N Unit
      residual.Res (interval leftEnd).aPart residual.deg).Point → LaurentSeries ℂ)
    have h0 : coordinateLaplacian (one : List (compositeSpace 0 (interval leftEnd).N Unit
        residual.Res (interval leftEnd).aPart residual.deg).Point → LaurentSeries ℂ) = 0 :=
      funext fun l => by simp [coordinateLaplacian, one]
    rwa [coordinateLaplacian_smul, h0, smul_zero, smul_zero] at h
  refine areEquivalentStates_exact (Ω := 0) (φ := constantOne)
    (φ' := (1 - HahnSeries.single 2 1 : LaurentSeries ℂ) • constantOne) (χ := pairState)
    (fun F => boundaryOperator_free W₀ ▸ isFormalImage_zero.2 rfl)
    (fun F => boundaryOperator_free residual ▸ isFormalImage_zero.2 rfl) (fun _ _ _ _ _ _ => rfl)
    ((congrArg (IsFormalImage _ · 0) (one_smul _ _)).mp (hc 1)) (hc _)
    (ResidualStates.hasDegree_pairing _ _ _ _ rfl rfl) ?_
  have h := isFormalImage_master_free pairState.1
  rw [coordinateLaplacian_pairState] at h
  refine (congrArg (IsFormalImage _ pairState.1) (funext fun l => ?_)).mp h
  show HahnSeries.single (2 : ℤ) (1 : ℂ) * -one l =
    (1 - HahnSeries.single (2 : ℤ) (1 : ℂ)) * one l - one l
  ring

/-- **An unclosed functional has no equivalent state.** -/
theorem not_areEquivalentStates_pairState (W₀ : ResidualSpace (interval leftEnd))
    (φ' : List (compositeSpace 0 (interval leftEnd).N Unit residual.Res (interval leftEnd).aPart
      residual.deg).Point → LaurentSeries ℂ) :
    ¬ AreEquivalentStates (freeTheory (interval leftEnd) Unit) W₀ residual pairState.1 φ' := by
  intro h
  obtain ⟨τ, ψ, χ, -, h0, -, h⟩ := areEquivalentStates_free_iff.1 h
  have h1 := congrFun (h 0 (Set.left_mem_Icc.2 zero_le_one)).1 []
  simp only [h0, coordinateLaplacian_pairState] at h1
  simp [one] at h1

/-- **The Laplacian of the residual fields generates no change of data.** -/
theorem not_isGenerator_laplacian : ¬ IsGenerator (P := interval leftEnd) (deg := residual.deg)
    (QuantisationTheory.BVBFV.stateLaplacian Unit residual) := by
  intro h
  have h1 := vanishesOnFields_of_isGenerator h pairState ?_ [] (by simp)
  · have h3 := (congrFun coordinateLaplacian_pairState []).symm.trans h1
    simp [one] at h3
  · rintro (_ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩) hl <;> try rfl
    obtain ⟨c, hc⟩ := hl x List.mem_cons_self
    obtain ⟨c', hc'⟩ := hl y (by simp)
    obtain ⟨_, a⟩ := x
    obtain ⟨_, b⟩ := y
    obtain rfl := hc
    obtain rfl := hc'
    simp [pairState, ResidualStates.pairing, ResidualStates.coordinate]

/-- **A series of simple operators acts on one field at a time**: on the product of the values of a
field at the two ends of an interval it is the sum of the values with one of the two factors left
alone, less the one with both left alone. -/
theorem isSimpleSeries_endProduct {T : StateOperator mixed Unit (Empty.elim : Empty → ℕ)}
    (hT : IsSimpleSeries T) :
    (T endProduct).1 [leftField, rightField] =
      (T (endValueState leftPoint)).1 [leftField] + (T (endValueState rightPoint)).1 [rightField] -
        (T constantOne).1 [] := by
  obtain ⟨α, z, inA, J, L, hT⟩ := hT
  ext e
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, (hT _ _ e).2, (hT _ _ e).2, (hT _ _ e).2,
    (hT _ _ e).2, ← finsum_add_distrib (hT _ _ e).1 (hT _ _ e).1,
    ← finsum_sub_distrib (((hT _ _ e).1.union (hT _ _ e).1).subset (Function.support_add _ _))
      (hT _ _ e).1]
  refine finsum_congr fun a => ?_
  rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_sub, ← mul_add, ← mul_sub]
  exact congrArg (fun w => (z a * w).coeff e) (simpleOperator_endProduct (inA a) (J a) (L a))

/-- **Order counts fields and powers of `ħ`**: taking two fields away with one `ħ` keeps it. -/
theorem not_raisesOrder_two_fields : ¬ RaisesOrder (P := mixed)
    ((HahnSeries.single (1 : ℤ) (1 : ℂ) : LaurentSeries ℂ) •
      (insertionOperator mixed.boundaryOrientation leftField *
        insertionOperator mixed.boundaryOrientation rightField)) := by
  intro h
  have h0 : (endValueState leftPoint).1 [leftField] = 1 := endState_leftField
  have h1 := h 2 endProduct (fun l e he => ?_) [] 1 (by simp [listWeight])
  · have h2 : (HahnSeries.single (1 : ℤ) (1 : ℂ) *
      endProductValue [rightField, leftField]).coeff 1 = 0 := h1
    rw [HahnSeries.coeff_single_mul, endProductValue_pair, endValueState_left_rightField, h0,
      endValueState_rightField, zero_mul, zero_add, mul_one, mul_one, koszulSign] at h2
    rcases Int.units_eq_one_or
      (endSpace.degree rightField.1 * endSpace.degree leftField.1).negOnePow with h | h <;>
      simp [h] at h2
  · by_cases hl : l.length = 2
    · obtain ⟨⟨i | i, α⟩, ⟨j | j, β⟩, rfl⟩ := List.length_eq_two.1 hl
      · exact i.2.2.elim
      · exact i.2.2.elim
      · exact j.2.2.elim
      · refine coeff_endProductValue ?_
        have hi := List.length_pos_iff.2 i.2.1.2
        have hj := List.length_pos_iff.2 j.2.1.2
        simp [listWeight] at he
        omega
    · exact congrArg (HahnSeries.coeff · e) (endProductValue_of_length hl)

end Interval

section Explicit

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

/-- The number of fields of the letter `i` in a list of variables. -/
def fieldCount (inA : Bool) (i : ι) (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) : ℕ :=
  l.countP fun x => ∃ q, x.1 = Sum.inr (inA, ⟨[i], List.cons_ne_nil _ _⟩, q)

/-- There is one operator that counts the fields of a letter. -/
theorem eq_countOperator {inA : Bool} {i : ι} {E : StateOperator P ι deg}
    (hE : ∀ F l, (E F).1 l = fieldCount inA i l * F.1 l) :
    E = countOperator P.boundaryOrientation inA i :=
  LinearMap.ext fun F => Subtype.ext (funext fun l => (hE F l).trans
    (congrArg (fun m : ℕ => (m : LaurentSeries ℂ) * F.1 l) (letterCount_eq_countP inA i l).symm))

/-- **Counting the fields of a letter generates changes of data**, and so does putting in a field
`f`.  They rescale the field. -/
theorem isConjugation_of_count {inA : Bool} {i : ι}
    {f : SideForm n P.N (bif inA then P.aPart else P.aPartᶜ)} {D E : StateOperator P ι deg}
    (hD : ∀ F l, (D F).1 l =
      F.1 (⟨Sum.inr (inA, ⟨[i], List.cons_ne_nil _ _⟩, f.1), f.2⟩ :: l))
    (hE : ∀ F l, (E F).1 l = fieldCount inA i l * F.1 l) :
    IsGenerator D ∧ IsGenerator E ∧ IsConjugation
      (fun t : ℝ =>
        (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ)) : LaurentSeries ℂ) • D)
      fun t : ℝ =>
        (HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹ : LaurentSeries ℂ) • E := by
  obtain rfl := eq_countOperator hE
  exact ⟨isGenerator_derivative inA ⟨[i], List.cons_ne_nil _ _⟩ f hD, isGenerator_count inA i,
    isConjugation_scaling inA i f hD⟩

open IntervalWitness
open _root_.BVBFV.IntervalModel (interval)
open _root_.BVBFV.IntervalPropagator (leftEnd)

theorem leftEnd_eq : leftEnd = {(Sum.inl 0 : IntervalModel.Ends)} :=
  Set.Subset.antisymm (Set.range_subset_iff.2 fun x => congrArg Sum.inl (Subsingleton.elim x 0))
    (Set.singleton_subset_iff.2 ⟨0, rfl⟩)

/-- **Example:** on the unit interval with the `A`-representation at the left end the value of a
field at this end is a state of the theory without interaction.  It is equivalent to its multiple by
a series in `ħ` exactly if the series starts with one. -/
theorem exists_endState : ∃ (P : PolarisedManifold 0) (l r : P.N) (V : BFLikeTheory 0 P.M
    (1 : Unit → ℤ)) (W : ResidualSpace P) (φ : List (W.fields Unit).Point → LaurentSeries ℂ),
    (∃ e : P.M ≃ₜ unitInterval, e (P.incl l) = 0 ∧ e (P.incl r) = 1) ∧ P.aPart = {l} ∧
      IsEmpty V.Monomial ∧ IsEmpty W.Res ∧
      (∀ α : sideForms 0 P.N P.aPart 0, φ [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩] =
        HahnSeries.C (α.1 l ![] : ℂ)) ∧
      ∀ w : LaurentSeries ℂ, AreEquivalentStates V W W φ (w • φ) ↔
        (∀ e < 0, w.coeff e = 0) ∧ w.coeff 0 = 1 := by
  refine ⟨interval leftEnd, (Sum.inl 0 : IntervalModel.Ends), (Sum.inr 0 : IntervalModel.Ends),
    freeTheory _ _, noCoordinates, endState.1, ⟨Homeomorph.refl unitInterval, rfl, rfl⟩, leftEnd_eq,
    inferInstanceAs (IsEmpty Empty), inferInstance, fun α => ?_,
    areEquivalentStates_endState⟩
  refine (if_pos rfl).trans (congrArg (HahnSeries.single 0) ((one_mul _).trans ?_))
  exact congrArg (fun v => ((α.1 (Sum.inl 0 : IntervalModel.Ends) v : ℝ) : ℂ))
    (Subsingleton.elim _ _)

/-- **Example:** with the residual fields `t` and `dt` on this interval the constant one is
equivalent to `1 - ħ²`, and some state has no equivalent one. -/
theorem exists_exact : ∃ (P : PolarisedManifold 0) (l r : P.N) (V : BFLikeTheory 0 P.M
    (1 : Unit → ℤ)) (W : ResidualSpace P), (∃ e : P.M ≃ₜ unitInterval, e (P.incl l) = 0 ∧
      e (P.incl r) = 1) ∧ P.aPart = {l} ∧ IsEmpty V.Monomial ∧
      ∀ W₀, AreEquivalentStates V W₀ W one ((1 - HahnSeries.single (2 : ℤ) (1 : ℂ)) • one) ∧
        ∃ φ : boundedOrderStates Unit W.Res P.aPart W.deg P.boundaryOrientation,
          ∀ φ', ¬ AreEquivalentStates V W₀ W φ.1 φ' :=
  ⟨interval leftEnd, (Sum.inl 0 : IntervalModel.Ends), (Sum.inr 0 : IntervalModel.Ends),
    freeTheory _ _, residual, ⟨Homeomorph.refl unitInterval, rfl, rfl⟩, leftEnd_eq,
    inferInstanceAs (IsEmpty Empty), fun W₀ => ⟨areEquivalentStates_one W₀, pairState,
      not_areEquivalentStates_pairState W₀⟩⟩

end Explicit

section Constants

/-- The series one plus `ħ`. -/
def onePlusHbar : LaurentSeries ℂ :=
  1 + HahnSeries.single 1 1

/-- The framing factors allow series that start with a sign: `1 + ħ` is one, and neither `2` nor
`ħ⁻¹ + 1`; the signs are only `1` and `-1`. -/
theorem framingConstants_values :
    onePlusHbar ∈ framingConstants ∧ onePlusHbar ∉ signConstants ∧ -1 ∈ framingConstants ∧
      (HahnSeries.single 0 2 : LaurentSeries ℂ) ∉ framingConstants ∧
      1 + HahnSeries.single (-1) (1 : ℂ) ∉ framingConstants := by
  refine ⟨⟨fun e he => ?_, Or.inl ?_⟩, ?_, ⟨fun e he => ?_, Or.inr ?_⟩, ?_, ?_⟩
  · simp [onePlusHbar, he.ne, (show e ≠ 1 by omega)]
  · simp [onePlusHbar]
  · rintro (h | h) <;>
      · have h' := congrArg (fun F : LaurentSeries ℂ => F.coeff 1) h
        simp [onePlusHbar] at h'
  · simp [he.ne]
  · simp
  · rintro ⟨-, h | h⟩ <;> norm_num at h
  · rintro ⟨h, -⟩
    have := h (-1) (by norm_num)
    simp at this

/-- **The framing constants are a group**, which contains the signs. -/
theorem framingConstants_group :
    (∀ z ∈ framingConstants, ∀ w ∈ framingConstants, z * w ∈ framingConstants ∧
      z⁻¹ ∈ framingConstants) ∧ signConstants ⊆ framingConstants :=
  ⟨fun _ hz _ hw => ⟨QuantisationTheory.BVBFV.mul_mem_framingConstants hz hw,
      QuantisationTheory.BVBFV.inv_mem_framingConstants hz⟩, fun z hz => by
    rcases hz with rfl | rfl
    exacts [QuantisationTheory.BVBFV.one_mem_framingConstants, framingConstants_values.2.2.1]⟩

open PowerSeries in
/-- **The framing factors are the exponentials of series in `ħ` without constant term, up to
sign.** -/
theorem mem_framingConstants_iff {z : LaurentSeries ℂ} : z ∈ framingConstants ↔
    ∃ s ∈ signConstants, ∃ f : PowerSeries ℂ, constantCoeff f = 0 ∧
      z = s * ((exp ℂ).subst f : PowerSeries ℂ) := by
  constructor
  · rintro ⟨hz, h0⟩
    have key : ∀ w : LaurentSeries ℂ, (∀ e < 0, w.coeff e = 0) → w.coeff 0 = 1 →
        ∃ f : PowerSeries ℂ, constantCoeff f = 0 ∧ w = ((exp ℂ).subst f : PowerSeries ℂ) := by
      intro w hw hw0
      have h1 : constantCoeff (mk fun m => w.coeff m) = 1 := by simpa using hw0
      refine ⟨_, constantCoeff_logOf h1, ?_⟩
      rw [exp_subst_logOf h1]
      ext e
      rw [coeff_coe]
      split_ifs with he
      · exact hw e he
      · rw [coeff_mk, Int.natAbs_of_nonneg (not_lt.1 he)]
    rcases h0 with h0 | h0
    · obtain ⟨f, hf, h⟩ := key z hz h0
      exact ⟨1, Or.inl rfl, f, hf, h.trans (one_mul _).symm⟩
    · obtain ⟨f, hf, h⟩ := key (-z) (fun e he => by simp [hz e he]) (by simp [h0])
      exact ⟨-1, Or.inr rfl, f, hf, by rw [← h, neg_one_mul, neg_neg]⟩
  · rintro ⟨s, hs, f, hf, rfl⟩
    have h0 := constantCoeff_exp_subst hf
    have h1 : ∀ e < 0, (((exp ℂ).subst f : PowerSeries ℂ) : LaurentSeries ℂ).coeff e = 0 :=
      fun e he => (coeff_coe _ _).trans (if_pos he)
    have h2 : (((exp ℂ).subst f : PowerSeries ℂ) : LaurentSeries ℂ).coeff 0 = 1 := by
      rw [coeff_coe]
      simpa using h0
    rcases hs with rfl | rfl
    · rw [one_mul]
      exact ⟨h1, Or.inl h2⟩
    · rw [neg_one_mul]
      exact ⟨fun e he => by simp [h1 e he], Or.inr (by simp [h2])⟩

end Constants

end FieldTheoryResults.BVBFV.ConjugationSanity

end

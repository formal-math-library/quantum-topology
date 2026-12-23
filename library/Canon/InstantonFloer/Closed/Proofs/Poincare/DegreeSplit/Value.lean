/-
The spectral flow of a flat connection from the segments of its chain, modulo eight up to a term
that does not depend on the connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Poincare.DegreeSplit.Chain
import Canon.Lemmas.Gauge.SeifertFlow.Value

/-!
# The value modulo eight

Twice the flow of an `SU(2)` connection `A` is twice the flow of the fundamental representation
plus the defect of `A`, and the first summand is divisible by sixteen. Along the chain of a class
with fibre parity one all costs are exact, so twice the flow is known modulo sixteen up to the
flow between the zero form and the scalar form at the start, which is the same for all classes of
that parity.

## Main results

* `InstantonFloer.Closed.Poincare.two_mul_flow_modEq`: the identity for a chain.
* `InstantonFloer.Closed.Poincare.eventually_two_mul_flow_modEq`: twice the flow modulo sixteen.
-/

open Set Metric Filter Manifold3.SeifertBlocks Gauge Gauge.SeifertFlow
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M} {S S' S'' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [NormedAddCommGroup S'']
  [InnerProductSpace ℝ S'']
  (R : RegularRealisation MatrixValues g o S)

omit [FiniteDimensional ℝ E] in
/-- The zero form is quaternionic and scalar. -/
theorem isQuaternionicForm_zero_and_isScalarForm_zero :
    IsQuaternionicForm ((0 : skewHermitianForms I M).1) ∧
      IsScalarForm ((0 : skewHermitianForms I M).1) :=
  ⟨fun x v => by ext i j; fin_cases i <;> fin_cases j <;> simp [quaternionConj],
    fun x v => ⟨0, by simp⟩⟩

/-- Without left factor, the segment from a quaternionic `a` plus a scalar to `a` is, reversed,
the short segment of `a` in that direction. -/
theorem flow_zero_add_scalar {a s : skewHermitianForms I M} (ha : IsQuaternionicForm a.1)
    (hs : IsScalarForm s.1) :
    R.family.flow (matrixPair I M (0, a + s)) (matrixPair I M (0, a)) =
      -R.family.flow (matrixPair I M (a, 0)) (matrixPair I M (a, s)) := by
  have h : matrixPair I M (a + s, 0) = matrixPair I M (a, -s) := Subtype.ext <| by
    funext x
    ext1 v
    refine ContinuousLinearMap.ext fun w => valueMatrix.injective ?_
    change valueMatrix (matrixPairForm _ _ x v w) = valueMatrix (matrixPairForm _ _ x v w)
    rw [valueMatrix_matrixPairForm, valueMatrix_matrixPairForm]
    change (a.1 x v + s.1 x v) * valueMatrix w - valueMatrix w * 0 =
      a.1 x v * valueMatrix w - valueMatrix w * (-(s.1 x v))
    rw [add_mul, mul_zero, sub_zero, mul_neg, sub_neg_eq_add, hs.commute]
  rw [← flow_matrixPair_swap, h, ← R.family.flow_symm (matrixPair I M (a, 0))
    (matrixPair I M (a, s)), ← flow_matrixPair_neg_right R ha ha hs
      (isQuaternionicForm_zero_and_isScalarForm_zero.2), neg_zero]

/-- **The identity of a chain.** Twice the flow of a connection, with the scalar start, is modulo
sixteen the change of the defect along the chain, the end and the two short segments. -/
theorem two_mul_flow_modEq (R' : RegularRealisation ℍ[ℝ] g o S')
    (R₁ : RegularRealisation ℝ g o S'')
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o) 0 1 n)
    {a s s' : skewHermitianForms I M} (ha : a = connectionMatrixForm A)
    (hs' : IsScalarForm s'.1) :
    2 * n + R.family.flow (matrixPair I M (0, 0)) (matrixPair I M (0, s)) ≡
      R.family.flow (matrixPair I M (a, a + s')) (matrixPair I M (a, a)) +
        (matrixDefect R a (a + s') - matrixDefect R a s) +
        R.family.flow (matrixPair I M (a, 0)) (matrixPair I M (a, s)) +
        R.family.flow (matrixPair I M (a, 0)) (matrixPair I M (a, s')) [ZMOD 16] := by
  have hq : IsQuaternionicForm a.1 := ha ▸ isQuaternionicForm_connectionMatrixForm A
  have e0 := flow_matrixPair_connection R R' R₁ A h
  rw [← ha] at e0
  have e1 := matrixDefect_sub R a 0 s
  have e2 := matrixDefect_sub R a (a + s') a
  have e3 := flow_zero_add_scalar R hq hs'
  have e4 : matrixDefect R a 0 = R.family.flow (matrixPair I M (0, 0)) (matrixPair I M (0, a)) := by
    rw [matrixDefect, ← flow_matrixPair_swap]
  have e5 := R.family.flow_add_flow (matrixPair I M (0, 0)) (matrixPair I M (0, a))
    (matrixPair I M (a, a))
  have e6 : matrixDefect R a a = R.family.flow (matrixPair I M (0, a)) (matrixPair I M (a, a)) :=
    rfl
  obtain ⟨k, hk⟩ := eight_dvd_flow_of_isQuaternionicForm R
    isQuaternionicForm_zero_and_isScalarForm_zero.1 hq
  rw [Int.modEq_iff_dvd]
  exact ⟨-k, by linarith⟩

end Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b}
  {X : Type*} {S S' S'' : X → Type*} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℝ (S x)] [∀ x, NormedAddCommGroup (S' x)]
  [∀ x, InnerProductSpace ℝ (S' x)] [∀ x, NormedAddCommGroup (S'' x)]
  [∀ x, InnerProductSpace ℝ (S'' x)]
  {g : X → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {R : ∀ x, RegularRealisation MatrixValues (g x) o (S x)} {l : Filter X}
  {A : skewHermitianForms (𝓡 3) M} {u : Fin 3 → ℕ}

set_option maxHeartbeats 400000 in -- the realisations at each parameter unify slowly
/-- **Twice the flow modulo sixteen.** For a class with fibre parity one, twice the flow plus that
from zero to the scalar form `s` at the start of the chain is congruent to the sign term and twice
the exact costs at the fibres. The form `s` does not depend on the class. -/
theorem eventually_two_mul_flow_modEq (hF : SegmentFlows B l R A u 1) (hβ : ∀ i, 1 ≤ β i)
    {C : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (R' : ∀ x, RegularRealisation ℍ[ℝ] (g x) o (S' x))
    (R₁ : ∀ x, RegularRealisation ℝ (g x) o (S'' x)) (hC : A = connectionMatrixForm C)
    {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsPantsFrame α β a b (lineInt α fun i => ((u i : ℤ) + 1, -(u i : ℤ))) G)
    (hD : IsFibreConstant α β (lineInt α fun i => ((u i : ℤ) + 1, -(u i : ℤ)))
      (fun _ => (1 : ℝ) / 2) D)
    (hA : HasReading B G D A.1) {s : skewHermitianForms (𝓡 3) M}
    (hs : HasReading B (fun _ => 1) (lineForm α β 0 fun _ => 1 / 4) s.1) :
    ∀ᶠ x in l, ∀ n : ℤ, SpectralFlow.IsSpectralFlow
      (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • C) (g x) o) 0 1 n →
      2 * n + (R x).family.flow (matrixPair (𝓡 3) M (0, 0)) (matrixPair (𝓡 3) M (0, s)) ≡
        (if 0 < ∑ i, -(α i : ℚ) / β i then 2 else 0) +
          2 * ∑ i, slideCost (β i) (-α i) (u i) 1 [ZMOD 16] := by
  set c : ℝ := (2 * ((1 : ℕ) : ℝ) - 1) / 4 with hc
  have hc4 : c = 1 / 4 := by rw [hc]; norm_num
  have hex : ∀ k : Fin 3 → ℤ × ℤ, ∃ f : skewHermitianForms (𝓡 3) M,
      HasFrame α β a b k → IsConfiguration B k (fun _ => c) f := fun k => by
    by_cases hk : HasFrame α β a b k
    · obtain ⟨f, hf⟩ := hk.exists_isConfiguration (B := B) hβ fun _ => c
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose cfg hcfg using hex
  have hchain := eventually_chain_sub_eq β (fun i => -α i) u 1 l (HasFrame α β a b)
    hasFrame_zero (hasFrame_update_swap_iff hβ) hasFrame_add_one_iff
    (fun k x => matrixDefect (R x) A (cfg k))
    (fun k i₀ => hF.eventually_swap hβ hcfg k i₀)
    (fun k => hF.eventually_slide hβ hcfg k)
  obtain ⟨s₀, -, hsr₀, hsc⟩ := exists_scalarForm (B := B) hβ c
  obtain rfl : s₀ = s := by
    refine Subtype.ext <| HasReading.unique hβ hsr₀ (g := fun _ => 1) ?_ s₀.2.1 s.2.1
    rw [hc4]
    exact hs
  obtain ⟨s', hs', hsr', -⟩ := exists_scalarForm (B := B) hβ (-1 / 4)
  have hend : ∀ᶠ x in l, matrixDefect (R x) A (A + s') =
      matrixDefect (R x) A (cfg fun i => ((u i : ℤ) + 1, -(u i : ℤ))) := by
    refine hF.eventually_matrixDefect_eq hβ (hcfg _ ⟨G, hG⟩) hG ?_ (hA.add_scalar hG hsr')
    have h := hD.add_scalar (-1 / 4)
    convert h using 1
    funext j
    simp only [Pi.add_apply]
    norm_num
  have hstart : ∀ x, matrixDefect (R x) A s₀ = matrixDefect (R x) A (cfg 0) := fun x =>
    (hcfg 0 hasFrame_zero).matrixDefect_eq hβ hsc x
  filter_upwards [hchain, hend, hF.ending s' hsr', hF.short rfl c (by rw [hc4]; norm_num) s₀ hsr₀,
    hF.short rfl (-1 / 4) (by norm_num) s' hsr'] with x hx hxend hxe h1 h2 n hn
  refine (two_mul_flow_modEq (R x) (R' x) (R₁ x) C hn hC hs').trans ?_
  have hx0 := hstart x
  push_cast at hx
  exact Int.modEq_iff_dvd.2 ⟨0, by linarith⟩

end InstantonFloer.Closed.Poincare

end

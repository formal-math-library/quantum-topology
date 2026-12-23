/-
The linearisation at a field with a function part, as moved by the temporal gauge.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldMap

/-!
# The brackets with the time component

The field of a moving equation depends on the function part of a pair only through brackets.  So
its derivative at a field is that at the form part and the brackets of the varied forms with the
function part.  With one more bilinear term on the order, the brackets of the functions, they make
the bracket of the whole variation with the time component, which the linearised equation gains
when it is moved to the temporal gauge.

* `FarTopology.InstantonClosed.functionSlot`: the function part in the place of a form.
* `FarTopology.InstantonClosed.movingTerm_eq_formPart_add`: the dependence on the function part.
* `FarTopology.InstantonClosed.fderiv_movingTerm_eq`: the derivative away from the forms.
* `FarTopology.InstantonClosed.fderiv_movingTerm_add_eq`: the same with the brackets of functions.
* `FarTopology.InstantonClosed.exists_bracketLift`: the term and the formula.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- The first of four imaginary quaternions in the place of the second. -/
def functionSlot : imaginaryValues →L[ℝ] imaginaryValues :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ⟨WithLp.toLp 2 (Fin.cons 0 fun a : Fin 3 => if a = 0 then y.1 0 else 0),
        fun k => Fin.cases (by simp) (fun a => by by_cases h : a = 0 <;> simp [h, y.2 0]) k⟩
      map_add' := fun y z => Subtype.ext <| PiLp.ext <| Fin.cases (by simp) fun a => by
        by_cases h : a = 0 <;> simp [h]
      map_smul' := fun c y => Subtype.ext <| PiLp.ext <| Fin.cases (by simp) fun a => by
        by_cases h : a = 0 <;> simp [h] }

/-- The value of the moved slot. -/
@[simp]
theorem coe_functionSlot (y : imaginaryValues) :
    (functionSlot y : PairValue) =
      WithLp.toLp 2 (Fin.cons 0 fun a : Fin 3 => if a = 0 then y.1 0 else 0) := rfl

/-- Lifts of brackets, of a map and of a path of maps lift their composite. -/
theorem exists_postcomp_bilin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Type*} [AddCommGroup S] [Module ℝ S] (E : S →ₗ[ℝ] X) {q : S →ₗ[ℝ] S →ₗ[ℝ] S}
    {σ : S →ₗ[ℝ] S} {B : X →L[ℝ] X →L[ℝ] X} (hB : ∀ u v, B (E u) (E v) = E (q u v))
    {T : X →L[ℝ] X} (hT : ∀ u, T (E u) = E (σ u)) {ρ : ℝ → S →ₗ[ℝ] S}
    {P : ℝ → X →L[ℝ] X} (hP : Continuous P) (hPE : ∀ t u, P t (E u) = E (ρ t u))
    (hC : ∃ C, ∀ t, ‖P t‖ ≤ C) :
    ∃ (Z : ℝ → X →L[ℝ] X →L[ℝ] X) (C : ℝ), Continuous Z ∧ (∀ t, ‖Z t‖ ≤ C) ∧
      ∀ t u v, Z t (E u) (E v) = E (ρ t (q (σ u) (σ v))) := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨fun t => (ContinuousLinearMap.compL ℝ X X X (P t)).comp (B.bilinearComp T T),
    C * ‖B.bilinearComp T T‖,
    ((ContinuousLinearMap.compL ℝ X X X).continuous.comp hP).clm_comp continuous_const,
    fun t => ?_, fun t u v => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((norm_nonneg _).trans (hC t))
      (B.bilinearComp T T).opNorm_nonneg) fun x => ?_
    show ‖(P t).comp (B.bilinearComp T T x)‖ ≤ _
    rw [mul_assoc]
    exact ((P t).opNorm_comp_le _).trans (mul_le_mul (hC t) ((B.bilinearComp T T).le_opNorm x)
      (norm_nonneg _) ((norm_nonneg _).trans (hC t)))
  · show P t (B (T (E u)) (T (E v))) = _
    rw [hT, hT, hB, hPE]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (F : ℝ → OrientedFrame o)
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → Form M → Form M} (hG : ∀ t b, IsConnection b → IsConnection (G t b))

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The field beyond its value at the form part** is linear in the function part and bilinear in
the two parts. -/
theorem movingTerm_eq_formPart_add (t : ℝ) (w : PairFields e) :
    movingTerm e F hF hG t w = movingTerm e F hF hG t (formPart w) +
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (w - formPart w) +
        mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap (formPart w) (w - formPart w))) := by
  have hpp : formPart (formPart w) = formPart w :=
    toPair_injective <| by rw [toPair_formPart, toPair_formPart]
  have hI : toPair (mulField _
      (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) (formPart w)) =
      toPair (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) w) := by
    refine congrArg _ (FrameFields.ext' (funext fun x => Subtype.ext (PiLp.ext
      (Fin.cases ?_ fun a => ?_)))) <;>
      simp [intoGradient]
  simp only [movingTerm, hpp, hI]
  rw [map_sub (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t)),
    show w - (1 / 2 : ℝ) • formPart w = formPart w - (1 / 2 : ℝ) • formPart w + (w - formPart w)
      by abel, map_add, map_add]
  abel

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The derivative away from the forms** of maps whose values are the field, along a field. -/
theorem fderiv_movingTerm_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : PairFields e →ₗ[ℝ] X) {t : ℝ} {Φ : X → X} (hΦd : Differentiable ℝ Φ)
    (hΦ : ∀ u, Φ (E u) = E (movingTerm e F hF hG t u)) (z v : PairFields e) :
    fderiv ℝ Φ (E z) (E v) = fderiv ℝ Φ (E (formPart z)) (E (formPart v)) +
      E (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (v - formPart v) +
        mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap (formPart z) (v - formPart v) +
            bracketMap (formPart v) (z - formPart z))) := by
  have hline : ∀ a b : PairFields e, HasDerivAt (fun s : ℝ => Φ (E a + s • E b))
      (fderiv ℝ Φ (E a) (E b)) 0 := fun a b => by
    refine (hΦd (E a)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (E b)).const_add (E a)
  refine (hline z v).unique ?_
  have hval : ∀ s : ℝ, Φ (E z + s • E v) = Φ (E (formPart z) + s • E (formPart v)) +
      (E (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) (z - formPart z) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap (formPart z) (z - formPart z))) +
        s • E (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t)
            (v - formPart v) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap (formPart z) (v - formPart v) +
              bracketMap (formPart v) (z - formPart z))) +
        (s * s) • E (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap (formPart v) (v - formPart v)))) := fun s => by
    rw [← map_smul E, ← map_add E, hΦ, movingTerm_eq_formPart_add, map_add E, ← hΦ,
      show formPart (z + s • v) = formPart z + s • formPart v by simp, map_add E, map_smul E,
      show z + s • v - (formPart z + s • formPart v) =
        (z - formPart z) + s • (v - formPart v) by module]
    congr 1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
    abel
  simp only [hval]
  refine ((hline _ _).add (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _ |>.add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const _))).congr_deriv ?_
  simp

variable [CompactSpace M] in
/-- The brackets of the forms with the other function part and those of the functions make the
brackets of the whole variation with the function part, read by the frame. -/
theorem mulField_bracketMap_eq_frameFields {t : ℝ} {w k q : PairFields (F t)}
    (hq : toPair q = (fun x => -⁅(toPair w).1 x, (toPair k).1 x⁆,
      fun a x => -⁅(toPair w).1 x, (toPair k).2 a x⁆)) :
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap (formPart (frameFields e (F t) k))
            (frameFields e (F t) w - formPart (frameFields e (F t) w)) +
          bracketMap (mulField (fun _ => functionSlot) contMDiff_const (frameFields e (F t) w))
            (mulField (fun _ => functionSlot) contMDiff_const (frameFields e (F t) k))) =
      frameFields e (F t) q := by
  refine FrameFields.ext' (funext fun x => Subtype.ext (PiLp.ext fun j => ?_))
  have hw : ∀ {f : OrientedFrame o} (z : PairFields f), (toPair z).1 x = (z x).1 0 ∧
      ∀ a : Fin 3, (toPair z).2 a x = (z x).1 a.succ := fun _ => ⟨rfl, fun _ => rfl⟩
  have h0 : (q x).1 0 = -⁅(w x).1 0, (k x).1 0⁆ := by
    rw [← (hw q).1, hq, ← (hw w).1, ← (hw k).1]
  have h1 : ∀ a : Fin 3, (q x).1 a.succ = -⁅(w x).1 0, (k x).1 a.succ⁆ := fun a => by
    rw [← (hw q).2 a, hq, ← (hw w).1, ← (hw k).2 a]
  have hr := (rootDensity_pos e (F t) x).ne'
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [inverseRoot, bracketValue, h0, Fin.sum_univ_three, smul_smul, Ring.lie_def]
  · simp [inverseRoot, bracketValue, h1, smul_smul, Ring.lie_def]
    fin_cases a <;> simp <;> module

variable [CompactSpace M] in
/-- With the brackets of the functions, the derivative at a field is that at its form part less
the brackets of the variation with the function part. -/
theorem fderiv_movingTerm_add_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : PairFields e →ₗ[ℝ] X) {t : ℝ} {Φ : X → X} (hΦd : Differentiable ℝ Φ)
    (hΦ : ∀ u, Φ (E u) = E (movingTerm e F hF hG t u)) {w k q : PairFields (F t)}
    (hq : toPair q = (fun x => -⁅(toPair w).1 x, (toPair k).1 x⁆,
      fun a x => -⁅(toPair w).1 x, (toPair k).2 a x⁆)) :
    fderiv ℝ Φ (E (frameFields e (F t) w)) (E (frameFields e (F t) k)) +
        E (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap (mulField (fun _ => functionSlot) contMDiff_const (frameFields e (F t) w))
            (mulField (fun _ => functionSlot) contMDiff_const (frameFields e (F t) k)))) =
      fderiv ℝ Φ (E (formPart (frameFields e (F t) w))) (E (frameFields e (F t) k)) +
        E (frameFields e (F t) q) := by
  have hpp : formPart (formPart (frameFields e (F t) w)) = formPart (frameFields e (F t) w) :=
    toPair_injective <| by rw [toPair_formPart, toPair_formPart]
  rw [fderiv_movingTerm_eq F hF hG _ hΦd hΦ, fderiv_movingTerm_eq F hF hG _ hΦd hΦ _
    (frameFields e (F t) k), hpp, sub_self, map_zero, add_zero,
    ← mulField_bracketMap_eq_frameFields F hF hq]
  simp only [map_add]
  abel

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

include hF in
/-- The lift of the brackets of the functions, with the form part. -/
theorem exists_functionBracket {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) :
    ∃ (Pf : Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (Z : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ),
      (∀ u : PairFields e,
        Pf ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formPart u)) ∧
      Continuous Z ∧ (∀ t, ‖Z t‖ ≤ C) ∧
      ∀ t (u v : PairFields e),
        Z t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
              (bracketMap (mulField (fun _ => functionSlot) contMDiff_const u)
                (mulField (fun _ => functionSlot) contMDiff_const v))) := by
  obtain ⟨P, hPc, hP, hC, -, -⟩ := exists_multiplier_lifts (e := e) (R := R) hn
    (isSmoothFamily_multipliers F hF).2.1
    (fun t ht => (frameMultipliers_congr F (hl t ht)).1)
    fun t ht => (frameMultipliers_congr F (hr t ht)).1
  have hσ := (isJetBounded_mulField (e := e) (fun _ => functionSlot) contMDiff_const).isScaleBounded
    isConnection_trivial hn
  obtain ⟨Z, C, hZc, hZb, hZ⟩ := exists_postcomp_bilin
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n)
    (fun u v => SolvableOperator.scaleMap₂_embed
      (isScaleBounded₂_bracketMap (e := e) isConnection_trivial hn) u v)
    (fun u => SolvableOperator.scaleMap_embed hσ u) hPc hP hC
  exact ⟨SolvableOperator.scaleMap
      (isJetBounded_formPart.isScaleBounded isConnection_trivial hn), Z, C,
    fun u => SolvableOperator.scaleMap_embed _ u, hZc, hZb, hZ⟩

include hF in
/-- **The bracket term.**  For a path of frames constant before `-R` and after `R` there are the
form part and a bounded continuous path of bilinear maps on the order which complete the
derivative of the field at a field to its derivative at the form part less the brackets of the
variation with the function part. -/
theorem exists_bracketLift {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) :
    ∃ (Pf : Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (Z : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ),
      (∀ u : PairFields e,
        Pf ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formPart u)) ∧
      Continuous Z ∧ (∀ t, ‖Z t‖ ≤ C) ∧
      ∀ t (Φ : Completion (PairFields e) → Completion (PairFields e)), Differentiable ℝ Φ →
        (∀ u, Φ ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (movingTerm e F hF hG t u)) →
        ∀ w k q : PairFields (F t),
          toPair q = (fun x => -⁅(toPair w).1 x, (toPair k).1 x⁆,
            fun a x => -⁅(toPair w).1 x, (toPair k).2 a x⁆) →
          fderiv ℝ Φ
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (F t) w))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (F t) k)) +
            Z t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (F t) w))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (F t) k)) =
          fderiv ℝ Φ
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (formPart (frameFields e (F t) w)))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (F t) k)) +
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (frameFields e (F t) q) := by
  obtain ⟨Pf, Z, C, hPf, hZc, hZb, hZ⟩ := exists_functionBracket (e := e) F hF hn hl hr
  refine ⟨Pf, Z, C, hPf, hZc, hZb, fun t Φ hΦd hΦ w k q hq => ?_⟩
  rw [hZ]
  exact fderiv_movingTerm_add_eq F hF hG _ hΦd hΦ hq

end FarTopology.InstantonClosed

end

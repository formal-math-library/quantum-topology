/-
Tests for the Chern-Simons functional on singular connections and its critical set.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints.Witnesses.TorusSetting
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.FurtherTheory.EmptyLink.ChernSimonsValue
import Canon.Lemmas.FurtherTheory.EmptyLink.CriticalClasses
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.GaugeAnalysis.ClosedVariation
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.InstantonFloer.KillingForm
import Canon.Lemmas.InstantonFloer.ConeMeridianFrame
import Canon.Lemmas.Manifold.ExpCubeFrame
import Canon.Lemmas.Manifold.TorusFourierWeak
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Tests for `InstantonFloer.chernSimons` and `InstantonFloer.criticalSet`

The example is the flat three-torus with the empty link, the trivial bundle and the trivial base
connection, or a constant one.

* `CS` vanishes at the base connection, does not depend on the choice of weak derivatives, is
  `16` times the change of the determinant on constant connections, has there the gradient `∗F`,
  and is `8 π` on a circularly polarised abelian connection.
* On a frame with a non-zero bracket the term of the bracket enters with its sign: there an exact
  abelian connection is flat, and a pairing of it with a second connection has the value stated.
* Near a component of the link, on a neighbourhood with cone angle `π`, connections with different
  holonomies round it lie in different spaces of connections, and the functional of a base
  connection with such holonomy has the value stated.
* Relative to a base connection with holonomy the covariant gauge action identifies opposite
  holonomies, and a class is invariant under constant gauge transformations.
* The trivial bundle on the torus with the empty link has a setting on the whole torus, where the
  two notions take these values; for the bundle with holonomy the Klein four-group every setting
  removes some curves.
* The orbifold frame changes by the half-turn under the deck transformation and does not depend
  on the sheet, the flat cone of angle `π / 2` is a cone metric and the Euclidean plane is not.
* The flat constant connections give critical classes, a non-commuting one lies in no class; the
  class of the trivial connection contains its transform by a large gauge transformation and its
  conjugates, and does not contain the flat connection with holonomy `-1`.
* On every closed framed three-manifold with the empty link a smooth connection is a critical point
  of `CS` exactly when it is flat, and a gauge transformation of degree `d` changes `CS` by
  `-16 π² d`.  So `CS` is `-16 π²` at a flat connection of the three-sphere.
* There gauge equivalence is an equivalence relation for every `k`, every flat connection lies in
  exactly one class, and the three-sphere has one class.
-/

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace InstantonFloer.CriticalPointsSanity

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory Manifold Manifold.FlatTorus

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

/-- The functional vanishes at the base connection. -/
theorem chernSimonsIntegral_self (B₀ : Fin 3 → M → ℍ[ℝ]) : chernSimonsIntegral he B₀ B₀ = 0 := by
  simp [chernSimonsIntegral, formPairing]

/-- The functional is computed by any weak derivatives of the connections on the segment. -/
theorem chernSimons_eq_of_weakDeriv [T2Space M] [SigmaCompactSpace M] (B₀ B : Fin 3 → M → ℍ[ℝ])
    (D : ℝ → Fin 3 → Fin 3 → M → ℍ[ℝ])
    (hD : ∀ t a b, IsWeakFrameDeriv he a ((B₀ + t • (B - B₀)) b) (D t a b)) :
    chernSimonsIntegral he B₀ B =
      ∫ t in (0 : ℝ)..1,
        formPairing e (starCurvature he (B₀ + t • (B - B₀)) (D t)) (B - B₀) := by
  refine intervalIntegral.integral_congr fun t _ => integral_congr_ae ?_
  have h : ∀ a b, weakDerivatives he (B₀ + t • (B - B₀)) a b =ᵐ[frameVolume e] D t a b :=
    fun a b => IsWeakFrameDeriv.ae_eq
      (by rw [weakDerivatives, dif_pos ⟨_, hD t a b⟩]; exact Exists.choose_spec _) (hD t a b)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (h a)] with x hx
  simp only [starCurvature, hx]

/-- The components of a connection of the affine space are imaginary and differ from those of
the base connection by square integrable functions. -/
theorem memLp_sub_of_mem {B₀ B : Fin 3 → M → ℍ[ℝ]} {k : ℕ}
    (h : B ∈ singularConnections he B₀ k) (i : Fin 3) :
    MemLp (B i - B₀ i) 2 (frameVolume e) := by
  cases k with
  | zero => exact h.2 fun _ => i
  | succ k => exact h.2.1 fun _ => i

/-- The identity is a gauge transformation. -/
theorem isSingularGaugeTransform_refl [T2Space M] [SigmaCompactSpace M]
    (B₀ B : Fin 3 → M → ℍ[ℝ]) (k : ℕ) : IsSingularGaugeTransform he B₀ k B B := by
  have h0 : ∀ a, IsWeakFrameDeriv he a (fun _ : M => (1 : ℍ[ℝ])) fun _ => 0 := fun a => by
    refine (isWeakFrameDeriv_frameDeriv he a (contMDiff_const (c := (1 : ℍ[ℝ])))).congr
      (ae_eq_refl _) (Filter.Eventually.of_forall fun x => ?_)
    simp only [frameDeriv, mfderiv_const]
    rfl
  refine ⟨fun _ => 1, 0, ae_of_all _ fun _ => norm_one, fun a J => ?_, ?_, fun a => ?_⟩
  · simpa [Ring.lie_def] using h0 a
  · suffices ∀ (l : ℕ) {j : ℕ},
        MemCovariantL2Sobolev he B₀ l (fun _ : Fin j → Fin 3 => (0 : M → ℍ[ℝ])) from this k
    intro l
    induction l with
    | zero => exact fun _ => MemLp.zero
    | succ l ih =>
      exact ⟨fun _ => MemLp.zero, fun _ => 0, fun a J w hw hc => by simp [Ring.lie_def], ih⟩
  · exact ae_of_all _ fun x => by simp [Ring.lie_def]

/-- The class of a flat connection of the affine space is a critical point, and contains it. -/
theorem exists_class_of_isFlat [T2Space M] [SigmaCompactSpace M] {B₀ B : Fin 3 → M → ℍ[ℝ]}
    {k : ℕ} (hB : B ∈ singularConnections he B₀ k) (hF : IsFlatSingularConnection he B) :
    ∃ β ∈ criticalClasses he B₀ k, B ∈ β :=
  ⟨_, mem_image_of_mem _ ⟨hB, hF⟩, ⟨hB, hF⟩, isSingularGaugeTransform_refl he B₀ B k⟩

end General

/-- Three-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The flat three-torus. -/
abbrev T3 := FlatTorus 3

instance : SecondCountableTopology T3 :=
  isOpenQuotientMap_proj.isQuotientMap.secondCountableTopology isOpenQuotientMap_proj.isOpenMap

/-- The coordinate frame of the torus. -/
abbrev torusHe : IsLocalFrameOn (𝓡 3) R3 ∞ (torusFrame (d := 3)) univ :=
  isLocalFrameOn_torusFrame

/-- A constant connection on the torus. -/
def constForm (b : Fin 3 → ℍ[ℝ]) : Fin 3 → T3 → ℍ[ℝ] := fun i _ => b i

/-- The quaternion `r i`. -/
def qi (r : ℝ) : ℍ[ℝ] := ⟨0, r, 0, 0⟩

/-- The quaternion `r j`. -/
def qj (r : ℝ) : ℍ[ℝ] := ⟨0, 0, r, 0⟩

/-- The quaternion `r k`. -/
def qk (r : ℝ) : ℍ[ℝ] := ⟨0, 0, 0, r⟩

theorem qi_components (r : ℝ) :
    (qi r).re = 0 ∧ (qi r).imI = r ∧ (qi r).imJ = 0 ∧ (qi r).imK = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem qj_components (r : ℝ) :
    (qj r).re = 0 ∧ (qj r).imI = 0 ∧ (qj r).imJ = r ∧ (qj r).imK = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem qk_components (r : ℝ) :
    (qk r).re = 0 ∧ (qk r).imI = 0 ∧ (qk r).imJ = 0 ∧ (qk r).imK = r := ⟨rfl, rfl, rfl, rfl⟩

/-- The determinant of the imaginary components of three quaternions. -/
def det3 (b : Fin 3 → ℍ[ℝ]) : ℝ :=
  (b 0).imI * ((b 1).imJ * (b 2).imK - (b 1).imK * (b 2).imJ) -
    (b 0).imJ * ((b 1).imI * (b 2).imK - (b 1).imK * (b 2).imI) +
    (b 0).imK * ((b 1).imI * (b 2).imJ - (b 1).imJ * (b 2).imI)

theorem weakDeriv_const (a : Fin 3) (q : ℍ[ℝ]) :
    IsWeakFrameDeriv torusHe a (fun _ : T3 => q) fun _ => 0 := by
  refine (isWeakFrameDeriv_frameDeriv _ a (contMDiff_const (c := q))).congr (ae_eq_refl _)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [frameDeriv, mfderiv_const]
  rfl

theorem starCurvature_const (b : Fin 3 → ℍ[ℝ]) (i : Fin 3) (x : T3) :
    starCurvature torusHe (constForm b) 0 i x = b (i + 1) * b (i + 2) - b (i + 2) * b (i + 1) := by
  simp [starCurvature, structureFunction_torusFrame, constForm, Ring.lie_def]

/-- The key computation: `16 det` is a primitive of the pairing with `∗F` along a line of
constant connections. -/
theorem hasDerivAt_det3 (b c : Fin 3 → ℍ[ℝ]) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 16 * det3 (b + s • c))
      (formPairing torusFrame (starCurvature torusHe (constForm (b + t • c)) 0) (constForm c))
      t := by
  have hl : ∀ u v : ℝ, HasDerivAt (fun s : ℝ => u + s * v) v t := fun u v => by
    simpa using ((hasDerivAt_id t).mul_const v).const_add u
  unfold formPairing
  simp only [starCurvature_const]
  simp only [constForm, det3, SingularInstanton.killingForm_quaternion, Pi.add_apply,
    Pi.smul_apply, integral_const, frameVolume_torusFrame_eq_haar, probReal_univ,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  have h := ((((hl (b 0).imI (c 0).imI).mul
      (((hl (b 1).imJ (c 1).imJ).mul (hl (b 2).imK (c 2).imK)).sub
        ((hl (b 1).imK (c 1).imK).mul (hl (b 2).imJ (c 2).imJ)))).sub
    ((hl (b 0).imJ (c 0).imJ).mul
      (((hl (b 1).imI (c 1).imI).mul (hl (b 2).imK (c 2).imK)).sub
        ((hl (b 1).imK (c 1).imK).mul (hl (b 2).imI (c 2).imI))))).add
    ((hl (b 0).imK (c 0).imK).mul
      (((hl (b 1).imI (c 1).imI).mul (hl (b 2).imJ (c 2).imJ)).sub
        ((hl (b 1).imJ (c 1).imJ).mul (hl (b 2).imI (c 2).imI))))).const_mul (16 : ℝ)
  refine h.congr_deriv ?_
  simp [Fin.sum_univ_three, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- On constant connections the functional is `16` times the change of the determinant: in
particular a change of base connection adds a constant. -/
theorem chernSimons_const (a b : Fin 3 → ℍ[ℝ]) :
    chernSimonsIntegral torusHe (constForm a) (constForm b) = 16 * det3 b - 16 * det3 a := by
  rw [chernSimons_eq_of_weakDeriv torusHe (constForm a) (constForm b) (fun _ => 0)
    fun t i j => weakDeriv_const i (a j + t • (b j - a j))]
  have h := fun t => hasDerivAt_det3 a (b - a) t
  have hc : Continuous fun t : ℝ => formPairing torusFrame
      (starCurvature torusHe (constForm (a + t • (b - a))) 0) (constForm (b - a)) := by
    simp only [formPairing, starCurvature_const]
    simp only [constForm, SingularInstanton.killingForm_quaternion, integral_const]
    simp only [Pi.add_apply, Pi.smul_apply, Fin.sum_univ_three, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_add, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_smul, smul_eq_mul]
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => h t) (hc.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at this
  exact this

/-- The functional of the trivial base connection has the value `16` at `(i, j, k)`. -/
theorem chernSimons_ijk :
    chernSimonsIntegral torusHe (constForm 0)
      (constForm ![qi 1, qj 1, qk 1]) = 16 := by
  rw [chernSimons_const]
  simp [det3, qi_components, qj_components, qk_components]

/-- The gradient of the functional at a constant connection is `∗F`, on constant directions. -/
theorem hasDerivAt_chernSimons_const (a b c : Fin 3 → ℍ[ℝ]) :
    HasDerivAt (fun s : ℝ => chernSimonsIntegral torusHe (constForm a) (constForm (b + s • c)))
      (formPairing torusFrame (starCurvature torusHe (constForm b) 0) (constForm c)) 0 := by
  simp only [chernSimons_const]
  simpa using (hasDerivAt_det3 b c 0).sub_const (16 * det3 a)

/-- The first coordinate frequency. -/
def freq : Fin 3 → ℤ := ![1, 0, 0]

/-- The connection `(0, sin (2 π x₀) i, cos (2 π x₀) i)`. -/
def polarised : Fin 3 → T3 → ℍ[ℝ] :=
  ![fun _ => 0, fun q => (torusPhase freq q).im • qi 1,
    fun q => (torusPhase freq q).re • qi 1]

/-- The derivatives of `polarised` along the coordinate fields. -/
def polarisedDeriv (a : Fin 3) : Fin 3 → T3 → ℍ[ℝ] :=
  ![fun _ => 0,
    fun q => (2 * Real.pi * freq a * (torusPhase freq q).re) • qi 1,
    fun q => (-(2 * Real.pi * freq a) * (torusPhase freq q).im) • qi 1]

theorem weakDeriv_smul_quat {f g : T3 → ℝ} {a : Fin 3} (q : ℍ[ℝ])
    (h : IsWeakFrameDeriv torusHe a f g) :
    IsWeakFrameDeriv torusHe a (fun x => f x • q) fun x => g x • q :=
  h.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight q)

theorem weakDeriv_polarised (a b : Fin 3) :
    IsWeakFrameDeriv torusHe a (polarised b) (polarisedDeriv a b) := by
  fin_cases b
  · exact weakDeriv_const a 0
  · exact weakDeriv_smul_quat _ <| (isWeakFrameDeriv_frameDeriv _ a
      ((contMDiff_im_torusPhase freq).of_le (by simp))).congr (ae_eq_refl _)
      (ae_of_all _ fun q => frameDeriv_im_torusPhase freq a q)
  · exact weakDeriv_smul_quat _ <| (isWeakFrameDeriv_frameDeriv _ a
      ((contMDiff_re_torusPhase freq).of_le (by simp))).congr (ae_eq_refl _)
      (ae_of_all _ fun q => frameDeriv_re_torusPhase freq a q)

/-- The quadratic term: the value on the polarised abelian connection is `8 π`. -/
theorem chernSimons_polarised :
    chernSimonsIntegral torusHe (constForm 0) polarised = 8 * Real.pi := by
  rw [chernSimons_eq_of_weakDeriv torusHe _ _ (fun t a b => t • polarisedDeriv a b) fun t a b => ?_]
  · have h : ∀ (t : ℝ) (q : T3), -∑ i, killingForm ℝ ℍ[ℝ]
        (starCurvature torusHe (constForm 0 + t • (polarised - constForm 0))
          (fun a b => t • polarisedDeriv a b) i q) ((polarised - constForm 0) i q) =
        16 * Real.pi * t := by
      intro t q
      have hn : (torusPhase freq q).re * (torusPhase freq q).re +
          (torusPhase freq q).im * (torusPhase freq q).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_torusPhase]
        norm_num
      have hc : constForm (0 : Fin 3 → ℍ[ℝ]) = 0 := rfl
      rw [hc, zero_add, sub_zero]
      simp [SingularInstanton.killingForm_quaternion, starCurvature, structureFunction_torusFrame,
        polarised, polarisedDeriv, qi_components, freq, Fin.sum_univ_three, Ring.lie_def,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      simp [freq] at hn
      linear_combination (16 * Real.pi * t) * hn
    simp only [formPairing, h, integral_const, frameVolume_torusFrame_eq_haar, probReal_univ,
      one_smul]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · have h0 : (constForm 0 + t • (polarised - constForm 0)) b = t • polarised b := by
      funext q
      simp [constForm]
    rw [h0]
    exact (weakDeriv_polarised a b).const_smul t

theorem mem_singularConnections_const (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (k : ℕ) :
    constForm b ∈ singularConnections torusHe (constForm 0) k := by
  refine ⟨fun i => ae_of_all _ fun _ => hb i, ?_⟩
  suffices h : ∀ (l : ℕ) {j : ℕ} (c : (Fin j → Fin 3) → ℍ[ℝ]),
      MemCovariantL2Sobolev torusHe (constForm 0) l fun J _ => c J by
    have := h k (j := 1) fun J => b (J 0)
    simpa [constForm, Pi.sub_def] using this
  have : IsFiniteMeasure (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    infer_instance
  intro l
  induction l with
  | zero => exact fun c J => memLp_const _
  | succ l ih =>
    intro j c
    refine ⟨fun J => memLp_const _, fun _ _ => 0, fun a J => ?_, ih fun _ => 0⟩
    simpa [constForm, Ring.lie_def, frameLeviCivitaCoeff, structureFunction_torusFrame] using
      weakDeriv_const a (c J)

/-- A constant connection is flat exactly when its components commute. -/
theorem isFlat_const_iff (b : Fin 3 → ℍ[ℝ]) :
    IsFlatSingularConnection torusHe (constForm b) ↔
      ∀ i : Fin 3, b (i + 1) * b (i + 2) = b (i + 2) * b (i + 1) := by
  have : NeZero (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    exact ⟨IsProbabilityMeasure.ne_zero _⟩
  constructor
  · rintro ⟨D, hD, hF⟩ i
    obtain ⟨x, hx, h⟩ := ((ae_all_iff.2 fun a => ae_all_iff.2 fun c =>
      (hD a c).ae_eq (weakDeriv_const a (b c))).and (hF i)).exists
    simpa [starCurvature, hx, structureFunction_torusFrame, constForm, Ring.lie_def, sub_eq_zero]
      using h
  · intro h
    refine ⟨0, fun a c => weakDeriv_const a (b c), fun i => ae_of_all _ fun x => ?_⟩
    rw [starCurvature_const, h i, sub_self]

/-- The flat connection `r i dx₀`. -/
def axial (r : ℝ) : Fin 3 → T3 → ℍ[ℝ] := constForm ![qi r, 0, 0]

theorem axial_mem (r : ℝ) (k : ℕ) :
    axial r ∈ singularConnections torusHe (constForm 0) k ∧
      IsFlatSingularConnection torusHe (axial r) :=
  ⟨mem_singularConnections_const _ (fun i => by fin_cases i <;> rfl) k,
    (isFlat_const_iff _).2 fun i => by fin_cases i <;> simp⟩

/-- The flat connections `r i dx₀` give points of the critical set. -/
theorem exists_axial_class (r : ℝ) (k : ℕ) :
    ∃ β ∈ criticalClasses torusHe (constForm 0) k, axial r ∈ β :=
  exists_class_of_isFlat torusHe (axial_mem r k).1 (axial_mem r k).2

/-- A connection with holonomy `-1` is a gauge transform of itself. -/
theorem isSingularGaugeTransform_axial_self (k : ℕ) :
    IsSingularGaugeTransform torusHe (constForm 0) k (axial Real.pi) (axial Real.pi) :=
  isSingularGaugeTransform_refl torusHe _ _ k

/-- A connection with non-commuting constant components lies in no critical class. -/
theorem noncommuting_notMem (k : ℕ) (β : Set (Fin 3 → T3 → ℍ[ℝ]))
    (hβ : β ∈ criticalClasses torusHe (constForm 0) k) :
    constForm ![qi 1, qj 1, 0] ∉ β := by
  obtain ⟨B, -, rfl⟩ := hβ
  rintro ⟨⟨-, hF⟩, -⟩
  have := congrArg QuaternionAlgebra.imK ((isFlat_const_iff _).1 hF 2)
  simp [Quaternion.imK_mul, qi_components, qj_components] at this
  norm_num at this

/-- The flat connection with holonomy `-1` around the first circle is no gauge transform of the
trivial connection. -/
theorem not_isSingularGaugeTransform_axial_pi (k : ℕ) :
    ¬ IsSingularGaugeTransform torusHe (constForm 0) k (constForm 0) (axial Real.pi) := by
  intro h0
  obtain ⟨g, G, hg, hd, hG, hB⟩ := h0
  have hd0 : IsWeakFrameDeriv torusHe 0 g (G 0) := by
    simpa [constForm, Ring.lie_def] using hd 0 Fin.elim0
  have hG0 : MemLp (G 0) 2 (frameVolume (torusFrame (d := 3))) := by
    cases k with
    | zero => exact hG fun _ => 0
    | succ k => exact hG.1 fun _ => 0
  have hGg : G 0 =ᵐ[frameVolume torusFrame] fun x => g x * qi Real.pi := by
    filter_upwards [hg, hB 0] with x hx hBx
    have hne : g x ≠ 0 := fun h => by simp [h] at hx
    simp [axial, constForm, Ring.lie_def] at hBx
    rw [hBx, mul_inv_cancel_left₀ hne]
  rw [frameVolume_torusFrame_eq_haar] at hg hG0 hGg
  have key : ∀ L : ℍ[ℝ] →L[ℝ] ℂ,
      (∀ q : ℍ[ℝ], L (q * qi Real.pi) = Real.pi * Complex.I * L q) →
      (fun x => L (g x)) =ᵐ[haar 3] 0 := by
    intro L hL
    have hLG : (fun x => L (G 0 x)) =ᵐ[haar 3] fun x => Real.pi * Complex.I * L (g x) := by
      filter_upwards [hGg] with x hx
      rw [hx, hL]
    have hm : MemLp (fun x => L (g x)) 2 (haar 3) := by
      refine (((L.comp_memLp' hG0).ae_eq hLG).const_mul (Real.pi * Complex.I)⁻¹).ae_eq
        (ae_of_all _ fun x => ?_)
      field_simp
    refine ae_eq_zero_of_integral_conj_torusPhase_mul_eq_zero hm fun n => ?_
    have hF := mFourierCoeff_of_isWeakFrameDeriv (hd0.clm_comp L) n
    rw [mFourierCoeff_eq_integral_haar, integral_congr_ae (g := fun q =>
      torusPhase (-n) q * (Real.pi * Complex.I * L (g q)))
      (by filter_upwards [hLG] with q hq; rw [hq]),
      ← mFourierCoeff_eq_integral_haar, mFourierCoeff_const_mul_haar] at hF
    have hc : ∀ c : ℂ, Real.pi * Complex.I * c = 2 * Real.pi * Complex.I * n 0 * c → c = 0 := by
      intro c hc
      have h2 : (Real.pi * Complex.I - 2 * Real.pi * Complex.I * n 0 : ℂ) ≠ 0 := by
        rw [show (Real.pi * Complex.I - 2 * Real.pi * Complex.I * n 0 : ℂ) =
          Real.pi * Complex.I * ((1 - 2 * n 0 : ℤ) : ℂ) by push_cast; ring]
        exact mul_ne_zero (by simp [Real.pi_ne_zero]) (Int.cast_ne_zero.2 (by omega))
      exact (mul_eq_zero.1 (by linear_combination hc :
        (Real.pi * Complex.I - 2 * Real.pi * Complex.I * n 0) * c = 0)).resolve_left h2
    have hc' := (mFourierCoeff_eq_integral_haar (fun x : T3 => L (g x)) n).symm.trans (hc _ hF)
    simpa [torusPhase_neg] using hc'
  let L1 : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.re, q.imI⟩
      map_add' := fun _ _ => by apply Complex.ext <;> simp
      map_smul' := fun _ _ => by apply Complex.ext <;> simp }
  let L2 : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.imK, q.imJ⟩
      map_add' := fun _ _ => by apply Complex.ext <;> simp
      map_smul' := fun _ _ => by apply Complex.ext <;> simp }
  have h1 := key L1 fun q => by
    apply Complex.ext <;> simp [L1, qi_components, Quaternion.re_mul, Quaternion.imI_mul] <;> ring
  have h2 := key L2 fun q => by
    apply Complex.ext <;> simp [L2, qi_components, Quaternion.imK_mul, Quaternion.imJ_mul] <;> ring
  obtain ⟨x, hx1, hx2, hx⟩ := (h1.and (h2.and hg)).exists
  have : g x = 0 := by
    ext
    · simpa [L1] using congrArg Complex.re hx1
    · simpa [L1] using congrArg Complex.im hx1
    · simpa [L2] using congrArg Complex.im hx2
    · simpa [L2] using congrArg Complex.re hx2
  simp [this] at hx

theorem constForm_zero_mem (k : ℕ) :
    constForm 0 ∈ singularConnections torusHe (constForm 0) k ∧
      IsFlatSingularConnection torusHe (constForm 0) :=
  ⟨mem_singularConnections_const 0 (fun _ => rfl) k, (isFlat_const_iff 0).2 fun _ => rfl⟩

/-- Gauge inequivalent flat connections give different points: some critical class contains the
trivial connection and not the one with holonomy `-1`. -/
theorem exists_class_separating (k : ℕ) :
    ∃ β ∈ criticalClasses torusHe (constForm 0) k, constForm 0 ∈ β ∧ axial Real.pi ∉ β :=
  ⟨_, mem_image_of_mem _ (constForm_zero_mem k),
    ⟨constForm_zero_mem k, isSingularGaugeTransform_refl torusHe _ _ k⟩,
    fun h => not_isSingularGaugeTransform_axial_pi k h.2⟩

/-- Gauge equivalent flat connections give one point: a constant gauge transformation carries a
connection to its conjugate, in one class. -/
theorem exists_class_conj (r : ℝ) (q : ℍ[ℝ]) (hq : ‖q‖ = 1) (k : ℕ)
    (h : (constForm fun i => q⁻¹ * ![qi r, 0, 0] i * q) ∈
      flatConnections torusHe (constForm 0) k) :
    ∃ β ∈ criticalClasses torusHe (constForm 0) k, axial r ∈ β ∧
      (constForm fun i => q⁻¹ * ![qi r, 0, 0] i * q) ∈ β := by
  refine ⟨_, mem_image_of_mem _ (axial_mem r k),
    ⟨axial_mem r k, isSingularGaugeTransform_refl torusHe _ _ k⟩, h,
    fun _ => q, 0, ae_of_all _ fun _ => hq, fun a J => ?_, ?_, fun a => ae_of_all _ fun x => ?_⟩
  · simpa [constForm, Ring.lie_def, Pi.zero_def] using weakDeriv_const a q
  · have := (mem_singularConnections_const 0 (fun _ => rfl) k).2
    simpa [constForm, Pi.zero_def] using this
  · simp [constForm, axial, Ring.lie_def]

/-- Constant fields have every Sobolev class for a constant base connection. -/
theorem memCovariant_const (a : Fin 3 → ℍ[ℝ]) : ∀ (l : ℕ) {j : ℕ} (c : (Fin j → Fin 3) → ℍ[ℝ]),
    MemCovariantL2Sobolev torusHe (constForm a) l fun J _ => c J := by
  have : IsFiniteMeasure (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    infer_instance
  intro l
  induction l with
  | zero => exact fun c J => memLp_const _
  | succ l ih =>
    intro j c
    refine ⟨fun J => memLp_const _, fun J _ => ⁅a (J 0), c (Fin.tail J)⁆, fun i J => ?_,
      ih fun J => ⁅a (J 0), c (Fin.tail J)⁆⟩
    simpa [constForm, frameLeviCivitaCoeff, structureFunction_torusFrame] using
      weakDeriv_const i (c J)

/-- The gauge action is covariant for the base connection: the constant `j` carries `r i dx₀`
to `-r i dx₀`. -/
theorem isSingularGaugeTransform_weyl (r : ℝ) (k : ℕ) :
    IsSingularGaugeTransform torusHe (axial r) k (axial r) (axial (-r)) := by
  refine ⟨fun _ => qj 1, fun i _ => ⁅![qi r, 0, 0] i, qj 1⁆, ae_of_all _ fun _ => ?_, fun a J => ?_,
    memCovariant_const ![qi r, 0, 0] k fun J : Fin 1 → Fin 3 => ⁅![qi r, 0, 0] (J 0), qj 1⁆,
    fun a => ae_of_all _ fun x => ?_⟩
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [qj_components]
  · simpa [axial, constForm] using weakDeriv_const a (qj 1)
  · have hne : qj 1 ≠ 0 := fun h => one_ne_zero (congrArg QuaternionAlgebra.imJ h)
    simp only [axial, constForm, sub_self, mul_zero, add_zero]
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hne]
    fin_cases a <;> ext <;> simp [qi_components, qj_components, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- Relative to the base connection `r i dx₀` the constant gauge transformation `j`, whose
covariant derivative is `[B₀, j]`, carries it to `-r i dx₀`: the two lie in one class. -/
theorem exists_class_weyl (r : ℝ) (k : ℕ) :
    ∃ β ∈ criticalClasses torusHe (axial r) k, axial r ∈ β ∧ axial (-r) ∈ β := by
  have hmem : ∀ s : ℝ, axial s ∈ flatConnections torusHe (axial r) k := by
    refine fun s => ⟨⟨(axial_mem s k).1.1, ?_⟩, (axial_mem s k).2⟩
    have := memCovariant_const ![qi r, 0, 0] k (j := 1)
      fun J => ![qi s, 0, 0] (J 0) - ![qi r, 0, 0] (J 0)
    simpa [axial, constForm, Pi.sub_def] using this
  exact ⟨_, mem_image_of_mem _ (hmem r),
    ⟨hmem r, isSingularGaugeTransform_refl torusHe _ _ k⟩, hmem (-r),
    isSingularGaugeTransform_weyl r k⟩

/-- A class is invariant under constant gauge transformations. -/
theorem class_mem_conj (k : ℕ) {β : Set (Fin 3 → T3 → ℍ[ℝ])}
    (hβ : β ∈ criticalClasses torusHe (constForm 0) k) {B : Fin 3 → T3 → ℍ[ℝ]} (hB : B ∈ β)
    (q : ℍ[ℝ]) (hq : ‖q‖ = 1)
    (h : (fun i x => q⁻¹ * B i x * q) ∈ flatConnections torusHe (constForm 0) k) :
    (fun i x => q⁻¹ * B i x * q) ∈ β := by
  obtain ⟨C, -, rfl⟩ := hβ
  obtain ⟨-, g, G, hg, hgG, hG, hact⟩ := hB
  let R : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip q
  have hR : ∀ (l : ℕ) {j : ℕ} (T : (Fin j → Fin 3) → T3 → ℍ[ℝ]),
      MemCovariantL2Sobolev torusHe (constForm 0) l T →
      MemCovariantL2Sobolev torusHe (constForm 0) l fun J x => T J x * q := by
    intro l
    induction l with
    | zero => exact fun T hT J => R.comp_memLp' (hT J)
    | succ l ih =>
      intro j T hT
      obtain ⟨h0, S, hS, hSl⟩ := hT
      refine ⟨fun J => R.comp_memLp' (h0 J), fun J x => S J x * q, fun a J => ?_, ih S hSl⟩
      simpa [R, constForm, Ring.lie_def, frameLeviCivitaCoeff, structureFunction_torusFrame]
        using (hS a J).clm_comp R
  refine ⟨h, fun x => g x * q, fun i x => G i x * q, ?_, fun a J => ?_, hR k _ hG, fun a => ?_⟩
  · filter_upwards [hg] with x hx
    rw [norm_mul, hx, hq, one_mul]
  · simpa [R, constForm, Ring.lie_def] using (hgG a J).clm_comp R
  · filter_upwards [hact a] with x hx
    simp [hx, constForm, Ring.lie_def, mul_inv_rev, mul_add, add_mul, mul_assoc]

/-- A combination of the real and imaginary part of the first character. -/
def wave (a b : ℍ[ℝ]) (q : T3) : ℍ[ℝ] :=
  (torusPhase freq q).re • a + (torusPhase freq q).im • b

theorem weakDeriv_wave (i : Fin 3) (a b : ℍ[ℝ]) :
    IsWeakFrameDeriv torusHe i (wave a b)
      (wave ((2 * Real.pi * freq i) • b) (-(2 * Real.pi * freq i) • a)) := by
  have h1 := weakDeriv_smul_quat a <| (isWeakFrameDeriv_frameDeriv _ i
    ((contMDiff_re_torusPhase freq).of_le (by simp))).congr (ae_eq_refl _)
    (ae_of_all _ fun q => frameDeriv_re_torusPhase freq i q)
  have h2 := weakDeriv_smul_quat b <| (isWeakFrameDeriv_frameDeriv _ i
    ((contMDiff_im_torusPhase freq).of_le (by simp))).congr (ae_eq_refl _)
    (ae_of_all _ fun q => frameDeriv_im_torusPhase freq i q)
  refine (h1.add h2).congr (ae_eq_refl _) (ae_of_all _ fun q => ?_)
  simp only [wave, smul_smul]
  rw [add_comm]
  congr 2 <;> ring

theorem memLp_wave (a b : ℍ[ℝ]) :
    MemLp (wave a b) 2 (frameVolume (torusFrame (d := 3))) := by
  rw [frameVolume_torusFrame_eq_haar]
  exact MemLp.of_bound ((((Complex.continuous_re.comp (continuous_torusPhase freq)).smul
      continuous_const).add ((Complex.continuous_im.comp (continuous_torusPhase freq)).smul
      continuous_const)).aestronglyMeasurable) (‖a‖ + ‖b‖)
    (ae_of_all _ fun q => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      · rw [norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        exact le_of_le_of_eq (by first
          | exact Complex.abs_re_le_norm _
          | exact Complex.abs_im_le_norm _) (norm_torusPhase freq q))

theorem mem_wave : ∀ (l : ℕ) {j : ℕ} (a b : (Fin j → Fin 3) → ℍ[ℝ]),
    MemCovariantL2Sobolev torusHe (constForm 0) l fun J => wave (a J) (b J)
  | 0, _, _, _ => fun _ => memLp_wave _ _
  | l + 1, _, a, b => ⟨fun _ => memLp_wave _ _, fun J => wave
      ((2 * Real.pi * freq (J 0)) • b (Fin.tail J))
      (-(2 * Real.pi * freq (J 0)) • a (Fin.tail J)), fun i J => by
      simpa [constForm, Ring.lie_def, frameLeviCivitaCoeff, structureFunction_torusFrame] using
        weakDeriv_wave i (a J) (b J), mem_wave l _ _⟩

/-- A large gauge transformation: the trivial connection and the flat connection with period
`2 π` lie in one class. -/
theorem exists_class_largeGauge (k : ℕ) :
    ∃ β ∈ criticalClasses torusHe (constForm 0) k,
      constForm 0 ∈ β ∧ axial (2 * Real.pi) ∈ β := by
  refine ⟨_, mem_image_of_mem _ (constForm_zero_mem k),
    ⟨constForm_zero_mem k, isSingularGaugeTransform_refl torusHe _ _ k⟩,
    axial_mem (2 * Real.pi) k, wave 1 (qi 1),
    fun i => wave ((2 * Real.pi * freq i) • qi 1) (-(2 * Real.pi * freq i) • (1 : ℍ[ℝ])),
    ae_of_all _ fun q => ?_, fun i J => ?_, mem_wave k _ _, fun i => ae_of_all _ fun q => ?_⟩
  · have hn : (torusPhase freq q).re * (torusPhase freq q).re +
        (torusPhase freq q).im * (torusPhase freq q).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_torusPhase]
      norm_num
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [wave, qi_components]
    linear_combination hn
  · simpa [constForm, Ring.lie_def] using weakDeriv_wave i 1 (qi 1)
  · have hn : (torusPhase freq q).re * (torusPhase freq q).re +
        (torusPhase freq q).im * (torusPhase freq q).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_torusPhase]
      norm_num
    have hne : wave 1 (qi 1) q ≠ 0 := fun h => by
      have h1 := congrArg QuaternionAlgebra.re h
      have h2 := congrArg QuaternionAlgebra.imI h
      simp [wave, qi_components] at h1 h2
      simp [h1, h2] at hn
    simp only [constForm, Pi.zero_apply, mul_zero, zero_mul, zero_add, Ring.lie_def, sub_self,
      sub_zero]
    rw [eq_inv_mul_iff_mul_eq₀ hne]
    fin_cases i <;>
      ext <;> simp [wave, axial, constForm, freq, qi_components, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The exponential frame on the cube, permuted cyclically: its only non-zero bracket is
`[e 2, e 0] = e 0`. -/
def cycFrame (i : Fin 3) (x : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  expCubeFrame (i + 1) x

theorem cycHe : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ cycFrame univ where
  linearIndependent {x} hx :=
    (isLocalFrameOn_expCubeFrame.linearIndependent hx).comp _ (Equiv.addRight 1).injective
  generating {x} hx := by
    have h : Set.range (fun i => cycFrame i x) = Set.range fun i => expCubeFrame i x :=
      (Equiv.addRight (1 : Fin 3)).surjective.range_comp fun i => expCubeFrame i x
    rw [h]
    exact isLocalFrameOn_expCubeFrame.generating hx
  contMDiffOn i := isLocalFrameOn_expCubeFrame.contMDiffOn (i + 1)

theorem structureFunction_cycFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    structureFunction cycHe i j k x =
      if k = 0 then (if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then -1 else 0) else 0 := by
  have hx : x ∈ (univ : Set (Fin 3 → ℝ)) := mem_univ x
  have h : VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (cycFrame i) (cycFrame j) x =
      (if i = 2 ∧ j = 0 then (1 : ℝ) else if i = 0 ∧ j = 2 then -1 else 0) • cycFrame 0 x := by
    show VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expCubeFrame (i + 1)) (expCubeFrame (j + 1)) x =
      _ • expCubeFrame (0 + 1) x
    fin_cases i <;> fin_cases j <;>
      simp [mlieBracket_expCubeFrame_zero_one, mlieBracket_expCubeFrame_zero_two,
        mlieBracket_expCubeFrame_one_two] <;>
      rw [VectorField.mlieBracket_swap_apply] <;>
      simp [mlieBracket_expCubeFrame_zero_one, mlieBracket_expCubeFrame_zero_two,
        mlieBracket_expCubeFrame_one_two]
  rw [structureFunction, h, map_smul]
  fin_cases k <;> simp [IsLocalFrameOn.coeff_self cycHe hx]

/-- The function `exp θ₀` on the cube. -/
def expAngle (x : Fin 3 → ℝ) : ℝ := Real.exp (Real.arctan (x 0))

/-- The derivatives of `expAngle` along the permuted frame. -/
def expAngleDeriv (a : Fin 3) (x : Fin 3 → ℝ) : ℝ := if a = 2 then expAngle x else 0

theorem weakDeriv_expAngle (a : Fin 3) (q : ℍ[ℝ]) :
    IsWeakFrameDeriv cycHe a (fun x => expAngle x • q) fun x => expAngleDeriv a x • q := by
  have hf : ContDiff ℝ 1 expAngle :=
    Real.contDiff_exp.comp (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0))
  have h : IsWeakFrameDeriv cycHe a expAngle (expAngleDeriv a) := by
    refine (isWeakFrameDeriv_frameDeriv cycHe a (contMDiff_iff_contDiff.2 hf)).congr
      (ae_eq_refl _) (ae_of_all _ fun x => ?_)
    show frameDeriv expCubeFrame (a + 1) expAngle x = _
    have hd : ∀ v, fderiv ℝ expAngle x v = expAngle x * ((1 + x 0 ^ 2)⁻¹ * v 0) := by
      intro v
      have := ((Real.hasDerivAt_arctan (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply 0 x)).exp
      rw [HasFDerivAt.fderiv (f := expAngle) this]
      simp [expAngle]
    rw [frameDeriv_expCubeFrame, hd]
    fin_cases a <;> simp [expAngleDeriv, expAngle]
    field_simp
  exact h.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight q)

/-- The abelian connection `(c 0, c 1, c 2)` times `exp θ₀ i`. -/
def expForm (c : Fin 3 → ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℍ[ℝ] := expAngle x • c a • qi 1

/-- The derivatives of `expForm`. -/
def expFormDeriv (c : Fin 3 → ℝ) (a b : Fin 3) (x : Fin 3 → ℝ) : ℍ[ℝ] :=
  expAngleDeriv a x • c b • qi 1

/-- The exact connection `dθ₁ i` is flat: in the frame it is not constant and the bracket of the
frame fields cancels its derivative. -/
theorem isFlat_expForm : IsFlatSingularConnection cycHe (expForm ![1, 0, 0]) := by
  refine ⟨expFormDeriv ![1, 0, 0], fun a b => weakDeriv_expAngle a _, fun i =>
    ae_of_all _ fun x => ?_⟩
  fin_cases i <;> simp [starCurvature, structureFunction_cycFrame, expForm, expFormDeriv,
    expAngleDeriv, Ring.lie_def]

/-- The permuted frame has the volume of the frame. -/
theorem frameVolume_cycFrame : frameVolume cycFrame = frameVolume expCubeFrame := by
  have hp : ∀ (v : Fin 3 → Fin 3 → ℝ),
      parallelepiped (fun i => v (i + 1)) = parallelepiped v := fun v =>
    parallelepiped_comp_equiv v (Equiv.addRight (1 : Fin 3))
  unfold frameVolume chartVolume cycFrame
  refine iSup_congr fun x₀ => ?_
  congr 2
  funext y
  rw [hp fun i => tangentCoordChange 𝓘(ℝ, Fin 3 → ℝ)
    ((extChartAt 𝓘(ℝ, Fin 3 → ℝ) x₀).symm y) x₀ ((extChartAt 𝓘(ℝ, Fin 3 → ℝ) x₀).symm y)
    (expCubeFrame i ((extChartAt 𝓘(ℝ, Fin 3 → ℝ) x₀).symm y))]

/-- The integral of `exp (2 θ₀)` over the cube is positive. -/
theorem integral_expAngle_sq_pos : 0 < ∫ x, expAngle x ^ 2 ∂frameVolume cycFrame := by
  rw [frameVolume_cycFrame]
  have hc : Continuous fun x => expAngle x ^ 2 :=
    (Real.continuous_exp.comp (Real.continuous_arctan.comp (continuous_apply 0))).pow 2
  have hi : Integrable (fun x => expAngle x ^ 2) (frameVolume expCubeFrame) :=
    (integrable_const (Real.exp Real.pi)).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), expAngle, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith [Real.arctan_lt_pi_div_two (x 0)])
  refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi).2 ?_
  have hs : Function.support (fun x => expAngle x ^ 2) = univ :=
    eq_univ_of_forall fun x => Function.mem_support.2 (pow_ne_zero 2 (Real.exp_ne_zero _))
  rw [hs, pos_iff_ne_zero]
  exact fun h => frameVolume_expCubeFrame_ne_zero (Measure.measure_univ_eq_zero.1 h)

/-- The functional at `(exp θ₀, 2 exp θ₀, 0) i` on the cube is `-8 ∫ exp (2 θ₀)`. -/
theorem chernSimons_expForm :
    chernSimonsIntegral cycHe 0 (expForm ![1, 2, 0]) =
      -8 * ∫ x, expAngle x ^ 2 ∂frameVolume cycFrame := by
  rw [chernSimons_eq_of_weakDeriv cycHe _ _ (fun t a b => t • expFormDeriv ![1, 2, 0] a b)
    fun t a b => ?_]
  · have h : ∀ (t : ℝ) (x : Fin 3 → ℝ), -∑ i, killingForm ℝ ℍ[ℝ]
        (starCurvature cycHe (0 + t • (expForm ![1, 2, 0] - 0))
          (fun a b => t • expFormDeriv ![1, 2, 0] a b) i x) ((expForm ![1, 2, 0] - 0) i x) =
        -16 * t * expAngle x ^ 2 := by
      intro t x
      simp [SingularInstanton.killingForm_quaternion, starCurvature, structureFunction_cycFrame,
        expForm, expFormDeriv, expAngleDeriv, qi_components, Fin.sum_univ_three, Ring.lie_def,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      ring
    simp only [formPairing, h, integral_const_mul]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  · rw [show (0 + t • (expForm ![1, 2, 0] - 0)) b = t • expForm ![1, 2, 0] b by
      rw [zero_add, sub_zero]; rfl]
    exact (weakDeriv_expAngle a _).const_smul t

/-- The connection `c dθ i` round the link component: a flat connection with meridian
holonomy. -/
def meridian (c : ℝ) : Fin 3 → (Fin 3 → ℝ) → ℍ[ℝ] :=
  ![fun _ => 0, fun x => (radius x)⁻¹ • qi (2 * c), fun _ => 0]

/-- The derivatives of `meridian c` along the frame. -/
def meridianDeriv (c : ℝ) (a b : Fin 3) (x : Fin 3 → ℝ) : ℍ[ℝ] :=
  if a = 0 ∧ b = 1 then (-((radius x) ^ 2)⁻¹) • qi (2 * c) else 0

theorem weakDeriv_meridian_const (a : Fin 3) (q : ℍ[ℝ]) :
    IsWeakFrameDeriv isLocalFrameOn_meridianFrame a (fun _ => q) fun _ => 0 := by
  refine (isWeakFrameDeriv_frameDeriv _ a (contMDiff_const (c := q))).congr (ae_eq_refl _)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [frameDeriv, mfderiv_const]
  rfl

theorem weakDeriv_meridian (c : ℝ) (a b : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_meridianFrame a (meridian c b) (meridianDeriv c a b) := by
  have hr : IsWeakFrameDeriv isLocalFrameOn_meridianFrame a (fun x => (radius x)⁻¹)
      fun x => if a = 0 then -((radius x) ^ 2)⁻¹ else 0 := by
    have hf : ContDiff ℝ 1 fun x => (radius x)⁻¹ :=
      (contDiff_radius.inv fun x => (radius_pos x).ne').of_le (by simp)
    refine (isWeakFrameDeriv_frameDeriv _ a (contMDiff_iff_contDiff.2 hf)).congr
      (ae_eq_refl _) (ae_of_all _ fun x => ?_)
    have hd := (hasDerivAt_inv (radius_pos x).ne').comp_hasFDerivAt x (hasFDerivAt_radius x)
    rw [frameDeriv, mfderiv_eq_fderiv, HasFDerivAt.fderiv (f := fun x => (radius x)⁻¹) hd]
    change (-((radius x) ^ 2)⁻¹ * ((1 + x 0 ^ 2)⁻¹ *
      (meridianCoeff a x * (Pi.single a 1 : Fin 3 → ℝ) 0)) : ℝ) = _
    have hne : (1 + x 0 ^ 2 : ℝ) ≠ 0 := by positivity
    fin_cases a <;> simp [meridianCoeff]
    field_simp
  fin_cases b
  · exact (weakDeriv_meridian_const a 0).congr (ae_eq_refl _)
      (ae_of_all _ fun x => by simp [meridianDeriv])
  · refine (hr.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (qi (2 * c)))).congr
      (ae_eq_refl _) (ae_of_all _ fun x => ?_)
    simp only [meridianDeriv, ContinuousLinearMap.smulRight_apply]
    split_ifs <;> simp_all
  · exact (weakDeriv_meridian_const a 0).congr (ae_eq_refl _)
      (ae_of_all _ fun x => by simp [meridianDeriv])

/-- The connection with meridian holonomy is flat. -/
theorem isFlat_meridian (c : ℝ) :
    IsFlatSingularConnection isLocalFrameOn_meridianFrame (meridian c) := by
  refine ⟨meridianDeriv c, weakDeriv_meridian c, fun i => ae_of_all _ fun x => ?_⟩
  fin_cases i <;>
    simp [starCurvature, structureFunction_meridianFrame, meridian, meridianDeriv,
      Ring.lie_def, smul_smul, sq]

/-- It is a critical point for itself as base connection. -/
theorem exists_meridian_class (c : ℝ) (k : ℕ) :
    ∃ β ∈ criticalClasses isLocalFrameOn_meridianFrame (meridian c) k, meridian c ∈ β := by
  refine exists_class_of_isFlat _ ⟨fun i => ae_of_all _ fun x => ?_, ?_⟩ (isFlat_meridian c)
  · fin_cases i <;> simp [meridian, qi_components]
  · simp only [sub_self]
    suffices ∀ (l : ℕ) {j : ℕ}, MemCovariantL2Sobolev isLocalFrameOn_meridianFrame (meridian c) l
        (fun _ : Fin j → Fin 3 => (0 : (Fin 3 → ℝ) → ℍ[ℝ])) from this k
    intro l
    induction l with
    | zero => exact fun _ => MemLp.zero
    | succ l ih =>
      exact ⟨fun _ => MemLp.zero, fun _ => 0, fun a J w hw hc => by simp [Ring.lie_def], ih⟩

/-- The space of connections fixes the holonomy round the link: a flat connection with another
meridian holonomy than the base connection lies in no critical class. -/
theorem meridian_notMem_class (c d : ℝ) (hcd : c ≠ d) (k : ℕ) :
    ∀ β ∈ criticalClasses isLocalFrameOn_meridianFrame (meridian d) k, meridian c ∉ β := by
  intro β hβ h
  obtain ⟨B, -, rfl⟩ := hβ
  obtain ⟨⟨hB, -⟩, -⟩ := h
  have h1 := memLp_sub_of_mem isLocalFrameOn_meridianFrame hB 1
  have heq : meridian c 1 - meridian d 1 = fun x => (radius x)⁻¹ • (qi (2 * c) - qi (2 * d)) := by
    funext x
    simp [meridian, smul_sub]
  rw [heq] at h1
  have h0 : qi (2 * c) - qi (2 * d) = 0 := eq_zero_of_memLp_meridian (V := ℍ[ℝ]) _ h1
  have h2 : (qi (2 * c) - qi (2 * d)).imI = 0 := by rw [h0]; rfl
  rw [Quaternion.imI_sub, (qi_components _).2.1, (qi_components _).2.1] at h2
  exact hcd (by linarith)

/-- The constant form `k dρ + j dz`. -/
def radialForm : Fin 3 → (Fin 3 → ℝ) → ℍ[ℝ] := ![fun _ => qk 1, fun _ => 0, fun _ => qj 1]

/-- From the base connection with meridian holonomy the functional in the direction
`k dρ + j dz` is linear in the holonomy. -/
theorem chernSimons_meridian (c : ℝ) :
    chernSimonsIntegral isLocalFrameOn_meridianFrame (meridian c) (meridian c + radialForm) =
      32 * c * Real.pi ^ 3 := by
  rw [chernSimons_eq_of_weakDeriv isLocalFrameOn_meridianFrame (meridian c)
    (meridian c + radialForm) (fun _ => meridianDeriv c) fun t a b => ?_]
  · have h : ∀ (t : ℝ) (x : Fin 3 → ℝ), -∑ i, killingForm ℝ ℍ[ℝ]
        (starCurvature isLocalFrameOn_meridianFrame
          (meridian c + t • ((meridian c + radialForm) - meridian c)) (meridianDeriv c) i x)
        (((meridian c + radialForm) - meridian c) i x) = 64 * c * t * (radius x)⁻¹ := by
      intro t x
      simp [SingularInstanton.killingForm_quaternion, starCurvature,
        structureFunction_meridianFrame, meridian, meridianDeriv, radialForm, qi_components,
        qj_components, qk_components, Fin.sum_univ_three, Ring.lie_def,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      ring
    simp only [formPairing, h, integral_const_mul, integral_inv_radius]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  · rw [add_sub_cancel_left]
    have hb : IsWeakFrameDeriv isLocalFrameOn_meridianFrame a (t • radialForm b) fun _ => 0 := by
      have hc : t • radialForm b = fun _ => t • ![qk 1, 0, qj 1] b := by fin_cases b <;> rfl
      rw [hc]
      exact weakDeriv_meridian_const a _
    exact ((weakDeriv_meridian c a b).add hb).congr (ae_eq_refl _)
      (ae_of_all _ fun x => by simp)

section Setting

/-- The functional of a setting vanishes at the base connection. -/
theorem chernSimons_self {X : ThreeManifoldWithLink} {P : SingularBundleData X.Y X.link}
    (G : SingularGaugeSetting X P) {k : ℕ} (B₀ : G.connections k) :
    chernSimons G B₀ B₀ = 0 :=
  chernSimonsIntegral_self G.isFrame B₀.1

/-- Every connection of `C_{k+1}` has weak first derivatives, so that its curvature is defined. -/
theorem exists_weakDeriv_of_mem {X : ThreeManifoldWithLink} {P : SingularBundleData X.Y X.link}
    (G : SingularGaugeSetting X P) {k : ℕ} (B : G.connections (k + 1)) (a b : Fin 3) :
    ∃ g, IsWeakFrameDeriv G.isFrame a (B.1 b) g := by
  have : T2Space G.M := G.incl_spec.1.1.isEmbedding.t2Space
  have : LocallyCompactSpace G.M :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  have : SecondCountableTopology X.Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.Y
  have : SecondCountableTopology G.M :=
    G.incl_spec.1.1.isEmbedding.secondCountableTopology
  obtain ⟨S, hS, -⟩ := B.2.2.2
  have h := (hS a fun _ => b).add
    (isWeakFrameDeriv_frameDeriv G.isFrame a ((G.contMDiff_base b).of_le (by simp)))
  exact ⟨_, h.congr (ae_of_all _ fun x => by simp) (ae_eq_refl _)⟩

/-- A constant connection of the torus with imaginary components. -/
def torusConn (b : Fin 3 → ℍ[ℝ]) (hb : ∀ i, (b i).re = 0) (k : ℕ) :
    torusSetting.connections k :=
  ⟨constForm b, mem_singularConnections_const b hb k⟩

/-- For the trivial bundle on the torus the functional is `16` times the change of the
determinant on constant connections. -/
theorem chernSimons_torusSetting (a b : Fin 3 → ℍ[ℝ]) (ha : ∀ i, (a i).re = 0)
    (hb : ∀ i, (b i).re = 0) (k : ℕ) :
    chernSimons torusSetting (torusConn a ha k) (torusConn b hb k) =
      16 * det3 b - 16 * det3 a :=
  chernSimons_const a b

/-- A change of base connection adds a constant to the functional. -/
theorem chernSimons_torusSetting_base (a b c : Fin 3 → ℍ[ℝ]) (ha : ∀ i, (a i).re = 0)
    (hb : ∀ i, (b i).re = 0) (hc : ∀ i, (c i).re = 0) (k : ℕ) :
    chernSimons torusSetting (torusConn a ha k) (torusConn c hc k) =
      chernSimons torusSetting (torusConn a ha k) (torusConn b hb k) +
        chernSimons torusSetting (torusConn b hb k) (torusConn c hc k) := by
  rw [chernSimons_torusSetting, chernSimons_torusSetting, chernSimons_torusSetting]
  ring

/-- The trivial base connection gives the value `16` at `(i, j, k)`, and not `0`. -/
theorem chernSimons_torusSetting_ijk (k : ℕ) :
    chernSimons torusSetting (torusConn 0 (fun _ => rfl) k)
      (torusConn ![qi 1, qj 1, qk 1] (fun i => by fin_cases i <;> rfl) k) = 16 := by
  refine (chernSimons_torusSetting 0 ![qi 1, qj 1, qk 1] _ _ k).trans ?_
  simp [det3, qi_components, qj_components, qk_components]

/-- Along constant directions the derivative of the functional is the pairing with `∗F`. -/
theorem hasDerivAt_chernSimons_torusSetting (a b c : Fin 3 → ℍ[ℝ]) (ha : ∀ i, (a i).re = 0)
    (hb : ∀ i, (b i).re = 0) (hc : ∀ i, (c i).re = 0) (k : ℕ) :
    HasDerivAt
      (fun s : ℝ => chernSimons torusSetting (torusConn a ha k)
        (torusConn (b + s • c) (fun i => by simp [hb i, hc i]) k))
      (formPairing torusFrame (starCurvature torusHe (constForm b) 0) (constForm c)) 0 :=
  hasDerivAt_chernSimons_const a b c

/-- The flat connections `r i dx₀` of the torus are critical points. -/
theorem exists_axial_class_torusSetting (r : ℝ) (k : ℕ) :
    ∃ β ∈ criticalSet torusSetting k, axial r ∈ β :=
  exists_axial_class r k

/-- A connection with non-commuting constant components is no critical point. -/
theorem noncommuting_notMem_torusSetting (k : ℕ) :
    ∀ β ∈ criticalSet torusSetting k, constForm ![qi 1, qj 1, 0] ∉ β :=
  fun β hβ => noncommuting_notMem k β hβ

/-- The trivial connection and the one with holonomy `-1` are different points of the critical
set. -/
theorem exists_class_separating_torusSetting (k : ℕ) :
    ∃ β ∈ criticalSet torusSetting k, constForm 0 ∈ β ∧ axial Real.pi ∉ β :=
  exists_class_separating k

/-- A class consists of connections of the space of the setting. -/
theorem mem_connections_of_mem_class {X : ThreeManifoldWithLink}
    {P : SingularBundleData X.Y X.link} (G : SingularGaugeSetting X P) {k : ℕ}
    {β : Set (Fin 3 → G.M → ℍ[ℝ])} (hβ : β ∈ criticalSet G k) {B : Fin 3 → G.M → ℍ[ℝ]}
    (hB : B ∈ β) : B ∈ G.connections k := by
  obtain ⟨B₁, -, rfl⟩ := hβ
  exact hB.1.1

/-- The trivial bundle on the torus with the empty link has a setting which removes no curves. -/
theorem exists_setting_cycle_eq_empty :
    ∃ G : SingularGaugeSetting torusPair torusTrivialData, G.cycle = ∅ :=
  ⟨torusSetting, rfl⟩

/-- A setting on the torus with the empty link which removes no curves lives on the whole
torus. -/
theorem bijective_incl_of_cycle_eq_empty {P : SingularBundleData torusPair.Y torusPair.link}
    (G : SingularGaugeSetting torusPair P) (h : G.cycle = ∅) : Function.Bijective G.incl := by
  refine ⟨G.incl_spec.1.1.injective, range_eq_univ.1 ?_⟩
  rw [G.incl_spec.2, h]
  simp

/-- The bundle of a setting with no curves removed has a section off the link: so the flat bundle
on the torus with holonomy the Klein four-group needs curves. -/
theorem cycle_nonempty_of_twisted
    (G : SingularGaugeSetting torusPair TorusBundle.singularData) : G.cycle.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hb : Function.Bijective G.incl := bijective_incl_of_cycle_eq_empty G h
  let f := Equiv.ofBijective _ hb
  let hf : G.M ≃ₜ FlatTorus 3 :=
    f.toHomeomorphOfContinuousOpen G.incl_spec.1.1.continuous G.incl_spec.1.1.isOpenMap
  obtain ⟨σ, hσ, hp⟩ : ∃ σ : FlatTorus 3 → TorusBundle.bundle.E, Continuous σ ∧
      ∀ y, TorusBundle.bundle.proj (σ y) = y :=
    (SingularBundleData.exists_section_ofBundle_iff TorusBundle.bundle id).1
      ⟨fun y => G.trivialization (hf.symm y),
        G.continuous_trivialization.comp hf.symm.continuous,
        fun y => (G.proj_trivialization _).trans (hf.apply_symm_apply y)⟩
  exact TorusBundle.not_exists_section_slice
    ⟨fun q => σ q.1, hσ.comp continuous_subtype_val, fun q => hp q.1⟩

/-- The bracket with an imaginary quaternion is the matrix `adMatrix` in the basis `i, j, k`. -/
theorem adMatrix_mulVec (p q : ℍ[ℝ]) :
    (adMatrix p).mulVec ![q.imI, q.imJ, q.imK] =
      ![⁅p, q⁆.imI, ⁅p, q⁆.imJ, ⁅p, q⁆.imK] := by
  ext i
  fin_cases i <;>
    simp [adMatrix, Ring.lie_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem clutchingMap_neg (z : ℂ) (hz : z ≠ 0) :
    clutchingMap (-z) = clutchingMap z * rotationPi := by
  have h1 : Real.cos (-z).arg = -Real.cos z.arg := by
    rw [Complex.cos_arg (neg_ne_zero.2 hz), Complex.cos_arg hz]
    simp [neg_div]
  have h2 : Real.sin (-z).arg = -Real.sin z.arg := by
    rw [Complex.sin_arg, Complex.sin_arg]
    simp [neg_div]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clutchingMap, rotationPi, h1, h2, Matrix.vecMul_diagonal]

/-- The deck transformation `w ↦ i w` turns the orbifold frame by the half-turn. -/
theorem orbifoldFrame_deck {T : Type*} [MulAction SO3ᵐᵒᵖ T] (τ : (ℝ × ℂ) × SO3 → T)
    (hτ : ∀ q g k, τ (q, g * k) = MulOpposite.op k • τ (q, g)) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    orbifoldFrame τ (t, Complex.I * w) =
      MulOpposite.op rotationPi • orbifoldFrame τ (t, w) := by
  have h4 : (Complex.I * w) ^ 4 = w ^ 4 := by rw [mul_pow, Complex.I_pow_four, one_mul]
  have h2 : (Complex.I * w) ^ 2 = -w ^ 2 := by rw [mul_pow, Complex.I_sq, neg_one_mul]
  simp only [orbifoldFrame, quarticSnd, h4, h2]
  rw [clutchingMap_neg _ (pow_ne_zero 2 hw), hτ]

/-- The two sheets of a standard local form give the same orbifold frame, up to a constant
element of `O(2)`. -/
theorem orbifoldFrame_sheet {T : Type*} [MulAction SO3ᵐᵒᵖ T] (τ τ' : (ℝ × ℂ) × SO3 → T)
    (hτ : ∀ q g k, τ (q, g * k) = MulOpposite.op k • τ (q, g))
    (h : ∀ q g, q.2 ≠ 0 → τ' (q, g) = τ (q, clutchingMap q.2 * g)) (q : ℝ × ℂ)
    (hq : q.2 ≠ 0) :
    orbifoldFrame τ' q = MulOpposite.op (clutchingMap 1) • orbifoldFrame τ q := by
  have key : clutchingMap (q.2 ^ 4) * clutchingMap (q.2 ^ 2) =
      clutchingMap (q.2 ^ 2) * clutchingMap 1 := by
    obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, z ≠ 0 ∧ q.2 ^ 2 = z := ⟨_, pow_ne_zero 2 hq, rfl⟩
    rw [show q.2 ^ 4 = q.2 ^ 2 * q.2 ^ 2 by ring]
    generalize q.2 ^ 2 = z at hz
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hc : Real.cos (z * z).arg = Real.cos z.arg ^ 2 - Real.sin z.arg ^ 2 := by
      rw [Complex.cos_arg (mul_ne_zero hz hz), Complex.cos_arg hz, Complex.sin_arg, norm_mul]
      simp only [Complex.mul_re]
      field_simp
    have hs : Real.sin (z * z).arg = 2 * Real.sin z.arg * Real.cos z.arg := by
      rw [Complex.sin_arg, Complex.cos_arg hz, Complex.sin_arg, norm_mul]
      simp only [Complex.mul_im]
      field_simp
      ring
    have h1 := Real.cos_sq_add_sin_sq z.arg
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [clutchingMap, hc, hs] <;> grind
  show τ' (quarticSnd q, clutchingMap (q.2 ^ 2)) = _
  rw [h _ _ (pow_ne_zero 4 hq)]
  show τ (quarticSnd q, clutchingMap (q.2 ^ 4) * clutchingMap (q.2 ^ 2)) = _
  rw [key, hτ]
  rfl

/-- The coordinates of three-space as the axis and the normal plane. -/
def planeChart (q : ℝ × ℂ) : R3 := !₂[q.1, q.2.re, q.2.im]

/-- The flat cone metric of angle `π / 2` round the axis. -/
def coneForm (y : R3) : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ :=
  (show R3 →L[ℝ] R3 →L[ℝ] ℝ from
    let s : ℝ := (16 * ‖(⟨y 1, y 2⟩ : ℂ)‖ ^ (3 / 2 : ℝ))⁻¹
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj (0 : Fin 3))
        (EuclideanSpace.proj (0 : Fin 3)) +
      s • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj (1 : Fin 3))
          (EuclideanSpace.proj (1 : Fin 3)) +
        (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj (2 : Fin 3))
          (EuclideanSpace.proj (2 : Fin 3))))

theorem mfderiv_planeChart_quartic (q v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (planeChart ∘ quarticSnd) q v =
      planeChart (v.1, 4 * q.2 ^ 3 * v.2) := by
  let L : ℝ × ℂ →L[ℝ] R3 := LinearMap.toContinuousLinearMap
    { toFun := planeChart
      map_add' := fun a b => by ext i; fin_cases i <;> simp [planeChart]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [planeChart] }
  have hq : HasFDerivAt quarticSnd ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((4 * q.2 ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℂ)) q := by
    refine hasFDerivAt_fst.prodMk ?_
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 4
  have h := L.hasFDerivAt.comp q hq
  rw [mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h.fderiv v).trans rfl

/-- The flat cone of angle `π / 2` is a cone metric: it pulls back to `dt² + |dw|²`. -/
theorem hasConeMetric_coneForm : HasConeMetric coneForm planeChart := by
  refine ⟨fun _ => (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℂ)
    (ContinuousLinearMap.fst ℝ ℝ ℂ) + ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))), contDiff_const,
    fun q v hv => ?_, fun q hq => ?_⟩
  · obtain ⟨a, b⟩ := v
    show 0 < a * a + (b.re * b.re + b.im * b.im)
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := fun hb => hv (by rw [ha, hb]; rfl)
      have := Complex.normSq_pos.2 hb
      rw [Complex.normSq_apply] at this
      nlinarith
    · have := mul_self_pos.2 ha
      nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]
  · refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have hz : (⟨(planeChart (quarticSnd q)) 1, (planeChart (quarticSnd q)) 2⟩ : ℂ) = q.2 ^ 4 := by
      apply Complex.ext <;> simp [planeChart, quarticSnd]
    have hn : ‖q.2 ^ 4‖ ^ (3 / 2 : ℝ) = ‖q.2‖ ^ 6 := by
      rw [norm_pow, ← Real.rpow_natCast ‖q.2‖ 4, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_natCast ‖q.2‖ 6]
      norm_num
    show _ = coneForm (planeChart (quarticSnd q))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (planeChart ∘ quarticSnd) q v)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (planeChart ∘ quarticSnd) q w)
    erw [mfderiv_planeChart_quartic, mfderiv_planeChart_quartic]
    have key : (4 * q.2 ^ 3 * v.2).re * (4 * q.2 ^ 3 * w.2).re +
        (4 * q.2 ^ 3 * v.2).im * (4 * q.2 ^ 3 * w.2).im =
        16 * ‖q.2‖ ^ 6 * (v.2.re * w.2.re + v.2.im * w.2.im) := by
      have h6 : ‖q.2‖ ^ 6 = Complex.normSq (q.2 ^ 3) := by
        rw [Complex.normSq_eq_norm_sq, norm_pow]; ring
      rw [h6]
      generalize q.2 ^ 3 = c
      simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
      ring
    show v.1 * w.1 + (v.2.re * w.2.re + v.2.im * w.2.im) =
      v.1 * w.1 + (16 * ‖(⟨(planeChart (quarticSnd q)) 1, (planeChart (quarticSnd q)) 2⟩ : ℂ)‖ ^
          (3 / 2 : ℝ))⁻¹ *
        ((4 * q.2 ^ 3 * v.2).re * (4 * q.2 ^ 3 * w.2).re +
          (4 * q.2 ^ 3 * v.2).im * (4 * q.2 ^ 3 * w.2).im)
    rw [hz, hn, key, inv_mul_cancel_left₀]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (norm_ne_zero_iff.2 hq))

/-- The Euclidean metric has no cone angle `π / 2` round an axis: its pull-back degenerates. -/
theorem not_hasConeMetric_euclidean :
    ¬ HasConeMetric (fun _ : R3 => innerSL ℝ (E := R3)) planeChart := by
  rintro ⟨Q, hQ, hpos, heq⟩
  have hc : Continuous fun s : ℝ => Q (0, (s : ℂ)) (0, 1) (0, 1) := by
    have := hQ.continuous
    fun_prop
  have hval : ∀ s : ℝ, s ≠ 0 → Q (0, (s : ℂ)) (0, 1) (0, 1) = 16 * s ^ 6 := by
    intro s hs
    rw [heq (0, (s : ℂ)) (by simpa using hs)]
    show inner ℝ
      (show R3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (planeChart ∘ quarticSnd) (0, (s : ℂ)) (0, 1))
      (show R3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (planeChart ∘ quarticSnd) (0, (s : ℂ)) (0, 1)) = _
    erw [mfderiv_planeChart_quartic]
    simp [planeChart, ← Complex.ofReal_pow]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring
  have hlim : Filter.Tendsto (fun s : ℝ => Q (0, (s : ℂ)) (0, 1) (0, 1))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    refine Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs => (hval s hs).symm) ?_
    have := (continuous_const.mul (continuous_pow 6) :
      Continuous fun s : ℝ => 16 * s ^ 6).tendsto (0 : ℝ)
    simpa [Pi.mul_def] using this.mono_left nhdsWithin_le_nhds
  have h0 := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) hlim
  have := hpos (0, ((0 : ℝ) : ℂ)) (0, 1) (by simp)
  rw [h0] at this
  exact lt_irrefl _ this

end Setting

section EmptyLink

open InstantonFloer.Closed FurtherTheory.EmptyLink
open FarTopology.InstantonClosed (unitQuaternion unitQuaternion_mem_gaugeGroup
  gaugeDegree_unitQuaternion)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ B B' : Form M} {k : ℕ}

/-- **Critical means flat.** -/
theorem forall_hasDerivAt_chernSimonsIntegral_iff (hB₀ : IsConnection B₀) (hB : IsConnection B) :
    (∀ b, IsConnection b →
      HasDerivAt (fun s : ℝ => chernSimonsIntegral e.isFrame B₀ (B + s • b)) 0 0) ↔
        B ∈ flatConnections e.isFrame B₀ k := by
  rw [mem_flatConnections_iff hB₀ hB, ← GaugeAnalysis.forall_hasDerivAt_chernSimons_iff e hB]
  refine forall₂_congr fun b hb => ?_
  have h : (fun s : ℝ => chernSimonsIntegral e.isFrame B₀ (B + s • b)) = fun s : ℝ =>
      -(16 * Real.pi ^ 2) * (Closed.chernSimons e (B + s • b) - Closed.chernSimons e B₀) :=
    funext fun s => chernSimonsIntegral_eq hB₀ (hB.add (hb.smul s))
  have hπ : -(16 * Real.pi ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  rw [h]
  constructor <;> intro h'
  · have h1 := (h'.const_mul (-(16 * Real.pi ^ 2))⁻¹).add_const (Closed.chernSimons e B₀)
    simpa only [inv_mul_cancel_left₀ hπ, sub_add_cancel, mul_zero] using h1
  · simpa using (h'.sub_const (Closed.chernSimons e B₀)).const_mul (-(16 * Real.pi ^ 2))

/-- A gauge transformation changes the functional by a multiple of its degree. -/
theorem chernSimonsIntegral_gaugeTransform (hB₀ : IsConnection B₀) (hB : IsConnection B)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    chernSimonsIntegral e.isFrame B₀ (gaugeTransform e g B) =
      chernSimonsIntegral e.isFrame B₀ B - 16 * Real.pi ^ 2 * gaugeDegree e g := by
  rw [chernSimonsIntegral_eq hB₀ (isConnection_gaugeTransform e hg hB),
    chernSimonsIntegral_eq hB₀ hB, chernSimons_gaugeTransform e hB hg]
  ring

/-- On the three-sphere the functional takes the value `-16 π²` at a flat connection. -/
theorem chernSimonsIntegral_sphere :
    chernSimonsIntegral sphereModel.isFrame 0 (gaugeTransform sphereModel unitQuaternion 0) =
      -(16 * Real.pi ^ 2) := by
  rw [chernSimonsIntegral_gaugeTransform isConnection_trivial isConnection_trivial
    unitQuaternion_mem_gaugeGroup, gaugeDegree_unitQuaternion]
  simp [chernSimonsIntegral, formPairing]

/-- Gauge equivalence is an equivalence relation. -/
theorem equivalence_isSingularGaugeTransform (hB₀ : IsConnection B₀) :
    Equivalence (IsSingularGaugeTransform e.isFrame B₀ k) where
  refl B := (isSingularGaugeTransform_iff fun a => (hB₀ a).1).2
    ⟨fun _ => 1, 0, ae_of_all _ fun x => by simp, fun a =>
      (isWeakFrameDeriv_frameDeriv e.isFrame a (contMDiff_const (c := (1 : ℍ[ℝ])))).congr
        (ae_eq_refl _) (ae_of_all _ fun x => by simp [frameDeriv_fun_const]),
      fun _ => memFrameL2Sobolev_of_contMDiff e.isFrame k (contMDiff_const (c := (0 : ℍ[ℝ]))),
      fun a => ae_of_all _ fun x => by simp⟩
  symm := isSingularGaugeTransform_symm fun a => (hB₀ a).1
  trans := isSingularGaugeTransform_trans (by simp) fun a => (hB₀ a).1

/-- Every flat connection lies in exactly one point of the critical set. -/
theorem existsUnique_criticalClass (hB₀ : IsConnection B₀)
    (hB : B ∈ flatConnections e.isFrame B₀ k) :
    ∃! β, β ∈ criticalClasses e.isFrame B₀ k ∧ B ∈ β := by
  have h := equivalence_isSingularGaugeTransform (e := e) (k := k) hB₀
  refine ⟨_, ⟨mem_image_of_mem _ hB, hB, h.refl B⟩, ?_⟩
  rintro _ ⟨⟨B', hB', rfl⟩, -, h'⟩
  exact ext fun C => and_congr_right fun _ => ⟨h.trans (h.symm h'), h.trans h'⟩

/-- The critical set of a closed simply connected three-manifold is one point. -/
theorem existsUnique_criticalClass_of_simplyConnected [SimplyConnectedSpace M] (hk : 4 ≤ k)
    (hB₀ : IsConnection B₀) : ∃! β, β ∈ criticalClasses e.isFrame B₀ k := by
  have h := equivalence_isSingularGaugeTransform (e := e) (k := k) hB₀
  have h0 : (0 : Form M) ∈ flatConnections e.isFrame B₀ k :=
    (mem_flatConnections_iff hB₀ isConnection_trivial).2 <| funext fun i => funext fun x => by
      simp [Closed.starCurvature, OrientedFrame.deriv, Pi.zero_def, frameDeriv_fun_const]
  refine ⟨_, mem_image_of_mem _ h0, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨A, hA, hF, hBA⟩ := exists_isSingularGaugeTransform_smooth hk hB₀ hB
  have h1 := h.trans hBA (h.symm ((isSingularGaugeTransform_iff_exists_gaugeGroup hB₀
    isConnection_trivial hA).2 (exists_eq_gaugeTransform_zero_of_simplyConnected hA hF)))
  exact ext fun C => and_congr_right fun _ => ⟨h.trans (h.symm h1), h.trans h1⟩

/-- The critical set of the three-sphere is one point. -/
theorem existsUnique_criticalClass_sphere (hk : 4 ≤ k) :
    ∃! β, β ∈ criticalClasses sphereModel.isFrame 0 k := by
  have : SimplyConnectedSpace RoundThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact existsUnique_criticalClass_of_simplyConnected hk isConnection_trivial

/-- Smooth connections on the torus belong to the space of its setting. -/
theorem mem_connections_torusSetting {B : Form (FlatTorus 3)} (hB : IsConnection B) :
    B ∈ torusSetting.connections k :=
  ⟨fun i => ae_of_all _ (hB i).2,
    (memCovariantL2Sobolev_iff (fun a => (isConnection_trivial (M := FlatTorus 3) a).1) k).2
      fun J => memFrameL2Sobolev_of_contMDiff torusModel.isFrame k
        ((hB (J 0)).1.sub (isConnection_trivial (M := FlatTorus 3) (J 0)).1)⟩

/-- In the setting of the torus the smooth critical points of the functional are the members of the
points of the critical set. -/
theorem forall_hasDerivAt_torusSetting_iff {B : Form (FlatTorus 3)} (hB : IsConnection B)
    (B₀ : torusSetting.connections k) (hB₀ : IsConnection (M := FlatTorus 3) B₀.1) :
    (∀ b (hb : IsConnection b), HasDerivAt (fun s : ℝ => chernSimons torusSetting B₀
      ⟨B + s • b, mem_connections_torusSetting (hB.add (hb.smul s))⟩) 0 0) ↔
        ∃! β, β ∈ criticalSet torusSetting k ∧ B ∈ β := by
  have h := forall_hasDerivAt_chernSimonsIntegral_iff (e := torusModel) (k := k) hB₀ hB
  have hflat : B ∈ flatConnections torusModel.isFrame 0 k ↔
      B ∈ flatConnections (M := FlatTorus 3) torusModel.isFrame B₀.1 k :=
    (mem_flatConnections_iff isConnection_trivial hB).trans (mem_flatConnections_iff hB₀ hB).symm
  have hclass : B ∈ flatConnections torusModel.isFrame 0 k ↔
      ∃! β, β ∈ criticalClasses torusModel.isFrame 0 k ∧ B ∈ β := by
    refine ⟨existsUnique_criticalClass isConnection_trivial, ?_⟩
    rintro ⟨_, ⟨⟨B', -, rfl⟩, h', -⟩, -⟩
    exact h'
  exact (h.trans hflat.symm).trans hclass

end EmptyLink

end InstantonFloer.CriticalPointsSanity

end

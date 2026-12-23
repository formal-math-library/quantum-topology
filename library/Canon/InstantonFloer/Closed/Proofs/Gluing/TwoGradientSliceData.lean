/-
Gradients of two paths of perturbations as time dependent data on fields.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientSliceData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCongr
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovedFamily

/-!
# Two paths of perturbations as data on fields

Data on fields depend on the gradients at connections alone.  There the gradients of two paths of
perturbations, the second moved to the first frame, are those of one path of elements of the sum
of the two families.  So along frames that move only in a window they are data on fields with one
constant for all pairs of paths below a bound, and they change with the two elements as the
gradients of one family do.

* `FarTopology.InstantonClosed.IsSliceData.congr`: the data at connections alone.
* `FarTopology.InstantonClosed.gradient_sumElement_moved`: two gradients as one.
* `FarTopology.InstantonClosed.hasDerivAt_sumElement_moved`: two velocities as one.
* `FarTopology.InstantonClosed.exists_isSliceData_twoGradient`: the data.
* `FarTopology.InstantonClosed.exists_norm_moverField_sub_le_twoGradient`: the change in the
  coefficients.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {P' : PerturbationFamily e'}

/-- **Data on fields depend on the gradients at connections alone.** -/
theorem IsSliceData.congr {F : ℝ → OrientedFrame o} {G G' : ℝ → Form M → Form M} {K : ℝ}
    (hD : IsSliceData e F G K) (h : ∀ t B, IsConnection B → G t B = G' t B) :
    IsSliceData e F G' K := by
  have hp : ∀ t {A}, IsConnection A → pathGradient e F G t A = pathGradient e F G' t A :=
    fun t _ hA => pathGradient_congr_isConnection h t hA
  have hs : ∀ t {A b}, IsConnection A → IsConnection b →
      pathSlope e F G t A b = pathSlope e F G' t A b := fun t A b hA hb => by
    funext a x
    simp only [pathSlope, fun r : ℝ => hp t (hA.add (hb.smul r))]
  refine ⟨hD.smooth, ⟨fun t A b hA hb => hs t hA hb ▸ hD.slope.isConnection t A b hA hb,
    fun t A b c hA hb hc => ?_, fun t A b hA hb r => ?_⟩, fun t B hB hc s₀ a x => ?_,
    fun g hg t B hB => ?_, fun t B hB => h t B hB ▸ hD.isConnection t B hB,
    fun t B hB => h t B hB ▸ hD.orth t B hB, fun Z b hZ hZc hb hbc i => ?_,
    fun t A b hA hb R hR hbR hN => ?_⟩
  · rw [← hs t hA (hb.add hc), ← hs t hA hb, ← hs t hA hc]
    exact hD.slope.add t A b c hA hb hc
  · rw [← hs t hA (hb.smul r), ← hs t hA hb]
    exact hD.slope.smul t A b hA hb r
  · have hd := hD.chainRule t B hB hc s₀ a x
    have hw := isConnection_formVelocity hB hc s₀
    simpa only [fun s => hp t (hc s), fun r : ℝ => hp t ((hc s₀).add (hw.smul r))] using hd
  · rw [← h t B hB, ← h t _ (isConnection_gaugeTransform e hg hB)]
    exact hD.covariant g hg t B hB
  · simpa only [fun t => hs t (hZc t) (hbc t)] using hD.continuous_slope Z b hZ hZc hb hbc i
  · have he : pathRemainder e F G t A (0, b) = pathRemainder e F G' t A (0, b) := by
      simp only [pathRemainder, hp t (hA.add hb), hp t hA,
        fun r : ℝ => hp t (hA.add (hb.smul r))]
    simpa only [he] using hD.remainder t A b hA hb R hR hbR (he ▸ hN)

omit [CompactSpace M] in
/-- The gradient of the element of two, the second moved to the first frame. -/
theorem gradient_sumElement_moved (q : P.Element) (q' : P'.Element) {B : Form M}
    (hB : IsConnection B) :
    (sumFamily P (movedFamily e P')).gradient (sumElement q (movedElement e q')) B =
      P.gradient q B +
        matForm (cofactorField e' e) (P'.gradient q' (matForm (e.transition e') B)) := by
  rw [gradient_sumElement q _ hB, gradient_movedElement e q' hB]

omit [CompactSpace M] in
/-- The element of two is homogeneous. -/
theorem sumElement_moved_smul (s : ℝ) (q : P.Element) (q' : P'.Element) :
    sumElement (s • q) (movedElement e (s • q')) = s • sumElement q (movedElement e q') :=
  Subtype.ext (funext fun i => by
    show Sum.elim (fun k => s * q.1 k) (fun k => s * q'.1 k) (sumIndex i) =
      s * Sum.elim q.1 q'.1 (sumIndex i)
    cases sumIndex i <;> rfl)

omit [CompactSpace M] in
/-- The norm of the element of two. -/
theorem norm_sumElement_moved (q : P.Element) (q' : P'.Element) :
    (sumFamily P (movedFamily e P')).norm (sumElement q (movedElement e q')) =
      P.norm q + P'.norm q' :=
  norm_sumElement q (movedElement e q')

omit [CompactSpace M] in
/-- The element of two continuous paths is continuous. -/
theorem continuous_sumElement_moved {X : Type*} [TopologicalSpace X] {q : X → P.Element}
    {q' : X → P'.Element} (hq : Continuous q) (hq' : Continuous q') :
    Continuous fun x => sumElement (q x) (movedElement e (q' x)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h : ∀ x, ‖sumElement (q x) (movedElement e (q' x)) -
      sumElement (q x₀) (movedElement e (q' x₀))‖ = ‖q x - q x₀‖ + ‖q' x - q' x₀‖ := fun x => by
    rw [sumElement_sub]
    exact norm_sumElement_moved (q x - q x₀) (q' x - q' x₀)
  simp only [h]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hq.tendsto x₀)).add
    (tendsto_iff_norm_sub_tendsto_zero.1 (hq'.tendsto x₀))

omit [CompactSpace M] in
/-- The element of two differentiable paths moves by that of their velocities. -/
theorem hasDerivAt_sumElement_moved {q : ℝ → P.Element} {q' : ℝ → P'.Element} {η : P.Element}
    {η' : P'.Element} {r : ℝ} (h : HasDerivAt q η r) (h' : HasDerivAt q' η' r) :
    HasDerivAt (fun s => sumElement (q s) (movedElement e (q' s)))
      (sumElement η (movedElement e η')) r := by
  rw [hasDerivAt_iff_isLittleO] at h h' ⊢
  refine Asymptotics.IsLittleO.of_norm_left ((h.norm_left.add h'.norm_left).congr_left fun s => ?_)
  simp only [← sumElement_moved_smul, sumElement_sub]
  exact (norm_sumElement_moved _ _).symm

variable [T2Space M] {F : ℝ → OrientedFrame o} {R : ℝ}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hFe : ∀ t, R ≤ |t| → F t = e)

include hF hFe

/-- **Gradients of bounded pairs of paths of elements are data on fields**, with one constant. -/
theorem exists_isSliceData_twoGradient {N : ℝ} (hN : 0 ≤ N) : ∃ K, 0 ≤ K ∧
    ∀ {σ : ℝ → P.Element} {σ' : ℝ → P'.Element} {G : ℝ → Form M → Form M},
      Continuous σ → Continuous σ' → (∀ t, P.norm (σ t) ≤ N) → (∀ t, P'.norm (σ' t) ≤ N) →
      (∀ t B, IsConnection B → G t B = P.gradient (σ t) B +
        matForm (cofactorField e' e) (P'.gradient (σ' t) (matForm (e.transition e') B))) →
      IsSliceData e F G K := by
  obtain ⟨K, hK, h⟩ := exists_isSliceData_gradientPath (P := sumFamily P (movedFamily e P')) hF hFe
    (add_nonneg hN hN)
  refine ⟨K, hK, fun {σ σ' G} hσ hσ' hn hn' hG => ?_⟩
  refine (h _ (continuous_sumElement_moved hσ hσ') fun t => ?_).congr fun t B hB => ?_
  · rw [norm_sumElement_moved]
    exact add_le_add (hn t) (hn' t)
  · rw [hG t B hB, gradient_sumElement_moved _ _ hB]

/-- **The change in the two coefficients**: at a connection within `1` of a first one two gradients
differ by `s` times two gradients at the first, up to the distances of the changes of the elements
from `s` times theirs and `s` times the distance of the connections. -/
theorem exists_norm_moverField_sub_le_twoGradient : ∃ K, 0 ≤ K ∧
    ∀ {K₁ K₂ : ℝ} {σ₀ σ₁ : ℝ → P.Element} {σ₀' σ₁' : ℝ → P'.Element}
      {G₀ G₁ : ℝ → Form M → Form M}
      (hD : IsSliceData e F G₀ K₁) (hD' : IsSliceData e F G₁ K₂),
      (∀ t B, IsConnection B → G₀ t B = P.gradient (σ₀ t) B +
        matForm (cofactorField e' e) (P'.gradient (σ₀' t) (matForm (e.transition e') B))) →
      (∀ t B, IsConnection B → G₁ t B = P.gradient (σ₁ t) B +
        matForm (cofactorField e' e) (P'.gradient (σ₁' t) (matForm (e.transition e') B))) →
      ∀ (t s : ℝ) (η : P.Element) (η' : P'.Element) {A B : Form M} (hA : IsConnection A)
        (hB : IsConnection B)
        (hv : IsConnection (pathGradient e F (fun _ X => P.gradient η X +
          matForm (cofactorField e' e) (P'.gradient η' (matForm (e.transition e') X))) t A)),
      (∀ a x, ‖B a x - A a x‖ ≤ 1) →
      ‖moverField hD' t hB - moverField hD t hB - s • toFormFields e _ hv‖ ≤
        K * (P.norm (σ₁ t - σ₀ t - s • η) + P'.norm (σ₁' t - σ₀' t - s • η') +
          |s| * (P.norm η + P'.norm η') * ‖diffField e hA hB‖) := by
  obtain ⟨K, hK, h⟩ :=
    exists_norm_moverField_sub_le (P := sumFamily P (movedFamily e P')) hF hFe
  refine ⟨K, hK, fun {_ _ σ₀ σ₁ σ₀' σ₁' G₀ G₁} hD hD' hG₀ hG₁ t s η η' {A B} hA hB hv hAB => ?_⟩
  have hgA : pathGradient e F
      (fun _ => (sumFamily P (movedFamily e P')).gradient (sumElement η (movedElement e η'))) t A =
      pathGradient e F (fun _ X => P.gradient η X +
        matForm (cofactorField e' e) (P'.gradient η' (matForm (e.transition e') X))) t A :=
    pathGradient_congr_isConnection (fun _ _ hX => gradient_sumElement_moved η η' hX) t hA
  have hD₀ : IsSliceData e F (fun t => (sumFamily P (movedFamily e P')).gradient
      (sumElement (σ₀ t) (movedElement e (σ₀' t)))) _ :=
    hD.congr fun t X hX => by rw [hG₀ t X hX, gradient_sumElement_moved _ _ hX]
  have hD₁ : IsSliceData e F (fun t => (sumFamily P (movedFamily e P')).gradient
      (sumElement (σ₁ t) (movedElement e (σ₁' t)))) _ :=
    hD'.congr fun t X hX => by rw [hG₁ t X hX, gradient_sumElement_moved _ _ hX]
  have hmove : moverField hD' t hB - moverField hD t hB - s • toFormFields e _ hv =
      moverField hD₁ t hB - moverField hD₀ t hB - s • toFormFields e _ (hgA.symm ▸ hv) := by
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (formFields_ext ?_) (formFields_ext ?_))
      (congrArg (s • ·) (formFields_ext ?_))
    · simp only [moverField, toPair_toFormFields, moverForm, pathGradient_congr_isConnection
        (fun t X hX => by rw [hG₁ t X hX, gradient_sumElement_moved _ _ hX] :
          ∀ t X, IsConnection X → G₁ t X = (sumFamily P (movedFamily e P')).gradient
            (sumElement (σ₁ t) (movedElement e (σ₁' t))) X) t hB]
    · simp only [moverField, toPair_toFormFields, moverForm, pathGradient_congr_isConnection
        (fun t X hX => by rw [hG₀ t X hX, gradient_sumElement_moved _ _ hX] :
          ∀ t X, IsConnection X → G₀ t X = (sumFamily P (movedFamily e P')).gradient
            (sumElement (σ₀ t) (movedElement e (σ₀' t))) X) t hB]
    · simp only [toPair_toFormFields, hgA]
  rw [hmove]
  refine (h hD₀ hD₁ t s (sumElement η (movedElement e η')) hA hB _ hAB).trans_eq ?_
  rw [← sumElement_moved_smul, sumElement_sub, sumElement_sub, ← norm_sumElement_moved (e := e),
    ← norm_sumElement_moved (e := e)]
  rfl

end FarTopology.InstantonClosed

end

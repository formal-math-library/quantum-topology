/-
The bounds of a path of gradients along paths of connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FrameInterior
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientJets
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivBound

/-!
# Paths of gradients

A path of gradients along a path of connections moves by its derivative in time and its derivative
along the velocity.  For a path of perturbations with bounded derivative both obey the bounds of
gradients; these bounds survive sums and a change of frame.  So the gradients of two moving
perturbations in two frames have them, as those of interpolating data and of contractions are.

* `FarTopology.InstantonClosed.IsGradientPath`: the bounds.
* `FarTopology.InstantonClosed.exists_isGradientPath_element`: paths of perturbations.
* `FarTopology.InstantonClosed.IsMovingGradient`: the gradients of two moving perturbations in
  two frames, with `exists_isGradientPath_moving`.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The gradients `G`, their derivatives in time `G'` and along forms `D`, with bounds `K` by the
orders: in square mean with the growth of gradients, and in the supremum. -/
structure IsGradientPath (e : OrientedFrame o) (G G' : ℝ → Form M → Form M)
    (D : ℝ → Form M → Form M → Form M) (K : ℕ → ℝ) : Prop where
  /-- The constants are not negative. -/
  nonneg : ∀ m, 0 ≤ K m
  /-- The values are connection forms. -/
  isConnection : ∀ t A, IsConnection A → IsConnection (G t A) ∧ IsConnection (G' t A)
  /-- So are the derivatives along forms. -/
  isConnection_deriv : ∀ t A b, IsConnection A → IsConnection b → IsConnection (D t A b)
  /-- The chain rule. -/
  hasDerivAt : ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t a x,
    HasDerivAt (fun s => G s (B s) a x) (G' t (B t) a x + D t (B t) (formVelocity B t) a x) t
  /-- The supremum. -/
  bound : ∀ t A, IsConnection A → ∀ a x, ‖G t A a x‖ ≤ K 0 ∧ ‖G' t A a x‖ ≤ K 0
  /-- The first order. -/
  jet_one : ∀ t A, IsConnection A →
    formJet e 1 (G t A) ≤ K 1 * (1 + √(formJet e 1 A * formJet e 2 A)) ∧
      formJet e 1 (G' t A) ≤ K 1 * (1 + √(formJet e 1 A * formJet e 2 A))
  /-- The orders from two on. -/
  jet : ∀ m, 2 ≤ m → ∀ t A, IsConnection A →
    formJet e m (G t A) ≤ K m * (1 + formJet e m A) ^ m ∧
      formJet e m (G' t A) ≤ K m * (1 + formJet e m A) ^ m
  /-- The derivative in square mean. -/
  deriv_zero : ∀ t A b, IsConnection A → IsConnection b →
    formJet e 0 (D t A b) ≤ K 0 * formJet e 0 b
  /-- The derivative in first order. -/
  deriv_one : ∀ t A b, IsConnection A → IsConnection b →
    formJet e 1 (D t A b) ≤
      K 1 * (1 + √(formJet e 1 A * formJet e 2 A)) * √(formJet e 1 b * formJet e 2 b)
  /-- The derivative in the orders from two on. -/
  deriv_jet : ∀ m, 2 ≤ m → ∀ t A b, IsConnection A → IsConnection b →
    formJet e m (D t A b) ≤ K m * (1 + formJet e m A) ^ m * formJet e m b
  /-- The derivative is linear in the form. -/
  deriv_linear : ∀ t A b c (r : ℝ), IsConnection A → IsConnection b → IsConnection c →
    D t A (r • b + c) = r • D t A b + D t A c

variable [T2Space M] [CompactSpace M] {e : OrientedFrame o}

omit [T2Space M] in
/-- Constants scale the growth of first order. -/
theorem sqrt_mul_le_mul_sqrt {a b a' b' C : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb' : 0 ≤ b')
    (h1 : a' ≤ C * a) (h2 : b' ≤ C * b) : √(a' * b') ≤ C * √(a * b) := by
  refine (Real.sqrt_le_sqrt (mul_le_mul h1 h2 hb' (mul_nonneg hC ha))).trans_eq ?_
  rw [show C * a * (C * b) = C ^ 2 * (a * b) by ring, Real.sqrt_mul (sq_nonneg C),
    Real.sqrt_sq hC]

omit [T2Space M] in
/-- The square mean of a form and the inner product. -/
theorem formJet_zero_sq_le {b : Form M} (hb : IsConnection b) :
    formJet e 0 b ^ 2 ≤ 3 * l2Inner e b b ∧ l2Inner e b b ≤ formJet e 0 b ^ 2 := by
  have h : l2Inner e b b = ∑ a, meanNorm e.toFun (b a) ^ 2 := by
    simp only [l2Inner, real_inner_self_eq_norm_sq]
    rw [integral_finsetSum _ fun a _ =>
      integrable_of_continuous e.isFrame ((hb a).1.continuous.norm.fun_pow 2)]
    exact Finset.sum_congr rfl fun a _ => (meanNorm_sq e.isFrame (hb a).1.continuous).symm
  simp only [h, formJet, jetNorm, Fin.sum_univ_three]
  set m := fun c : M → ℍ[ℝ] => meanNorm e.toFun c
  have hm : ∀ c, 0 ≤ m c := fun c => ENNReal.toReal_nonneg
  exact ⟨by nlinarith [sq_nonneg (m (b 0) - m (b 1)), sq_nonneg (m (b 1) - m (b 2)),
      sq_nonneg (m (b 0) - m (b 2))],
    by nlinarith [mul_nonneg (hm (b 0)) (hm (b 1)), mul_nonneg (hm (b 1)) (hm (b 2)),
      mul_nonneg (hm (b 0)) (hm (b 2))]⟩

section Element

variable (P : PerturbationFamily e)

omit [T2Space M] in
/-- The chain rule for a path of perturbations along a path of connections. -/
theorem hasDerivAt_gradient_element_path {c : ℝ → P.Element} {c' : P.Element} {t : ℝ}
    (hc : HasDerivAt c c' t) {B : ℝ → Form M} (hB : IsSmoothPath B)
    (hB' : ∀ t, IsConnection (B t)) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => P.gradient (c s) (B s) a x)
      (P.gradient c' (B t) a x + P.gradientDeriv (c t) (B t) (formVelocity B t) a x) t := by
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  set r : ℝ → P.Element := fun s => c s - c t - (s - t) • c'
  have ho : r =o[𝓝 t] fun s => s - t := hc.isLittleO
  have h1 : HasDerivAt (fun s => P.gradient (r s) (B s) a x) 0 t := by
    refine .of_isLittleO (Asymptotics.IsBigO.trans_isLittleO
      (Asymptotics.IsBigO.of_bound |K| (Eventually.of_forall fun s => ?_)) ho)
    have hr : r t = 0 := by simp [r]
    simp only [smul_zero, sub_zero, hr]
    rw [show P.gradient 0 (B t) a x = 0 by
      simpa using congrFun (congrFun (gradient_smul_element P 0 0 (hB' t)) a) x, sub_zero]
    exact ((hK (r s) (B s) (hB' s) a x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg (r s))) :)
  have h2 := ((hasDerivAt_id' t).sub_const t).fun_smul
    (hasDerivAt_gradient_path (π := c') hB hB' t a x)
  simp only [sub_self, zero_smul, zero_add, one_smul] at h2
  have h3 := hasDerivAt_gradient_path (π := c t) hB hB' t a x
  refine (((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)).congr_deriv (by simp)
  have he : c s = r s + (s - t) • c' + c t := by simp only [r]; abel
  conv_lhs => rw [he, gradient_add_element P _ _ (hB' s), gradient_add_element P _ _ (hB' s),
    gradient_smul_element P _ _ (hB' s)]
  rfl

/-- **A path of perturbations with bounded derivative gives a path of gradients.** -/
theorem exists_isGradientPath_element (N : ℝ) : ∃ K : ℕ → ℝ, ∀ c c' : ℝ → P.Element,
    (∀ t, HasDerivAt c (c' t) t) → (∀ t, P.norm (c t) ≤ N ∧ P.norm (c' t) ≤ N) →
      IsGradientPath e (fun t A => P.gradient (c t) A) (fun t A => P.gradient (c' t) A)
        (fun t A b => P.gradientDeriv (c t) A b) K := by
  obtain ⟨S, hS⟩ := P.exists_norm_gradient_le
  obtain ⟨Z, hZ0, hZ⟩ := exists_sqMean_gradientDeriv_le P
  obtain ⟨G₁, hG₁0, hG₁⟩ := exists_formJet_one_gradient_le P
  obtain ⟨D₁, hD₁0, hD₁⟩ := exists_formJet_one_gradientDeriv_le P
  choose G hG0 hG using fun m => exists_formJet_gradient_le P (m := m + 2) (by omega)
  choose D hD0 hD using fun m => exists_formJet_gradientDeriv_le P (m := m + 2) (by omega)
  set n := |N|
  refine ⟨fun m => if m = 0 then (|S| + 2 * Z) * n else if m = 1 then (G₁ + D₁) * n else
    (G (m - 2) + D (m - 2)) * n, fun c c' hc hN => ?_⟩
  have hn : ∀ π : P.Element, 0 ≤ P.norm π := fun π =>
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hcn : ∀ t, P.norm (c t) ≤ n ∧ P.norm (c' t) ≤ n := fun t =>
    ⟨(hN t).1.trans (le_abs_self N), (hN t).2.trans (le_abs_self N)⟩
  refine ⟨fun m => ?_, fun t A hA => ⟨P.isConnection_gradient _ hA, P.isConnection_gradient _ hA⟩,
    fun t A b hA hb => isConnection_gradientDeriv P _ hA hb,
    fun B hB hB' t a x => hasDerivAt_gradient_element_path P (hc t) hB hB' a x,
    fun t A hA a x => ?_, fun t A hA => ?_, fun m hm t A hA => ?_, fun t A b hA hb => ?_,
    fun t A b hA hb => ?_, fun m hm t A b hA hb => ?_, fun t A b c' r hA hb hc' => by
      rw [gradientDeriv_add P _ hA (hb.smul r) hc', gradientDeriv_smul P _ hA hb]⟩
  · split_ifs
    · positivity
    · positivity
    · exact mul_nonneg (add_nonneg (hG0 _) (hD0 _)) (abs_nonneg _)
  · have h : ∀ π : P.Element, P.norm π ≤ n → ‖P.gradient π A a x‖ ≤ (|S| + 2 * Z) * n :=
      fun π hπ => (hS π A hA a x).trans ((mul_le_mul (le_abs_self S) hπ (hn π)
        (abs_nonneg S)).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg N)))
    simpa using ⟨h _ (hcn t).1, h _ (hcn t).2⟩
  · have h : ∀ π : P.Element, P.norm π ≤ n → formJet e 1 (P.gradient π A) ≤
        (G₁ + D₁) * n * (1 + √(formJet e 1 A * formJet e 2 A)) := fun π hπ =>
      (hG₁ π A hA).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right hD₁0) hπ (hn π) (by linarith)) (by positivity))
    simpa using ⟨h _ (hcn t).1, h _ (hcn t).2⟩
  · have h0 := hG0 (m - 2)
    have h0' := hD0 (m - 2)
    have h : ∀ π : P.Element, P.norm π ≤ n → formJet e m (P.gradient π A) ≤
        (G (m - 2) + D (m - 2)) * n * (1 + formJet e m A) ^ m := fun π hπ => by
      have h1 := hG (m - 2) π A hA
      rw [Nat.sub_add_cancel hm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right h0') hπ (hn π) (by linarith))
        (pow_nonneg (by linarith [formJet_nonneg (e := e) m A]) _))
    rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨h _ (hcn t).1, h _ (hcn t).2⟩
  · have hd := isConnection_gradientDeriv P (c t) hA hb
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (by simp; positivity) (formJet_nonneg _ _)) ?_
    refine ((formJet_zero_sq_le hd).1.trans (mul_le_mul_of_nonneg_left
      ((hZ _ A b hA hb).trans (mul_le_mul_of_nonneg_left (formJet_zero_sq_le hb).2
        (sq_nonneg _))) (by norm_num))).trans ?_
    simp only [if_pos]
    rw [mul_pow _ (formJet e 0 b), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc 3 * (Z * P.norm (c t)) ^ 2 ≤ (2 * Z * n) ^ 2 := by
          nlinarith [pow_le_pow_left₀ (mul_nonneg hZ0 (hn _))
            (mul_le_mul_of_nonneg_left (hcn t).1 hZ0) 2]
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg S]) (abs_nonneg N)) 2
  · refine (hD₁ _ A b hA hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Real.sqrt_nonneg _))
    simpa using mul_le_mul (le_add_of_nonneg_left hG₁0) (hcn t).1 (hn _) (by linarith)
  · have h1 := hD (m - 2) (c t) A b hA hb
    rw [Nat.sub_add_cancel hm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (by linarith [formJet_nonneg (e := e) m A]) _)) (formJet_nonneg _ _))
    rw [if_neg (by omega), if_neg (by omega)]
    exact mul_le_mul (le_add_of_nonneg_left (hG0 _)) (hcn t).1 (hn _)
      (add_nonneg (hG0 _) (hD0 _))

end Element

namespace IsGradientPath

variable {G G' H H' : ℝ → Form M → Form M} {D E : ℝ → Form M → Form M → Form M} {K L : ℕ → ℝ}

omit [T2Space M] in
/-- Sums of paths of gradients. -/
theorem add (h : IsGradientPath e G G' D K) (h' : IsGradientPath e H H' E L) :
    IsGradientPath e (fun t A => G t A + H t A) (fun t A => G' t A + H' t A)
      (fun t A b => D t A b + E t A b) fun m => K m + L m where
  nonneg m := add_nonneg (h.nonneg m) (h'.nonneg m)
  isConnection t A hA := ⟨(h.isConnection t A hA).1.add (h'.isConnection t A hA).1,
    (h.isConnection t A hA).2.add (h'.isConnection t A hA).2⟩
  isConnection_deriv t A b hA hb :=
    (h.isConnection_deriv t A b hA hb).add (h'.isConnection_deriv t A b hA hb)
  hasDerivAt B hB hB' t a x :=
    ((h.hasDerivAt B hB hB' t a x).fun_add (h'.hasDerivAt B hB hB' t a x)).congr_deriv
      (by simp only [Pi.add_apply]; abel)
  bound t A hA a x :=
    ⟨(norm_add_le _ _).trans (add_le_add (h.bound t A hA a x).1 (h'.bound t A hA a x).1),
      (norm_add_le _ _).trans (add_le_add (h.bound t A hA a x).2 (h'.bound t A hA a x).2)⟩
  jet_one t A hA := by
    constructor <;> rw [add_mul]
    · exact (formJet_add_le 1 (fun a => ((h.isConnection t A hA).1 a).1)
        fun a => ((h'.isConnection t A hA).1 a).1).trans
          (add_le_add (h.jet_one t A hA).1 (h'.jet_one t A hA).1)
    · exact (formJet_add_le 1 (fun a => ((h.isConnection t A hA).2 a).1)
        fun a => ((h'.isConnection t A hA).2 a).1).trans
          (add_le_add (h.jet_one t A hA).2 (h'.jet_one t A hA).2)
  jet m hm t A hA := by
    constructor <;> rw [add_mul]
    · exact (formJet_add_le m (fun a => ((h.isConnection t A hA).1 a).1)
        fun a => ((h'.isConnection t A hA).1 a).1).trans
          (add_le_add (h.jet m hm t A hA).1 (h'.jet m hm t A hA).1)
    · exact (formJet_add_le m (fun a => ((h.isConnection t A hA).2 a).1)
        fun a => ((h'.isConnection t A hA).2 a).1).trans
          (add_le_add (h.jet m hm t A hA).2 (h'.jet m hm t A hA).2)
  deriv_zero t A b hA hb := by
    rw [add_mul]
    exact (formJet_add_le 0 (fun a => (h.isConnection_deriv t A b hA hb a).1)
      fun a => (h'.isConnection_deriv t A b hA hb a).1).trans
        (add_le_add (h.deriv_zero t A b hA hb) (h'.deriv_zero t A b hA hb))
  deriv_one t A b hA hb := by
    rw [add_mul, add_mul]
    exact (formJet_add_le 1 (fun a => (h.isConnection_deriv t A b hA hb a).1)
      fun a => (h'.isConnection_deriv t A b hA hb a).1).trans
        (add_le_add (h.deriv_one t A b hA hb) (h'.deriv_one t A b hA hb))
  deriv_jet m hm t A b hA hb := by
    rw [add_mul, add_mul]
    exact (formJet_add_le m (fun a => (h.isConnection_deriv t A b hA hb a).1)
      fun a => (h'.isConnection_deriv t A b hA hb a).1).trans
        (add_le_add (h.deriv_jet m hm t A b hA hb) (h'.deriv_jet m hm t A b hA hb))
  deriv_linear t A b c r hA hb hc := by
    rw [h.deriv_linear t A b c r hA hb hc, h'.deriv_linear t A b c r hA hb hc, smul_add]
    abel

end IsGradientPath

omit [T2Space M] in
/-- **A path of gradients in another frame**, in the components of the first. -/
theorem exists_isGradientPath_frame (e f : OrientedFrame o) (K : ℕ → ℝ) :
    ∃ L : ℕ → ℝ, ∀ G G' D, IsGradientPath f G G' D K →
      IsGradientPath e (fun t A => matForm (cofactorField f e) (G t (matForm (e.transition f) A)))
        (fun t A => matForm (cofactorField f e) (G' t (matForm (e.transition f) A)))
        (fun t A b => matForm (cofactorField f e)
          (D t (matForm (e.transition f) A) (matForm (e.transition f) b))) L := by
  have hW : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => cofactorField f e x a b := fun a b => by
    simp only [cofactorField_apply]
    exact ((contMDiff_transition f e _ _).mul (contMDiff_transition f e _ _)).sub
      ((contMDiff_transition f e _ _).mul (contMDiff_transition f e _ _))
  choose U hU hU' using fun k => exists_jetNorm_frame_le f e (V := ℍ[ℝ]) k
  choose V hV hV' using fun k => exists_jetNorm_frame_le e f (V := ℍ[ℝ]) k
  choose W hW0 hW' using fun k => exists_formJet_const_matForm_le f hW k
  choose T hT0 hT' using fun k => exists_formJet_const_matForm_le e
    (contMDiff_transition e f) k
  obtain ⟨w, hw⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun a _ => continuous_finsetSum Finset.univ fun b _ =>
      (hW a b).continuous.abs).continuousOn
  set out := fun m => U m * W m
  set into := fun m => V m * T m
  refine ⟨fun m => (|w| + out m * (1 + (1 + into 1 + into 2 + into m) ^ m) ^ 2) *
    (1 + into 1 + into 2 + into m) * |K m|, fun G G' D h => ?_⟩
  have hsum : ∀ k (b : Form M), IsConnection b →
      formJet e k b ≤ U k * formJet f k b ∧ formJet f k b ≤ V k * formJet e k b := fun k b hb =>
    ⟨(Finset.sum_le_sum fun a _ => hU' k _ (hb a).1).trans_eq (Finset.mul_sum _ _ _).symm,
      (Finset.sum_le_sum fun a _ => hV' k _ (hb a).1).trans_eq (Finset.mul_sum _ _ _).symm⟩
  have hin : ∀ k A, IsConnection A →
      formJet f k (matForm (e.transition f) A) ≤ into k * formJet e k A := fun k A hA => by
    rw [mul_assoc]
    exact ((hsum k _ (isConnection_matForm e f hA)).2).trans
      (mul_le_mul_of_nonneg_left (hT' k A hA) (hV k))
  have hout : ∀ k Z, IsConnection Z →
      formJet e k (matForm (cofactorField f e) Z) ≤ out k * formJet f k Z := fun k Z hZ => by
    rw [mul_assoc]
    exact ((hsum k _ (isConnection_matForm_cofactor f e hZ)).1).trans
      (mul_le_mul_of_nonneg_left (hW' k Z hZ) (hU k))
  have hinto : ∀ k, 0 ≤ into k := fun k => mul_nonneg (hV k) (hT0 k)
  have hout0 : ∀ k, 0 ≤ out k := fun k => mul_nonneg (hU k) (hW0 k)
  have hK := h.nonneg
  -- the factor of each order
  set I := fun m => 1 + into 1 + into 2 + into m
  have hI : ∀ m, 1 ≤ I m := fun m => by
    simp only [I]; linarith [hinto 1, hinto 2, hinto m]
  have hbig : ∀ m (X : ℝ), 0 ≤ X → X ≤ (1 + I m ^ m) ^ 2 * I m →
      out m * K m * X ≤ (|w| + out m * (1 + I m ^ m) ^ 2) * I m * |K m| := fun m X _ hX => by
    rw [abs_of_nonneg (hK m)]
    refine (mul_le_mul_of_nonneg_left hX (mul_nonneg (hout0 m) (hK m))).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg w) (zero_le_one.trans (hI m))) (hK m)]
  have hpow : ∀ m A, IsConnection A → (1 + formJet f m (matForm (e.transition f) A)) ^ m ≤
      I m ^ m * (1 + formJet e m A) ^ m := fun m A hA => by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by linarith [formJet_nonneg (e := f) m (matForm (e.transition f) A)])
      ?_ m
    have := formJet_nonneg (e := e) m A
    nlinarith [hin m A hA, hinto 1, hinto 2, hinto m]
  have hroot : ∀ A, IsConnection A →
      √(formJet f 1 (matForm (e.transition f) A) * formJet f 2 (matForm (e.transition f) A)) ≤
        (1 + into 1 + into 2) * √(formJet e 1 A * formJet e 2 A) := fun A hA => by
    have h1 := formJet_nonneg (e := e) 1 A
    have h2 := formJet_nonneg (e := e) 2 A
    refine sqrt_mul_le_mul_sqrt (by linarith [hinto 1, hinto 2]) h1 (formJet_nonneg _ _)
      ((hin 1 A hA).trans ?_) ((hin 2 A hA).trans ?_) <;>
    exact mul_le_mul_of_nonneg_right (by linarith [hinto 1, hinto 2]) ‹_›
  have hmat : ∀ (Z : Form M), IsConnection Z → (∀ a x, ‖Z a x‖ ≤ K 0) → ∀ a x,
      ‖matForm (cofactorField f e) Z a x‖ ≤
        (|w| + out 0 * (1 + I 0 ^ 0) ^ 2) * I 0 * |K 0| := fun Z _ hZ a x => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (add_nonneg (abs_nonneg w) (mul_nonneg (hout0 0) (sq_nonneg _))) (hI 0)) (abs_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (hout0 0) (sq_nonneg _))) (abs_nonneg _))
    calc ‖matForm (cofactorField f e) Z a x‖
        ≤ ∑ b, |cofactorField f e x a b| * |K 0| := by
          refine norm_sum_le_of_le _ fun b _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hZ b x).trans (le_abs_self _)) (abs_nonneg _)
      _ ≤ |w| * |K 0| := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ ((hw x trivial).trans (le_abs_self w)))
            (abs_nonneg _)
          rw [Real.norm_of_nonneg (by positivity)]
          exact Finset.single_le_sum (f := fun a => ∑ b, |cofactorField f e x a b|)
            (fun a _ => by positivity) (Finset.mem_univ a)
  have hs := fun {A : Form M} (hA : IsConnection A) => isConnection_matForm e f hA
  refine ⟨fun m => mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg w)
      (mul_nonneg (hout0 m) (sq_nonneg _))) (zero_le_one.trans (hI m))) (abs_nonneg _),
    fun t A hA => ⟨isConnection_matForm_cofactor f e (h.isConnection t _ (hs hA)).1,
      isConnection_matForm_cofactor f e (h.isConnection t _ (hs hA)).2⟩,
    fun t A b hA hb =>
      isConnection_matForm_cofactor f e (h.isConnection_deriv t _ _ (hs hA) (hs hb)),
    fun B hB hB' t a x => ?_, fun t A hA a x => ?_, fun t A hA => ?_, fun m hm t A hA => ?_,
    fun t A b hA hb => ?_, fun t A b hA hb => ?_, fun m hm t A b hA hb => ?_,
    fun t A b c r hA hb hc => ?_⟩
  · have hB₁ : IsSmoothPath fun s => matForm (e.transition f) (B s) := fun a =>
      contMDiff_finsetSum fun b _ => ((contMDiff_transition e f a b).comp contMDiff_snd).smul (hB b)
    have hv : formVelocity (fun s => matForm (e.transition f) (B s)) t =
        matForm (e.transition f) (formVelocity B t) := funext fun i => funext fun y =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
        (hasDerivAt_formVelocity hB t b y).fun_const_smul (e.transition f y i b)).deriv
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      ((h.hasDerivAt _ hB₁ (fun s => hs (hB' s)) t b x).fun_const_smul
        (cofactorField f e x a b)))).congr_deriv ?_
    simp only [matForm, smul_add, Finset.sum_add_distrib, hv]
  · exact ⟨hmat _ (h.isConnection t _ (hs hA)).1 (fun a x => (h.bound t _ (hs hA) a x).1) a x,
      hmat _ (h.isConnection t _ (hs hA)).2 (fun a x => (h.bound t _ (hs hA) a x).2) a x⟩
  · have key : ∀ Z, IsConnection Z → formJet f 1 Z ≤ K 1 *
        (1 + √(formJet f 1 (matForm (e.transition f) A) *
          formJet f 2 (matForm (e.transition f) A))) →
        formJet e 1 (matForm (cofactorField f e) Z) ≤
          (|w| + out 1 * (1 + I 1 ^ 1) ^ 2) * I 1 * |K 1| *
            (1 + √(formJet e 1 A * formJet e 2 A)) := fun Z hZ hb => by
      refine ((hout 1 Z hZ).trans (mul_le_mul_of_nonneg_left hb (hout0 1))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (hbig 1 (I 1) (zero_le_one.trans (hI 1)) ?_) (by positivity))
      · rw [← mul_assoc, mul_assoc (out 1 * K 1)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hout0 1) (hK 1))
        nlinarith [hroot A hA, hinto 1, hinto 2, hI 1,
          Real.sqrt_nonneg (formJet e 1 A * formJet e 2 A)]
      · exact le_mul_of_one_le_left (zero_le_one.trans (hI 1)) (by nlinarith [hI 1])
    exact ⟨key _ (h.isConnection t _ (hs hA)).1 (h.jet_one t _ (hs hA)).1,
      key _ (h.isConnection t _ (hs hA)).2 (h.jet_one t _ (hs hA)).2⟩
  · have key : ∀ Z, IsConnection Z → formJet f m Z ≤
        K m * (1 + formJet f m (matForm (e.transition f) A)) ^ m →
        formJet e m (matForm (cofactorField f e) Z) ≤
          (|w| + out m * (1 + I m ^ m) ^ 2) * I m * |K m| * (1 + formJet e m A) ^ m :=
      fun Z hZ hb => by
      refine ((hout m Z hZ).trans (mul_le_mul_of_nonneg_left (hb.trans
        (mul_le_mul_of_nonneg_left (hpow m A hA) (hK m))) (hout0 m))).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (hbig m _ (pow_nonneg (zero_le_one.trans (hI m)) m) ?_)
        (pow_nonneg (by linarith [formJet_nonneg (e := e) m A]) _)
      nlinarith [hI m, one_le_pow₀ (n := m) (hI m)]
    exact ⟨key _ (h.isConnection t _ (hs hA)).1 (h.jet m hm t _ (hs hA)).1,
      key _ (h.isConnection t _ (hs hA)).2 (h.jet m hm t _ (hs hA)).2⟩
  · refine ((hout 0 _ (h.isConnection_deriv t _ _ (hs hA) (hs hb))).trans
      (mul_le_mul_of_nonneg_left ((h.deriv_zero t _ _ (hs hA) (hs hb)).trans
        (mul_le_mul_of_nonneg_left (hin 0 b hb) (hK 0))) (hout0 0))).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hbig 0 _ (hinto 0) ?_) (formJet_nonneg _ _)
    simp only [I, pow_zero]
    nlinarith [hinto 0, hinto 1, hinto 2]
  · refine ((hout 1 _ (h.isConnection_deriv t _ _ (hs hA) (hs hb))).trans
      (mul_le_mul_of_nonneg_left (h.deriv_one t _ _ (hs hA) (hs hb)) (hout0 1))).trans ?_
    set a := √(formJet e 1 A * formJet e 2 A)
    set c := √(formJet e 1 b * formJet e 2 b)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have h1 : 1 + √(formJet f 1 (matForm (e.transition f) A) *
        formJet f 2 (matForm (e.transition f) A)) ≤ I 1 * (1 + a) := by
      nlinarith [hroot A hA, hinto 1, hinto 2, hI 1]
    have h2 : √(formJet f 1 (matForm (e.transition f) b) *
        formJet f 2 (matForm (e.transition f) b)) ≤ I 1 * c :=
      (hroot b hb).trans (mul_le_mul_of_nonneg_right
        (by simp only [I]; linarith [hinto 1]) hc)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hbig 1 (I 1 * I 1) (mul_self_nonneg _) ?_) (by positivity)) hc)
    · rw [← mul_assoc, ← mul_assoc, show out 1 * K 1 * (I 1 * I 1) * (1 + a) * c =
        out 1 * K 1 * (I 1 * (1 + a)) * (I 1 * c) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (mul_nonneg (hout0 1) (hK 1))) h2
        (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (hout0 1) (hK 1))
          (mul_nonneg (zero_le_one.trans (hI 1)) (by linarith)))
    · nlinarith [hI 1]
  · refine ((hout m _ (h.isConnection_deriv t _ _ (hs hA) (hs hb))).trans
      (mul_le_mul_of_nonneg_left ((h.deriv_jet m hm t _ _ (hs hA) (hs hb)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hpow m A hA) (hK m)) (hin m b hb)
          (formJet_nonneg _ _) (mul_nonneg (hK m) (mul_nonneg
            (pow_nonneg (zero_le_one.trans (hI m)) _)
            (pow_nonneg (by linarith [formJet_nonneg (e := e) m A]) _))))) (hout0 m))).trans ?_
    rw [show out m * (K m * (I m ^ m * (1 + formJet e m A) ^ m) * (into m * formJet e m b)) =
      out m * K m * (I m ^ m * into m) * (1 + formJet e m A) ^ m * formJet e m b by ring]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hbig m _ (mul_nonneg (pow_nonneg (zero_le_one.trans (hI m)) _) (hinto m)) ?_)
      (pow_nonneg (by linarith [formJet_nonneg (e := e) m A]) _)) (formJet_nonneg _ _)
    refine mul_le_mul ?_ (by simp only [I]; linarith [hinto 1, hinto 2]) (hinto m) (sq_nonneg _)
    nlinarith [one_le_pow₀ (n := m) (hI m)]
  · rw [show matForm (e.transition f) (r • b + c) =
        r • matForm (e.transition f) b + matForm (e.transition f) c from funext fun a => funext
          fun x => by
            simp [matForm, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r],
      h.deriv_linear t _ _ _ r (hs hA) (hs hb) (hs hc)]
    funext a x
    simp [matForm, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r]

section Moving

variable {e' : OrientedFrame o} (P : PerturbationFamily e) (P' : PerturbationFamily e')

/-- The gradients are those of two paths of perturbations, the second moved to the components of
the first frame, with all derivatives in time bounded by `N`. -/
def IsMovingGradient (N : ℕ → ℝ) (G : ℝ → Form M → Form M) : Prop :=
  ∃ (η : ℝ → P.Element) (η' : ℝ → P'.Element), ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ η' ∧
    (∀ k t, ‖iteratedDeriv k η t‖ ≤ N k ∧ ‖iteratedDeriv k η' t‖ ≤ N k) ∧
    ∀ t A, IsConnection A → G t A = P.gradient (η t) A +
      matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') A))

/-- **Moving gradients are paths of gradients**, with constants depending on the bounds alone. -/
theorem exists_isGradientPath_moving (N : ℕ → ℝ) : ∃ K, ∀ G, IsMovingGradient P P' N G →
    ∃ G' D, IsGradientPath e G G' D K := by
  obtain ⟨K, hK⟩ := exists_isGradientPath_element P (max (N 0) (N 1))
  obtain ⟨K', hK'⟩ := exists_isGradientPath_element P' (max (N 0) (N 1))
  obtain ⟨L, hL⟩ := exists_isGradientPath_frame e e' K'
  refine ⟨fun m => K m + L m, fun G hG => ?_⟩
  obtain ⟨η, η', hη, hη', hN, hG⟩ := hG
  have h1 := hK η (deriv η) (fun t => (hη.differentiable (by simp) t).hasDerivAt) fun t =>
    ⟨((hN 0 t).1.trans (le_max_left _ _) :), by
      rw [← iteratedDeriv_one]
      exact (hN 1 t).1.trans (le_max_right _ _)⟩
  have h2 := hL _ _ _ (hK' η' (deriv η') (fun t => (hη'.differentiable (by simp) t).hasDerivAt)
    fun t => ⟨((hN 0 t).2.trans (le_max_left _ _) :), by
      rw [← iteratedDeriv_one]
      exact (hN 1 t).2.trans (le_max_right _ _)⟩)
  have h := h1.add h2
  refine ⟨_, _, { h with
    isConnection := fun t A hA => ⟨?_, (h.isConnection t A hA).2⟩
    hasDerivAt := fun B hB hB' t a x => ?_
    bound := fun t A hA a x => ⟨?_, (h.bound t A hA a x).2⟩
    jet_one := fun t A hA => ⟨?_, (h.jet_one t A hA).2⟩
    jet := fun m hm t A hA => ⟨?_, (h.jet m hm t A hA).2⟩ }⟩
  · rw [hG t A hA]; exact (h.isConnection t A hA).1
  · exact (h.hasDerivAt B hB hB' t a x).congr_of_eventuallyEq
      (Eventually.of_forall fun s => congrFun (congrFun (hG s (B s) (hB' s)) a) x)
  · rw [hG t A hA]; exact (h.bound t A hA a x).1
  · rw [hG t A hA]; exact (h.jet_one t A hA).1
  · rw [hG t A hA]; exact (h.jet m hm t A hA).1

end Moving

end FarTopology.InstantonClosed

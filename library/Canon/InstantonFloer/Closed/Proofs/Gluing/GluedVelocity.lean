/-
The curvature and gradient term along corrected spliced paths.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenSplice
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBochner

/-!
# The rate along glued points

The curvature and gradient term of interpolating data is Lipschitz in the first derivatives and
covariant.  Along the spliced paths of a broken solution it decays about the two centres, so it
does along their corrections with decaying forms and along the transforms of these: it lies below
a rate whose primitive takes values in an interval independent of the length, as does the velocity
of the frames.

* `FarTopology.InstantonClosed.exists_norm_moverForm_leftPreglue_le`,
  `FarTopology.InstantonClosed.exists_norm_moverForm_rightPreglue_le`: the decay.
* `FarTopology.InstantonClosed.exists_rate_corrected_before`,
  `FarTopology.InstantonClosed.exists_rate_corrected_after`: the rates.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The curvature and gradient term is covariant** where the gradients are. -/
theorem moverForm_gaugeTransform {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    (t : ℝ) {A : Form M} (hA : IsConnection A) :
    moverForm e F G t (gaugeTransform (F t) g A) =
      fun a x => star (g x) * moverForm e F G t A a x * g x := by
  funext a x
  simp only [moverForm, Pi.add_apply, starCurvature_gaugeTransform (F t) hg hA,
    pathGradient_gaugeTransform hG t hA, mul_add, add_mul]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] {e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [T2Space M] in
/-- The velocity of the frames of interpolating data decays at every rate. -/
theorem exists_abs_frameVelocity_le (δ : ℝ) : ∃ V : ℝ, 0 ≤ V ∧
    ∀ t x i j, |pathVelocity e H.frame t x i j| ≤ V * Real.exp (-δ * |t|) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_pathVelocity_homotopy_le H
  refine ⟨C * Real.exp |δ|, by positivity, fun t x i j => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [mul_assoc, ← Real.exp_add]
    refine (hC t x i j).trans (le_mul_of_one_le_right hC0 ?_)
    refine Real.one_le_exp ?_
    rw [abs_of_nonneg ht.1]
    nlinarith [le_abs_self δ, ht.1, ht.2, abs_nonneg δ]
  · have h0 : pathVelocity e H.frame t = fun _ => 0 := frameVelocity_eq_zero_of_notMem H ht
    rw [congrFun h0 x]
    simp only [Matrix.zero_apply, abs_zero]
    positivity

/-- **The curvature and gradient term is Lipschitz** in the first derivatives, with a factor
linear in the size. -/
theorem exists_norm_moverForm_add_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t (A b : Form M) (R r : ℝ),
    IsConnection A → IsConnection b → 0 < r → (∀ a x, ‖A a x‖ ≤ R) →
    (∀ a x, ‖b a x‖ ≤ r ∧ ∀ c, ‖e.deriv c (b a) x‖ ≤ r) → ∀ a x,
      ‖moverForm e H.frame H.baseGradient t (A + b) a x -
        moverForm e H.frame H.baseGradient t A a x‖ ≤ C * (1 + |R| + r) * r := by
  obtain ⟨L, hL0, hL⟩ := exists_isBoundedGradient H
  obtain ⟨S, hS0, hS⟩ := exists_isFramePathBounded_homotopy H
  refine ⟨9 * S + 6 + 3 * S * (L * (3 * S + 1)), by positivity,
    fun t A b R r hA hb hr hAR hbr a x => ?_⟩
  have hd : ∀ c i, ‖(H.frame t).deriv c (b i) x‖ ≤ 3 * S * r := fun c i => by
    rw [deriv_eq_sum_transition e (H.frame t)]
    refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq
      (show ∑ _k : Fin 3, S * r = 3 * S * r by simp; ring)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hS.entries t x c k).1 ((hbr i x).2 k) (norm_nonneg _) hS0
  have hlie : ∀ {u v : ℍ[ℝ]} {c d : ℝ}, ‖u‖ ≤ c → ‖v‖ ≤ d → 0 ≤ c → ‖⁅u, v⁆‖ ≤ 2 * (c * d) :=
    fun {u v c d} hu hv hc => by
      rw [Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul hu hv (norm_nonneg _) hc]
  have hcurv : ‖starCurvature (H.frame t) (A + b) a x - starCurvature (H.frame t) A a x‖ ≤
      (9 * S + 6) * (1 + |R| + r) * r := by
    rw [starCurvature_add_sub hA hb]
    have hR : ∀ i, ‖A i x‖ ≤ |R| := fun i => (hAR i x).trans (le_abs_self R)
    have hsum : ‖∑ k, Manifold.structureFunction (H.frame t).isFrame (a + 1) (a + 2) k x •
        b k x‖ ≤ 3 * S * r :=
      (norm_sum_le_of_le _ fun k _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hS.frame t (a + 1) (a + 2) k a x).1 (hbr k x).1 (norm_nonneg _)
          hS0).trans_eq (show ∑ _k : Fin 3, S * r = 3 * S * r by simp; ring)
    refine (norm_add_le _ _).trans (le_trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hd _ _) (hd _ _))) hsum))
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (hlie (hR _) (hbr _ x).1 (abs_nonneg R))
        (hlie (hbr _ x).1 (hR _) hr.le)))
        (hlie (hbr _ x).1 (hbr _ x).1 hr.le)))) ?_)
    nlinarith [abs_nonneg R, mul_nonneg hS0 (mul_nonneg hr.le (abs_nonneg R)),
      mul_nonneg hS0 (mul_nonneg hr.le hr.le), mul_pos hr hr]
  have hgrad : ‖pathGradient e H.frame H.baseGradient t (A + b) a x -
      pathGradient e H.frame H.baseGradient t A a x‖ ≤ 3 * S * (L * (3 * S + 1)) * r := by
    simp only [pathGradient_eq, matForm_add]
    set T := (H.frame t).transition e
    have hT : ∀ i y, ‖matForm T b i y‖ ≤ (3 * S + 1) * r := fun i y =>
      ((norm_matForm_le (fun k l => (hS.entries t y k l).2.1) b i).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hbr k y).1) hS0)).trans
          (by simp; nlinarith)
    have hlip : ∀ i y, ‖H.baseGradient t (matForm T A + matForm T b) i y -
        H.baseGradient t (matForm T A) i y‖ ≤ L * (3 * S + 1) * r := fun i y => by
      refine (hL.lipschitz t t _ _ _ (isConnection_matForm (H.frame t) e hA)
        (isConnection_matForm (H.frame t) e hb) (by positivity) hT i y).trans_eq ?_
      simp; ring
    rw [show matForm (cofactorField e (H.frame t)) (H.baseGradient t (matForm T A + matForm T b))
        a x - matForm (cofactorField e (H.frame t)) (H.baseGradient t (matForm T A)) a x =
        matForm (cofactorField e (H.frame t)) (H.baseGradient t (matForm T A + matForm T b) -
          H.baseGradient t (matForm T A)) a x by
      simp [matForm, smul_sub, Finset.sum_sub_distrib]]
    exact ((norm_matForm_le (fun k l => (hS.entries t x k l).2.2.1) _ a).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hlip k x) hS0)).trans_eq
        (by simp; ring)
  simp only [moverForm, Pi.add_apply, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hcurv hgrad).trans ?_)
  nlinarith [mul_nonneg (show 0 ≤ 3 * S * (L * (3 * S + 1)) by positivity)
    (mul_nonneg hr.le (add_nonneg (abs_nonneg R) hr.le))]

/-- **The term along corrected transformed paths.**  If it decays about two centres along paths
of bounded size, it does along their corrections with decaying forms and their transforms, with
one constant. -/
theorem exists_norm_moverForm_corrected_le (C L₀ ρ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℝ) (A b : ℝ → Form M) (u : ℝ → M → ℍ[ℝ]),
      (∀ t, IsConnection (A t)) → (∀ t, IsConnection (b t)) → (∀ t, u t ∈ gaugeGroup M) →
      (∀ t a x, ‖A t a x‖ ≤ L₀) →
      (∀ t a x, ‖moverForm e H.frame H.baseGradient t (A t) a x‖ ≤
        C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + c|))) →
      (∀ t a x, ‖b t a x‖ ≤ ρ * Real.exp (-δ * |t|) ∧
        ∀ k, ‖e.deriv k (b t a) x‖ ≤ ρ * Real.exp (-δ * |t|)) →
      ∀ t a x, ‖moverForm e H.frame H.baseGradient t
          (gaugeTransform (H.frame t) (u t) (A t + b t)) a x‖ ≤
        K * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + c|)) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_moverForm_add_sub_le H
  refine ⟨|C| + L * (1 + |L₀| + (|ρ| + 1)) * (|ρ| + 1), by positivity,
    fun c A b u hA hb hu hsz hmv hbd t a x => ?_⟩
  rw [moverForm_gaugeTransform (hu t)
    (fun s B hB => baseGradient_gaugeTransform H (hu t) s hB) t ((hA t).add (hb t)),
    norm_star_mul_mul (hu t)]
  set E := Real.exp (-δ * |t|)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hδ (abs_nonneg t)])
  have hρ : ρ * E ≤ (|ρ| + 1) * E :=
    mul_le_mul_of_nonneg_right ((le_abs_self ρ).trans (le_add_of_nonneg_right zero_le_one)) hE.le
  refine (norm_le_norm_add_norm_sub' _ (moverForm e H.frame H.baseGradient t (A t) a x)).trans ?_
  refine (add_le_add ((hmv t a x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity))) (hL t (A t) (b t) L₀ ((|ρ| + 1) * E) (hA t) (hb t) (by positivity) (hsz t)
    (fun i y => ⟨(hbd t i y).1.trans hρ, fun k => ((hbd t i y).2 k).trans hρ⟩) a x)).trans ?_
  rw [add_mul |C|, ← mul_assoc (L * _)]
  refine add_le_add_right (mul_le_mul ?_ (le_add_of_nonneg_right (Real.exp_pos _).le) hE.le
    (by positivity)) _
  gcongr
  exact mul_le_of_le_one_right (by positivity) hE1

omit [T2Space M] in
/-- **The term along spliced paths.**  If the field along spliced paths of bounded size is up to a
small error in the neck their velocity, which decays about two centres, so does the term. -/
theorem exists_norm_moverForm_spliced_le {η : Form M} {L L' : ℝ → Form M} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {δ₁ δ₂ K₁ C₂ L₀ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hC₂ : 0 ≤ C₂)
    (hK₁ : 0 ≤ K₁)
    (hsz : ∀ T t i x, ‖preglue η L L' T (t + σ * T) i x‖ ≤ L₀)
    (hv : ∀ T, 1 ≤ T → ∀ t i x, ‖formVelocity (fun s => preglue η L L' T s) t i x‖ ≤
      K₁ * (Real.exp (-δ₁ * |t + T|) + Real.exp (-δ₁ * |t - T|)))
    (hdef : ∀ T, 3 ≤ T → ∀ t a x, ‖deriv (fun s => preglue η L L' T (s + σ * T) a x) t -
      pathField e H.frame H.baseGradient t (preglue η L L' T (t + σ * T)) a x‖ ≤
        C₂ * Real.exp (-δ₂ * T))
    (hexact : ∀ T, 3 ≤ T → ∀ t, 1 < |t + σ * T| → ∀ a x,
      deriv (fun s => preglue η L L' T (s + σ * T) a x) t =
        pathField e H.frame H.baseGradient t (preglue η L L' T (t + σ * T)) a x) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ T, 3 ≤ T → ∀ t a x,
      ‖moverForm e H.frame H.baseGradient t (preglue η L L' T (t + σ * T)) a x‖ ≤
        C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * T|)) := by
  set δ := min δ₁ δ₂
  obtain ⟨V, hV0, hV⟩ := exists_abs_frameVelocity_le H δ
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨K₁ + C₂ * Real.exp δ + V * (3 * |L₀|), δ, by positivity, hδ,
    fun T hT t a x => ?_⟩
  set P := preglue η L L' T (t + σ * T)
  set D := deriv (fun s => preglue η L L' T (s + σ * T) a x) t
  set E := Real.exp (-δ * |t|)
  set E' := Real.exp (-δ * |t + 2 * σ * T|)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE' : 0 ≤ E' := (Real.exp_pos _).le
  have hcomp : ∀ r : ℝ, Real.exp (-δ₁ * |r|) ≤ Real.exp (-δ * |r|) := fun r =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg r))
  have hD : ‖D‖ ≤ K₁ * (E + E') := by
    show ‖deriv (fun s => preglue η L L' T (s + σ * T) a x) t‖ ≤ _
    rw [deriv_comp_add_const (fun s => preglue η L L' T s a x)]
    refine (hv T (by linarith) _ a x).trans (mul_le_mul_of_nonneg_left
      ((add_le_add (hcomp _) (hcomp _)).trans (le_of_eq ?_)) hK₁)
    rcases hσ with rfl | rfl <;> simp only [E, E'] <;> ring_nf
  have hfield : ‖pathField e H.frame H.baseGradient t P a x - D‖ ≤ C₂ * Real.exp δ * E := by
    rcases lt_or_ge 1 |t + σ * T| with ht | ht
    · rw [← hexact T hT t ht a x, sub_self, norm_zero]
      positivity
    · rw [norm_sub_rev]
      refine (hdef T hT t a x).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂
      have ht' : |t| ≤ T + 1 := by
        rcases hσ with rfl | rfl <;> rw [abs_le] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]
      nlinarith [min_le_right δ₁ δ₂]
  have hvel : ‖matForm (pathVelocity e H.frame t) P a x‖ ≤ V * (3 * |L₀|) * E :=
    ((norm_matForm_le (hV t x) P a).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun b _ => (hsz T t b x).trans (le_abs_self L₀)) (by positivity))).trans_eq
        (by simp [E]; ring)
  have heq : moverForm e H.frame H.baseGradient t P a x =
      pathField e H.frame H.baseGradient t P a x - D + D -
        matForm (pathVelocity e H.frame t) P a x := by
    simp only [moverForm, pathField, Pi.add_apply]
    abel
  rw [heq, add_mul, add_mul, add_comm (K₁ * (E + E'))]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hfield.trans ?_) hD)) (hvel.trans ?_)) <;>
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE') (by positivity)

/-- The rate and its primitive, from the decay along spliced paths of bounded size. -/
theorem exists_rate_corrected {A : ℝ → ℝ → Form M} {C L₀ δ δ₀ σ : ℝ} (hδ : 0 < δ)
    (hδ₀ : 0 < δ₀) (ρ : ℝ) (hA : ∀ T t, IsConnection (A T t))
    (hsz : ∀ T t a x, ‖A T t a x‖ ≤ L₀) (hC : 0 ≤ C)
    (hmv : ∀ T, 3 ≤ T → ∀ t a x, ‖moverForm e H.frame H.baseGradient t (A T t) a x‖ ≤
      C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * σ * T|))) :
    ∃ K : ℝ, ∀ T, 3 ≤ T → ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      (∀ t x i j, |pathVelocity e H.frame t x i j| ≤ ν t) ∧
      ∀ (b : ℝ → Form M) (u : ℝ → M → ℍ[ℝ]), (∀ t, IsConnection (b t)) →
        (∀ t, u t ∈ gaugeGroup M) →
        (∀ t a x, ‖b t a x‖ ≤ ρ * Real.exp (-δ₀ * |t|) ∧
          ∀ k, ‖e.deriv k (b t a) x‖ ≤ ρ * Real.exp (-δ₀ * |t|)) →
        ∀ t a x, ‖moverForm e H.frame H.baseGradient t
          (gaugeTransform (H.frame t) (u t) (A T t + b t)) a x‖ ≤ ν t := by
  set d := min δ δ₀
  have hd : 0 < d := lt_min hδ hδ₀
  have hmono : ∀ {k : ℝ}, d ≤ k → ∀ r : ℝ, Real.exp (-k * |r|) ≤ Real.exp (-d * |r|) :=
    fun hk r => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg r))
  obtain ⟨V, hV0, hV⟩ := exists_abs_frameVelocity_le H d
  obtain ⟨K, hK0, hK⟩ := exists_norm_moverForm_corrected_le H C L₀ |ρ| hd.le
  obtain ⟨Kν, hν⟩ := exists_primitive_bound_two_centres hd (add_nonneg hV0 hK0)
  refine ⟨Kν, fun T hT => ?_⟩
  obtain ⟨ν, n, h1, h2, h3, h4, h5⟩ := hν (2 * σ * T)
  refine ⟨ν, n, h1, h2, h3, h4, fun t x i j => ?_, fun b u hb hu hbd t a x => ?_⟩
  · exact (hV t x i j).trans ((mul_le_mul (le_add_of_nonneg_right hK0)
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
      (add_nonneg hV0 hK0)).trans (h5 t))
  refine (hK (2 * σ * T) (A T) b u (hA T) hb hu (hsz T) (fun s c y => ?_) (fun s c y => ?_)
    t a x).trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hV0) (by positivity)).trans
      (h5 t))
  · exact (hmv T hT s c y).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hmono (min_le_left _ _) _) (hmono (min_le_left _ _) _)) hC)
  · have hle : ∀ {v : ℝ}, v ≤ ρ * Real.exp (-δ₀ * |s|) → v ≤ |ρ| * Real.exp (-d * |s|) :=
      fun hv => hv.trans (mul_le_mul (le_abs_self ρ) (hmono (min_le_right _ _) _)
        (Real.exp_pos _).le (abs_nonneg ρ))
    exact ⟨hle (hbd s c y).1, fun k => hle ((hbd s c y).2 k)⟩

variable {α η γ : Form M} {A L : ℝ → Form M}

omit [T2Space M] in
/-- **The term along a trajectory spliced to a solution** decays about the two centres. -/
theorem exists_norm_moverForm_leftPreglue_le (hα : IsConnection α) (hη : η ∈ criticalSet P π)
    (hγ : IsConnection γ) (hA : IsFlowLine P π α η A) (hL : H.IsFlowLine η γ L) :
    ∃ C δ L₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧ (∀ T t a x, ‖preglue η A L T (t + T) a x‖ ≤ L₀) ∧
      ∀ T, 3 ≤ T → ∀ t a x, ‖moverForm e H.frame H.baseGradient t (preglue η A L T (t + T)) a x‖ ≤
        C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + 2 * T|)) := by
  have hη' : IsConnection η := hη.1
  have hpA : IsEndPath e α η A := isEndPath_of_isFlowLine hA
  have hpL : IsEndPath e η γ L := ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
  obtain ⟨P₀, L₀, -, -, hsz, -, -⟩ := exists_splicedFamily hα hη' hη' hγ hη' hpA hpL 1
  obtain ⟨δ₁, hδ₁, K₁, hK₁, hv⟩ := exists_velocity_preglue_le hpA hpL
  obtain ⟨C₂, δ₂, hδ₂, hdef⟩ := exists_norm_leftPreglue_defect_le H hη hA hL
  obtain ⟨C, δ, hC, hδ, hmv⟩ := exists_norm_moverForm_spliced_le H (Or.inl rfl) hδ₁ hδ₂
    (abs_nonneg C₂) hK₁ hsz hv
    (fun T hT t a x => by
      simp only [one_mul]
      exact (hdef T hT t a x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le))
    (fun T hT t ht a x => by
      simp only [one_mul] at ht ⊢
      rw [pathField_homotopy, deriv_comp_add_const (f := fun s => preglue η A L T s a x)]
      rcases lt_abs.1 ht with ht | ht
      · rw [Filter.EventuallyEq.deriv_eq (f := fun s => L (s - T) a x)
          ((eventually_gt_nhds ht).mono fun s hs => by simp only [preglue_of_ge η A L T hs.le]),
          deriv_comp_sub_const (f := fun s => L s a x), add_sub_cancel_right,
          preglue_of_ge η A L T ht.le, add_sub_cancel_right, hL.2.2.1 t a x]
      · rw [flowField_of_neg H (by linarith), Filter.EventuallyEq.deriv_eq
            (f := fun s => A (s + T) a x)
            ((eventually_lt_nhds (show t + T < -1 by linarith)).mono fun s hs => by
              simp only [preglue_of_le η A L T hs.le]),
          deriv_comp_add_const (f := fun s => A s a x),
          preglue_of_le η A L T (show t + T ≤ -1 by linarith), hA.2.2.1 (t + T + T) a x])
  simp only [one_mul] at hsz hmv
  exact ⟨C, δ, L₀, hC, hδ, hsz, fun T hT t a x => by simpa using hmv T hT t a x⟩

omit [T2Space M] in
/-- **The term along a solution spliced to a trajectory** decays about the two centres. -/
theorem exists_norm_moverForm_rightPreglue_le (hα : IsConnection α) (hη : η ∈ criticalSet P' π')
    (hγ : IsConnection γ) (hL : H.IsFlowLine α η L) (hA : IsFlowLine P' π' η γ A) :
    ∃ C δ L₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧ (∀ T t a x, ‖preglue η L A T (t - T) a x‖ ≤ L₀) ∧
      ∀ T, 3 ≤ T → ∀ t a x, ‖moverForm e H.frame H.baseGradient t (preglue η L A T (t - T)) a x‖ ≤
        C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - 2 * T|)) := by
  have hη' : IsConnection η := hη.1
  have hpL : IsEndPath e α η L := ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hpA : IsEndPath e η γ A := ⟨hA.1, hA.2.1, isExpSmall_frame e hA.2.1 hη' hA.2.2.2.1,
    isExpSmall_frame e hA.2.1 hγ hA.2.2.2.2⟩
  obtain ⟨P₀, L₀, -, -, hsz, -, -⟩ := exists_splicedFamily hα hη' hη' hγ hη' hpL hpA (-1)
  obtain ⟨δ₁, hδ₁, K₁, hK₁, hv⟩ := exists_velocity_preglue_le hpL hpA
  obtain ⟨C₂, δ₂, hδ₂, hdef⟩ := exists_norm_rightPreglue_defect_le H hη hL hA
  obtain ⟨C, δ, hC, hδ, hmv⟩ := exists_norm_moverForm_spliced_le H (Or.inr rfl) hδ₁ hδ₂
    (abs_nonneg C₂) hK₁ hsz hv
    (fun T hT t a x => by
      simp only [neg_one_mul, ← sub_eq_add_neg]
      exact (hdef T hT t a x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le))
    (fun T hT t ht a x => by
      simp only [neg_one_mul, ← sub_eq_add_neg] at ht ⊢
      rw [pathField_homotopy, deriv_comp_sub_const (f := fun s => preglue η L A T s a x)]
      rcases lt_abs.1 ht with ht | ht
      · rw [flowField_of_one_lt H (by linarith), Filter.EventuallyEq.deriv_eq
            (f := fun s => A (s - T) a x)
            ((eventually_gt_nhds ht).mono fun s hs => by simp only [preglue_of_ge η L A T hs.le]),
          deriv_comp_sub_const (f := fun s => A s a x), preglue_of_ge η L A T ht.le,
          hA.2.2.1 (t - T - T) a x]
      · rw [Filter.EventuallyEq.deriv_eq (f := fun s => L (s + T) a x)
          ((eventually_lt_nhds (show t - T < -1 by linarith)).mono fun s hs => by
            simp only [preglue_of_le η L A T hs.le]),
          deriv_comp_add_const (f := fun s => L s a x), sub_add_cancel,
          preglue_of_le η L A T (show t - T ≤ -1 by linarith), sub_add_cancel,
          hL.2.2.1 t a x])
  simp only [neg_one_mul, ← sub_eq_add_neg] at hsz hmv
  exact ⟨C, δ, L₀, hC, hδ, hsz, fun T hT t a x => by simpa [sub_eq_add_neg] using hmv T hT t a x⟩

/-- **The rate along glued points before.**  Corrections with decaying forms of a trajectory
spliced to a solution, and their transforms, have one rate with a primitive in one interval. -/
theorem exists_rate_corrected_before (hα : IsConnection α) (hη : η ∈ criticalSet P π)
    (hγ : IsConnection γ) (hA : IsFlowLine P π α η A) (hL : H.IsFlowLine η γ L) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (ρ : ℝ) :
    ∃ K : ℝ, ∀ T, 3 ≤ T → ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      (∀ t x i j, |pathVelocity e H.frame t x i j| ≤ ν t) ∧
      ∀ (b : ℝ → Form M) (u : ℝ → M → ℍ[ℝ]), (∀ t, IsConnection (b t)) →
        (∀ t, u t ∈ gaugeGroup M) →
        (∀ t a x, ‖b t a x‖ ≤ ρ * Real.exp (-δ₀ * |t|) ∧
          ∀ k, ‖e.deriv k (b t a) x‖ ≤ ρ * Real.exp (-δ₀ * |t|)) →
        ∀ t a x, ‖moverForm e H.frame H.baseGradient t
          (gaugeTransform (H.frame t) (u t) (preglue η A L T (t + T) + b t)) a x‖ ≤ ν t := by
  obtain ⟨C, δ, L₀, hC, hδ, hsz, hmv⟩ :=
    exists_norm_moverForm_leftPreglue_le H hα hη hγ hA hL
  exact exists_rate_corrected H (A := fun T t => preglue η A L T (t + T)) (σ := 1) hδ hδ₀ ρ
    (fun T t => isConnection_preglue hη.1 hA.1 hL.1 T _) hsz hC
    (fun T hT t a x => by simpa using hmv T hT t a x)

/-- **The rate along glued points after.**  Corrections with decaying forms of a solution spliced
to a trajectory, and their transforms, have one rate with a primitive in one interval. -/
theorem exists_rate_corrected_after (hα : IsConnection α) (hη : η ∈ criticalSet P' π')
    (hγ : IsConnection γ) (hL : H.IsFlowLine α η L) (hA : IsFlowLine P' π' η γ A) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (ρ : ℝ) :
    ∃ K : ℝ, ∀ T, 3 ≤ T → ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      (∀ t x i j, |pathVelocity e H.frame t x i j| ≤ ν t) ∧
      ∀ (b : ℝ → Form M) (u : ℝ → M → ℍ[ℝ]), (∀ t, IsConnection (b t)) →
        (∀ t, u t ∈ gaugeGroup M) →
        (∀ t a x, ‖b t a x‖ ≤ ρ * Real.exp (-δ₀ * |t|) ∧
          ∀ k, ‖e.deriv k (b t a) x‖ ≤ ρ * Real.exp (-δ₀ * |t|)) →
        ∀ t a x, ‖moverForm e H.frame H.baseGradient t
          (gaugeTransform (H.frame t) (u t) (preglue η L A T (t - T) + b t)) a x‖ ≤ ν t := by
  obtain ⟨C, δ, L₀, hC, hδ, hsz, hmv⟩ :=
    exists_norm_moverForm_rightPreglue_le H hα hη hγ hL hA
  exact exists_rate_corrected H (A := fun T t => preglue η L A T (t - T)) (σ := -1) hδ hδ₀ ρ
    (fun T t => isConnection_preglue hη.1 hL.1 hA.1 T _) hsz hC
    (fun T hT t a x => by simpa [sub_eq_add_neg] using hmv T hT t a x)

end FarTopology.InstantonClosed

end

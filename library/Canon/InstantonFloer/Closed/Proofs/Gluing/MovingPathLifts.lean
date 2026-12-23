/-
The terms of contractions along curves of parameters and paths with ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Gluing.FamilyFieldMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingCurveTerms

/-!
# Terms of moving paths along curves

Let paths of frames be smooth in a parameter, the time and the point and rest at the first frame
outside one interval, and let the two perturbations depend on the parameter continuously, uniformly
in the time.  Along a curve of parameters and of paths with ends the lifts of the term to an order
from the second are continuous: the multipliers of the frames are close for close parameters, the
brackets are bilinear and the derivatives of the two gradients are Lipschitz on balls in the
perturbations and the connection.

## Main results

* `FarTopology.InstantonClosed.exists_norm_pathTerm_sub_le`: the term depends on its data
  Lipschitz on balls.
* `FarTopology.InstantonClosed.exists_pathCurveLifts`: the lifts along a curve.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {X Z Z' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedAddCommGroup Z'] {Φ : Z → X → X →L[ℝ] X} {Φ' : Z' → X → X →L[ℝ] X}

/-- A multiplier, brackets and two maps between multipliers depend on all of them Lipschitz on
balls. -/
theorem exists_norm_pathTerm_sub_le
    (hΦ : ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ η η' x y, ‖η‖ ≤ R → ‖η'‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖Φ η x - Φ η' y‖ ≤ L * (‖η - η'‖ + ‖x - y‖))
    (hΦ' : ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ η η' x y, ‖η‖ ≤ R → ‖η'‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖Φ' η x - Φ' η' y‖ ≤ L * (‖η - η'‖ + ‖x - y‖))
    (S : X →L[ℝ] X →L[ℝ] X) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, 0 ≤ K ∧ ∀ δ : ℝ, 0 ≤ δ → ∀ (V O I T V₁ O₁ I₁ T₁ : X →L[ℝ] X) (η η₁ : Z) (θ θ₁ : Z')
      (x y : X), ‖O‖ ≤ R ∧ ‖O₁‖ ≤ R ∧ ‖I‖ ≤ R ∧ ‖T‖ ≤ R ∧ ‖T₁‖ ≤ R →
      ‖η‖ ≤ R ∧ ‖η₁‖ ≤ R ∧ ‖θ‖ ≤ R ∧ ‖θ₁‖ ≤ R ∧ ‖x‖ ≤ R ∧ ‖y‖ ≤ R →
      ‖V - V₁‖ ≤ δ ∧ ‖O - O₁‖ ≤ δ ∧ ‖I - I₁‖ ≤ δ ∧ ‖T - T₁‖ ≤ δ →
      ‖η - η₁‖ ≤ δ ∧ ‖θ - θ₁‖ ≤ δ ∧ ‖x - y‖ ≤ δ →
        ‖(V + S x + O ∘L (Φ η (T x) + Φ' θ (T x)) ∘L I) -
          (V₁ + S y + O₁ ∘L (Φ η₁ (T₁ y) + Φ' θ₁ (T₁ y)) ∘L I₁)‖ ≤ K * δ := by
  set R' := max R (R * R)
  obtain ⟨L, hL, hLb⟩ := hΦ R'
  obtain ⟨L', hL', hLb'⟩ := hΦ' R'
  set N := ‖Φ 0 0‖ + L * (2 * R') + (‖Φ' 0 0‖ + L' * (2 * R'))
  have hR' : 0 ≤ R' := hR.trans (le_max_left _ _)
  refine ⟨1 + ‖S‖ + (N * R + R * ((L + L') * (1 + 2 * R)) * R + R * N), by positivity,
    fun δ hδ V O I T V₁ O₁ I₁ T₁ η η₁ θ θ₁ x y hop hpt hd hpd => ?_⟩
  obtain ⟨hO, hO₁, hI, hT, hT₁⟩ := hop
  obtain ⟨hη, hη₁, hθ, hθ₁, hx, hy⟩ := hpt
  obtain ⟨hV, hdO, hdI, hdT⟩ := hd
  obtain ⟨hdη, hdθ, hdx⟩ := hpd
  have hp : ‖T x‖ ≤ R' := ((T.le_of_opNorm_le_of_le hT hx).trans (le_max_right _ _))
  have hq : ‖T₁ y‖ ≤ R' := ((T₁.le_of_opNorm_le_of_le hT₁ hy).trans (le_max_right _ _))
  have hpq : ‖T x - T₁ y‖ ≤ 2 * R * δ := by
    rw [show T x - T₁ y = (T - T₁) x + T₁ (x - y) by simp [map_sub]]
    refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.le_of_opNorm_le_of_le _ hdT hx)
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ hT₁ hdx)).trans_eq (by ring))
  have hzero : ‖(0 : X)‖ ≤ R' := by rw [norm_zero]; exact hR'
  have hle : ∀ {z : ℝ}, z ≤ R → z ≤ R' := fun h => h.trans (le_max_left _ _)
  set A := Φ η (T x) + Φ' θ (T x)
  set A₁ := Φ η₁ (T₁ y) + Φ' θ₁ (T₁ y)
  have hA : ‖A‖ ≤ N := by
    have h1 := hLb η 0 _ 0 (hle hη) (by rw [norm_zero]; exact hR') hp hzero
    have h2 := hLb' θ 0 _ 0 (hle hθ) (by rw [norm_zero]; exact hR') hp hzero
    rw [sub_zero, sub_zero] at h1 h2
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_le_norm_add_norm_sub' _ (Φ 0 0)).trans (add_le_add le_rfl (h1.trans ?_)))
      ((norm_le_norm_add_norm_sub' _ (Φ' 0 0)).trans (add_le_add le_rfl (h2.trans ?_))))
    · exact mul_le_mul_of_nonneg_left (by linarith [hle hη]) hL
    · exact mul_le_mul_of_nonneg_left (by linarith [hle hθ]) hL'
  have hA₁ : ‖A₁‖ ≤ N := by
    have h1 := hLb η₁ 0 _ 0 (hle hη₁) (by rw [norm_zero]; exact hR') hq hzero
    have h2 := hLb' θ₁ 0 _ 0 (hle hθ₁) (by rw [norm_zero]; exact hR') hq hzero
    rw [sub_zero, sub_zero] at h1 h2
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_le_norm_add_norm_sub' _ (Φ 0 0)).trans (add_le_add le_rfl (h1.trans ?_)))
      ((norm_le_norm_add_norm_sub' _ (Φ' 0 0)).trans (add_le_add le_rfl (h2.trans ?_))))
    · exact mul_le_mul_of_nonneg_left (by linarith [hle hη₁]) hL
    · exact mul_le_mul_of_nonneg_left (by linarith [hle hθ₁]) hL'
  have hAA : ‖A - A₁‖ ≤ (L + L') * (1 + 2 * R) * δ := by
    rw [show A - A₁ = (Φ η (T x) - Φ η₁ (T₁ y)) + (Φ' θ (T x) - Φ' θ₁ (T₁ y)) by
      simp only [A, A₁]; abel]
    refine (norm_add_le _ _).trans ((add_le_add
      ((hLb _ _ _ _ (hle hη) (hle hη₁) hp hq).trans
        (mul_le_mul_of_nonneg_left (add_le_add hdη hpq) hL))
      ((hLb' _ _ _ _ (hle hθ) (hle hθ₁) hp hq).trans
        (mul_le_mul_of_nonneg_left (add_le_add hdθ hpq) hL'))).trans_eq (by ring))
  rw [show (V + S x + O ∘L A ∘L I) - (V₁ + S y + O₁ ∘L A₁ ∘L I₁) = (V - V₁) + S (x - y) +
    ((O - O₁) ∘L A ∘L I + O₁ ∘L (A - A₁) ∘L I + O₁ ∘L A₁ ∘L (I - I₁)) by
      simp only [map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel]
  have hc : ∀ {P Q W : X →L[ℝ] X} {p q w : ℝ}, ‖P‖ ≤ p → ‖Q‖ ≤ q → ‖W‖ ≤ w →
      ‖P ∘L Q ∘L W‖ ≤ p * q * w := fun {P Q W p q w} h1 h2 h3 =>
    (P.opNorm_comp_le _).trans ((mul_le_mul h1 ((Q.opNorm_comp_le _).trans
      (mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2))) (norm_nonneg _)
        ((norm_nonneg _).trans h1)).trans_eq (mul_assoc _ _ _).symm)
  refine norm_add₃_le.trans ((add_le_add (add_le_add hV
    ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdx (norm_nonneg S))))
    (norm_add₃_le.trans (add_le_add (add_le_add (hc hdO hA hI) (hc hO₁ hAA hI))
      (hc hO₁ hA₁ hdI)))).trans_eq ?_)
  ring

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The map which moves the components of a form from the frames of a family to the first is
smooth in the parameter, the time and the point. -/
theorem contMDiff_familyMovedComponents {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (ℝ × ℝ) × M => componentMap 0 ((F p.1.1 p.1.2).transition e p.2) := by
  have hinv : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => (F p.1.1 p.1.2).transition e p.2 a b := fun a b =>
    (SeibergWitten.contMDiff_inv_frameMatrix_family (e' := fun q : ℝ × ℝ => (F q.1 q.2).toFun)
      e.isFrame (fun q => (F q.1 q.2).isFrame) hF a b).congr fun p =>
        (congrFun (congrFun (congrFun (inv_transition e (F p.1.1 p.1.2)) p.2) a) b).symm
  have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun p : (ℝ × ℝ) × M =>
        pairMultiplier (0, fun a b => (F p.1.1 p.1.2).transition e p.2 a b) :=
    pairMultiplier.contMDiff.comp (contMDiff_const.prodMk_space
      (contMDiff_pi_space.2 fun a => contMDiff_pi_space.2 fun b => hinv a b))
  exact h.congr fun p => ContinuousLinearMap.ext fun v =>
    Subtype.ext (PiLp.ext fun k => by refine Fin.cases ?_ (fun a => ?_) k <;> rfl)

variable {α β : Form M} (P : PerturbationFamily e) (P' : PerturbationFamily e')
  {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)

/-- **The lift along one path.**  Along a path with ends the term of one path of frames and
perturbations has a bounded continuous lift to each order from the second. -/
theorem exists_pathLift {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hu : ∀ t, R ≤ t → F t = F R) {η : ℝ → P.Element}
    {η' : ℝ → P'.Element} (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    {A : ℝ → Form M} (hA : IsEndPath e α β A) (hα : IsConnection α) (hβ : IsConnection β) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ Bz : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ t u, Bz t ((trivialScale e).embed n u) = (trivialScale e).embed n
        (movingPathTerm P P' F hF η η' t (hA.1 t) u) := by
  obtain ⟨hc, hs, hm, hp⟩ := id hA
  obtain ⟨B₀, hB₀⟩ := exists_isZeroOrderPath_movingPathTerm P P' F hF η η' hl hu hη hη' hc
    (by simpa using isBddPairPath_sub_of_ends hc hs hm hp hα hβ isConnection_trivial)
  obtain ⟨Bs, hBs, hlift⟩ := hB₀.exists_lifts
  obtain ⟨C, hC⟩ := (hBs n hn 0).exists_bound
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Bs n) (hBs n hn 0).continuous C hC,
    fun t u => (trivialScale e).injective_inclusion_pow n ?_⟩
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hlift n hn, inclusion_pow_embed_self,
    inclusion_pow_embed_self, hB₀.apply_coe]

/-- **The lifts along a curve of parameters and paths.**  The term of data at rest outside one
interval along a continuous curve of parameters and a curve of paths with ends has lifts to every
order from the second continuous along the curve. -/
theorem exists_pathCurveLifts {a : ℝ} (hFe : ∀ s t, a ≤ |t| → F s t = e)
    {η : ℝ → ℝ → P.Element} {η' : ℝ → ℝ → P'.Element} (hη : ∀ s j, IsBddSmooth j (η s))
    (hη' : ∀ s j, IsBddSmooth j (η' s))
    (hηc : ∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖η s t - η s₀ t‖ ≤ ε)
    (hη'c : ∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖η' s t - η' s₀ t‖ ≤ ε)
    {r : ℝ → ℝ} (hr : ContinuousOn r (Icc (0 : ℝ) 1)) {B : ℝ → ℝ → Form M}
    (hB : IsEndCurve e α β B) (hα : IsConnection α) (hβ : IsConnection β) {n : ℕ} (hn : 2 ≤ n) :
    ∃ Bn : Icc (0 : ℝ) 1 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous Bn ∧ ∀ z t u, Bn z t ((trivialScale e).embed n u) =
        (trivialScale e).embed n (movingPathTerm P P' (F (r z))
          (fun i j => isSmoothFamily_transition_family F hF (r z) i j) (η (r z)) (η' (r z)) t
          ((hB.1 z z.2).1 t) u) := by
  have hFs : ∀ s i j, IsSmoothFamily fun t x => e.transition (F s t) x i j :=
    fun s i j => isSmoothFamily_transition_family F hF s i j
  have he : ∀ s t, (t ≤ -|a| ∨ |a| ≤ t) → F s t = e := fun s t ht =>
    hFe s t ((le_abs_self a).trans (ht.elim (fun h => by linarith [neg_le_abs t])
      fun h => h.trans (le_abs_self t)))
  have hl : ∀ s t, t ≤ -|a| → F s t = F s (-|a|) := fun s t ht => by
    rw [he s t (.inl ht), he s _ (.inl le_rfl)]
  have hu : ∀ s t, |a| ≤ t → F s t = F s |a| := fun s t ht => by
    rw [he s t (.inr ht), he s _ (.inr le_rfl)]
  choose Bn hBn using fun z : Icc (0 : ℝ) 1 => exists_pathLift P P' (hFs (r z)) (hl (r z))
    (hu (r z)) (hη (r z)) (hη' (r z)) (hB.1 z z.2) hα hβ hn
  refine ⟨Bn, continuous_iff_continuousAt.2 fun z₀ => ?_, hBn⟩
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_gradientLift P hn
  obtain ⟨Φ', hΦ', hΦL'⟩ := exists_movedGradientLift (e := e) P' hn
  obtain ⟨V, _, O, I, C, hC0, -, hCb, hnear, hval⟩ := exists_familyLifts F hF hn hl hu (r z₀)
  have hZs : ∀ s, IsSmoothFamily fun t x => componentMap 0 ((F s t).transition e x) := fun s =>
    isSmoothFamily_componentMap (s := fun _ _ => 0) contMDiff_const
      (isSmoothFramePath_of_smooth (hFs s)).smooth_symm
  obtain ⟨T, CT, hCT0, -, hTb, hTn, hTv⟩ := exists_familyLift (e := e)
    (isConnection_trivial (M := M))
    (Z := fun s t x => componentMap 0 ((F s t).transition e x)) hZs
    (contMDiff_familyMovedComponents hF) (R := |a|)
    (fun s t ht => by simp only [hl s t ht]) (fun s t ht => by simp only [hu s t ht]) hn (r z₀)
  let S := SolvableOperator.scaleMap₂
    (isScaleBounded₂_bracketMap (e := e) (isConnection_trivial (M := M)) hn)
  let f : Icc (0 : ℝ) 1 → ℝ → Completion (PairFields e) := fun z t =>
    (trivialScale e).embed n (formField e (B z t) ((hB.1 z z.2).1 t))
  have hform : ∀ z t, Bn z t = -(V (r z) t + S (f z t) + O (r z) t ∘L
      (Φ (η (r z) t) (T (r z) t (f z t)) + Φ' (η' (r z) t) (T (r z) t (f z t))) ∘L
        I (r z) t) := fun z t =>
    SolvableOperator.ext_embed (hT := trivialScale e) (m := n) fun u => by
      let c := matForm ((F (r z) t).transition e) (B z t)
      have hc : IsConnection c := isConnection_matForm (F (r z) t) e ((hB.1 z z.2).1 t)
      obtain ⟨hV, -, hO, hI⟩ := hval (r z) t u
      have hTf : T (r z) t (f z t) = (trivialScale e).embed n (formField e c hc) :=
        (hTv (r z) t _).trans (congrArg _ (mulField_componentMap_formField _ _ hc))
      refine (hBn z t u).trans ?_
      rw [hTf]
      simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, hV, hI, S, f,
        hΦ _ hc, hΦ' _ hc (isConnection_matForm e e' hc), SolvableOperator.scaleMap₂_embed,
        ← map_add, (hval (r z) t _).2.2.1, ← map_neg]
      simp only [movingPathTerm, twoGradientTerm, LinearMap.neg_apply, LinearMap.add_apply,
        Module.End.mul_apply]
  obtain ⟨Cf, δ, -, -, -, hCf⟩ :=
    exists_bound_connectionEmbed isConnection_trivial (hB.1 z₀ z₀.2) hα hβ n
  simp only [connectionEmbed_trivial] at hCf
  obtain ⟨Cη, hCη⟩ := (hη (r z₀) 0).exists_bound
  obtain ⟨Cη', hCη'⟩ := (hη' (r z₀) 0).exists_bound
  let R := max (max C CT) (max (max Cη Cη') Cf + 1)
  obtain ⟨K, hK, hKb⟩ := exists_norm_pathTerm_sub_le hΦL hΦL' S (R := R)
    (hC0.trans ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨δ', hδ', hcurve⟩ := hB.eventually_norm_embed_sub_le n
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let d := min 1 (ε / (2 * (K + 1)))
  have hd : 0 < d := lt_min one_pos (div_pos hε (by linarith))
  have hrz : Tendsto (fun z : Icc (0 : ℝ) 1 => r z) (𝓝 z₀) (𝓝 (r z₀)) :=
    (continuousOn_iff_continuous_domRestrict.1 hr).tendsto z₀
  filter_upwards [hrz.eventually hCb, hrz.eventually hTb, hrz.eventually (hnear d hd),
    hrz.eventually (hTn d hd), hrz.eventually (hηc (r z₀) d hd),
    hrz.eventually (hη'c (r z₀) d hd),
    (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (x := z₀) (s := univ) (t := Icc (0 : ℝ) 1) fun z _ => z.2).mono_left
        (nhdsWithin_univ z₀).ge |>.eventually (hcurve z₀ z₀.2 d hd)] with z hb hbT hn₁ hnT h₁ h₂ h₃
  have hf : ∀ t, ‖f z t - f z₀ t‖ ≤ d := fun t => (h₃ t _ _).trans (mul_le_of_le_one_right hd.le
    (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))
  have hbig : ∀ {w b : ℝ}, w ≤ b + d → b ≤ max (max Cη Cη') Cf → w ≤ R := fun h hb =>
    (h.trans (add_le_add hb (min_le_left _ _))).trans (le_max_right _ _)
  have hR₁ : max (max Cη Cη') Cf ≤ R := (le_add_of_nonneg_right zero_le_one).trans
    (le_max_right _ _)
  have hCR : C ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hCTR : CT ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have h0 := hCb.self_of_nhds
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_)
    (show K * d < ε by
      have h := min_le_right 1 (ε / (2 * (K + 1)))
      rw [le_div_iff₀ (by linarith)] at h
      nlinarith)
  rw [dist_eq_norm, hform, hform, neg_sub_neg, norm_sub_rev]
  exact hKb d hd.le _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨(hb t).2.2.1.trans hCR, (h0 t).2.2.1.trans hCR, (hb t).2.2.2.trans hCR,
      (hbT t).trans hCTR, (hTb.self_of_nhds t).trans hCTR⟩
    ⟨hbig ((norm_le_norm_sub_add _ _).trans (add_comm _ _).le |>.trans
        (add_le_add (hCη t) (h₁ t))) ((le_max_left _ _).trans (le_max_left _ _)),
      (hCη t).trans (((le_max_left _ _).trans (le_max_left _ _)).trans hR₁),
      hbig ((norm_le_norm_sub_add _ _).trans (add_comm _ _).le |>.trans
        (add_le_add (hCη' t) (h₂ t))) ((le_max_right _ _).trans (le_max_left _ _)),
      (hCη' t).trans (((le_max_right _ _).trans (le_max_left _ _)).trans hR₁),
      hbig ((norm_le_norm_sub_add _ _).trans (add_comm _ _).le |>.trans
        (add_le_add (hCf t) (hf t))) (le_max_right _ _),
      (hCf t).trans ((le_max_right _ _).trans hR₁)⟩
    ⟨(hn₁ t).1, (hn₁ t).2.2.1, (hn₁ t).2.2.2, hnT t⟩ ⟨h₁ t, h₂ t, hf t⟩

end FarTopology.InstantonClosed

end

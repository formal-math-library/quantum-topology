/-
The term of a path of perturbations along moving frames in an order, as a map of the perturbation
and the connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermLift
import Canon.InstantonFloer.Closed.Proofs.Gluing.FieldMap

/-!
# The lift of the term of a path of perturbations

Along a path of frames resting outside an interval the term of the linearised operator of a path
of perturbations is, in an order of the scale and at each time, a map of the perturbation and the
connection read in that order, Lipschitz on balls uniformly in the time.  So is the gradient moved
to the frame of the time, whose value at the velocity of the perturbations is the derivative of
the field in a parameter; the perturbations may be in two families, the second in its own frame.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_movingPathTermLift`: the two maps.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] [ConnectedSpace M] in
/-- The multiplier from the first frame gives the field of the form moved to the frame of the
time. -/
theorem mulField_fromGradient_formField (F : ℝ → OrientedFrame o)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) (t : ℝ) {X : Form M}
    (hX : IsConnection X) :
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) (formField e X hX) =
      frameFields e (F t) (formField (F t) (matForm (cofactorField e (F t)) X)
        (isConnection_matForm_cofactor e (F t) hX)) := by
  have hv : ∀ (u : PairFields e) (c : Fin 3) (x : M),
      (toPair u).1 x = (u x).1 0 ∧ (toPair u).2 c x = (u x).1 c.succ := fun _ _ _ => ⟨rfl, rfl⟩
  refine toPair_injective (Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_))
  · rw [toPair_frameFields, toPair_formField, (hv _ 0 x).1, mulField_apply, fromGradient,
      coe_pairMultiplier]
    simp
  · rw [toPair_frameFields, toPair_formField, (hv _ a x).2, mulField_apply, fromGradient,
      coe_pairMultiplier]
    simp [← (hv _ _ x).2, toPair_formField, matForm, Finset.smul_sum, smul_smul]

/-- The composites of a map with derivatives bounded on balls and of its derivative in the second
variable with bounded families are Lipschitz on balls, uniformly in the index. -/
theorem exists_lipschitz_comp_gradientLift {Q X ι : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup X] [NormedSpace ℝ X] [Nonempty ι] {G : Q × X → X}
    (hGc : ContDiff ℝ ∞ G)
    (hGb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G p‖ ≤ C)
    (S : X →L[ℝ] X →L[ℝ] X) (O I T : ι → X →L[ℝ] X) {C CT : ℝ}
    (hb : ∀ t, ‖O t‖ ≤ C ∧ ‖I t‖ ≤ C) (hCT : ∀ t, ‖T t‖ ≤ CT) (r : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ t q q' x y, ‖q‖ ≤ r → ‖q'‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖S x + O t ∘L (fderiv ℝ G (q, T t x) ∘L ContinuousLinearMap.inr ℝ Q X) ∘L I t -
        (S y + O t ∘L (fderiv ℝ G (q', T t y) ∘L ContinuousLinearMap.inr ℝ Q X) ∘L I t)‖ ≤
          L * (‖q - q'‖ + ‖x - y‖) ∧
        ‖O t (G (q, T t x)) - O t (G (q', T t y))‖ ≤ L * (‖q - q'‖ + ‖x - y‖) := by
  set inr := ContinuousLinearMap.inr ℝ Q X
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb (Classical.arbitrary ι)).1
  have hCT0 : 0 ≤ CT := (norm_nonneg _).trans (hCT (Classical.arbitrary ι))
  obtain ⟨L, hL, hL'⟩ := exists_lipschitzOnWith_of_bound hGc hGb (max r (CT * r))
  refine ⟨‖S‖ + C * (L * (1 + CT)) * C + C * (L * (1 + CT)), by positivity,
    fun t q q' x y hq hq' hx hy => ?_⟩
  obtain ⟨hOt, hIt⟩ := hb t
  have hball : ∀ {p : Q} {z : X}, ‖p‖ ≤ r → ‖z‖ ≤ r →
      (p, T t z) ∈ Metric.closedBall (0 : Q × X) (max r (CT * r)) :=
    fun hp hz => mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨hp.trans (le_max_left _ _),
      (((T t).le_of_opNorm_le (hCT t) _).trans (mul_le_mul_of_nonneg_left hz hCT0)).trans
        (le_max_right _ _)⟩)
  set d := ‖q - q'‖ + ‖x - y‖
  have hd : ‖((q, T t x) : Q × X) - (q', T t y)‖ ≤
      (1 + CT) * d := by
    have hn := norm_nonneg (x - y)
    have hq0 := norm_nonneg (q - q')
    rw [Prod.mk_sub_mk, Prod.norm_mk, ← map_sub]
    refine max_le (by nlinarith) (((T t).le_of_opNorm_le (hCT t) _).trans (by nlinarith))
  have hd0 : 0 ≤ d := by positivity
  refine ⟨?_, ?_⟩
  · rw [add_sub_add_comm, ← map_sub,
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
      ← ContinuousLinearMap.sub_comp]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖S (x - y)‖ ≤ ‖S‖ * d := (S.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg S))
    have h2 : ‖(fderiv ℝ G (q, T t x) - fderiv ℝ G (q', T t y)) ∘L inr‖ ≤
        L * (1 + CT) * d := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans ?_)
      rw [mul_assoc]
      exact (hL'.norm_sub_le (hball hq hx) (hball hq' hy)).trans
        (mul_le_mul_of_nonneg_left hd L.2)
    have h3 : ‖O t ∘L ((fderiv ℝ G (q, T t x) - fderiv ℝ G (q', T t y)) ∘L inr) ∘L I t‖ ≤
        C * (L * (1 + CT) * d) * C := by
      rw [mul_assoc C]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hOt
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul h2 hIt (norm_nonneg _) (by positivity))) (norm_nonneg _) hC)
    have h4 : (0 : ℝ) ≤ C * (L * (1 + CT)) * d := by positivity
    nlinarith
  · rw [← map_sub]
    refine ((O t).le_of_opNorm_le hOt _).trans ?_
    have h1 := (hL.norm_sub_le (hball hq hx) (hball hq' hy)).trans
      (mul_le_mul_of_nonneg_left hd L.2)
    refine (mul_le_mul_of_nonneg_left h1 hC).trans ?_
    have h4 : (0 : ℝ) ≤ (‖S‖ + C * (L * (1 + CT)) * C) * d := by positivity
    nlinarith

/-- The sum of two such composites, the second through fixed maps, is Lipschitz on balls. -/
theorem exists_lipschitz_add_gradientLift {Q Q' X X' ι : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [Nonempty ι] {G : Q × X → X}
    (hGc : ContDiff ℝ ∞ G)
    (hGb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G p‖ ≤ C)
    {G' : Q' × X' → X'} (hGc' : ContDiff ℝ ∞ G')
    (hGb' : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G' p‖ ≤ C)
    (V : ι → X →L[ℝ] X) (S : X →L[ℝ] X →L[ℝ] X) (O I T : ι → X →L[ℝ] X) (W : X' →L[ℝ] X)
    (T₂ : X →L[ℝ] X') {C CT : ℝ} (hb : ∀ t, ‖O t‖ ≤ C ∧ ‖I t‖ ≤ C) (hCT : ∀ t, ‖T t‖ ≤ CT)
    (r : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ t (q p : Q × Q') x y, ‖q‖ ≤ r → ‖p‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖-(V t + (S x + O t ∘L (fderiv ℝ G (q.1, T t x) ∘L ContinuousLinearMap.inr ℝ Q X) ∘L I t) +
            O t ∘L W ∘L (fderiv ℝ G' (q.2, T₂ (T t x)) ∘L ContinuousLinearMap.inr ℝ Q' X') ∘L
              T₂ ∘L I t) -
          -(V t + (S y + O t ∘L (fderiv ℝ G (p.1, T t y) ∘L ContinuousLinearMap.inr ℝ Q X) ∘L I t) +
            O t ∘L W ∘L (fderiv ℝ G' (p.2, T₂ (T t y)) ∘L ContinuousLinearMap.inr ℝ Q' X') ∘L
              T₂ ∘L I t)‖ ≤ L * (‖q - p‖ + ‖x - y‖) ∧
        ‖O t (G (q.1, T t x)) + O t (W (G' (q.2, T₂ (T t x)))) -
          (O t (G (p.1, T t y)) + O t (W (G' (p.2, T₂ (T t y)))))‖ ≤
            L * (‖q - p‖ + ‖x - y‖) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb (Classical.arbitrary ι)).1
  have hCT0 : 0 ≤ CT := (norm_nonneg _).trans (hCT (Classical.arbitrary ι))
  obtain ⟨L, hL, h⟩ := exists_lipschitz_comp_gradientLift hGc hGb S O I T hb hCT r
  obtain ⟨L', hLip, hLip'⟩ := exists_lipschitzOnWith_of_bound hGc' hGb' (max r (‖T₂‖ * CT * r))
  refine ⟨L + (C * ‖W‖ * L' * (1 + ‖T₂‖ * CT)) * (1 + ‖T₂‖ * C), by positivity,
    fun t q p x y hq hp hx hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := h t q.1 p.1 x y ((norm_fst_le q).trans hq) ((norm_fst_le p).trans hp) hx hy
  set d := ‖q - p‖ + ‖x - y‖
  have hd₁ : L * (‖q.1 - p.1‖ + ‖x - y‖) ≤ L * d :=
    mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le (q - p)) le_rfl) hL
  have hball : ∀ {s : Q × Q'} {z : X}, ‖s‖ ≤ r → ‖z‖ ≤ r →
      (s.2, T₂ (T t z)) ∈ Metric.closedBall (0 : Q' × X') (max r (‖T₂‖ * CT * r)) :=
    fun {s z} hs hz => mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
      ⟨((norm_snd_le s).trans hs).trans (le_max_left _ _),
        ((T₂.le_opNorm_of_le (((T t).le_of_opNorm_le (hCT t) z).trans
          (mul_le_mul_of_nonneg_left hz hCT0))).trans_eq (mul_assoc _ _ _).symm).trans
          (le_max_right _ _)⟩)
  have hd : ‖((q.2, T₂ (T t x)) : Q' × X') - (p.2, T₂ (T t y))‖ ≤ (1 + ‖T₂‖ * CT) * d := by
    have h1 := norm_snd_le (q - p)
    have hn := norm_nonneg (x - y)
    have hn' := norm_nonneg (q - p)
    have := mul_nonneg (norm_nonneg T₂) hCT0
    rw [Prod.mk_sub_mk, Prod.norm_mk, ← map_sub, ← map_sub]
    refine max_le (by rw [Prod.snd_sub] at h1; nlinarith)
      ((T₂.le_opNorm_of_le ((T t).le_of_opNorm_le (hCT t) _)).trans (by nlinarith))
  have hd0 : 0 ≤ d := by positivity
  have key : ∀ a : ℝ, a ≤ L * d → ∀ b : ℝ, b ≤ C * ‖W‖ * L' * (1 + ‖T₂‖ * CT) * (1 + ‖T₂‖ * C) * d →
      a + b ≤ (L + (C * ‖W‖ * L' * (1 + ‖T₂‖ * CT)) * (1 + ‖T₂‖ * C)) * d := fun a ha b hb => by
    linarith
  refine ⟨?_, ?_⟩
  · rw [neg_sub_neg, add_sub_add_comm, add_sub_add_left_eq_sub]
    refine (norm_add_le _ _).trans (key _ ((norm_sub_rev _ _).trans_le (h₁.trans hd₁)) _ ?_)
    rw [norm_sub_rev, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.sub_comp]
    have hG : ‖(fderiv ℝ G' (q.2, T₂ (T t x)) - fderiv ℝ G' (p.2, T₂ (T t y))) ∘L
        ContinuousLinearMap.inr ℝ Q' X'‖ ≤ L' * ((1 + ‖T₂‖ * CT) * d) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans
          ((hLip'.norm_sub_le (hball hq hx) (hball hp hy)).trans
            (mul_le_mul_of_nonneg_left hd L'.2)))
    have hI : ‖T₂ ∘L I t‖ ≤ ‖T₂‖ * C := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hb t).2 (norm_nonneg _))
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hb t).1
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hG hI (norm_nonneg _)
          (by positivity))) (norm_nonneg W))) (norm_nonneg _) hC)).trans ?_
    have : (0 : ℝ) ≤ C * ‖W‖ * L' * (1 + ‖T₂‖ * CT) * d := by positivity
    nlinarith
  · rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans (key _ (h₂.trans hd₁) _ ?_)
    rw [← map_sub, ← map_sub]
    refine (((O t).le_of_opNorm_le (hb t).1 _).trans (mul_le_mul_of_nonneg_left
      (W.le_opNorm_of_le ((hLip.norm_sub_le (hball hq hx) (hball hp hy)).trans
        (mul_le_mul_of_nonneg_left hd L'.2))) hC)).trans ?_
    have : (0 : ℝ) ≤ C * ‖W‖ * L' * (1 + ‖T₂‖ * CT) * (‖T₂‖ * C) * d := by positivity
    nlinarith

omit [T2Space M] [ConnectedSpace M] in
/-- The multiplier of the second frame gives the form moved to the first frame. -/
theorem mulField_secondOuter_formField {e' : OrientedFrame o} {b : Form M} (hb : IsConnection b) :
    mulField _ (contMDiff_secondOuter (e := e) (e' := e'))
        (frameFields e e' (formField e' b hb)) =
      formField e (matForm (cofactorField e' e) b) (isConnection_matForm_cofactor e' e hb) := by
  refine toPair_injective ?_
  rw [toPair_mulField_componentMap, toPair_frameFields, toPair_formField, toPair_formField]
  refine Prod.ext (funext fun x => by simp) (funext fun a => funext fun x => ?_)
  rw [matForm_smul_field]
  exact inv_smul_smul₀ (rootDensity_pos e e' x).ne' _

-- the terms on the completion unfold slowly
set_option maxHeartbeats 800000 in
/-- **The term and the moved gradients in an order**, as maps of the two perturbations and the
connection, Lipschitz on balls uniformly in the time. -/
theorem exists_movingPathTermLift (P : PerturbationFamily e) {e' : OrientedFrame o}
    (P' : PerturbationFamily e') {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Γ : ℝ → P.Element × P'.Element → Completion (PairFields e) →
        Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (Φ : ℝ → P.Element × P'.Element → Completion (PairFields e) → Completion (PairFields e)),
      (∀ (η : ℝ → P.Element) (η' : ℝ → P'.Element) (t : ℝ) {A : Form M} (hA : IsConnection A)
          (u : PairFields e),
        Γ t (η t, η' t) ((trivialScale e).embed n (formField e A hA))
            ((trivialScale e).embed n u) =
          (trivialScale e).embed n (movingPathTerm P P' F hF η η' t hA u)) ∧
      (∀ (q : P.Element) (q' : P'.Element) (t : ℝ) {A : Form M} (hA : IsConnection A),
        Φ t (q, q') ((trivialScale e).embed n (formField e A hA)) =
          (trivialScale e).embed n (frameFields e (F t) (formField (F t)
            (matForm (cofactorField e (F t)) (P.gradient q (matForm ((F t).transition e) A) +
              matForm (cofactorField e' e) (P'.gradient q'
                (matForm (e.transition e') (matForm ((F t).transition e) A)))))
            (isConnection_matForm_cofactor e (F t)
              ((P.isConnection_gradient q (isConnection_matForm (F t) e hA)).add
                (isConnection_matForm_cofactor e' e (P'.isConnection_gradient q'
                  (isConnection_matForm e e' (isConnection_matForm (F t) e hA))))))))) ∧
      ∀ r : ℝ, ∃ L, 0 ≤ L ∧ ∀ t (q p : P.Element × P'.Element) x y,
        ‖q‖ ≤ r → ‖p‖ ≤ r → ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Γ t q x - Γ t p y‖ ≤ L * (‖q - p‖ + ‖x - y‖) ∧
          ‖Φ t q x - Φ t p y‖ ≤ L * (‖q - p‖ + ‖x - y‖) := by
  obtain ⟨G, hGc, hGb, hG0, hGd⟩ :=
    exists_contDiff_gradientMap P (isConnection_trivial (M := M)) hn
  obtain ⟨G', hGc', hGb', hG0', hGd'⟩ :=
    exists_contDiff_gradientMap P' (isConnection_trivial (M := M)) hn
  obtain ⟨T₂, W, hT₂, hW⟩ := exists_movingLifts e e' hn
  obtain ⟨V, V', O, I, C, -, -, -, -, hb, hv, -, -⟩ := exists_equationLifts F hF hn hl hr
  have hU : IsSmoothFamily fun t x => componentMap 0 ((F t).transition e x) :=
    isSmoothFamily_componentMap (s := fun _ _ => 0) (T := fun t => (F t).transition e)
      contMDiff_const (isSmoothFramePath_of_smooth hF).smooth_symm
  obtain ⟨T, -, hT, ⟨CT, hCT⟩, -, -⟩ := exists_multiplier_lifts (R := R) hn hU
    (fun t ht => by rw [hl t ht]) fun t ht => by rw [hr t ht]
  set S := SolvableOperator.scaleMap₂
    (isScaleBounded₂_bracketMap (e := e) (isConnection_trivial (M := M)) hn)
  refine ⟨fun t q x => -(V t + (S x + O t ∘L (fderiv ℝ G (q.1, T t x) ∘L
      ContinuousLinearMap.inr ℝ _ _) ∘L I t) + O t ∘L W ∘L (fderiv ℝ G' (q.2, T₂ (T t x)) ∘L
      ContinuousLinearMap.inr ℝ _ _) ∘L T₂ ∘L I t),
    fun t q x => O t (G (q.1, T t x)) + O t (W (G' (q.2, T₂ (T t x)))),
    fun η η' t A hA u => ?_, fun q q' t A hA => ?_, fun r => ?_⟩
  · have hA₁ := isConnection_matForm (F t) e hA
    have hA₂ := isConnection_matForm e e' hA₁
    have hTA : T t ((trivialScale e).embed n (formField e A hA)) =
        (trivialScale e).embed n (formField e (matForm ((F t).transition e) A) hA₁) := by
      rw [hT, mulField_componentMap_formField]
    have hTA' : T₂ ((trivialScale e).embed n (formField e (matForm ((F t).transition e) A) hA₁)) =
        (trivialScale e').embed n
          (formField e' (matForm (e.transition e') (matForm ((F t).transition e) A)) hA₂) := by
      rw [hT₂, frameFields_symm_mulField_formField hA₁ hA₂]
    have hd : ∀ w, fderiv ℝ G (η t, T t ((trivialScale e).embed n (formField e A hA)))
          (0, (trivialScale e).embed n w) =
        (trivialScale e).embed n (gradientDerivEnd P (η t) hA₁ w) := fun w => by
      rw [hTA, hGd (η t) 0 _ w]
      refine congrArg _ ?_
      rw [formField_gradient_zero, zero_add]
      exact toPair_injective (by simp [gradientDerivEnd, toPair_liftPairMap, toPair_formField])
    have hd' : ∀ w, fderiv ℝ G' (η' t, T₂ (T t ((trivialScale e).embed n (formField e A hA))))
          (0, (trivialScale e').embed n w) =
        (trivialScale e').embed n (gradientDerivEnd P' (η' t) hA₂ w) := fun w => by
      rw [hTA, hTA', hGd' (η' t) 0 _ w]
      refine congrArg _ ?_
      rw [formField_gradient_zero, zero_add]
      exact toPair_injective (by simp [gradientDerivEnd, toPair_liftPairMap, toPair_formField])
    obtain ⟨hV, -, hO, hI⟩ := hv t u
    simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, hV, SolvableOperator.scaleMap₂_embed, S, hI, hd, hT₂, hd', hW,
      (hv t _).2.2.1, ← map_add, ← map_neg]
    refine congrArg _ ?_
    simp [movingPathTerm, twoGradientTerm, Module.End.mul_apply, add_assoc,
      LinearEquiv.conj_apply_apply, ← LinearIsometryEquiv.toLinearEquiv_symm]
  · have hA₁ := isConnection_matForm (F t) e hA
    have hA₂ := isConnection_matForm e e' hA₁
    have hg : G (q, T t ((trivialScale e).embed n (formField e A hA))) =
        (trivialScale e).embed n (formField e (P.gradient q (matForm ((F t).transition e) A))
          (P.isConnection_gradient q hA₁)) := by
      rw [hT, mulField_componentMap_formField _ _ hA₁, hG0]
      refine congrArg _ (toPair_injective ?_)
      simp [toPair_formField]
    have hg' : W (G' (q', T₂ (T t ((trivialScale e).embed n (formField e A hA))))) =
        (trivialScale e).embed n (formField e (matForm (cofactorField e' e) (P'.gradient q'
          (matForm (e.transition e') (matForm ((F t).transition e) A))))
          (isConnection_matForm_cofactor e' e (P'.isConnection_gradient q' hA₂))) := by
      rw [hT, mulField_componentMap_formField _ _ hA₁, hT₂,
        frameFields_symm_mulField_formField hA₁ hA₂, hG0', hW, mulField_secondOuter_formField]
      refine congrArg _ (toPair_injective ?_)
      simp [toPair_formField]
    simp only [hg, hg', (hv t _).2.2.1, ← map_add, mulField_fromGradient_formField F hF t]
    refine congrArg _ (toPair_injective ?_)
    simp [toPair_formField, toPair_frameFields, matForm, smul_add, Finset.sum_add_distrib,
      funext_iff]
  · obtain ⟨L, hL, h⟩ := exists_lipschitz_add_gradientLift hGc hGb hGc' hGb' V S O I T W T₂
      (fun t => ⟨(hb t).2.2.1, (hb t).2.2.2⟩) hCT r
    exact ⟨L, hL, h⟩

end FarTopology.InstantonClosed.Cylinder

end

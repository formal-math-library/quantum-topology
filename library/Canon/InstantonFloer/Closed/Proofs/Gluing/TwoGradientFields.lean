/-
The field of the moving equation of two moving perturbations and its derivatives.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingPathLift
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopyFieldData

/-!
# Fields of two moving perturbations

In an order from the second the gradient of a perturbation of the first frame plus the moved one of
a second is a smooth map of both perturbations and the field.  So maps with the values of the field
of the moving equation are linearised at the fields of a connection by minus the term of the
linearised operator, and their derivative in a parameter of the perturbations is the field of the
gradient of the derivatives, moved to the frame of the time.

## Main results

* `FarTopology.InstantonClosed.exists_twoGradientMap`: the gradient on an order.
* `FarTopology.InstantonClosed.fderiv_add_twoGradient_of_values`: the linearised operator.
* `FarTopology.InstantonClosed.fderiv_parameter_twoGradient_of_values`: the parameters.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [CompactSpace M] in
/-- The gradient of two perturbations at a connection is a connection. -/
theorem isConnection_twoGradient (P : PerturbationFamily e) (P' : PerturbationFamily e')
    (η : P.Element) (η' : P'.Element) {A : Form M} (hA : IsConnection A) :
    IsConnection (P.gradient η A +
      matForm (cofactorField e' e) (P'.gradient η' (matForm (e.transition e') A))) :=
  (P.isConnection_gradient η hA).add (isConnection_matForm_cofactor _ _
    (P'.isConnection_gradient η' (isConnection_matForm e e' hA)))

variable [T2Space M] (P : PerturbationFamily e) (P' : PerturbationFamily e')

/-- **The gradient of two perturbations on an order**: a smooth map of both and the field. -/
theorem exists_twoGradientMap {n : ℕ} (hn : 2 ≤ n) :
    ∃ Ψ : (P.Element × P'.Element) × Completion (PairFields e) → Completion (PairFields e),
      ContDiff ℝ ∞ Ψ ∧
      (∀ η η' u, Ψ ((η, η'), (trivialScale e).embed n u) = (trivialScale e).embed n
        (formField e _ (isConnection_twoGradient P P' η η' (isSmoothPair_toPair u).2.2))) ∧
      ∀ η η' ρ ρ' u v, fderiv ℝ Ψ ((η, η'), (trivialScale e).embed n u)
          ((ρ, ρ'), (trivialScale e).embed n v) = (trivialScale e).embed n
        (formField e _ (isConnection_twoGradient P P' ρ ρ' (isSmoothPair_toPair u).2.2) +
          twoGradientTerm P P' η η' (isSmoothPair_toPair u).2.2 v) := by
  obtain ⟨G, hG, -, hG0, hGd⟩ := exists_contDiff_gradientMap P (isConnection_trivial (M := M)) hn
  obtain ⟨G', hG', -, hG'0, hG'd⟩ :=
    exists_contDiff_gradientMap P' (isConnection_trivial (M := M)) hn
  obtain ⟨U, hU⟩ := exists_matFormMap e e' hn (contMDiff_transition e e')
  obtain ⟨V, hV⟩ := exists_matFormMap e' e hn (T := cofactorField e' e) fun a b => by
    simp only [cofactorField_apply]
    exact ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _)).sub
      ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _))
  set I := ((ContinuousLinearMap.fst ℝ P.Element P'.Element).comp
    (ContinuousLinearMap.fst ℝ (P.Element × P'.Element) (Completion (PairFields e)))).prod
      (ContinuousLinearMap.snd ℝ (P.Element × P'.Element) (Completion (PairFields e)))
  set J := ((ContinuousLinearMap.snd ℝ P.Element P'.Element).comp
    (ContinuousLinearMap.fst ℝ (P.Element × P'.Element) (Completion (PairFields e)))).prod
      (U.comp (ContinuousLinearMap.snd ℝ (P.Element × P'.Element) (Completion (PairFields e))))
  refine ⟨fun z => G (I z) + V (G' (J z)),
    (hG.comp I.contDiff).add (V.contDiff.comp (hG'.comp J.contDiff)),
    fun η η' u => ?_, fun η η' ρ ρ' u v => ?_⟩
  · have hu := (isSmoothPair_toPair u).2.2
    have hTu := isConnection_matForm e e' hu
    show G (η, (trivialScale e).embed n u) + V (G' (η', U ((trivialScale e).embed n u))) = _
    rw [hG0, hU u hTu, hG'0, hV _ (isConnection_matForm_cofactor e' e
      (isSmoothPair_toPair (e := e') (formField e' _ _)).2.2), ← map_add]
    refine congrArg _ (toPair_injective ?_)
    simp only [map_add, toPair_formField, zero_add, Prod.mk_add_mk]
  · have hu := (isSmoothPair_toPair u).2.2
    have hTu := isConnection_matForm e e' hu
    have hTv := isConnection_matForm e e' (isSmoothPair_toPair v).2.2
    have hd : HasFDerivAt (fun z => G (I z) + V (G' (J z)))
        ((fderiv ℝ G (I ((η, η'), (trivialScale e).embed n u))).comp I +
          V.comp ((fderiv ℝ G' (J ((η, η'), (trivialScale e).embed n u))).comp J))
        ((η, η'), (trivialScale e).embed n u) :=
      ((hG.differentiable (by simp) _).hasFDerivAt.comp _ I.hasFDerivAt).fun_add
        (V.hasFDerivAt.comp _ ((hG'.differentiable (by simp) _).hasFDerivAt.comp _ J.hasFDerivAt))
    rw [hd.fderiv]
    show fderiv ℝ G (η, (trivialScale e).embed n u) (ρ, (trivialScale e).embed n v) +
      V (fderiv ℝ G' (η', U ((trivialScale e).embed n u))
        (ρ', U ((trivialScale e).embed n v))) = _
    rw [hGd, hU u hTu, hU v hTv, hG'd, hV _ (isConnection_matForm_cofactor e' e
      (isSmoothPair_toPair (e := e') _).2.2), ← map_add]
    refine congrArg _ (toPair_injective ?_)
    simp only [map_add, toPair_formField, toPair_twoGradientTerm, gradientDerivEnd,
      toPair_liftPairMap, zero_add, Prod.mk_add_mk, matForm_add]
    refine Prod.ext rfl ?_
    abel_nf

variable [ConnectedSpace M] {P P'} {F : ℝ → OrientedFrame o} {R : ℝ}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

include hF in
-- the fields on the completions unfold slowly
set_option maxHeartbeats 400000 in
/-- **The linearised operator**: a continuous map with the values of the field of two moving
perturbations at a time, with brackets, linearised at the fields of a connection. -/
theorem fderiv_add_twoGradient_of_values {G : ℝ → Form M → Form M}
    (hGc : ∀ t b, IsConnection b → IsConnection (G t b)) {η : ℝ → P.Element}
    {η' : ℝ → P'.Element} {t : ℝ} (hG : ∀ b, IsConnection b → G t b = P.gradient (η t) b +
      matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') b)))
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {k : ℕ} (hk : 2 ≤ k)
    {φ : Completion (PairFields e) → Completion (PairFields e)} (hφc : Continuous φ)
    (hφ : ∀ u, φ ((trivialScale e).embed k u) =
      (trivialScale e).embed k (movingTerm e F hF hGc t u))
    {B : Completion (PairFields e) →L[ℝ] Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ u v, B ((trivialScale e).embed k u) ((trivialScale e).embed k v) =
      (trivialScale e).embed k (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap u v - formPart (bracketMap u v))))
    {A : Form M} (hA : IsConnection A) (v : PairFields e) :
    fderiv ℝ φ ((trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA)))
        ((trivialScale e).embed k v) +
      B ((trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA)))
        ((trivialScale e).embed k v) =
      (trivialScale e).embed k (-movingPathTerm P P' F hF η η' t hA v) := by
  obtain ⟨Ψ, hΨc, hΨv, hΨd⟩ := exists_twoGradientMap P P' hk
  obtain ⟨L, Q, K, K', C, -, -, -, -, -, hv, -, -⟩ := exists_equationLifts F hF hk hl hr
  set hT := trivialScale e
  let Ψ₀ : Completion (PairFields e) → Completion (PairFields e) := fun x => Ψ ((η t, η' t), x)
  have hd₀ : ∀ x, HasFDerivAt Ψ₀ ((fderiv ℝ Ψ ((η t, η' t), x)).comp
      (ContinuousLinearMap.inr ℝ (P.Element × P'.Element) (Completion (PairFields e)))) x :=
    fun x => (hΨc.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_prodMk_right _ x)
  have hg : ∀ u, Ψ₀ (hT.embed k u) = hT.embed k
      (formField e (G t (toPair u).2) (hGc t _ (isSmoothPair_toPair u).2.2)) := fun u => by
    refine (hΨv _ _ u).trans (congrArg _ (toPair_injective ?_))
    rw [toPair_formField, toPair_formField, hG _ (isSmoothPair_toPair u).2.2]
  obtain ⟨-, hder⟩ := lowerOrderField_of_values (L := L) (R := Q) (K := K) (K' := K')
    (Ψ := fun _ => Ψ₀) (hT.embed k) (hT.denseRange_embed k) (q := bracketMap) (p := formPart)
    (fun u v => SolvableOperator.scaleMap₂_embed
      (isScaleBounded₂_bracketMap (e := e) isConnection_trivial hk) u v)
    (fun u => SolvableOperator.scaleMap_embed
      (isJetBounded_formPart.isScaleBounded isConnection_trivial hk) u)
    (t := t) (fun u => (hv t u).1) (fun u => (hv t u).2.1) (fun u => (hv t u).2.2.1)
    (fun u => (hv t u).2.2.2) (fun x => (hd₀ x).differentiableAt) (fun u => hg _) hφc hφ
  let b : Form M := fun a x => rootDensity e (F t) x • A a x
  have hb : IsConnection b := isConnection_rootDensity_smul (F t) hA
  set I := mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
  have hu : (toPair (I (formField e b hb))).2 = matForm ((F t).transition e) A := by
    rw [← frameFields_formField (F t) hA, toPair_intoGradient F hF, toPair_formField,
      inv_transition]
  have hA₁ := isConnection_matForm (F t) e hA
  have hw : fderiv ℝ Ψ₀ (hT.embed k (I (formField e b hb))) (hT.embed k (I v)) =
      hT.embed k (twoGradientTerm P P' (η t) (η' t) hA₁ (I v)) := by
    rw [(hd₀ _).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      show (0 : P.Element × P'.Element) = (0, 0) from rfl, hΨd]
    refine congrArg _ (toPair_injective ?_)
    simp only [hu, map_add, toPair_formField,
      toPair_twoGradientTerm, Prod.mk_add_mk, zero_add]
    have h0 : ∀ {f : OrientedFrame o} (Q : PerturbationFamily f) (X : Form M),
        Q.gradient (0 : Q.Element) X = 0 := fun Q X => by
      funext a x
      show ∑' i, (0 : ℝ) • Q.grad i X a x = 0
      simp
    rw [h0, h0, matForm_zero_right, add_zero, zero_add]
  rw [frameFields_formField (F t) hA]
  refine (hder B hB (formField e b hb) v _ hw).trans ?_
  rw [formPart_formField, bracketMap_gaugePart_add hb v]
  refine congrArg _ ?_
  have hbr : mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
      (bracketMap (formField e b hb) v) = bracketMap (formField e A hA) v := by
    refine FrameFields.ext' <| funext fun x => ?_
    have hv' : formField (F t) A hA x = formField e A hA x := Subtype.ext <| by
      rw [← pairVec_toPair, ← pairVec_toPair, toPair_formField, toPair_formField]
    rw [← frameFields_formField (F t) hA]
    simp [inverseRoot, hv', smul_smul, (rootDensity_pos e (F t) x).ne']
  rw [hbr]
  simp only [movingPathTerm, LinearMap.neg_apply, LinearMap.add_apply, Module.End.mul_apply,
    neg_neg, I]

include hF in
-- the fields on the completions unfold slowly
set_option maxHeartbeats 400000 in
/-- **The parameters**: differentiable maps with the values of the field of two perturbations
moving with a parameter have, at the fields of a connection, the field of the gradient of the
derivatives of the perturbations as derivative in the parameter. -/
theorem fderiv_parameter_twoGradient_of_values {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {G : X → ℝ → Form M → Form M}
    (hGc : ∀ q t b, IsConnection b → IsConnection (G q t b)) {c : X → P.Element}
    {c' : X → P'.Element} {t : ℝ} (hG : ∀ q b, IsConnection b → G q t b = P.gradient (c q) b +
      matForm (cofactorField e' e) (P'.gradient (c' q) (matForm (e.transition e') b)))
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) {k : ℕ} (hk : 2 ≤ k)
    {Φ : ℝ × (X × Completion (PairFields e)) → Completion (PairFields e)}
    (hΦ : Differentiable ℝ Φ)
    (hΦv : ∀ q u, Φ (t, (q, (trivialScale e).embed k u)) =
      (trivialScale e).embed k (movingTerm e F hF (hGc q) t u))
    {q : X} (hc : DifferentiableAt ℝ c q) (hc' : DifferentiableAt ℝ c' q)
    {A : Form M} (hA : IsConnection A) (dq : X) :
    fderiv ℝ Φ (t, (q, (trivialScale e).embed k (frameFields e (F t) (formField (F t) A hA))))
        (0, (dq, 0)) = (trivialScale e).embed k (frameFields e (F t) (formField (F t) _
      (isConnection_matForm_cofactor e (F t) (isConnection_twoGradient P P' (fderiv ℝ c q dq)
        (fderiv ℝ c' q dq) (isConnection_matForm (F t) e hA))))) := by
  obtain ⟨Ψ, hΨc, hΨv, hΨd⟩ := exists_twoGradientMap P P' hk
  obtain ⟨L, Q, K, K', C, -, -, -, -, -, hv, -, -⟩ := exists_equationLifts F hF hk hl hr
  set hT := trivialScale e
  set u := frameFields e (F t) (formField (F t) A hA)
  set y := mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) u
  have hy : (toPair y).2 = matForm ((F t).transition e) A := by
    rw [toPair_intoGradient F hF, toPair_formField, inv_transition]
  have hval : ∀ q, Φ (t, (q, hT.embed k u)) = hT.embed k
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u +
        mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u))) +
      K t (Ψ ((c q, c' q), hT.embed k y)) := fun q => by
    rw [hΦv, hΨv, (hv t _).2.2.1, ← map_add]
    refine congrArg _ ?_
    rw [movingTerm]
    congr 2
    refine toPair_injective ?_
    rw [toPair_formField, toPair_formField, hG q _ (isSmoothPair_toPair _).2.2]
  have hd : HasFDerivAt (fun q => Φ (t, (q, hT.embed k u)))
      ((fderiv ℝ Φ (t, (q, hT.embed k u))).comp ((ContinuousLinearMap.inr ℝ ℝ
        (X × Completion (PairFields e))).comp
          (ContinuousLinearMap.inl ℝ X (Completion (PairFields e))))) q :=
    (hΦ _).hasFDerivAt.comp q ((hasFDerivAt_prodMk_right t _).comp q
      (hasFDerivAt_prodMk_left q (hT.embed k u)))
  have hd' := (((K t).hasFDerivAt.comp q ((hΨc.differentiable (by simp) _).hasFDerivAt.comp q
    ((hc.hasFDerivAt.prodMk hc'.hasFDerivAt).prodMk (hasFDerivAt_const (hT.embed k y) q))))
      |>.const_add (hT.embed k (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u
        + mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u))))).congr_of_eventuallyEq
            (.of_forall hval)
  refine (DFunLike.congr_fun (hd.unique hd') dq).trans ?_
  show K t (fderiv ℝ Ψ ((c q, c' q), hT.embed k y) ((fderiv ℝ c q dq, fderiv ℝ c' q dq), 0)) = _
  rw [show (0 : Completion (PairFields e)) = hT.embed k 0 from (map_zero _).symm, hΨd, map_zero,
    add_zero, (hv t _).2.2.1, mulField_fromGradient_formField F hF]
  refine congrArg _ (congrArg _ (toPair_injective ?_))
  simp only [toPair_formField, hy]

end FarTopology.InstantonClosed

end

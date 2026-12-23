/-
Regularity models of the solutions over surfaces of coefficients at one parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GoodChoice
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingFill
import Canon.InstantonFloer.Closed.Proofs.Generic.SurfaceModel
import Canon.InstantonFloer.Closed.Proofs.Generic.SurfaceRegularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPathGauge

/-!
# Regularity models over surfaces of coefficients

For perturbations with a dense family and non-degenerate critical points, an irreducible solution
of the gradients with surfaces of coefficients at one parameter inside `(1/4, 3/4)` has a
regularity model in the sequences: the moving model at that parameter.  It is Fredholm, the
gradients of the surfaces fill it as they separate, it is filled without them if the solution is
transversely cut out, and where it is filled the near solutions are transversely cut out.

## Main results

* `FarTopology.InstantonClosed.hasRegularityModel_of_slice`: models on slices of the parameters.
* `FarTopology.InstantonClosed.orderForms_fderiv_field_of_rest`,
  `FarTopology.InstantonClosed.surjective_shiftedHessianEnd`: the late end of the model.
* `FarTopology.InstantonClosed.isOntoSolution_of_gaugeTransform`: invariance under gauges.
* `FarTopology.InstantonClosed.isOntoSolution_of_reads`: filled models give transversality.
* `FarTopology.InstantonClosed.hasRegularityModel_pathPiece_surface`: the model.
* `FarTopology.InstantonClosed.exists_goodChoiceModels`: the models at constant data.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- **A model on a slice of the parameters**: a smooth equation over `ℝ × E`, Fredholm in the
unknown at a zero over `(r, a)`, filled with the directions and the free values, filled without
directions if regular, and which sees the nearby solutions over `(r, ·)` and their regularity, is a
model over `E`. -/
theorem hasRegularityModel_of_slice {E S Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z L : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [TopologicalSpace Y]
    {piece : E → Set S} {Reg : E → S → Prop} {cls : S → Y} {dirs : Set E} {r : ℝ} {a : E} {u : S}
    (Φ : Submodule ℝ L) {f : (ℝ × E) × Z → L} {w : Z} (hf : ContDiff ℝ ∞ f)
    (h0 : f ((r, a), w) = 0)
    (hfred : ((fderiv ℝ f ((r, a), w)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) Z)).IsFredholm)
    (hfill : ∀ W : Submodule ℝ L, IsClosed (W : Set L) →
      (∀ dq ∈ (Submodule.span ℝ dirs).map (LinearMap.inr ℝ ℝ E), ∀ d,
        fderiv ℝ f ((r, a), w) (dq, d) ∈ W) → Φ ≤ W → W = ⊤)
    (hfillReg : Reg a u → ∀ W : Submodule ℝ L, IsClosed (W : Set L) →
      (∀ dq ∈ (⊥ : Submodule ℝ (ℝ × E)), ∀ d, fderiv ℝ f ((r, a), w) (dq, d) ∈ W) →
      Φ ≤ W → W = ⊤)
    (hsec : ∀ O ∈ 𝓝 ((r, a), w), ∃ N ∈ 𝓝 (cls u), ∀ᶠ x in 𝓝 a, ∀ v ∈ piece x, cls v ∈ N →
      ∃ w', ((r, x), w') ∈ O ∧ f ((r, x), w') = 0 ∧
        ((∀ l, ∃ dq ∈ (⊥ : Submodule ℝ (ℝ × E)), ∃ d,
          l - fderiv ℝ f ((r, x), w') (dq, d) ∈ Φ) → Reg x v)) :
    HasRegularityModel piece Reg cls dirs a u := by
  set g : E × Z → L := fun p => f ((r, p.1), p.2)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hder : ∀ x v dq d, fderiv ℝ g (x, v) (dq, d) = fderiv ℝ f ((r, x), v) ((0, dq), d) :=
    fun x v dq d => by
    rw [show g = f ∘ fun p : E × Z => ((r, p.1), p.2) from rfl,
      ((hf.differentiable (by simp) ((r, x), v)).hasFDerivAt.comp (x, v)
        (((hasFDerivAt_const r (x, v)).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd)).fderiv]
    rfl
  have hinr : (fderiv ℝ g (a, w)).comp (ContinuousLinearMap.inr ℝ E Z) =
      (fderiv ℝ f ((r, a), w)).comp (ContinuousLinearMap.inr ℝ (ℝ × E) Z) :=
    ContinuousLinearMap.ext fun d => hder a w 0 d
  obtain ⟨hker, hcl, hcok⟩ := finiteness_of_isFredholm (hinr.symm ▸ hfred)
  refine hasRegularityModel_of_fill Φ hg h0 hcl (fun W hW hrange hΦ => ?_)
    (fun hu W hW hrange hΦ => ?_) fun O hO => ?_
  · refine hfill W hW ?_ hΦ
    rintro _ ⟨dq, hdq, rfl⟩ d
    simpa [hder] using hrange dq hdq d
  · refine hfillReg hu W hW (fun dq hdq d => ?_) hΦ
    rw [(Submodule.mem_bot ℝ).1 hdq, ← Prod.mk_zero_zero, ← hder]
    exact hrange 0 (Submodule.zero_mem _) d
  · have hproj : Continuous fun p : (ℝ × E) × Z => (p.1.2, p.2) := by fun_prop
    obtain ⟨N, hN, hev⟩ := hsec _ (hproj.continuousAt.preimage_mem_nhds
      (show O ∈ 𝓝 (((r, a), w).1.2, ((r, a), w).2) from hO))
    refine ⟨N, hN, hev.mono fun x hx v hv hvN => ?_⟩
    obtain ⟨w', hwO, hw0, himp⟩ := hx v hv hvN
    refine ⟨w', hwO, hw0, fun h => himp fun l => ?_⟩
    obtain ⟨dq, hdq, d, hd⟩ := h l
    rw [(Submodule.mem_bot ℝ).1 hdq, hder, Prod.mk_zero_zero] at hd
    exact ⟨0, Submodule.zero_mem _, d, hd⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {F : ℝ → OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- **Transversality passes back along a gauge transformation** constant in time. -/
theorem isOntoSolution_of_gaugeTransform {G : ℝ → Form M → Form M} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (h : IsOntoSolution e F G fun t => gaugeTransform (F t) g (A t)) : IsOntoSolution e F G A := by
  have hsg := star_mem_gaugeGroup hg
  intro w hw
  obtain ⟨u, hu, heq⟩ := h _ (gaugeConj_mem_sections hg hw)
  refine ⟨gaugeConj (fun x => star (g x)) u, gaugeConj_mem_sections hsg hu, fun t => ?_⟩
  have hback : gaugeConj g (gaugeConj (fun x => star (g x)) u) = u := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg, inv_eq_star_of_mem_gaugeGroup hsg,
        ← mul_assoc, star_mul_of_mem_gaugeGroup hg x] <;>
      simp [mul_assoc, star_mul_of_mem_gaugeGroup hg x]
  have h1 := pathLinearization_gaugeTransform (F := F) hg hG hA
    (isSmoothPair_of_mem_sections (gaugeConj_mem_sections hsg hu))
  rw [hback] at h1
  funext a x
  have h2 := congrFun (congrFun (heq t) a) x
  rw [h1] at h2
  simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg] at h2
  have h3 := mul_star_of_mem_gaugeGroup hg x
  have h4 := congrArg (fun z => g x * z * star (g x)) h2
  simpa [← mul_assoc, h3, mul_assoc _ (g x) (star (g x))] using h4

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- A shifted Hessian at a connection without kernel reaches every pair of fields. -/
theorem surjective_shiftedHessianEnd {P : PerturbationFamily e} {π : P.Element} {c : Form M}
    (hc : IsConnection c) {p q : ℝ}
    (hi : Function.Injective (shiftedHessianEnd P π hc p q)) :
    Function.Surjective (shiftedHessianEnd P π hc p q) := fun u => by
  obtain ⟨v, hv, -⟩ := (solvableOperator_shiftedHessianEnd (P := P) (π := π) hc p
    q).exists_apply_sub_eq 0 (f := u) fun z hz => by
      rw [zero_smul, ← map_zero (shiftedHessianEnd P π hc p q)] at hz
      simp [hi hz]
  exact ⟨v, by simpa using hv⟩

variable {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {η : ℝ → P.Element} {η' : ℝ → P'.Element} {R : ℝ}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b} {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X → ℝ → Form M → Form M}
  {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)} {α : Form M} {hα : IsConnection α}
  {r : ℝ} {m : MovingVelocityModel e F hF G hG hα r R} {q : X} {A : ℝ → Form M}
  {α' β' : Form M} {w : Completion (PairFields e) × velocityPairs e F m.primitive}

-- the fields on the completions unfold slowly
set_option maxHeartbeats 400000 in
/-- In the forms the derivative of the field at a connection where the data rest is minus the
trivial Hessian less the Hessian there. -/
theorem orderForms_fderiv_field_of_rest {T : ℝ} (hev : ∀ᶠ s in 𝓝 T, F s = e)
    (hGT : G q T = P.gradient π) (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {b : Form M} (hb : IsConnection b) (v : PairFields e) :
    orderForms e (le_refl 2) (fderiv ℝ m.field (T, (q, (trivialScale e).embed 2 (formField e b hb)))
        (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2
        (-formPart (extendedHessianEnd isConnection_trivial v - hessianEnd P π hb v)) := by
  have hd : Differentiable ℝ m.field := m.isTimeMap_field.contDiff.differentiable (by simp)
  have hφ : ∀ x, HasFDerivAt (fun x => m.field (T, (q, x)))
      ((fderiv ℝ m.field (T, (q, x))).comp
        ((ContinuousLinearMap.inr ℝ ℝ (X × Completion (PairFields e))).comp
          (ContinuousLinearMap.inr ℝ X (Completion (PairFields e))))) x := fun x =>
    (hd _).hasFDerivAt.comp x ((hasFDerivAt_prodMk_right T _).comp x
      (hasFDerivAt_prodMk_right q x))
  have h := fderiv_add_twoGradient_of_values hF (hG q) (η := fun _ => π)
    (η' := fun _ => (0 : P.Element)) (t := T)
    (fun b _ => gradient_eq_twoGradient_zero hGT b) hl hr (le_refl 2)
    (continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt)
    (fun u => m.field_embed T q u) (B := m.gauge T) (m.gauge_embed T) hb v
  rw [frameFields_formField_of_eq hev.self_of_nhds hb, (hφ _).fderiv,
    m.gauge_embed, ← eq_sub_iff_add_eq, ← map_sub,
    movingPathTerm_eq_of_rest P P F hF _ _ hev rfl hb] at h
  refine (congrArg (orderForms e (le_refl 2)) h).trans ((orderForms_embed _ _).trans
    (congrArg _ ?_))
  rw [LinearMap.sub_apply, map_sub, map_neg, sub_eq_self]
  exact formPart_mulField_sub_formPart hF T _

-- the fields on the completions unfold slowly
set_option maxHeartbeats 400000 in
/-- **A model filled modulo the free rows reads a transversely cut out solution**. -/
theorem isOntoSolution_of_reads (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hR : 0 ≤ R)
    (hr0 : 0 < r) (hFe : ∀ t, R ≤ |t| → F t = e)
    (hη : ∀ t b, IsConnection b → G q t b = P.gradient (η t) b + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') b)))
    (hηs : ∀ j, IsBddSmooth j η) (hη's : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, R < |t| → η t = π) (hπ' : ∀ t, R < |t| → η' t = 0)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G q t (gaugeTransform e g B) = fun a x => star (g x) * G q t B a x * g x)
    (hα' : IsConnection α') (hβ' : IsConnection β') (hαn : IsNondegenerate P π α')
    (hβn : IsNondegenerate P π β') (hA : IsPathSolution e F (G q) α' β' A)
    {hC : ∀ t, IsConnection (densityComponents e F A t)}
    (hw : m.Reads (densityComponents e F A) hC w)
    (hlin : ∀ t v, orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (q, (trivialScale e).embed 2 (formField e (densityComponents e F A t) (hC t))))
        (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (movingPathTerm P P' F hF η η' t (hA.1 t) v)))
    (h : ∀ l, ∃ dq ∈ (⊥ : Submodule ℝ X), ∃ d,
      l - fderiv ℝ m.map (q, w) (dq, d) ∈ freeRows e) : IsOntoSolution e F (G q) A := by
  obtain ⟨hl, hr⟩ := constant_rays hR hFe
  obtain ⟨d, d', K, B, Bp, Bm, C, κ, μp, μm, hκ, hp, hm, hK, hKp, hKm, -, hdd, hd'c, hrate, hdb,
    hD, hBp, hBm, K', B', hK', hadj⟩ := exists_twoGradientDampedData hη hF hR hFe hηs hη's hπ hπ'
      hα' hβ' hαn hβn hA
  have hzero : ∀ dq ∈ (⊥ : Submodule ℝ X),
      (((0 : X →ₗ[ℝ] smoothPaths M) dq : smoothPaths M) : PairPath M) ∈ sections e := fun dq _ =>
    (Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)
  intro c hc
  obtain ⟨dq, -, u, hu, hueq⟩ := MovingVelocityModel.forall_solvable_of_sub_mem_freeRows hw hR hl hr
    hK (fun t v => (hlin t v).trans (congrArg _ (congrArg Neg.neg
      (formPart_dampedTerm_eq hη hA.1 hD t v))))
    hzero (fun dq hdq t => by
      rw [(Submodule.mem_bot ℝ).1 hdq]
      simp [Prod.mk_zero_zero])
    (hFe _ (by rw [abs_neg, abs_of_nonneg hR])) hr0 hκ hp hm hKp hKm hM
    (hasChainRule_twoGradient hη F) hGc hA hdd hd'c hrate hdb hD hK' hadj hBp hBm h c hc
  exact ⟨u, hu, fun t => by simpa using hueq t⟩

section Surface

variable {P : PerturbationSpace e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P.toPerturbationFamily π P' π')
  (K : Homotopy P' π' P.toPerturbationFamily π) {T : ℝ} {c₀ : ℝ → ℝ → ℕ → ℝ}
  {ρ₀ : ℝ → ℝ → P.Element} {F : ℝ → OrientedFrame o}

-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
/-- **A model of the surfaces filled modulo the free rows reads a transversely cut out solution**
between critical points. -/
theorem isOntoSolution_of_surfaceReads (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hnd : ∀ c ∈ criticalSet P.toPerturbationFamily π,
      IsNondegenerate P.toPerturbationFamily π c)
    (hT : 1 ≤ T) (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2)
    (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1) (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0)
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {r ε : ℝ} (hε : 0 < ε)
    {a : lp (fun _ : ℕ => P.Element) 1} {α₀ : Form M} {hα₀ : IsConnection α₀}
    {hGc : ∀ q t b, IsConnection b → IsConnection (surfaceGradient H K T c₀ q t b)}
    {m : MovingVelocityModel e F hF.smooth (surfaceGradient H K T c₀) hGc hα₀ ε (T + 1)}
    {α β : Form M} {A : ℝ → Form M} (hα : α ∈ criticalSet P.toPerturbationFamily π)
    (hβ : β ∈ criticalSet P.toPerturbationFamily π)
    (hA : IsPathSolution e F (surfaceGradient H K T c₀ (r, a)) α β A)
    {hC : ∀ t, IsConnection (densityComponents e F A t)}
    {w : Completion (PairFields e) × velocityPairs e F m.primitive}
    (hw : m.Reads (densityComponents e F A) hC w)
    (h : ∀ l, ∃ dq ∈ (⊥ : Submodule ℝ (ℝ × lp (fun _ : ℕ => P.Element) 1)), ∃ d,
      l - fderiv ℝ m.map ((r, a), w) (dq, d) ∈ freeRows e) :
    IsOntoSolution e F (surfaceGradient H K T c₀ (r, a)) A := by
  obtain ⟨η, η', -, hη, hη', hηπ, hη'0, hGη, hlin, -⟩ :=
    exists_surfaceModelData H K hT hρ₀ hc₀ hout m hFe hα.1 hβ.1 hA
  exact isOntoSolution_of_reads hM (by linarith) hε hFe hGη hη hη' hηπ hη'0
    (fun g hg t B hB => (isGradientFamily_surfaceGradient (H := H) (K := K) (by linarith)
      hρ₀.continuous hc₀ hout).covariant _ g hg t B hB)
    hα.1 hβ.1 (hnd α hα) (hnd β hβ) hA hw (fun t v => hlin t _ v) h

-- the fields on the completions unfold slowly
set_option maxHeartbeats 1000000 in
/-- **The model at a solution in a piece**: at one parameter inside `(1/4, 3/4)`, in the
sequences, the moving model there is a regularity model for transversality. -/
theorem hasRegularityModel_pathPiece_surface
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hnd : ∀ c ∈ criticalSet P.toPerturbationFamily π,
      IsNondegenerate P.toPerturbationFamily π c)
    (hT : 1 ≤ T) (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2)
    (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1) (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0)
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {r : ℝ}
    (hr : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)) {k : ℕ} {a : lp (fun _ : ℕ => P.Element) 1}
    {A : ℝ → Form M}
    (hA : A ∈ pathPiece P.toPerturbationFamily π F (surfaceGradient H K T c₀ (r, a)) k) :
    HasRegularityModel
      (fun a => pathPiece P.toPerturbationFamily π F (surfaceGradient H K T c₀ (r, a)) k)
      (fun a A => IsOntoSolution e F (surfaceGradient H K T c₀ (r, a)) A) (pathClass e F)
      univ a A := by
  have := P.toPerturbationFamily.completeSpace_element
  obtain ⟨α, hα, β, hβ, hsol⟩ := hA.1
  have hR : 0 ≤ T + 1 := by linarith
  obtain ⟨hl, hr'⟩ := constant_rays hR hFe
  have hfam := isGradientFamily_surfaceGradient (H := H) (K := K) (by linarith : 0 ≤ T)
    hρ₀.continuous hc₀ hout
  have hirr : ∃ t, IsIrreducible (F t) (A t) :=
    ⟨0, isIrreducible_of_mem_pathPiece (x := ((r, a) : ℝ × _)) hfam hF hFe hA 0⟩
  have hαn := hnd α hα
  have hβn := hnd β hβ
  obtain ⟨c, c', hc, hc', hrest, -, hG⟩ := exists_surfaceElements H K hT hρ₀ hc₀ hout
  have horth : ∀ q t B, IsConnection B → IsGaugeOrthogonal e B
      (starCurvature e B + surfaceGradient H K T c₀ q t B) := fun q t B hB =>
    hG q t B hB ▸ isGaugeOrthogonal_twoGradient P.toPerturbationFamily P' _ _ hB
  have hsm : ∀ j,
      IsBddSmooth j (fun t => c (t, (r, a))) ∧ IsBddSmooth j (fun t => c' (t, (r, a))) :=
    fun j => ⟨(isBddSmooth_const (r, a) j).comp_time hc.contDiff hc.bound,
      (isBddSmooth_const (r, a) j).comp_time hc'.contDiff hc'.bound⟩
  obtain ⟨dd, dd', Kd, Bd, Bp, Bm, Cd, κ, μp, μm, hκ, hp, hm, hKd, hKp, hKm, -, hdd, hd'c, hrate,
    hdb, hD, hBp, hBm, Kd', Bd', hKd', hadj⟩ :=
      exists_twoGradientDampedData (hG (r, a)) hF.smooth hR hFe (fun j => (hsm j).1)
        (fun j => (hsm j).2) (fun t ht => (hrest t _ ht).1) (fun t ht => (hrest t _ ht).2) hα.1 hβ.1
        hαn hβn hsol
  have hC : IsEndPath e α β (densityComponents e F A) :=
    IsEndPath.densityComponents hF.smooth hFe ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩
      hα.1 hβ.1
  obtain ⟨ρ₁, hρ₁, hinj⟩ := exists_injective_velocityEnds hα.1 hβ.1 hαn hβn
  obtain ⟨ρ₂, hρ₂, hpoint⟩ := exists_surfacePoint H K hT hρ₀ hc₀ hout hF.smooth hFe hsol hα hβ.1
  obtain ⟨ρ₃, hρ₃, hvel⟩ := MovingVelocityModel.exists_tendsto_pairVelocity (R := T + 1)
    (G := surfaceGradient H K T c₀) (hF := hF.smooth)
    (hG := (isConnection_surfaceGradient H K hT hρ₀ hc₀ hout).1) (hα := hα.1) hC hα.1 hβ.1
  have hS : Icc (1 / 4 : ℝ) (3 / 4) ×ˢ
      Metric.ball (0 : lp (fun _ : ℕ => P.Element) 1) (‖a‖ + 1) ∈ 𝓝 (r, a) :=
    prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) (Metric.isOpen_ball.mem_nhds (by simp))
  obtain ⟨ρ₄, hρ₄, hnear⟩ := exists_nhds_pathClass_reads (hF := hF.smooth)
    (hG := (isConnection_surfaceGradient H K hT hρ₀ hc₀ hout).1) (hα := hα.1) hfam hF hFe hS
    (hasUniformPathJetBounds_surfaceGradient H K hT hρ₀ hc₀ hout hF hFe isCompact_Icc _) hα hβ hA hl
    hr' hsol
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε < min ρ₁ (min ρ₂ (min ρ₃ (min ρ₄ (min μp μm)))) :=
    exists_between (lt_min hρ₁ (lt_min hρ₂ (lt_min hρ₃ (lt_min hρ₄ (lt_min hp.pos hm.pos)))))
  simp only [lt_min_iff] at hε'
  obtain ⟨hε₁, hε₂, hε₃, hε₄, hεp, hεm⟩ := hε'
  obtain ⟨m, hC', w, hw, hzero⟩ := hpoint ε hε hε₂.le
  obtain ⟨h₂, hinjm, hinjp⟩ := hinj ε hε hε₁
  obtain ⟨η, η', σ, hη, hη', hηπ, hη'0, hGη, hlin, hσ, hσ₁, hσ0, hdir, -, hσ₂⟩ :=
    exists_surfaceModelData H K hT hρ₀ hc₀ hout m hFe hα.1 hβ.1 hsol
  have hGe : ∀ q t, T + 1 < |t| → surfaceGradient H K T c₀ q t = P.gradient π :=
    (isConnection_surfaceGradient H K hT hρ₀ hc₀ hout).2
  have hend : IsEndPath e α β A := ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩
  have hFred := MovingVelocityModel.Reads.isFredholm_fderiv_of_injective
    (P := P.toPerturbationFamily) (π := π) (P' := P') (η := η) (η' := η') (m := m) (q := (r, a))
    hR hε hFe hGη hη hη' hηπ hη'0 (fun t ht => hGe _ t (lt_abs.2 (.inr (by linarith)))) hβ.1 hαn
    hβn hend hC h₂ hinjm hinjp hw
  have hGd := hasChainRule_twoGradient (hG (r, a)) F
  have hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      surfaceGradient H K T c₀ (r, a) t (gaugeTransform e g B) =
        fun i x => star (g x) * surfaceGradient H K T c₀ (r, a) t B i x * g x :=
    fun g hg t B hB => hfam.covariant _ g hg t B hB
  obtain ⟨ρp, hρp, hinjs⟩ := exists_injective_shiftedHessianEnd hβ.1 hβn
  have hev : ∀ᶠ s in 𝓝 (T + 1 + 1), F s = e :=
    (eventually_gt_nhds (by linarith : T + 1 < T + 1 + 1)).mono fun s hs =>
      hFe s (le_abs.2 (.inl hs.le))
  have hfill : ∀ S : Submodule ℝ (ℝ × lp (fun _ : ℕ => P.Element) 1),
      pathRightHandSides toCompletion (Cylinder.movingHessian e F) Bd ⊔
        fieldDirections e F (S.map σ) = ⊤ →
      ∀ W : Submodule ℝ (FieldPaths e × Completion (PairFields e)),
        IsClosed (W : Set (FieldPaths e × Completion (PairFields e))) →
        (∀ dq ∈ S, ∀ d, fderiv ℝ m.map ((r, a), w) (dq, d) ∈ W) → freeRows e ≤ W → W = ⊤ :=
    fun S htop W hW hrange hfree => hw.eq_top_of_weighted_solutions hR hε hFe hGη hη hη' hηπ
      hη'0 (hGe (r, a)) hβ.1 hαn hβn hend hC (hvel ε hε hε₃ m w hw) h₂ hinjm hinjp
      (surjective_shiftedHessianEnd hβ.1 (hinjs (ρp / 2) 0 (by positivity)
        (by rw [abs_of_pos (by positivity)]; linarith) (by rwa [abs_zero])))
      (fun t v => hlin t (hC.1 t) v)
      (orderForms_fderiv_field_of_rest hev (hGe _ _ (lt_abs.2 (.inl (by linarith)))) hl hr' hβ.1)
      (fun dq t => hdir dq t (hC.1 t)) hσ0 le_rfl
      (fun g hg => exists_weighted_add_direction_eq hF.smooth hR hl hr' hκ hp hm hKd hKp hKm hD hε
        hεp hεm (by rintro _ ⟨dq, -, rfl⟩
                    exact isBddPairPath_exp_smul_of_rest hF.smooth hl hr' (hσ dq) (hσ0 dq) _)
        htop hg) hW hrange hfree
  -- the model at the parameter
  have : CompleteSpace (velocityPairs e F m.primitive) :=
    completeSpace_velocityPairs hF.smooth _
  refine hasRegularityModel_of_slice (freeRows e) m.contDiff_map hzero hFred
    (hfill _ ?_) (fun honto => hfill ⊥ ?_) fun O hO => ?_
  · rw [← Submodule.map_comp]
    exact sup_fieldDirections_eq_top hF.smooth hR hl hr' hκ hp hm hKd hKp hKm hM hGd hGc hsol hdd
      hd'c hrate hdb hD hKd' hadj hBp hBm (by rintro _ ⟨dq, -, rfl⟩; exact hσ _)
      (eq_zero_of_orthogonal_surfaceDirections H K hT hρ₀ hc₀ hout hF.smooth hFe hr hα.1 hβ.1 hsol
        hirr hσ₁ hσ₂ fun _ _ _ _ => Submodule.subset_span (mem_univ _))
  · refine (sup_fieldDirections_eq_top_iff hF.smooth hR hl hr' hκ hp hm hKd hKp hKm hM hGd hGc
      hsol hdd hd'c hrate hdb hD hKd' hadj hBp hBm (fun s hs => ?_)).2 fun c hc => ?_
    · rw [Submodule.map_bot, Submodule.mem_bot] at hs
      rw [hs]
      exact (Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)
    · obtain ⟨u, hu, h⟩ := honto c hc
      exact ⟨0, Submodule.zero_mem _, u, hu, fun t => by simpa using h t⟩
  · obtain ⟨N, hN, hev⟩ := hnear ε hε hε₄ m hC.1 w hw O hO
    refine ⟨N, hN, ?_⟩
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto a).eventually hev] with x hx v
      hv hvN
    refine (hx v hv hvN).elim fun g h₁ => h₁.2.elim fun α' h₂ => h₂.2.elim fun β' h₃ =>
      h₃.2.2.2.elim fun hC₁ h₄ => h₄.elim fun w' h₅ => ?_
    have hg := h₁.1
    have hα' := h₂.1
    have hβ' := h₃.1
    have hsol' := h₃.2.1
    have hslice := h₃.2.2.1
    have hw' := h₅.2
    have hO' := h₅.1
    have hC₂ : IsEndPath e α' β'
        (densityComponents e F fun t => gaugeTransform (F t) g (v t)) :=
      IsEndPath.densityComponents hF.smooth hFe
        ⟨hsol'.1, hsol'.2.1, hsol'.2.2.2.1, hsol'.2.2.2.2⟩ hα'.1 hβ'.1
    refine ⟨w', hO', MovingVelocityModel.Reads.map_eq_zero
      (fun t ht => hFe t (le_abs.2 (.inr (by linarith)))) hr'
      (fun t ht => hGe _ t (lt_abs.2 (.inr (by linarith)))) (horth _) hsol' hα' hβ'.1 hslice hC₂
      hw', fun h => ?_⟩
    exact isOntoSolution_of_gaugeTransform hg (fun t B hB => hfam.covariant (r, x) g hg t B hB)
      (hv.1.elim fun _ h₁ => h₁.2.elim fun _ h₂ => h₂.2.1)
      (isOntoSolution_of_surfaceReads H K hM hnd hT hρ₀ hc₀ hout hF hFe hε hα' hβ' hsol' hw' h)

/-- **The models of good coefficients** at constant data: over the surfaces at the middle
parameter every irreducible solution has a regularity model. -/
theorem exists_goodChoiceModels (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P.toPerturbationFamily π) :
    ∀ C : Homotopy P.toPerturbationFamily π P.toPerturbationFamily π,
      (∀ t, C.frame t = e) → (∀ t, C.coeff t = 0) →
      ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
        (∀ t, T + 1 ≤ |t| → F t = e) →
        ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
          ∀ A ∈ pathPiece P.toPerturbationFamily π F (surfaceGradient C C T 0 (1 / 2, a)) k,
            HasRegularityModel
              (fun a => pathPiece P.toPerturbationFamily π F
                (surfaceGradient C C T 0 (1 / 2, a)) k)
              (fun a A => IsOntoSolution e F (surfaceGradient C C T 0 (1 / 2, a)) A)
              (pathClass e F) dirs a A :=
  fun C _ _ _ hT _ hF hFe => ⟨1, one_pos, univ, fun _ _ _ _ hA =>
    hasRegularityModel_pathPiece_surface C C (ρ₀ := fun _ _ => 0) hM hπ.2.1 hT contDiff_const
      (fun _ _ => rfl) (fun _ _ _ => rfl) hF hFe (by norm_num) hA⟩

end Surface

end FarTopology.InstantonClosed

end

/-
Regularity models at the pairs of the pieces of a contraction with surfaces.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermUnique
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingFill
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularPairDirections
import Canon.InstantonFloer.Closed.Proofs.Generic.SurfaceModel
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityRange
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ParameterModel

/-!
# Regularity models along contractions with surfaces

Along a fixed path of frames a pair of a parameter and a solution in a piece is a zero of the
moving model with the parameter counted to the unknown.  The derivative is Fredholm, its range
with the surfaces of all sequences and the free rows is everything, the pair is transversely cut
out exactly where the column of the parameter suffices, and near pairs are near zeros.  So the
pieces of the contractions along segments of coefficients have regularity models.

## Main results

* `FarTopology.InstantonClosed.isRegularPair_of_sub_mem_freeRows`: regular from the model.
* `FarTopology.InstantonClosed.exists_surfaceFredholmFill`: the data at a solution.
* `FarTopology.InstantonClosed.hasRegularityModel_contractionPiece`: the model at a pair.
* `FarTopology.InstantonClosed.exists_models_contractionPiece_segment`: along a segment of
  coefficients.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}

section Family

variable {P : PerturbationFamily e} {P' : PerturbationFamily e'}

omit [ConnectedSpace M] in
/-- The damped term has the forms of the term of the linearised operator. -/
theorem formPart_dampedTerm_eq {η : ℝ → P.Element} {η' : ℝ → P'.Element}
    {G : ℝ → Form M → Form M}
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {K : ℝ → End ℝ (PairFields e)} {d : ℝ → ℝ}
    (hD : IsMovingOperator e F K fun u t => pathLinearization e F G A u t - (d t • (u t).1, 0))
    (t : ℝ) (v : PairFields e) :
    formPart (movingPathTerm P P' F hF η η' t (hA t) v) = formPart (K t v) :=
  formPart_eq_of_isMovingOperator (isMovingOperator_pathLinearization P P' F hF η η' hG hA) hD
    (fun u s => by simp)
    (u := ⟨fun _ => toPair ((frameFields e (F t)).symm v),
      const_mem_smoothPaths (isSmoothPair_toPair _)⟩)
    (by
      show frameFields e (F t) (smoothField (F t) _ t) = v
      rw [show smoothField (F t) (⟨fun _ => toPair ((frameFields e (F t)).symm v),
          const_mem_smoothPaths (isSmoothPair_toPair _)⟩ : smoothPaths M) t =
          (frameFields e (F t)).symm v from toPair_injective (by rw [toPair_smoothField])]
      exact LinearIsometryEquiv.apply_symm_apply _ _)

variable {π : P.Element} {π' : P'.Element} (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
  {T : ℝ} {c₀ : ℝ → ℝ → ℕ → ℝ} {ρ₀ : ℝ → ℝ → P.Element} (hT : 1 ≤ T)
  (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
  (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {hGc : ∀ q t b, IsConnection b → IsConnection (surfaceGradient H K T c₀ q t b)}
  {α₀ : Form M} {hα₀ : IsConnection α₀} {ε : ℝ}
  (m : MovingVelocityModel e F hF (surfaceGradient H K T c₀) hGc hα₀ ε (T + 1))
  {r : ℝ} {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M} {A : ℝ → Form M}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hA : IsPathSolution e F (surfaceGradient H K T c₀ (r, a)) α β A)
  (hnd : ∀ c ∈ criticalSet P π, IsNondegenerate P π c)
  (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π)

include hT hρ₀ hc₀ hout hFe hM hA hnd hα hβ in
-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
/-- **Regular from the model**: where the derivative in the parameter and in the unknown gives
everything modulo the free rows, the pair which the model reads is transversely cut out. -/
theorem isRegularPair_of_sub_mem_freeRows (hε : 0 < ε)
    {hC : ∀ t, IsConnection (densityComponents e F A t)}
    {w : Completion (PairFields e) × velocityPairs e F m.primitive}
    (hw : m.Reads (densityComponents e F A) hC w)
    (h : ∀ l, ∃ (τ : ℝ) (d : Completion (PairFields e) × velocityPairs e F m.primitive),
      l - fderiv ℝ m.map ((r, a), w) ((τ, 0), d) ∈ freeRows e) :
    IsRegularPair H K T (c₀ + surfaceCoeff P T a) (fun _ => F) (r, A) := by
  have hR : (0 : ℝ) ≤ T + 1 := by linarith
  obtain ⟨hl, hr⟩ := constant_rays hR hFe
  obtain ⟨η, η', σ, hη, hη', hηπ, hη0, hG, hlin, hσs, -, -, hdir, hcol, -⟩ :=
    exists_surfaceModelData H K hT hρ₀ hc₀ hout m hFe hα.1 hβ.1 hA
  obtain ⟨d, d', K₀, B, Bp, Bm, C, κ, μp, μm, hκ, hgp, hgm, hK, hKp, hKm, -, hd, hd'c, hrate,
    hdb, hD, hBp, hBm, K', B', hK', hadj⟩ :=
    exists_twoGradientDampedData hG hF hR hFe hη hη' hηπ hη0 hα.1 hβ.1 (hnd α hα) (hnd β hβ) hA
  set Q : Submodule ℝ (ℝ × lp (fun _ : ℕ => P.Element) 1) := ℝ ∙ ((1 : ℝ), 0)
  have hsolv := MovingVelocityModel.forall_solvable_of_sub_mem_freeRows (m := m) (q := (r, a)) hw
    hR hl hr hK (fun t v => by rw [hlin t (hC t) v, map_neg,
      formPart_dampedTerm_eq hG hA.1 hD t v, map_neg])
    (Q := Q) (σ := σ) (fun dq _ => hσs dq) (fun dq _ t => by rw [hdir dq t (hC t), map_neg])
    (hFe _ (by rw [abs_neg, abs_of_nonneg hR])) hε hκ hgp hgm hKp hKm hM
    (hasChainRule_twoGradient hG F) (fun g hg t b hb => twoGradient_gaugeTransform hG hg t hb)
    hA hd hd'c hrate hdb hD hK' hadj hBp hBm fun l => ?_
  · intro c hc
    obtain ⟨dq, hdq, u, hu, heq⟩ := hsolv c hc
    obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hdq
    refine ⟨τ, u, hu, fun t => ?_⟩
    rw [← heq t, show (τ • ((1 : ℝ), 0) : ℝ × lp (fun _ : ℕ => P.Element) 1) = (τ, 0) by simp,
      hcol τ t]
    simp only [parametrisedLinearization, sub_eq_add_neg]
    rfl
  · refine (h l).elim fun τ hτ => hτ.elim fun v hv => ?_
    exact Exists.intro (τ, 0) ⟨Submodule.mem_span_singleton.2 ⟨τ, by simp⟩, v, hv⟩

end Family

variable {P : PerturbationSpace e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P.toPerturbationFamily π P' π')
  (K : Homotopy P' π' P.toPerturbationFamily π) {T : ℝ} {c₀ : ℝ → ℝ → ℕ → ℝ}
  {ρ₀ : ℝ → ℝ → P.Element} (hT : 1 ≤ T)
  (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
  (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hnd : ∀ c ∈ criticalSet P.toPerturbationFamily π, IsNondegenerate P.toPerturbationFamily π c)

include hT hρ₀ hc₀ hout hFe hM hnd in
-- the fields on the completions unfold slowly
set_option maxHeartbeats 1600000 in
/-- **The data of the model at a solution**: for small weights the derivative in the unknown is
Fredholm, its range with all directions and the free rows is everything, and with the column of
the parameter and the free rows it is everything where the pair is transversely cut out. -/
theorem exists_surfaceFredholmFill {r : ℝ} (hr : r ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M}
    (hα : α ∈ criticalSet P.toPerturbationFamily π)
    (hβ : β ∈ criticalSet P.toPerturbationFamily π) {A : ℝ → Form M}
    (hA : IsPathSolution e F (surfaceGradient H K T c₀ (r, a)) α β A)
    (hirr : ∃ t, IsIrreducible (F t) (A t))
    {hGc : ∀ q t b, IsConnection b → IsConnection (surfaceGradient H K T c₀ q t b)} :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      ∀ (m : MovingVelocityModel e F hF (surfaceGradient H K T c₀) hGc hα.1 ε (T + 1))
        (hC : IsEndPath e α β (densityComponents e F A)) w,
        m.Reads (densityComponents e F A) hC.1 w →
        ((fderiv ℝ m.map ((r, a), w)).comp (ContinuousLinearMap.inr ℝ
          (ℝ × lp (fun _ : ℕ => P.Element) 1)
          (Completion (PairFields e) × velocityPairs e F m.primitive))).IsFredholm ∧
        (∀ W : Submodule ℝ (FieldPaths e × Completion (PairFields e)),
          IsClosed (W : Set (FieldPaths e × Completion (PairFields e))) →
          (∀ dq ∈ (⊤ : Submodule ℝ (ℝ × lp (fun _ : ℕ => P.Element) 1)), ∀ d,
            fderiv ℝ m.map ((r, a), w) (dq, d) ∈ W) → freeRows e ≤ W → W = ⊤) ∧
        (IsRegularPair H K T (c₀ + surfaceCoeff P.toPerturbationFamily T a) (fun _ => F) (r, A) →
          ∀ W : Submodule ℝ (FieldPaths e × Completion (PairFields e)),
          IsClosed (W : Set (FieldPaths e × Completion (PairFields e))) →
          (∀ dq ∈ ℝ ∙ ((1 : ℝ), (0 : lp (fun _ : ℕ => P.Element) 1)), ∀ d,
            fderiv ℝ m.map ((r, a), w) (dq, d) ∈ W) → freeRows e ≤ W → W = ⊤) := by
  have hR : (0 : ℝ) ≤ T + 1 := by linarith
  have hl := (constant_rays hR hFe).1
  have hr' := (constant_rays hR hFe).2
  have hGe := (isConnection_surfaceGradient H K hT hρ₀ hc₀ hout).2
  -- the data that do not depend on the weight
  refine (exists_surfaceElements H K hT hρ₀ hc₀ hout).elim fun c h => h.elim fun c' h => ?_
  have hc := h.1
  have hc' := h.2.1
  have hrest := h.2.2.1
  have hGq := h.2.2.2.2
  have hη : ∀ j, IsBddSmooth j fun t => c (t, (r, a)) := fun j =>
    (isBddSmooth_const _ j).comp_time hc.contDiff hc.bound
  have hη' : ∀ j, IsBddSmooth j fun t => c' (t, (r, a)) := fun j =>
    (isBddSmooth_const _ j).comp_time hc'.contDiff hc'.bound
  refine (exists_twoGradientDampedData (hGq (r, a)) hF hR hFe hη hη'
    (fun t ht => (hrest t _ ht).1) (fun t ht => (hrest t _ ht).2) hα.1 hβ.1 (hnd α hα) (hnd β hβ)
    hA).elim fun d h => h.elim fun d' h => h.elim fun K₀ h => h.elim fun B h => h.elim fun Bp h =>
    h.elim fun Bm h => h.elim fun C₀ h => h.elim fun κ h => h.elim fun μp h => h.elim fun μm h =>
    ?_
  have hκ := h.1
  have hgp := h.2.1
  have hgm := h.2.2.1
  have hK := h.2.2.2.1
  have hKp := h.2.2.2.2.1
  have hKm := h.2.2.2.2.2.1
  have hd := h.2.2.2.2.2.2.2.1
  have hd'c := h.2.2.2.2.2.2.2.2.1
  have hrate := h.2.2.2.2.2.2.2.2.2.1
  have hdb := h.2.2.2.2.2.2.2.2.2.2.1
  have hD := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hBp := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBm := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.elim fun K' h => h.elim fun B' h => ?_
  have hK' := h.1
  have hadj := h.2
  have hend : IsEndPath e α β A := ⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
  have hdens := IsEndPath.densityComponents hF hFe hend hα.1 hβ.1
  refine (MovingVelocityModel.exists_tendsto_pairVelocity (hF := hF)
    (G := surfaceGradient H K T c₀) (hG := hGc) (hα := hα.1) (R := T + 1) hdens hα.1
    hβ.1).elim fun δv hvel => ?_
  refine (exists_injective_shiftedHessianEnd hα.1 (hnd α hα)).elim fun μ hinjα => ?_
  refine (exists_injective_shiftedHessianEnd hβ.1 (hnd β hβ)).elim fun ν hinjβ => ?_
  refine (exists_eigen_gap hβ.1 (hnd β hβ)).elim fun γ hgap => ?_
  have hγ := half_pos hgap.1
  have hsurj := (exists_velocityGap (π := π) isConnection_trivial hβ.1 (hnd β hβ)
    (p := γ / 2) hγ fun x u hu h0 => by
      simpa [abs_of_pos hγ] using
        hgap.2 (γ / 2) (by rw [abs_of_pos hγ]; linarith) x u hu h0).2.1
  refine ⟨min (min δv (min (μ / 2) ν)) (min μp μm),
    lt_min (lt_min hvel.1 (lt_min (half_pos hinjα.1) hinjβ.1)) (lt_min hgp.pos hgm.pos),
    fun ε hε hεδ m hC w hw => ?_⟩
  simp only [lt_min_iff] at hεδ
  have hεv := hεδ.1.1
  have hεμ := hεδ.1.2.1
  have hεν := hεδ.1.2.2
  have hεp := hεδ.2.1
  have hεm := hεδ.2.2
  have h₂ := hinjα.2 (2 * ε) 0 (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
    (by rw [abs_zero]; exact hinjα.1)
  have hinjm := hinjα.2 ε (-ε) hε.ne' (by rw [abs_of_pos hε]; linarith)
    (by rw [abs_neg, abs_of_pos hε]; linarith)
  have hinjp := hinjβ.2 (-ε) ε (neg_ne_zero.2 hε.ne') (by rw [abs_neg, abs_of_pos hε]; linarith)
    (by rw [abs_of_pos hε]; linarith)
  refine (exists_surfaceModelData H K hT hρ₀ hc₀ hout m hFe hα.1 hβ.1 hA).elim fun η h =>
    h.elim fun η' h => h.elim fun σ h => ?_
  have hηs := h.1
  have hη's := h.2.1
  have hηπ := h.2.2.1
  have hη0 := h.2.2.2.1
  have hG := h.2.2.2.2.1
  have hlin := h.2.2.2.2.2.1
  have hσs := h.2.2.2.2.2.2.1
  have hσ₁ := h.2.2.2.2.2.2.2.1
  have hσ0 := h.2.2.2.2.2.2.2.2.1
  have hdir := h.2.2.2.2.2.2.2.2.2.1
  have hcol := h.2.2.2.2.2.2.2.2.2.2.1
  have hseq := h.2.2.2.2.2.2.2.2.2.2.2
  have hGe' : ∀ t, T + 1 < |t| → surfaceGradient H K T c₀ (r, a) t =
      P.toPerturbationFamily.gradient π := hGe _
  -- the late value of the derivative of the field
  have hlate : ∀ v, orderForms e (le_refl 2) (fderiv ℝ m.field
      (T + 1 + 1, ((r, a), (trivialScale e).embed 2 (formField e β hβ.1)))
      (0, (0, (trivialScale e).embed 2 v))) = (trivialScale e).embed 2 (-formPart
        (extendedHessianEnd isConnection_trivial v - hessianEnd P.toPerturbationFamily π hβ.1 v)) :=
    fun v => by
    have habs : T + 1 < |T + 1 + 1| := by rw [abs_of_pos (by linarith)]; linarith
    have hF₁ : F (T + 1 + 1) = e := hFe _ habs.le
    have hev : ∀ᶠ s in 𝓝 (T + 1 + 1), F s = e :=
      ((continuous_abs.tendsto _).eventually (eventually_gt_nhds habs)).mono fun s hs => hFe s hs.le
    have h := m.orderForms_fderiv_field_of_moving hGq hl hr' (r, a) (T + 1 + 1)
      (A := fun _ => β) hβ.1 (by rw [densityComponents_of_eq _ hF₁]; exact hβ.1) v
    simp only [densityComponents_of_eq (fun _ : ℝ => β) hF₁] at h
    rw [h, movingPathTerm_eq_of_rest _ _ F hF _ _ hev (hrest _ _ habs).2]
    simp only [(hrest _ (r, a) habs).1, LinearMap.sub_apply]
  have fill : ∀ S : Submodule ℝ (ℝ × lp (fun _ : ℕ => P.Element) 1),
      pathRightHandSides toCompletion (Cylinder.movingHessian e F) B ⊔
        fieldDirections e F (S.map σ) = ⊤ →
      ∀ W : Submodule ℝ (FieldPaths e × Completion (PairFields e)),
        IsClosed (W : Set (FieldPaths e × Completion (PairFields e))) →
        (∀ dq ∈ S, ∀ d, fderiv ℝ m.map ((r, a), w) (dq, d) ∈ W) → freeRows e ≤ W → W = ⊤ :=
    fun S htop W hW hrange hfree =>
      hw.eq_top_of_weighted_solutions hR hε hFe hG hηs hη's hηπ hη0 hGe' hβ.1 (hnd α hα)
        (hnd β hβ) hend hC (hvel.2 ε hε hεv m w hw) h₂ hinjm hinjp hsurj
        (fun t v => hlin t (hC.1 t) v) hlate (fun dq t => hdir dq t (hC.1 t)) hσ0 le_rfl
        (fun g hg => exists_weighted_add_direction_eq hF hR hl hr' hκ hgp hgm hK hKp hKm hD hε
          hεp hεm (by
            rintro _ ⟨dq, -, rfl⟩
            exact isBddPairPath_exp_smul_of_rest hF hl hr' (hσs dq) (hσ0 dq) ε)
          htop hg) hW hrange hfree
  have hS : ∀ S : Submodule ℝ (ℝ × lp (fun _ : ℕ => P.Element) 1),
      ∀ v ∈ S.map σ, (v : PairPath M) ∈ sections e := by
    rintro S _ ⟨dq, -, rfl⟩
    exact hσs dq
  refine And.intro ?_ (And.intro (fill ⊤ ?_) fun hreg => fill _ ?_)
  · exact MovingVelocityModel.Reads.isFredholm_fderiv_of_injective (A := A) hR hε hFe hG hηs hη's
      hηπ hη0 (fun t ht => hGe' t (lt_abs.2 (.inr (by linarith)))) hβ.1 (hnd α hα) (hnd β hβ) hend
      hC h₂ hinjm hinjp hw
  · refine sup_fieldDirections_eq_top hF hR hl hr' hκ hgp hgm hK hKp hKm hM
      (hasChainRule_twoGradient (hGq (r, a)) F)
      (fun g hg t b hb => twoGradient_gaugeTransform (hGq (r, a)) hg t hb) hA hd hd'c hrate hdb hD
      hK' hadj hBp hBm (hS ⊤) fun v hv hv1 horth hvS =>
        eq_zero_of_orthogonal_surfaceDirections H K hT hρ₀ hc₀ hout hF hFe hr hα.1 hβ.1 hA hirr
          hσ₁ hseq (dirs := univ) (fun k i ρ _ => Submodule.subset_span (mem_univ _)) v hv hv1
          horth fun s ⟨b, _, hb⟩ => hb ▸ hvS _ ⟨(0, b), Submodule.mem_top, rfl⟩
  · rw [Submodule.map_span, Set.image_singleton]
    refine (sup_fieldDirections_column_eq_top_iff hF hR hl hr' hκ hgp hgm hK hKp hKm hM
      (hasChainRule_twoGradient (hGq (r, a)) F)
      (fun g hg t b hb => twoGradient_gaugeTransform (hGq (r, a)) hg t hb) hA hd hd'c hrate hdb hD
      hK' hadj hBp hBm (hσs _) fun t => ?_).2 hreg
    rw [hcol 1 t, one_smul]
    rfl

include hT hρ₀ hc₀ hout hFe hM hnd in
-- the fields on the completions unfold slowly
set_option maxHeartbeats 1600000 in
/-- **The model at a pair of a piece**, for the sequences near every given one. -/
theorem hasRegularityModel_contractionPiece (hFs : IsSmoothFramePath e F) {k : ℕ}
    {a : lp (fun _ : ℕ => P.Element) 1} {p : ℝ × (ℝ → Form M)}
    (hp : p ∈ contractionPiece H K T c₀ F k a) :
    HasRegularityModel (contractionPiece H K T c₀ F k)
      (fun a p => IsRegularPair H K T (c₀ + surfaceCoeff P.toPerturbationFamily T a) (fun _ => F) p)
      (fun p => (p.1, pathClass e F p.2)) univ a p := by
  rcases p with ⟨r, A⟩
  have hrI := hp.1
  have hAp := hp.2
  have hR : (0 : ℝ) ≤ T + 1 := by linarith
  have hl := (constant_rays hR hFe).1
  have hr' := (constant_rays hR hFe).2
  have hr : r ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
    ⟨(lt_add_of_pos_right _ (by positivity)).trans_le hrI.1,
      hrI.2.trans_lt (sub_lt_self _ (by positivity))⟩
  have hfam := isGradientFamily_surfaceGradient (H := H) (K := K) (by linarith : (0 : ℝ) ≤ T)
    hρ₀.continuous hc₀ hout
  have hGc := (isConnection_surfaceGradient H K hT hρ₀ hc₀ hout).1
  have hGe := (isConnection_surfaceGradient H K hT hρ₀ hc₀ hout).2
  refine hAp.1.elim fun α h => h.2.elim fun β h' => ?_
  have hα := h.1
  have hβ := h'.1
  have hA := h'.2
  have hirr : ∃ t, IsIrreducible (F t) (A t) :=
    ⟨0, isIrreducible_of_mem_pathPiece hfam hFs hFe hAp 0⟩
  refine (exists_surfacePoint H K hT hρ₀ hc₀ hout hFs.smooth hFe hA hα hβ.1).elim
    fun δ₁ hpoint => ?_
  refine (exists_surfaceFredholmFill (hF := hFs.smooth) H K hT hρ₀ hc₀ hout hFe
    hM hnd hr hα hβ hA hirr (hGc := hGc)).elim fun δ₂ hdata => ?_
  have hS : Icc (1 / 4 : ℝ) (3 / 4) ×ˢ
      Metric.ball (0 : lp (fun _ : ℕ => P.Element) 1) (‖a‖ + 1) ∈ 𝓝 (r, a) :=
    prod_mem_nhds (Icc_mem_nhds hr.1 hr.2)
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_add_one _)))
  refine (exists_nhds_pathClass_reads (hF := hFs.smooth) (hG := hGc) (hα := hα.1) hfam hFs hFe hS
    (hasUniformPathJetBounds_surfaceGradient H K hT hρ₀ hc₀ hout hFs hFe isCompact_Icc (‖a‖ + 1))
    hα hβ hAp hl hr' hA).elim fun δ₃ hnear => ?_
  refine (exists_between (lt_min hpoint.1 (lt_min hdata.1 hnear.1))).elim fun ε hε' => ?_
  have hε := hε'.1
  have hεlt : ε < δ₁ ∧ ε < δ₂ ∧ ε < δ₃ := by simpa only [lt_min_iff] using hε'.2
  refine (hpoint.2 ε hε hεlt.1.le).elim fun m h₁ => h₁.elim fun hC h₁ => h₁.elim fun w h₁ => ?_
  have hw := h₁.1
  have h0 := h₁.2
  have hd := hdata.2 ε hε hεlt.2.1 m hC w hw
  have hfill := hd.2.1
  have hfillReg := hd.2.2
  have hker := (finiteness_of_isFredholm hd.1).1
  have hcl := (finiteness_of_isFredholm hd.1).2.1
  have hcok := (finiteness_of_isFredholm hd.1).2.2
  have := P.toPerturbationFamily.completeSpace_element
  have : CompleteSpace (velocityPairs e F m.primitive) :=
    completeSpace_velocityPairs hFs.smooth _
  refine hasRegularityModel_of_parameter (freeRows e) isOpen_univ (mem_univ ((r, a), w))
    m.contDiff_map.contDiffOn h0 hcl (fun l => ?_) (fun hreg l => ?_) fun O hO => ?_
  · refine (forall_sub_mem_of_closed_fill hcl hfill l).elim fun dq h => h.2.elim fun d hl' => ?_
    exact ⟨dq.1, dq.2, Submodule.subset_span (mem_univ _), d, hl'⟩
  · refine (forall_sub_mem_of_closed_fill hcl (hfillReg hreg) l).elim fun dq h => h.2.elim
      fun d hl' => (Submodule.mem_span_singleton.1 h.1).elim fun τ hτ => ?_
    have hdq : dq = ((τ, 0) : ℝ × lp (fun _ : ℕ => P.Element) 1) := hτ ▸ by simp
    exact ⟨τ, d, hdq ▸ hl'⟩
  · refine (hnear.2 ε hε hεlt.2.2 m hC.1 w hw O hO).elim fun N h => ?_
    have hN := h.1
    have hev := h.2
    rw [nhds_prod_eq, eventually_prod_iff] at hev
    refine hev.elim fun pr h => h.2.elim fun pa h' => ?_
    refine ⟨{x | pr x} ×ˢ N, prod_mem_nhds h.1 hN, h'.1.mono fun q hq v hv hvN => ?_⟩
    rcases v with ⟨s, V⟩
    refine (h'.2 hvN.1 hq V hv.2 hvN.2).elim fun g h₁ => h₁.2.elim fun α' h₂ => h₂.2.elim
      fun β' h₃ => h₃.2.2.2.elim fun hC' h₄ => h₄.elim fun w' h₅ => ?_
    have hg := h₁.1
    have hα' := h₂.1
    have hβ' := h₃.1
    have hV := h₃.2.1
    have hslice := h₃.2.2.1
    have hmem := h₅.1
    have hw' := h₅.2
    have hend := IsEndPath.densityComponents hFs.smooth hFe
      ⟨hV.1, hV.2.1, hV.2.2.2.1, hV.2.2.2.2⟩ hα'.1 hβ'.1
    refine (exists_surfaceElements H K hT hρ₀ hc₀ hout).elim fun c h₆ => h₆.elim fun c' h₆ => ?_
    have hGq := h₆.2.2.2.2
    refine ⟨s, w', hmem, MovingVelocityModel.Reads.map_eq_zero (P := P.toPerturbationFamily)
      (π := π) (m := m) (q := (s, q))
      (fun t ht => hFe t (le_abs.2 (.inr (by linarith)))) hr'
      (fun t ht => hGe _ t (lt_abs.2 (.inr (by linarith))))
      (fun t b hb => hGq (s, q) t b hb ▸
        isGaugeOrthogonal_twoGradient P.toPerturbationFamily P' _ _ hb)
      hV hα' hβ'.1 hslice hend hw', fun hsurj => ?_⟩
    have hreg := isRegularPair_of_sub_mem_freeRows H K hT hρ₀ hc₀ hout hFe m hM hV hnd hα' hβ'
      hε hw' hsurj
    simpa only [gaugeTransform_star_gaugeTransform hg] using
      hreg.gaugeTransform (star_mem_gaugeGroup hg) hV.1

omit hρ₀ hc₀ hout in
include hT hFe hM in
/-- **Models along a segment of coefficients**, for an admissible perturbation. -/
theorem exists_models_contractionPiece_segment (hπ : IsAdmissible P.toPerturbationFamily π)
    (hFs : IsSmoothFramePath e F) {η η' : ℝ → P.Element} (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ t, T + 1 ≤ |t| → η t = 0) (hη' : ContDiff ℝ ∞ η')
    (hη'0 : ∀ t, T + 1 ≤ |t| → η' t = 0) :
    ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
      ∀ p ∈ contractionPiece H K T
        (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
        HasRegularityModel (contractionPiece H K T
            (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
          (fun a p => IsRegularPair H K T
            ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
              surfaceCoeff P.toPerturbationFamily T a) (fun _ => F) p)
          (fun p => (p.1, pathClass e F p.2)) dirs a p := by
  have hstep : ContDiff ℝ ∞ fun p : ℝ × ℝ => contractionStep p.1 :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  refine ⟨1, one_pos, univ, fun k a _ p hp => hasRegularityModel_contractionPiece H K
    (ρ₀ := fun r t => (1 - contractionStep r) • η t + contractionStep r • η' t) hT
    (((contDiff_const.sub hstep).smul (hη.comp contDiff_snd)).add
      (hstep.smul (hη'.comp contDiff_snd)))
    (fun _ _ => rfl) (fun r t ht => by simp [hη0 t ht, hη'0 t ht]) hFe hM hπ.2.1 hFs hp⟩

end FarTopology.InstantonClosed

end

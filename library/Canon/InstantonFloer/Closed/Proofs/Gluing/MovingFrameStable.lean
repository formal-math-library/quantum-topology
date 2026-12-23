/-
Framings of switch squares stay framings where the frames move with the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameFamilyFramed
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFrameTerms

/-!
# Stability along moving frames

Let paths of frames be smooth in a parameter, the time and the point and rest at the first outside
one interval, and let two gradients be fixed.  Along a curve of parameters and of paths with ends
the switch operators near a point are moving operators along translates of the members, which
form a family at rest outside one interval, with terms continuous in all parameters.  So every
framing of one of them frames the nearby ones continuously.

## Main results

* `FarTopology.InstantonClosed.exists_isContinuousFraming_movingFrames`: stability.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}

omit [T2Space M] [ConnectedSpace M] in
/-- **Switch operators are translated deformed operators.** -/
theorem isMovingOperator_switchOperator {F : ℝ → OrientedFrame o}
    {K : ℝ → End ℝ (PairFields e)} {L : ℝ → Pair M → Pair M}
    (h : IsMovingOperator e F K (pathOperator L fun _ => 0)) (a b : ℝ) :
    IsMovingOperator e (fun t => F (t - a))
      (fun t => K (t - a) + Real.smoothTransition (-(t - b)) •
        deformIncrement e (F (t - a)) (K (t - a)))
      (switchOperator L (a, b)) := by
  convert (h.deformed fun t => Real.smoothTransition (-(t - (b - a)))).translate a using 1
  · funext t
    simp only [deformedMovingTerm, sub_sub, add_sub_cancel]
  · funext u
    rw [← pathOperator_shift, shift_shift, add_neg_cancel, shift_zero]
    simp only [sub_sub, add_sub_cancel]
    rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The translates of a family by the values of a smooth function are a smooth family. -/
theorem contMDiff_translated_frames {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    ContMDiff (𝓘(ℝ, (ℝ × ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : ((ℝ × ℝ) × ℝ) × M =>
        e.transition (F q.1.1.1 (q.1.2 - φ q.1.1.2)) q.2 i j := by
  have h : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2 - φ q.1.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.sub (hφ.comp (contDiff_snd.comp contDiff_fst)))
  have h' : ContMDiff (𝓘(ℝ, (ℝ × ℝ) × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun q : ((ℝ × ℝ) × ℝ) × M =>
        (((q.1.1.1, q.1.2 - φ q.1.1.2) : ℝ × ℝ), q.2) :=
    ContMDiff.prodMk
      (f := fun q : ((ℝ × ℝ) × ℝ) × M => ((q.1.1.1, q.1.2 - φ q.1.1.2) : ℝ × ℝ))
      (g := Prod.snd) (h.comp_contMDiff contMDiff_fst) contMDiff_snd
  have hc := (hF i j).comp h'
  simp only [Function.comp_def] at hc
  exact hc

omit [T2Space M] [ConnectedSpace M] in
/-- **Rates of a switched term**, from those of the term, where the frames are the first at both
ends. -/
theorem exists_rates_switchedTerm {F : ℝ → OrientedFrame o} {a : ℝ}
    (hl : ∀ t, t ≤ -a → F t = e) {K : ℝ → End ℝ (PairFields e)}
    {Km Kp : End ℝ (PairFields e)}
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Ym Yp X Xp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB₀ : ∀ t (u : PairFields e), B₀ t u = (K t u : Completion (PairFields e))) {b c : ℝ}
    (hB : ∀ t (u : PairFields e), B t u = ((K (t - b) + Real.smoothTransition (-(t - c)) •
      deformIncrement e (F (t - b)) (K (t - b))) u : Completion (PairFields e)))
    (hYm : ∀ u : PairFields e, Ym u = (Km u : Completion (PairFields e)))
    (hYp : ∀ u : PairFields e, Yp u = (Kp u : Completion (PairFields e)))
    (hX : ∀ u : PairFields e, X u =
      ((Km + (1 : ℝ) • deformIncrement e e Km) u : Completion (PairFields e)))
    (hXp : ∀ u : PairFields e, Xp u = (Kp u : Completion (PairFields e)))
    {C κ : ℝ} (hκ : 0 ≤ κ) (hm : ∀ t, t ≤ 0 → ‖B₀ t - Ym‖ ≤ C * Real.exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B₀ t - Yp‖ ≤ C * Real.exp (-κ * t)) :
    ∃ C', (∀ t, t ≤ 0 → ‖B t - X‖ ≤ C' * Real.exp (κ * t)) ∧
      ∀ t, 0 ≤ t → ‖B t - Xp‖ ≤ C' * Real.exp (-κ * t) := by
  obtain ⟨C', hm', hp'⟩ := exists_exp_rates_translate B₀ hκ hm hp b
  refine exists_exp_rates_of_le B (B₀.compContinuous ⟨fun t => t - b, continuous_sub_right _⟩)
    (N := max (a + |b|) (|c| + 1)) hκ hm' hp' (fun t ht _ => ?_) fun t ht _ => ?_
  · have h₁ : t ≤ -(a + |b|) := ht.trans (neg_le_neg (le_max_left _ _))
    have h₂ : t ≤ -(|c| + 1) := ht.trans (neg_le_neg (le_max_right _ _))
    refine norm_deformed_extension_sub_le e (σ := 1) (K := K (t - b)) (K' := Km)
      (right_mem_Icc.2 zero_le_one) (fun u => ?_) hX (hB₀ _) hYm
    rw [hB, Real.smoothTransition.one_of_one_le (by linarith [neg_abs_le c]),
      hl (t - b) (by linarith [neg_abs_le b])]
  · have h₂ : |c| + 1 ≤ t := (le_max_right _ _).trans ht
    refine norm_deformed_extension_sub_le e (σ := 0) (K := K (t - b)) (K' := Kp)
      (left_mem_Icc.2 zero_le_one) (fun u => ?_) (fun u => by rw [hXp, zero_smul, add_zero])
      (hB₀ _) hYp
    rw [hB, Real.smoothTransition.zero_of_nonpos (by linarith [le_abs_self c]), zero_smul,
      zero_smul]

/-- **Framings of switch squares in families of frames.**  Along moving data whose frames rest at
the first outside one interval and whose terms have lifts continuous in the parameter and converge
exponentially to ends with these gaps, every framing of a switch operator frames those nearby. -/
theorem exists_isContinuousFraming_switchFrames {F : ℝ → ℝ → OrientedFrame o} {R : ℝ}
    (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
    (hR : 0 ≤ R) (hl : ∀ q t, t ≤ -R → F q t = e) (hu : ∀ q t, R ≤ t → F q t = e)
    {Z : Type*} [TopologicalSpace Z] {r : Z → ℝ} (hr : Continuous r)
    {L : Z → ℝ → Pair M → Pair M} {K : Z → ℝ → End ℝ (PairFields e)}
    {B₀ : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : ∀ z, IsZeroOrderPath isConnection_trivial (K z) (B₀ z))
    (hlift : ∀ n, 2 ≤ n →
      ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t u,
          Bn z t ((trivialScale e).embed n u) = (trivialScale e).embed n (K z t u))
    (hop : ∀ z, IsMovingOperator e (F (r z)) (K z) (pathOperator (L z) fun _ => 0))
    {Km Kp : End ℝ (PairFields e)}
    {Ym Yp X Xp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hYm : ∀ u : PairFields e, Ym u = (Km u : Completion (PairFields e)))
    (hYp : ∀ u : PairFields e, Yp u = (Kp u : Completion (PairFields e)))
    (hX : ∀ u : PairFields e, X u =
      ((Km + (1 : ℝ) • deformIncrement e e Km) u : Completion (PairFields e)))
    (hXp : ∀ u : PairFields e, Xp u = (Kp u : Completion (PairFields e)))
    (hrate : ∀ z, ∃ κ > 0, ∃ C, (∀ t, t ≤ 0 → ‖B₀ z t - Ym‖ ≤ C * Real.exp (κ * t)) ∧
      ∀ t, 0 ≤ t → ‖B₀ z t - Yp‖ ≤ C * Real.exp (-κ * t))
    {μ γ : ℝ} (hp : IsEndGap toCompletion (Cylinder.movingHessian e (fun _ => e) 0) Xp μ)
    (hm : IsEndGap toCompletion (Cylinder.movingHessian e (fun _ => e) 0)
      (X - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)
    {z₀ : Z} {a₀ b₀ : ℝ} {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator (L z₀) (a₀, b₀)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝 (z₀, a₀, b₀), IsContinuousFraming
      (fun q : Z × ℝ × ℝ => switchOperator (L q.1) q.2)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg)
    (fun t ht => Real.smoothTransition.one_of_one_le (le_neg.1 ht.le))
    fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs01 : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨Bs, hBs, hBl⟩ := exists_switchFamily_frames hF hl hu hr hK hlift hs hs01
  -- the translates are taken from a bounded interval, to rest outside one interval
  let φ : ℝ → ℝ := fun x => a₀ + Real.sin (x - a₀)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.add (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))
  have hφb : ∀ x, |φ x| ≤ |a₀| + 1 := fun x =>
    (abs_add_le _ _).trans (add_le_add le_rfl (Real.abs_sin_le_one _))
  let F' : ℝ × ℝ → ℝ → OrientedFrame o := fun q t => F q.1 (t - φ q.2)
  let a' := R + |a₀| + 1
  have hF' : ∀ i j, ContMDiff (𝓘(ℝ, (ℝ × ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : ((ℝ × ℝ) × ℝ) × M => e.transition (F' q.1.1 q.1.2) q.2 i j :=
    contMDiff_translated_frames hF hφ
  have hF'p : ∀ q t, a' ≤ t → F' q t = e := fun q t ht =>
    hu _ _ (by linarith [(abs_le.1 (hφb q.2)).2])
  have hF'm : ∀ q t, t ≤ -a' → F' q t = e := fun q t ht =>
    hl _ _ (by linarith [(abs_le.1 (hφb q.2)).1])
  let q : Z × Icc (a₀ - 1) (a₀ + 1) × ℝ → Z × ℝ × ℝ := fun z => (z.1, (z.2.1 : ℝ), z.2.2)
  have hq : Continuous q := by fun_prop
  let r' : Z × Icc (a₀ - 1) (a₀ + 1) × ℝ → ℝ × ℝ :=
    fun z => (r z.1, a₀ + Real.arcsin ((z.2.1 : ℝ) - a₀))
  have hr' : Continuous r' := by
    refine (hr.comp continuous_fst).prodMk (continuous_const.add (Real.continuous_arcsin.comp ?_))
    fun_prop
  have hφr : ∀ z : Z × Icc (a₀ - 1) (a₀ + 1) × ℝ,
      a₀ + Real.sin (a₀ + Real.arcsin ((z.2.1 : ℝ) - a₀) - a₀) = z.2.1 := fun z => by
    rw [add_sub_cancel_left, Real.sin_arcsin (by linarith [z.2.1.2.1]) (by linarith [z.2.1.2.2]),
      add_sub_cancel]
  have hFr : ∀ z, F' (r' z) = fun t => F (r z.1) (t - z.2.1) := fun z =>
    funext fun t => congrArg (fun c => F (r z.1) (t - c)) (hφr z)
  obtain ⟨V, hV, hgV⟩ := exists_mem_nhds_isContinuousFraming_frames (F := F') hF' hF'p hF'm hr'
    (D := fun z => switchOperator (L z.1) ((z.2.1 : ℝ), z.2.2))
    (fun z => by rw [hFr z]; exact isMovingOperator_switchOperator (hop z.1) z.2.1 z.2.2)
    (fun z => hBs (q z))
    (fun n hn => (hBl n hn).elim fun Bn h => ⟨fun z => Bn (q z), h.1.comp hq, fun z => h.2 (q z)⟩)
    (fun z => by
      obtain ⟨κ, hκ, C, hm', hp'⟩ := hrate z.1
      obtain ⟨C', hm'', hp''⟩ := exists_rates_switchedTerm (F := F (r z.1)) (fun t => hl _ t)
        (B := Bs (q z)) (fun t u => (hK z.1).apply_coe t u)
        (fun t u => (hBs (q z)).apply_coe t u) hYm hYp hX hXp hκ.le hm' hp'
      exact ⟨κ, hκ, C', hp'', hm''⟩)
    hp hm (by positivity)
    (z₀ := (z₀, (⟨a₀, by linarith, by linarith⟩ : Icc (a₀ - 1) (a₀ + 1)), b₀)) hg
  let δ : Z × ℝ × ℝ → Z × Icc (a₀ - 1) (a₀ + 1) × ℝ := fun z =>
    (z.1, projIcc _ _ (by linarith) z.2.1, z.2.2)
  have hδ : Continuous δ := continuous_fst.prodMk
    ((continuous_projIcc.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have hδ₀ : δ (z₀, a₀, b₀) = (z₀, ⟨a₀, by linarith, by linarith⟩, b₀) :=
    Prod.ext rfl (Prod.ext (projIcc_of_mem (show a₀ - 1 ≤ a₀ + 1 by linarith)
      ⟨by linarith, by linarith⟩) rfl)
  refine ⟨δ ⁻¹' V ∩ univ ×ˢ (Icc (a₀ - 1) (a₀ + 1) ×ˢ univ), inter_mem
    (hδ.continuousAt.preimage_mem_nhds (hδ₀ ▸ hV)) (prod_mem_nhds univ_mem (prod_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith)) univ_mem)), ?_⟩
  obtain ⟨h₁, h₂⟩ := hgV.comp (γ := δ)
    (R := δ ⁻¹' V ∩ univ ×ˢ (Icc (a₀ - 1) (a₀ + 1) ×ˢ univ)) hδ.continuousOn fun z hz => hz.1
  have heq : ∀ z ∈ δ ⁻¹' V ∩ univ ×ˢ (Icc (a₀ - 1) (a₀ + 1) ×ˢ univ),
      switchOperator (L (δ z).1) (((δ z).2.1 : ℝ), (δ z).2.2) = switchOperator (L z.1) z.2 :=
    fun z hz => by
      simp only [δ, projIcc_of_mem (show a₀ - 1 ≤ a₀ + 1 by linarith) hz.2.2.1]
  exact ⟨fun z hz => (congrArg (fun D => g.IsFraming D _ _ _) (heq z hz)).mp (h₁ z hz),
    fun f hf y =>
    ⟨(h₂ f hf y).1.congr fun z hz => by simp only [heq z hz],
      fun k hk => ((h₂ f hf y).2 k hk).congr fun z hz => by simp only [heq z hz]⟩⟩

/-- **Framings stay framings along moving frames.**  A border which frames a switch square frames
continuously those of the nearby parameters and centres, the late Hessian being injective. -/
theorem exists_isContinuousFraming_movingFrames {F : ℝ → ℝ → OrientedFrame o}
    {G : ℝ → Form M → Form M} {η : ℝ → P.Element} {η' : ℝ → P'.Element} {a : ℝ}
    (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
    (ha : 0 ≤ a) (hFe : ∀ s t, a ≤ |t| → F s t = e)
    (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {α β : Form M} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc (0 : ℝ) 1)) {B : ℝ → ℝ → Form M}
    (hB : IsEndCurve e α β B) (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (p : ℝ × ℝ) {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator (fun t => pathOperatorAt e (F (r σ)) G t (B σ t)) p)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
      (fun z : ℝ × ℝ × ℝ => switchOperator
        (fun t => pathOperatorAt e (F (r z.1)) G t (B z.1 t)) z.2)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  have hFs : ∀ q i j, IsSmoothFamily fun t x => e.transition (F q t) x i j :=
    fun q i j => isSmoothFamily_transition_family F hF q i j
  have hl : ∀ q t, t ≤ -a → F q t = e := fun q t ht =>
    hFe q t (le_abs.2 (.inr (by linarith)))
  have hu : ∀ q t, a ≤ t → F q t = e := fun q t ht => hFe q t (ht.trans (le_abs_self t))
  choose Bp C κ hκ hK hm hp _ _ using fun z : Icc (0 : ℝ) 1 => exists_movingPath_of_ends P P'
    (F (r z)) (hFs (r z)) η η' ha (hFe (r z)) hη hη' hπ hπ' hα hβ (hB.1 z z.2).1
    (hB.1 z z.2).2.1 (hB.1 z z.2).2.2.1 (hB.1 z z.2).2.2.2
  have hrc : Continuous fun z : Icc (0 : ℝ) 1 => r z :=
    continuousOn_iff_continuous_domRestrict.1 hr
  obtain ⟨X, hX⟩ := exists_movedEnd_extension (e := e) P π hα 1
  obtain ⟨μ, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinj (endTerm_coe hβ)
  obtain ⟨g₁, hg₁, hgap⟩ := exists_movingGap_threshold (e := e) P π hα (σ := 1) (.inl rfl)
  obtain ⟨V, hV, hgV⟩ := exists_isContinuousFraming_switchFrames (Z := Icc (0 : ℝ) 1)
    (L := fun z t => pathOperatorAt e (F (r z)) G t (B z t)) hF ha hl hu hrc hK
    (fun n hn => exists_pathCurveLifts P P' hF hFe (η := fun _ => η) (η' := fun _ => η')
      (fun _ => hη) (fun _ => hη') (fun _ ε hε => .of_forall fun _ _ => by simpa using hε.le)
      (fun _ ε hε => .of_forall fun _ _ => by simpa using hε.le) hr hB hα hβ hn)
    (fun z => by
      rw [pathOperator_pathOperatorAt_zero]
      exact isMovingOperator_pathLinearization P P' (F (r z)) (hFs _) η η' hG (hB.1 z z.2).1)
    (endTerm_coe_eq_movedEndMap hα) (endTerm_coe_eq_movedEndMap hβ) hX
    (movedTerm_endTerm_coe P π hβ) (fun z => ⟨κ z, hκ z, C z, hm z, hp z⟩)
    (isEndGap_movingHessian e e isConnection_trivial rfl hgp)
    (hgap g₁ ⟨hg₁, le_rfl⟩ (fun _ => e) 0 rfl X hX)
    (z₀ := ⟨σ, hσ⟩) (a₀ := p.1) (b₀ := p.2) hg
  let γ : ℝ × ℝ × ℝ → Icc (0 : ℝ) 1 × ℝ × ℝ := fun z => (projIcc 0 1 zero_le_one z.1, z.2)
  have hγ : Continuous γ :=
    ((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk continuous_snd
  have hγ₀ : γ (σ, p) = (⟨σ, hσ⟩, p) := Prod.ext (projIcc_of_mem zero_le_one hσ) rfl
  refine ⟨γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ, inter_mem (mem_nhdsWithin_of_mem_nhds
    (hγ.continuousAt.preimage_mem_nhds (hγ₀ ▸ hV))) self_mem_nhdsWithin, ?_⟩
  obtain ⟨h₁, h₂⟩ := hgV.comp (γ := γ) (R := γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ) hγ.continuousOn
    fun z hz => hz.1
  have heq : ∀ z ∈ γ ⁻¹' V ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      switchOperator (fun t => pathOperatorAt e (F (r (γ z).1)) G t (B (γ z).1 t)) (γ z).2 =
        switchOperator (fun t => pathOperatorAt e (F (r z.1)) G t (B z.1 t)) z.2 := fun z hz => by
    simp only [γ, projIcc_of_mem zero_le_one hz.2.1]
  exact ⟨fun z hz => (congrArg (fun D => g.IsFraming D _ _ _) (heq z hz)).mp (h₁ z hz),
    fun f hf y =>
    ⟨(h₂ f hf y).1.congr fun z hz => by simp only [heq z hz],
      fun k hk => ((h₂ f hf y).2 k hk).congr fun z hz => by simp only [heq z hz]⟩⟩

end FarTopology.InstantonClosed

end

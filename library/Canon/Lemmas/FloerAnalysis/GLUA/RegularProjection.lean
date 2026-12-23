/-
A disc that projects to a regular disc is regular when no variation is killed by the projection.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.KernelField
import Canon.Lemmas.FloerAnalysis.GLUA.RegularInChart

/-!
# Regularity by projection

Let a disc `u` be carried to a disc `v` by a map `π` that is smooth near it, takes the tori to the
tori and intertwines the structures near its values.  The derivative of `π` takes the kernel of
the linearisation at `u` to that at `v`.  If both classes have index one, `v` is regular and no
kernel field along `u` except zero is killed by `dπ`, then the kernel at `u` has dimension at most
one and so the cokernel vanishes: `u` is regular.

## Main results

* `FloerAnalysis.GLUA.exists_kernel_projection`: the map of the kernels.
* `FloerAnalysis.GLUA.isRegularDisc_of_projection`: the criterion.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d e : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin e → ℂ) Y]

/-- The derivative of a map of the two manifolds at a point, between the model spaces. -/
def mapDeriv (π : X → Y) (z : X) : (Fin d → ℂ) →L[ℝ] (Fin e → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) π z

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {Tα' Tβ' : Set Y} {x' y' : Y} {Φ' : (ℝ × ℝ) × (Fin e → ℂ) → Y}
  {Ψ' : (ℝ × ℝ) × Y → Fin e → ℂ}
  {V' : Set ((ℝ × ℝ) × (Fin e → ℂ))} {W' : Set ((ℝ × ℝ) × Y)} {ρ' R' : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismPath 𝓘(ℝ, Fin e → ℂ) Y}

/-- The change from a chart family along a disc to one along its projection, with the properties
that multiplication of sections by its derivative uses. -/
theorem exists_projection_change [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℝ, Fin e → ℂ) ∞ Y] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα' Tβ' x' y' Φ' Ψ' V' W' ρ' R')
    {u : C(closedBall (0 : ℂ) 1, X)} {v : C(closedBall (0 : ℂ) 1, Y)}
    {ξ : TR.StripSections d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    {ξ' : TR.StripSections e p} (hξ' : TR.IsSectionOf Φ' ρ' ξ' v)
    {π : X → Y} {Z : Set X} (hZ : IsOpen Z)
    (hπ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) ∞ π Z)
    (huv : ∀ q ∈ strip, stripForm u q ∈ Z ∧ π (stripForm u q) = stripForm v q)
    (hx : x ∈ Z ∧ π x = x') (hy : y ∈ Z ∧ π y = y')
    (hTα : ∀ z ∈ Z ∩ Tα, π z ∈ Tα') (hTβ : ∀ z ∈ Z ∩ Tβ, π z ∈ Tβ') :
    ∃ (O : Set ((ℝ × ℝ) × (Fin d → ℂ))) (τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin e → ℂ),
      IsOpen O ∧ ContDiffOn ℝ ∞ τ O ∧ O ⊆ V ∧
      (∀ w ∈ O, (w.1, τ w) ∈ V' ∧ Φ' (w.1, τ w) = π (Φ w)) ∧
      (∀ w ∈ O, ∀ a : (ℝ × ℝ) × (Fin d → ℂ),
        mapDeriv (d := d) (e := e) π (Φ w) (GLUB.flatDeriv Φ w a) =
          GLUB.flatDeriv Φ' (w.1, τ w) (a.1, fderiv ℝ τ w a)) ∧
      (∀ q ∈ strip, (q, CR.rep ξ q) ∈ O ∧ τ (q, CR.rep ξ q) = CR.rep ξ' q) ∧
      (∃ C : ℝ, ∀ q ∈ strip, ‖fderiv ℝ τ (q, CR.rep ξ q)‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ τ) (q, CR.rep ξ q)‖ ≤ C) ∧
      ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ w ∈ realVectors d,
        fderiv ℝ τ (q, CR.rep ξ q) (0, w) ∈ realVectors e := by
  set τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin e → ℂ := fun w => Ψ' (w.1, π (Φ w))
  set O : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (V ∩ Φ ⁻¹' Z) ∩ (fun w => (w.1, π (Φ w))) ⁻¹' W'
  have hΦZ : IsOpen (V ∩ Φ ⁻¹' Z) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source hZ
  have hπΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin e → ℂ) ∞ (fun w => π (Φ w))
      (V ∩ Φ ⁻¹' Z) := hπ.comp (h.contMDiffOn.mono inter_subset_left) fun w hw => hw.2
  have hO : IsOpen O :=
    (continuousOn_fst.prodMk hπΦ.continuousOn).isOpen_inter_preimage hΦZ h'.isOpen_target
  have hτ : ContDiffOn ℝ ∞ τ O := contMDiffOn_iff_contDiffOn.1 <|
    h'.contMDiffOn_inverse.comp ((contMDiffOn_iff_contDiffOn.2 contDiff_fst.contDiffOn).prodMk
      (hπΦ.mono inter_subset_left)) fun _ hw => hw.2
  have happ : ∀ w ∈ O, (w.1, τ w) ∈ V' ∧ Φ' (w.1, τ w) = π (Φ w) :=
    fun w hw => h'.right_inv _ hw.2
  have hmk : ∀ w ∈ V, Φ w ∈ Z → ∀ a : Fin e → ℂ, (w.1, a) ∈ V' → Φ' (w.1, a) = π (Φ w) →
      w ∈ O ∧ τ w = a := by
    intro w hw hwZ a ha hea
    obtain ⟨hW, hΨ⟩ := h'.left_inv _ ha
    rw [hea] at hW hΨ
    exact ⟨⟨⟨hw, hwZ⟩, hW⟩, hΨ⟩
  have hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    let ⟨_, hr, hle⟩ := hξ.1
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hball' : ∀ q, CR.rep ξ' q ∈ ball (0 : Fin e → ℂ) ρ' := fun q =>
    let ⟨_, hr, hle⟩ := hξ'.1
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hgraph : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ O ∧ τ (q, CR.rep ξ q) = CR.rep ξ' q := fun q hq =>
    hmk (q, CR.rep ξ q) (h.subset_source ⟨hq, hball q⟩) (hξ.2 q hq ▸ (huv q hq).1) _
      (h'.subset_source ⟨hq, hball' q⟩)
      ((hξ'.2 q hq).symm.trans ((huv q hq).2.symm.trans (congrArg π (hξ.2 q hq))))
  -- the derivative of the family through the other one
  have hflat : ∀ w ∈ O, ∀ a : (ℝ × ℝ) × (Fin d → ℂ),
      mapDeriv (d := d) (e := e) π (Φ w) (GLUB.flatDeriv Φ w a) =
        GLUB.flatDeriv Φ' (w.1, τ w) (a.1, fderiv ℝ τ w a) := by
    intro w hw a
    have hτd : DifferentiableAt ℝ τ w :=
      (hτ.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
    have hg : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, τ q))
        ((fst ℝ (ℝ × ℝ) (Fin d → ℂ)).prod (fderiv ℝ τ w)) w :=
      hasFDerivAt_fst.prodMk hτd.hasFDerivAt
    have hΦ' : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin e → ℂ)) 𝓘(ℝ, Fin e → ℂ) Φ' (w.1, τ w) :=
      (h'.contMDiffOn.contMDiffAt (h'.isOpen_source.mem_nhds (happ w hw).1)).mdifferentiableAt
        (by simp)
    have hev : π ∘ Φ =ᶠ[𝓝 w] fun q => Φ' (q.1, τ q) :=
      mem_of_superset (hO.mem_nhds hw) fun q hq => (happ q hq).2.symm
    have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin e → ℂ))) (I'' := 𝓘(ℝ, Fin e → ℂ)) w hΦ'
      hg.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hg.fderiv] at hc
    have hl := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I' := 𝓘(ℝ, Fin d → ℂ))
      (I'' := 𝓘(ℝ, Fin e → ℂ)) w
      ((hπ.contMDiffAt (hZ.mem_nhds hw.1.2)).mdifferentiableAt (by simp))
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hw.1.1)).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq] at hl
    exact (ContinuousLinearMap.ext_iff.1 hl a).symm.trans (ContinuousLinearMap.ext_iff.1 hc a)
  -- bounds
  set R₂ := max R R'
  have hstat : ∀ {I : Set ℝ}, (∀ w ∈ V, ∀ t, w.1.2 ∈ I → t ∈ I →
      ((w.1.1, t), w.2) ∈ V ∧ Φ w = Φ ((w.1.1, t), w.2)) →
      (∀ w ∈ V', ∀ t, w.1.2 ∈ I → t ∈ I →
        ((w.1.1, t), w.2) ∈ V' ∧ Φ' w = Φ' ((w.1.1, t), w.2)) →
      ∀ w ∈ O, ∀ t : ℝ, w.1.2 ∈ I → t ∈ I →
        ((w.1.1, t), w.2) ∈ O ∧ τ ((w.1.1, t), w.2) = τ w := by
    intro I h₁ h₂ w hw t hwt ht
    obtain ⟨hV, hΦ⟩ := h₁ w hw.1.1 t hwt ht
    obtain ⟨hV', hΦ'⟩ := h₂ _ (happ w hw).1 t hwt ht
    refine hmk _ hV (show Φ _ ∈ Z from hΦ ▸ hw.1.2) _ hV' ?_
    rw [← hΦ', (happ w hw).2, hΦ]
  have hp₁ := hstat (I := Ioi R₂)
    (fun w hw t hwt ht => h.static_pos w t hw ((le_max_left _ _).trans_lt hwt)
      ((le_max_left _ _).trans_lt ht))
    (fun w hw t hwt ht => h'.static_pos w t hw ((le_max_right _ _).trans_lt hwt)
      ((le_max_right _ _).trans_lt ht))
  have hn₁ := hstat (I := Iio (-R₂))
    (fun w hw t hwt ht => h.static_neg w t hw (hwt.trans_le (neg_le_neg (le_max_left _ _)))
      (ht.trans_le (neg_le_neg (le_max_left _ _))))
    (fun w hw t hwt ht => h'.static_neg w t hw (hwt.trans_le (neg_le_neg (le_max_right _ _)))
      (ht.trans_le (neg_le_neg (le_max_right _ _))))
  have hz₀ : ∀ q ∈ strip, R₂ < |q.2| → (q, (0 : Fin d → ℂ)) ∈ O := by
    intro q hq hqR
    have hm : (q, (0 : Fin d → ℂ)) ∈ V := h.subset_source ⟨hq, mem_ball_self h.radius_pos⟩
    have hm' : (q, (0 : Fin e → ℂ)) ∈ V' := h'.subset_source ⟨hq, mem_ball_self h'.radius_pos⟩
    obtain ⟨hR, hR'⟩ := max_lt_iff.1 hqR
    rcases le_total 0 q.2 with hs | hs
    · rw [abs_of_nonneg hs] at hR hR'
      exact (hmk _ hm (by rw [h.zero_pos q hm hR]; exact hy.1) 0 hm'
        (by rw [h'.zero_pos q hm' hR', h.zero_pos q hm hR, hy.2])).1
    · rw [abs_of_nonpos hs] at hR hR'
      exact (hmk _ hm (by rw [h.zero_neg q hm (by linarith)]; exact hx.1) 0 hm'
        (by rw [h'.zero_neg q hm' (by linarith), h.zero_neg q hm (by linarith), hx.2])).1
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := hτ.fderiv_of_isOpen hO le_rfl
  have hend : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ strip, T ≤ |q.2| → ‖CR.rep ξ q‖ ≤ ε :=
    fun ε hε => TR.exists_norm_rep_le_of_large hp hp' ξ hε
  have hgr : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ O := fun q hq => (hgraph q hq).1
  have hp₂ : ∀ w ∈ O, ∀ t : ℝ, w.1.2 ∈ Ioi R₂ → t ∈ Ioi R₂ →
      ((w.1.1, t), w.2) ∈ O ∧ fderiv ℝ τ ((w.1.1, t), w.2) = fderiv ℝ τ w :=
    fun w hw t hwt ht => ⟨(hp₁ w hw t hwt ht).1, fderiv_eq_of_static hO isOpen_Ioi hp₁ hw hwt ht⟩
  have hn₂ : ∀ w ∈ O, ∀ t : ℝ, w.1.2 ∈ Iio (-R₂) → t ∈ Iio (-R₂) →
      ((w.1.1, t), w.2) ∈ O ∧ fderiv ℝ τ ((w.1.1, t), w.2) = fderiv ℝ τ w :=
    fun w hw t hwt ht => ⟨(hn₁ w hw t hwt ht).1, fderiv_eq_of_static hO isOpen_Iio hn₁ hw hwt ht⟩
  obtain ⟨C₁, hC₁⟩ := exists_bound_on_graph hO hd.continuousOn (CR.continuousOn_rep ξ) hgr
    hp₂ hn₂ hz₀ hend
  obtain ⟨C₂, hC₂⟩ := exists_bound_on_graph hO (hd.continuousOn_fderiv_of_isOpen hO (by simp))
    (CR.continuousOn_rep ξ) hgr
    (fun w hw t hwt ht => ⟨(hp₁ w hw t hwt ht).1,
      fderiv_eq_of_static hO isOpen_Ioi hp₂ hw hwt ht⟩)
    (fun w hw t hwt ht => ⟨(hn₁ w hw t hwt ht).1,
      fderiv_eq_of_static hO isOpen_Iio hn₂ hw hwt ht⟩) hz₀ hend
  have hb : ∃ C : ℝ, ∀ q ∈ strip, ‖fderiv ℝ τ (q, CR.rep ξ q)‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ τ) (q, CR.rep ξ q)‖ ≤ C :=
    ⟨max C₁ C₂, fun q hq => ⟨(hC₁ q hq).trans (le_max_left _ _),
      (hC₂ q hq).trans (le_max_right _ _)⟩⟩
  -- the edges
  have hreal : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ w ∈ realVectors d,
      fderiv ℝ τ (q, CR.rep ξ q) (0, w) ∈ realVectors e := by
    rintro ⟨s, t⟩ hq he w hw k
    set im_k : (Fin e → ℂ) →L[ℝ] ℝ :=
      Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => ℂ) k)
    have hO' : IsOpen (O ∩ τ ⁻¹' ball 0 ρ') :=
      hτ.continuousOn.isOpen_inter_preimage hO isOpen_ball
    have hm : ((s, t), CR.rep ξ (s, t)) ∈ O ∩ τ ⁻¹' ball 0 ρ' :=
      ⟨(hgraph _ hq).1, show τ _ ∈ ball 0 ρ' from (hgraph _ hq).2.symm ▸ hball' _⟩
    have hd' : fderiv ℝ (im_k ∘ τ) ((s, t), CR.rep ξ (s, t)) (0, w) =
        (fderiv ℝ τ ((s, t), CR.rep ξ (s, t)) (0, w) k).im := by
      rw [fderiv_comp _ im_k.differentiableAt
        ((hτ.contDiffAt (hO.mem_nhds hm.1)).differentiableAt (by simp)), im_k.fderiv]
      rfl
    rw [← hd']
    rcases he with hs | hs <;> obtain rfl : s = _ := hs
    · refine fderiv_eq_zero_of_real hO' ((im_k.contDiff.comp_contDiffOn hτ).mono inter_subset_left)
        (fun a ha har hma => ?_) hm (hball _) (CR.rep_mem_left ξ t) hw
      exact (h'.edge_zero t _ hma.2).1 ((happ _ hma.1).2 ▸
        hTβ _ ⟨hma.1.1.2, (h.edge_zero t a ha).2 har⟩) k
    · refine fderiv_eq_zero_of_real hO' ((im_k.contDiff.comp_contDiffOn hτ).mono inter_subset_left)
        (fun a ha har hma => ?_) hm (hball _) (CR.rep_mem_right ξ t) hw
      exact (h'.edge_one t _ hma.2).1 ((happ _ hma.1).2 ▸
        hTα _ ⟨hma.1.1.2, (h.edge_one t a ha).2 har⟩) k
  exact ⟨O, τ, hO, hτ, fun w hw => hw.1.1, happ, hflat, hgraph, hb, hreal⟩

/-- The expression of the equation in the family along the projection, at the changed jet, is the
derivative of the change applied to that in the family along the disc. -/
theorem jetExpr_projection (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα' Tβ' x' y' Φ' Ψ' V' W' ρ' R') {π : X → Y}
    {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin e → ℂ} {q : ℝ × ℝ} {z : TR.Jet d}
    (hV : (q, z.1) ∈ V)
    (happ : (q, τ (q, z.1)) ∈ V' ∧ Φ' (q, τ (q, z.1)) = π (Φ (q, z.1)))
    (hflat : ∀ a : (ℝ × ℝ) × (Fin d → ℂ),
      mapDeriv (d := d) (e := e) π (Φ (q, z.1)) (GLUB.flatDeriv Φ (q, z.1) a) =
        GLUB.flatDeriv Φ' (q, τ (q, z.1)) (a.1, fderiv ℝ τ (q, z.1) a))
    (hw : ∀ w : Fin d → ℂ, mapDeriv π (Φ (q, z.1)) (GLUB.flatPath J q.1 (Φ (q, z.1)) w) =
      GLUB.flatPath K q.1 (π (Φ (q, z.1))) (mapDeriv π (Φ (q, z.1)) w)) :
    TR.jetExpr (TR.chartLead Φ' fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (TR.chartZero Φ' fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, transitionJet τ q z) =
      fderiv ℝ τ (q, z.1) (0, TR.jetExpr (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, z)) := by
  refine (h'.isInvertible _ happ.1).bijective.1 ?_
  refine (flatDeriv_expression (J := K) (h'.isInvertible _ happ.1) _ _).symm.trans ?_
  show GLUB.flatDeriv Φ' (q, τ (q, z.1)) ((1, 0), fderiv ℝ τ (q, z.1) ((1, 0), z.2.1)) +
      GLUB.flatPath K q.1 (Φ' (q, τ (q, z.1)))
        (GLUB.flatDeriv Φ' (q, τ (q, z.1)) ((0, 1), fderiv ℝ τ (q, z.1) ((0, 1), z.2.2))) = _
  rw [← hflat ((1, 0), z.2.1), ← hflat ((0, 1), z.2.2), happ.2, ← hw, ← map_add]
  refine (congrArg (mapDeriv π (Φ (q, z.1)))
    (flatDeriv_expression (J := J) (h.isInvertible _ hV) z.2.1 z.2.2)).trans ?_
  exact hflat (0, _)

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace Y]
  [ChartedSpace (Fin e → ℂ) Y] in
/-- The jet of the changed section is the action on that of the section. -/
theorem ae_jet_eq_changed {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin e → ℂ} (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O)
    {ξ : TR.StripSections d p} {ξ' : TR.StripSections e p}
    (hgraph : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ O ∧ τ (q, CR.rep ξ q) = CR.rep ξ' q)
    (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (CR.rep ξ') (interior strip)) :
    ∀ᵐ q ∂volume.restrict strip, q ∈ interior strip ∧
      CR.jet ξ' q = transitionJet τ q (CR.jet ξ q) := by
  filter_upwards [jet_ae_eq_fderiv hsm, jet_ae_eq_fderiv hsm'] with q hh hh'
  obtain ⟨hq, h₀, hs, ht⟩ := hh
  obtain ⟨-, h₀', hs', ht'⟩ := hh'
  refine ⟨hq, ?_⟩
  have hev : CR.rep ξ' =ᶠ[𝓝 q] fun q => τ (q, CR.rep ξ q) :=
    mem_of_superset (isOpen_interior.mem_nhds hq) fun q hq =>
      (hgraph q (interior_subset hq)).2.symm
  have hd : HasFDerivAt (fun q => τ (q, CR.rep ξ q)) _ q :=
    ((hτ.contDiffAt (hO.mem_nhds (hgraph q (interior_subset hq)).1)).differentiableAt
      (by simp)).hasFDerivAt.comp (f := fun q => (q, CR.rep ξ q)) q
      ((hasFDerivAt_id q).prodMk
        ((hsm.contDiffAt (isOpen_interior.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt)
  rw [hev.fderiv_eq, hd.fderiv] at hs' ht'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [transitionJet, h₀', h₀, (hgraph q (interior_subset hq)).2]
  · simp only [transitionJet, h₀, hs', hs]
    rfl
  · simp only [transitionJet, h₀, ht', ht]
    rfl

/-- The jets of a projected kernel element are those of a kernel element. -/
theorem mem_ker_of_projection [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℝ, Fin e → ℂ) ∞ Y] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα' Tβ' x' y' Φ' Ψ' V' W' ρ' R') {R₁ R₁' : ℝ}
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hab' : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ' R₁'
      (TR.chartLead Φ' fun _ => K) (TR.chartZero Φ' fun _ => K))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    {ξ : TR.StripSections d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    {ξ' : TR.StripSections e p} (hξ'r : ∃ r < ρ', ∀ q, ‖CR.rep ξ' q‖ ≤ r)
    {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin e → ℂ} {π : X → Y}
    (hO : IsOpen O) (hτ : ContDiffOn ℝ ∞ τ O) (hOV : O ⊆ V)
    (happ : ∀ w ∈ O, (w.1, τ w) ∈ V' ∧ Φ' (w.1, τ w) = π (Φ w))
    (hflat : ∀ w ∈ O, ∀ a : (ℝ × ℝ) × (Fin d → ℂ),
      mapDeriv (d := d) (e := e) π (Φ w) (GLUB.flatDeriv Φ w a) =
        GLUB.flatDeriv Φ' (w.1, τ w) (a.1, fderiv ℝ τ w a))
    (hgraph : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ O ∧ τ (q, CR.rep ξ q) = CR.rep ξ' q)
    (hint : ∀ q ∈ interior strip, ∀ᶠ z in 𝓝 (stripForm u q), ∀ w : Fin d → ℂ,
      mapDeriv π z (GLUB.flatPath J q.1 z w) = GLUB.flatPath K q.1 (π z) (mapDeriv π z w))
    (hjet : ∀ᵐ q ∂volume.restrict strip, q ∈ interior strip ∧
      CR.jet ξ' q = transitionJet τ q (CR.jet ξ q))
    {δ : TR.StripSections d p} (hδ : TR.linearisation Φ J ξ δ = 0) {η : TR.StripSections e p}
    (hη : ∀ᵐ q ∂volume.restrict strip,
      CR.jet η q = fderiv ℝ (transitionJet τ q) (CR.jet ξ q) (CR.jet δ q)) :
    η ∈ (TR.linearisation Φ' K ξ').ker := by
  have hgr : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ O := fun q hq => (hgraph q hq).1
  have hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    let ⟨_, hr, hle⟩ := hξ.1
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hball' : ∀ q, CR.rep ξ' q ∈ ball (0 : Fin e → ℂ) ρ' := fun q =>
    let ⟨_, hr, hle⟩ := hξ'r
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  replace hδ : ((fderiv ℝ (TR.stripMap (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ)).comp
        (inr ℝ (EuclideanSpace ℝ (Fin 0)) (TR.StripSections d p))) δ = 0 := hδ
  have hds := fderiv_stripMap_inr_ae hp hp' hab (mem_univ 0) hξ.1 δ
  replace hds := (Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun f : Lp (Fin d → ℂ) p (volume.restrict strip) =>
      (f : ℝ × ℝ → Fin d → ℂ)) hδ.symm)).trans hds)
  have hds' := fderiv_stripMap_inr_ae hp hp' hab' (mem_univ 0) hξ'r η
  have hzero := TR.stripMap_eq_zero_of_isSectionOf (c := (0 : EuclideanSpace ℝ (Fin 0))) h
    (J := fun _ => J) hJ.1 hu hξ
  have hs := TR.stripMap_ae hp hp' hab
    (z := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨mem_univ _, hξ.1⟩
  replace hs := (Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun f : Lp (Fin d → ℂ) p (volume.restrict strip) =>
      (f : ℝ × ℝ → Fin d → ℂ)) hzero.symm)).trans hs)
  refine LinearMap.mem_ker.2 (Lp.ext ?_)
  filter_upwards [hds', hds, hη, hjet, hs,
    Lp.coeFn_zero (Fin e → ℂ) p (volume.restrict strip), CR.rep_ae_eq ξ]
    with q h₁ h₂ h₃ h₄ h₅ h₇ h₈
  obtain ⟨hq, h₄⟩ := h₄
  rw [h₇]
  refine h₁.trans ?_
  rw [h₄, h₃]
  have hm : (q, (CR.jet ξ q).1) ∈ O :=
    mem_of_eq_of_mem (congrArg (Prod.mk q) h₈) (hgr q (interior_subset hq))
  have hint' := hint q hq
  rw [hξ.2 q (interior_subset hq)] at hint'
  obtain ⟨M, hMsub, hM, hqM⟩ := _root_.mem_nhds_iff.1 hint'
  have hO₁ : IsOpen (O ∩ Φ ⁻¹' M) :=
    (h.contMDiffOn.continuousOn.mono hOV).isOpen_inter_preimage hO hM
  refine (fderiv_expression_transition hO₁ (hτ.mono inter_subset_left)
    (z := CR.jet ξ q) ⟨hm, show Φ (q, (CR.jet ξ q).1) ∈ M by rw [h₈]; exact hqM⟩
    (fun z hz => jetExpr_projection (J := J) (K := K) h h' (hOV hz.1) (happ _ hz.1)
      (hflat _ hz.1) (hMsub hz.2))
    (differentiableAt_jetExpr_right hab (mem_univ 0) (interior_subset hq)
      (by rw [h₈]; exact hball q))
    (differentiableAt_jetExpr_right hab' (mem_univ 0) (interior_subset hq) ?_)
    h₅.symm (CR.jet δ q)).trans ?_
  · show τ (q, (CR.jet ξ q).1) ∈ ball 0 ρ'
    rw [h₈, (hgraph q (interior_subset hq)).2]
    exact hball' q
  · rw [← h₂, Pi.zero_apply, show ((0 : ℝ × ℝ), (0 : Fin d → ℂ)) = 0 from rfl, map_zero]
    rfl

/-- **The map of the kernels.**  A projection of a disc to a disc that intertwines the paths gives
a linear map of the kernels of the linearisations; what it kills is killed by its derivative. -/
theorem exists_kernel_projection [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℝ, Fin e → ℂ) ∞ Y] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (h' : TR.IsDiscChart Tα' Tβ' x' y' Φ' Ψ' V' W' ρ' R') {R₁ R₁' : ℝ}
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hab' : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ' R₁'
      (TR.chartLead Φ' fun _ => K) (TR.chartZero Φ' fun _ => K))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    {v : C(closedBall (0 : ℂ) 1, Y)} (hv : IsHolomorphicDisk 𝓘(ℝ, Fin e → ℂ) K v)
    {ξ : TR.StripSections d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    {ξ' : TR.StripSections e p} (hξ' : TR.IsSectionOf Φ' ρ' ξ' v)
    {π : X → Y} {Z : Set X} (hZ : IsOpen Z)
    (hπ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) ∞ π Z)
    (huv : ∀ q ∈ strip, stripForm u q ∈ Z ∧ π (stripForm u q) = stripForm v q)
    (hx : x ∈ Z ∧ π x = x') (hy : y ∈ Z ∧ π y = y')
    (hTα : ∀ z ∈ Z ∩ Tα, π z ∈ Tα') (hTβ : ∀ z ∈ Z ∩ Tβ, π z ∈ Tβ')
    (hint : ∀ q ∈ interior strip, ∀ᶠ z in 𝓝 (stripForm u q), ∀ w : Fin d → ℂ,
      mapDeriv π z (GLUB.flatPath J q.1 z w) = GLUB.flatPath K q.1 (π z) (mapDeriv π z w)) :
    ∃ G : (TR.linearisation Φ J ξ).ker →ₗ[ℝ] (TR.linearisation Φ' K ξ').ker,
      ∀ δ, G δ = 0 → ∀ q ∈ interior strip, mapDeriv (d := d) (e := e) π (stripForm u q)
        (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep δ.1 q)) = 0 := by
  obtain ⟨O, τ, hO, hτ, hOV, happ, hflat, hgraph, hb, hreal⟩ :=
    exists_projection_change hp hp' h h' hξ hξ' hZ hπ huv hx hy hTα hTβ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := hτ.fderiv_of_isOpen hO le_rfl
  have hgr : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ O := fun q hq => (hgraph q hq).1
  -- the jets of the two sections
  have hsm := contDiffOn_rep_of_isSectionOf h hu.1 hξ
  have hsm' := contDiffOn_rep_of_isSectionOf h' hv.1 hξ'
  have hjet := ae_jet_eq_changed hO hτ hgraph hsm hsm'
  obtain ⟨G, -, hG⟩ := exists_transitionMap hO hτ hgr hsm hb hreal hp hp'
  have hker : ∀ δ ∈ (TR.linearisation Φ J ξ).ker, G δ ∈ (TR.linearisation Φ' K ξ').ker :=
    fun δ hδ => mem_ker_of_projection hp hp' h h' hab hab' hJ hu hξ hξ'.1 hO hτ hOV happ hflat
      hgraph hint hjet (LinearMap.mem_ker.1 hδ) (hG δ)
  refine ⟨G.restrict hker, fun δ hδ q hq => ?_⟩
  have hδ' : G δ.1 = 0 := congrArg Subtype.val hδ
  let f : ℝ × ℝ → Fin e → ℂ := fun q => fderiv ℝ τ (q, CR.rep ξ q) (0, CR.rep δ.1 q)
  have hf : ContinuousOn f strip :=
    (hd.continuousOn.comp (continuousOn_id.prodMk (CR.continuousOn_rep ξ)) hgr).clm_apply
      (continuousOn_const.prodMk (CR.continuousOn_rep δ.1))
  have hae : f =ᵐ[volume.restrict (interior strip)] fun _ => 0 := by
    refine Filter.EventuallyEq.filter_mono ?_ (le_of_eq (congrArg ae LP.restrict_interior_strip))
    have hjet0 : (fun q => CR.jet (G δ.1) q) =ᵐ[volume.restrict strip] fun _ => (0 : TR.Jet e) :=
      (EventuallyEq.of_eq (congrArg (fun η : TR.StripSections e p =>
        fun q => CR.jet η q) hδ')).trans (Lp.coeFn_zero (TR.Jet e) p (volume.restrict strip))
    filter_upwards [hG δ.1, hjet0, CR.rep_ae_eq ξ, CR.rep_ae_eq δ.1, CR.ae_mem_strip]
      with q h₁ h₂ h₃ h₄ h₅
    have hm : (q, (CR.jet ξ q).1) ∈ O := mem_of_eq_of_mem (congrArg (Prod.mk q) h₃) (hgr q h₅)
    have he := (congrArg Prod.fst ((fderiv_transitionJet hO hτ hm).2 (CR.jet δ.1 q))).symm.trans
      (congrArg Prod.fst (h₁.symm.trans h₂))
    simp only [h₃, h₄] at he
    exact he
  have h0 : f q = 0 :=
    Measure.eqOn_open_of_ae_eq hae isOpen_interior (hf.mono interior_subset) continuousOn_const hq
  refine Eq.trans (congrArg (fun z => mapDeriv (d := d) (e := e) π z
    (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep δ.1 q))) (hξ.2 q (interior_subset hq))) ?_
  refine (hflat _ (hgr q (interior_subset hq)) (0, CR.rep δ.1 q)).trans ?_
  exact (congrArg (fun a => GLUB.flatDeriv Φ' (q, τ (q, CR.rep ξ q)) ((0 : ℝ × ℝ), a)) h0).trans
    (map_zero _)

section Diagram

variable {D₁ D₂ : PointedDiagram} {A₁ : AnalyticData D₁} {A₂ : AnalyticData D₂}
  {J₁ : A₁.PathsOf} {J₂ : A₂.PathsOf} {x₁ y₁ : D₁.Generator} {x₂ y₂ : D₂.Generator}
  {φ₁ : WhitneyClass (torus (range ∘ D₁.lower)) (torus (range ∘ D₁.upper)) x₁.1 y₁.1}
  {φ₂ : WhitneyClass (torus (range ∘ D₂.lower)) (torus (range ∘ D₂.upper)) x₂.1 y₂.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D₁.Surface D₁.d)}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D₂.Surface D₂.d)}

/-- **Regularity by projection.**  A disc of index one that projects to a regular disc of index one,
intertwining the paths, is regular if its only kernel field killed by the derivative of the
projection is zero. -/
theorem isRegularDisc_of_projection (hp : 2 < p) (hp' : p ≠ ⊤)
    (hC₁ : TR.HasDiscCharts A₁ p) (hI₁ : TR.HasDiscIndex A₁ p)
    (hC₂ : TR.HasDiscCharts A₂ p) (hI₂ : TR.HasDiscIndex A₂ p)
    (hμ₁ : IsMaslovIndex (range ∘ D₁.lower) (range ∘ D₁.upper) φ₁ (1 : ℕ))
    (hμ₂ : IsMaslovIndex (range ∘ D₂.lower) (range ∘ D₂.upper) φ₂ (1 : ℕ))
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D₁.d → ℂ) J₁.1 (torus (range ∘ D₁.lower))
      (torus (range ∘ D₁.upper)) x₁.1 y₁.1 φ₁)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D₂.d → ℂ) J₂.1 (torus (range ∘ D₂.lower))
      (torus (range ∘ D₂.upper)) x₂.1 y₂.1 φ₂)
    (hreg : TR.IsRegularDisc p J₂.1 (TR.lowerTorus D₂) (TR.upperTorus D₂) x₂.1 y₂.1 v)
    {π : SymmetricProductSpace D₁.Surface D₁.d → SymmetricProductSpace D₂.Surface D₂.d}
    {Z : Set (SymmetricProductSpace D₁.Surface D₁.d)} (hZ : IsOpen Z)
    (hπ : ContMDiffOn 𝓘(ℝ, Fin D₁.d → ℂ) 𝓘(ℝ, Fin D₂.d → ℂ) ∞ π Z)
    (huv : ∀ q ∈ strip, stripForm u q ∈ Z ∧ π (stripForm u q) = stripForm v q)
    (hx : x₁.1 ∈ Z ∧ π x₁.1 = x₂.1) (hy : y₁.1 ∈ Z ∧ π y₁.1 = y₂.1)
    (hTα : ∀ z ∈ Z ∩ TR.lowerTorus D₁, π z ∈ TR.lowerTorus D₂)
    (hTβ : ∀ z ∈ Z ∩ TR.upperTorus D₁, π z ∈ TR.upperTorus D₂)
    (hint : ∀ q ∈ interior strip, ∀ᶠ z in 𝓝 (stripForm u q), ∀ w : Fin D₁.d → ℂ,
      mapDeriv π z (GLUB.flatPath J₁.1 q.1 z w) =
        GLUB.flatPath J₂.1 q.1 (π z) (mapDeriv π z w))
    (hker : ∀ w, IsKernelField J₁.1 (TR.lowerTorus D₁) (TR.upperTorus D₁) x₁.1 y₁.1 u w →
      (∀ q ∈ interior strip, mapDeriv (e := D₂.d) π (stripForm u q) (w q) = 0) →
      ∀ q ∈ interior strip, w q = 0) :
    TR.IsRegularDisc p J₁.1 (TR.lowerTorus D₁) (TR.upperTorus D₁) x₁.1 y₁.1 u := by
  obtain ⟨-, hW₁, hcl₁, hhol₁⟩ := id hu
  obtain ⟨-, hW₂, -, hhol₂⟩ := id hv
  obtain ⟨Φ, Ψ, V, W, ρ, R, hD, ξ, hξ⟩ := hC₁ J₁ x₁ y₁ u ⟨hW₁, hhol₁⟩
  obtain ⟨Φ', Ψ', V', W', ρ', R', hD', ξ', hξ'⟩ := hC₂ J₂ x₂ y₂ v ⟨hW₂, hhol₂⟩
  have hab := TR.isStripCoeff_chart hD isOpen_univ (P := EuclideanSpace ℝ (Fin 0)) (fun _ => J₁.1)
    (fun _ _ => J₁.2.1)
    (fun x₀ => (PathCoefficients.contDiffOn_coefficients J₁.2.1.2 x₀).comp
      contDiff_snd.contDiffOn fun _ hb => hb.2)
    (fun _ _ _ hz => TorusChart.exists_straightening_upper A₁.toNearlySymmetricData J₁.2 hz)
    (fun _ _ _ hz => TorusChart.exists_straightening_lower A₁.toNearlySymmetricData J₁.2 hz)
  have hab' := TR.isStripCoeff_chart hD' isOpen_univ (P := EuclideanSpace ℝ (Fin 0))
    (fun _ => J₂.1) (fun _ _ => J₂.2.1)
    (fun x₀ => (PathCoefficients.contDiffOn_coefficients J₂.2.1.2 x₀).comp
      contDiff_snd.contDiffOn fun _ hb => hb.2)
    (fun _ _ _ hz => TorusChart.exists_straightening_upper A₂.toNearlySymmetricData J₂.2 hz)
    (fun _ _ _ hz => TorusChart.exists_straightening_lower A₂.toNearlySymmetricData J₂.2 hz)
  obtain ⟨-, hfin₂, hdim₂⟩ :=
    finrank_ker_linearisation_of_isRegularDisc hp hp' hI₂ hμ₂ hv hreg hD' hξ'
  obtain ⟨G, hG⟩ := exists_kernel_projection hp hp' hD hD' hab hab' J₁.2.1 hhol₁ hhol₂ hξ hξ'
    hZ hπ huv hx hy hTα hTβ hint
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun δ hδ => ?_
    have hW := isKernelField_of_mem_ker hp hp' J₁.2.1 hD hab hhol₁ hξ (LinearMap.mem_ker.1 δ.2)
    have h0 := hker _ hW (hG δ hδ)
    have hrep : EqOn (CR.rep δ.1) (fun _ => 0) (interior strip) := fun q hq =>
      (hD.isInvertible (q, CR.rep ξ q) (hD.subset_source ⟨interior_subset hq, hξ.mem_ball q⟩)).bijective.1
        ((h0 q hq).trans (map_zero _).symm)
    refine Subtype.ext (Subtype.ext (Lp.ext ?_))
    filter_upwards [TR.jet_ae_eq_of_interior δ.1 contDiffOn_const hrep,
      Lp.coeFn_zero (TR.Jet D₁.d) p (volume.restrict strip)] with q h₁ h₂
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    simp
  obtain ⟨hF, hidx⟩ := hI₁ J₁ x₁ y₁ u ⟨hW₁, hhol₁⟩ Φ Ψ V W ρ R hD ξ hξ
  have h1 := hidx 1 (show IsMaslovIndex _ _ (Quot.mk _ ⟨u, hW₁⟩) _ from hcl₁.symm ▸ hμ₁)
  have hle : Module.finrank ℝ (TR.linearisation Φ J₁.1 ξ).ker ≤ 1 :=
    hdim₂ ▸ LinearMap.finrank_le_finrank_of_injective hinj
  have : Module.Finite ℝ (_ ⧸ (TR.linearisation Φ J₁.1 ξ).range) := hF.finite_coker
  rw [LinearMap.index_eq_finrank_sub] at h1
  refine ⟨Φ, Ψ, V, W, ρ, R, hD, ξ, hξ, ?_, ?_⟩
  · exact TR.stripMap_eq_zero_of_isSectionOf (c := (0 : EuclideanSpace ℝ (Fin 0))) hD
      (J := fun _ => J₁.1) J₁.2.1.1 hhol₁ hξ
  · refine LinearMap.range_eq_top.1 ((Submodule.Quotient.subsingleton_iff
      (p := (TR.linearisation Φ J₁.1 ξ).range)).1 ?_)
    refine (Module.finrank_zero_iff (R := ℝ)).1 ?_
    omega

end Diagram

end FloerAnalysis.GLUA

end

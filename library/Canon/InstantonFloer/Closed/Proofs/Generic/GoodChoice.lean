/-
Good coefficients along a fixed path of frames, from regularity models.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionPieces
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ReducibleSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPath

/-!
# Good coefficients along a fixed path of frames

A gauge transformation that fixes a solution of a family of gradients at one time fixes its ends.
So a solution with an irreducible end is irreducible throughout, and the ends of one reducible at
some time are gauge transforms of the trivial connection of one degree, of value zero.  If the
irreducible solutions are transversely cut out, and those have no negative value and no kernel at
value zero, the data are good.  With regularity models such coefficients exist.

## Main results

* `FarTopology.InstantonClosed.IsGradientFamily.pathValue_eq_zero`: reducible solutions have
  value zero.
* `FarTopology.InstantonClosed.isGoodPath_of_isOntoSolution`: transversality gives good data.
* `FarTopology.InstantonClosed.exists_isGoodPath_of_models`: good coefficients exist.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {F : ℝ → OrientedFrame o} {G G' : ℝ → Form M → Form M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The moved gradient at a connection depends on the gradient at connections alone. -/
theorem pathGradient_congr_gradient (h : ∀ t B, IsConnection B → G t B = G' t B) (t : ℝ)
    {B : Form M} (hB : IsConnection B) : pathGradient e F G t B = pathGradient e F G' t B := by
  rw [pathGradient, pathGradient, h]
  rw [inv_transition]
  exact isConnection_matForm (F t) e hB

omit [MeasurableSpace M] [BorelSpace M] in
/-- The solutions depend on the gradients at connections alone. -/
theorem isPathSolution_congr_gradient (h : ∀ t B, IsConnection B → G t B = G' t B) (α β : Form M)
    (A : ℝ → Form M) : IsPathSolution e F G α β A ↔ IsPathSolution e F G' α β A := by
  refine and_congr_right fun hA => and_congr_right fun _ => and_congr_left fun _ => ?_
  simp only [pathField, pathGradient_congr_gradient h _ (hA _)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- So does the linearised operator at decaying sections along a path of connections. -/
theorem pathLinearization_congr_gradient (h : ∀ t B, IsConnection B → G t B = G' t B)
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {u : PairPath M} (hu : u ∈ sections e) :
    pathLinearization e F G A u = pathLinearization e F G' A u := by
  funext t
  have hline : ∀ s : ℝ, IsConnection (A t + s • (u t).2) := fun s a => by
    have hut : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (u t).2 a x :=
      (hu.2.1 a).comp (contMDiff_const.prodMk contMDiff_id)
    exact ⟨(hA t a).1.add ((contDiff_id.const_smul s).comp_contMDiff hut), fun x => by
      simp [(hA t a).2 x, (hu.2.2.1 t x).2 a]⟩
  simp only [pathLinearization, pathOperatorAt, pathGradient_congr_gradient h t (hline _)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- So does transversality. -/
theorem IsOntoSolution.congr_gradient {A : ℝ → Form M} (hA : IsOntoSolution e F G A)
    (h : ∀ t B, IsConnection B → G t B = G' t B) (hc : ∀ t, IsConnection (A t)) :
    IsOntoSolution e F G' A := fun w hw => by
  obtain ⟨u, hu, huw⟩ := hA w hw
  exact ⟨u, hu, by rwa [← pathLinearization_congr_gradient h hc hu]⟩

/-- So does goodness. -/
theorem IsGoodPath.congr_gradient {f : Form M → ℝ} (hgood : IsGoodPath P π f F G)
    (h : ∀ t B, IsConnection B → G t B = G' t B) : IsGoodPath P π f F G' where
  nonneg p hp q hq A hA :=
    hgood.nonneg p hp q hq A ((isPathSolution_congr_gradient h p q A).2 hA)
  rigid p hp hpi q hq hqi A hA h0 u hu hker :=
    hgood.rigid p hp hpi q hq hqi A ((isPathSolution_congr_gradient h p q A).2 hA) h0 u hu
      (by rwa [pathLinearization_congr_gradient h hA.1 hu])

omit [MeasurableSpace M] [BorelSpace M] in
/-- The ends of a solution are determined by the solution. -/
theorem isPathSolution_ends_eq {α β α' β' : Form M} {A : ℝ → Form M}
    (h : IsPathSolution e F G α β A) (h' : IsPathSolution e F G α' β' A) :
    α = α' ∧ β = β' :=
  ⟨funext fun a => funext fun x => tendsto_nhds_unique
    (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h.2.2.2.1 a x)
    (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h'.2.2.2.1 a x),
  funext fun a => funext fun x => tendsto_nhds_unique
    (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h.2.2.2.2 a x)
    (tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h'.2.2.2.2 a x)⟩

variable [CompactSpace M] [T2Space M] {X : Type*} [TopologicalSpace X] {R : ℝ}
  {Γ : X → ℝ → Form M → Form M} {f : Form M → ℝ} {x : X} {α β : Form M} {A : ℝ → Form M}

/-- **A gauge transformation that fixes a solution at one time fixes its ends.** -/
theorem IsGradientFamily.fixed_ends (hG : IsGradientFamily P π R Γ) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) (hα : IsConnection α) (hβ : IsConnection β)
    (hA : IsPathSolution e F (Γ x) α β A) {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M) {t₀ : ℝ}
    (hfix : gaugeTransform (F t₀) k (A t₀) = A t₀) :
    gaugeTransform e k α = α ∧ gaugeTransform e k β = β := by
  have hsol : ∀ {α β : Form M} {Z : ℝ → Form M}, IsPathSolution e F (Γ x) α β Z →
      IsMovingSolution e F (Γ x) Z := fun h =>
    isMovingSolution_of_pathField hF h.2.1 h.1
      fun s => funext fun a => funext fun y => h.2.2.1 s a y
  have hk' := isPathSolution_gaugeTransform hF.smooth hFe hk
    (fun s B hB => hG.covariant x k hk s B hB) hα hβ hA
  obtain ⟨C, hC⟩ := hG.lipschitz x
  exact isPathSolution_ends_eq
    (eq_of_movingSolution_of_eq hF (fun s B hB => hG.continuous x s B hB) hC
      (hsol hk') (hsol hA) hfix ▸ hk') hA

/-- A solution with an irreducible first end is irreducible at all times. -/
theorem IsGradientFamily.isIrreducible_of_end (hG : IsGradientFamily P π R Γ)
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, R ≤ |t| → F t = e) (hα : IsConnection α)
    (hαi : IsIrreducible e α) (hβ : IsConnection β) (hA : IsPathSolution e F (Γ x) α β A)
    (t : ℝ) : IsIrreducible (F t) (A t) := fun k hk hfix =>
  hαi k hk (hG.fixed_ends hF hFe hα hβ hA hk hfix).1

variable [ConnectedSpace M]

/-- **A solution reducible at one time has value zero**: its ends are gauge transforms of the
trivial connection of one degree. -/
theorem IsGradientFamily.pathValue_eq_zero (hG : IsGradientFamily P π R Γ)
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, R ≤ |t| → F t = e)
    (hπ : HasOnlyTrivialReducible P π)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ B, IsConnection B → f (gaugeTransform e g B) = f B)
    (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π) (hA : IsPathSolution e F (Γ x) α β A)
    {t₀ : ℝ} (hred : ¬ IsIrreducible (F t₀) (A t₀)) : pathValue P π f α β = 0 := by
  simp only [InstantonFloer.Closed.IsIrreducible, not_forall] at hred
  obtain ⟨k, hk, hfix, hk1⟩ := hred
  obtain ⟨hfα, hfβ⟩ := hG.fixed_ends hF hFe hα.1 hβ.1 hA hk hfix
  obtain ⟨g₁, hg₁, rfl⟩ := hπ.2.2 α hα fun hi => hk1 (hi k hk hfα)
  obtain ⟨g₂, hg₂, rfl⟩ := hπ.2.2 β hβ fun hi => hk1 (hi k hk hfβ)
  obtain ⟨q, hq1, hq⟩ := exists_const_of_fixes_gaugeTransform_zero hg₁ hk hfα
  obtain ⟨q', -, hq'⟩ := exists_const_of_fixes_gaugeTransform_zero hg₂ hk hfβ
  have hdeg := gaugeDegree_eq_of_conj_consts (e := e) hg₁ hg₂
    (im_ne_zero_of_conj hg₁ hk1 hq1 hq) hq hq'
  rw [pathValue, hinv g₁ hg₁ 0 isConnection_trivial, hinv g₂ hg₂ 0 isConnection_trivial,
    perturbedChernSimons_gaugeTransform P π isConnection_trivial hg₁,
    perturbedChernSimons_gaugeTransform P π isConnection_trivial hg₂, hdeg]
  ring

/-- **Transversality gives good data**, given that a transversely cut out solution irreducible at
all times has no negative value, and no kernel at value zero between irreducible ends. -/
theorem isGoodPath_of_isOntoSolution (hG : IsGradientFamily P π R Γ)
    (hF : IsSmoothFramePath e F) (hFe : ∀ t, R ≤ |t| → F t = e)
    (hπ : HasOnlyTrivialReducible P π)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ B, IsConnection B → f (gaugeTransform e g B) = f B)
    (honto : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsPathSolution e F (Γ x) p q A → (∃ t, IsIrreducible (F t) (A t)) →
        IsOntoSolution e F (Γ x) A)
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsPathSolution e F (Γ x) p q A → (∀ t, IsIrreducible (F t) (A t)) →
        IsOntoSolution e F (Γ x) A → 0 ≤ pathValue P π f p q)
    (hkernel : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ A, IsPathSolution e F (Γ x) p q A → IsOntoSolution e F (Γ x) A →
        pathValue P π f p q = 0 →
          ∀ u ∈ sections e, pathLinearization e F (Γ x) A u = 0 → u = 0) :
    IsGoodPath P π f F (Γ x) where
  nonneg p hp q hq A hA := by
    by_cases hirr : ∀ t, IsIrreducible (F t) (A t)
    · exact hnonneg p hp q hq A hA hirr (honto p hp q hq A hA ⟨0, hirr 0⟩)
    · obtain ⟨t, ht⟩ := not_forall.1 hirr
      exact (hG.pathValue_eq_zero hF hFe hπ hinv hp hq hA ht).ge
  rigid p hp hpi q hq hqi A hA h0 :=
    hkernel p hp hpi q hq hqi A hA (honto p hp q hq A hA
      ⟨0, hG.isIrreducible_of_end hF hFe hp.1 hpi hq.1 hA 0⟩) h0

/-- **Good coefficients exist** along a fixed path of frames, given the models of the irreducible
solutions over the surfaces of coefficients at constant data `H`, and that transversely cut out
irreducible solutions have no negative value and no kernel at value zero. -/
theorem exists_isGoodPath_of_models (H : Homotopy P π P π) (hH : ∀ t, H.coeff t = 0) {T : ℝ}
    (hT : 0 ≤ T) (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {δ : ℝ}
    (hδ : 0 < δ)
    (hjet : HasUniformPathJetBounds e F
      fun a : Metric.ball (0 : lp (fun _ : ℕ => P.Element) 1) δ =>
        surfaceGradient H H T 0 ((1 / 2 : ℝ), a.1))
    (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hmodel : ∀ k a, ‖a‖ < δ → ∀ A ∈ pathPiece P π F (surfaceGradient H H T 0 (1 / 2, a)) k,
      HasRegularityModel (fun a => pathPiece P π F (surfaceGradient H H T 0 (1 / 2, a)) k)
        (fun a A => IsOntoSolution e F (surfaceGradient H H T 0 (1 / 2, a)) A) (pathClass e F)
        dirs a A)
    (hπ : HasOnlyTrivialReducible P π)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ B, IsConnection B → f (gaugeTransform e g B) = f B)
    (hnonneg : ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) →
      ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
        IsPathSolution e F (fun t => P.gradient (π + ρ t)) p q A →
          (∀ t, IsIrreducible (F t) (A t)) →
            IsOntoSolution e F (fun t => P.gradient (π + ρ t)) A → 0 ≤ pathValue P π f p q)
    (hkernel : ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) →
      ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π, IsIrreducible e q → ∀ A,
        IsPathSolution e F (fun t => P.gradient (π + ρ t)) p q A →
          IsOntoSolution e F (fun t => P.gradient (π + ρ t)) A → pathValue P π f p q = 0 →
            ∀ u ∈ sections e,
              pathLinearization e F (fun t => P.gradient (π + ρ t)) A u = 0 → u = 0) :
    ∃ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ ∧ (∀ t, T + 1 ≤ |t| → ρ t = 0) ∧
      IsGoodPath P π f F fun t => P.gradient (π + ρ t) := by
  have := P.completeSpace_element
  have hc₀ : ∀ r t : ℝ, (0 : ℝ → ℝ → ℕ → ℝ) r t = (0 : P.Element).1 := fun _ _ => rfl
  obtain ⟨a, -, honto⟩ := exists_isOntoSolution_of_models (H := H) (K := H)
    (ρ₀ := fun _ _ => (0 : P.Element)) hT continuous_const hc₀ (fun _ _ _ => rfl) hF hFe hδ
    (1 / 2) hjet dirs hmodel
  set ρ : ℝ → P.Element := fun t => coefficientSurface P T a (2 * (1 / 2) - 1 / 2, t)
  have hρ : ContDiff ℝ ∞ ρ :=
    ((contDiff_coefficientSurface P T).1 a).comp (contDiff_const.prodMk contDiff_id)
  have hρ0 : ∀ t, T + 1 ≤ |t| → ρ t = 0 := fun t ht => coefficientSurface_eq_zero P T _ fun h => by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + 1)] at h
    exact absurd (abs_lt.2 h.2) (not_lt.2 ht)
  have heq : ∀ t B, IsConnection B →
      surfaceGradient H H T 0 (1 / 2, a) t B = P.gradient (π + ρ t) B := fun t B hB => by
    have hbase : ∀ s B, H.baseGradient s B = P.gradient π B := fun s B => by
      funext i y
      simp [Homotopy.baseGradient, hH, transition_self_eq_one, matForm_one, ← add_smul]
    have hconcat : concatGradient H H T t B = P.gradient π B := by
      simp [concatGradient, hbase, transition_self_eq_one, matForm_one]
    rw [gradient_add_element P π (ρ t) hB]
    funext i y
    simp only [surfaceGradient, contractionGradient, hconcat, zero_add, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply]
    rw [← add_smul, sub_add_cancel, one_smul]
    rfl
  refine ⟨ρ, hρ, hρ0, (isGoodPath_of_isOntoSolution (x := ((1 / 2 : ℝ), a))
    (isGradientFamily_surfaceGradient (H := H) (K := H) (ρ₀ := fun _ _ => (0 : P.Element)) hT
      continuous_const hc₀ fun _ _ _ => rfl) hF hFe hπ hinv honto
    (fun p hp q hq A hA hirr ho => hnonneg ρ hρ hρ0 p hp q hq A
      ((isPathSolution_congr_gradient heq p q A).1 hA) hirr (ho.congr_gradient heq hA.1))
    fun p hp hpi q hq hqi A hA ho h0 u hu hu0 => hkernel ρ hρ hρ0 p hp hpi q hq hqi A
      ((isPathSolution_congr_gradient heq p q A).1 hA) (ho.congr_gradient heq hA.1) h0 u hu
        (by rwa [← pathLinearization_congr_gradient heq hA.1 hu])).congr_gradient heq⟩

end FarTopology.InstantonClosed

end

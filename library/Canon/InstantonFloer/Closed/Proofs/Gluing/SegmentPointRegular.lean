/-
The points of a moduli space along a regular segment are regular pairs.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine

/-!
# Regular pairs with one line of kernel

Along a regular contraction at fixed frames a solution with one line of kernel in the parameter and
the path is transversely cut out with the parameter: between `1/4` and `3/4` by regularity, and
outside, where the column vanishes, it has value zero and no kernel, so its equation is onto.

## Main results

* `FarTopology.InstantonClosed.isRegularPair_of_line_segment`: the regular pair.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace BoundedContinuousFunction
open Set Filter UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)

include hF hT hρ hc hρout hFe hδ hM hπ hadd hreg hrest

/-- **A solution with one line of kernel is a regular pair**, where outside the values at most zero
are zero and leave no kernel in the path. -/
theorem isRegularPair_of_line_segment {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    {A : ℝ → Form M} (hA : IsPathSolution e F (contractionGradient H K T c r) α β A)
    (hgood : r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → pathValue P π f α β ≤ 0 →
      pathValue P π f α β = 0 ∧ ∀ u ∈ sections e,
        pathLinearization e F (contractionGradient H K T c r) A u = 0 → u = 0)
    (hline : ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ₀ v₀ = 0 ∧
      ∀ τ, ∀ u ∈ sections e,
        parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r A τ u = 0 →
          ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) :
    IsRegularPair H K T c (fun _ => F) (r, A) := by
  by_cases hmid : r ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · exact isRegularPair_contraction hF hρ hc hρout hFe hA hα hβ hreg hmid
  obtain ⟨h0, hker⟩ := hgood hmid
    (pathValue_nonpos_of_line hF hT hρ hc hρout hFe hA hδ hM hπ hadd hα hβ hreg hrest hr hline)
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction H K hT hρ hc hρout
  have ha : (0 : ℝ) ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (p : X),
      ContDiff ℝ ∞ Ψ → (∀ t, T + 1 < |t| → Ψ (r, t) = p) →
        ∀ j, IsBddSmooth j fun t => Ψ (r, t) := fun {X} _ _ Ψ p hΨ hp j => by
    simpa using isBddSmooth_add_of_support p ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      (r, t))).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hp t (by linarith))) j
  have hη := hslice Φ π hΦ fun t ht => (hfar r t ht).1
  have hη' := hslice Φ' 0 hΦ' fun t ht => (hfar r t ht).2
  have hηπ : ∀ t, T + 2 < |t| → Φ (r, t) = π := fun t ht => (hfar r t (by linarith)).1
  have hη0 : ∀ t, T + 2 < |t| → Φ' (r, t) = 0 := fun t ht => (hfar r t (by linarith)).2
  obtain ⟨K₀, B, C, κ, hκ, hB, hKm, hKp, hm, hp, hD, -⟩ :=
    exists_twoGradientTerm_operator (hG r) hF ha hFe' hη hη' hηπ hη0 hA hα.1.1 hβ.1.1
  have hl : ∀ t, t ≤ -(T + 2) → F t = F (-(T + 2)) := fun t ht => by
    rw [hFe' t (le_abs.2 (Or.inr (le_neg.1 ht))),
      hFe' (-(T + 2)) (by rw [abs_neg]; exact le_abs_self _)]
  have hr' : ∀ t, T + 2 ≤ t → F t = F (T + 2) := fun t ht => by
    rw [hFe' t (ht.trans (le_abs_self t)), hFe' _ (le_abs_self _)]
  have hgap : ∀ {γ : Form M} (hγ : IsConnection γ), γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      ∀ t, T + 2 ≤ |t| → ∃ μ, IsEndGap toCompletion (Cylinder.movingHessian e F t)
        (endTerm P π hγ) μ := fun {γ} hγ h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hγ
      (by simpa using injective_hessianEnd_sub P π hγ hδ h (c := 0) (left_mem_Icc.2 hδ.1.le))
      (endTerm_coe (P := P) (π := π) hγ)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe' t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-(T + 2)) (by rw [abs_neg]; exact le_abs_self _)
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ (T + 2) (le_abs_self _)
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hl hr')
  have hsec := fun (g : smoothPaths M) (hg : (g : PairPath M) ∈ sections e)
      (x : ℝ →ᵇ Completion (PairFields e)) hw =>
    hD.exists_sections_eq hF hl hr' hAs hAj (exists_eigenScale_movingHessian F) hB hκ hKp hKm
      hgp hgm (g := g) hg x hw
  have hbot : pathSolutions toCompletion (Cylinder.movingHessian e F) B = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => by
      obtain ⟨u, hu, hDu, hux⟩ := hsec 0 ((Set.ext_iff.1 coe_sectionsSubmodule _).1
        (Submodule.zero_mem _)) x (by
          simpa only [map_zero, Pi.zero_apply, Completion.coe_zero, ← Pi.zero_def] using
            mem_pathSolutions.1 hx)
      have hu0 : u = 0 := Subtype.ext (hker _ hu hDu)
      exact BoundedContinuousFunction.ext fun t => by simp [← hux, hu0, Completion.coe_zero]
  have htop := pathRightHandSides_eq_top_of_pathValue_eq_zero hF ha hFe' hδ hα hβ hM hπ hadd
    hm hp hbot h0
  intro w hw
  obtain ⟨y, hy⟩ := exists_boundedPath_fields hF hl hr' (u := ⟨w, ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩⟩) hw
  obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 (htop.symm ▸ Submodule.mem_top : y ∈ _)
  obtain ⟨u, hu, hDu, -⟩ := hsec ⟨w, ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩⟩ hw x (by rwa [← funext hy])
  refine ⟨0, u, hu, fun t => ?_⟩
  rw [parametrisedLinearization_zero]
  exact congrArg Prod.snd (congrFun hDu t)

end FarTopology.InstantonClosed

end

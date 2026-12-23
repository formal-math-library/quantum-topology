/-
Chains with concentration for strip solutions of a family of structures closed under translation.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.ConcentrationChain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.REG.Removal.Extension
import Canon.Lemmas.FloerAnalysis.TRI.EndTranslates

/-!
# Chains with concentration for solutions

Let structures over the strip be closed under translation in time and sequentially compact.
Solutions for members of the family with bounded Dirichlet integral, uniform ends at common
points and unbounded gradient have a subsequence with drifting windows in which they converge off
finitely many points of concentration to solutions for members, one window having such a point
and some forming a chain from end to end.

## Main results

* `FloerAnalysis.exists_solution_eqOn_sdiff`, `FloerAnalysis.exists_solution_eqOn_compl`: removal
  at finitely many points of a part of the strip, of the whole strip.
* `FloerAnalysis.IsStripTarget.exists_concentration_chain`: the chain.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W}

/-- **Removal at finitely many points of a part of the strip.**  If isolated singularities of
finite energy can be removed, a solution of finite energy on an open part `D` of the strip
without finitely many points agrees off them with a solution on `D`. -/
theorem exists_solution_eqOn_sdiff
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hremove : ∀ (D' : Set (ℝ × ℝ)) (z : ℝ × ℝ) (v : ℝ × ℝ → X), IsOpen D' → D' ⊆ D →
      z ∈ D' ∩ Icc (0 : ℝ) 1 ×ˢ univ → IsStripSolution T₀ T₁ J (D' \ {z}) v →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≠ ⊤ →
        ∃ p, IsStripSolution T₀ T₁ J D' (Function.update v z p))
    {B : Set (ℝ × ℝ)} (hB : B.Finite) (hBS : B ⊆ Icc (0 : ℝ) 1 ×ˢ univ) {v : ℝ × ℝ → X}
    (hv : IsStripSolution T₀ T₁ J (D \ B) v)
    (hE : ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≠ ⊤) :
    ∃ w, IsStripSolution T₀ T₁ J D w ∧ EqOn v w (D \ B) := by
  induction B, hB using Set.Finite.induction_on generalizing v with
  | empty => exact ⟨v, by rwa [sdiff_empty] at hv, fun _ _ => rfl⟩
  | @insert z B hz hB ih =>
    by_cases hzD : z ∈ D
    swap
    · have hD' : D \ insert z B = D \ B := by
        ext y
        simp only [Set.mem_sdiff, mem_insert_iff, not_or]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hzD (e ▸ h.1), h.2⟩⟩
      rw [hD'] at hv ⊢
      exact ih ((subset_insert _ _).trans hBS) hv hE
    have hD' : D \ insert z B = (D \ B) \ {z} := by
      ext y
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      tauto
    rw [hD'] at hv
    obtain ⟨p, hp⟩ := hremove _ z v (hD.sdiff hB.isClosed) sdiff_subset
      ⟨⟨hzD, hz⟩, hBS (mem_insert _ _)⟩ hv hE
    have hE' : ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ Function.update v z p) w‖ ^ 2) ≠ ⊤ := by
      refine ne_of_eq_of_ne ?_ hE
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 ((Measure.restrict_apply_le _ {z}).trans_eq
        ((Set.finite_singleton z).measure_zero (volume.prod volume)) |>.antisymm bot_le)] with y hy
      have : e ∘ Function.update v z p =ᶠ[𝓝 y] e ∘ v :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun q hq =>
          congrArg e (Function.update_of_ne hq p v)
      rw [this.fderiv_eq]
    obtain ⟨w, hw, hvw⟩ := ih ((subset_insert _ _).trans hBS) hp hE'
    refine ⟨w, hw, fun y hy => ?_⟩
    rw [hD'] at hy
    rw [← hvw hy.1, Function.update_of_ne hy.2]

/-- **Removal at finitely many points.**  If isolated singularities of finite energy can be
removed, a solution of finite energy on the strip without finitely many of its points agrees off
them with a solution on the whole strip. -/
theorem exists_solution_eqOn_compl
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hremove : ∀ (D : Set (ℝ × ℝ)) (z : ℝ × ℝ) (v : ℝ × ℝ → X), IsOpen D →
      z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ → IsStripSolution T₀ T₁ J (D \ {z}) v →
      squareIntegral (e ∘ v) z 1 ≠ ⊤ → ∃ p, IsStripSolution T₀ T₁ J D (Function.update v z p))
    {B : Set (ℝ × ℝ)} (hB : B.Finite) (hBS : B ⊆ Icc (0 : ℝ) 1 ×ˢ univ) {v : ℝ × ℝ → X}
    (hv : IsStripSolution T₀ T₁ J Bᶜ v) (hE : dirichletIntegral (e ∘ v) univ ≠ ⊤) :
    ∃ w, IsStripSolution T₀ T₁ J univ w ∧ EqOn v w Bᶜ := by
  rw [compl_eq_univ_sdiff] at hv ⊢
  refine exists_solution_eqOn_sdiff isOpen_univ (fun D' z u hD' _ hz hu hu' => hremove D' z u hD'
    hz hu ((lintegral_mono_set ?_).trans_lt hu'.lt_top).ne) hB hBS hv (by
      rwa [inter_univ])
  rw [inter_univ]
  exact inter_subset_left

variable [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W]

/-- **Chains with concentration.**  Let structures `F i` be closed under translation, and let the
translates of subsequences of the members `F (r n)` have subsequences converging to members with
index in `Λ`.  Solutions `v n` for the `F (r n)` with Dirichlet integral at most `A`, uniform
ends at common points and gradient tending to infinity at `P n` have a subsequence with windows,
drifting apart, in which they converge off points of concentration of an amount `q > 0` to
solutions for members with index in `Λ`; one window has such a point, and those at the places
`ι i` form a chain from the lower to the upper end. -/
theorem IsStripTarget.exists_concentration_chain (T : IsStripTarget (E := E) T₀ T₁ e) {κ : Type*}
    {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    {r : ℕ → κ} {Λ : Set κ}
    (hsub : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (r' : ℕ → κ), StrictMono φ →
      (∀ k, (fun z => F (r (φ k)) (z + (0, τ k))) = F (r' k)) →
      ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧ i ∈ Λ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r' (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) univ (v n))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {x y : ℕ → X} (hx : ∀ n, x n ∈ T₀ ∩ T₁) (hy : ∀ n, y n ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v n z)) (e (x n)) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e (y n)) < ε)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (q : ℝ) (ψ : ℕ → ℕ) (k m : ℕ) (c : ℕ → Fin k → ℝ) (B : Fin k → Set (ℝ × ℝ))
      (w : Fin k → ℝ × ℝ → X) (ι : Fin m → Fin k) (p : Fin (m + 1) → X),
      0 < q ∧ StrictMono ψ ∧ Function.Injective ι ∧
      (∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop) ∧
      (∀ j, (∃ i ∈ Λ, IsStripSolution T₀ T₁ (F i) univ (w j)) ∧
        dirichletIntegral (e ∘ w j) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n j))) q (B j) (e ∘ w j)) ∧
      (∃ j, (B j).Nonempty) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧ (∀ n, p 0 = x (ψ n)) ∧ (∀ n, p (Fin.last m) = y (ψ n)) ∧
      ∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w (ι i) z)) (e (p i.castSucc)) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (w (ι i) z)) (e (p i.succ)) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w (ι i) z ≠ p i.castSucc := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound T hfam
  obtain ⟨ρ, hρ, -, hsep⟩ := exists_separation (T.finite_inter.image e) one_pos
  obtain ⟨θ, hθ, hquiet⟩ := exists_quiet_window T hq hbd (half_pos hρ)
  obtain ⟨M, hM⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn
    T.isClosedEmbedding.continuous.continuousOn
  have hA' : ENNReal.ofReal (max A 0) = ENNReal.ofReal A := by simp
  have hcd : ∀ {i u}, IsStripSolution T₀ T₁ (F i) univ u → ContDiffOn ℝ ∞ (e ∘ u) S := fun hu =>
    (hu.contDiffOn_embedding T.contMDiff).mono fun z hz => ⟨hz, mem_univ _⟩
  -- translates are solutions for members
  have htrans : ∀ (i : κ) (u : ℝ × ℝ → X) (a : ℝ), IsStripSolution T₀ T₁ (F i) univ u →
      ∃ i', (fun z => F i (z + (0, a))) = F i' ∧
        IsStripSolution T₀ T₁ (F i') univ fun z => u (z.1, z.2 + a) := by
    intro i u a hu
    obtain ⟨i', hi'⟩ := hshift i a
    have h := hu.translate_preimage a
    rw [preimage_univ, hi'] at h
    have hfun : (fun z => u (z + ((0 : ℝ), a))) = fun z : ℝ × ℝ => u (z.1, z.2 + a) :=
      funext fun z => congrArg u (Prod.ext (by simp) rfl)
    exact ⟨i', hi', hfun ▸ h⟩
  let N : Set (ℝ × ℝ → W) := {g | ∃ i ∈ Λ, ∃ u, IsStripSolution T₀ T₁ (F i) univ u ∧ g = e ∘ u}
  -- translates of a subsequence have punctured limits among the solutions
  have hcompact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (χ : ℕ → ℕ) (B : Set (ℝ × ℝ)),
      ∃ g ∈ N, StrictMono χ ∧
        IsPuncturedLimit (fun k z => (e ∘ v (φ (χ k))) (z.1, z.2 + τ (χ k))) q B g := by
    intro φ τ hφ
    have hAk : ∀ k, dirichletIntegral (e ∘ fun z : ℝ × ℝ => v (φ k) (z.1, z.2 + τ k)) univ ≤
        ENNReal.ofReal (max A 0) := fun k =>
      (dirichletIntegral_shift (e ∘ v (φ k)) (τ k) univ).trans_le
        ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans
          ((hA _).trans_eq hA'.symm))
    choose r' hshift' hr' using fun k => htrans _ _ (τ k) (hv (φ k))
    have hbd' : ∀ (j : ℕ), ∀ r > 0, ∃ C, ∀ k z,
        squareIntegral (e ∘ fun z : ℝ × ℝ => v (φ k) (z.1, z.2 + τ k)) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ j (e ∘ fun z : ℝ × ℝ => v (φ k) (z.1, z.2 + τ k))
            (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C := fun j r hr =>
      (hbd j r hr).imp fun C hC k => hC (r' k) _ (hr' k)
    obtain ⟨θ', i, hθ', hi, hlim⟩ := hsub φ τ r' hφ hshift'
    obtain ⟨χ, B, w, hχ, hw, hl⟩ := T.exists_subseq_isPuncturedLimit
      (J := fun k => F (r' (θ' k))) (J' := F i) hlim
      (v := fun k z => v (φ (θ' k)) (z.1, z.2 + τ (θ' k))) (fun k => hr' (θ' k)) hq
      (fun k => hAk (θ' k)) fun j r hr => (hbd' j r hr).imp fun C hC k => hC (θ' k)
    have hwE : dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal (max A 0) :=
      (hl.dirichletIntegral_le_liminf MeasurableSet.univ).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall fun k => hAk (θ' (χ k))))
    obtain ⟨w', hw', hww⟩ := exists_solution_eqOn_compl
      (fun D z v hD hz hv hE => hv.exists_isStripSolution_update T hfam hD hz isCompact_univ
        (fun _ _ => mem_univ _) one_pos hE) hl.finite hl.subset hw
      (hwE.trans_lt ENNReal.ofReal_lt_top).ne
    exact ⟨θ' ∘ χ, B, e ∘ w', ⟨i, hi, w', hw', rfl⟩, hθ'.comp hχ,
      hl.congr_off fun z hz => congrArg e (hww hz.2)⟩
  obtain ⟨ψ, k, m, c, B, g, ι, p, hψ, hι, hgap, hwin, hne, hp, hp0, hp1, hchain⟩ :=
    FloerAnalysis.exists_concentration_chain (f := fun n => e ∘ v n) (N := N)
      (Q := e '' (T₀ ∩ T₁)) (A := max A 0) (M := M) (q := q) (θ := θ) (ρ := ρ)
      (le_max_right _ _) hθ hρ (T.finite_inter.image e) hsep (fun n => (hcd (hv n)).continuousOn)
      (fun n z _ => hM _ (mem_univ _)) (fun n => (hA n).trans_eq hA'.symm)
      (fun n => mem_image_of_mem e (hx n)) (fun n => mem_image_of_mem e (hy n)) hbot htop
      (fun g hg => by
        obtain ⟨i, -, u, hu, rfl⟩ := hg
        exact (hcd hu).of_le (WithTop.coe_le_coe.2 le_top))
      hcompact
      (fun g hg hgA => by
        obtain ⟨i, -, u, hu, rfl⟩ := hg
        obtain ⟨a, ha, b, hb, h1, h2⟩ := exists_ends_of_finite_energy T hq hbd hu
          (hgA.trans_lt ENNReal.ofReal_lt_top).ne
        exact ⟨e a, mem_image_of_mem e ha, e b, mem_image_of_mem e hb, h1, h2⟩)
      (fun g hg _ hle => by
        obtain ⟨i, -, u, hu, rfl⟩ := hg
        obtain ⟨a, ha, hd⟩ := hquiet i u hu hle
        exact ⟨e a, mem_image_of_mem e ha, (dist_sliceMean_le (hcd hu).continuousOn
          fun s hs => (hd s hs).le).trans_lt (half_lt_self hρ)⟩)
      hP hbig
  choose i' hi' u hu hgu using fun j => (hwin j).1
  obtain rfl : g = fun j => e ∘ u j := funext hgu
  choose a ha hap using hp
  refine ⟨q, ψ, k, m, c, B, u, ι, a, hq, hψ, hι, hgap,
    fun j => ⟨⟨i' j, hi' j, hu j⟩, (hwin j).2.1.trans_eq hA', (hwin j).2.2⟩, hne, ha,
    fun n => T.isClosedEmbedding.injective ((hap _).trans (hp0 n)),
    fun n => T.isClosedEmbedding.injective ((hap _).trans (hp1 n)), fun i => ?_⟩
  obtain ⟨h1, h2, z, hz, hne'⟩ := hchain i
  simp only [← hap, Function.comp_apply] at h1 h2 hne'
  exact ⟨h1, h2, z, hz, fun h => hne' (congrArg e h)⟩


end FloerAnalysis

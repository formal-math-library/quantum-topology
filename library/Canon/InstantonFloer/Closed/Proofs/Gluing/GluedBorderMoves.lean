/-
Framings of pieces for gluing stay under small moves of the term and of the vectors.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderModel

/-!
# Small moves of pieces for gluing

A piece for gluing frames every operator whose term is near its own, also with vectors moved a
little on a bounded window of time, in terms of the bound of the piece alone.  So it does along
the segment of vectors, and the moved border keeps the orientation.

## Main results

* `FarTopology.InstantonClosed.IsBorderReading.exists_moved`: the moved border is read nearby.
* `FarTopology.InstantonClosed.relSign_eq_one_of_segment`: segments of vectors keep orientations.
* `FarTopology.InstantonClosed.GluingPiece.relSign_moved`: moved framings.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A smooth path of pairs of compact support in time has every weight. -/
theorem mem_weightedPaths_of_eq_zero {u : PairPath M} (hu : u ∈ smoothPaths M) {ρ : ℝ}
    (h0 : ∀ t, ρ < |t| → u t = 0) (a b : ℝ) : u ∈ weightedPaths e a b :=
  isBddPairPath_of_mem_sections (mem_sections_of_eq_zero
    ⟨isSmoothPairPath_smul hu.1 (contDiff_weightExponent a b).exp, fun t x => by
      simp [hu.2 t x]⟩ fun t ht => by rw [h0 t ht, smul_zero])

/-- **Segments of vectors keep orientations**: if the borders along the segment between two
families of vectors all frame a linear map, the two ends give one orientation. -/
theorem relSign_eq_one_of_segment {V : Type*} [AddCommGroup V] [Module ℝ V] {D : V → V}
    {E : Submodule ℝ V} {Q₀ : Set (V → ℝ)} (hD : IsLinearMap ℝ fun u : E => D u)
    (hQ₀ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : E => q u) {m n : ℕ} {ψ ψ' : Fin m → V}
    {Q : V → Fin n → ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    (hf : ∀ σ ∈ Icc (0 : ℝ) 1,
      Border.IsFraming (⟨m, n, (1 - σ) • ψ + σ • ψ', Q, N⟩ : Border V V) D E E Q₀) :
    relSign D (E : Set V) E Q₀ (⟨m, n, ψ', Q, N⟩ : Border V V) (⟨m, n, ψ, Q, N⟩ : Border V V) =
      1 := by
  set g : Border V V := ⟨m, n, ψ, Q, N⟩
  have hg : g.IsFraming D E E Q₀ := by simpa using hf 0 ⟨le_rfl, zero_le_one⟩
  have hψ' : ∀ j, ψ' j ∈ E := fun j => by
    have h : ((1 - 1 : ℝ) • ψ + (1 : ℝ) • ψ') j ∈ E := (hf 1 ⟨zero_le_one, le_rfl⟩).1 j
    simpa using h
  have hev : ∀ σ₀ : Icc (0 : ℝ) 1, ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] (σ₀ : ℝ),
      relSign D (E : Set V) E Q₀ (⟨m, n, (1 - σ) • ψ + σ • ψ', Q, N⟩ : Border V V) g =
        relSign D (E : Set V) E Q₀
          (⟨m, n, (1 - (σ₀ : ℝ)) • ψ + (σ₀ : ℝ) • ψ', Q, N⟩ : Border V V) g := by
    intro σ₀
    refine eventually_relSign_eq (D := fun _ : ℝ => D) (ψ := fun σ => (1 - σ) • ψ + σ • ψ')
      (Q := fun _ => Q) σ₀.2 (fun _ _ => hD) hf (fun _ _ => hg) fun a w hw y => ?_
    set w₀ := ∑ j, a j • ψ j + w
    set w₁ := ∑ j, a j • ψ' j + w
    have hw₀ : w₀ ∈ E := add_mem (sum_mem fun j _ => E.smul_mem _ (hg.1 j)) hw
    have hw₁ : w₁ ∈ E := add_mem (sum_mem fun j _ => E.smul_mem _ (hψ' j)) hw
    obtain ⟨hu₀, hx₀⟩ := Border.solve_spec (hg.2.2.2.2 w₀ hw₀ y).exists
    obtain ⟨hu₁, hx₁⟩ := Border.solve_spec (hg.2.2.2.2 w₁ hw₁ y).exists
    set s₀ := Border.solve D (E : Set V) g.ψ g.Q g.M (w₀, y)
    set s₁ := Border.solve D (E : Set V) g.ψ g.Q g.M (w₁, y)
    have hs : ∀ σ : ℝ, Border.solve D (E : Set V) g.ψ g.Q g.M
        (∑ j, a j • ((1 - σ) • ψ + σ • ψ') j + w, y) =
          ((1 - σ) • s₀.1 + σ • s₁.1, (1 - σ) • s₀.2 + σ • s₁.2) := fun σ => by
      have hwσ : ∑ j, a j • ((1 - σ) • ψ + σ • ψ') j + w = (1 - σ) • w₀ + σ • w₁ := by
        simp only [w₀, w₁, Pi.add_apply, Pi.smul_apply, smul_add, Finset.smul_sum,
          Finset.sum_add_distrib, smul_comm (a _)]
        module
      rw [hwσ]
      refine Border.solve_eq (hg.2.2.2.2 _ (add_mem (E.smul_mem _ hw₀) (E.smul_mem _ hw₁)) y)
        ⟨add_mem (E.smul_mem _ hu₀) (E.smul_mem _ hu₁), ?_⟩
      have e₀ : D s₀.1 + ∑ j, s₀.2 j • g.ψ j = w₀ := congrArg Prod.fst hx₀
      have e₁ : D s₁.1 + ∑ j, s₁.2 j • g.ψ j = w₁ := congrArg Prod.fst hx₁
      have f₀ : g.Q s₀.1 + g.M.mulVec s₀.2 = y := congrArg Prod.snd hx₀
      have f₁ : g.Q s₁.1 + g.M.mulVec s₁.2 = y := congrArg Prod.snd hx₁
      refine Prod.ext ?_ ?_
      · have h := hD.map_add ((1 - σ) • ⟨s₀.1, hu₀⟩) (σ • ⟨s₁.1, hu₁⟩)
        rw [hD.map_smul, hD.map_smul] at h
        simp only [Submodule.coe_add, Submodule.coe_smul] at h
        show D ((1 - σ) • s₀.1 + σ • s₁.1) + ∑ j, ((1 - σ) • s₀.2 + σ • s₁.2) j • g.ψ j =
          (1 - σ) • w₀ + σ • w₁
        rw [h, ← e₀, ← e₁]
        simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add,
          Finset.smul_sum, smul_smul, smul_eq_mul]
        abel
      · show g.Q ((1 - σ) • s₀.1 + σ • s₁.1) + g.M.mulVec ((1 - σ) • s₀.2 + σ • s₁.2) = y
        rw [hg.2.2.1 _ (E.smul_mem _ hu₀) _ (E.smul_mem _ hu₁), hg.2.2.2.1 _ _ hu₀,
          hg.2.2.2.1 _ _ hu₁, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        rw [show (1 - σ) • g.Q s₀.1 + σ • g.Q s₁.1 +
          ((1 - σ) • g.M.mulVec s₀.2 + σ • g.M.mulVec s₁.2) =
          (1 - σ) • (g.Q s₀.1 + g.M.mulVec s₀.2) + σ • (g.Q s₁.1 + g.M.mulVec s₁.2) by module,
          f₀, f₁, ← add_smul, sub_add_cancel, one_smul]
    have hlin : ∀ q ∈ Q₀, ∀ σ : ℝ,
        q ((1 - σ) • s₀.1 + σ • s₁.1) = (1 - σ) * q s₀.1 + σ * q s₁.1 := fun q hq σ => by
      have h := (hQ₀ q hq).map_add ((1 - σ) • ⟨s₀.1, hu₀⟩) (σ • ⟨s₁.1, hu₁⟩)
      rw [(hQ₀ q hq).map_smul, (hQ₀ q hq).map_smul] at h
      simpa using h
    refine ⟨?_, fun i => ?_, fun q hq => ?_⟩
    · simp only [hs]
      exact (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousWithinAt
    · have hQi : ∀ σ : ℝ, Q ((1 - σ) • s₀.1 + σ • s₁.1) i =
          (1 - σ) * Q s₀.1 i + σ * Q s₁.1 i := hlin _ (hg.2.1 i)
      simp only [hs, hQi]
      fun_prop
    · simp only [hs, hlin q hq]
      fun_prop
  set f : Icc (0 : ℝ) 1 → ℤ := fun σ => relSign D (E : Set V) E Q₀
    (⟨m, n, (1 - (σ : ℝ)) • ψ + (σ : ℝ) • ψ', Q, N⟩ : Border V V) g
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun σ₀ => by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (hev σ₀).comap _
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h := hloc.apply_eq_of_preconnectedSpace ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
  simp only [f, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at h
  exact h.trans (SingularInstanton.relSign_self hg E.zero_mem E.zero_mem hD.map_zero)

variable [ConnectedSpace M] {n : ℕ} {d a : ℝ} {F : ℝ → OrientedFrame o}
  {β : Border (PairPath M) (PairPath M)}
  {Ψ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}

/-- **Moved vectors are read nearby**: vectors moved inside a window of time, there by at most `ε`
in the order, are read within a multiple of `ε`. -/
theorem IsBorderReading.exists_moved (hF : IsRestingPath e F a)
    (h : IsBorderReading e F n d β Ψ Q) {ψ' : Fin β.m → PairPath M}
    (hψ : ∀ j, ψ' j ∈ orientationSubmodule e) {ρ ε : ℝ} (hε : 0 ≤ ε)
    (h0 : ∀ j t, ρ < |t| → ψ' j t = β.ψ j t)
    (hsmall : ∀ j (u : smoothPaths M), (u : PairPath M) = ψ' j - β.ψ j → ∀ t,
      ‖(trivialScale e).embed n (pathPairFields e F u t)‖ ≤ ε) :
    ∃ Ψ', IsBorderReading e F n d
        (⟨β.m, β.n, ψ', β.Q, β.M⟩ : Border (PairPath M) (PairPath M)) Ψ' Q ∧
      ‖Ψ' - Ψ‖ ≤ β.m * (Real.exp (|d| * ρ) * ε) := by
  let us : Fin β.m → smoothPaths M := fun j => ⟨ψ' j - β.ψ j,
    orientationSubmodule_le_smoothPaths (sub_mem (hψ j) (h.vec_mem j))⟩
  have hz : ∀ j t, ρ < |t| → (us j : PairPath M) t = 0 := fun j t ht => by
    show ψ' j t - β.ψ j t = 0
    rw [h0 j t ht, sub_self]
  have hw : ∀ j p q, (us j : PairPath M) ∈ weightedPaths e p q := fun j =>
    mem_weightedPaths_of_eq_zero (us j).2 (hz j)
  choose g hg0 hg using fun j => exists_vanishingPath (n := n) hF (us j)
    (show d - 1 < d by linarith) (show d < d + 1 by linarith) (hw j _ _)
  have hgn : ∀ j, ‖g j‖ ≤ Real.exp (|d| * ρ) * ε := fun j => by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [hg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_or_gt |t| ρ with ht | ht
    · refine mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans ?_)) (hsmall j _ rfl t)
        (norm_nonneg _) (Real.exp_pos _).le
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg d)
    · rw [show pathPairFields e F (us j) t = 0 from by
        show frameFields e (F t) (smoothField e (us j) t) = 0
        rw [show smoothField e (us j) t = 0 from toPair_injective (by simp [hz j t ht])]
        exact map_zero _, map_zero, norm_zero, mul_zero]
      positivity
  set Δ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)) :=
    (Fintype.linearCombination ℝ g).toContinuousLinearMap with hΔ
  refine ⟨Ψ + Δ, ⟨hψ, fun j => ?_, h.forms, fun p u hu t => ?_, fun p => ?_, h.eval⟩, ?_⟩
  · show ψ' j ∈ weightedPaths e d d
    rw [show ψ' j = β.ψ j + (us j : PairPath M) from (add_sub_cancel _ _).symm]
    exact add_mem (h.vec_weighted j) (hw j d d)
  · set v : smoothPaths M := u - ∑ j, p j • us j
    have hv : (v : PairPath M) = ∑ j, p j • β.ψ j := by
      simp only [v, Submodule.coe_sub, hu, Submodule.coe_sum, Submodule.coe_smul, us,
        smul_sub, Finset.sum_sub_distrib]
      exact sub_sub_cancel _ _
    rw [show u = v + ∑ j, p j • us j from (sub_add_cancel _ _).symm]
    simp [hΔ, h.vec p v hv, Fintype.linearCombination_apply, hg, map_sum, map_smul,
      Finset.sum_apply, Finset.smul_sum, smul_comm (Real.exp (d * t))]
  · have h' := tendsto_finsetSum Finset.univ fun j _ => (hg0 j).const_smul (p j)
    simp only [smul_zero, Finset.sum_const_zero] at h'
    refine Tendsto.congr (fun t => ?_)
      (add_zero (0 : Completion (PairFields e)) ▸ (h.tail p).add h')
    simp [hΔ, Fintype.linearCombination_apply]
  · rw [add_sub_cancel_left]
    refine Δ.opNorm_le_bound (by positivity) fun p => ?_
    simp only [hΔ, LinearMap.coe_toContinuousLinearMap', Fintype.linearCombination_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_smul_le _ _).trans
      (mul_le_mul (norm_le_pi_norm p j) (hgn j) (norm_nonneg _) (norm_nonneg p))).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

variable {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Moved pieces frame**, and the moved border keeps the orientation. -/
theorem GluingPiece.relSign_moved (p : GluingPiece e n d F B β P Y) (hF : IsRestingPath e F a)
    (hu : ∀ z, ‖z‖ ≤ ‖p.unknowns z‖) {c : ℝ} (hc : ‖p.sol‖ ≤ c) {L : ℝ → Pair M → Pair M}
    (hL : IsLinearMap ℝ fun u : orientationSubmodule e => pathOperator L (fun _ => 0) u)
    {X' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hX : IsReadOperator e F n d (pathOperator L fun _ => 0) X')
    {ψ' : Fin β.m → PairPath M} (hψ : ∀ j, ψ' j ∈ orientationSubmodule e) {ρ ε : ℝ}
    (hε : 0 ≤ ε) (h0 : ∀ j t, ρ < |t| → ψ' j t = β.ψ j t)
    (hsmall : ∀ j (u : smoothPaths M), (u : PairPath M) = ψ' j - β.ψ j → ∀ t,
      ‖(trivialScale e).embed n (pathPairFields e F u t)‖ ≤ ε)
    (hs : c * (‖X' - B‖ + β.m * (Real.exp (|d| * ρ) * ε)) ≤ 1 / 2) :
    Border.IsFraming (⟨β.m, β.n, ψ', β.Q, β.M⟩ : Border (PairPath M) (PairPath M))
        (pathOperator L fun _ => 0) (orientationSubmodule e) (orientationSubmodule e)
        (evalForms M) ∧
      relSign (pathOperator L fun _ => 0) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M)
        (⟨β.m, β.n, ψ', β.Q, β.M⟩ : Border (PairPath M) (PairPath M)) β = 1 := by
  have hψβ := p.reading.vec_mem
  have key : ∀ σ ∈ Icc (0 : ℝ) 1, Border.IsFraming
      (⟨β.m, β.n, (1 - σ) • β.ψ + σ • ψ', β.Q, β.M⟩ : Border (PairPath M) (PairPath M))
      (pathOperator L fun _ => 0) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M) := fun σ hσ => by
    obtain ⟨Ψ', hr, hΔ⟩ := IsBorderReading.exists_moved hF p.reading
      (ψ' := (1 - σ) • β.ψ + σ • ψ')
      (fun j => add_mem (Submodule.smul_mem _ _ (hψβ j)) (Submodule.smul_mem _ _ (hψ j))) hε
      (fun j t ht => by
        simp only [Pi.add_apply, Pi.smul_apply, h0 j t ht, ← add_smul, sub_add_cancel, one_smul])
      (fun j u hu' t => by
        set w : smoothPaths M := ⟨ψ' j - β.ψ j,
          orientationSubmodule_le_smoothPaths (sub_mem (hψ j) (hψβ j))⟩
        rw [show u = σ • w from Subtype.ext (by
          simp only [hu', w, Pi.add_apply, Pi.smul_apply, Submodule.coe_smul]
          module)]
        simp only [map_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hσ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans (hsmall j w rfl t))
    set V := Ψ'.comp p.unknowns.symm.toContinuousLinearMap
    have hV : ‖V - p.vec‖ ≤ β.m * (Real.exp (|d| * ρ) * ε) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have h := ((Ψ' - p.vec.comp p.unknowns.toContinuousLinearMap).le_opNorm
        (p.unknowns.symm x)).trans (mul_le_mul hΔ (hu _) (norm_nonneg _) (by positivity))
      simpa [V] using h
    obtain ⟨R', hR', -⟩ := p.solves.exists_near (B' := X') (Ψ' := V)
      (le_trans (mul_le_mul hc (add_le_add le_rfl hV) (by positivity)
        ((norm_nonneg _).trans hc)) hs)
    refine GluingPiece.isFraming
      ⟨V, p.form, p.mat, R', p.unknowns, p.equations, hR', ?_, p.mat_eq⟩ hX
    convert hr using 1
    exact ContinuousLinearMap.ext fun z => by simp [V]
  refine ⟨by simpa using key 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  exact relSign_eq_one_of_segment (ψ := β.ψ) hL (fun q hq => isLinearMap_evalForms _ hq) key

end FarTopology.InstantonClosed

end

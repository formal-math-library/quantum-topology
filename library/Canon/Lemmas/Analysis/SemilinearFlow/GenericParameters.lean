/-
Generic parameters for the flow lines of a family of semilinear equations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GreenOperator
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Generic parameters

For a smooth family of semilinear equations with an action of the circle, all flow lines between
hyperbolic points at which the equation together with the parameters is regular are regular, if the
parameters are generic.

## Main results

* `SemilinearFlow.isSeparable_setOf_tendsto`: paths with limits form a separable set.
* `SemilinearFlow.exists_isGδ_forall_isLinearSolution`: generic parameters.
-/

open Filter Function Set TopologicalSpace Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution mulOp)
open FurtherProofs.InstantonKnot (countable_of_eigenvalues)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- The bounded paths with limits at both ends form a separable set. -/
theorem isSeparable_setOf_tendsto {E : Type*} [MetricSpace E] [SecondCountableTopology E] :
    IsSeparable {y : ℝ →ᵇ E | ∃ x x', Tendsto y atBot (𝓝 x) ∧ Tendsto y atTop (𝓝 x')} := by
  have hn (n : ℕ) : -(n : ℝ) ≤ n := by linarith [n.cast_nonneg (α := ℝ)]
  -- the paths which are constant outside a compact interval
  let K (n : ℕ) : C(ℝ, Icc (-(n : ℝ)) n) := ⟨projIcc _ _ (hn n), continuous_projIcc⟩
  let T (n : ℕ) : Set (ℝ →ᵇ E) := range fun f : C(Icc (-(n : ℝ)) n, E) =>
    (ContinuousMap.equivBoundedOfCompact _ _ f).compContinuous (K n)
  have hT (n : ℕ) : IsSeparable (T n) := isSeparable_range
    ((BoundedContinuousFunction.continuous_compContinuous (K n)).comp
      (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact _ _).uniformContinuous.continuous)
  refine (IsSeparable.iUnion hT).closure.mono fun y ⟨x, x', hx, hx'⟩ => ?_
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨a, ha⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hx _ hε')
  obtain ⟨a', ha'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hx' _ hε')
  obtain ⟨n, hna⟩ := exists_nat_ge (max (-a) a')
  have h1 : -(n : ℝ) ≤ a := by linarith [le_max_left (-a) a']
  have h2 : a' ≤ n := (le_max_right _ _).trans hna
  refine ⟨_, mem_iUnion.2 ⟨n, ⟨fun s => y s, y.continuous.comp continuous_subtype_val⟩, rfl⟩, ?_⟩
  refine ((BoundedContinuousFunction.dist_le (by positivity : (0 : ℝ) ≤ 2 * (ε / 3))).2
    fun t => ?_).trans_lt (by linarith)
  show dist (y t) (y (projIcc _ _ (hn n) t)) ≤ _
  rcases le_total t (-n) with ht | ht
  · rw [projIcc_of_le_left _ ht]
    linarith [dist_triangle_right (y t) (y (-n)) x, ha t (ht.trans h1), ha _ h1]
  rcases le_total t n with ht' | ht'
  · rw [projIcc_of_mem _ ⟨ht, ht'⟩, dist_self]
    positivity
  · rw [projIcc_of_right_le _ ht']
    linarith [dist_triangle_right (y t) (y n) x', ha' t (h2.trans ht'), ha' _ h2]

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A Hilbert space with a countable basis is separable. -/
theorem separableSpace_of_countable [Countable ι] (b : HilbertBasis ι ℝ H) : SeparableSpace H := by
  rw [← isSeparable_univ_iff]
  have h := ((countable_range b).isSeparable.span (R := ℝ)).closure
  rwa [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at h

variable [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- **Generic parameters.**  For a dense `G_δ` of parameters all flow lines between hyperbolic
points are regular at which the equation together with the parameters is regular. -/
theorem exists_isGδ_forall_isLinearSolution
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {J : H →L[ℝ] H}
    (hJ : IsCircleAction b lam J) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [SecondCountableTopology P] {U : Set H} (hU : IsOpen U) {N : P → H → H}
    (hN : ContDiffOn ℝ ∞ (fun p : P × H => N p.1 p.2) (univ ×ˢ U))
    (hNJ : ∀ ε θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N ε (rotate J θ x) = rotate J θ (N ε x))
    (hJU : ∀ x ∈ U, J x ≠ 0) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ ε ∈ G, ∀ x ∈ U, ∀ x' ∈ U, ∀ y,
      IsFlowLine b lam (N ε) x x' y → (∀ t, y t ∈ U) → IsHyperbolicAt b lam J (N ε) x →
      IsHyperbolicAt b lam J (N ε) x' →
      (∀ f : ℝ →ᵇ H, ∃ (p : P) (v : ℝ →ᵇ H), IsLinearSolution b lam J (N ε) y
        (fun t => f t - fderiv ℝ (fun q => N q (y t)) ε p) v) →
      ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J (N ε) y f v := by
  obtain ⟨m, G, hG, hfred⟩ := exists_green (b := b) hfin
  have := countable_of_eigenvalues hfin
  have := separableSpace_of_countable b
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hNε (ε : P) : ContDiffOn ℝ ∞ (N ε) U :=
    hN.comp (f := fun x => (ε, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  -- the flow lines at which the equation together with the parameters is regular
  let S : Set (P × (ℝ →ᵇ H)) := {q | ∃ x ∈ U, ∃ x' ∈ U, IsFlowLine b lam (N q.1) x x' q.2 ∧
    (∀ t, q.2 t ∈ U) ∧ IsHyperbolicAt b lam J (N q.1) x ∧ IsHyperbolicAt b lam J (N q.1) x' ∧
      ∀ f : ℝ →ᵇ H, ∃ (p : P) (v : ℝ →ᵇ H), IsLinearSolution b lam J (N q.1) q.2
        (fun t => f t - fderiv ℝ (fun ε => N ε (q.2 t)) q.1 p) v}
  have : SecondCountableTopology S := by
    refine (IsSeparable.mono (IsSeparable.prod (.of_separableSpace univ)
      isSeparable_setOf_tendsto) ?_).secondCountableTopology
    rintro q ⟨x, _, x', _, h, -⟩
    exact ⟨mem_univ _, x, x', h.tendsto_atBot, h.tendsto_atTop⟩
  -- those which are not regular, with a bound of the index
  let C (k : ℕ) : Set S := {s | (¬ ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H,
    IsLinearSolution b lam J (N s.1.1) s.1.2 f v) ∧ ∃ B : ℝ →ᵇ (H →L[ℝ] H),
      (∀ t, B t = linearTerm J (N s.1.1) (s.1.2 t)) ∧
        (ContinuousLinearMap.id ℝ (ℝ →ᵇ H) - m • G + mulOp B ∘L G).toLinearMap.index < k + 1}
  have hle {ε : P} {x x' : H} {y : ℝ →ᵇ H} (hy : IsFlowLine b lam (N ε) x x' y)
      (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) : ∃ c > 0, ∀ t, c ≤ ‖J (y t)‖ := by
    obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
    obtain ⟨c, hc, hcK⟩ := exists_le_norm_apply (J := J) hK fun z hz => hJU z (hKU hz)
    exact ⟨c, hc, fun t => hcK _ (hyK t)⟩
  have key (k : ℕ) : ∃ D : Set P, IsGδ D ∧ Dense D ∧ ∀ s : S, s.1.1 ∈ D → s ∉ C k := by
    refine FurtherProofs.PropertyP.exists_isGδ_regular_parameters (k := k + 1) (X := ℝ →ᵇ H)
      (Z := ℝ →ᵇ H) (Nat.le_add_left 1 k) (π := fun s : S => s.1.1)
      (continuous_fst.comp continuous_subtype_val) ?_
    rintro ⟨⟨ε₀, y⟩, x, hx, x', hx', hy, hyU, h, h', hp⟩ ⟨-, B, hB, hi⟩
    obtain ⟨F, hF, hF0, hFd, hnear⟩ := hy.exists_nearbyEquation (J := J) hU hN hG hyU hx hx'
    obtain ⟨V, hV, h0V, hFV⟩ := hF.contDiffWithinAt.contDiffOn' (m := (k + 1 : ℕ))
      (by exact_mod_cast le_top) (by simp)
    rw [insert_eq_of_mem (mem_univ _), univ_inter] at hFV
    -- the derivative at the flow line
    have hd (g : ℝ →ᵇ H) (p : P) (t : ℝ) : fderiv ℝ F (0, ε₀) (g, p) t = g t - m • G g t +
        (fderiv ℝ (fun ε => N ε (y t)) ε₀ p + B t (G g t)) := by
      rw [hFd.self_of_nhds.2.2, hB, linearTerm]
      simp
      abel
    have hinl : (fderiv ℝ F (0, ε₀)).comp (.inl ℝ (ℝ →ᵇ H) P) =
        ContinuousLinearMap.id ℝ (ℝ →ᵇ H) - m • G + mulOp B ∘L G := by
      ext g t
      refine (hd g 0 t).trans ?_
      simp
    refine ⟨V, F, hV, hFV, h0V, hF0, fun f => ?_, ?_, ?_, fun W hW => ?_⟩
    · obtain ⟨p, v, hv⟩ := hp f
      set r := fderiv ℝ F (0, ε₀) (0, p)
      have hr (t : ℝ) : r t = fderiv ℝ (fun ε => N ε (y t)) ε₀ p := by
        refine (hd 0 p t).trans ?_
        simp
      have hGv : G (f - r - mulOp B v + m • v) = v := by
        refine (hG _ v).1 ?_
        convert show IsSolution b lam _ v from hv using 2 with t
        simp [hr, hB]
      refine ⟨(f - r - mulOp B v + m • v, p), ?_⟩
      ext t
      rw [hd, hGv, ← hr]
      simp
    · obtain ⟨B', hB', h₀, h₁⟩ := hy.exists_termPath (J := J) hU (hNε ε₀) hyU hx hx'
      obtain rfl : B' = B := DFunLike.ext _ _ fun t => (hB' t).trans (hB t).symm
      exact hinl ▸ hfred B' _ _ h₀ h₁ h.2.2 h'.2.2
    · rw [hinl]
      exact_mod_cast hi
    · rw [nhds_prod_eq] at hFd
      obtain ⟨W₁, hW₁, V₁, hV₁, h1⟩ := mem_prod_iff.1 hFd
      have h2 := hnear _ (inter_mem hW hW₁)
      rw [nhds_prod_eq] at h2
      obtain ⟨W₂, hW₂, V₂, hV₂, h2⟩ := mem_prod_iff.1 h2
      obtain ⟨c, hc, hyc⟩ := hle hy hyU hx hx'
      have h3 : Tendsto (fun s : S => s.1.1) (𝓝 ⟨(ε₀, y), x, hx, x', hx', hy, hyU, h, h', hp⟩)
        (𝓝 ε₀) := (continuous_fst.comp continuous_subtype_val).continuousAt
      have h4 : Tendsto (fun s : S => s.1.2) (𝓝 ⟨(ε₀, y), x, hx, x', hx', hy, hyU, h, h', hp⟩)
        (𝓝 y) := (continuous_snd.comp continuous_subtype_val).continuousAt
      filter_upwards [h3 hV₁, h3 hV₂, h4.eventually (hJ.eventually_exists_angle hc hyc hW₂)]
      rintro ⟨⟨ε, y₁⟩, x₁, hx₁, x₁', hx₁', hy₁, hyU₁, h₁⟩ hε₁ hε₂ ⟨v, hv, θ, hθv, hθ⟩ ⟨hns, -⟩
      -- the nearby flow line, rotated
      have h5 : IsSolution b lam (fun t => -(N ε (y t + v t) + ⟪J (y t), v t⟫ • J (y t + v t)))
          fun t => y t + v t := by
        convert hJ.isSolution_rotate hfin hy₁.isSolution hθ using 2 with t
        · rw [map_neg, ← (hNJ ε _ _ (hyU₁ t)).2, hθv]
          module
        · exact (hθv _).symm
      obtain ⟨g, hg, hGg, hFg⟩ := h2 (mk_mem_prod hv hε₂) h5
      refine ⟨g, hg.1, hFg, fun hsurj => hns ?_⟩
      obtain ⟨c₁, hc₁, hyc₁⟩ := hle hy₁ hyU₁ hx₁ hx₁'
      refine exists_isLinearSolution_of_rotated hJ hfin hU ((hNε ε).differentiableOn (by simp))
        (hNJ ε) (f₀ := 0) (fun _ => map_zero J) (by simpa using hy₁.isSolution) hyU₁ hc₁ hyc₁ hθv hθ
        fun f => ?_
      obtain ⟨u, hu⟩ := hsurj f
      refine ⟨G u, ?_⟩
      convert (hG u _).2 rfl using 2 with t
      have h6 : f t = fderiv ℝ F (g, ε) (u, 0) t := congrArg (fun f : ℝ →ᵇ H => f t) hu.symm
      rw [h6, (h1 (mk_mem_prod hg.2 hε₁)).2.2, hGg, map_zero, zero_add]
      abel
  choose D hD hDd hDC using key
  refine ⟨⋂ k, D k, .iInter hD, dense_iInter_of_Gδ hD hDd, fun ε hε x hx x' hx' y hy hyU h h' hp =>
    by_contra fun hns => ?_⟩
  obtain ⟨B, hB, -⟩ := hy.exists_termPath (J := J) hU (hNε ε) hyU hx hx'
  obtain ⟨K, -, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  set i := (ContinuousLinearMap.id ℝ (ℝ →ᵇ H) - m • G + mulOp B ∘L G).toLinearMap.index
  exact hDC i.toNat ⟨(ε, .ofNormedAddCommGroup y hy.continuous M fun t => hM _ (hyK t)),
    x, hx, x', hx', hy, hyU, h, h', hp⟩ (mem_iInter.1 hε _)
      ⟨hns, B, hB, Int.lt_add_one_iff.2 (Int.self_le_toNat _)⟩

end SemilinearFlow

/-
The gauge action is bounded below along a trajectory through irreducible connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceDynamics
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# The inequality of Poincaré at irreducible connections

A function is near the kernel of the extended Hessian when its gauge action is small, by the
eigenbasis, and no function but zero is in that kernel at an irreducible connection.  So the gauge
action is bounded below in square mean.  The bound moves with the supremum of the connection, so
along a path which converges at both ends to irreducible connections it is uniform.

* `FarTopology.InstantonClosed.exists_mul_norm_le_gaugeEnd`: at one connection.
* `FarTopology.InstantonClosed.exists_mul_norm_le_gaugeEnd_path`: along a path with ends.
* `FarTopology.InstantonClosed.exists_mul_norm_le_gaugeEnd_flowLine`: along a trajectory.
-/

open Set Module Filter Topology InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Abstract

variable {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  (b : HilbertBasis ι ℝ (Completion S)) {ev : ι → S} {lam : ι → ℝ} {T : End ℝ S}

/-- A symmetric operator with an eigenbasis whose eigenvalues have no limit at zero controls the
distance to its kernel. -/
theorem exists_dist_kernel_le (hb : ∀ k, (ev k : Completion S) = b k)
    (heig : ∀ k, T (ev k) = lam k • ev k) (hT : T.IsSymmetric)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) :
    ∃ c, 0 ≤ c ∧ FiniteDimensional ℝ (Submodule.span ℝ (range fun k : {k // lam k = 0} => ev k)) ∧
      ∀ u : S, ∃ v ∈ Submodule.span ℝ (range fun k : {k // lam k = 0} => ev k),
        ‖u - v‖ ≤ c * ‖T u‖ := by
  classical
  obtain ⟨F, hF⟩ := hfin 1
  have hz : ∀ k, lam k = 0 → k ∈ F := fun k hk => by
    by_contra h
    have := hF k h
    rw [hk, abs_zero] at this
    linarith
  have : Finite {k // lam k = 0} :=
    Finite.of_injective (fun k : {k // lam k = 0} => (⟨k.1, hz k.1 k.2⟩ : F))
      fun k l h => Subtype.ext (congrArg Subtype.val h :)
  set G := F.filter fun k => lam k ≠ 0
  set c := 1 + ∑ k ∈ G, |lam k|⁻¹ with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => inv_nonneg.2 (abs_nonneg _))
  have hle : ∀ k, lam k ≠ 0 → 1 ≤ c * |lam k| := fun k hk => by
    by_cases hkF : k ∈ F
    · have h1 : |lam k|⁻¹ ≤ c := le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun k => |lam k|⁻¹) (fun l _ => inv_nonneg.2 (abs_nonneg _))
          (Finset.mem_filter.2 ⟨hkF, hk⟩))
      calc (1 : ℝ) = |lam k|⁻¹ * |lam k| := (inv_mul_cancel₀ (abs_ne_zero.2 hk)).symm
        _ ≤ c * |lam k| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    · exact one_le_mul_of_one_le_of_one_le hc1 (hF k hkF)
  refine ⟨c, zero_le_one.trans hc1, FiniteDimensional.span_of_finite ℝ (finite_range _),
    fun u => ?_⟩
  set v := ∑ k ∈ F.filter fun k => lam k = 0, ⟪b k, (u : Completion S)⟫ • ev k
  refine ⟨v, Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, rfl⟩), ?_⟩
  have hcoef : ∀ k, ⟪b k, ((u - v : S) : Completion S)⟫ =
      if lam k = 0 then 0 else ⟪b k, (u : Completion S)⟫ := fun k => by
    have hsum : ∀ k, ⟪b k, (v : Completion S)⟫ =
        if lam k = 0 then ⟪b k, (u : Completion S)⟫ else 0 := fun k => by
      have hv : (v : Completion S) =
          ∑ l ∈ F.filter fun l => lam l = 0, ⟪b l, (u : Completion S)⟫ • b l := by
        simp only [v, ← Completion.coe_toComplₗᵢ (𝕜 := ℝ), map_sum, map_smul]
        simp only [Completion.coe_toComplₗᵢ, hb]
      rw [hv, inner_sum]
      simp only [real_inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_filter]
      by_cases hk : lam k = 0
      · rw [if_pos ⟨hz k hk, hk⟩, if_pos hk]
      · rw [if_neg fun h => hk h.2, if_neg hk]
    rw [Completion.coe_sub, inner_sub_right, hsum]
    split_ifs <;> simp
  have hTk : ∀ k, ⟪b k, (T u : Completion S)⟫ = lam k * ⟪b k, (u : Completion S)⟫ := fun k => by
    rw [← hb, Completion.inner_coe, Completion.inner_coe, ← hT (ev k) u, heig,
      real_inner_smul_left]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (zero_le_one.trans hc1) (norm_nonneg _)) ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← Completion.inner_coe, ← Completion.inner_coe (T u)]
  refine hasSum_le (fun k => ?_) (b.hasSum_inner_mul_inner _ _)
    ((b.hasSum_inner_mul_inner _ _).mul_left (c ^ 2))
  rw [real_inner_comm (b k) (_ : Completion S), real_inner_comm (b k) (T u : Completion S),
    hcoef, hTk]
  split_ifs with hk
  · simp [hk]
  · have h := mul_self_le_mul_self zero_le_one (hle k hk)
    rw [mul_mul_mul_comm, abs_mul_abs_self, one_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right h (mul_self_nonneg ⟪b k, (u : Completion S)⟫)]

end Abstract

omit [T2Space M] in
/-- The gauge actions of near connections are near. -/
theorem norm_gaugeEnd_ge {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hd : ∀ a x, ‖A' a x - A a x‖ ≤ ρ) {κ : ℝ} (ψ : functionFields e)
    (h : κ * ‖ψ‖ ≤ ‖gaugeEnd hA ψ‖) :
    (κ - 2 * ‖hessianBracket‖ * ρ) * ‖ψ‖ ≤ ‖gaugeEnd hA' ψ‖ := by
  have hb : ‖bracketMap (diffField e hA hA').1 ψ.1‖ ≤ 2 * ‖hessianBracket‖ * ρ * ‖ψ‖ :=
    (norm_bracketMap_le (mul_nonneg zero_le_two hρ) (norm_toFormFields_apply_le _ hρ hd) _).trans_eq
      (by rw [← Submodule.coe_norm]; ring)
  have hs : ‖gaugeEnd hA ψ‖ ≤
      ‖gaugeEnd hA' ψ‖ + ‖bracketMap (diffField e hA hA').1 ψ.1‖ := by
    rw [Submodule.coe_norm, Submodule.coe_norm, gaugeEnd_diffField hA hA' ψ]
    exact norm_le_add_norm_add _ _
  rw [sub_mul]
  linarith

omit [T2Space M] in
/-- Near a connection half of a lower bound of its gauge action holds. -/
theorem half_mul_norm_le_gaugeEnd {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A')
    {κ : ℝ} (hκ : 0 < κ) (hd : ∀ a x, ‖A' a x - A a x‖ ≤ κ / (4 * ‖hessianBracket‖ + 1))
    (ψ : functionFields e) (h : κ * ‖ψ‖ ≤ ‖gaugeEnd hA ψ‖) :
    κ / 2 * ‖ψ‖ ≤ ‖gaugeEnd hA' ψ‖ := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (norm_gaugeEnd_ge hA hA' (by positivity) hd ψ h)
  have h : 2 * ‖hessianBracket‖ * (κ / (4 * ‖hessianBracket‖ + 1)) ≤ κ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg hessianBracket]
  linarith

variable [ConnectedSpace M]

/-- **At an irreducible connection the gauge action is bounded below.** -/
theorem exists_mul_norm_le_gaugeEnd {A : Form M} (hA : IsConnection A)
    (hirr : IsIrreducible e A) :
    ∃ κ > 0, ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖gaugeEnd hA ψ‖ := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ :=
    exists_eigenBasis (solvableOperator_extendedHessianEnd (e := e) hA).toRegularOperator
  obtain ⟨c, hc, hW, hdist⟩ :=
    exists_dist_kernel_le b hb heig (isSymmetric_extendedHessianEnd (e := e) hA) hfin
  set W := Submodule.span ℝ (range fun k : {k // lam k = 0} => ev k)
  have hker : W ≤ LinearMap.ker (extendedHessianEnd (e := e) hA) :=
    Submodule.span_le.2 <| range_subset_iff.2 fun k => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, heig, k.2, zero_smul]
  have hinj : LinearMap.ker (formPart.domRestrict W) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun w hw => by
      have hw0 : formPart (w : PairFields e) = 0 := hw
      have h2 : (toPair (w : PairFields e)).2 = 0 := by
        have := congrArg (fun u => (toPair u).2) hw0
        simpa [toPair_formPart] using this
      obtain ⟨hs, hre, -⟩ := isSmoothPair_toPair (w : PairFields e)
      have h1 := toPair_gaugeEnd hA ⟨(w : PairFields e), mem_functionFields.2 h2⟩
      have h0 : (gaugeEnd hA ⟨(w : PairFields e), mem_functionFields.2 h2⟩ : PairFields e) = 0 :=
        hker w.2
      rw [h0, map_zero] at h1
      have hξ := eq_zero_of_covDeriv_eq_zero hirr hs hre h1.symm
      exact Subtype.ext (toPair_injective (by
        rw [Submodule.coe_zero, map_zero]; exact Prod.ext hξ h2))
  obtain ⟨K, hK, hKb⟩ := (formPart.domRestrict W).exists_antilipschitzWith hinj
  refine ⟨(c + K * c + 1)⁻¹, by positivity, fun ψ => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity), Submodule.coe_norm]
  obtain ⟨v, hv, hd⟩ := hdist ψ.1
  have hT : ‖extendedHessianEnd hA ψ.1‖ = ‖gaugeEnd hA ψ‖ := rfl
  rw [hT] at hd
  have hv' : ‖v‖ ≤ K * ‖formPart v‖ :=
    ZeroHomClass.bound_of_antilipschitz (formPart.domRestrict W) hKb ⟨v, hv⟩
  have hψ : formPart ψ.1 = 0 := toPair_injective <| by
    rw [toPair_formPart, map_zero, mem_functionFields.1 ψ.2]
    rfl
  have hfv : ‖formPart v‖ ≤ c * ‖gaugeEnd hA ψ‖ := by
    have h := norm_formProj_le (ψ.1 - v)
    change ‖formPart (ψ.1 - v)‖ ≤ _ at h
    rw [map_sub, hψ, zero_sub, norm_neg] at h
    exact h.trans hd
  have h := norm_le_insert' ψ.1 v
  nlinarith [norm_nonneg (gaugeEnd hA ψ), mul_le_mul_of_nonneg_left hfv K.coe_nonneg]

variable {α β : Form M} {Z : ℝ → Form M}

/-- **Along a path of irreducible connections** which tends uniformly to irreducible connections at
both ends the gauge action is bounded below uniformly. -/
theorem exists_mul_norm_le_gaugeEnd_path (hZ : ∀ t, IsConnection (Z t))
    (hcont : ∀ a, Continuous fun p : ℝ × M => Z p.1 a p.2) (hα : IsConnection α)
    (hβ : IsConnection β) (hm : ∀ ε > 0, ∀ᶠ t in atBot, ∀ a x, ‖Z t a x - α a x‖ ≤ ε)
    (hp : ∀ ε > 0, ∀ᶠ t in atTop, ∀ a x, ‖Z t a x - β a x‖ ≤ ε)
    (hirr : ∀ t, IsIrreducible e (Z t)) (hαi : IsIrreducible e α) (hβi : IsIrreducible e β) :
    ∃ κ > 0, ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ t) ψ‖ := by
  have hloc : ∀ {c : Form M} (hc : IsConnection c), IsIrreducible e c →
      ∃ ρ > 0, ∃ κ > 0, ∀ t, (∀ a x, ‖Z t a x - c a x‖ ≤ ρ) →
        ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ t) ψ‖ := fun {c} hc hci => by
    obtain ⟨κ, hκ, hk⟩ := exists_mul_norm_le_gaugeEnd hc hci
    exact ⟨κ / (4 * ‖hessianBracket‖ + 1), by positivity, κ / 2, half_pos hκ, fun t ht ψ =>
      half_mul_norm_le_gaugeEnd hc (hZ t) hκ ht ψ (hk ψ)⟩
  obtain ⟨ρ₁, hρ₁, κ₁, hκ₁, h₁⟩ := hloc hα hαi
  obtain ⟨ρ₂, hρ₂, κ₂, hκ₂, h₂⟩ := hloc hβ hβi
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.1 (hm ρ₁ hρ₁)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (hp ρ₂ hρ₂)
  have hmid : ∃ κ > 0, ∀ t ∈ Icc R₁ R₂,
      ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ t) ψ‖ := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ κ > 0, ∀ t ∈ s,
      ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ t) ψ‖) ⟨1, one_pos, fun t ht => ht.elim⟩
      (fun s t hst ⟨κ, hκ, h⟩ => ⟨κ, hκ, fun r hr => h r (hst hr)⟩)
      (fun s t ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩ => ⟨min κ κ', lt_min hκ hκ', fun r hr ψ => ?_⟩)
      fun t _ => ?_
    · exact hr.elim (fun hr => (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (norm_nonneg _)).trans (h r hr ψ)) fun hr => (mul_le_mul_of_nonneg_right
          (min_le_right _ _) (norm_nonneg _)).trans (h' r hr ψ)
    obtain ⟨ρ, hρ, κ, hκ, h⟩ := hloc (hZ t) (hirr t)
    have hnear : ∀ᶠ r in 𝓝 t, ∀ a x, ‖Z r a x - Z t a x‖ ≤ ρ :=
      eventually_all.2 fun a => (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun r x => ‖Z r a x - Z t a x‖ ≤ ρ) fun x _ =>
          (((hcont a).sub ((hcont a).comp (continuous_const.prodMk continuous_snd))).norm.tendsto'
            (t, x) 0 (by simp)).eventually (eventually_le_nhds hρ)).mono fun r hr x =>
              hr x (mem_univ x)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hnear, κ, hκ, fun r hr => h r hr⟩
  obtain ⟨κ, hκ, hk⟩ := hmid
  refine ⟨min κ (min κ₁ κ₂), lt_min hκ (lt_min hκ₁ hκ₂), fun t ψ => ?_⟩
  rcases le_or_gt t R₁ with ht | ht
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (norm_nonneg _)).trans (h₁ t (hR₁ t ht) ψ)
  rcases le_or_gt R₂ t with ht' | ht'
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (norm_nonneg _)).trans (h₂ t (hR₂ t ht') ψ)
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
    (hk t ⟨ht.le, ht'.le⟩ ψ)

variable {P : PerturbationFamily e} {π : P.Element}

/-- **Along a trajectory through irreducible connections** with irreducible ends the gauge action
is bounded below uniformly. -/
theorem exists_mul_norm_le_gaugeEnd_flowLine (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (hirr : ∀ t, IsIrreducible e (Z t)) (hαi : IsIrreducible e α)
    (hβi : IsIrreducible e β) :
    ∃ κ > 0, ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖ :=
  exists_mul_norm_le_gaugeEnd_path hZ.1 (fun a => (hZ.2.1 a).continuous) hα hβ
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hZ.2.2.2.1 hε)
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hZ.2.2.2.2 hε) hirr hαi hβi

end FarTopology.InstantonClosed

end

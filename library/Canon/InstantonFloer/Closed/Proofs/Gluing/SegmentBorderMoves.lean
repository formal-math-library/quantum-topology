/-
Glued borders of moving data stay framings under small moves of the parameter and the vectors.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingPathLift
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedBorderMoves
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairFixedFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSplicedTheory

/-!
# Small moves along a segment of data

Along one path of frames let two perturbations move with a parameter, uniformly in the time.  The
terms of the operators along two paths with ends are then as near as the parameters and the paths
are in the order.  So where borders over the operators along paths near two pieces have pieces for
gluing with one bound, the borders with vectors moved a little on a window frame the operators at
nearby parameters along all such paths, with the same orientation, however long the neck.

## Main results

* `FarTopology.InstantonClosed.IsNearPieces.eventually_norm_sub_le`: two families near pieces.
* `FarTopology.InstantonClosed.eventually_relSign_moved_parameter`: the moved borders.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border relSign)
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **Two families near the same pieces are near each other** in every order at all times. -/
theorem IsNearPieces.eventually_norm_sub_le {X : Type*} {l : Filter X} {a b : X → ℝ}
    {A B : ℝ → Form M} {p p' : X → ℝ → Form M} (h : IsNearPieces e l a b A B p)
    (h' : IsNearPieces e l a b A B p') (hA : ∀ t, IsConnection (A t))
    (hB : ∀ t, IsConnection (B t)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, ∀ t (hp : IsConnection (p x t)) (hp' : IsConnection (p' x t)),
      ‖(trivialScale e).embed n (formField e (p x t) hp) -
        (trivialScale e).embed n (formField e (p' x t) hp')‖ ≤ ε := by
  filter_upwards [h n 0 _ (half_pos hε), h' n 0 _ (half_pos hε)] with x hx hx' t hp hp'
  refine (le_total t ((a x + b x) / 2)).elim (fun ht => ?_) fun ht => ?_
  · have h₁ := hx.1 t (by simpa using ht) hp (hA _)
    have h₂ := hx'.1 t (by simpa using ht) hp' (hA _)
    rw [norm_sub_rev] at h₂
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
  · have h₁ := hx.2 t (by simpa using ht) hp (hB _)
    have h₂ := hx'.2 t (by simpa using ht) hp' (hB _)
    rw [norm_sub_rev] at h₂
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)

/-- **Families near pieces with ends are bounded** in every order. -/
theorem IsNearPieces.exists_bound {X : Type*} {l : Filter X} {a b : X → ℝ} {α η γ : Form M}
    {A B : ℝ → Form M} {p : X → ℝ → Form M} (h : IsNearPieces e l a b A B p)
    (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B) (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ) (n : ℕ) :
    ∃ C, ∀ᶠ x in l, ∀ t (hp : IsConnection (p x t)),
      ‖(trivialScale e).embed n (formField e (p x t) hp)‖ ≤ C := by
  obtain ⟨CA, -, -, -, -, hbA⟩ := exists_bound_connectionEmbed isConnection_trivial hA hα hη n
  obtain ⟨CB, -, -, -, -, hbB⟩ := exists_bound_connectionEmbed isConnection_trivial hB hη hγ n
  simp only [connectionEmbed_trivial] at hbA hbB
  refine ⟨1 + max CA CB, ?_⟩
  filter_upwards [h n 0 1 one_pos] with x hx t hp
  refine (le_total t ((a x + b x) / 2)).elim (fun ht => ?_) fun ht => ?_
  · exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (hx.1 t (by simpa using ht) hp (hA.1 _)) ((hbA _).trans (le_max_left _ _)))
  · exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (hx.2 t (by simpa using ht) hp (hB.1 _)) ((hbB _).trans (le_max_right _ _)))

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {F : ℝ → OrientedFrame o} {G : ℝ → ℝ → Form M → Form M}
  {η : ℝ → ℝ → P.Element} {η' : ℝ → ℝ → P'.Element} {a : ℝ}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ r j, IsBddSmooth j (η r))
  (hη' : ∀ r j, IsBddSmooth j (η' r)) (hπ : ∀ r t, a < |t| → η r t = π)
  (hπ' : ∀ r t, a < |t| → η' r t = 0)
  (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (η r t) B + matForm (cofactorField e' e)
    (P'.gradient (η' r t) (matForm (e.transition e') B)))
  (hηc : ∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖η s t - η s₀ t‖ ≤ ε)
  (hη'c : ∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖η' s t - η' s₀ t‖ ≤ ε)
  {α γ : Form M} (hα : IsConnection α) (hγ : IsConnection γ)
  (hiα : Function.Injective (hessianEnd P π hα)) (hiγ : Function.Injective (hessianEnd P π hγ))

include hF ha hFe hη hη' hπ hπ' hG hηc hη'c hα hγ hiα hiγ

-- the terms on the completion unfold slowly
set_option maxHeartbeats 400000 in
/-- **Moved borders at nearby parameters.**  Let pieces of borders over the operators at `r₀`
along paths `S x` near two pieces have one bound in small weights.  Then along all families `p`
near the pieces with the ends, at parameters `s x` tending to `r₀`, the borders with vectors moved
on a window by amounts tending to zero frame, with the orientation of the borders. -/
theorem eventually_relSign_moved_parameter {U Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X : Type*} {l : Filter X}
    {a' b' : X → ℝ} {η₁ : Form M} {A B : ℝ → Form M} (hA : IsEndPath e α η₁ A)
    (hB : IsEndPath e η₁ γ B) (hη₁ : IsConnection η₁) {r₀ : ℝ} {S : X → ℝ → Form M}
    (hSe : ∀ᶠ x in l, ∀ t, IsConnection (S x t)) (hSn : IsNearPieces e l a' b' A B S)
    {β : X → Border (PairPath M) (PairPath M)} (hm : ∀ x, (β x).m ≤ 2)
    (hpieces : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ c, ∀ᶠ x in l,
      ∃ (R : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
        (q : GluingPiece e 3 d F R (β x) U Y),
        IsReadOperator e F 3 d
          (pathOperator (fun t => pathOperatorAt e F (G r₀) t (S x t)) fun _ => 0) R ∧
        ‖q.sol‖ ≤ c ∧ ∀ z, ‖z‖ ≤ ‖q.unknowns z‖)
    {p : X → ℝ → Form M} (hpe : ∀ᶠ x in l, IsEndPath e α γ (p x))
    (hpn : IsNearPieces e l a' b' A B p) {s : X → ℝ} (hs : Tendsto s l (𝓝 r₀))
    {ψ : ∀ x, Fin (β x).m → PairPath M} (hψ : ∀ᶠ x in l, ∀ j, ψ x j ∈ orientationSubmodule e)
    {ρ : ℝ} (h0 : ∀ᶠ x in l, ∀ j t, ρ < |t| → ψ x j t = (β x).ψ j t)
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ x in l, ∀ j (u : smoothPaths M),
      (u : PairPath M) = ψ x j - (β x).ψ j →
        ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ ε) :
    ∀ᶠ x in l,
      Border.IsFraming (⟨(β x).m, (β x).n, ψ x, (β x).Q, (β x).M⟩ :
          Border (PairPath M) (PairPath M))
          (pathOperator (fun t => pathOperatorAt e F (G (s x)) t (p x t)) fun _ => 0)
          (orientationSubmodule e) (orientationSubmodule e) (evalForms M) ∧
        relSign (pathOperator (fun t => pathOperatorAt e F (G (s x)) t (p x t)) fun _ => 0)
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (⟨(β x).m, (β x).n, ψ x, (β x).Q, (β x).M⟩ : Border (PairPath M) (PairPath M))
          (β x) = 1 := by
  have hFl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (le_abs.2 (Or.inr (le_neg.1 ht))), hFe (-a) (by rw [abs_neg]; exact le_abs_self a)]
  have hFr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_of_rest P π hα hγ hiα hiγ
  have hsmallWeight : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioc 0 g := Ioc_mem_nhdsGT hg
  obtain ⟨d, hd, c, hc⟩ := (hsmallWeight.and hpieces).exists
  obtain ⟨Γ, Φ, hΓ, -, hlip⟩ :=
    exists_movingPathTermLift P P' hF hFl hFr (n := 3) (by norm_num)
  obtain ⟨C, hC⟩ := hSn.exists_bound hA hB hα hη₁ hγ 3
  obtain ⟨P₀, hP₀⟩ := (hη r₀ 0).exists_bound
  obtain ⟨P₁, hP₁⟩ := (hη' r₀ 0).exists_bound
  obtain ⟨L, hL, hLb⟩ := hlip (max (max P₀ P₁) C + 1)
  set K := L * 2 + 2 * Real.exp (|d| * ρ)
  obtain ⟨ε, hε, hε1, hεK⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ (|c| + 1) * (K * ε) ≤ 1 / 2 := by
    have hK : 0 ≤ K := add_nonneg (by positivity) (by positivity)
    refine ⟨min 1 (1 / (2 * (|c| + 1) * (K + 1))), lt_min one_pos (by positivity),
      min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hK)
      (by positivity)).trans ?_
    rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg c]
  filter_upwards [hc, hC, hSe, hpe, hψ, h0, hsmall ε hε,
    hpn.eventually_norm_sub_le hSn hA.1 hB.1 3 hε, hs.eventually (hηc r₀ ε hε),
    hs.eventually (hη'c r₀ ε hε)] with x ⟨R, q, hR, hqc, hqu⟩ hCx hSx hpx hψx h0x hsx hnx h1x h2x
  obtain ⟨B₁, C₁, κ, hκ, hB₁, -⟩ := exists_movingPath_of_ends P P' F hF (η (s x)) (η' (s x)) ha
    hFe (hη _) (hη' _) (hπ _) (hπ' _) hα hγ hpx.1 hpx.2.1 hpx.2.2.1 hpx.2.2.2
  have hop : ∀ r (C' : ℝ → Form M) (hC' : ∀ t, IsConnection (C' t)), IsMovingOperator e F
      (fun t => movingPathTerm P P' F hF (η r) (η' r) t (hC' t))
      (pathOperator (fun t => pathOperatorAt e F (G r) t (C' t)) fun _ => 0) := fun r C' hC' => by
    rw [pathOperator_pathOperatorAt_zero]
    exact isMovingOperator_pathLinearization P P' F hF (η r) (η' r) (hG r) hC'
  obtain ⟨Xs, Zm, Zp, hXs⟩ := hmod d hd 3 (by norm_num) (p x) hpx (F := F) (le_max_right a 1) hF
    (fun t ht => hFe t ((le_max_left a 1).trans ht))
    (fun t ht v hv => pathOperatorAt_eq_hessian_of_rest hFe (hπ (s x)) (hπ' (s x)) (hG (s x))
      ((le_max_left a 1).trans_lt ht) (hpx.1 t) hv) (hop _ _ hpx.1) hB₁
  have hval : ∀ r (C' : ℝ → Form M) (hC' : ∀ t, IsConnection (C' t)) {Z},
      IsReadOperator e F 3 d
        (pathOperator (fun t => pathOperatorAt e F (G r) t (C' t)) fun _ => 0) Z →
      ∀ t, Z t = Γ t (η r t, η' r t) ((trivialScale e).embed 3 (formField e (C' t) (hC' t))) -
        d • ContinuousLinearMap.id ℝ (Completion (PairFields e)) := fun r C' hC' Z hZ t =>
    SolvableOperator.ext_embed (hT := trivialScale e) (m := 3) fun u => by
      rw [IsReadOperator.apply_embed (σ := 0) (hop r C' hC') hZ t u, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, hΓ]
      simp [deformedMovingTerm]
  have hX : ‖Xs 0 - R‖ ≤ L * (2 * ε) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hval _ _ hpx.1 hXs.linearised t,
      hval _ _ hSx hR t, sub_sub_sub_cancel_right]
    have hq : ‖(η r₀ t, η' r₀ t)‖ ≤ max (max P₀ P₁) C := (norm_prod_le_iff.2
      ⟨(hP₀ t).trans (le_max_left _ _), (hP₁ t).trans (le_max_right _ _)⟩).trans (le_max_left _ _)
    have hd' : ‖(η (s x) t, η' (s x) t) - (η r₀ t, η' r₀ t)‖ ≤ ε :=
      norm_prod_le_iff.2 ⟨h1x t, h2x t⟩
    refine (hLb t _ _ _ _ ((norm_le_norm_sub_add _ (η r₀ t, η' r₀ t)).trans (by linarith))
      (hq.trans (by linarith)) ((norm_le_norm_sub_add _
        ((trivialScale e).embed 3 (formField e (S x t) (hSx t)))).trans ?_)
      ((hCx t (hSx t)).trans (by linarith [le_max_right (max P₀ P₁) C]))).1.trans ?_
    · exact (add_le_add (hnx t (hpx.1 t) (hSx t)) (hCx t (hSx t))).trans
        (by linarith [le_max_right (max P₀ P₁) C])
    · exact mul_le_mul_of_nonneg_left
        ((add_le_add hd' (hnx t (hpx.1 t) (hSx t))).trans_eq (two_mul ε).symm) hL
  have hlin : IsLinearMap ℝ fun u : orientationSubmodule e =>
      pathOperator (fun t => pathOperatorAt e F (G (s x)) t (p x t)) (fun _ => 0) u :=
    (hop (s x) _ hpx.1).isLinearMap orientationSubmodule_le_smoothPaths
  refine q.relSign_moved (a := max a 1) hXs.rest hqu (le_refl _) hlin hXs.linearised hψx hε.le h0x
    hsx ?_
  refine le_trans ?_ hεK
  have hm2 : ((β x).m : ℝ) ≤ 2 := by exact_mod_cast hm x
  refine mul_le_mul ((hqc.trans (le_abs_self c)).trans (by linarith)) ?_ (by positivity)
    (by positivity)
  calc ‖Xs 0 - R‖ + (β x).m * (Real.exp (|d| * ρ) * ε)
      ≤ L * (2 * ε) + 2 * (Real.exp (|d| * ρ) * ε) :=
        add_le_add hX (mul_le_mul_of_nonneg_right hm2 (by positivity))
    _ = K * ε := by ring

end FarTopology.InstantonClosed

end

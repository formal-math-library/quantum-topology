/-
The adjoint equation along rigid solutions at nearby parameters.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingTestAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidKernel
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidUnique
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermNear
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed
import Canon.InstantonFloer.Closed.Proofs.Grading.TwoGradientValue

/-!
# The adjoint equation at nearby parameters

Along a rigid solution of good data every bounded right hand side of the moving equation has one
bounded solution.  In a family of paths of frames at rest outside an interval, with one path of
coefficients, this persists with one bound along the connections near it at nearby parameters.  So
along the rigid solutions near it the adjoint equation has, with one constant, solutions of
bounded integral.

* `FarTopology.InstantonClosed.exists_radius_solutionOperators_rigid`: solvability with one bound.
* `FarTopology.InstantonClosed.exists_radius_hasTestAdjoint_rigid`: the adjoint solutions.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {R : ℝ} {F : ℝ → ℝ → OrientedFrame o}

variable {δ : ℝ} {f : Form M → ℝ} {ρ : ℝ → P.Element} (hR : 0 ≤ R) (hδ : IsShift P π δ)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π)
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0) {d : OrientationData P π}
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
  (hFe : ∀ s t, R ≤ |t| → F s t = e) {s₀ : ℝ}
  (hgood : IsGoodPath P π f (F s₀) fun t => P.gradient (π + ρ t))
  {a b : IrreducibleCriticalClass P π} {u₀ : ℝ → Form M}
  (hu₀ : u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (π + ρ t)) d a b)

include hR hδ hM hπ hadd hρ hρ0 hF hFe hgood hu₀

/-- **Unique solvability near a rigid solution of good data**, with one bound, along the
connections near it at nearby parameters. -/
theorem exists_radius_solutionOperators_rigid :
    ∃ c₀ r, 0 < r ∧ ∀ᶠ s in 𝓝 s₀,
      ∀ (A : ℝ → Form M) (hA : ∀ t, IsConnection (A t)), (∀ t i x, ‖A t i x - u₀ t i x‖ ≤ r) →
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P (F s)
          (isSmoothFamily_transition_family F hF s) (fun t => π + ρ t)
          (fun _ => (0 : P.Element)) t (hA t)) B →
        ∃ G : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
          ‖G‖ ≤ c₀ ∧ ∀ f v : ℝ →ᵇ Completion (PairFields e),
            IsWeakPath toCompletion (Cylinder.movingHessian e (F s)) B f v ↔ v = G f := by
  obtain ⟨g, hg, hsol, -⟩ := id hu₀
  obtain ⟨B₀, hB₀, h₀⟩ := exists_movingPath_existsUnique hR hδ hM hπ hadd hρ hρ0
    (isSmoothFamily_transition_family F hF s₀) (hFe s₀) hgood hu₀ hsol.1
  have hla : R ≤ |(-R)| := by rw [abs_neg]; exact le_abs_self R
  obtain ⟨c₀, -, hev⟩ := exists_solutionOperators_frameFamily F hF (R := R)
    (fun s t ht => by rw [hFe s t (ht.trans (le_abs_self t)), hFe s₀ R (le_abs_self R)])
    (fun s t ht => by rw [hFe s t (le_abs.2 (Or.inr (by linarith))), hFe s₀ (-R) hla])
    (l := 𝓝 (s₀, B₀)) (r := Prod.fst) (B := Prod.snd) (continuous_fst.tendsto (s₀, B₀)) h₀
    (continuous_snd.tendsto (s₀, B₀))
  rw [nhds_prod_eq] at hev
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hq
  obtain ⟨N, hN⟩ := (isBddSmooth_add_of_support π hρ hρ0 0).exists_bound
  obtain ⟨Ab, -, hAb⟩ := exists_bound_isEndPath
    (⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩ : IsEndPath e _ _ u₀)
    (mem_criticalSet_rep d a).1 (isConnection_gaugeTransform e hg (mem_criticalSet_rep d b).1)
  obtain ⟨r, hr, hterm⟩ := eventually_norm_movingPath_sub_le P P F hF
    (fun s t ht => by rw [hFe s (-R) hla, hFe s t (le_abs.2 (Or.inr (by linarith)))])
    (fun s t ht => by rw [hFe s R (le_abs_self R), hFe s t (le_abs.2 (Or.inl ht))])
    (N := N) (fun t => by simpa using hN t) hsol.1 (fun t i x => (hAb t i x).1) hB₀ (half_pos hε)
  refine ⟨c₀, r, hr, ?_⟩
  filter_upwards [hp, hterm] with s hs hst A hA hd B hB
  refine hpq hs (hball ?_)
  rw [dist_eq_norm]
  exact (hst A hA hd B hB).trans_lt (half_lt_self hε)

/-- **The adjoint solutions along rigid solutions near one of good data**, with one constant at
all nearby parameters. -/
theorem exists_radius_hasTestAdjoint_rigid
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c) :
    ∃ c, 0 ≤ c ∧ ∃ r > 0, ∀ᶠ s in 𝓝 s₀,
      ∀ u ∈ rigidSolutions (F s) (fun t => P.gradient (π + ρ t)) d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) → ∀ (hu : ∀ t, IsConnection (u t)) (K₂ : ℝ)
          (hDu : IsSliceData e (F s) (fun t => P.gradient (π + ρ t)) K₂),
          HasTestAdjoint hDu hu 0 c := by
  obtain ⟨c₀, r, hr, hsolve⟩ :=
    exists_radius_solutionOperators_rigid hR hδ hM hπ hadd hρ hρ0 hF hFe hgood hu₀
  obtain ⟨D, hD, hDb⟩ := exists_isFramePathBounded_family (e₀ := e) (e₁ := e) hF
    (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)) (c := -R) (d := R)
    (fun q _ t ht => hFe q t (by linarith [neg_le_abs t]))
    fun q _ t ht => hFe q t (by linarith [le_abs_self t])
  refine ⟨√(6 * D ^ 3) * |c₀| / √((6 * D ^ 3 + 1)⁻¹), by positivity, r, hr, ?_⟩
  filter_upwards [hsolve, Icc_mem_nhds (sub_one_lt s₀) (lt_add_one s₀)] with s hs hJ u hu hn hu'
    K₂ hDu
  obtain ⟨g, hg, hsol, -⟩ := id hu
  have ha := mem_criticalSet_rep d a
  have hb := gaugeTransform_mem_criticalSet P π hg (mem_criticalSet_rep d b)
  have hFs := isSmoothFamily_transition_family F hF s
  have hη := isBddSmooth_add_of_support π hρ hρ0
  have hη' := fun j => isBddSmooth_const (0 : P.Element) j
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ := exists_movingPath P P (F s) hFs (fun t => π + ρ t)
    (fun _ => 0) hR (hFe s) hη hη' (π := π) (fun t ht => by simp [hρ0 t ht.le])
    (fun _ _ => rfl) ha.1 hb.1 hsol
  obtain ⟨K', D', hK', hadjD⟩ := exists_movingPath_adjoint P P (F s) hFs (fun t => π + ρ t)
    (fun _ => 0) (hFe s) hsol.1 hB
  obtain ⟨S, hS, hSG⟩ := hs u hsol.1 hn B hB
  have hla : R ≤ |(-R)| := by rw [abs_neg]; exact le_abs_self R
  have hgap : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π → IsIrreducible e c →
      ∀ t, R ≤ |t| → ∃ μ, IsEndGap toCompletion (Cylinder.movingHessian e (F s) t)
        (endTerm P π hc) μ := fun {c} hc h hi t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hc
      (injective_hessianEnd_of_isNondegenerate hc hi (hnd _ h hi))
      (endTerm_coe (P := P) (π := π) hc)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe s t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap ha.1 ha (isIrreducible_rep d a) (-R) hla
  obtain ⟨μp, hgp⟩ := hgap hb.1 hb
    (isIrreducible_gaugeTransform (isIrreducible_rep d b) hg) R (le_abs_self R)
  exact hasTestAdjoint_of_solvable hDu (isMovingOperator_pathLinearization P P (F s) hFs
      (fun t => π + ρ t) (fun _ => 0) (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) hu')
    hM hR (fun t ht => by rw [hFe s (-R) hla, hFe s t (le_abs.2 (Or.inr (by linarith)))])
    (fun t ht => by rw [hFe s R (le_abs_self R), hFe s t (le_abs.2 (Or.inl ht))])
    hB hK' hadjD hκ hp hm (adjoint_endTerm hb.1) (adjoint_endTerm ha.1) hgp hgm
    (fun v hv => by simpa using (hSG 0 v).1 hv)
    (fun f => ⟨S f, (hSG f _).2 rfl, (S.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hS.trans (le_abs_self c₀)) (norm_nonneg f))⟩)
    (abs_nonneg c₀) (by positivity) (density_mem_Icc_of_isFramePathBounded (hDb s hJ) hDu)

end FarTopology.InstantonClosed

end

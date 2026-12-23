/-
Solutions of index zero between two classes are isolated.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IsolatedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ClosedIndexOne

/-!
# Solutions of index zero are isolated

Where the potentials of the flows bound the values of solutions below, a uniform limit of
solutions of index zero between two classes has value zero, so has no kernel and is irreducible
with its ends.  Its gauge action is then bounded below, so given the adjoint solutions along it the
solutions of index zero converging to it with uniform decay are eventually equal to it.

* `FarTopology.InstantonClosed.eventually_eq_of_indexZero`: the isolation.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- Along a solution between irreducible connections the gauge action is bounded below. -/
theorem exists_mul_norm_le_frameGauge_solution {H : Homotopy P π P' π'} {α β : Form M}
    {L : ℝ → Form M} (hL : H.IsFlowLine α β L) (hα : IsConnection α) (hβ : IsConnection β)
    (hαi : IsIrreducible e α) (hβi : IsIrreducible e' β) :
    ∃ κ > 0, ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (H.frame t) (hL.1 t) ψ‖ := by
  obtain ⟨D, hD, hDb⟩ := exists_isFramePathBounded_homotopy H
  obtain ⟨κ, hκ, r, hr, h⟩ := exists_mul_norm_le_frameGauge_path (F := H.frame) H.smooth_frame hD
    (fun t x a k => (hDb.entries t x a k).2.1)
    ((eventually_le_atBot 0).mono H.frame_left) ((eventually_ge_atTop 1).mono H.frame_right)
    ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩ hα hβ
    (isIrreducible_solution_of_start H hL hα hβ hαi) hαi hβi
  exact ⟨κ, hκ, fun t => h t (L t) (hL.1 t) fun a x => by simpa using hr.le⟩

variable (H : Homotopy P π P' π') (d : OrientationData P π) (d' : OrientationData P' π')
  {f f' : Form M → ℝ}

omit [ConnectedSpace M] in
/-- A uniform limit of solutions of value at most zero has value at most zero. -/
theorem value_nonpos_of_tendstoUniformly
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    {a : IrreducibleCriticalClass P π} {b : IrreducibleCriticalClass P' π'}
    (hindex : ∀ p ∈ H.indexZeroSolutions d d' a b,
      f (d.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
      8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) ≤ 0)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {L : ℝ → Form M}
    (hL : H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep b)) L) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b)
    (huni : ∀ i, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 i p.2) (fun p => L p.1 i p.2)
      atTop) :
    f (d.rep a) - f' (gaugeTransform e' g (d'.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep b))) ≤ 0 := by
  choose p hp hpA using hA
  obtain ⟨r, hr, heq⟩ := exists_radius_perturbedChernSimons_eq P' π'
  have hb := rep_mem_criticalSet d' b
  have hends : ∀ i, TendstoUniformly (fun n => gaugeTransform e' (p n).2 (d'.rep b) i)
      (gaugeTransform e' g (d'.rep b) i) atTop :=
    tendstoUniformly_end (e := e) (S := Ici 0) (s := fun m : ℕ => (m : ℝ))
      (fun m => mem_Ici.2 m.cast_nonneg) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      (fun n => (hp n).2.1.2.2.2.2) hL.2.2.2.2 fun ε hε => by
        filter_upwards [eventually_all.2 fun i =>
          Metric.tendstoUniformly_iff.1 (huni i) ε hε] with n hn m i x
        rw [dist_comm, hpA n]
        exact hn i ((m : ℝ), x)
  obtain ⟨n, hn⟩ :=
    (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hends i) r hr).exists
  have h := hindex _ (hp n)
  rw [hinv' _ (hp n).1 _ hb.1, heq _ hb _ (hp n).1 _ hg fun i x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hn i x).le] at h
  rwa [hinv' g hg _ hb.1]

/-- **Solutions of index zero are isolated**, given the adjoint solutions along solutions without
kernel. -/
theorem eventually_eq_of_indexZero
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hkernel : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 0 →
          ∀ v ∈ sections e, H.linearizedOperator w v = 0 → v = 0)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (hD : IsSliceData e H.frame H.baseGradient K₂)
    (hadj : ∀ {α β : Form M} {L : ℝ → Form M}, α ∈ criticalSet P π → IsIrreducible e α →
      β ∈ criticalSet P' π' → IsIrreducible e' β → ∀ hL : H.IsFlowLine α β L,
      (∀ v ∈ sections e, H.linearizedOperator L v = 0 → v = 0) →
      ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hL.1 0 c)
    (a : IrreducibleCriticalClass P π) (b : IrreducibleCriticalClass P' π')
    (hindex : ∀ p ∈ H.indexZeroSolutions d d' a b,
      f (d.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
      8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) ≤ 0)
    (g : M → ℍ[ℝ]) (hg : g ∈ gaugeGroup M) (L : ℝ → Form M)
    (hL : H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep b)) L) (A : ℕ → ℝ → Form M)
    (hA : ∀ n, A n ∈ Prod.fst '' H.indexZeroSolutions d d' a b)
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|))
    (huni : ∀ j w i, TendstoUniformly
      (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
      (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) :
    ∀ᶠ n in atTop, A n = L := by
  have ha := rep_mem_criticalSet d a
  have hb := gaugeTransform_mem_criticalSet P' π' hg (rep_mem_criticalSet d' b)
  have hbi := isIrreducible_gaugeTransform (isIrreducible_rep d' b) hg
  obtain ⟨κ, hκ, hκd⟩ :=
    exists_mul_norm_le_frameGauge_solution hL ha.1 hb.1 (isIrreducible_rep d a) hbi
  have hzero := le_antisymm (value_nonpos_of_tendstoUniformly H d d' hinv' hindex hg hL hA
    fun i => by simpa [OrientedFrame.iteratedDeriv] using huni 0 [] i) (hnonneg _ ha _ hb L hL)
  exact eventually_eq_of_mem_indexZeroSolutions hD hK₂ d d' hL hκ hκd
    (hadj ha (isIrreducible_rep d a) hb hbi hL
      (hkernel _ ha (isIrreducible_rep d a) _ hb hbi L hL hzero)) hA hdec huni

end FarTopology.InstantonClosed

end

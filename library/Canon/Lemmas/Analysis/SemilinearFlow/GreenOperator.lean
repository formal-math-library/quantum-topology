/-
Green operators of semilinear equations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.EndGap
import Canon.Lemmas.Analysis.SemilinearFlow.Weak
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EquationOperator

/-!
# Green operators of semilinear equations

With a suitable constant added, a diagonal operator `D` whose eigenvalues leave every bounded set
has a Green operator `G` on bounded paths.  So the bounded solutions of an equation
`v' + D v + B v = f` are the paths `G g`, where `g` solves one equation of the form
`g + K g = f` with a bounded operator `K`.  The operator is Fredholm if the term `B` has limits
for which there are no imaginary eigenvalues.

## Main results

* `SemilinearFlow.exists_green`: the Green operator and the Fredholm property.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- A multiple of the solution moves between the operator and the right hand side. -/
theorem isSolution_add_const {m : ℝ} {f v : ℝ → H} :
    IsSolution b (fun k => lam k + m) f v ↔ IsSolution b lam (fun t => f t - m • v t) v :=
  forall₂_congr fun k t => by
    rw [inner_sub_right, real_inner_smul_right, add_mul, sub_sub, add_comm (lam k * _)]

/-- Diagonal operators are symmetric on the finite combinations of the basis. -/
theorem inner_linearCombination (φ ψ : ι →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ (fun k => lam k • b k) φ, Finsupp.linearCombination ℝ b ψ⟫ =
      ⟪Finsupp.linearCombination ℝ b φ, Finsupp.linearCombination ℝ (fun k => lam k • b k) ψ⟫ := by
  have h (φ : ι →₀ ℝ) : IsDiagonal b lam (Finsupp.linearCombination ℝ b φ)
      (Finsupp.linearCombination ℝ (fun k => lam k • b k) φ) := fun k => by
    classical
    have h := orthonormal_iff_ite.1 b.orthonormal
    simp [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, inner_smul_right, h, mul_comm]
  exact (h φ).inner_eq (h ψ)

/-- **A Green operator** of the diagonal operator with a constant added. -/
theorem exists_green [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) :
    ∃ (m : ℝ) (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      (∀ f v : ℝ →ᵇ H, IsSolution b lam (fun t => f t - m • v t) v ↔ G f = v) ∧
      ∀ (B : ℝ →ᵇ (H →L[ℝ] H)) (B₀ B₁ : H →L[ℝ] H), Tendsto B atBot (𝓝 B₀) →
        Tendsto B atTop (𝓝 B₁) → (∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) →
        (∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) →
        (ContinuousLinearMap.id ℝ (ℝ →ᵇ H) - m • G + mulOp B ∘L G).IsFredholm := by
  obtain ⟨m, hm, hgap⟩ := exists_gap_beside_zero hfin
  set i : (ι →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ b
  set A : (ι →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ fun k => lam k • b k
  set A' : (ι →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ fun k => (lam k + m) • b k
  have hA' {B : ℝ → H →L[ℝ] H} {f v : ℝ → H} :
      IsWeak i A' (fun t => B t - m • ContinuousLinearMap.id ℝ H) f v ↔ IsWeak i A B f v := by
    rw [isWeak_iff_isSolution, isWeak_iff_isSolution, isSolution_add_const]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_sub, sub_add_cancel]
  obtain ⟨G, hG⟩ : ∃ G, IsEndOperator i A' 0 G := by
    refine exists_isEndOperator_diagonal (b := b) (lam := fun k => lam k + m)
      (e := fun k => Finsupp.single k 1) (fun k => by simp [i]) (fun k => by simp [A'])
      inner_linearCombination (fun k h => ?_) fun N => ?_
    · have h1 := (hgap k).2
      rw [h, abs_zero] at h1
      exact hm.not_ge h1
    · obtain ⟨F, hF⟩ := hfin (N + |m|)
      refine ⟨F, fun k hk => ?_⟩
      have h1 := abs_sub (lam k + m) m
      rw [add_sub_cancel_right] at h1
      linarith [hF k hk]
  have hend {B₀ : H →L[ℝ] H} (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) :
      ∃ G', IsEndOperator i A' (B₀ - m • ContinuousLinearMap.id ℝ H) G' := by
    obtain ⟨μ, hμ⟩ := exists_isEndGap hfin hB₀
    obtain ⟨G', hG'⟩ := hμ.exists_end 0 (by rw [abs_zero]; exact hμ.pos)
    rw [zero_smul, add_zero] at hG'
    exact ⟨G', fun f => hA'.2 (hG'.isWeak f), fun v hv => hG'.eq_zero v (hA'.1 hv), hG'.exists_low⟩
  refine ⟨m, G, fun f v => ?_, fun B B₀ B₁ h₀ h₁ hB₀ hB₁ => ?_⟩
  · rw [← isSolution_add_const]
    have h1 {f v : ℝ → H} : IsSolution b (fun k => lam k + m) f v ↔ IsWeak i A' 0 f v := by
      rw [isWeak_iff_isSolution]
      simp
    rw [h1]
    exact ⟨hG.apply_eq, fun h => h ▸ hG.isWeak f⟩
  · obtain ⟨G₀, hG₀⟩ := hend hB₀
    obtain ⟨G₁, hG₁⟩ := hend hB₁
    set C : ℝ →ᵇ (H →L[ℝ] H) := B - .const ℝ (m • ContinuousLinearMap.id ℝ H)
    have hC₀ : Tendsto C atBot (𝓝 (B₀ - m • ContinuousLinearMap.id ℝ H)) :=
      h₀.sub tendsto_const_nhds
    have hC₁ : Tendsto C atTop (𝓝 (B₁ - m • ContinuousLinearMap.id ℝ H)) :=
      h₁.sub tendsto_const_nhds
    convert isFredholm_equationMap hG C hG₁ hG₀ hC₁ hC₀ using 1
    ext f t
    show f t - m • G f t + B t (G f t) = f t + (B t (G f t) - m • G f t)
    abel

end SemilinearFlow

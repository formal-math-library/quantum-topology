/-
The bands and discs of a tuple on the surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.SpinClass.BandTwist
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceJumps

/-!
# Bands and discs of a tuple

The jumps of a function on the regions across a circle, read in the band about it
(`FloerAnalysis.SpinPairing.exists_band_jumps`), the edges of a band
(`FloerAnalysis.SpinPairing.isCompact_edges`, `FloerAnalysis.SpinPairing.notMem_edges`), and
disjoint closed chart discs about finitely many points in given neighbourhoods
(`FloerAnalysis.SpinPairing.exists_disc_radii`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerAnalysis.SpinPairing

section Discs

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {κ : Type*} [Finite κ]

/-- **Disjoint discs** about finitely many points in given neighbourhoods. -/
theorem exists_disc_radii {c : κ → S} (hc : Injective c) {W : κ → Set S}
    (hW : ∀ k, W k ∈ 𝓝 (c k)) :
    ∃ ρ : κ → ℝ, (∀ k, 0 < ρ k) ∧
      (∀ k, closedBall (chartAt ℂ (c k) (c k)) (ρ k) ⊆ (chartAt ℂ (c k)).target) ∧
      (∀ k, (chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k) ⊆ W k) ∧
      Pairwise fun k l =>
        Disjoint ((chartAt ℂ (c k)).symm '' closedBall (chartAt ℂ (c k) (c k)) (ρ k))
          ((chartAt ℂ (c l)).symm '' closedBall (chartAt ℂ (c l) (c l)) (ρ l)) := by
  obtain ⟨O, hO, hOd⟩ := (finite_range c).t2_separation
  have key : ∀ k, ∃ ρ : ℝ, 0 < ρ ∧ closedBall (chartAt ℂ (c k) (c k)) ρ ⊆
      (chartAt ℂ (c k)).target ∩ (chartAt ℂ (c k)).symm ⁻¹' (W k ∩ O (c k)) := fun k => by
    have hmem : (chartAt ℂ (c k)).target ∩ (chartAt ℂ (c k)).symm ⁻¹' (W k ∩ O (c k)) ∈
        𝓝 (chartAt ℂ (c k) (c k)) := inter_mem
      ((chartAt ℂ (c k)).open_target.mem_nhds (mem_chart_target ℂ (c k)))
      (((chartAt ℂ (c k)).continuousAt_symm (mem_chart_target ℂ (c k))).preimage_mem_nhds (by
        rw [(chartAt ℂ (c k)).left_inv (mem_chart_source ℂ (c k))]
        exact inter_mem (hW k) ((hO (c k)).2.mem_nhds (hO (c k)).1)))
    exact nhds_basis_closedBall.mem_iff.1 hmem
  choose ρ hρ hsub using key
  refine ⟨ρ, hρ, fun k => (hsub k).trans inter_subset_left,
    fun k => image_subset_iff.2 fun u hu => (hsub k hu).2.1, fun k l hkl => ?_⟩
  exact (hOd (mem_range_self k) (mem_range_self l) fun e => hkl (hc e)).mono
    (image_subset_iff.2 fun u hu => (hsub k hu).2.2) (image_subset_iff.2 fun u hu => (hsub l hu).2.2)

end Discs

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L)

/-- The two edges of a band form a compact set. -/
theorem isCompact_edges (i : Fin g) :
    IsCompact (range (fun θ => B.param i (B.ε i, θ)) ∪ range fun θ => B.param i (-B.ε i, θ)) := by
  have h : ∀ δ, |δ| ≤ B.ε i → IsCompact (range fun θ => B.param i (δ, θ)) := fun δ hδ =>
    Periodic.compact_of_continuous (fun θ => by simpa using B.param_add_int i δ θ 1)
      Real.two_pi_pos.ne'
      ((B.continuousOn_param i).comp_continuous (by fun_prop) fun θ =>
        ⟨abs_le.1 hδ, mem_univ _⟩)
  exact (h _ (abs_of_pos (B.ε_pos i)).le).union
    (h _ (by rw [abs_neg]; exact (abs_of_pos (B.ε_pos i)).le))

omit [T2Space M] in
/-- The circle misses the edges. -/
theorem notMem_edges (i : Fin g) (θ : ℝ) :
    B.param i (0, θ) ∉
      range (fun θ => B.param i (B.ε i, θ)) ∪ range fun θ => B.param i (-B.ε i, θ) := by
  have hε := B.ε_pos i
  have h : ∀ δ, δ ≠ 0 → |δ| ≤ B.ε i → ∀ θ', B.param i (δ, θ') ≠ B.param i (0, θ) :=
    fun δ hδ hle θ' e => hδ (B.eq_of_param i (p := (δ, θ')) (p' := (0, θ))
      ⟨abs_le.1 hle, mem_univ _⟩ ⟨⟨by linarith, hε.le⟩, mem_univ _⟩ e).1
  rintro (⟨θ', e⟩ | ⟨θ', e⟩)
  · exact h _ hε.ne' (abs_of_pos hε).le θ' e
  · exact h _ (neg_ne_zero.2 hε.ne') (by rw [abs_neg]; exact (abs_of_pos hε).le) θ' e

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → M}

/-- **The jumps in the bands.**  Across each circle, where it meets no circle of the other family,
a function on the regions changes in the band by the jump, up to the signs of the surface, of the
angle and of the band. -/
theorem exists_band_jumps (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a b : Fin g → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hca : ∀ i, range (fun s => ι (a i s)) = F.circle i) {P : S → ℤ}
    (hP : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, P w = P z)
    {A : Fin g → ℤ}
    (hA : ∀ i θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump P (a i) θ (A i)) :
    ∃ (Φ : Fin g → ℝ → ℝ) (ρ : Fin g → ℤ), ∀ i, (ρ i = 1 ∨ ρ i = -1) ∧ Surjective (Φ i) ∧
      (∀ θ (k : ℤ), Φ i (θ + k * (2 * π)) = Φ i θ + ρ i * k * (2 * π)) ∧
      StrictMono (fun t => (ρ i : ℝ) * Φ i t) ∧
      (∀ θ, ι (a i (Circle.exp (Φ i θ))) = B.param i (0, θ)) ∧
      ∀ θ, invFun ι (B.param i (0, θ)) ∉ ⋃ k, range (b k) →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (invFun ι (B.param i (δ, θ))) -
          P (invFun ι (B.param i (-δ, θ))) = τ * ρ i * B.o i * A i := by
  choose Φ ρ hρ hsurj hper hmono hΦ hjump using fun i => B.exists_surface_angle hι hemb hdι hrange
    hLc hLi i hτ hsign (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) (hca i)
  refine ⟨Φ, ρ, fun i => ⟨hρ i, hsurj i, hper i, hmono i, hΦ i, fun θ hθ => ?_⟩⟩
  rw [← hΦ i θ, leftInverse_invFun hemb.injective _] at hθ
  exact hjump i θ P (A i) (DomainBoundary.eventually_locallyConstant ha hb hP hθ)
    (hA i _ fun j hj => hθ (mem_iUnion.2 ⟨j, hj⟩))

end FloerAnalysis.SpinPairing

/-
Quasiconvexity in the fibre of a fibred hyperbolic 3-manifold group from cubic distortion.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.SurfaceAction
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Excursion
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# Scott–Swarup: from cubic distortion to quasiconvexity

Let the kernel of a character of a closed hyperbolic 3-manifold group `K` be a surface group,
acting on the plane.  A subgroup of the kernel in whose finite-index subgroup orbit points are
joined by chains of cubic length is quasiconvex in `K`.

## Main results

* `LowDimensionalTopology.Lerf.exists_cubic_chains_of_relIndex`
* `LowDimensionalTopology.isQuasiconvex_of_cubicDistortion`
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace LowDimensionalTopology

namespace Lerf

variable {K X : Type*} [Group K] [PseudoMetricSpace X]

/-- Cubic chains in a subgroup of finite index give cubic chains in the group above it. -/
theorem exists_cubic_chains_of_relIndex (φ : K →* (X ≃ᵢ X)) (o : X) {B₁ B : Subgroup K}
    (hle : B₁ ≤ B) (hfi : B₁.relIndex B ≠ 0) {A : ℝ}
    (h : ∀ a ∈ B₁, ∀ b ∈ B₁, ∃ (n : ℕ) (c : ℕ → K), c 0 = a ∧ c n = b ∧ (∀ i ≤ n, c i ∈ B₁) ∧
      (n : ℝ) ≤ A * (dist (φ a o) (φ b o) + 1) ^ 3 ∧
      ∀ i < n, dist (φ (c i) o) (φ (c (i + 1)) o) ≤ A) :
    ∃ A' : ℝ, ∀ a ∈ (B : Set K), ∀ b ∈ (B : Set K), ∃ (n : ℕ) (c : ℕ → K), c 0 = a ∧ c n = b ∧
      (∀ i ≤ n, c i ∈ (B : Set K)) ∧ (n : ℝ) ≤ A' * (dist (φ a o) (φ b o) + 1) ^ 3 ∧
      ∀ i < n, dist (φ (c i) o) (φ (c (i + 1)) o) ≤ A' := by
  classical
  have : (B₁.subgroupOf B).FiniteIndex := ⟨hfi⟩
  obtain ⟨C, hC⟩ := (finite_range fun x : B ⧸ B₁.subgroupOf B =>
    dist o (φ ((x.out : B) : K) o)).bddAbove
  -- every point of `B` is near one of `B₁`
  have hnear : ∀ a ∈ B, ∃ a₁ ∈ B₁, dist (φ a o) (φ a₁ o) ≤ C := by
    intro a ha
    set q : B ⧸ B₁.subgroupOf B := QuotientGroup.mk (⟨a, ha⟩⁻¹ : B)
    have hq : a * (q.out : B) ∈ B₁ := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' q).symm
      simpa [Subgroup.mem_subgroupOf] using this
    refine ⟨_, hq, ?_⟩
    rw [map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
    exact hC ⟨q, rfl⟩
  choose! r hr hrd using hnear
  have hC0 : 0 ≤ C := dist_nonneg.trans (hrd 1 B.one_mem)
  set A' := max |A| C + |A| * (2 * C + 1) ^ 3 + 2
  refine ⟨A', fun a ha b hb => ?_⟩
  obtain ⟨n, c, h0, hn, hc, hlen, hstep⟩ := h _ (hr a ha) _ (hr b hb)
  let c' : ℕ → K := fun i => if i = 0 then a else if i ≤ n + 1 then c (i - 1) else b
  refine ⟨n + 2, c', by simp [c'], by simp [c'], fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp only [c']
    split_ifs with h1 h2
    exacts [ha, hle (hc _ (by omega)), hb]
  · set d := dist (φ a o) (φ b o) with hd
    have hdd : dist (φ (r a) o) (φ (r b) o) ≤ d + 2 * C := by
      linarith [dist_triangle4 (φ (r a) o) (φ a o) (φ b o) (φ (r b) o), hrd a ha, hrd b hb,
        dist_comm (φ (r a) o) (φ a o)]
    have h1 : (n : ℝ) ≤ |A| * ((2 * C + 1) * (d + 1)) ^ 3 := by
      refine hlen.trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans ?_)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (abs_nonneg A)
      nlinarith [dist_nonneg (x := φ a o) (y := φ b o)]
    have h2 : 1 ≤ (d + 1) ^ 3 := one_le_pow₀ (by linarith [dist_nonneg (x := φ a o) (y := φ b o)])
    rw [mul_pow, ← mul_assoc] at h1
    have h3 : 0 ≤ max |A| C := (abs_nonneg A).trans (le_max_left _ _)
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    push_cast
    simp only [A', add_mul]
    linarith
  · have hA' : max |A| C ≤ A' := by
      have : 0 ≤ |A| * (2 * C + 1) ^ 3 := by positivity
      simp only [A']
      linarith
    refine le_trans ?_ hA'
    simp only [c']
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa [h0] using Or.inr (hrd a ha)
    rw [if_neg hi0.ne', if_neg (by omega : i + 1 ≠ 0), if_pos (by omega : i ≤ n + 1)]
    split_ifs with h1
    · have := hstep (i - 1) (by omega)
      rw [Nat.sub_add_cancel hi0] at this
      exact this.trans ((le_abs_self A).trans (le_max_left _ _))
    · obtain rfl : i = n + 1 := by omega
      rw [Nat.add_sub_cancel, hn, dist_comm]
      exact (hrd b hb).trans (le_max_right _ _)

end Lerf

/-- **Quasiconvexity in the fibre from cubic distortion.** -/
theorem isQuasiconvex_of_cubicDistortion
    (hmain : ∀ {K : Type} [Group K] [Group.ResiduallyFinite K]
      (φ : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace),
      (∃ D : ℝ, ∀ x, ∃ g, dist x (φ g o) ≤ D) → (∀ r : ℝ, {g | dist o (φ g o) ≤ r}.Finite) →
      (∀ g x, φ g x = x → g = 1) → ∀ (T : Finset K), Subgroup.closure (T : Set K) = ⊤ →
      ∀ (S : Subgroup K) [S.Normal] (ρ : S →* (UpperHalfPlane ≃ᵢ UpperHalfPlane)),
      (∀ s, ∃ M : SL(2, ℝ), ∀ z : UpperHalfPlane, ρ s z = M • z) →
      (∀ s, s ≠ 1 → ∃ γ ℓ, Lerf.IsAxis (ρ s) γ ℓ) →
      (∃ D : ℝ, ∀ z, ∃ s, dist z (ρ s UpperHalfPlane.I) ≤ D) →
      (∀ r : ℝ, {s | dist UpperHalfPlane.I (ρ s UpperHalfPlane.I) ≤ r}.Finite) →
      ∀ B : Subgroup S, B.FG → B.index = 0 →
        ∃ B₁ : Subgroup K, B₁ ≤ B.map S.subtype ∧ B₁.relIndex (B.map S.subtype) ≠ 0 ∧ ∃ A : ℝ,
          ∀ a ∈ B₁, ∀ b ∈ B₁, ∃ (n : ℕ) (c : ℕ → K), c 0 = a ∧ c n = b ∧ (∀ i ≤ n, c i ∈ B₁) ∧
            (n : ℝ) ≤ A * (dist (φ a o) (φ b o) + 1) ^ 3 ∧
            ∀ i < n, dist (φ (c i) o) (φ (c (i + 1)) o) ≤ A)
    {N : Type} [TopologicalSpace N] [CompactSpace N] (St : CompleteStructure N)
    {x : N} (χ : FundamentalGroup N x →* Multiplicative ℤ) {g : ℕ} (hg : 2 ≤ g)
    (e : χ.ker ≃* PresentedGroup {Canon.SurfaceWord.orientableWord g})
    (T : Set (FundamentalGroup N x)) (hT : T.Finite) (hgen : Subgroup.closure T = ⊤)
    (B : Subgroup (FundamentalGroup N x)) (hB : B.FG) (hle : B ≤ χ.ker)
    (hidx : B.relIndex χ.ker = 0) : B.IsQuasiconvex T := by
  have := St.residuallyFinite_fundamentalGroup x
  obtain ⟨ε⟩ := St.nonempty_mulEquiv_fundamentalGroup x
  set φ := St.Γ.subtype.comp ε.toMonoidHom
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := St.exists_dist_orbit_le o
  obtain ⟨ρ, -, hfin, hcob, hSL, hax⟩ := Lerf.exists_surfaceAction hg e
  obtain ⟨B₁, hB₁, hfi, A, hA⟩ := hmain φ o
    ⟨D, fun p => let ⟨u, hu⟩ := hD p; ⟨ε.symm u, by simpa [φ] using hu⟩⟩
    (fun r => ((St.finite_dist_orbit_le o r).preimage ε.injective.injOn).subset fun u hu => hu)
    (fun u p hp => ε.map_eq_one_iff.1 (Subtype.ext (St.free _ (ε u).2 p hp)))
    hT.toFinset (by rwa [hT.coe_toFinset]) χ.ker ρ (fun s => (hSL s).imp fun M hM => hM.1) hax
    hcob hfin (B.subgroupOf χ.ker)
    ((Group.fg_iff_subgroup_fg _).1 (by
      have := (Group.fg_iff_subgroup_fg B).2 hB
      exact Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
        (Subgroup.subgroupOfEquivOfLe hle).symm.surjective)) hidx
  rw [Subgroup.map_subgroupOf_eq_of_le hle] at hB₁ hfi
  obtain ⟨A', hA'⟩ := Lerf.exists_cubic_chains_of_relIndex φ o hB₁ hfi hA
  obtain ⟨R, hR⟩ := Lerf.exists_near_orbit_of_cubic_chains φ o dist_add_dist_le_max
    (by norm_num) A'
  exact St.isQuasiconvex_of_orbit ε hT hgen (K := R) fun a ha b hb f h0 h1 hf t ht =>
    hR B hA' a ha b hb f h0 h1 hf t ht

end LowDimensionalTopology

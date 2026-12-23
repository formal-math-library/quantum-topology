/-
The pieces of a split at a cusp hold no free abelian group of rank two.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Periods
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Sides
import Canon.Lemmas.GroupTheory.PushoutAlternatingLength
import Canon.Lemmas.Hyperbolic.CuspCommute

/-!
# No torus in a piece

When no strand comes from the surface, the powers of the second period are alternating products
of strands of unbounded length in the amalgam of the pieces, so none but the trivial one is
conjugate into a piece.  In the group of a complete structure of finite volume an abelian group of
rank two is, up to conjugation, of finite index in that of the cusp, so it holds a conjugate of
such a power and lies in no piece.

## Main results

* `CyclicSurgery.Split.periodHom_conj_notMem_range`
* `CyclicSurgery.Split.not_injective_hom_pieceOne`
-/

open Set Topology FundamentalGroup
open scoped Manifold ContDiff
open Monoid (PushoutI)

noncomputable section

namespace CyclicSurgery.Split

section

variable {M : Type*} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface) (hM : TopManifold.IsTopologicalManifold 3 M)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (hinj : Function.Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)

include hM h₁ h₂ hflat hinj hs in
/-- **No power of the second period is conjugate into a piece.** -/
theorem periodHom_conj_notMem_range {k : ℤ} (hk : k ≠ 0) (h : FundamentalGroup M (x₀ : M))
    (b : Bool) : h * S.periodHom x₀ (.ofAdd (0, k)) * h⁻¹ ∉ (S.sideHom x₀ b).range := by
  suffices key : ∀ k : ℤ, 0 < k →
      h * S.periodHom x₀ (.ofAdd (0, k)) * h⁻¹ ∉ (S.sideHom x₀ b).range by
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · intro hmem
      refine key (-k) (by omega) ?_
      rw [show (Multiplicative.ofAdd ((0 : ℤ), -k)) = (Multiplicative.ofAdd ((0 : ℤ), k))⁻¹ by
        rw [← ofAdd_neg, Prod.neg_mk, neg_zero], map_inv, ← conj_inv]
      exact inv_mem hmem
    · exact key k hpos
  intro k hk hmem
  obtain ⟨ψ, hψ⟩ := S.exists_hom_pushout x₀ hM h₁ h₂ hflat
  obtain ⟨g, hg⟩ := hmem
  refine PushoutI.not_forall_conj_pow_mem_range (S.injective_sideIncl x₀ hinj)
    (w := ψ (S.periodHom x₀ (.ofAdd (0, k)))) (fun n => ?_) (ψ h) b
    ⟨g, by rw [← hψ, hg, map_mul, map_mul, map_inv]⟩
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hk.le
  obtain ⟨L, hlen, hchain, hred, -, hprod⟩ :=
    S.exists_list_vertical x₀ hs hψ one_pos (2 * S.num * (N * n))
  refine ⟨L, ?_, hchain, hred, n, ?_⟩
  · rw [hlen]
    exact Nat.le_trans (Nat.le_mul_of_pos_left n (by omega : 0 < N))
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos two_pos S.num_pos))
  · rw [hprod, ← map_pow, ← map_pow, ← ofAdd_nsmul]
    refine congrArg ψ (congrArg (S.globalClass x₀ (0, 1)) ?_)
    subst hN
    ext <;> simp [mul_comm, mul_left_comm]

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **No torus in a piece.**  The group of a piece of a split, straight at the boundary torus of
a manifold whose interior has a complete structure of finite volume, receives no group `ℤ²`
injectively, when no strand comes from the surface. -/
theorem not_injective_hom_pieceOne (S : Split M) [PathConnectedSpace S.surface] (x₀ : S.surface)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {Ψ : Circle × Circle ≃ₜ Circle × Circle} (hS : ∀ q, S.torus q = T.torus 0 (Ψ q))
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hinj : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
    (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)
    (ρ : Multiplicative (ℤ × ℤ) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)) :
    ¬ Function.Injective ρ := by
  intro hρ
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  obtain ⟨-, hπ, c, hslope, -⟩ := C.exists_cuspBasis_holonomyFamily hor T hvol
  obtain ⟨θ, hθ⟩ := C.exists_fundamentalGroup_mulEquiv (x₀ : M)
  -- the group of the cusp holds a conjugate of `ρ`
  set σ : Multiplicative (ℤ × ℤ) →* C.Γ :=
    θ.symm.toMonoidHom.comp ((S.sideHom x₀ true).comp ρ)
  have hσ : Function.Injective σ := θ.symm.injective.comp
    ((S.injective_sideHom x₀ hM h₁ h₂ hflat hinj true).comp hρ)
  have hσpow : ∀ m n : ℤ, σ (.ofAdd (1, 0)) ^ m * σ (.ofAdd (0, 1)) ^ n = σ (.ofAdd (m, n)) :=
    fun m n => by
    rw [← map_zpow σ, ← map_zpow σ, ← map_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  obtain ⟨i, γ, d, e, hd, he⟩ := c.exists_conj_eq_of_commute hπ
    (x := σ (.ofAdd (1, 0))) (y := σ (.ofAdd (0, 1))) (by rw [← map_mul σ, ← map_mul σ, mul_comm])
    fun m n h => by
      have h' := congrArg Multiplicative.toAdd
        (hσ (((hσpow m n).symm.trans h).trans (map_one σ).symm))
      simpa [Prod.ext_iff] using h'
  obtain rfl : i = 0 := Subsingleton.elim i 0
  let cusp : Multiplicative (ℤ × ℤ) →* C.Γ :=
    MonoidHom.mk' (fun v => c.meridian 0 ^ v.toAdd.1 * c.longitude 0 ^ v.toAdd.2) fun v w => by
      rw [toAdd_mul, c.zpow_mul_zpow_add 0]
  have hcomb : ∀ m n : ℤ, γ * σ (.ofAdd (m, n)) * γ⁻¹ =
      cusp (.ofAdd (m * d.1 + n * e.1, m * d.2 + n * e.2)) := fun m n => by
    rw [← hσpow, show γ * (σ (.ofAdd (1, 0)) ^ m * σ (.ofAdd (0, 1)) ^ n) * γ⁻¹ =
        (γ * σ (.ofAdd (1, 0)) * γ⁻¹) ^ m * (γ * σ (.ofAdd (0, 1)) * γ⁻¹) ^ n by
      rw [conj_zpow, conj_zpow]; group, hd, he,
      show c.meridian 0 ^ d.1 * c.longitude 0 ^ d.2 = cusp (.ofAdd d) from rfl,
      show c.meridian 0 ^ e.1 * c.longitude 0 ^ e.2 = cusp (.ofAdd e) from rfl,
      ← map_zpow cusp, ← map_zpow cusp, ← map_mul cusp, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    refine congrArg (fun z => cusp (.ofAdd z)) ?_
    ext <;> simp
  have hzero : ∀ m n : ℤ, m * d.1 + n * e.1 = 0 → m * d.2 + n * e.2 = 0 → m = 0 ∧ n = 0 :=
    fun m n h h' => by
    have h0 := hcomb m n
    rw [h, h', show (Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ))) = 1 from rfl, map_one,
      conj_eq_one_iff] at h0
    simpa [Prod.ext_iff] using congrArg Multiplicative.toAdd (hσ (h0.trans (map_one σ).symm))
  have hdet : d.1 * e.2 - d.2 * e.1 ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := hzero e.2 (-d.2) (by linear_combination h) (by ring)
    obtain ⟨h3, h4⟩ := hzero e.1 (-d.1) (by ring) (by linear_combination -h)
    exact absurd (hzero 1 0 (by simp; omega) (by simp; omega)).1 one_ne_zero
  -- the second period is conjugate to an element of the cusp
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap (Ψ : C(_, _))
  set v : ℤ × ℤ := (A 0 0 * 0 + A 0 1 * 1, A 1 0 * 0 + A 1 1 * 1) with hv
  have hP : IsConj (θ (cusp (.ofAdd v)))⁻¹ (S.periodHom x₀ (.ofAdd (0, 1))) := by
    refine (hθ ⟨T.curve 0 v.1 v.2, T.continuous_curve 0 _ _⟩ _
      (hslope _ _).represents).isConj ((S.representsLoop_periodHom x₀ 0 1).of_homotopic ?_)
    have h := (ContinuousMap.Homotopic.refl
      (⟨T.torus 0, (T.isEmbedding 0).continuous⟩ : C(Circle × Circle, M))).comp
      (hA.comp (ContinuousMap.Homotopic.refl
        (⟨fun u : Circle => (u ^ (0 : ℤ), u ^ (1 : ℤ)), by fun_prop⟩ :
          C(Circle, Circle × Circle))))
    rw [monomialMap_comp_loop A (0, 1)] at h
    convert h using 1
    · exact ContinuousMap.ext fun u => hS _
    · exact ContinuousMap.ext fun u => rfl
  obtain ⟨a, ha⟩ := isConj_iff.1 hP
  set D := d.1 * e.2 - d.2 * e.1 with hD
  have hmem := hcomb (v.1 * e.2 - v.2 * e.1) (-v.1 * d.2 + v.2 * d.1)
  rw [show (Multiplicative.ofAdd ((v.1 * e.2 - v.2 * e.1) * d.1 + (-v.1 * d.2 + v.2 * d.1) * e.1,
      (v.1 * e.2 - v.2 * e.1) * d.2 + (-v.1 * d.2 + v.2 * d.1) * e.2)) =
      (Multiplicative.ofAdd v) ^ D by
    rw [← ofAdd_zsmul, hD]
    refine congrArg Multiplicative.ofAdd (Prod.ext ?_ ?_) <;> simp <;> ring, map_zpow] at hmem
  generalize v.1 * e.2 - v.2 * e.1 = m, -v.1 * d.2 + v.2 * d.1 = n at hmem
  refine S.periodHom_conj_notMem_range x₀ hM h₁ h₂ hflat hinj hs (k := -D) (neg_ne_zero.2 hdet)
    ((θ γ)⁻¹ * a⁻¹) true ⟨ρ (.ofAdd (m, n)), ?_⟩
  have h := congrArg θ hmem
  simp only [map_mul, map_inv, map_zpow, σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply] at h
  rw [show Multiplicative.ofAdd ((0 : ℤ), -D) = Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ (-D) by
    rw [← ofAdd_zsmul]; simp, map_zpow, ← ha, conj_zpow, inv_zpow', neg_neg, ← h]
  group
  rfl

end CyclicSurgery.Split

end

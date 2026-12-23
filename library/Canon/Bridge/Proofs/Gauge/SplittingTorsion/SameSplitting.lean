/-
All generators of one splitting give one torsion.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Words
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.SurfaceGenerators

/-!
# Generators of one splitting

In genus at least two two systems of standard generators of the surface differ by an automorphism
keeping the relator up to inversion, so give the same torsion.  In genus at most one the two
handlebody representations in `SO(3)` have a common axis, so the torsion is zero.

* `Gauge.SplittingTorsion.SplittingGenerators.torsion_eq_zero_of_le_one`.
* `Gauge.SplittingTorsion.SplittingGenerators.torsion_eq`.
-/

open Set Topology Matrix Canon
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.SplittingTorsion

/-- A vector killed by the first coboundary makes the torsion zero. -/
theorem fourTermTorsion_eq_zero_of_mulVec {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] {d₀ : Matrix β α ℝ}
    (d₁ : Matrix γ β ℝ) (d₂ : Matrix δ γ ℝ) {e : α → ℝ} (he : e ≠ 0) (h : d₀ *ᵥ e = 0) :
    fourTermTorsion d₀ d₁ d₂ = 0 := by
  rw [fourTermTorsion]
  split_ifs with hc hA
  · exact absurd hA (Torsion.not_acyclic_matrixComplex_of_vecMul_eq_zero _ _ e he
      ((vecMul_transpose d₀ e).trans h))
  · rfl
  · rfl

/-- A rotation of space fixes a line. -/
theorem exists_mulVec_eq_self (A : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ e : Fin 3 → ℝ, e ≠ 0 ∧ (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e = e := by
  obtain ⟨hO, hd⟩ := mem_specialOrthogonalGroup_iff.1 A.2
  have hA := (mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).1 hO
  set B : Matrix (Fin 3) (Fin 3) ℝ := A.1 - 1 with hB
  have h : A.1 * Bᵀ = -B := by
    rw [hB, transpose_sub, transpose_one, Matrix.mul_sub, hA, Matrix.mul_one, neg_sub]
  have h' := congrArg det h
  rw [det_mul, hd, one_mul, det_transpose, det_neg, Fintype.card_fin] at h'
  have h0 : B.det = 0 := by norm_num at h'; linarith
  obtain ⟨e, he, hBe⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine ⟨e, he, ?_⟩
  rwa [hB, sub_mulVec, one_mulVec, sub_eq_zero] at hBe

namespace SplittingGenerators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {g : ℕ} {U V : Set M} (S : SplittingGenerators g U V)

variable {x₀ : M} (ρ : FundamentalGroup M x₀ →* specialOrthogonalGroup (Fin 3) ℝ)
  (q : Path x₀ (S.base : M))

/-- In genus at most one the torsion is zero. -/
theorem torsion_eq_zero_of_le_one (hg : g ≤ 1) : S.torsion ρ q = 0 := by
  set v := ((S.matrixRep ρ q).comp S.rightLoops) with hv
  set u := ((S.matrixRep ρ q).comp S.leftLoops) with hu
  obtain ⟨e, he, hfix⟩ : ∃ e : Fin 3 → ℝ, e ≠ 0 ∧ ∀ i, v (FreeGroup.of i) *ᵥ e = e := by
    rcases g with _ | k
    · exact ⟨1, one_ne_zero, fun i => i.elim0⟩
    · obtain rfl : k = 0 := by omega
      obtain ⟨e, he, hfix⟩ := exists_mulVec_eq_self (ρ
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
          (S.rightLoops (FreeGroup.of 0))))
      exact ⟨e, he, fun i => Fin.eq_zero i ▸ hfix⟩
  have hv' : ∀ x, v x *ᵥ e = e := fun x => by
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i => exact hfix i
    | inv_of i ih =>
      conv_lhs => rw [← ih]
      rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
    | mul x y hx hy => rw [map_mul, ← mulVec_mulVec, hy, hx]
  have hu' : ∀ x, u x *ᵥ e = e := fun x => by
    obtain ⟨w, rfl⟩ := S.surjective_lift_leftWord x
    show (u.comp (FreeGroup.lift S.leftWord)) w *ᵥ e = e
    rw [hu, matrixRep_comp_agree]
    exact hv' _
  refine fourTermTorsion_eq_zero_of_mulVec _ _ he ?_
  rw [fromRows_mulVec]
  ext (⟨i, a⟩ | ⟨i, a⟩)
  · show (fun b => (u (FreeGroup.of i) - 1) a b) ⬝ᵥ e = 0
    have := congrFun (show (u (FreeGroup.of i) - 1) *ᵥ e = 0 by
      rw [sub_mulVec, hu', one_mulVec, sub_self]) a
    exact this
  · show (fun b => (v (FreeGroup.of i) - 1) a b) ⬝ᵥ e = 0
    have := congrFun (show (v (FreeGroup.of i) - 1) *ᵥ e = 0 by
      rw [sub_mulVec, hv', one_mulVec, sub_self]) a
    exact this

end SplittingGenerators

namespace SplittingGenerators

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {U V : Set M}
  {x₀ : M} (ρ : FundamentalGroup M x₀ →* specialOrthogonalGroup (Fin 3) ℝ)

/-- **One splitting, one torsion.** -/
theorem torsion_eq (o : ManifoldOrientation (𝓡 3) M) (S S' : SplittingGenerators g U V)
    (q : Path x₀ (S.base : M)) (q' : Path x₀ (S'.base : M)) :
    S'.torsion ρ q' = S.torsion ρ q := by
  rcases le_or_gt g 1 with hg | hg
  · rw [S'.torsion_eq_zero_of_le_one ρ q' hg, S.torsion_eq_zero_of_le_one ρ q hg]
  have : ConnectedSpace ↥(U ∩ V) :=
    isConnected_iff_connectedSpace.1 S.splitting.isConnected_inter
  have : ConnectedSpace M := S.splitting.connectedSpace (ι := Subtype.val) continuous_subtype_val
    (Subtype.range_coe : range (Subtype.val : ↥(U ∩ V) → M) = U ∩ V)
  obtain ⟨s, p, hs, hgen⟩ := exists_automorphism_of_generators
    (CassonHeegaard.isClosedTopologicalManifold_inter o S.splitting)
    (CassonHeegaard.isOrientableManifold_inter o S.splitting) hg S.generators S'.generators
  exact S.torsion_eq_of_generators ρ q S' s (c := 1) (by simpa using hs) p hgen q'

end SplittingGenerators

end Gauge.SplittingTorsion

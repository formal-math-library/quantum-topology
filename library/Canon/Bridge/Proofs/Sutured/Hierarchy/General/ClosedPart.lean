/-
Dropping a closed part of a step sheet in any three-manifold.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GeneralTurn
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SumSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SliceEuler

/-!
# Dropping a closed part of a step sheet

In any manifold, dropping from a sheet a compact part away from the edge changes the class.  If the
piece's spheres bound balls and no representative with one more copy of `R₊` beats the sheet by more
than `χ R₊`, the same holds for what is left in its own class.

Route: a representative of the smaller class with one more copy is summed with the dropped part;
the sum is a representative with one more copy of the first class, and no smaller.

## Main results

* `Canon.Sutured.SphereFree.of_isClosed_diff`
* `Canon.Sutured.Piece.IsRepresentative.exists_drop_closedPart`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N]

/-- A closed part with closed rest of a set without sphere components has none. -/
theorem SphereFree.of_isClosed_diff {S A : Set N} (h : SphereFree S) (hA : A ⊆ S)
    (hAc : IsClosed A) (hrest : IsClosed (S \ A)) : SphereFree A := fun x hx => by
  have heq : connectedComponentIn A x = connectedComponentIn S x := by
    refine (connectedComponentIn_mono x hA).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hA hx)) fun y hy => ?_)
    by_contra hyA
    obtain ⟨z, -, hzA, hzR⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (x := x) (F := S)) A (S \ A) hAc hrest
      (fun z hz => (em (z ∈ A)).imp_right fun h => ⟨connectedComponentIn_subset _ _ hz, h⟩)
      ⟨x, mem_connectedComponentIn (hA hx), hx⟩
      ⟨y, hy, connectedComponentIn_subset _ _ hy, hyA⟩
    exact hzR.2 hzA
  exact ⟨fun e => (h x (hA hx)).false ((Homeomorph.setCongr heq.symm).trans e)⟩

namespace Piece

/-- A turn and its conjugate cancel in a product of exponentials. -/
private theorem mul_neg_conj_neg_mul (z : ℂ) (g : Circle) (v d u : ℝ) :
    z * (g : ℂ) * (Circle.exp (2 * π * v) : ℂ) *
        -conj (-(g : ℂ) * (Circle.exp (2 * π * d) : ℂ)) * (Circle.exp (2 * π * u) : ℂ) =
      z * (Circle.exp (2 * π * (v + (u - d))) : ℂ) := by
  rw [neg_mul, map_neg, neg_neg, map_mul (starRingEnd ℂ),
    ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg,
    show 2 * π * (v + (u - d)) = 2 * π * v + (-(2 * π * d) + 2 * π * u) by ring,
    Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv]
  field_simp

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {P : Piece N} {φ₀ φ : N → ℂ} {δ : ℝ} {o : N → ℝ} {k : ℕ}

/-- A compact part away from the edge can be dropped from a representative that no representative
with one more copy beats by more than `χ R₊`: what is left is a representative of a map equal to
the first base map on the edge, which none with one more copy beats by more. -/
theorem IsRepresentative.exists_drop_closedPart (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hφ : P.IsRepresentative φ₀ δ o k φ)
    (hnext : ∀ ψ, P.IsRepresentative φ₀ δ o (k + 1) ψ → eulerCharacteristic ↥(P.sheet ψ) ≤
      eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ))
    {C : Set N} (hC : C ⊆ P.sheet φ) (hCc : IsCompact C) (hrest : IsCompact (P.sheet φ \ C))
    (hCe : Disjoint C P.edge) :
    ∃ φ₁ φ', P.IsRepresentative φ₁ δ o k φ' ∧ EqOn φ₁ φ₀ P.edge ∧ P.sheet φ' = P.sheet φ \ C ∧
      EqOn φ' φ P.edge ∧ (∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) ∧
      ∀ ψ, P.IsRepresentative φ₁ δ o (k + 1) ψ → eulerCharacteristic ↥(P.sheet ψ) ≤
        eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ') := by
  obtain ⟨φ', g, hφ', hsheet, hedge, hev, -, -, hg, hψ₀, hC₀, hψ₀e⟩ :=
    hφ.isSheet.exists_turned_sheet_eq_diff hC hCc hrest hCe isOpen_univ (subset_univ C)
  have hfree : SphereFree (P.sheet φ') := hsheet ▸ hφ.sphereFree.of_isClosed_diff sdiff_subset
    hrest.isClosed (by rw [sdiff_sdiff_cancel_left hC]; exact hCc.isClosed)
  obtain ⟨a, b, u, ha, hb, hu, hφu, hue⟩ := hφ.isShifted
  have hbase : EqOn (fun x => φ₀ x * (g x : ℂ)) φ₀ P.edge := fun x hx => by
    have h : -(g x : ℂ) = -1 := hψ₀e hx
    show φ₀ x * (g x : ℂ) = φ₀ x
    rw [neg_inj.1 h, mul_one]
  refine ⟨fun x => φ₀ x * (g x : ℂ), φ', ⟨hφ', ⟨a, b, u, ha, hb, hu, fun x hx => ?_, hue⟩, hfree⟩,
    hbase, hsheet, hedge, hev, fun χ hχ => ?_⟩
  · rw [hg x, hφu x hx, mul_right_comm]
  clear a b u ha hb hu hφu hue
  obtain ⟨ψ, d, hp, hψe, ⟨e⟩, hd, hd0, hψ⟩ :=
    hχ.isSheet.exists_isTransversePair_turn hψ₀ hψ₀e
  have hfree₀ : SphereFree (P.sheet fun x => -(g x : ℂ)) := hC₀.symm ▸
    hφ.sphereFree.of_isClosed_diff hC hCc.isClosed hrest.isClosed
  obtain ⟨Ω, u, hΩ, hΩfree, hle, hu, hu0, hΩc⟩ :=
    hp.exists_sum_sheet hN hB hχ.sphereFree (SphereFree.of_homeomorph hfree₀ e) hψe
  obtain ⟨a, b, v, ha, hb, hv, hχv, hve⟩ := hχ.isShifted
  have hshift : P.IsShifted φ₀ δ o (k + 1) Ω := by
    refine ⟨a, b, fun x => v x + (u x - d x), ha, hb, hv.add (hu.sub hd), fun x hx => ?_,
      fun x hx => by simp [hve x hx, hu0 hx, hd0 hx]⟩
    rw [hΩc x hx, hψ x hx, hχv x hx]
    exact mul_neg_conj_neg_mul _ _ _ _ _
  have hΩr : P.IsRepresentative φ₀ δ o (k + 1) Ω := ⟨hΩ, hshift, hΩfree⟩
  obtain ⟨r, hr⟩ := hφ'.exists_hasEulerChar hN
  obtain ⟨c, hc⟩ := hψ₀.exists_hasEulerChar hN
  replace hr : HasEulerChar ↥(P.sheet φ \ C) r := hr.of_homeomorph (Homeomorph.setCongr hsheet)
  have hcC : HasEulerChar C c := hc.of_homeomorph (Homeomorph.setCongr hC₀)
  have hsum := hasEulerChar_union_of_isCompact hrest hCc disjoint_sdiff_left hr hcC
  rw [sdiff_union_of_subset hC] at hsum
  have hψχ := (hc.of_homeomorph e).eulerCharacteristic_eq
  have h := hnext Ω hΩr
  rw [hsum.eulerCharacteristic_eq] at h
  rw [hψχ] at hle
  rw [(hr.of_homeomorph (Homeomorph.setCongr hsheet.symm)).eulerCharacteristic_eq]
  linarith

end Piece

end Canon.Sutured

end

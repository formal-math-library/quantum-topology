/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Decomposition
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Restate
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CornerWeight

/-!
# Products of corner arcs and plus diagrams as diagrams of Müller's basis

A product of arcs around cusps with the states `-` and of the class of a diagram with the states
`+` and the totals `ν`, none of whose fans can lose a corner arc in `ν`, is up to a unit the
class of a diagram of Müller's basis: give the state `-` to the arcs around these cusps in the
diagram with the states `+` and the totals of the product of the arcs with the states `+`.  A
type with positive excesses in a fan stays a type when the totals of an arc around this cusp are
subtracted.

## Main statements

* `Skein.IsCornerClasses.exists_isMullerDiagram`: the diagram.
* `Skein.IsCornerClasses.sub_mem_plusTypes`: the subtraction.
-/

universe u t

open scoped Manifold ContDiff
open Set Function MulAction Surface Surface.IdealRealization Surface.ClosurePattern
  Skein.MullerSmoothing Skein.CornerFamily

noncomputable section

namespace Skein.IsCornerClasses

variable {F : Type u} {E : Type t} [Finite F] {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ f k, side f k = e} {R : Type*} [CommRing R]
  [Nontrivial R] {r : Rˣ} {v : BoundarySide side → E → ℤ}
  {C : BoundarySide side → ℤˣ → ReducedStatedSkein (orientation (side := side)) R r}
  (hC : IsCornerClasses hsurj r v C)
include hC

/-- **Cancelling a fan.**  A type with positive excesses in the fan of a cusp remains a type
without the totals of an arc around the cusp. -/
theorem sub_mem_plusTypes {ν : E → ℤ} (hν : ν ∈ plusTypes hsurj r) {b : BoundarySide side}
    (hpos : ∀ d ∈ cuspCorners hs.out b, 0 < cornerExcess side ν d) :
    ν - v b ∈ plusTypes hsurj r := by
  obtain ⟨T, num, hev, n, m, c, γ₀, γ, ζ, η, ρ, σ, e, tot, hst, hD, ht, rfl, -⟩ :=
    (hasPlusType_plusClass hν).exists_isStraightDiagram
  obtain ⟨L, ν', hν', hLb, hred, htot, -⟩ := hC.exists_cornerProduct_of_straight hst hD ht {b}
  obtain ⟨d, hd, hd0⟩ := hred b rfl
  cases L with
  | nil =>
    have := hpos d hd
    rw [htot, List.map_nil, List.sum_nil, add_zero] at this
    omega
  | cons p L =>
    obtain rfl : p = b := hLb p List.mem_cons_self
    have := (hC.isCornerFamily.prod_cp_mul L hν').1
    rwa [htot, List.map_cons, List.sum_cons,
      show ν' + (v p + (L.map v).sum) - v p = ν' + (L.map v).sum by abel]

variable [Nonempty F]

/-- **The diagram of a product.**  A product of arcs around cusps with the states `-` and of a
member of the family from which none of them can be cancelled is, up to a unit, the class of a
diagram of Müller's basis. -/
theorem exists_isMullerDiagram {L : List (BoundarySide side)} {ν : E → ℤ}
    (hν : ν ∈ plusTypes hsurj r)
    (hL : ∀ b ∈ L, ∃ d ∈ cuspCorners hs.out b, cornerExcess side ν d ≤ 0) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side),
      T.IsMullerDiagram (orientation (side := side)) ∧
      (L.map fun b => C b (-1)).prod * plusClass hsurj r ν ∈ orbit Rˣ (reducedClass r T) := by
  classical
  obtain ⟨hμ, -⟩ := hC.isCornerFamily.prod_cp_mul L hν
  obtain ⟨T, num, hev, n, m, c, γ₀, γ, ζ, η, ρ, σ, e, tot, hst, hD, ht, hμtot, -⟩ :=
    (hasPlusType_plusClass hμ).exists_isStraightDiagram
  obtain ⟨L', ν', hν', hLM, hred, htot, -, hmk⟩ :=
    hC.exists_cornerProduct_of_straight hst hD ht {b | b ∈ L}
  set σ' : Fin m → Bool → ℤˣ := fun k d =>
    if ∃ b ∈ L, (ClosurePattern.ofNum num hev).IsCornerStrand tot b (e (k, d)) then -1 else 1
    with hσ'
  have hF := hst.isFanInput
  have hinj : ∀ k, InjOn (γ k) (Icc 0 1) := fun k x hx y hy e' =>
    (hF.eq_imp k k x hx y hy e').2
  have hcont : ∀ k, ContinuousOn (γ k) (Icc 0 1) := fun k => (hF.contMDiffOn k).continuousOn
  refine ⟨StatedTangle.ofParam hst.isTangleParam σ', hst.isMullerDiagram_ofParam hD
    (fun k hk d => if_neg ?_) (fun ψ hψ k k' hk hk' d d' => ?_), ?_⟩
  · rintro ⟨b, -, hb⟩
    obtain ⟨d', hd'⟩ := (ht.isCornerStrand_iff_exists b k d).1 hb
    obtain ⟨χ, hχ⟩ := exists_isCuspCorner b.2 (by norm_num : (0 : ℝ) < 1 / 16) le_rfl
    exact hk ⟨χ, hd'.isCornerCurveAt hχ (by norm_num) le_rfl (hcont k) (hinj k)
      (hF.mem_boundary_iff k)⟩
  · obtain ⟨b₀, hb₀⟩ := exists_forall_isAroundCusp hsurj hψ
    have key : ∀ k d, IsCornerCurveAt (𝓡∂ 2) ψ (γ k '' Icc 0 1) →
        ((∃ b ∈ L, (ClosurePattern.ofNum num hev).IsCornerStrand tot b (e (k, d))) ↔ b₀ ∈ L) :=
      fun k d hk => by
      have h0 := hb₀ hk (hcont k) (hinj k) (hF.mem_boundary_iff k)
      refine ⟨fun ⟨b, hbL, hb⟩ => ?_, fun h => ⟨b₀, h, (ht.isCornerStrand_iff_exists _ k d).2 h0⟩⟩
      rwa [hC.eq_of_isAroundCusp hst hD h0 ((ht.isCornerStrand_iff_exists b k d).1 hb)]
    simp only [hσ', key k d hk, key k' d' hk']
  · obtain ⟨rfl, hperm⟩ := eq_and_perm_of_cornerWeight_eq (y := cornerExcess side)
      hC.excess_eq_two
      (fun p q hpq d hd => hC.excess_eq_zero q d fun hd' => hpq (eq_of_mem_cuspCorners hd hd'))
      (cornerExcess_nonneg hν) (cornerExcess_nonneg hν') (L := L') (L' := L)
      (fun b hb => hL b (hLM b hb)) hred
      (sub_eq_sub_iff_add_eq_add.2 (hμtot.trans htot))
    refine mem_orbit_trans (mul_right_mem_orbit _ (prod_mem_orbit_of_perm hC.isCornerFamily.cm_comm
      hperm.symm)) (mem_orbit_symm.1 ?_)
    exact hmk (-1) σ' fun k d => ⟨fun h => if_pos h, fun h => if_neg h⟩

end Skein.IsCornerClasses

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Spanning
import Canon.Lemmas.QuantumTrace.BadArc.CuspCornerOne
import Canon.Lemmas.QuantumTrace.BadArc.Flat
import Canon.Lemmas.QuantumTrace.Reduced.Absorber
import Canon.Lemmas.QuantumTrace.Reduced.FlatKernel
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer

/-!
# Products with corner arcs lead into the diagrams with the states `+`

In the reduced stated skein algebra of a glued space of ideal triangles every element is carried,
by multiplication on the right with corner arcs with the states `+`, `+` at the cusps of the
triangulation, into the span of the positively ordered simple diagrams all of whose states
are `+`: the induction `TwoSidedIdeal.exists_mem_closure_forall_mul_mem` runs over the spanning
family of diagrams, with the corner bands as absorbers.

## Main statements

* `Skein.ReducedStatedSkein.exists_cornerBand_list_mul_prod_mem_span`: the product.
-/

universe u t

open scoped Manifold ContDiff
open Set Surface Surface.IdealRealization Surface.ClosurePattern

noncomputable section

namespace Skein

/-- **Absorption by corner arcs.**  For every element `a` of the reduced stated skein algebra of
a glued space of ideal triangles there is a list of corner bands with the states `+`, each
standing over the corner arc of a chart at the cusp which a boundary side leaves, with the
exchanged heights where the arc arrives on the same side, such that `a` times their product is
a combination of classes of positively ordered simple diagrams without the state `-`. -/
theorem ReducedStatedSkein.exists_cornerBand_list_mul_prod_mem_span {ι : Type u} [Finite ι]
    [Nonempty ι] {E : Type t} {side : ι → Fin 3 → E} [hs : Fact (SideLeTwo side)]
    (hsurj : ∀ e, ∃ i k, side i k = e) {R : Type*} [CommRing R] (r : Rˣ)
    (a : ReducedStatedSkein (orientation (side := side)) R r) :
    ∃ L : List (ReducedStatedSkein (orientation (side := side)) R r),
      (∀ u ∈ L, ∃ (b : BoundarySide side) (ψ : EuclideanHalfSpace 2 → IdealRealization side)
        (c : ℝ) (hψ : IsOrientedCorner (orientation (side := side)) ψ)
        (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)),
        0 < c ∧ c ≤ 1 / 16 ∧ IsCuspCorner b.1.1 b.1.2 c ψ ∧
        (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint b.1.1 b.1.2 (c * (Real.pi / 4))
          (ψ (halfPlanePt 0 (-1))) ∧
        ((ψ (halfPlanePt 0 1) ∈ sideSet b ∧ T = arcTangle hψ.isTangleParam_arch_return 1 1) ∨
          (ψ (halfPlanePt 0 1) ∉ sideSet b ∧ T = arcTangle hψ.isTangleParam_arch 1 1)) ∧
        u = ofStatedSkein orientation R r (StatedSkein.mk orientation R r T)) ∧
      a * L.prod ∈ Submodule.span R
        {z | ∃ X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side),
          IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' X.1.1) ∧
          (∀ p, {h : ℝ | (p, h) ∈ X.1.1}.OrdConnected) ∧
          X.IsPositivelyOrdered (orientation (side := side)) ∧ X.1.2 (-1) = ∅ ∧
          ofStatedSkein orientation R r (StatedSkein.mk orientation R r X) = z} := by
  classical
  have := Fintype.ofFinite ι
  have := IdealRealization.t2Space hs.out
  have := Fintype.ofFinite (BoundarySide side)
  obtain ⟨ι', xx, k, -, hmem, hdiag⟩ := exists_forall_isMember_diagram hsurj
    (IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out) R r
  -- the profile of a stated tangle: twice its numbers of ends with the state `-` on the sides
  set m : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side) → BoundarySide side → ℕ :=
    fun T b => ((T.endCount (sideSet b) : ℤ) - T.stateSum (sideSet b)).toNat with hm
  set N : Set (StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) :=
    {Y | ∃ ν, IsMember hsurj _ xx k Y ν} with hN
  have hspan : ∀ T, StatedSkein.mk orientation R r T ∈ Submodule.span R
      (StatedSkein.mk orientation R r '' {Y | Y ∈ N ∧ ∀ b, m Y b ≤ m T b}) := fun T => by
    refine Submodule.span_mono ?_ (hmem T)
    rintro _ ⟨X, ν, hX, hle, rfl⟩
    refine ⟨X, ⟨⟨ν, hX⟩, fun b => Int.toNat_le_toNat ?_⟩, rfl⟩
    have h1 : (X.endCount (sideSet b) : ℤ) ≤ T.endCount (sideSet b) := by exact_mod_cast (hle b).1
    rw [(hle b).2]
    linarith
  set P : Submodule R (StatedSkein (orientation (side := side)) R r) :=
    Submodule.span R (StatedSkein.mk orientation R r '' {X | IsSimpleDiagram (𝓡∂ 2)
      (Prod.fst '' X.1.1) ∧ (∀ p, {h : ℝ | (p, h) ∈ X.1.1}.OrdConnected) ∧
      X.IsPositivelyOrdered (orientation (side := side)) ∧ X.1.2 (-1) = ∅}) with hP
  set U : Set (StatedSkein (orientation (side := side)) R r) :=
    {v | ∃ (b : BoundarySide side) (ψ : EuclideanHalfSpace 2 → IdealRealization side)
      (c : ℝ) (hψ : IsOrientedCorner (orientation (side := side)) ψ)
      (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)),
      0 < c ∧ c ≤ 1 / 16 ∧ IsCuspCorner b.1.1 b.1.2 c ψ ∧
      (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint b.1.1 b.1.2 (c * (Real.pi / 4))
        (ψ (halfPlanePt 0 (-1))) ∧
      ((ψ (halfPlanePt 0 1) ∈ sideSet b ∧ T = arcTangle hψ.isTangleParam_arch_return 1 1) ∨
        (ψ (halfPlanePt 0 1) ∉ sideSet b ∧ T = arcTangle hψ.isTangleParam_arch 1 1)) ∧
      v = StatedSkein.mk orientation R r T} with hU
  obtain ⟨x, rfl⟩ := ofStatedSkein_surjective a
  have hx : x ∈ Submodule.span R
      (Set.range (StatedSkein.mk (orientation (side := side)) R r)) := by
    rw [StatedSkein.span_range_mk]
    trivial
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  obtain ⟨M, hM, hgood⟩ := TwoSidedIdeal.exists_mem_closure_forall_mul_mem
    (StatedSkein.badArcIdeal orientation R r) P (StatedSkein.mk orientation R r) m N U
    (fun T hT => by
      -- a tangle without the state `-` is a combination of such diagrams
      refine Submodule.span_mono ?_ (hspan T)
      rintro _ ⟨X, ⟨⟨ν, hX⟩, hle⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hdiag X ν hX
      refine ⟨X, ⟨h1, h2, h3, X.neg_eq_empty_of_stateSum_eq_endCount
        (le_antisymm (X.stateSum_le_endCount _) ?_)⟩, rfl⟩
      have h4 := X.sum_toNat_endCount_sub_stateSum_sideSet
      rw [Finset.sum_eq_zero fun b _ => Nat.le_zero.1 ((hle b).trans (hT b).le)] at h4
      linarith [Int.toNat_eq_zero.1 h4.symm])
    hspan
    (fun b Ys => by
      -- the absorber of a boundary side
      obtain ⟨ψ, -, hψ, Uₜ, ⟨c, hc, hc', hcusp, hP'⟩, -, hcase, hplus, -, hdrop⟩ :=
        StatedSkein.exists_cornerBand_absorber_sideSet (R := R) (r := r) (hsurj := hsurj)
        (Q := fun b ψ => ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 16 ∧ IsCuspCorner b.1.1 b.1.2 c ψ ∧
          (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint b.1.1 b.1.2
            (c * (Real.pi / 4)) (ψ (halfPlanePt 0 (-1))))
        (fun b t₀ ht₀ => by
          obtain ⟨ψ, c, hc, hc', hct, hcusp, hP⟩ :=
            exists_isCuspCorner_of_isBoundaryEdge hsurj
              (isBoundaryEdge_ofSide_side hsurj b) ht₀
          exact ⟨ψ, c * (Real.pi / 4), hcusp.isOrientedCorner hsurj b.2 hc hc',
            ⟨c, hc, hc', hcusp, hP⟩, hct, hP⟩)
        (fun b ψ hψ ⟨c, hc, hc', hcusp, _⟩ _ hQ =>
          hcusp.mk_arcTangle_arch_return_mem_badArcIdeal R r hψ hc hc' hsurj hQ) b Ys
      refine ⟨StatedSkein.mk orientation R r Uₜ, ⟨b, ψ, c, hψ, Uₜ, hc, hc', hcusp, hP', hcase,
        rfl⟩, fun Y _ => ?_, fun Y hY hYN hpos => ?_⟩
      · refine ⟨Y.stack Uₜ, StatedSkein.mk_mul_mk _ _ _ _ _, fun b' => ?_⟩
        simp only [hm]
        rw [StatedTangle.endCount_stack, StatedTangle.stateSum_stack,
          StatedTangle.stateSum_eq_endCount Uₜ hplus]
        congr 1
        push_cast
        ring
      · obtain ⟨ν, num, hev, d, -, -, hsorted, -, -⟩ := hYN
        have hlt : Y.stateSum (sideSet b) < Y.endCount (sideSet b) := by
          linarith [Int.lt_toNat.1 hpos]
        obtain ⟨c', J, hJe, hJs, hJ⟩ := hdrop Y hY (hsorted b)
          (Y.exists_mem_neg_of_stateSum_lt_endCount hlt)
        refine ⟨c', J, ?_, hJ⟩
        have h1 := J.sum_toNat_endCount_sub_stateSum_sideSet
        have h2 := Y.sum_toNat_endCount_sub_stateSum_sideSet
        have h3 : m Y b ≤ ∑ b', m Y b' :=
          Finset.single_le_sum (f := fun b' => m Y b') (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ b)
        simp only [hm] at h3 hpos ⊢
        rw [h1, h2, hJe, hJs]
        rw [h2] at h3
        omega)
    l.support
  obtain ⟨L₀, hL₀, rfl⟩ := Submonoid.exists_list_of_mem_closure hM
  refine ⟨L₀.map (ofStatedSkein orientation R r), fun u hu => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    obtain ⟨b, ψ, c, hψ, T, h1, h2, h3, h4, h5, rfl⟩ := hL₀ v hv
    exact ⟨b, ψ, c, hψ, T, h1, h2, h3, h4, h5, rfl⟩
  rw [← map_list_prod, ← map_mul, Finsupp.sum, Finset.sum_mul, map_sum]
  refine Submodule.sum_mem _ fun T hT => ?_
  obtain ⟨i, hi, p, hp, e⟩ := hgood T hT
  rw [smul_mul_assoc, e, map_smul, map_add, (ofStatedSkein_eq_zero_iff i).2 hi, zero_add]
  refine Submodule.smul_mem _ _ ?_
  have := Submodule.mem_map_of_mem
    (f := (ofStatedSkein (orientation (side := side)) R r).toLinearMap) hp
  rw [hP, Submodule.map_span, ← Set.image_comp] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨X, ⟨g1, g2, g3, g4⟩, rfl⟩
  exact ⟨X, g1, g2, g3, g4, rfl⟩

end Skein

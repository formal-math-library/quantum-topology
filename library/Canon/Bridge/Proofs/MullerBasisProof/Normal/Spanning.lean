/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Span
import Canon.Lemmas.Skein.EndStateCount
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Independence
import Canon.Bridge.Proofs.MullerBasisProof.Normal.MemberDiagram

/-!
# Members without the state `-` are diagrams of the plus normal family

The members of the closures of a glued space of ideal triangles span the stated skein module, and
they stand vertically, positively ordered, over simple diagrams.  A member of a type without
minus part has no end with the state `-`, and two plus normal tangles without minus part with
the same class in the reduced stated skein algebra have the same totals.

## Main statements

* `Skein.StatedTangle.neg_eq_empty_of_stateSum_eq_endCount`: as many states `+` as ends.
* `Surface.ClosurePattern.exists_forall_isMember_diagram`: the spanning family of diagrams.
* `Skein.eq_of_ofStatedSkein_mk_eq_of_isPlusNormal`: the totals are determined by the class.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Skein

/-- **No state `-`.**  A stated tangle whose states sum to the number of its ends has no end
with the state `-`. -/
theorem StatedTangle.neg_eq_empty_of_stateSum_eq_endCount {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [T2Space S] {Y : Set S} (X : StatedTangle I Y ℤˣ)
    (hsum : X.stateSum univ = (X.endCount univ : ℤ)) : X.1.2 (-1) = ∅ := by
  classical
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := X.2
  rw [X.stateSum_eq hp he, X.endCount_eq hp hB] at hsum
  refine eq_empty_of_forall_notMem fun q hq => ?_
  rw [he] at hq
  obtain ⟨j, s, -, hqj⟩ := hq
  obtain ⟨b, hb⟩ : ∃ b : Bool, σ j b = -1 := by
    rcases hqj with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [⟨false, h1⟩, ⟨true, h1⟩]
  refine hsum.not_lt ?_
  unfold paramStateSum paramEndCount
  rw [Nat.cast_sum]
  refine Finset.sum_lt_sum (fun e _ => ?_) ⟨(j, b), Finset.mem_univ _, ?_⟩
  · rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1 <;> simp [h1]
  · simp [hb]

end Skein

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [Finite F]
  [hs₀ : Fact (SideLeTwo side₀)]

/-- **The spanning family of diagrams.**  There are tangles of the closures whose members span
the stated skein module, with at most the ends and with the state sums of the tangle they
expand, and every member stands vertically, positively ordered, over a simple diagram. -/
theorem exists_forall_isMember_diagram (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (ι : ClosurePattern side₀ → Type u)
      (x : ∀ P : ClosurePattern side₀, ι P →
        StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
      (k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ),
      (∀ P, Function.Injective (k P)) ∧
      (∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀),
        StatedSkein.mk orientation R r T ∈ Submodule.span R
          {z | ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ),
            IsMember hsurj χ x k X ν ∧
              (∀ b : BoundarySide side₀, X.endCount (sideSet b) ≤ T.endCount (sideSet b) ∧
                X.stateSum (sideSet b) = T.stateSum (sideSet b)) ∧
                StatedSkein.mk orientation R r X = z}) ∧
      ∀ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ),
        IsMember hsurj χ x k X ν →
          IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' X.1.1) ∧
          (∀ z, {h : ℝ | (z, h) ∈ X.1.1}.OrdConnected) ∧
          X.IsPositivelyOrdered (orientation (side := side₀)) := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  have hχ' : ∀ P : ClosurePattern side₀, (P.triangulation hsurj).IsFaceMapFamily
      ModelTriangle.triangulation.{u} _ := fun P => IdealTriangulation.isFaceMapFamily_ofSide.{u}
    (P.side_surjective hsurj) (P.sideLeTwo_side hs₀.out)
  choose ι x k C g hk hC hbands hmono hplus hspan using fun P : ClosurePattern side₀ =>
    P.exists_normal_family hsurj (hχ' P) R r
  refine ⟨ι, x, k, hk, fun T => ?_, fun X ν hX => ?_⟩
  · obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T.2
    obtain rfl : T = StatedTangle.ofParam hp σ := Subtype.ext (Prod.ext hB he)
    refine Submodule.span_mono ?_ (mk_mem_span_isMember_of_mem_span hχ hk
      (mk_ofParam_mem_span_isMember hsurj r hχ hχ' hk hbands hmono hplus hspan hp σ))
    rintro _ ⟨X, ν, hX, hb, rfl⟩
    refine ⟨X, ν, hX, fun b => ?_, rfl⟩
    rw [← edgeSet_ofSide_side hsurj b]
    exact hb _ (isBoundaryEdge_ofSide_side hsurj b)
  · obtain ⟨num, hev, c, -, hB, -⟩ := hX
    have hB' : X.1.1 = {p | (ofNum num hev).incl p.1 ∈ C _ c ∧
        |p.2 - g _ c ((ofNum num hev).incl p.1)| ≤ 1} := by
      rw [hB, hbands]
      rfl
    refine ⟨?_, ordConnected_of_preimage_incl hB',
      isPositivelyOrdered_of_preimage_incl hsurj (hmono _ c) hB'⟩
    have hproj : Prod.fst '' X.1.1 = (ofNum num hev).incl ⁻¹' C _ c := by
      rw [hB']
      ext z
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp.1,
        fun hz => ⟨(z, g _ c ((ofNum num hev).incl z)), ⟨hz, by simp⟩, rfl⟩⟩
    rw [hproj]
    exact isSimpleDiagram_preimage_incl (hC _ c)

end Surface.ClosurePattern

namespace Skein

open Surface

/-- **The totals are determined by the class.**  Two plus normal tangles without minus part with
the same class in the reduced stated skein algebra over a nontrivial ring have the same type. -/
theorem eq_of_ofStatedSkein_mk_eq_of_isPlusNormal {F : Type u} [Finite F] {E : Type t}
    {side : F → Fin 3 → E} [hs : Fact (Surface.SideLeTwo side)]
    (hsurj : ∀ e, ∃ f k, side f k = e) {R : Type*} [CommRing R] [Nontrivial R] (r : Rˣ)
    {χ : F → ModelTriangle.{u} → Surface.IdealRealization side}
    (hχ : (Surface.IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {X X' : StatedSurfaceTangle (𝓡∂ 2) (Surface.IdealRealization side)} {ν ν' : E → ℕ × ℕ}
    (hX : IsPlusNormal (Surface.IdealTriangulation.ofSide side hsurj hs.out) χ X ν)
    (hX' : IsPlusNormal (Surface.IdealTriangulation.ofSide side hsurj hs.out) χ X' ν')
    (hν : ∀ e, (ν e).2 = 0) (hν' : ∀ e, (ν' e).2 = 0)
    (h : ReducedStatedSkein.ofStatedSkein (Surface.IdealRealization.orientation (side := side)) R r
        (StatedSkein.mk Surface.IdealRealization.orientation R r X) =
      ReducedStatedSkein.ofStatedSkein (Surface.IdealRealization.orientation (side := side)) R r
        (StatedSkein.mk Surface.IdealRealization.orientation R r X')) : ν = ν' := by
  by_contra hne
  have hli := linearIndependent_ofStatedSkein_mk_of_isPlusNormal hsurj r hχ
    (fun b : Bool => if b then X else X') (fun b => if b then ν else ν')
    (fun b b' e => by cases b <;> cases b' <;> simp_all) (fun b => by cases b <;> simpa)
    (fun b => by cases b <;> simpa)
  exact Bool.false_ne_true (hli.injective (show (fun b : Bool => _) false = (fun b : Bool => _) true
    from by simpa using h.symm))

end Skein

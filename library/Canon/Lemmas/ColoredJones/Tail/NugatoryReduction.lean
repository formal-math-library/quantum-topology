/-
Removing the crossings at which an alternating code fails to be `A`-adequate.
-/
import Canon.Lemmas.ColoredJones.Tail.BandVertexSum
import Canon.Lemmas.ColoredJones.Tail.BracketVertexSum
import Canon.Lemmas.ColoredJones.Tail.NugatoryPart
import Canon.Lemmas.ColoredJones.Tail.NugatorySum
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.ColoredJones.Tail.TailBracket
import Canon.Lemmas.ColoredJones.Tail.VertexSmoothing
import Canon.Lemmas.Diagram.AlternatingResolve
import Canon.Lemmas.LinkPoly.MultiBracket

/-!
# An alternating code reduces to an `A`-adequate one

Let the two arcs of the all-`A` state at a crossing `v` of an alternating code lie on one circle.
Then a face meets `v` at two opposite corners and `v` is a curl: for the turning with that face
outside, the vertex sum is a unit times the one of the `A`-smoothing at `v`.  So the decorated
brackets of the two codes have the same normalisations, and by induction every alternating code
has those of an alternating `A`-adequate one.

## Main results

* `Diagram.PD.IsAlternating.exists_turning_smoothedSum`: the curl.
* `Diagram.PD.IsAlternating.exists_isAAdequate_topNormalised_eq`: the reduced code.
-/

open Equiv Finset LaurentPolynomial CombinatorialMapB

namespace Diagram

namespace PD

variable {D : PD}

/-- **A crossing whose two arcs lie on one circle of the all-`A` state is a curl.** -/
theorem IsAlternating.exists_turning_smoothedSum {R : Type*} [CommRing R]
    (halt : D.IsAlternating) {v : D.Crossing}
    (h : D.dartCircle (fun _ => false) (v, 0) = D.dartCircle (fun _ => false) (v, 2)) :
    ∃ τ, IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ ∧
      ∀ (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ), (η : R) ^ 4 = -(A : R) ^ 2 →
        φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R) →
        D.vertexSum η A φ τ N = ((η ^ (-4 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : Rˣ) : R) *
          (D.smoothedSum η A φ N τ v * loopWeight η N ^ D.loops) := by
  obtain ⟨i, hi, hF⟩ := halt.exists_isOver_sameCycle_of_dartCircle_eq h
  obtain ⟨τ, hτ, houter⟩ := D.exists_isTurning_outer (v, i)
  have hne := halt.not_sameCycle_add_one (v, i)
  refine ⟨τ, hτ, fun η A φ N hη hq => ?_⟩
  rw [vertexSum, ← mul_assoc]
  refine congrArg (· * _) ?_
  by_cases hk : D.edge (v, i) = (v, i + 1)
  · have hfix : (D.rotPerm * D.edgePerm) (v, i + 1) = (v, i + 1) := by
      show D.rot (D.edge (v, i + 1)) = _
      rw [← hk, D.edge_edge]
      exact hk.symm
    have hpiece : (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm)
        (v, i + 1) (v, i) :=
      Setoid.symm' _ (le_sup_left (a := Perm.SameCycle.setoid D.rotPerm)
        (show D.rotPerm.SameCycle (v, i) (v, i + 1) from ⟨1, by rw [zpow_one]; rfl⟩))
    have hcyc : ∀ g : D.Dart → ℤ, cycleSum (D.rotPerm * D.edgePerm) g (v, i + 1) = g (v, i + 1) :=
      fun g => by
        rw [cycleSum]
        refine sum_eq_single_of_mem _ (by simp [Perm.SameCycle.refl]) fun y hy hyne => ?_
        exact absurd ((Perm.SameCycle.eq_of_left (mem_filter.1 hy).2 hfix).symm) hyne
    have h4 := (hτ.face (v, i + 1)).resolve_left fun h4 =>
      hne (hτ.sameCycle_of_eq_four hpiece h4 houter).symm
    rw [hcyc, stepTurn] at h4
    have h3 : τ (v, i) = 3 := by
      have := hτ.odd (v, i)
      rw [show D.edgePerm (v, i) = D.edge (v, i) from rfl, hk] at this
      omega
    exact sum_vertexWeight_eq_smoothedSum_of_loop hη hq hi hk h3 hτ.odd
  · refine sum_vertexWeight_eq_smoothedSum hη hq hi notMem_sideCrossings
      (isTwoEnded_sideCrossings hF hk) rfl rfl hτ.odd
      (contractible_sideCrossings φ N _ hF hk hη hq hτ houter hne (fun d hu hw => ?_) ?_ ?_)
    · exact if_neg (not_or.2 ⟨hu, hw⟩)
    · exact if_pos (Or.inl rfl)
    · exact if_pos (Or.inr rfl)

/-- **Removing a curl keeps the normalisation of the decorated bracket.** -/
theorem IsAlternating.topNormalised_decoratedBracket_resolve (halt : D.IsAlternating)
    {v : D.Crossing}
    (h : D.dartCircle (fun _ => false) (v, 0) = D.dartCircle (fun _ => false) (v, 2)) (N : ℕ) :
    LinkPoly.topNormalised (LinkPoly.decoratedBracket D N) =
      LinkPoly.topNormalised (LinkPoly.decoratedBracket (D.resolve v false) N) := by
  obtain ⟨τ, hτ, hτs⟩ := halt.exists_turning_smoothedSum (R := LaurentSeries ℂ) h
  obtain ⟨η, A, φ, hη, hφ, hApow, -⟩ := LinkPoly.exists_turn_data
  have hev : ∀ (E : PD), LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A
      (LinkPoly.decoratedBracket E N) =
        LinkPoly.multiBracketAt A E fun _ => Polynomial.Chebyshev.S (LaurentSeries ℂ) (N : ℤ) := by
    intro E
    rw [LinkPoly.decoratedBracket, LinkPoly.eval₂_multiBracket]
    simp only [Polynomial.Chebyshev.map_S]
  set g := LinkPoly.decoratedBracket (D.resolve v false) N with hg
  have hη' : (η : LaurentSeries ℂ) ^ 4 = -(A : LaurentSeries ℂ) ^ 2 := by
    simpa using congrArg Units.val hη
  have hunit : ((η ^ (-4 * (N : ℤ)) * A ^ (-((N : ℤ) ^ 2)) : (LaurentSeries ℂ)ˣ) :
      LaurentSeries ℂ) = LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A
        (LaurentPolynomial.C (((-1) ^ N : ℤˣ) : ℤ) * T (-((N : ℤ) ^ 2 + 2 * N))) := by
    have hv := LinkPoly.val_zpow_mul_zpow_eq η A hη (-((N : ℤ) ^ 2 + 2 * N)) N
    rw [show -((N : ℤ) ^ 2 + 2 * N) + 2 * N = -((N : ℤ) ^ 2) by ring] at hv
    have he : η ^ (-4 * (N : ℤ)) * (A ^ (-((N : ℤ) ^ 2 + 2 * N)) * η ^ (4 * (N : ℤ))) =
        A ^ (-((N : ℤ) ^ 2 + 2 * N)) := by
      rw [mul_comm (A ^ (-((N : ℤ) ^ 2 + 2 * N))), ← mul_assoc, ← zpow_add,
        show -4 * (N : ℤ) + 4 * N = 0 by ring, zpow_zero, one_mul]
    have he' := congrArg Units.val he
    rw [Units.val_mul, hv] at he'
    rw [eval₂_C_mul_T, eq_intCast, Units.val_mul, ← he']
    rcases Int.units_eq_one_or ((-1) ^ N : ℤˣ) with e | e <;> rw [e] <;> push_cast <;> ring
  have hfg : LinkPoly.decoratedBracket D N =
      LaurentPolynomial.C (((-1) ^ N : ℤˣ) : ℤ) * T (-((N : ℤ) ^ 2 + 2 * N)) * g := by
    refine LaurentPolynomial.ext fun k => ?_
    have key : LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A
        (LinkPoly.decoratedBracket D N) = LaurentPolynomial.eval₂ (Int.castRingHom _) A
          (LaurentPolynomial.C (((-1) ^ N : ℤˣ) : ℤ) * T (-((N : ℤ) ^ 2 + 2 * N)) * g) := by
      rw [map_mul, ← hunit, hg, hev, hev, D.multiBracketAt_chebyshevS_eq_vertexSum hη hφ hτ N,
        (D.resolve v false).multiBracketAt_chebyshevS_eq_vertexSum hη hφ
          (D.isTurning_resolveTurn v hτ) N, D.vertexSum_resolve v η A φ hτ N,
        hτs η A φ N hη' hφ]
    have hk := congrArg (fun z : LaurentSeries ℂ => z.coeff (-2 * k)) key
    simp only [LinkPoly.coeff_eval₂_single_neg_two A hApow] at hk
    exact_mod_cast hk
  rw [hfg, LinkPoly.topNormalised_C_mul_T_mul]

/-- **An alternating code has the normalisations of an alternating `A`-adequate code**, which
has a component if it has one. -/
theorem IsAlternating.exists_isAAdequate_topNormalised_eq (halt : D.IsAlternating)
    (hc : 0 < D.numCrossings ∨ 0 < D.loops) :
    ∃ (D₁ : PD) (_ : D₁.Orientation), D₁.IsAlternating ∧ D₁.IsAAdequate ∧
      (0 < D₁.numCrossings ∨ 0 < D₁.loops) ∧
      ∀ N, LinkPoly.topNormalised (LinkPoly.decoratedBracket D N) =
        LinkPoly.topNormalised (LinkPoly.decoratedBracket D₁ N) := by
  induction hn : D.numCrossings using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hA : D.IsAAdequate
    · obtain ⟨o⟩ := D.exists_orientation
      exact ⟨D, o, halt, hA, hc, fun _ => rfl⟩
    rw [IsAAdequate, stateGraph_loopless_iff] at hA
    push Not at hA
    obtain ⟨v, hv⟩ := hA
    have hcard := numCrossings_resolve_add_one D v false
    have hpl := halt.numPieces_add_loops_resolve_false hv
    have hpos : D.numPieces ≠ 0 := by
      have : Nonempty D.Crossing := ⟨v⟩
      rw [numPieces, Ne, Finset.card_eq_zero, Finset.image_eq_empty]
      exact Finset.univ_nonempty.ne_empty
    have hc' : 0 < (D.resolve v false).numCrossings ∨ 0 < (D.resolve v false).loops := by
      by_contra hcon
      push Not at hcon
      have : (D.resolve v false).numPieces = 0 := by
        have : IsEmpty (D.resolve v false).Crossing :=
          ⟨fun c => absurd c.isLt (by omega)⟩
        rw [numPieces, Finset.card_eq_zero, Finset.image_eq_empty, Finset.univ_eq_empty]
      omega
    obtain ⟨D₁, o₁, h₁, h₂, h₃, h₄⟩ := ih _ (by omega) (halt.resolve v false) hc' rfl
    exact ⟨D₁, o₁, h₁, h₂, h₃, fun N =>
      (halt.topNormalised_decoratedBracket_resolve hv N).trans (h₄ N)⟩

end PD

end Diagram

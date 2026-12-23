/-
The series `λ(x, y; r)` as the exponential of the Baker–Campbell–Hausdorff series.
-/
import Canon.Lemmas.FiniteTypeFoundations.Join.KernelPieces
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHLowDegree
import Canon.Lemmas.Jacobi.Forest.SymmetrizedExponential
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.StrandChord.Cabling

/-!
# The series `λ(x, y; r)` and the Baker–Campbell–Hausdorff series

The series `λ(x, y; r)` is the exponential of the Baker–Campbell–Hausdorff series of `x` and `y`,
whose commutators are written as trees with root `r`.

## Main results

* `FiniteTypeFoundations.bchSeries_eq_exp`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteTypeFoundations

open Jacobi TangleSpace TangleDiagram

/-- The root is none of the two letters. -/
theorem two_ne_castSucc (i : Fin 2) : (2 : Colour 3) ≠ i.castSucc := by
  fin_cases i <;> decide

/-- A chord to the interval is a strut. -/
theorem of_strandChord_castSucc (i : Fin 2) :
    of ℚ lineKinds (SmallDiagram.strandChord i.castSucc 2) =
      of ℚ lineKinds (struts 2 i.castSucc (two_ne_castSucc i) 1) := by
  refine of_iso (Iso.of_pair (Equiv.refl Empty)
    ((Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) ?_
    fun s => SiteKind.SameLegs.of_eq _ ?_)
  · rintro (⟨v, _⟩ | l | l)
    · exact v.elim
    · fin_cases l
      rfl
    · fin_cases l
      rfl
  · fin_cases i <;> fin_cases s <;> rfl

/-- The struts from the interval have degree one. -/
theorem of_struts_mem_degreePart (i : Fin 2) :
    of ℚ lineKinds (struts 2 i.castSucc (two_ne_castSucc i) 1) ∈ degreePart ℚ lineKinds 1 := by
  rw [← of_strandChord_castSucc, ← pow_one (of ℚ lineKinds _), ← chordPower_eq_pow]
  exact chordPower_mem_degreePart _ 1

/-- The series on the interval is the product of the exponentials of the two chords. -/
theorem component_exp_mul_exp (n : ℕ) {x y : degreePart ℚ lineKinds 1}
    (hx : (x : TangleSpace ℚ lineKinds) = of ℚ lineKinds (SmallDiagram.strandChord 0 2))
    (hy : (y : TangleSpace ℚ lineKinds) = of ℚ lineKinds (SmallDiagram.strandChord 1 2)) :
    GradedCompletion.component _ n (GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 x) *
      GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 y)) = lineExponential n := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    GradedCompletion.component _ i (GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 x)) *
      GradedCompletion.component _ j (GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 y))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GradedCompletion.component_exp_ofHomogeneous_one,
    GradedCompletion.component_exp_ofHomogeneous_one, hx, hy, ← chordPower_eq_pow,
    ← chordPower_eq_pow, smul_mul_smul_comm, Nat.cast_mul, mul_inv]
  rfl

/-- **The series `λ(x, y; r)` is the exponential of the Baker–Campbell–Hausdorff series.** Let `T`
write the Lie monomials in `x` and `y` as binary trees with root `r`, whose leaves carry the colours
of the letters, and let `Λ` be the value of `T` at the series `log (exp x * exp y)`, a series of Lie
polynomials. Then `λ(x, y; r)` is the exponential of `Λ` for the disjoint union. -/
theorem bchSeries_eq_exp :
    ∃ (T : FreeLieAlgebra ℚ (Fin 2) →ₗ[ℚ] TangleSpace ℚ (colourKinds 3))
      (Λ : GradedCompletion (degreePart ℚ (colourKinds 3))),
      (∀ m, T (FreeLieAlgebra.monomial ℚ (Fin 2) m) =
        of ℚ (colourKinds 3) ((RootedDiagram.ofMagma Fin.castSucc m).place 2)) ∧
      (∀ n, ∃ w, FreeLieAlgebra.toFreeAlgebra ℚ (Fin 2) w =
          GradedCompletion.component _ n (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1)) ∧
        GradedCompletion.component _ n Λ = T w) ∧
      bchSeries = GradedCompletion.exp Λ := by
  have := Fact.mk (colourKinds_free 3)
  have h : ∀ s ∈ [(2 : Colour 3)], colourKinds 3 s = SiteKind.asterisk ∧
      lineKinds s = SiteKind.interval := fun s hs => by
    obtain rfl := List.mem_singleton.1 hs
    exact ⟨rfl, Function.update_self _ _ _⟩
  have hκ : ∀ t, t ∉ [(2 : Colour 3)] → lineKinds t = colourKinds 3 t := fun t ht =>
    Function.update_of_ne (fun e => ht (by simp [e])) _ _
  have hc : ∀ i : Fin 2, lineKinds i.castSucc = SiteKind.asterisk := fun i =>
    Function.update_of_ne (two_ne_castSucc i).symm _ _
  have hC : KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1) ∈ KV.lie ℚ (Fin 2) :=
    KV.ch_mem_lie (KV.gen_mem_lie 0) (KV.gen_mem_lie 1)
  choose w hw using fun n => Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hC n)
  -- the value of the series at the chords
  have hφ := FreeAlgebra.lift_mem_of_mem_gradedPart (R := ℚ) (𝒜 := degreePart ℚ lineKinds)
    of_struts_mem_degreePart
  have hgen : ∀ i, GradedCompletion.map _ hφ (KV.Ass.gen i) =
      GradedCompletion.ofHomogeneous _ 1 ⟨_, of_struts_mem_degreePart i⟩ := fun i =>
    GradedCompletion.ext fun n => by
      have e : GradedCompletion.component _ n (KV.Ass.gen i) =
          if n = 1 then FreeAlgebra.ι ℚ i else 0 := PowerSeries.coeff_monomial ..
      rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous, e]
      split_ifs
      · exact FreeAlgebra.lift_ι_apply ..
      · exact map_zero _
  let Y := GradedCompletion.map _ hφ (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))
  have hY : ∀ n, GradedCompletion.component _ n Y =
      strutLie ℚ lineKinds Fin.castSucc 2 two_ne_castSucc (w n) := fun n => by
    rw [GradedCompletion.component_map, ← hw]
    rfl
  refine ⟨lineEquiv.symm.toLinearMap ∘ₗ strutLie ℚ lineKinds Fin.castSucc 2 two_ne_castSucc,
    GradedCompletion.mk _ fun n => ⟨lineEquiv.symm (GradedCompletion.component _ n Y),
      lineEquiv_symm_mem_degreePart (GradedCompletion.component_mem n Y)⟩, fun m => ?_, fun n =>
    ⟨w n, hw n, (GradedCompletion.component_mk ..).trans (congrArg lineEquiv.symm (hY n))⟩, ?_⟩
  · refine (LinearEquiv.symm_apply_eq _).2 ((BCHLowDegree.lineEquiv_of _ ?_).trans
      (of_place_ofMagma lineKinds Fin.castSucc (h 2 (by simp)).2 hc two_ne_castSucc m)).symm
    rw [TangleDiagram.numLegs, RootedDiagram.place_legs_self _
      (RootedDiagram.ofMagma_legs_some_eq_nil _ (fun i => (two_ne_castSucc i).symm) m)]
    exact le_rfl
  · refine GradedCompletion.ext fun n => BCHLowDegree.component_eq n _
      ((symmetrization_component_exp h hκ hc two_ne_castSucc (fun n => ?_) hY n).trans ?_)
    · exact (congrArg lineEquiv (GradedCompletion.component_mk ..)).trans
        ((lineEquiv.apply_symm_apply _).trans (hY n))
    · rw [← GradedCompletion.map_exp, KV.exp_ch, map_mul, GradedCompletion.map_exp,
        GradedCompletion.map_exp, hgen, hgen]
      exact component_exp_mul_exp n (of_strandChord_castSucc 0).symm
        (of_strandChord_castSucc 1).symm

end FiniteTypeFoundations

end

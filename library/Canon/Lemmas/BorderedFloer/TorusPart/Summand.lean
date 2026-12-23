import Canon.Lemmas.BorderedFloer.TorusPart.Algebra

/-!
# The torus algebra is a summand of the algebra of the torus circle

The algebra `A(Z)` of a pointed matched circle `Z` of the torus is the product of three algebras, by
the number of strands.  The one with one strand, which is `A(Z, 0)`, is the torus algebra.

## Main results

* `BorderedFloer.TorusPart.exists_algHom_torusAlgebra`
-/

open Finset

namespace BorderedFloer.TorusPart

open Strand MatchedAlgebra AnalyticDiagramTest

/-- The idempotents of one pair keep, from the left, the diagrams with one strand. -/
theorem sum_idempotent_mul_apply {k : ℕ} {Z : PointedMatchedCircle k} (a : MatchedAlgebra Z)
    (f : Strand (4 * k)) : ((∑ i, idempotent Z {i}) * a).toStrands f =
      if f.source.card = 1 then a.toStrands f else 0 := by
  let ev : MatchedAlgebra Z →+ ZMod 2 :=
    { toFun := fun a => a.toStrands f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  by_cases ha : a.toStrands f = 0
  · rw [ha, ite_self, sum_mul]
    exact (map_sum ev _ _).trans (sum_eq_zero fun i _ => (idempotent_mul_apply a _ f).trans (by
      rw [ha, ite_self]))
  rw [← card_image_iff.2 (a.isMatched.1 f ha).1, sum_mul]
  refine (map_sum ev _ _).trans ((sum_congr rfl fun i _ => idempotent_mul_apply a {i} f).trans ?_)
  split_ifs with h
  · obtain ⟨i, hi⟩ := card_eq_one.1 h
    simp [hi]
  · exact sum_eq_zero fun i _ => if_neg fun e => h (by rw [e, card_singleton])

/-- A diagram that starts at one point has one strand. -/
theorem exists_eq_oneStrand {n : ℕ} {f : Strand n} (h : f.source.card = 1) :
    ∃ i j, i ≤ j ∧ f = oneStrand i j := by
  obtain ⟨i, hi⟩ := card_eq_one.1 h
  obtain ⟨j, hj⟩ := mem_source.1 (hi ▸ mem_singleton_self i)
  refine ⟨i, j, f.le hj, Strand.ext fun m => ?_⟩
  by_cases hm : m = i
  · rw [hm, hj, oneStrand_apply, if_pos ⟨rfl, f.le hj⟩]
  · rw [oneStrand_apply, if_neg fun e => hm e.1]
    exact Option.eq_none_iff_forall_ne_some.2 fun l hl =>
      hm (mem_singleton.1 (hi ▸ mem_source.2 ⟨l, hl⟩))

/-- **The torus algebra is the summand `A(Z, 0)`** of the algebra of a pointed matched circle `Z` of
the torus.  A homomorphism from `A(Z)` onto `BorderedFloer.TorusAlgebra` kills just the elements
without terms of one strand, among them all boundaries.  It carries the idempotents of the two pairs
to `ι₀` and `ι₁` and the chords between neighbours to `ρ₁`, `ρ₂` and `ρ₃`. -/
theorem exists_algHom_torusAlgebra {Z : PointedMatchedCircle 1}
    (hZ : Z.matching = ![(1 : Fin 2), 0, 1, 0]) :
    ∃ f : MatchedAlgebra Z →ₐ[ZMod 2] TorusAlgebra, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ (∑ i, idempotent Z {i}) * a = 0) ∧ (∀ a, f (differential a) = 0) ∧
      f (idempotent Z {1}) = TorusAlgebra.ι 0 ∧ f (idempotent Z {0}) = TorusAlgebra.ι 1 ∧
      f (chordElement Z {((0 : Fin 4), 1)}) = TorusAlgebra.ρ {1} ∧
      f (chordElement Z {((1 : Fin 4), 2)}) = TorusAlgebra.ρ {2} ∧
      f (chordElement Z {((2 : Fin 4), 3)}) = TorusAlgebra.ρ {3} := by
  obtain rfl : Z = torusCircle.reverse := PointedMatchedCircle.ext (hZ.trans (by decide))
  have h0 := (algebraPart_idempotent {1}).trans (if_pos rfl)
  have h1 := (algebraPart_idempotent {0}).trans ((if_neg (by decide)).trans (if_pos rfl))
  have h2 : algebraPart (chordElement torusCircle.reverse {((0 : Fin 4), 1)}) =
      TorusAlgebra.ρ {1} := algebraPart_chordElement (c := ((2 : Fin 4), 3)) (by decide)
  have h3 : algebraPart (chordElement torusCircle.reverse {((1 : Fin 4), 2)}) =
      TorusAlgebra.ρ {2} := algebraPart_chordElement (c := ((1 : Fin 4), 2)) (by decide)
  have h4 : algebraPart (chordElement torusCircle.reverse {((2 : Fin 4), 3)}) =
      TorusAlgebra.ρ {3} := algebraPart_chordElement (c := ((0 : Fin 4), 1)) (by decide)
  refine ⟨algebraPart, fun x => ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩, algebraPart_differential,
    h0, h1, h2, h3, h4⟩
  · have key : ∀ x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ : ZMod 2,
        x₀ • TorusAlgebra.ι 0 + x₁ • TorusAlgebra.ι 1 + y₁ • TorusAlgebra.ρ {1} +
          y₂ • TorusAlgebra.ρ {2} + y₃ • TorusAlgebra.ρ {3} +
          y₁₂ • (TorusAlgebra.ρ {1} * TorusAlgebra.ρ {2}) +
          y₂₃ • (TorusAlgebra.ρ {2} * TorusAlgebra.ρ {3}) +
          y₁₂₃ • (TorusAlgebra.ρ {1} * TorusAlgebra.ρ {2} * TorusAlgebra.ρ {3}) =
        TorusAlgebra.ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ := by
      decide +kernel
    rw [← TorusAlgebra.ofCoeffs_coeff x, ← key, ← h0, ← h1, ← h2, ← h3, ← h4]
    simp only [← map_smul, ← map_mul, ← map_add]
    exact ⟨_, rfl⟩
  · refine toStrands_injective (StrandsAlgebra.ext fun f => ?_)
    rw [sum_idempotent_mul_apply]
    refine ite_eq_right_iff.2 fun hf => ?_
    obtain ⟨i, j, hij, rfl⟩ := exists_eq_oneStrand hf
    have := congrFun (congrFun (congrArg Subtype.val h) i) j
    rwa [algebraPart_apply, if_pos hij] at this
  · refine Subtype.ext (Matrix.ext fun i j => ite_eq_right_iff.2 fun hij => ?_)
    have := sum_idempotent_mul_apply a (oneStrand i j)
    rw [h, if_pos (by rw [source_oneStrand hij, card_singleton])] at this
    exact this.symm

end BorderedFloer.TorusPart

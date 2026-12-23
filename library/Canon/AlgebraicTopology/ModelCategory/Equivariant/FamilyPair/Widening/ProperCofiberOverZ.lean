import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair

open CategoryTheory HomotopicalAlgebra

namespace FamilyPair.Widening.ProperCofiberOverZ

/-- The integers, written multiplicatively and discrete, acting on themselves by translation. -/
def regularZ : ContAction TopCat.{0} (Multiplicative ℤ) :=
  ⟨⟨TopCat.of (Multiplicative ℤ),
    { toFun := fun g =>
        TopCat.ofHom ⟨fun x : Multiplicative ℤ => g * x, continuous_of_discreteTopology⟩,
      map_one' := TopCat.ext fun x => one_mul (x : Multiplicative ℤ),
      map_mul' := fun g h => TopCat.ext fun x => mul_assoc g h (x : Multiplicative ℤ) }⟩,
    (Action.isContinuous_def _).2
      (show Continuous fun p : Multiplicative ℤ × Multiplicative ℤ => p.1 * p.2 from
        continuous_of_discreteTopology)⟩

/-- The integers are locally compact, as the definition asks, and not a compact Lie group, as the
source asks: a compact discrete group is finite. -/
theorem locallyCompact_and_not_isCompactLieGroup_int :
    LocallyCompactSpace (Multiplicative ℤ) ∧ ¬ IsCompactLieGroup (Multiplicative ℤ) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have := h.1
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  exact not_finite (Multiplicative ℤ)

/-- The integers acting on themselves by translation are a proper universal space, under the
homotopical structure on spaces written out in the statement (every map a weak equivalence, no map
a fibration: a degenerate structure; the definition makes weak contractibility relative to the
ambient structure). The space has no fixed point. -/
theorem isProperUniversalSpace_regularZ :
    (letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
     letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
     ContAction.IsProperUniversalSpace regularZ) := by
  refine ⟨⟨fun X Y p hp _ => ?_, fun _ _ => trivial⟩,
    fun (x : Multiplicative ℤ) => ⟨Multiplicative.ofAdd 1, ?_⟩⟩
  · exact (hp.1 ⟨⊥, isClosed_discrete _⟩ fun h => bot_ne_top (le_bot_iff.1 h).symm).elim
  · intro h
    change Multiplicative.ofAdd (1 : ℤ) * x = x at h
    exact absurd (mul_right_cancel (h.trans (one_mul x).symm)) (by decide)

/-- `ẼP_ℤ` evaluated: its basepoint (the pole at height `1`) and its second pole (height `0`)
are distinct points. -/
theorem properCofiber_regularZ_pt_ne_pole :
    (letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
     letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
     ContAction.Based.pt (ContAction.properCofiber regularZ isProperUniversalSpace_regularZ) ≠
       ContAction.properCofiber.pole regularZ isProperUniversalSpace_regularZ) := by
  intro h
  have := congrArg (fun z => ((Quot.lift
      (Sum.elim (fun p : Multiplicative ℤ × unitInterval => p.2)
        fun e : Bool => if e then (1 : unitInterval) else 0)
        (by rintro _ _ ⟨x, e, rfl, rfl⟩; rfl) z : unitInterval) : ℝ)) h
  change ((1 : unitInterval) : ℝ) = ((0 : unitInterval) : ℝ) at this
  exact one_ne_zero (α := ℝ) this

/-- `ẼP_ℤ` evaluated: the generator of the integers moves the point `[(e, t)]` of the open
cylinder to `[(g, t)]`, a different point, for every height `t` strictly between `0` and `1`: the
action on `ẼP_ℤ` is not trivial. -/
theorem properCofiber_regularZ_generator_moves (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    (letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊤⟩
     letI : CategoryWithFibrations TopCat.{0} := ⟨⊥⟩
     TopCat.Hom.hom
        ((ContAction.properCofiber regularZ isProperUniversalSpace_regularZ).right.obj.ρ
          (Multiplicative.ofAdd 1))
        (Quot.mk _ (.inl ((1 : Multiplicative ℤ), t))) ≠
      Quot.mk _ (.inl ((1 : Multiplicative ℤ), t))) := by
  intro h
  have := congrArg (Quot.lift (Sum.elim
      (fun p : Multiplicative ℤ × unitInterval =>
        (p.2 : ℝ) * (1 - (p.2 : ℝ)) * ((Multiplicative.toAdd p.1 : ℤ) : ℝ))
      fun _ : Bool => (0 : ℝ))
        (by
          rintro _ _ ⟨x, e, rfl, rfl⟩
          cases e
          · show ((0 : unitInterval) : ℝ) * (1 - ((0 : unitInterval) : ℝ)) * _ = 0
            simp
          · show ((1 : unitInterval) : ℝ) * (1 - ((1 : unitInterval) : ℝ)) * _ = 0
            simp)) h
  change (t : ℝ) * (1 - (t : ℝ)) *
      ((Multiplicative.toAdd (Multiplicative.ofAdd 1 * 1 : Multiplicative ℤ) : ℤ) : ℝ) =
    (t : ℝ) * (1 - (t : ℝ)) * ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) at this
  have h0 : (t : ℝ) ≠ 0 := unitInterval.coe_ne_zero.2 ht0
  have h1 : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm (unitInterval.coe_ne_one.2 ht1))
  simp [h0, h1] at this

end FamilyPair.Widening.ProperCofiberOverZ

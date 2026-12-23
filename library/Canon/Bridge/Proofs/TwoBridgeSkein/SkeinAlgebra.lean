/-
The skein algebra of the group of a two-bridge knot as a module over the trace of a meridian.
-/
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Bridge.Proofs.TwoBridgeSkein.Divisibility
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Isomorphism

/-!
# The skein algebra of a two-bridge knot group

The skein algebra of a group maps injectively into its universal character ring, so for a group
with a two-bridge pair `a, b` it has no nilpotents and an element of it is zero once it vanishes
at every representation. Hence no nonzero polynomial in `[a]` is a zero divisor, and for `c`
commuting with `a` the difference `[a c] - [a c⁻¹]` is a multiple of `[a] ^ 2 - 4`.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.eq_zero_of_forall_traceHom`
* `CharacterVariety.GroupSkeinAlgebra.eq_zero_of_aeval_mul`
* `CharacterVariety.GroupSkeinAlgebra.exists_sq_sub_four_mul_eq`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace CharacterVariety.GroupSkeinAlgebra

variable {G : Type} [Group G]

/-- The homomorphism to the universal character ring, `[g] ↦` the trace at `g`, is injective. -/
theorem exists_toCharacterRing_injective (G : Type) [Group G] :
    ∃ f : GroupSkeinAlgebra ℂ G →ₐ[ℂ] Canon.CharacterVariety.characterRing G,
      Function.Injective f ∧ ∀ g, f (of ℂ g) = Canon.CharacterVariety.traceElement G g := by
  open Canon.CharacterVariety.GroupSkein in
  let φ : GroupSkeinAlgebra ℂ G →ₐ[ℂ] Canon.GroupSkeinAlgebra ℂ G :=
    lift (Canon.GroupSkeinAlgebra.gen ℂ) gen_one (fun g h => mul_comm _ _) gen_mul_gen
  have hle : Ideal.span (Canon.groupSkeinRelations ℂ G) ≤ RingHom.ker
      (MvPolynomial.aeval (of ℂ : G → GroupSkeinAlgebra ℂ G) :
        MvPolynomial G ℂ →ₐ[ℂ] GroupSkeinAlgebra ℂ G) := by
    rw [Ideal.span_le]
    rintro r (rfl | ⟨⟨g, h⟩, rfl⟩)
    · simp [RingHom.mem_ker, of_one, map_ofNat]
    · simp [RingHom.mem_ker, of_mul_of]
  let ψ : Canon.GroupSkeinAlgebra ℂ G →ₐ[ℂ] GroupSkeinAlgebra ℂ G :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (of ℂ)) fun r hr => hle hr
  have hψφ : ψ.comp φ = AlgHom.id ℂ _ := algHom_ext fun g => by
    rw [AlgHom.comp_apply, lift_of]
    exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (MvPolynomial.aeval_X _ g)
  refine ⟨(Canon.CharacterVariety.GroupSkein.toCharacterRing G).comp φ, ?_, fun g => ?_⟩
  · exact Canon.CharacterVariety.GroupSkein.toCharacterRing_bijective.1.comp
      (Function.LeftInverse.injective (g := ψ) fun z => DFunLike.congr_fun hψφ z)
  · rw [AlgHom.comp_apply, lift_of, Canon.CharacterVariety.GroupSkein.toCharacterRing_gen]

variable {l : List ℤ} {a b : G} (h : Canon.CharacterVariety.IsTwoBridgePair l a b)
  (hd : Odd (Canon.continuedFractionPair l).2)

include h

/-- The classes of the first generator and of the product generate the skein algebra. -/
theorem exists_aevalAeval_eq (z : GroupSkeinAlgebra ℂ G) :
    ∃ p : ℂ[X][X], aevalAeval (of ℂ a) (of ℂ (a * b)) p = z := by
  obtain ⟨f, hf, hfof⟩ := exists_toCharacterRing_injective G
  obtain ⟨p, hp⟩ := h.aevalAeval_traceElement_surjective (f z)
  refine ⟨p, hf ?_⟩
  rw [← hp, ← AlgHom.comp_apply]
  congr 1
  exact algHom_ext' (Polynomial.algHom_ext (by simp [hfof])) (by simp [hfof])

omit h in
/-- The value of a polynomial in two classes at a representation. -/
theorem traceHom_aevalAeval (ρ : G →* SL(2, ℂ)) (g g' : G) (p : ℂ[X][X]) :
    traceHom (R := ℂ) ρ (aevalAeval (of ℂ g) (of ℂ g') p) =
      p.evalEval (ρ g).1.trace (ρ g').1.trace := by
  rw [← AlgHom.comp_apply, ← coe_aevalAeval_eq_evalEval]
  congr 1
  exact Polynomial.algHom_ext' (Polynomial.algHom_ext (by simp)) (by simp)

include hd

/-- An element of the skein algebra of a two-bridge knot group that vanishes at every
representation is zero. -/
theorem eq_zero_of_forall_traceHom {z : GroupSkeinAlgebra ℂ G}
    (hz : ∀ ρ : G →* SL(2, ℂ), traceHom (R := ℂ) ρ z = 0) : z = 0 := by
  obtain ⟨f, hf, hfof⟩ := exists_toCharacterRing_injective G
  obtain ⟨p, rfl⟩ := exists_aevalAeval_eq h z
  open Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety in
  obtain ⟨m, -, hG⟩ := exists_slopes_endTraces l
  open Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety in
  have hs := (hG _ isTwistStable_isSlopeTrace hasSlopes_base).1
  obtain ⟨Φ, hΦ⟩ := Canon.CharacterVariety.exists_squareRoot hs hd
  refine hf ?_
  rw [map_zero, ← (h.aevalAeval_eq_zero_iff hd hs hΦ p).2 fun ρ => by
    rw [← traceHom_aevalAeval, hz], ← AlgHom.comp_apply]
  congr 1
  exact algHom_ext' (Polynomial.algHom_ext (by simp [hfof])) (by simp [hfof])

/-- No nonzero polynomial in the class of the first generator is a zero divisor. -/
theorem eq_zero_of_aeval_mul {q : ℂ[X]} (hq : q ≠ 0) {z : GroupSkeinAlgebra ℂ G}
    (hz : aeval (of ℂ a) q * z = 0) : z = 0 := by
  obtain ⟨p, rfl⟩ := exists_aevalAeval_eq h z
  refine eq_zero_of_forall_traceHom h hd fun ρ => ?_
  rw [traceHom_aevalAeval]
  refine h.evalEval_eq_zero_of_mul hd hq (fun σ => ?_) ρ
  have := congrArg (traceHom (R := ℂ) σ) hz
  rwa [map_mul, map_zero, traceHom_aevalAeval, ← aeval_algHom_apply, traceHom_of,
    coe_aeval_eq_eval] at this

/-- For an element `c` that commutes with the first generator, `[a c] - [a c⁻¹]` is a multiple
of `[a] ^ 2 - 4`. -/
theorem exists_sq_sub_four_mul_eq {c : G} (hc : Commute a c) :
    ∃ z : GroupSkeinAlgebra ℂ G, (of ℂ a ^ 2 - 4) * z = of ℂ (a * c) - of ℂ (a * c⁻¹) := by
  obtain ⟨P, hP⟩ := h.exists_trace_sub_eq hd hc
  refine ⟨aevalAeval (of ℂ a) (of ℂ (a * b)) P, ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_traceHom h hd fun ρ => ?_
  rw [map_sub, map_mul, map_sub, map_sub, map_pow, map_ofNat, traceHom_aevalAeval, traceHom_of,
    traceHom_of, traceHom_of, hP, sub_self]

end CharacterVariety.GroupSkeinAlgebra

end

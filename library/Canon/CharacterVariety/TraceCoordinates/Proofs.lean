import Canon.CharacterVariety.TraceCoordinates.Statements
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.CharacterVariety.TraceCoordinateRing

/-!
# Proof of the trace-coordinate realisation of the character variety

Both the trace coordinates of a representation and its point of the character variety
determine, and are determined by, its character; the set of trace coordinates is algebraic
because characters are recognised by the trace identity.
-/

namespace CharacterVariety

/-- Let `a 0, …, a (n-1)` generate the group `G`.  The set `X` of trace coordinates of the
representations of `G` in `SL₂(ℂ)` is an algebraic subset of the affine space with
coordinates indexed by the nonempty subsets of `Fin n`; there is a bijection from it onto
the set of points of the character variety of `G` that sends the trace coordinates of each
representation `ρ` to the point determined by `ρ`; and it is an isomorphism of varieties: the
coordinate ring of `X`, polynomials modulo those vanishing on `X`, is isomorphic as a `ℂ`-algebra
to the invariant regular functions, the class of `p` going to `ρ ↦ p` at the trace coordinates
of `ρ`.

Route: the source gives no proof and refers to Culler and Shalen, whose Proposition 1.4.1 (the
character at any element is a polynomial in the trace coordinates) is
`exists_mvPolynomial_character_eq`.  Departures from Culler and Shalen: the set of trace
coordinates is shown to be algebraic through Helling's theorem `exists_rep_of_traceIdentity`
(a function satisfying the trace identity is a character), in
`isAlgebraicSet_range_traceCoordinates`, instead of their Corollary 1.4.5; and the
identification with the points of the character variety, for which the source cites Culler and
Shalen, rests on the first fundamental theorem of invariant theory for `SL₂(ℂ)` acting by
conjugation, `mem_adjoin_trace_of_conj_invariant` (invariant regular functions are polynomials
in traces, proved by Cayley's omega process), through `Point.ofRep_eq_ofRep_iff_character_eq`;
the same theorem gives the isomorphism of coordinate rings, through
`mem_invariantRing_iff_exists_eval_traceCoordinates`. -/
theorem range_traceCoordinates_isAlgebraicSet_and_equiv_point_proved {G : Type*} [Group G] {n : ℕ}
    (a : Fin n → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    AffineVariety.IsAlgebraicSet (Set.range (traceCoordinates a)) ∧
      (∃ e : Set.range (traceCoordinates a) ≃ Point G,
        ∀ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
          e ⟨traceCoordinates a ρ, Set.mem_range_self ρ⟩ = Point.ofRep ρ) ∧
      ∃ φ : (MvPolynomial {I : Finset (Fin n) // I.Nonempty} ℂ ⧸
          MvPolynomial.vanishingIdeal ℂ (Set.range (traceCoordinates a))) ≃ₐ[ℂ] invariantRing G,
        ∀ p ρ, (φ (Ideal.Quotient.mk _ p)).1 ρ = MvPolynomial.eval (traceCoordinates a ρ) p := by
  refine ⟨isAlgebraicSet_range_traceCoordinates a ha, ?_, ?_⟩
  · have hp : Function.Surjective fun ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ =>
        (⟨traceCoordinates a ρ, Set.mem_range_self ρ⟩ : Set.range (traceCoordinates a)) :=
      fun ⟨_, ρ, hρ⟩ => ⟨ρ, Subtype.ext hρ⟩
    have hq : Function.Surjective (Point.ofRep (G := G)) := Quotient.mk_surjective
    exact hp.exists_equiv_of_eq_iff hq fun ρ η => by
      rw [Subtype.mk.injEq, traceCoordinates_eq_iff_character_eq a ha,
        Point.ofRep_eq_ofRep_iff_character_eq]
  let f : MvPolynomial {I : Finset (Fin n) // I.Nonempty} ℂ →ₐ[ℂ] invariantRing G :=
    (AlgHom.pi (R := ℂ) (A := fun _ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ => ℂ)
      fun ρ => MvPolynomial.aeval (traceCoordinates a ρ)).codRestrict _ fun p =>
        (mem_invariantRing_iff_exists_eval_traceCoordinates a ha _).2
          ⟨p, fun ρ => by simp⟩
  have hf : Function.Surjective f := fun g => by
    obtain ⟨p, hp⟩ := (mem_invariantRing_iff_exists_eval_traceCoordinates a ha g.1).1 g.2
    exact ⟨p, Subtype.ext (funext fun ρ => by simpa [f] using (hp ρ).symm)⟩
  have hk : MvPolynomial.vanishingIdeal ℂ (Set.range (traceCoordinates a)) = RingHom.ker f := by
    ext p
    simp only [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker, Set.forall_mem_range,
      Subtype.ext_iff, funext_iff]
    simp [f]
  refine ⟨(Ideal.quotientEquivAlgOfEq ℂ hk).trans (Ideal.quotientKerAlgEquivOfSurjective hf),
    fun p ρ => ?_⟩
  simp [f]

end CharacterVariety

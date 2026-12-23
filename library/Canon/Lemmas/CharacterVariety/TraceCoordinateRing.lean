import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.CharacterVariety.TraceCoordinates

/-!
# The trace coordinates identify the coordinate rings

If `a` generates `G`, composing with the trace coordinates is an isomorphism from the coordinate
ring of the set of trace coordinates, the functions on it that polynomials induce, onto the ring
of invariant regular functions, the coordinate ring of the character variety.

## Main results

* `CharacterVariety.mem_invariantRing_iff_exists_eval_traceCoordinates`
* `CharacterVariety.exists_algEquiv_invariantRing`
-/

namespace CharacterVariety

variable {G : Type*} [Group G] {n : ℕ} (a : Fin n → G)

/-- If `a` generates `G`, a function of the representation is an invariant regular function
exactly when it is a polynomial in the trace coordinates. -/
theorem mem_invariantRing_iff_exists_eval_traceCoordinates
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (f : (G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    f ∈ invariantRing G ↔ ∃ p : MvPolynomial {I : Finset (Fin n) // I.Nonempty} ℂ,
      ∀ ρ, f ρ = MvPolynomial.eval (traceCoordinates a ρ) p := by
  constructor
  · intro hf
    refine (Algebra.mem_adjoin_range_pi_iff (fun I ρ => traceCoordinates a ρ I) f).1 ?_
    rw [invariantRing_eq_adjoin_character] at hf
    refine Algebra.adjoin_le ?_ hf
    rintro _ ⟨g, rfl⟩
    exact (Algebra.mem_adjoin_range_pi_iff (fun I ρ => traceCoordinates a ρ I) _).2
      (exists_mvPolynomial_character_eq a ha g)
  · rintro ⟨p, hp⟩
    refine Algebra.adjoin_le ?_
      ((Algebra.mem_adjoin_range_pi_iff (fun I ρ => traceCoordinates a ρ I) f).2 ⟨p, hp⟩)
    rintro _ ⟨I, rfl⟩
    exact character_apply_mem_invariantRing _

/-- If `a` generates `G`, composing with the trace coordinates is an isomorphism of algebras
from the polynomial functions on the set of trace coordinates onto the invariant regular
functions. -/
theorem exists_algEquiv_invariantRing (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ e : Algebra.adjoin ℂ (Set.range fun (I : {I : Finset (Fin n) // I.Nonempty})
        (x : Set.range (traceCoordinates a)) => x.1 I) ≃ₐ[ℂ] invariantRing G,
      ∀ f ρ, (e f).1 ρ = f.1 ⟨traceCoordinates a ρ, Set.mem_range_self ρ⟩ := by
  set A := Algebra.adjoin ℂ (Set.range fun (I : {I : Finset (Fin n) // I.Nonempty})
    (x : Set.range (traceCoordinates a)) => x.1 I) with hA
  have hmem : ∀ f : A,
      (fun ρ => f.1 ⟨traceCoordinates a ρ, Set.mem_range_self ρ⟩) ∈ invariantRing G := by
    intro f
    obtain ⟨p, hp⟩ := (Algebra.mem_adjoin_range_pi_iff _ f.1).1 f.2
    exact (mem_invariantRing_iff_exists_eval_traceCoordinates a ha _).2 ⟨p, fun ρ => hp _⟩
  let φ : A →ₐ[ℂ] invariantRing G :=
    { toFun := fun f => ⟨_, hmem f⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨AlgEquiv.ofBijective φ ⟨fun f g h => ?_, fun g => ?_⟩, fun f ρ => rfl⟩
  · refine Subtype.ext (funext ?_)
    rintro ⟨_, ρ, rfl⟩
    exact congrFun (congrArg Subtype.val h) ρ
  · obtain ⟨p, hp⟩ := (mem_invariantRing_iff_exists_eval_traceCoordinates a ha g.1).1 g.2
    exact ⟨⟨fun x => MvPolynomial.eval x.1 p,
        (Algebra.mem_adjoin_range_pi_iff _ _).2 ⟨p, fun _ => rfl⟩⟩,
      Subtype.ext (funext fun ρ => (hp ρ).symm)⟩

end CharacterVariety

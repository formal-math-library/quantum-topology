/-
Proof of the theorem of Eilenberg and Mac Lane on abelian cohomology.
-/
import Canon.GroupCohomology.AbelianCohomology.Statements
import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Canon.Lemmas.TensorCat.PointedBraided.Transport

/-!
# The theorem of Eilenberg and Mac Lane: proof

The class of an abelian 3-cocycle `(ω, c)` goes to `a ↦ c a a`. The form of a cocycle is
quadratic by the hexagon identities, a cocycle with trivial form is a coboundary, and every
quadratic form comes from a cocycle.
-/

universe w x

namespace groupCohomology

/-- An abelian 3-cocycle is an abelian coboundary exactly when its diagonal is trivial. -/
theorem mem_mulAbelianCoboundaries₃_iff_diag {G A : Type*} [CommGroup G] [CommGroup A]
    (ζ : mulAbelianCocycles₃ G A) :
    ζ ∈ mulAbelianCoboundaries₃ G A ↔ ∀ a, ζ.1.2 a a = 1 := by
  rw [← exists_coboundary_iff_diag_eq_one ζ.2]
  refine ⟨fun ⟨κ, hκ⟩ => ⟨κ, fun a b d => ?_, fun a b => ?_⟩,
    fun ⟨κ, hω, hc⟩ => ⟨κ, Subtype.ext (Prod.ext ?_ ?_)⟩⟩
  · subst hκ
    simp [mulAbelianCoboundary₃, div_eq_mul_inv]
  · subst hκ
    simp [mulAbelianCoboundary₃, div_eq_mul_inv]
  · funext a b d
    simp [mulAbelianCoboundary₃, hω, div_eq_mul_inv]
  · funext a b
    simp [mulAbelianCoboundary₃, hc, div_eq_mul_inv]

/-- Eilenberg–Mac Lane: `(ω, c) ↦ (a ↦ c a a)` is an isomorphism from `H³_ab(A, kˣ)` onto the
quadratic forms on `A` with values in `kˣ`.

Route: the source proves injectivity with the existence of a braided fibre functor for a
category with trivial form (Corollary 9.9.24, with Exercise 8.4.6), and surjectivity with
Exercises 8.4.4, 8.4.5, 8.4.10 in odd order and Example 8.23.10 in general; none of these is
used. Injectivity is `IsAbelianMulCocycle₃.exists_coboundary_of_diag_eq_one`, by Zorn's lemma
over subgroups, inflation from a cyclic quotient (`AddAbelianCocycle.exists_inflation`) and
descent from the integers (`AddAbelianCocycle.exists_coboundary_cyclic`). Surjectivity is
`exists_isAbelianMulCocycle₃_diag_eq`, by a bilinear lift of the form to a free abelian group
that vanishes on pairs of relations, with the divisibility of `kˣ`
(`Units.exists_pow_eq_of_isAlgClosed`). The departure lets the group be infinite, as the
statement asks. -/
theorem exists_mulAbelianCohomology₃_mulEquiv_quadraticForms_proved (k : Type w) [Field k]
    [IsAlgClosed k] (A : Type x) [CommGroup A] :
    ∃ e : mulAbelianCohomology₃ A kˣ ≃* mulQuadraticForms A kˣ,
      ∀ (ζ : mulAbelianCocycles₃ A kˣ) (a : A),
        (e (QuotientGroup.mk ζ)).1 a = ζ.1.2 a a :=
  exists_mulEquiv_diag (fun y n hn => Units.exists_pow_eq_of_isAlgClosed y n hn)
    (mulAbelianCoboundaries₃ A kˣ) mem_mulAbelianCoboundaries₃_iff_diag
    (mulQuadraticForms A kˣ) fun _ => Iff.rfl

end groupCohomology

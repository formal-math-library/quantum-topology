import Canon.AlgebraicGeometry.Variety.ClosedPointCharacter
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u v

namespace ClosedPointCharacterSanity

/-- Two `k`-algebra homomorphisms `A → k` with the same kernel are equal: `a - χ a` lies in the
kernel of `χ`, hence in that of `χ'`, so `χ' a = χ a`. -/
theorem AlgHom.eq_of_ker_eq {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    (χ χ' : A →ₐ[k] k) (h : RingHom.ker χ = RingHom.ker χ') : χ = χ' := by
  ext a
  have ha : a - algebraMap k A (χ a) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  rw [h, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at ha
  exact ha.symm

/-- On an embedded set `S ⊆ kᵠ`, the evaluation character of a point `x` takes the coordinate
function `xᵢ` to the coordinate `x i`. -/
theorem coordinateRing_character_mk_X {k : Type u} {σ : Type v} [Field k] (S : Set (σ → k))
    (x : S) (i : σ) :
    MvPolynomial.CoordinateRing.character x
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal k S) (MvPolynomial.X i)) =
      (x : σ → k) i := by
  simp [MvPolynomial.CoordinateRing.character]

/-- The kernel of the character `χ_m : A → k` of a closed point `m` is `m` itself. A definition
that read off the character at some other maximal ideal (one chosen once for all, say) would
have that other ideal as its kernel.
Catalogue: qt-not-regular-functions-o-x-and-the-closed-point-maximal-ideal-cha. -/
theorem ker_character (k : Type u) {A : Type v} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : MaximalSpectrum A) :
    RingHom.ker (m.character k) = m.asIdeal := by
  ext a
  simp [MaximalSpectrum.character, Ideal.Quotient.eq_zero_iff_mem]

/-- On an embedded set `X ⊆ kᵠ`, the character of the closed point `m_x` of a point `x` is the
evaluation character `χ_x` at `x`: the abstract character agrees with the concrete one. A
character that forgot `m`, or took another point's ideal, would evaluate at the wrong point.
Catalogue: qt-not-regular-functions-o-x-and-the-closed-point-maximal-ideal-cha. -/
theorem character_toMaximalSpectrum {k : Type u} {σ : Type v} [Field k] [IsAlgClosed k]
    [Finite σ] {X : Set (σ → k)} (x : X) :
    (MvPolynomial.CoordinateRing.toMaximalSpectrum x).character k =
      MvPolynomial.CoordinateRing.character x :=
  AlgHom.eq_of_ker_eq _ _ (ker_character k _)

/-- Non-degenerate: on the two-point set `{0, 1}` of the line over the algebraic closure of `ℚ`,
the character of each closed point sends the coordinate `x₀` to that point's coordinate, so the
two characters differ. A character that forgot `m` would give both points one value.
Catalogue: qt-not-regular-functions-o-x-and-the-closed-point-maximal-ideal-cha. -/
theorem character_toMaximalSpectrum_pair :
    ∀ x : ({![0], ![1]} : Set (Fin 1 → AlgebraicClosure ℚ)),
      (MvPolynomial.CoordinateRing.toMaximalSpectrum x).character (AlgebraicClosure ℚ)
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal (AlgebraicClosure ℚ)
          ({![0], ![1]} : Set (Fin 1 → AlgebraicClosure ℚ))) (MvPolynomial.X 0)) =
        (x : Fin 1 → AlgebraicClosure ℚ) 0 :=
  fun x => by
    rw [character_toMaximalSpectrum]
    exact coordinateRing_character_mk_X _ x 0

/-- The character applies to the coordinate ring `CoordinateRing k X : Type (max u v)` of an
embedded set with `k` and the index type `σ` in any universes, and at the closed point of `x`
it takes the coordinate function `xᵢ` to the coordinate `x i`. A character whose field and
algebra had to lie in one fixed universe would not apply here at all.
Catalogue: qt-not-regular-functions-o-x-and-the-closed-point-maximal-ideal-cha. -/
theorem character_toMaximalSpectrum_mk_X {k : Type u} {σ : Type v} [Field k] [IsAlgClosed k]
    [Finite σ] {X : Set (σ → k)} (x : X) (i : σ) :
    MaximalSpectrum.character k (MvPolynomial.CoordinateRing.toMaximalSpectrum x)
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal k X) (MvPolynomial.X i)) =
      (x : σ → k) i := by
  rw [character_toMaximalSpectrum]
  exact coordinateRing_character_mk_X _ x i

end ClosedPointCharacterSanity

import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Points in the reduced quotient of an algebra

For an algebra `A` over `k` the points of an algebra `R` with values in `A ⧸ nilradical A` are
computed by polynomial generators: a surjection `π` from a polynomial algebra to `R` makes them the
tuples in `A` on which the kernel of `π` is nilpotent, up to nilpotent differences. This is the
commutative algebra behind the fact that the de Rham prestack of an affine scheme of finite type is
covered by its formal completion in affine space.

## Main results

* `ReducedPoints.comp_mk_injective`: maps to a reduced algebra are determined on the quotient.
* `ReducedPoints.map`: a map of algebras induces one of reduced quotients.
* `ReducedPoints.exists_comp_iff`: which tuples in `A` give points of `R` in the reduced quotient.
* `ReducedPoints.mk_comp_eq_mk_comp_iff`: when two tuples give the same point.
* `ReducedPoints.exists_pow_map_eq_bot`: nilpotent generators kill a power of their ideal.
* `ReducedPoints.exists_finiteType_reduced_factor`: a map from an algebra of finite type to a
  reduced one factors through a reduced subalgebra of finite type.
-/

namespace ReducedPoints

variable {k A B C R : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing C] [Algebra k C] [CommRing R] [Algebra k R]

/-- The quotient by the nilradical is reduced. -/
theorem isReduced_quotient_nilradical : IsReduced (A ⧸ nilradical A) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- A map to a reduced algebra kills every nilpotent element. -/
theorem map_eq_zero_of_mem_nilradical [IsReduced B] (f : A →ₐ[k] B) {a : A}
    (ha : a ∈ nilradical A) : f a = 0 :=
  ((mem_nilradical.mp ha).map f).eq_zero

/-- The map of reduced quotients induced by a map of algebras. -/
def map (f : A →ₐ[k] B) : A ⧸ nilradical A →ₐ[k] B ⧸ nilradical B :=
  Ideal.quotientMapₐ _ f fun _ ha => mem_nilradical.mpr ((mem_nilradical.mp ha).map f)

/-- The induced map of reduced quotients on the class of an element. -/
@[simp]
theorem map_mk (f : A →ₐ[k] B) (a : A) :
    map f (Ideal.Quotient.mkₐ k (nilradical A) a) = Ideal.Quotient.mkₐ k (nilradical B) (f a) :=
  rfl

/-- Two maps from the reduced quotient that agree on the algebra are equal. -/
theorem comp_mk_injective :
    Function.Injective fun g : A ⧸ nilradical A →ₐ[k] B =>
      g.comp (Ideal.Quotient.mkₐ k (nilradical A)) :=
  fun _ _ h => Ideal.Quotient.algHom_ext k h

/-- The identity induces the identity of reduced quotients. -/
@[simp]
theorem map_id : map (AlgHom.id k A) = AlgHom.id k _ :=
  Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl)

/-- Composites induce composites of maps of reduced quotients. -/
theorem map_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) : map (g.comp f) = (map g).comp (map f) :=
  Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl)

/-- Every tuple in the reduced quotient lifts to a tuple in the algebra. -/
theorem exists_lift {σ : Type*} (φ : MvPolynomial σ k →ₐ[k] A ⧸ nilradical A) :
    ∃ ψ : MvPolynomial σ k →ₐ[k] A, (Ideal.Quotient.mkₐ k _).comp ψ = φ := by
  choose a ha using fun i => Ideal.Quotient.mk_surjective (φ (MvPolynomial.X i))
  exact ⟨MvPolynomial.aeval a, MvPolynomial.algHom_ext fun i => by simpa using ha i⟩

/-- Two tuples have the same class in the reduced quotient exactly when they differ by nilpotent
elements. -/
theorem mk_comp_eq_mk_comp_iff {σ : Type*} (ψ ψ' : MvPolynomial σ k →ₐ[k] A) :
    (Ideal.Quotient.mkₐ k (nilradical A)).comp ψ = (Ideal.Quotient.mkₐ k _).comp ψ' ↔
      ∀ i, IsNilpotent (ψ (MvPolynomial.X i) - ψ' (MvPolynomial.X i)) := by
  simp only [← mem_nilradical, ← Ideal.Quotient.eq]
  exact ⟨fun h i => congr($h (MvPolynomial.X i)), fun h => MvPolynomial.algHom_ext fun i => h i⟩

/-- A map `ψ` from `P` gives a point of the quotient `R = P ⧸ span s` in the reduced quotient of
`A` exactly when it sends `s` to nilpotent elements. -/
theorem exists_comp_iff {P : Type*} [CommRing P] [Algebra k P] (π : P →ₐ[k] R)
    (hπ : Function.Surjective π) {s : Set P} (hs : Ideal.span s = RingHom.ker π)
    (ψ : P →ₐ[k] A) :
    (∃ φ : R →ₐ[k] A ⧸ nilradical A, φ.comp π = (Ideal.Quotient.mkₐ k _).comp ψ) ↔
      ∀ p ∈ s, IsNilpotent (ψ p) := by
  constructor
  · rintro ⟨φ, hφ⟩ p hp
    have h0 : π p = 0 := RingHom.mem_ker.mp (hs ▸ Ideal.subset_span hp)
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem]
    simpa [h0] using congr($hφ p).symm
  · intro h
    have hker : RingHom.ker π ≤ RingHom.ker ((Ideal.Quotient.mkₐ k (nilradical A)).comp ψ) := by
      rw [← hs, Ideal.span_le]
      intro p hp
      simpa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using mem_nilradical.mpr (h p hp)
    let φ := RingHom.liftOfSurjective (π : P →+* R) hπ ⟨_, hker⟩
    have hφ : ∀ p, φ (π p) = Ideal.Quotient.mk _ (ψ p) := fun p =>
      RingHom.liftOfSurjective_comp_apply _ hπ _ p
    refine ⟨{ φ with commutes' := fun r => ?_ }, AlgHom.ext hφ⟩
    change φ (algebraMap k R r) = _
    rw [← π.commutes, hφ, ψ.commutes, Ideal.Quotient.mk_algebraMap]

/-- A map sending generators of a finitely generated ideal to nilpotent elements kills a power of
the ideal. -/
theorem exists_pow_map_eq_bot {P : Type*} [CommRing P] [Algebra k P] {I : Ideal P} (hI : I.FG)
    (ψ : P →ₐ[k] A) (h : I ≤ (nilradical A).comap ψ) : ∃ N : ℕ, (I ^ N).map ψ = ⊥ := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (show I.map ψ ≤ (⊥ : Ideal A).radical from Ideal.map_le_iff_le_comap.mpr h) (hI.map _)
  exact ⟨N, by rw [Ideal.map_pow]; exact le_bot_iff.mp hN⟩

/-- A map from an algebra of finite type to a reduced algebra factors through a reduced subalgebra
of finite type: a reduced algebra is the directed union of such subalgebras. -/
theorem exists_finiteType_reduced_factor [Algebra.FiniteType k R] [IsReduced A]
    (φ : R →ₐ[k] A) :
    ∃ S : Subalgebra k A, Algebra.FiniteType k S ∧ IsReduced S ∧
      ∃ φ' : R →ₐ[k] S, S.val.comp φ' = φ :=
  ⟨φ.range, .of_surjective φ.rangeRestrict φ.rangeRestrict_surjective,
    isReduced_of_injective φ.range.val Subtype.val_injective, φ.rangeRestrict,
    AlgHom.ext fun _ => rfl⟩

end ReducedPoints

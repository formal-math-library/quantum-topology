import Canon.Lemmas.Alexander.RationalModule
import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Alexander.NormalizedPolynomial
import Canon.AlgebraicTopology.HomologySphere

/-!
# The rational Alexander polynomial of a group

The Alexander polynomial of a knot in a rational homology sphere
(`Knot.Link.IsRationalAlexanderPolynomial`) only depends on the fundamental group of the
complement of the knot and on the number of elements of the first homology group of the
manifold.  This file isolates the condition on the group,
`Alexander.IsRationalAlexanderPolynomialOfGroup G n Δ`, and proves its properties.

* `Alexander.IsRationalAlexanderPolynomialOfGroup.eq`: the polynomial is unique when the
  prescribed value `n` at `1` is not `0`.  Two homomorphisms onto the integers with the same
  kernel are equal or inverse to each other, which changes the ideal of maximal minors by
  `T ↦ T⁻¹`, and an ideal has at most one generator that is unchanged by `T ↦ T⁻¹` with a given
  value at `1`.
* `Alexander.IsRationalAlexanderPolynomialOfGroup.congr`: isomorphic groups have the same
  polynomials.
* `Alexander.isRationalAlexanderPolynomialOfGroup_iff_of_mulEquiv`: an infinite cyclic group has
  the constant polynomial `n`.
* `Alexander.isRationalAlexanderPolynomialOfGroup_knot_iff`: for the group of a knot of the
  3-sphere and `n = 1` the polynomial is the normalised Alexander polynomial
  `Alexander.IsNormalizedAlexanderPolynomial` of the complement, with `T ^ 2` put for `T`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open LaurentPolynomial TensorProduct

open scoped Manifold

namespace Alexander

variable {G : Type*} [Group G]

/-- The Laurent polynomial `Δ`, in the variable `t^{1/2}`, is the rational Alexander polynomial
of the group `G` normalised to the value `n` at `1`: some homomorphism `φ` from `G` onto the
infinite cyclic group has as kernel the elements with a class of finite order in the abelianised
group, `Δ` generates the extension to the Laurent polynomials in `t^{1/2}` of the ideal of
maximal minors of a presentation matrix of the rational Alexander module of `(G, φ)`, it is
unchanged by `T ↦ T⁻¹`, and its value at `1` is `n`.  The knot `K` of a manifold `Y` has the
rational Alexander polynomial of the group of its complement, normalised to the number of
elements of the first homology group of `Y`. -/
def IsRationalAlexanderPolynomialOfGroup (G : Type*) [Group G] (n : ℕ) (Δ : ℚ[T;T⁻¹]) : Prop :=
  ∃ (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ),
    (∀ g, φ g = 1 ↔ IsOfFinOrder (Abelianization.of g)) ∧
    (∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) ℚ[T;T⁻¹]),
      _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ) P ∧
        Ideal.span {Δ} = Ideal.map squareVariable
          (Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det})) ∧
    invert Δ = Δ ∧ eval₂ (RingHom.id ℚ) 1 Δ = n

/-- The ideals of maximal minors of presentation matrices of the rational Alexander modules of
two surjections with the same kernel have the same symmetric generators, after the substitution
`T ↦ T ^ 2`. -/
theorem span_singleton_eq_of_ker_eq {φ ψ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hψ : Function.Surjective ψ) (hker : φ.ker = ψ.ker) {s r s' r' : ℕ}
    {P : Matrix (Fin s) (Fin r) ℚ[T;T⁻¹]} {P' : Matrix (Fin s') (Fin r') ℚ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ) P)
    (hP' : _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule ψ hψ) P')
    {Δ Δ' : ℚ[T;T⁻¹]}
    (hΔ : Ideal.span {Δ} = Ideal.map squareVariable
      (Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det}))
    (hΔ' : Ideal.span {Δ'} = Ideal.map squareVariable
      (Ideal.span {d | ∃ c : Fin s' ↪ Fin r', d = (P'.submatrix id c).det}))
    (hs' : invert Δ' = Δ') : Ideal.span {Δ} = Ideal.span {Δ'} := by
  rcases eq_or_eq_inv_of_ker_eq hφ hψ hker with rfl | rfl
  · rw [hΔ, hΔ', hP.span_minors_eq hP']
  · have hP'' := isPresentationMatrix_rationalModule_inv φ hφ hψ hP'
    have hcomm : squareVariable.comp (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv.toRingHom =
        (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv.toRingHom.comp squareVariable := by
      exact RingHom.ext fun p => (invert_squareVariable p).symm
    have h1 := _root_.Module.span_minors_map
      (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv.toRingHom P'
    have h2 : Ideal.span {Δ'} = Ideal.map
        (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv.toRingHom (Ideal.span {Δ'}) := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x => Ideal.span {x}) hs'.symm
    rw [hΔ, hP.span_minors_eq hP'']
    refine (congrArg (Ideal.map squareVariable) h1).trans ?_
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, ← hΔ']
    exact h2.symm

/-- **Uniqueness of the rational Alexander polynomial.** A group has at most one rational
Alexander polynomial normalised to a given value at `1`, not `0`. -/
theorem IsRationalAlexanderPolynomialOfGroup.eq {n : ℕ} {Δ Δ' : ℚ[T;T⁻¹]}
    (h : IsRationalAlexanderPolynomialOfGroup G n Δ)
    (h' : IsRationalAlexanderPolynomialOfGroup G n Δ') (hn : n ≠ 0) : Δ = Δ' := by
  obtain ⟨φ, hφ, hk, ⟨s, r, P, hP, hI⟩, hs, h1⟩ := h
  obtain ⟨ψ, hψ, hk', ⟨s', r', P', hP', hI'⟩, hs', h1'⟩ := h'
  have hker : φ.ker = ψ.ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hk, hk']
  have hspan := span_singleton_eq_of_ker_eq hφ hψ hker hP hP' hI hI' hs'
  refine eq_of_associated_of_invert_eq (Ideal.span_singleton_eq_span_singleton.mp hspan) hs hs'
    ?_ (h1'.trans h1.symm)
  rw [h1]
  exact_mod_cast hn

/-- Isomorphic groups have the same rational Alexander polynomials. -/
theorem IsRationalAlexanderPolynomialOfGroup.congr {H : Type*} [Group H] (e : G ≃* H) {n : ℕ}
    {Δ : ℚ[T;T⁻¹]} (h : IsRationalAlexanderPolynomialOfGroup G n Δ) :
    IsRationalAlexanderPolynomialOfGroup H n Δ := by
  obtain ⟨φ, hφ, hk, ⟨s, r, P, hP, hI⟩, hs, h1⟩ := h
  have hψ : Function.Surjective (φ.comp e.symm.toMonoidHom) := hφ.comp e.symm.surjective
  refine ⟨φ.comp e.symm.toMonoidHom, hψ, fun g => ?_, ⟨s, r, P, ?_, hI⟩, hs, h1⟩
  · have h2 : Abelianization.of g =
        e.abelianizationCongr.toMonoidHom (Abelianization.of (e.symm g)) := by
      change _ = e.abelianizationCongr (Abelianization.of (e.symm g))
      rw [abelianizationCongr_of, MulEquiv.apply_symm_apply]
    have h3 : IsOfFinOrder (e.abelianizationCongr.toMonoidHom (Abelianization.of (e.symm g))) ↔
        IsOfFinOrder (Abelianization.of (e.symm g)) :=
      Function.Injective.isOfFinOrder_iff (f := e.abelianizationCongr.toMonoidHom)
        e.abelianizationCongr.injective
    rw [MonoidHom.comp_apply, h2, h3]
    exact hk (e.symm g)
  · refine isPresentationMatrix_rationalModule_congr φ hφ _ hψ e ?_ hP
    ext x
    simp

/-- A surjection onto the infinite cyclic group whose kernel is the commutator subgroup has as
kernel the elements with a class of finite order in the abelianised group: the abelianised group
is then infinite cyclic, and has no torsion. -/
theorem map_eq_one_iff_isOfFinOrder_of_ker_eq_commutator {φ : G →* Multiplicative ℤ}
    (hker : φ.ker = commutator G) (g : G) :
    φ g = 1 ↔ IsOfFinOrder (Abelianization.of g) := by
  constructor
  · intro h
    have h2 : Abelianization.of g = 1 := by
      rw [← MonoidHom.mem_ker, Abelianization.ker_of, ← hker]
      exact h
    rw [h2]
    exact IsOfFinOrder.one
  · intro h
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    rw [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of, ← hker, MonoidHom.mem_ker,
      map_pow] at hpow
    exact (pow_eq_one_iff_left hm.ne').mp hpow

/-- The maximal minors of a square presentation matrix of the Alexander module, read with
rational coefficients, generate the ideal of any order of the Alexander module. -/
theorem span_minors_map_eq_span_singleton {φ : G →* Multiplicative ℤ}
    {hφ : Function.Surjective φ} {s : ℕ} {P : Matrix (Fin s) (Fin s) ℤ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ) P)
    {Δ₀ : ℤ[T;T⁻¹]} (hΔ₀ : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ₀) :
    Ideal.span {d | ∃ c : Fin s ↪ Fin s,
      d = ((P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).submatrix id c).det} =
      Ideal.span {AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₀} := by
  have hdet : (P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).det =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) P.det :=
    (RingHom.map_det _ P).symm
  have hassoc : Associated Δ₀ P.det :=
    hΔ₀.associated (_root_.Module.isOrder_det_of_isPresentationMatrix P hP)
  rw [_root_.Module.span_minors_eq_span_det, hdet]
  exact (Ideal.span_singleton_eq_span_singleton.mpr
    (hassoc.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)))).symm

/-- **From the integral to the rational Alexander polynomial.** Let the kernel of `φ` be the
commutator subgroup of `G`, and let the Alexander module of `(G, φ)` have a square presentation
matrix.  If an order `Δ₀` of the Alexander module is unchanged by `T ↦ T⁻¹` and has the value
`n` at `1`, then `Δ₀ (T ^ 2)`, read with rational coefficients, is the rational Alexander
polynomial of `G` normalised to `n`. -/
theorem isRationalAlexanderPolynomialOfGroup_of_isOrder {φ : G →* Multiplicative ℤ}
    {hφ : Function.Surjective φ} (hker : φ.ker = commutator G) {s : ℕ}
    {P : Matrix (Fin s) (Fin s) ℤ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ) P)
    {Δ₀ : ℤ[T;T⁻¹]} (hΔ₀ : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ₀)
    (hs : invert Δ₀ = Δ₀) {n : ℕ} (h1 : eval₂ (RingHom.id ℤ) 1 Δ₀ = n) :
    IsRationalAlexanderPolynomialOfGroup G n
      (squareVariable (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₀)) := by
  refine ⟨φ, hφ, map_eq_one_iff_isOfFinOrder_of_ker_eq_commutator hker,
    ⟨s, s, _, isPresentationMatrix_rationalModule_map φ hφ hP, ?_⟩, ?_, ?_⟩
  · rw [span_minors_map_eq_span_singleton hP hΔ₀, Ideal.map_span, Set.image_singleton]
  · rw [invert_squareVariable, invert_mapRingHom, hs]
  · rw [eval₂_one_squareVariable, eval₂_one_mapRingHom, h1]
    simp

/-- **The rational Alexander polynomial of an infinite cyclic group** normalised to `n ≠ 0` is
the constant `n`: the Alexander module is trivial, so the ideal is the whole ring. -/
theorem isRationalAlexanderPolynomialOfGroup_iff_of_mulEquiv (e : G ≃* Multiplicative ℤ) {n : ℕ}
    (hn : n ≠ 0) (Δ : ℚ[T;T⁻¹]) :
    IsRationalAlexanderPolynomialOfGroup G n Δ ↔ Δ = C (n : ℚ) := by
  have hcomm : commutator G = ⊥ := by
    rw [commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff']
    intro g
    rw [Subgroup.mem_center_iff]
    intro h
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hbot : e.toMonoidHom.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 e.injective
  have hC : IsRationalAlexanderPolynomialOfGroup G n (C (n : ℚ)) := by
    have hsub := subsingleton_rationalModule_of_ker_eq_bot e.toMonoidHom e.surjective hbot
    have hP := _root_.Module.isPresentationMatrix_zero_of_subsingleton ℚ[T;T⁻¹]
      (rationalModule e.toMonoidHom e.surjective)
    refine ⟨e.toMonoidHom, e.surjective,
      map_eq_one_iff_isOfFinOrder_of_ker_eq_commutator (hbot.trans hcomm.symm),
      ⟨0, 0, 0, hP, ?_⟩, invert_C _, ?_⟩
    · rw [hP.span_minors_eq_top_of_subsingleton, Ideal.map_top]
      exact Ideal.span_singleton_eq_top.mpr
        ((IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hn)).map C)
    · simp
  exact ⟨fun h => h.eq hC hn, fun h => h ▸ hC⟩

/-- The first integral homology group of the 3-sphere has one element. -/
theorem card_singularHomology_one_sphere :
    Nat.card (AlgebraicTopology.singularHomology ℤ 1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = 1 := by
  have h := AlgebraicTopology.subsingleton_singularHomology_sphere (R := ℤ)
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 1) (d := 3) (by norm_num) (by norm_num)
  exact @Nat.card_unique _ (Nonempty.intro 0) h

/-- **The ideal of a knot.** Let `Δ₀` be an Alexander polynomial of the complement of a knot of
the 3-sphere.  At every base point the knot group has a homomorphism onto the infinite cyclic
group, with the elements with a class of finite order in the abelianised group as kernel, whose
rational Alexander module has a presentation matrix with `Δ₀` as a generator of the ideal of
maximal minors. -/
theorem exists_isPresentationMatrix_rationalModule_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥K.complement)
    {Δ₀ : ℤ[T;T⁻¹]} (hΔ₀ : IsAlexanderPolynomial ↥K.complement Δ₀) :
    ∃ (φ : FundamentalGroup ↥K.complement x →* Multiplicative ℤ) (hφ : Function.Surjective φ),
      (∀ g, φ g = 1 ↔ IsOfFinOrder (Abelianization.of g)) ∧
      ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) ℚ[T;T⁻¹]),
        _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ) P ∧
          Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} =
            Ideal.span {AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₀} := by
  obtain ⟨φ, hφ, hker, hord⟩ := hΔ₀.forall_basepoint x
  obtain ⟨n, P, ⟨e⟩, -⟩ :=
    Module.exists_square_presentation_of_knot K x (MulEquiv.refl _) φ hφ
  have hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ) P :=
    ⟨e.symm.toLinearMap ∘ₗ Submodule.mkQ _,
      e.symm.surjective.comp (Submodule.mkQ_surjective _), by
        rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]⟩
  exact ⟨φ, hφ, map_eq_one_iff_isOfFinOrder_of_ker_eq_commutator hker, n, n, _,
    isPresentationMatrix_rationalModule_map φ hφ hP, span_minors_map_eq_span_singleton hP hord⟩

/-- **Knot groups.** The rational Alexander polynomial of the group of a knot of the 3-sphere,
normalised to `1`, is the normalised Alexander polynomial of the knot complement, which has
integral coefficients, with `T ^ 2` put for `T`. -/
theorem isRationalAlexanderPolynomialOfGroup_knot_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥K.complement)
    (Δ : ℚ[T;T⁻¹]) :
    IsRationalAlexanderPolynomialOfGroup (FundamentalGroup ↥K.complement x) 1 Δ ↔
      ∃ Δ₀ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ₀ ∧
        Δ = squareVariable (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₀) := by
  have key : ∀ Δ₀ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ₀ →
      IsRationalAlexanderPolynomialOfGroup (FundamentalGroup ↥K.complement x) 1
        (squareVariable (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₀)) := by
    rintro Δ₀ ⟨hA, hs, h1⟩
    obtain ⟨φ, hφ, hk, s, r, P, hP, hI⟩ := exists_isPresentationMatrix_rationalModule_knot K x hA
    refine ⟨φ, hφ, hk, ⟨s, r, P, hP, ?_⟩, ?_, ?_⟩
    · rw [hI, Ideal.map_span, Set.image_singleton]
    · rw [invert_squareVariable, invert_mapRingHom, hs]
    · rw [eval₂_one_squareVariable, eval₂_one_mapRingHom, h1]
      simp
  constructor
  · intro h
    obtain ⟨Δ₀, hΔ₀, -⟩ := existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
    exact ⟨Δ₀, hΔ₀, h.eq (key Δ₀ hΔ₀) one_ne_zero⟩
  · rintro ⟨Δ₀, hΔ₀, rfl⟩
    exact key Δ₀ hΔ₀

end Alexander

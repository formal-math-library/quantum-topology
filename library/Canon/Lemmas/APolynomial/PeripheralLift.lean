/-
The lift of the restrictions of characters to a pair of elements, and the A-polynomials that are
Laurent polynomials: independence of the choices, uniqueness up to units, the polynomials that
come from equations in the plane.
-/
import Canon.Knot.LaurentAPolynomial
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.APolynomial.LaurentRing
import Canon.Lemmas.AlgebraicSet.PurePart
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.PeripheralPairInvariance

/-!
# The lift of the restricted characters and the Laurent A-polynomials

* `APolynomial.mem_peripheralLift_univ_iff`: the lift for all characters, through
  representations.
* `APolynomial.peripheralLift_conj`, `APolynomial.peripheralLift_map_mulEquiv`: the lift does not
  change when the pair is conjugated, or carried along an isomorphism of groups.
* `APolynomial.isLaurentAPolynomial_toLaurent`, `APolynomial.isComponentAPolynomial_toLaurent`:
  a polynomial without repeated factors whose zero set is the required subset of the plane gives
  an A-polynomial.
* `APolynomial.IsLaurentAPolynomial.associated`, `APolynomial.IsComponentAPolynomial.associated`:
  two A-polynomials differ by a unit.
* `Knot.isLaurentAPolynomial_iff`, `Knot.isComponentAPolynomial_iff`: for a knot, every
  peripheral pair gives the same A-polynomials.
* `Knot.Link.IsotopicB.isLaurentAPolynomial_iff`: isotopic knots have the same A-polynomials.
-/

open scoped Manifold LaurentPolynomial

namespace APolynomial

open MvPolynomial CharacterVariety

variable {G : Type*} [Group G]

/-- A point lies in the lift of the restrictions of the characters in `C` exactly when its
coordinates are not zero and some character in `C` takes the prescribed values on the products of
powers of the two elements. -/
theorem mem_peripheralLift {m ℓ : G} {C : Set (characterSet G)} {v : Fin 2 → ℂ} :
    v ∈ peripheralLift m ℓ C ↔ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ ∃ χ ∈ C, ∀ p q : ℤ,
      χ.1 (m ^ p * ℓ ^ q) = v 1 ^ p * v 0 ^ q + (v 1 ^ p * v 0 ^ q)⁻¹ :=
  Iff.rfl

/-- A point lies in the lift of the restrictions of all characters exactly when its coordinates
are not zero and some representation in `SL₂(ℂ)` has the prescribed traces on the products of
powers of the two elements. -/
theorem mem_peripheralLift_univ_iff {m ℓ : G} {v : Fin 2 → ℂ} :
    v ∈ peripheralLift m ℓ (Set.univ : Set (characterSet G)) ↔ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧
      ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ p q : ℤ,
        Matrix.trace (ρ (m ^ p * ℓ ^ q)).1 = v 1 ^ p * v 0 ^ q + (v 1 ^ p * v 0 ^ q)⁻¹ := by
  rw [mem_peripheralLift]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨_, ρ, rfl⟩, -, h⟩
    exact ⟨ρ, h⟩
  · rintro ⟨ρ, h⟩
    exact ⟨⟨character ρ, ρ, rfl⟩, Set.mem_univ _, h⟩

/-- A larger set of characters has a larger lift. -/
theorem peripheralLift_mono (m ℓ : G) {C D : Set (characterSet G)} (h : C ⊆ D) :
    peripheralLift m ℓ C ⊆ peripheralLift m ℓ D := by
  rintro v ⟨h0, h1, χ, hχ, hv⟩
  exact ⟨h0, h1, χ, h hχ, hv⟩

/-- The lift of the empty set of characters is empty. -/
theorem peripheralLift_empty (m ℓ : G) : peripheralLift m ℓ ∅ = ∅ := by
  ext v
  simp [peripheralLift]

/-- A character takes the same value at conjugate elements. -/
theorem characterSet_apply_conj (χ : characterSet G) (g a : G) : χ.1 (g * a * g⁻¹) = χ.1 a := by
  obtain ⟨_, ρ, rfl⟩ := χ
  show Matrix.trace (ρ (g * a * g⁻¹)).1 = Matrix.trace (ρ a).1
  rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- A product of powers of two conjugated elements is the conjugate of the product of the
powers. -/
theorem conj_zpow_mul_conj_zpow (g m ℓ : G) (p q : ℤ) :
    (g * m * g⁻¹) ^ p * (g * ℓ * g⁻¹) ^ q = g * (m ^ p * ℓ ^ q) * g⁻¹ := by
  rw [← MulAut.conj_apply, ← MulAut.conj_apply, ← map_zpow, ← map_zpow, ← map_mul,
    MulAut.conj_apply]

/-- The lift does not change when both elements are conjugated by one element of the group. -/
theorem peripheralLift_conj (g m ℓ : G) (C : Set (characterSet G)) :
    peripheralLift (g * m * g⁻¹) (g * ℓ * g⁻¹) C = peripheralLift m ℓ C := by
  ext v
  simp only [mem_peripheralLift, conj_zpow_mul_conj_zpow, characterSet_apply_conj]

/-- The lift for all characters does not change along an isomorphism of groups. -/
theorem peripheralLift_map_mulEquiv {H : Type*} [Group H] (e : G ≃* H) (m ℓ : G) :
    peripheralLift (e m) (e ℓ) (Set.univ : Set (characterSet H)) =
      peripheralLift m ℓ (Set.univ : Set (characterSet G)) := by
  ext v
  rw [mem_peripheralLift_univ_iff, mem_peripheralLift_univ_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ρ, h⟩
    refine ⟨ρ.comp e.toMonoidHom, fun p q => ?_⟩
    rw [← h p q]
    simp
  · rintro ⟨ρ, h⟩
    refine ⟨ρ.comp e.symm.toMonoidHom, fun p q => ?_⟩
    rw [← h p q]
    simp

/-- Whether two characters in `C` have different restrictions does not change when both elements
are conjugated. -/
theorem exists_traceFunction_ne_conj_iff (g m ℓ : G) (C : Set (characterSet G)) :
    (∃ χ ∈ C, ∃ χ' ∈ C, ∃ p q : ℤ,
        traceFunction ((g * m * g⁻¹) ^ p * (g * ℓ * g⁻¹) ^ q) χ ≠
          traceFunction ((g * m * g⁻¹) ^ p * (g * ℓ * g⁻¹) ^ q) χ') ↔
      ∃ χ ∈ C, ∃ χ' ∈ C, ∃ p q : ℤ,
        traceFunction (m ^ p * ℓ ^ q) χ ≠ traceFunction (m ^ p * ℓ ^ q) χ' := by
  simp only [traceFunction, conj_zpow_mul_conj_zpow, characterSet_apply_conj]

/-- The Laurent A-polynomials of two groups with pairs of elements that have the same lift are
the same. -/
theorem IsLaurentAPolynomial.congr {H : Type*} [Group H] {m ℓ : G} {m' ℓ' : H}
    (h : peripheralLift m ℓ (Set.univ : Set (characterSet G)) =
      peripheralLift m' ℓ' (Set.univ : Set (characterSet H))) {A : ℂ[T;T⁻¹][T;T⁻¹]} :
    IsLaurentAPolynomial m ℓ A ↔ IsLaurentAPolynomial m' ℓ' A := by
  simp only [IsLaurentAPolynomial, h]

/-- The component A-polynomials do not change when both elements are conjugated by one element of
the group. -/
theorem isComponentAPolynomial_conj_iff (g m ℓ : G) (C : Set (characterSet G))
    (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    IsComponentAPolynomial (g * m * g⁻¹) (g * ℓ * g⁻¹) C A ↔ IsComponentAPolynomial m ℓ C A := by
  simp only [IsComponentAPolynomial, peripheralLift_conj, exists_traceFunction_ne_conj_iff]

/-- A point of the plane with nonzero coordinates `(λ, μ)` is a zero of a polynomial exactly when
the point `(μ, λ)` of the torus is a zero of its image in the Laurent polynomials. -/
theorem torusEval_toLaurent_eq_zero_iff (μ lam : ℂˣ) (f : MvPolynomial (Fin 2) ℂ) :
    torusEval μ lam (toLaurent f) = 0 ↔
      ![(lam : ℂ), (μ : ℂ)] ∈ zeroLocus ℂ (Ideal.span {f}) := by
  rw [torusEval_toLaurent, zeroLocus_span]
  simp [aeval_eq_eval]

/-- A polynomial without repeated factors whose zero set is the union of the one-dimensional
components of the closure of the lift gives a Laurent A-polynomial. -/
theorem isLaurentAPolynomial_toLaurent {m ℓ : G} {f : MvPolynomial (Fin 2) ℂ} (hf : Squarefree f)
    (h : purePart ℂ 1 (peripheralLift m ℓ (Set.univ : Set (characterSet G))) =
      zeroLocus ℂ (Ideal.span {f})) : IsLaurentAPolynomial m ℓ (toLaurent f) :=
  ⟨squarefree_toLaurent hf, fun μ lam => by
    rw [h]
    exact torusEval_toLaurent_eq_zero_iff μ lam f⟩

/-- A polynomial without repeated factors whose zero set is the closure of the lift of an
irreducible component with more than one restriction gives an A-polynomial of the component. -/
theorem isComponentAPolynomial_toLaurent {m ℓ : G} {C : Set (characterSet G)}
    (hC : C ∈ AlgebraicSet.irreducibleComponents (characterCoordinateRing G))
    (hne : ∃ χ ∈ C, ∃ χ' ∈ C, ∃ p q : ℤ,
      traceFunction (m ^ p * ℓ ^ q) χ ≠ traceFunction (m ^ p * ℓ ^ q) χ')
    {f : MvPolynomial (Fin 2) ℂ} (hf : Squarefree f)
    (h : zeroLocus ℂ (vanishingIdeal ℂ (peripheralLift m ℓ C)) = zeroLocus ℂ (Ideal.span {f})) :
    IsComponentAPolynomial m ℓ C (toLaurent f) :=
  ⟨hC, hne, squarefree_toLaurent hf, fun μ lam => by
    rw [h]
    exact torusEval_toLaurent_eq_zero_iff μ lam f⟩

/-- Two Laurent A-polynomials of a group with two elements differ by a unit. -/
theorem IsLaurentAPolynomial.associated {m ℓ : G} {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsLaurentAPolynomial m ℓ A) (hB : IsLaurentAPolynomial m ℓ B) : Associated A B :=
  associated_of_forall_torusEval_eq_zero_iff hA.1 hB.1
    fun μ lam => (hA.2 μ lam).trans (hB.2 μ lam).symm

/-- A unit multiple of a Laurent A-polynomial is a Laurent A-polynomial. -/
theorem IsLaurentAPolynomial.of_associated {m ℓ : G} {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsLaurentAPolynomial m ℓ A) (h : Associated A B) : IsLaurentAPolynomial m ℓ B := by
  refine ⟨h.squarefree_iff.1 hA.1, fun μ lam => ?_⟩
  obtain ⟨u, rfl⟩ := h
  rw [← hA.2 μ lam, map_mul, mul_eq_zero, or_iff_left (u.isUnit.map _).ne_zero]

/-- Two A-polynomials of a set of characters of a group with two elements differ by a unit. -/
theorem IsComponentAPolynomial.associated {m ℓ : G} {C : Set (characterSet G)}
    {A B : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsComponentAPolynomial m ℓ C A)
    (hB : IsComponentAPolynomial m ℓ C B) : Associated A B :=
  associated_of_forall_torusEval_eq_zero_iff hA.2.2.1 hB.2.2.1
    fun μ lam => (hA.2.2.2 μ lam).trans (hB.2.2.2 μ lam).symm

/-- A unit multiple of an A-polynomial of a set of characters is an A-polynomial of that set. -/
theorem IsComponentAPolynomial.of_associated {m ℓ : G} {C : Set (characterSet G)}
    {A B : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsComponentAPolynomial m ℓ C A) (h : Associated A B) :
    IsComponentAPolynomial m ℓ C B := by
  refine ⟨hA.1, hA.2.1, h.squarefree_iff.1 hA.2.2.1, fun μ lam => ?_⟩
  obtain ⟨u, rfl⟩ := h
  rw [← hA.2.2.2 μ lam, map_mul, mul_eq_zero, or_iff_left (u.isUnit.map _).ne_zero]

end APolynomial

namespace Knot

open Metric APolynomial CharacterVariety

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Two peripheral pairs of a knot, at any base points, have the same lift of the restrictions of
all characters. -/
theorem peripheralLift_eq_of_isPeripheralPair {x y : K.complement}
    {m ℓ : FundamentalGroup K.complement x} {m' ℓ' : FundamentalGroup K.complement y}
    (h : IsPeripheralPair K m ℓ) (h' : IsPeripheralPair K m' ℓ') :
    peripheralLift m ℓ (Set.univ : Set (characterSet (FundamentalGroup K.complement x))) =
      peripheralLift m' ℓ' (Set.univ : Set (characterSet (FundamentalGroup K.complement y))) := by
  obtain ⟨δ, rfl, rfl⟩ := h.exists_path h'
  exact (peripheralLift_map_mulEquiv _ m ℓ).symm

/-- Two peripheral pairs of a knot at one base point are conjugate by one element of the group. -/
theorem IsPeripheralPair.exists_eq_conj {x : K.complement}
    {m ℓ m' ℓ' : FundamentalGroup K.complement x} (h : IsPeripheralPair K m ℓ)
    (h' : IsPeripheralPair K m' ℓ') :
    ∃ g : FundamentalGroup K.complement x, m' = g * m * g⁻¹ ∧ ℓ' = g * ℓ * g⁻¹ := by
  obtain ⟨δ, rfl, rfl⟩ := h.exists_path h'
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_, ?_⟩
  · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply]
  · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply]

/-- A homomorphism to a commutative group is trivial on the elements that are trivial in the
abelianised group. -/
theorem _root_.MonoidHom.apply_eq_one_of_abelianization_of_eq_one {G A : Type*} [Group G]
    [CommGroup A] (φ : G →* A) {g : G} (hg : Abelianization.of g = 1) : φ g = 1 := by
  rw [← Abelianization.lift_apply_of φ g, hg, map_one]

/-- The group of a knot of the 3-sphere maps to the infinite cyclic group by a homomorphism that
sends the meridian of a peripheral pair to the generator and the longitude to the unit. -/
theorem IsPeripheralPair.exists_hom_int {x : K.complement}
    {m ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K m ℓ) :
    ∃ φ : FundamentalGroup K.complement x →* Multiplicative ℤ,
      φ m = Multiplicative.ofAdd 1 ∧ φ ℓ = 1 := by
  have hℓ := hp.abelianization_of_eq_one
  obtain ⟨T, hz, ho, γ, rfl, rfl⟩ := hp
  have hψ : Function.Bijective (zpowersHom _ (Abelianization.of (T.meridianClass 0))) := by
    refine ⟨fun a b h => ?_, fun a => ?_⟩
    · simp only [zpowersHom_apply] at h
      exact Multiplicative.toAdd.injective (T.of_meridianClass_zpow_injective h)
    · have ha : a ∈ Subgroup.zpowers (Abelianization.of (T.meridianClass 0)) := by
        rw [T.zpowers_of_meridianClass]
        trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ha
      exact ⟨Multiplicative.ofAdd k, by simpa [zpowersHom_apply] using hk⟩
  refine ⟨((MulEquiv.ofBijective _ hψ).symm.toMonoidHom.comp Abelianization.of).comp
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom, ?_,
    MonoidHom.apply_eq_one_of_abelianization_of_eq_one _ hℓ⟩
  show (MulEquiv.ofBijective _ hψ).symm (Abelianization.of
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0)))) =
    Multiplicative.ofAdd 1
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_eq]
  simp [zpowersHom_apply]

/-- The Laurent A-polynomials of a knot are those of the group of the knot with any peripheral
pair, at any base point. -/
theorem isLaurentAPolynomial_iff {x : K.complement} {m ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K m ℓ) {A : ℂ[T;T⁻¹][T;T⁻¹]} :
    IsLaurentAPolynomial K A ↔ APolynomial.IsLaurentAPolynomial m ℓ A := by
  refine ⟨?_, fun hA => ⟨x, m, ℓ, hp, hA⟩⟩
  rintro ⟨x', m', ℓ', hp', hA⟩
  exact (APolynomial.IsLaurentAPolynomial.congr (peripheralLift_eq_of_isPeripheralPair hp' hp)).1 hA

/-- The A-polynomials of a set of characters of the group of a knot are those of the group with
any peripheral pair at the base point. -/
theorem isComponentAPolynomial_iff {x : K.complement} {m ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K m ℓ) {C : Set (characterSet (FundamentalGroup K.complement x))}
    {A : ℂ[T;T⁻¹][T;T⁻¹]} :
    IsComponentAPolynomial K C A ↔ APolynomial.IsComponentAPolynomial m ℓ C A := by
  refine ⟨?_, fun hA => ⟨m, ℓ, hp, hA⟩⟩
  rintro ⟨m', ℓ', hp', hA⟩
  obtain ⟨g, rfl, rfl⟩ := hp.exists_eq_conj hp'
  exact (isComponentAPolynomial_conj_iff g m ℓ C A).1 hA

/-- Isotopic knots have the same Laurent A-polynomials. -/
theorem Link.IsotopicB.isLaurentAPolynomial_iff (h : K.IsotopicB K') {A : ℂ[T;T⁻¹][T;T⁻¹]} :
    IsLaurentAPolynomial K A ↔ IsLaurentAPolynomial K' A := by
  have key : ∀ {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      K₁.IsotopicB K₂ → IsLaurentAPolynomial K₁ A → IsLaurentAPolynomial K₂ A := by
    rintro K₁ K₂ h12 ⟨x, m, ℓ, hp, hA⟩
    obtain ⟨x', m', ℓ', hp'⟩ := exists_basePoint_isPeripheralPair K₂
    obtain ⟨e, rfl, rfl⟩ := h12.exists_mulEquiv_of_isPeripheralPair hp hp'
    exact ⟨x', _, _, hp',
      (APolynomial.IsLaurentAPolynomial.congr (peripheralLift_map_mulEquiv e m ℓ)).2 hA⟩
  exact ⟨key h, key h.symm⟩

/-- Two Laurent A-polynomials of a knot differ by a unit. -/
theorem IsLaurentAPolynomial.associated {A B : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsLaurentAPolynomial K A)
    (hB : IsLaurentAPolynomial K B) : Associated A B := by
  obtain ⟨x, m, ℓ, hp, hA'⟩ := hA
  exact hA'.associated ((isLaurentAPolynomial_iff hp).1 hB)

/-- A unit multiple of a Laurent A-polynomial of a knot is a Laurent A-polynomial of the knot. -/
theorem IsLaurentAPolynomial.of_associated {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsLaurentAPolynomial K A) (h : Associated A B) : IsLaurentAPolynomial K B := by
  obtain ⟨x, m, ℓ, hp, hA'⟩ := hA
  exact ⟨x, m, ℓ, hp, hA'.of_associated h⟩

/-- Two A-polynomials of a set of characters of the group of a knot differ by a unit. -/
theorem IsComponentAPolynomial.associated {x : K.complement}
    {C : Set (characterSet (FundamentalGroup K.complement x))} {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsComponentAPolynomial K C A) (hB : IsComponentAPolynomial K C B) : Associated A B := by
  obtain ⟨m, ℓ, hp, hA'⟩ := hA
  exact hA'.associated ((isComponentAPolynomial_iff hp).1 hB)

/-- A unit multiple of an A-polynomial of a set of characters of the group of a knot is an
A-polynomial of that set. -/
theorem IsComponentAPolynomial.of_associated {x : K.complement}
    {C : Set (characterSet (FundamentalGroup K.complement x))} {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsComponentAPolynomial K C A) (h : Associated A B) : IsComponentAPolynomial K C B := by
  obtain ⟨m, ℓ, hp, hA'⟩ := hA
  exact ⟨m, ℓ, hp, hA'.of_associated h⟩

end Knot

import Canon.Algebra.Lie.BakerCampbellHausdorff
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Algebra.Algebra.TransferInstance

noncomputable section

namespace FreeAlgebra.FurtherChecks

open Module

variable {R X : Type*} [CommRing R]

/-- The basis vector of `FreeAlgebra R X` at a word `w` is the product of the generators of `w`,
in order. Ours. See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem basisFreeMonoid_apply (w : FreeMonoid X) :
    basisFreeMonoid R X w = (w.toList.map (ι R)).prod := by
  simp only [basisFreeMonoid, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply,
    LinearEquiv.trans_symm, Basis.map_apply, Finsupp.coe_basisSingleOne, LinearEquiv.trans_apply,
    MonoidAlgebra.coeffLinearEquiv_symm_apply, MonoidAlgebra.ofCoeff_single,
    AlgEquiv.coe_symm_toLinearEquiv, AlgEquiv.ofAlgHom_symm_apply, MonoidAlgebra.lift_single,
    FreeMonoid.lift_apply, one_smul]

/-- In `FreeAlgebra R X` the `n`-th power of the span `V` of the generators is the span of the
basis vectors at the words of length `n`. Ours. See more: Hazewinkel, *Formal groups and
applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem span_range_ι_pow_eq_span_words (n : ℕ) :
    Submodule.span R (Set.range (ι R)) ^ n =
      Submodule.span R (basisFreeMonoid R X '' {w | w.toList.length = n}) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    congr 1
    ext a
    constructor
    · rintro rfl
      exact ⟨1, rfl, by rw [basisFreeMonoid_apply]; rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [basisFreeMonoid_apply, List.length_eq_zero_iff.mp hw, List.map_nil, List.prod_nil]
      rfl
  | succ n ih =>
    rw [pow_succ', ih, Submodule.span_mul_span]
    congr 1
    ext a
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨FreeMonoid.of x * w, ?_, ?_⟩
      · change (x :: w.toList).length = n + 1
        rw [List.length_cons, hw]
      · change basisFreeMonoid R X (FreeMonoid.of x * w) = ι R x * basisFreeMonoid R X w
        rw [basisFreeMonoid_apply, basisFreeMonoid_apply, FreeMonoid.toList_of_mul,
          List.map_cons, List.prod_cons]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨_ | ⟨x, l⟩, rfl⟩ : ∃ l : List X, FreeMonoid.ofList l = w := ⟨w.toList, rfl⟩
      · exact absurd hw (Nat.succ_ne_zero n).symm
      · refine ⟨ι R x, ⟨x, rfl⟩, basisFreeMonoid R X (FreeMonoid.ofList l),
          ⟨FreeMonoid.ofList l, Nat.succ_injective hw, rfl⟩, ?_⟩
        change _ = basisFreeMonoid R X (FreeMonoid.ofList (x :: l))
        rw [basisFreeMonoid_apply, basisFreeMonoid_apply, FreeMonoid.toList_ofList,
          FreeMonoid.toList_ofList, List.map_cons, List.prod_cons]

/-- `Vⁿ` is the degree-`n` homogeneous component of `FreeAlgebra R X`: an element lies in `Vⁿ`
exactly when its coordinates at all words of length other than `n` vanish. Ours. See more:
Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem mem_span_range_ι_pow_iff (n : ℕ) (a : FreeAlgebra R X) :
    a ∈ Submodule.span R (Set.range (ι R)) ^ n ↔
      ∀ w : FreeMonoid X, w.toList.length ≠ n → (basisFreeMonoid R X).repr a w = 0 := by
  rw [span_range_ι_pow_eq_span_words, Basis.mem_span_image]
  constructor
  · intro h w hw
    by_contra hne
    exact hw (h (Finsupp.mem_support_iff.mpr hne))
  · intro h w hw
    by_contra hne
    exact Finsupp.mem_support_iff.mp hw (h w hne)

/-- The words of length `n` are linearly independent in `FreeAlgebra R X`.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem linearIndependent_words (n : ℕ) :
    LinearIndependent R
      (fun w : {w : FreeMonoid X // w.toList.length = n} => basisFreeMonoid R X w.1) :=
  (basisFreeMonoid R X).linearIndependent.comp Subtype.val Subtype.val_injective

/-- The range of the words of length `n` spans `Vⁿ`.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem span_range_words (n : ℕ) :
    Submodule.span R
        (Set.range fun w : {w : FreeMonoid X // w.toList.length = n} => basisFreeMonoid R X w.1) =
      Submodule.span R (Set.range (ι R)) ^ n := by
  rw [span_range_ι_pow_eq_span_words, Set.image_eq_range]
  rfl

/-- `Vⁿ` is free on the words of length `n`: the basis of `Vⁿ` whose vector at a word
`x₁ ⋯ xₙ` is the product `ι x₁ * ⋯ * ι xₙ`. Ours. See more: Hazewinkel, *Formal groups and
applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
def wordBasis (n : ℕ) :
    Basis {w : FreeMonoid X // w.toList.length = n} R
      (Submodule.span R (Set.range (ι R)) ^ n : Submodule R (FreeAlgebra R X)) :=
  (Basis.span (linearIndependent_words n)).map (LinearEquiv.ofEq _ _ (span_range_words n))

/-- The vector of `wordBasis n` at a word is the product of its generators, in order.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem wordBasis_apply (n : ℕ) (w : {w : FreeMonoid X // w.toList.length = n}) :
    (wordBasis (R := R) n w : FreeAlgebra R X) = (w.1.toList.map (ι R)).prod := by
  rw [wordBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply,
    basisFreeMonoid_apply]

/-- `powerSeriesCompletion R X` is the set of series whose `n`-th coefficient is homogeneous of
degree `n` for every `n`: the product of the homogeneous components. Ours. See more: Hazewinkel,
*Formal groups and applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem mem_powerSeriesCompletion_iff (f : PowerSeries (FreeAlgebra R X)) :
    f ∈ powerSeriesCompletion R X ↔ ∀ n (w : FreeMonoid X), w.toList.length ≠ n →
      (basisFreeMonoid R X).repr (PowerSeries.coeff n f) w = 0 :=
  forall_congr' fun n => mem_span_range_ι_pow_iff n _

variable (R X) in
/-- Coefficient extraction: the `R`-linear isomorphism from `powerSeriesCompletion R X` onto the
product `∏ₙ Vⁿ`, `f ↦ (coeff n f)ₙ`; its inverse is `(yₙ) ↦ ∑ yₙ tⁿ` (`coeffEquiv_symm_coe`),
and it carries the product of series to the Cauchy product (`coeffEquiv_mul`) and `1` to the
unit `(1, 0, 0, …)` (`coeffEquiv_one`). Ours. See more: Hazewinkel, *Formal groups and
applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
def coeffEquiv :
    powerSeriesCompletion R X ≃ₗ[R]
      ((n : ℕ) → (Submodule.span R (Set.range (ι R)) ^ n : Submodule R (FreeAlgebra R X))) where
  toFun f n := ⟨PowerSeries.coeff n (f : PowerSeries (FreeAlgebra R X)), f.2 n⟩
  invFun y := ⟨PowerSeries.mk fun n => (y n : FreeAlgebra R X), fun n => by
    rw [PowerSeries.coeff_mk]
    exact (y n).2⟩
  map_add' f g := by
    funext n
    exact Subtype.ext (map_add _ _ _)
  map_smul' r f := by
    funext n
    exact Subtype.ext (PowerSeries.coeff_smul _ _ _)
  left_inv f := Subtype.ext (PowerSeries.ext fun n =>
    PowerSeries.coeff_mk n fun k => PowerSeries.coeff k (f : PowerSeries (FreeAlgebra R X)))
  right_inv y := by
    funext n
    exact Subtype.ext (PowerSeries.coeff_mk n fun k => (y k : FreeAlgebra R X))

/-- The `n`-th component of `coeffEquiv f` is the `n`-th coefficient of `f`.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem coeffEquiv_apply (f : powerSeriesCompletion R X) (n : ℕ) :
    (coeffEquiv R X f n : FreeAlgebra R X) = PowerSeries.coeff n (f : PowerSeries _) :=
  rfl

/-- The inverse of coefficient extraction is `(yₙ) ↦ ∑ yₙ tⁿ`.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem coeffEquiv_symm_coe
    (y : (n : ℕ) → (Submodule.span R (Set.range (ι R)) ^ n : Submodule R (FreeAlgebra R X))) :
    ((coeffEquiv R X).symm y : PowerSeries (FreeAlgebra R X)) =
      PowerSeries.mk fun n => (y n : FreeAlgebra R X) :=
  rfl

/-- Coefficient extraction carries the product of series to the Cauchy product of the
components: `(f g)ₙ = ∑_{p + q = n} fₚ g_q`. Ours. See more: Hazewinkel, *Formal groups and
applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem coeffEquiv_mul (f g : powerSeriesCompletion R X) (n : ℕ) :
    (coeffEquiv R X (f * g) n : FreeAlgebra R X) =
      ∑ p ∈ Finset.antidiagonal n,
        (coeffEquiv R X f p.1 : FreeAlgebra R X) * (coeffEquiv R X g p.2 : FreeAlgebra R X) :=
  PowerSeries.coeff_mul n (f : PowerSeries (FreeAlgebra R X)) g

/-- Coefficient extraction carries `1` to the unit `(1, 0, 0, …)` of the Cauchy product.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem coeffEquiv_one (n : ℕ) :
    (coeffEquiv R X 1 n : FreeAlgebra R X) = if n = 0 then 1 else 0 := by
  rw [coeffEquiv_apply, OneMemClass.coe_one, PowerSeries.coeff_one]

variable (R X) in
/-- The product `∏ₙ Vⁿ` of the homogeneous components of `FreeAlgebra R X`, a family `(yₙ)` with
`yₙ ∈ Vⁿ`; its ring and `R`-algebra structures are those for which `coeffAlgEquiv` is an
isomorphism, and `gradedSeries_add_apply`, `gradedSeries_mul_apply`, `gradedSeries_one_apply`
show them to be the componentwise sum and the Cauchy product. Ours. See more: Hazewinkel,
*Formal groups and applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
def GradedSeries : Type _ :=
  (n : ℕ) → (Submodule.span R (Set.range (ι R)) ^ n : Submodule R (FreeAlgebra R X))

/-- The ring structure of `∏ₙ Vⁿ` carried over by coefficient extraction.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
instance : Ring (GradedSeries R X) :=
  Equiv.ring (α := GradedSeries R X) (coeffEquiv R X).toEquiv.symm

/-- The `R`-algebra structure of `∏ₙ Vⁿ` carried over by coefficient extraction.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
instance : Algebra R (GradedSeries R X) :=
  Equiv.algebra (α := GradedSeries R X) R (coeffEquiv R X).toEquiv.symm

variable (R X) in
/-- Coefficient extraction as an `R`-algebra isomorphism from `powerSeriesCompletion R X` onto
`∏ₙ Vⁿ` with the Cauchy product, `f ↦ (coeff n f)ₙ`, inverse `(yₙ) ↦ ∑ yₙ tⁿ`. Ours. See more:
Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
def coeffAlgEquiv : powerSeriesCompletion R X ≃ₐ[R] GradedSeries R X :=
  (Equiv.algEquiv (α := GradedSeries R X) R (coeffEquiv R X).toEquiv.symm).symm

/-- The `n`-th component of `coeffAlgEquiv f` is the `n`-th coefficient of `f`.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem coeffAlgEquiv_apply (f : powerSeriesCompletion R X) (n : ℕ) :
    ((coeffAlgEquiv R X f : GradedSeries R X) n : FreeAlgebra R X) =
      PowerSeries.coeff n (f : PowerSeries (FreeAlgebra R X)) :=
  rfl

/-- The inverse of `coeffAlgEquiv` is `(yₙ) ↦ ∑ yₙ tⁿ`.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem coeffAlgEquiv_symm_coe (y : GradedSeries R X) :
    ((coeffAlgEquiv R X).symm y : PowerSeries (FreeAlgebra R X)) =
      PowerSeries.mk fun n => (y n : FreeAlgebra R X) :=
  rfl

/-- The sum in `∏ₙ Vⁿ` is taken componentwise.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem gradedSeries_add_apply (y z : GradedSeries R X) (n : ℕ) :
    ((y + z) n : FreeAlgebra R X) = (y n : FreeAlgebra R X) + (z n : FreeAlgebra R X) := by
  obtain ⟨f, rfl⟩ := (coeffAlgEquiv R X).surjective y
  obtain ⟨g, rfl⟩ := (coeffAlgEquiv R X).surjective z
  rw [← map_add, coeffAlgEquiv_apply, coeffAlgEquiv_apply, coeffAlgEquiv_apply,
    Subalgebra.coe_add, map_add]

/-- The product in `∏ₙ Vⁿ` is the Cauchy product: `(y z)ₙ = ∑_{p + q = n} yₚ z_q`. Ours.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.10), p. 85.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem gradedSeries_mul_apply (y z : GradedSeries R X) (n : ℕ) :
    ((y * z) n : FreeAlgebra R X) =
      ∑ p ∈ Finset.antidiagonal n, (y p.1 : FreeAlgebra R X) * (z p.2 : FreeAlgebra R X) := by
  obtain ⟨f, rfl⟩ := (coeffAlgEquiv R X).surjective y
  obtain ⟨g, rfl⟩ := (coeffAlgEquiv R X).surjective z
  rw [← map_mul, coeffAlgEquiv_apply, Subalgebra.coe_mul, PowerSeries.coeff_mul]
  rfl

/-- The unit of `∏ₙ Vⁿ` is `(1, 0, 0, …)`.
Catalogue: qt-def-algebra-of-formal-power-series-in-two-non-commuting-variable. -/
theorem gradedSeries_one_apply (n : ℕ) :
    ((1 : GradedSeries R X) n : FreeAlgebra R X) = if n = 0 then 1 else 0 := by
  rw [← map_one (coeffAlgEquiv R X), coeffAlgEquiv_apply, OneMemClass.coe_one,
    PowerSeries.coeff_one]

end FreeAlgebra.FurtherChecks

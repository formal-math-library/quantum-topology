import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Completions of monoid algebras

The monoid algebra `A[M]` of a commutative monoid `M` with an element `q` has a completion along
`q`. It is functorial in `M` and `q`. Modulo `qⁿ` each of its elements is a sum `∑ aₘ m`, and such a
sum is a multiple of `qⁿ` only if `qⁿ` divides each `m` in it.

## Main definitions

* `ComplementaryLemmas.CompletedMonoidAlgebra.functor`: the completion of `A[M]` along `q`.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.CompletedMonoidAlgebra

section Ring

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {r : R} {s : S} {t : T}

/-- The completion of a ring `R` along an element `r`. -/
abbrev Completion (r : R) : Type := AdicCompletion (Ideal.span {r}) R

theorem isAdicComplete (r : R) :
    IsAdicComplete (Ideal.span {algebraMap R (Completion r) r}) (Completion r) := by
  have h := (IsAdicComplete.map_algebraMap_iff (S := Completion r) (Ideal.span {r})
    (Completion r)).2 (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton] at h

/-- An element of the completion is a multiple of `rⁿ` if it is zero modulo `rⁿ`. -/
theorem pow_dvd_iff {n : ℕ} (x : Completion r) : algebraMap R (Completion r) r ^ n ∣ x ↔
    AdicCompletion.evalₐ (Ideal.span {r}) n x = 0 := by
  have h0 : (Ideal.span {r} ^ n • ⊤ : Ideal R) = Ideal.span {r} ^ n := Ideal.mul_top _
  have h1 : AdicCompletion.evalₐ (Ideal.span {r}) n x = 0 ↔
      x ∈ (AdicCompletion.eval (Ideal.span {r}) R n).ker :=
    map_eq_zero_iff (Ideal.quotientEquivAlgOfEq R h0) (Ideal.quotientEquivAlgOfEq R h0).injective
  rw [h1, ← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton r),
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  refine exists_congr fun z => ?_
  rw [Algebra.smul_def, map_pow]
  exact ⟨fun h => ⟨trivial, h.symm⟩, fun h => h.2.symm⟩

theorem evalₐ_eq {m n : ℕ} (hmn : m ≤ n) {x : R} {y : Completion r}
    (h : algebraMap R (Completion r) r ^ n ∣ y - algebraMap R (Completion r) x) :
    AdicCompletion.evalₐ (Ideal.span {r}) m y = Ideal.Quotient.mk _ x := by
  have h1 := (pow_dvd_iff _).1 ((pow_dvd_pow _ hmn).trans h)
  rw [map_sub, sub_eq_zero] at h1
  exact h1.trans (AdicCompletion.evalₐ_of _ m x)

/-- Modulo `rⁿ` the elements of the completion are those of `R`. -/
theorem exists_dvd_sub (n : ℕ) (y : Completion r) :
    ∃ x, algebraMap R (Completion r) r ^ n ∣ y - algebraMap R (Completion r) x := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {r}) n y)
  refine ⟨x, (pow_dvd_iff _).2 ?_⟩
  rw [map_sub, ← hx, sub_eq_zero]
  exact (AdicCompletion.evalₐ_of _ n x).symm

theorem dvd_of_algebraMap {n : ℕ} {x : R}
    (h : algebraMap R (Completion r) r ^ n ∣ algebraMap R (Completion r) x) : r ^ n ∣ x := by
  have h1 := ((AdicCompletion.evalₐ_of _ n x).symm.trans ((pow_dvd_iff _).1 h))
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow] at h1
  exact Ideal.mem_span_singleton.1 h1

theorem pow_le_comap {g : R →+* S} (h : g r = s) (n : ℕ) :
    Ideal.span {r} ^ n ≤ (Ideal.span {s} ^ n).comap g :=
  Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, h])

theorem factorPow_comp_quotientMap (g : R →+* S) (h : g r = s) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {s}) hmn).comp ((Ideal.quotientMap _ g
      (pow_le_comap h n)).comp (AdicCompletion.evalₐ (Ideal.span {r}) n).toRingHom) =
    (Ideal.quotientMap _ g (pow_le_comap h m)).comp
      (AdicCompletion.evalₐ (Ideal.span {r}) m).toRingHom := RingHom.ext fun y => by
  obtain ⟨x, hx⟩ := exists_dvd_sub n y
  exact (congrArg (fun u => Ideal.Quotient.factorPow _ hmn
    (Ideal.quotientMap _ g (pow_le_comap h n) u)) (evalₐ_eq le_rfl hx)).trans
      (congrArg (Ideal.quotientMap _ g (pow_le_comap h m)) (evalₐ_eq hmn hx)).symm

/-- The map of completions of a homomorphism `R → S` that sends `r` to `s`. -/
def completionMap (g : R →+* S) (h : g r = s) : Completion r →+* Completion s :=
  AdicCompletion.liftRingHom _ _ (factorPow_comp_quotientMap g h)

theorem evalₐ_completionMap (g : R →+* S) (h : g r = s) {n : ℕ} {x : R} {y : Completion r}
    (hx : algebraMap R (Completion r) r ^ n ∣ y - algebraMap R (Completion r) x) :
    AdicCompletion.evalₐ (Ideal.span {s}) n (completionMap g h y) = Ideal.Quotient.mk _ (g x) :=
  (AdicCompletion.evalₐ_liftRingHom _ _ (factorPow_comp_quotientMap g h) n y).trans
    (congrArg (Ideal.quotientMap _ g (pow_le_comap h n)) (evalₐ_eq le_rfl hx))

theorem completionMap_algebraMap (g : R →+* S) (h : g r = s) (x : R) :
    completionMap g h (algebraMap R _ x) = algebraMap S _ (g x) :=
  AdicCompletion.ext_evalₐ fun n =>
    (evalₐ_completionMap g h (by rw [sub_self]; exact dvd_zero _)).trans
      (AdicCompletion.evalₐ_of _ n _).symm

theorem completionMap_id {g : R →+* R} (hg : g = .id R) (h : g r = r) (y : Completion r) :
    completionMap g h y = y := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  obtain ⟨x, hx⟩ := exists_dvd_sub n y
  rw [evalₐ_completionMap g h hx, evalₐ_eq le_rfl hx, hg, RingHom.id_apply]

theorem completionMap_comp {k : R →+* T} {f : S →+* T} {g : R →+* S} (hk : k = f.comp g)
    (h₁ : k r = t) (h₂ : g r = s) (h₃ : f s = t) (y : Completion r) :
    completionMap k h₁ y = completionMap f h₃ (completionMap g h₂ y) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  obtain ⟨x, hx⟩ := exists_dvd_sub n y
  have h := map_dvd (completionMap g h₂) hx
  rw [map_sub, map_pow, completionMap_algebraMap, completionMap_algebraMap, h₂] at h
  rw [evalₐ_completionMap k h₁ hx, evalₐ_completionMap f h₃ h, hk, RingHom.comp_apply]

end Ring

/-- The commutative monoids with an element `q`. -/
abbrev MonoidWithElement : Type 1 := Under (CommMonCat.of.{0} (Multiplicative ℕ))

/-- The element `q`. -/
abbrev MonoidWithElement.element (M : MonoidWithElement) : M.right :=
  M.hom.hom (Multiplicative.ofAdd (1 : ℕ) : Multiplicative ℕ)

/-- The element `q` of `M` is the image of the generator of `ℕ`. -/
theorem mkIdInitial_to_right_element (M : MonoidWithElement) :
    (Under.mkIdInitial.to M).right.hom (Multiplicative.ofAdd (1 : ℕ) : Multiplicative ℕ) =
      M.element :=
  congrArg (fun f : CommMonCat.of (Multiplicative ℕ) ⟶ M.right =>
    f.hom (Multiplicative.ofAdd (1 : ℕ) : Multiplicative ℕ)) (Under.mkIdInitial_to_right M)

variable (A : Type) [CommRing A]

theorem mapDomainRingHom_element {M N : MonoidWithElement} (f : M ⟶ N) :
    MonoidAlgebra.mapDomainRingHom A f.right.hom (MonoidAlgebra.of A M.right M.element) =
      MonoidAlgebra.of A N.right N.element := by
  have h : f.right.hom M.element = N.element :=
    congrArg (fun g => g.hom (Multiplicative.ofAdd (1 : ℕ) : Multiplicative ℕ)) (Under.w f)
  rw [← h]
  exact MonoidAlgebra.mapDomain_single

/-- The completion of the monoid algebra `A[M]` along `q`, as a functor of `M` and `q`. -/
def functor : MonoidWithElement ⥤ CommRingCat.{0} where
  obj M := .of (Completion (MonoidAlgebra.of A M.right M.element))
  map f := CommRingCat.ofHom (completionMap (MonoidAlgebra.mapDomainRingHom A f.right.hom)
    (mapDomainRingHom_element A f))
  map_id M := CommRingCat.hom_ext (RingHom.ext (completionMap_id
    (MonoidAlgebra.mapDomainRingHom_id (R := A) (M := M.right)) (mapDomainRingHom_element A (𝟙 M))))
  map_comp f g := CommRingCat.hom_ext (RingHom.ext (completionMap_comp
    (MonoidAlgebra.mapDomainRingHom_comp g.right.hom f.right.hom)
    (mapDomainRingHom_element A (f ≫ g)) (mapDomainRingHom_element A f)
    (mapDomainRingHom_element A g)))

variable {A} in
/-- A multiple of `qⁿ` in `A[M]` is a sum of elements of `M` that `qⁿ` divides. -/
theorem pow_dvd_of_mem_support {M : Type} [CommMonoid M] {q : M} {n : ℕ} {x : MonoidAlgebra A M}
    (h : MonoidAlgebra.of A M q ^ n ∣ x) {m : M} (hm : m ∈ x.coeff.support) : q ^ n ∣ m := by
  classical
  obtain ⟨y, rfl⟩ := h
  rw [← map_pow] at hm
  obtain ⟨m', -, rfl⟩ := Finset.mem_image.1
    (MonoidAlgebra.support_coeff_single_mul_subset y 1 (q ^ n) hm)
  exact dvd_mul_right _ _

variable (M : MonoidWithElement)

/-- The map from `A[M]` to its completion. -/
def toCompletion : MonoidAlgebra A M.right →+* (functor A).obj M :=
  algebraMap _ (Completion (MonoidAlgebra.of A M.right M.element))

/-- The map from `A` to the completion. -/
def ofBase : A →+* (functor A).obj M :=
  (toCompletion A M).comp (algebraMap A _)

/-- The elements of `M` as elements of the completion. -/
def ofMonoid : M.right →* (functor A).obj M :=
  (toCompletion A M).toMonoidHom.comp (MonoidAlgebra.of A _)

variable {M} {N : MonoidWithElement} (f : M ⟶ N)

theorem map_toCompletion (x : MonoidAlgebra A M.right) : (functor A).map f (toCompletion A M x) =
    toCompletion A N (MonoidAlgebra.mapDomainRingHom A f.right.hom x) :=
  completionMap_algebraMap _ (mapDomainRingHom_element A f) x

theorem map_ofBase (a : A) : (functor A).map f (ofBase A M a) = ofBase A N a :=
  (map_toCompletion A f _).trans (congrArg (toCompletion A N) (by simp))

theorem map_ofMonoid (m : M.right) :
    (functor A).map f (ofMonoid A M m) = ofMonoid A N (f.right m) :=
  (map_toCompletion A f _).trans (congrArg (toCompletion A N) (by simp))

variable {A}

theorem sum_eq (a : M.right →₀ A) : (a.sum fun m x => ofMonoid A M m * ofBase A M x) =
    toCompletion A M (.ofCoeff a) := by
  refine Eq.trans ?_ (congrArg (toCompletion A M) (MonoidAlgebra.sum_coeff_single (.ofCoeff a)))
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun m _ => (map_mul (toCompletion A M) _ _).symm.trans
    (congrArg (toCompletion A M) ?_)
  simp [MonoidAlgebra.single_mul_single]

/-- Up to multiples of `qⁿ` the elements of the completion are the sums `∑ aₘ m`. -/
theorem exists_dvd_sub_sum (n : ℕ) (y : (functor A).obj M) : ∃ a : M.right →₀ A,
    ofMonoid A M M.element ^ n ∣ y - a.sum fun m x => ofMonoid A M m * ofBase A M x := by
  obtain ⟨x, hx⟩ := exists_dvd_sub n y
  exact ⟨x.coeff, sum_eq x.coeff ▸ hx⟩

/-- The elements of `M` in a sum `∑ aₘ m` that is a multiple of `qⁿ` are multiples of `qⁿ`. -/
theorem pow_dvd_of_dvd_sum {n : ℕ} {a : M.right →₀ A}
    (h : ofMonoid A M M.element ^ n ∣ a.sum fun m x => ofMonoid A M m * ofBase A M x)
    {m : M.right} (hm : m ∈ a.support) : M.element ^ n ∣ m := by
  rw [sum_eq] at h
  exact pow_dvd_of_mem_support (dvd_of_algebraMap h) hm

variable (A M) in
theorem isAdicComplete_functor :
    IsAdicComplete (Ideal.span {ofMonoid A M M.element}) ((functor A).obj M) :=
  isAdicComplete (MonoidAlgebra.of A M.right M.element)

end ComplementaryLemmas.CompletedMonoidAlgebra

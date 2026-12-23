/-
Linear maps over a polynomial ring whose entries count finite sets of points.
-/
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount
import Canon.Lemmas.FloerAnalysis.MINUS.DegenerationAlgebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Maps that count points with exponents

The minus differential, continuation maps and triangle maps send a generator `x` to the sum of
`U^k y` over finitely many points that come with a generator `y` and an exponent `k`.  Here is the
map of such a family of points, and the rule by which two composites agree: the pairs of points
with a given sum of exponents are even in number over every value of a map on them.

## Main definitions

* `FloerAnalysis.CountedMap.map N`: the map that counts the points `N k x y`.

## Main results

* `FloerAnalysis.CountedMap.coeff_map`: its coefficients.
* `FloerAnalysis.CountedMap.coeff_comp`: the coefficients of a composite.
* `FloerAnalysis.CountedMap.comp_eq_comp_of_fibers`: two composites agree.
* `FloerAnalysis.CountedMap.natCard_pairs`: pairs of points over related classes, counted by
  exponents, are the pairs over the classes.
-/

noncomputable section

namespace FloerAnalysis.CountedMap

variable {l : ℕ} {G H H' K : Type*}

/-- The composable pairs of points with exponents adding up to `k`. -/
abbrev Pairs (F : (Fin l →₀ ℕ) → G → H → Type*) (F' : (Fin l →₀ ℕ) → H → K → Type*)
    (k : Fin l →₀ ℕ) (x : G) (z : K) :=
  Σ y : H, Σ p : ↥(Finset.HasAntidiagonal.antidiagonal k), F p.1.1 x y × F' p.1.2 y z

/-- The map that sends a generator `x` to the sum of `U^k y` over the points of `N k x y`,
counted modulo two. -/
def map (N : (Fin l →₀ ℕ) → G → H → Type*) :
    (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (H →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  Finsupp.linearCombination _ fun x => ∑ᶠ y, Finsupp.single y
    (∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k (Nat.card (N k x y) : ZMod 2))

/-- The coefficient of `U^k y` in the image of `x` is the number of the points of `N k x y`, when
only finitely many exponents have points. -/
theorem coeff_map [Finite H] {N : (Fin l →₀ ℕ) → G → H → Type*}
    (hexp : ∀ x y, {k | Nonempty (N k x y)}.Finite) (x : G) (y : H) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (map N (Finsupp.single x 1) y) = (Nat.card (N k x y) : ZMod 2) := by
  classical
  have hz : ∀ j ∉ (hexp x y).toFinset, (Nat.card (N j x y) : ZMod 2) = 0 := fun j hj => by
    have : IsEmpty (N j x y) := not_nonempty_iff.1 fun h => hj ((hexp x y).mem_toFinset.2 h)
    simp
  rw [map, BrokenCount.linearCombination_single_apply,
    finsum_eq_sum_of_support_subset _ (s := (hexp x y).toFinset) (fun j hj => ?_)]
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hz k h).symm
  · by_contra h
    rw [Function.mem_support, hz j h] at hj
    exact hj (map_zero _)

/-- The coefficients of a composite of maps that count points count the composable pairs. -/
theorem coeff_comp [Finite H] {F : (Fin l →₀ ℕ) → G → H → Type*}
    {F' : (Fin l →₀ ℕ) → H → K → Type*}
    [∀ k x y, Finite (F k x y)] [∀ k y z, Finite (F' k y z)]
    {f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (H →₀ MvPolynomial (Fin l) (ZMod 2))}
    {g : (H →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (K →₀ MvPolynomial (Fin l) (ZMod 2))}
    (hf : ∀ x y k, MvPolynomial.coeff k (f (Finsupp.single x 1) y) =
      (Nat.card (F k x y) : ZMod 2))
    (hg : ∀ y z k, MvPolynomial.coeff k (g (Finsupp.single y 1) z) =
      (Nat.card (F' k y z) : ZMod 2))
    (x : G) (z : K) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (g (f (Finsupp.single x 1)) z) =
      (Nat.card (Pairs F F' k x z) : ZMod 2) := by
  classical
  have := Fintype.ofFinite H
  rw [comp_apply_single f g x z, MvPolynomial.coeff_sum, Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [MvPolynomial.coeff_mul, Nat.card_sigma, Nat.cast_sum,
    ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hf, hg, Nat.card_prod, Nat.cast_mul]

/-- **Two composites agree** when the pairs of points with a given sum of exponents, of the one
and of the other, are even in number over every value of a map on them. -/
theorem comp_eq_comp_of_fibers [Finite H] [Finite H']
    {F : (Fin l →₀ ℕ) → G → H → Type*} {F' : (Fin l →₀ ℕ) → H → K → Type*}
    {E : (Fin l →₀ ℕ) → G → H' → Type*} {E' : (Fin l →₀ ℕ) → H' → K → Type*}
    [∀ k x y, Finite (F k x y)] [∀ k y z, Finite (F' k y z)]
    [∀ k x y, Finite (E k x y)] [∀ k y z, Finite (E' k y z)]
    {f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (H →₀ MvPolynomial (Fin l) (ZMod 2))}
    {f' : (H →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (K →₀ MvPolynomial (Fin l) (ZMod 2))}
    {e : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (H' →₀ MvPolynomial (Fin l) (ZMod 2))}
    {e' : (H' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (K →₀ MvPolynomial (Fin l) (ZMod 2))}
    (hf : ∀ x y k, MvPolynomial.coeff k (f (Finsupp.single x 1) y) =
      (Nat.card (F k x y) : ZMod 2))
    (hf' : ∀ y z k, MvPolynomial.coeff k (f' (Finsupp.single y 1) z) =
      (Nat.card (F' k y z) : ZMod 2))
    (he : ∀ x y k, MvPolynomial.coeff k (e (Finsupp.single x 1) y) =
      (Nat.card (E k x y) : ZMod 2))
    (he' : ∀ y z k, MvPolynomial.coeff k (e' (Finsupp.single y 1) z) =
      (Nat.card (E' k y z) : ZMod 2))
    {C : (Fin l →₀ ℕ) → G → K → Type*}
    (j : ∀ k x z, Pairs F F' k x z ⊕ Pairs E E' k x z → C k x z)
    (heven : ∀ k x z φ, (Nat.card {t // j k x z t = φ} : ZMod 2) = 0) :
    f' ∘ₗ f = e' ∘ₗ e := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => MvPolynomial.ext _ _
    fun k => ?_)
  have h := BrokenCount.natCard_eq_zero_of_fibers (j k x z) (heven k x z)
  rw [Nat.card_sum, Nat.cast_add, ← coeff_comp hf hf' x z k, ← coeff_comp he he' x z k] at h
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  exact (CharTwo.add_eq_zero).1 h

/-- The pairs of points over two families of classes are finitely many. -/
theorem finite_pairs [Finite H] {C D : H → Type*} {p : ∀ y, C y → Prop} {q : ∀ y, D y → Prop}
    {A : ∀ y, C y → Type*} {B : ∀ y, D y → Type*}
    (hA : ∀ y, Finite (Σ φ : {φ // p y φ}, A y φ.1))
    (hB : ∀ y, Finite (Σ ψ : {ψ // q y ψ}, B y ψ.1)) (r : ∀ y, C y → D y → Prop) :
    Finite (Σ (y : H) (φ : {φ // p y φ}) (ψ : {ψ // q y ψ ∧ r y φ.1 ψ}), A y φ.1 × B y ψ.1) := by
  refine Finite.of_injective
    (β := Σ y : H, (Σ φ : {φ // p y φ}, A y φ.1) × Σ ψ : {ψ // q y ψ}, B y ψ.1)
    (fun t => ⟨t.1, ⟨t.2.1, t.2.2.2.1⟩, ⟨t.2.2.1.1, t.2.2.1.2.1⟩, t.2.2.2.2⟩) ?_
  rintro ⟨y, φ, ⟨ψ, hψ⟩, a, b⟩ ⟨y', φ', ⟨ψ', hψ'⟩, a', b'⟩ e
  cases e
  rfl

/-- The composable pairs of points over related classes, counted by exponents, are the pairs over
the classes, when every class has one exponent and those of related classes add up to `k`. -/
theorem natCard_pairs {C : G → H → Type*} {D : H → K → Type*}
    {S : (Fin l →₀ ℕ) → ∀ x y, C x y → Prop} {S' : (Fin l →₀ ℕ) → ∀ y z, D y z → Prop}
    {A : ∀ x y, C x y → Type*} {B : ∀ y z, D y z → Type*} {k : Fin l →₀ ℕ} {x : G} {z : K}
    {p : ∀ y, C x y → Prop} {q : ∀ y, D y z → Prop} (r : ∀ y, C x y → D y z → Prop)
    (hp : ∀ c y φ, S c x y φ → p y φ) (hq : ∀ c y ψ, S' c y z ψ → q y ψ)
    (hS : ∀ c c' y φ, S c x y φ → S c' x y φ → c = c')
    (hex : ∀ y φ ψ, p y φ → q y ψ → r y φ ψ → A x y φ → B y z ψ →
      ∃ c : ↥(Finset.HasAntidiagonal.antidiagonal k), S c.1.1 x y φ ∧ S' c.1.2 y z ψ) :
    Nat.card {t : Pairs (fun c x y => Σ φ : {φ // S c x y φ}, A x y φ.1)
        (fun c y z => Σ ψ : {ψ // S' c y z ψ}, B y z ψ.1) k x z //
          r t.1 t.2.2.1.1.1 t.2.2.2.1.1} =
      Nat.card (Σ (y : H) (φ : {φ // p y φ}) (ψ : {ψ // q y ψ ∧ r y φ.1 ψ}),
        A x y φ.1 × B y z ψ.1) := by
  choose c hc using fun s : Σ (y : H) (φ : {φ // p y φ}) (ψ : {ψ // q y ψ ∧ r y φ.1 ψ}),
      A x y φ.1 × B y z ψ.1 => hex s.1 s.2.1.1 s.2.2.1.1 s.2.1.2 s.2.2.1.2.1 s.2.2.1.2.2
        s.2.2.2.1 s.2.2.2.2
  refine Nat.card_congr
    { toFun := fun t => ⟨t.1.1, ⟨t.1.2.2.1.1.1, hp _ _ _ t.1.2.2.1.1.2⟩,
        ⟨t.1.2.2.2.1.1, hq _ _ _ t.1.2.2.2.1.2, t.2⟩, t.1.2.2.1.2, t.1.2.2.2.2⟩
      invFun := fun s => ⟨⟨s.1, c s, ⟨⟨s.2.1.1, (hc s).1⟩, s.2.2.2.1⟩,
        ⟨s.2.2.1.1, (hc s).2⟩, s.2.2.2.2⟩, s.2.2.1.2.2⟩
      left_inv := ?_
      right_inv := fun _ => rfl }
  rintro ⟨⟨y, c', ⟨⟨φ, hφ⟩, a⟩, ⟨ψ, hψ⟩, b⟩, hj⟩
  have key : ∀ c₁ h h', c₁ = c' → (⟨y, c₁, ⟨⟨φ, h⟩, a⟩, ⟨ψ, h'⟩, b⟩ :
      Pairs (fun c x y => Σ φ : {φ // S c x y φ}, A x y φ.1)
        (fun c y z => Σ ψ : {ψ // S' c y z ψ}, B y z ψ.1) k x z) =
      ⟨y, c', ⟨⟨φ, hφ⟩, a⟩, ⟨ψ, hψ⟩, b⟩ := by
    rintro _ _ _ rfl
    rfl
  have h := hS _ _ _ _ (hc ⟨y, ⟨φ, hp _ _ _ hφ⟩, ⟨ψ, hq _ _ _ hψ, hj⟩, a, b⟩).1 hφ
  exact Subtype.ext (key _ _ _ (Subtype.ext (Prod.ext h (add_left_cancel (h ▸
    (Finset.HasAntidiagonal.mem_antidiagonal.1 (c _).2).trans
      (Finset.HasAntidiagonal.mem_antidiagonal.1 c'.2).symm)))))

end FloerAnalysis.CountedMap

end

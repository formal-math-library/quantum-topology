import Canon.AffineVariety.Coordinates
import Canon.Lemmas.AffineVariety.Parametrisation
import Canon.Lemmas.CharacterVariety.InfiniteCyclic
import Canon.Lemmas.CharacterVariety.CharacterSetAlgebraic
import Canon.Lemmas.CharacterVariety.TraceCoordinates
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Tests for coordinate systems

* Consequences of `AffineVariety.IsCoordinateSystem`: the members are regular functions, every
  regular function is a polynomial in them, they separate points, and the ring of regular
  functions is the polynomial ring modulo the ideal of the image.  Two coordinate systems for
  the same ring are equivalent through polynomial maps and give isomorphic coordinate rings.
* The model case: on a subset of an affine space the coordinate functions form a coordinate
  system exactly when the subset is algebraic, and then the coordinate systems are the
  families that generate the ring of polynomial functions.
* Examples on the affine line (the identity, the parabola) and non-examples, one for each
  clause of the definition (a ring that is too small, a family that does not separate points,
  the cuspidal cubic, the punctured line).
* The source's case: on the set of characters of the infinite cyclic group the trace function
  of a generator is a coordinate system, that of its square is not; for a group with generators
  `a 0, …, a (n-1)` the trace functions of the ordered products of the generators are a
  coordinate system; on the set of characters of any group the coordinate systems are the
  families generating the ring of trace functions, which gives the last assertion of the
  source's Theorem 3 from the first.
-/

namespace AffineVariety

section General

variable {k : Type*} [Field k] {V : Type*} {σ : Type*}

/-- Property. The members of a coordinate system are regular functions. -/
theorem IsCoordinateSystem.mem {A : Subalgebra k (V → k)} {f : σ → V → k}
    (h : IsCoordinateSystem A f) (i : σ) : f i ∈ A :=
  h.1 ▸ Algebra.subset_adjoin (Set.mem_range_self i)

/-- Property. Every regular function is a polynomial in the members of a coordinate system. -/
theorem IsCoordinateSystem.exists_eval_eq {A : Subalgebra k (V → k)} {f : σ → V → k}
    (h : IsCoordinateSystem A f) {a : V → k} (ha : a ∈ A) :
    ∃ p : MvPolynomial σ k, ∀ v, a v = MvPolynomial.eval (fun i => f i v) p := by
  rw [← h.1, Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := ha
  exact ⟨p, fun v => aeval_pi_apply f p v⟩

/-- Property. With a coordinate system, two points at which all regular functions agree are
equal. -/
theorem IsCoordinateSystem.eq_of_forall_mem_eq {A : Subalgebra k (V → k)} {f : σ → V → k}
    (h : IsCoordinateSystem A f) {v w : V} (hvw : ∀ a ∈ A, a v = a w) : v = w :=
  h.2.1 (funext fun i => hvw _ (h.mem i))

/-- The polynomials vanishing on the image of a family of functions are those that vanish
when the functions are substituted for the variables. -/
theorem ker_aeval_eq_vanishingIdeal (f : σ → V → k) :
    RingHom.ker (MvPolynomial.aeval f : MvPolynomial σ k →ₐ[k] (V → k)) =
      MvPolynomial.vanishingIdeal k (Set.range fun (v : V) (i : σ) => f i v) := by
  ext q
  rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · rintro hq _ ⟨v, rfl⟩
    have h := congrFun hq v
    rw [aeval_pi_apply] at h
    rw [MvPolynomial.aeval_eq_eval]
    exact h
  · intro hq
    funext v
    rw [aeval_pi_apply]
    have h := hq _ ⟨v, rfl⟩
    rw [MvPolynomial.aeval_eq_eval] at h
    exact h

/-- Property. The ring of regular functions of a set with a coordinate system is the quotient
of the polynomial ring by the ideal of the polynomials vanishing on the image, the class of
the `i`-th variable corresponding to the `i`-th coordinate function. -/
theorem IsCoordinateSystem.exists_algEquiv_quotient_vanishingIdeal
    {A : Subalgebra k (V → k)} {f : σ → V → k} (h : IsCoordinateSystem A f) :
    ∃ e : (MvPolynomial σ k ⧸
        MvPolynomial.vanishingIdeal k (Set.range fun (v : V) (i : σ) => f i v)) ≃ₐ[k] A,
      ∀ i, (e (Ideal.Quotient.mk _ (MvPolynomial.X i)) : V → k) = f i := by
  have hrange : (MvPolynomial.aeval f : MvPolynomial σ k →ₐ[k] (V → k)).range = A := by
    rw [← Algebra.adjoin_range_eq_range_aeval, h.1]
  let φ : MvPolynomial σ k →ₐ[k] (V → k) := MvPolynomial.aeval f
  let e₁ : (MvPolynomial σ k ⧸ RingHom.ker φ) ≃ₐ[k] φ.range :=
    Ideal.quotientKerEquivRange φ
  let e₂ : (MvPolynomial σ k ⧸
        MvPolynomial.vanishingIdeal k (Set.range fun (v : V) (i : σ) => f i v)) ≃ₐ[k]
      (MvPolynomial σ k ⧸ RingHom.ker φ) :=
    Ideal.quotientEquivAlgOfEq k (ker_aeval_eq_vanishingIdeal f).symm
  let e₃ : φ.range ≃ₐ[k] A := Subalgebra.equivOfEq _ _ hrange
  refine ⟨(e₂.trans e₁).trans e₃, fun i => ?_⟩
  simp [e₁, e₂, e₃, φ, Ideal.quotientKerEquivRange]

/-- Property. Two coordinate systems for the same ring of regular functions are equivalent
through polynomial maps: every member of each is a polynomial in the members of the other. -/
theorem IsCoordinateSystem.exists_polynomial_maps {τ : Type*} {A : Subalgebra k (V → k)}
    {f : σ → V → k} {g : τ → V → k} (hf : IsCoordinateSystem A f)
    (hg : IsCoordinateSystem A g) :
    ∃ (P : τ → MvPolynomial σ k) (Q : σ → MvPolynomial τ k),
      (∀ j v, g j v = MvPolynomial.eval (fun i => f i v) (P j)) ∧
        ∀ i v, f i v = MvPolynomial.eval (fun j => g j v) (Q i) := by
  choose P hP using fun j => hf.exists_eval_eq (hg.mem j)
  choose Q hQ using fun i => hg.exists_eval_eq (hf.mem i)
  exact ⟨P, Q, hP, hQ⟩

/-- Property. The coordinate rings given by two coordinate systems for the same ring of
regular functions are isomorphic: the classes of two polynomials correspond exactly when the
polynomials define the same function. -/
theorem IsCoordinateSystem.exists_algEquiv_quotient_quotient {τ : Type*}
    {A : Subalgebra k (V → k)} {f : σ → V → k} {g : τ → V → k} (hf : IsCoordinateSystem A f)
    (hg : IsCoordinateSystem A g) :
    ∃ e : (MvPolynomial σ k ⧸
          MvPolynomial.vanishingIdeal k (Set.range fun (v : V) (i : σ) => f i v)) ≃ₐ[k]
        (MvPolynomial τ k ⧸
          MvPolynomial.vanishingIdeal k (Set.range fun (v : V) (j : τ) => g j v)),
      ∀ (p : MvPolynomial σ k) (q : MvPolynomial τ k),
        e (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q ↔
          ∀ v, MvPolynomial.eval (fun i => f i v) p =
            MvPolynomial.eval (fun j => g j v) q := by
  obtain ⟨e₁, h₁⟩ := hf.exists_algEquiv_quotient_vanishingIdeal
  obtain ⟨e₂, h₂⟩ := hg.exists_algEquiv_quotient_vanishingIdeal
  have key₁ : ∀ p : MvPolynomial σ k, ∀ v,
      (e₁ (Ideal.Quotient.mk _ p) : V → k) v = MvPolynomial.eval (fun i => f i v) p := by
    intro p v
    have : (A.val.comp (e₁.toAlgHom.comp (Ideal.Quotient.mkₐ k _))) =
        (MvPolynomial.aeval f : MvPolynomial σ k →ₐ[k] (V → k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using h₁ i
    have h := congrFun (congrArg (fun φ : MvPolynomial σ k →ₐ[k] (V → k) => φ p) this) v
    simpa [aeval_pi_apply] using h
  have key₂ : ∀ q : MvPolynomial τ k, ∀ v,
      (e₂ (Ideal.Quotient.mk _ q) : V → k) v = MvPolynomial.eval (fun j => g j v) q := by
    intro q v
    have : (A.val.comp (e₂.toAlgHom.comp (Ideal.Quotient.mkₐ k _))) =
        (MvPolynomial.aeval g : MvPolynomial τ k →ₐ[k] (V → k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using h₂ i
    have h := congrFun (congrArg (fun φ : MvPolynomial τ k →ₐ[k] (V → k) => φ q) this) v
    simpa [aeval_pi_apply] using h
  refine ⟨e₁.trans e₂.symm, fun p q => ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, Subtype.ext_iff, funext_iff]
  exact forall_congr' fun v => by rw [key₁, key₂]

end General

section Model

variable {k : Type*} [Field k] {σ : Type*}

omit [Field k] in
/-- The points of a subset of an affine space are recovered from their coordinates. -/
theorem range_coordinates (V : Set (σ → k)) :
    (Set.range fun (v : V) (i : σ) => v.1 i) = V := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact v.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Model case. On a subset of an affine space, the coordinate functions form a coordinate
system for the ring of functions which they generate exactly when the subset is algebraic. -/
theorem isCoordinateSystem_coordinates_iff (V : Set (σ → k)) :
    IsCoordinateSystem (Algebra.adjoin k (Set.range fun (i : σ) (v : V) => v.1 i))
      (fun (i : σ) (v : V) => v.1 i) ↔ IsAlgebraicSet V := by
  constructor
  · intro h
    have h2 := h.2.2
    rwa [range_coordinates] at h2
  · intro hV
    exact ⟨rfl, fun _ _ h => Subtype.ext h, by rwa [range_coordinates]⟩

/-- Any two systems of coordinates are equivalent. On an algebraic subset of an affine space, a
family of functions is a coordinate system for the ring of polynomial functions exactly when
it generates that ring. -/
theorem isCoordinateSystem_iff_adjoin_eq {τ : Type*} {V : Set (τ → k)} (hV : IsAlgebraicSet V)
    (f : σ → V → k) :
    IsCoordinateSystem (Algebra.adjoin k (Set.range fun (j : τ) (v : V) => v.1 j)) f ↔
      Algebra.adjoin k (Set.range f) =
        Algebra.adjoin k (Set.range fun (j : τ) (v : V) => v.1 j) :=
  ⟨fun h => h.1, fun h => ⟨h, injective_of_adjoin_eq_adjoin_coordinates h,
    isAlgebraicSet_range_of_adjoin_eq_adjoin_coordinates hV h⟩⟩

end Model

section Line

variable (k : Type*) [Field k]

/-- Example. The identity function is a coordinate system on the affine line with its ring of
polynomial functions. -/
theorem isCoordinateSystem_line_id :
    IsCoordinateSystem (Algebra.adjoin k {(id : k → k)}) (fun _ : Unit => (id : k → k)) := by
  refine ⟨by simp, fun v w h => congrFun h (), ?_⟩
  have h : (Set.range fun (v : k) (_ : Unit) => id v) = Set.univ := by
    ext x
    simp only [id, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x (), rfl⟩
  rw [h]
  exact ⟨∅, by simp⟩

/-- Example. The parabola: `t ↦ (t, t²)` is a coordinate system on the affine line. -/
theorem isCoordinateSystem_line_parabola :
    IsCoordinateSystem (Algebra.adjoin k {(id : k → k)})
      (![id, fun t => t ^ 2] : Fin 2 → k → k) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Algebra.subset_adjoin rfl
      · have h : (fun t : k => t ^ 2) = id * id := by
          funext t
          simp [sq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, h]
        exact mul_mem (Algebra.subset_adjoin rfl) (Algebra.subset_adjoin rfl)
    · refine Algebra.adjoin_le ?_
      rintro _ rfl
      exact Algebra.subset_adjoin ⟨0, rfl⟩
  · intro v w h
    simpa using congrFun h 0
  · refine ⟨{MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2}, ?_⟩
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, forall_eq, map_sub, MvPolynomial.eval_X,
      map_pow, Set.mem_ofPred_eq, sub_eq_zero]
    constructor
    · rintro ⟨t, rfl⟩
      simp
    · intro hx
      refine ⟨x 0, ?_⟩
      funext i
      fin_cases i
      · simp
      · simp [hx]

/-- Non-example (wrong ring). The identity function generates more than the constants, so it
is not a coordinate system for the ring of constant functions on the line. -/
theorem not_isCoordinateSystem_bot_id :
    ¬ IsCoordinateSystem (⊥ : Subalgebra k (k → k)) (fun _ : Unit => (id : k → k)) := by
  intro h
  have h1 := h.mem ()
  rw [Algebra.mem_bot] at h1
  obtain ⟨c, hc⟩ := h1
  have h0 : c = 0 := congrFun hc 0
  have h1' : c = 1 := congrFun hc 1
  exact zero_ne_one (h0.symm.trans h1')

/-- Non-example (points not separated). The empty family generates the constant functions on
a two-point set and its image, the one point of the zero-dimensional affine space, is
algebraic; but it does not tell the two points apart. -/
theorem not_isCoordinateSystem_bool_empty :
    ¬ IsCoordinateSystem (⊥ : Subalgebra k (Bool → k)) (fun i : Empty => i.elim) := by
  intro h
  have h1 := h.2.1 (a₁ := true) (a₂ := false) (funext fun i => i.elim)
  exact Bool.noConfusion h1

variable [Infinite k]

/-- Non-example (not generating). The cuspidal cubic: `t ↦ (t², t³)` is injective with
algebraic image `y² = x³`, but it is not a coordinate system on the affine line, because `t`
is not a polynomial in `t²` and `t³`. -/
theorem not_isCoordinateSystem_line_cusp :
    ¬ IsCoordinateSystem (Algebra.adjoin k {(id : k → k)})
      (![fun t => t ^ 2, fun t => t ^ 3] : Fin 2 → k → k) := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_eval_eq (a := id) (Algebra.subset_adjoin rfl)
  -- the polynomial identity `X = p(X², X³)`
  have hpoly : (Polynomial.X : Polynomial k) =
      MvPolynomial.aeval (![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial k) p := by
    apply Polynomial.funext
    intro t
    have h1 : t = MvPolynomial.eval
        (fun i => (![fun t => t ^ 2, fun t => t ^ 3] : Fin 2 → k → k) i t) p := hp t
    have h2 := MvPolynomial.comp_aeval_apply
      (f := (![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial k))
      (Polynomial.aeval t : Polynomial k →ₐ[k] k) p
    have h3 : (fun i => Polynomial.aeval t
          ((![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial k) i)) =
        fun i => (![fun t => t ^ 2, fun t => t ^ 3] : Fin 2 → k → k) i t := by
      funext i
      fin_cases i <;> simp
    rw [h3, MvPolynomial.aeval_eq_eval, Polynomial.coe_aeval_eq_eval] at h2
    rw [Polynomial.eval_X, h2]
    exact h1
  -- the coefficient of `X` vanishes on the right
  have hcoeff : ∀ q : MvPolynomial (Fin 2) k, (MvPolynomial.aeval
      (![Polynomial.X ^ 2, Polynomial.X ^ 3] : Fin 2 → Polynomial k) q).coeff 1 = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · simp [Polynomial.coeff_mul_X_pow']
      · simp [Polynomial.coeff_mul_X_pow']
  have h4 := congrArg (fun q : Polynomial k => q.coeff 1) hpoly
  simp only [Polynomial.coeff_X_one, hcoeff] at h4
  exact one_ne_zero h4

/-- Non-example (image not closed). The punctured line: the inclusion of the nonzero elements
generates the ring of polynomial functions and is injective, but its image is not an algebraic
subset of the line, so it is not a coordinate system. -/
theorem not_isCoordinateSystem_punctured_line :
    ¬ IsCoordinateSystem (Algebra.adjoin k {(fun t : {t : k // t ≠ 0} => (t : k))})
      (fun (_ : Unit) (t : {t : k // t ≠ 0}) => (t : k)) := by
  intro h
  obtain ⟨S, hS⟩ := h.2.2
  -- every polynomial of `S` vanishes off the origin, hence vanishes identically
  have hzero : ∀ p ∈ S, p = 0 := by
    intro p hp
    have hX : p * MvPolynomial.X () = 0 := by
      apply MvPolynomial.funext
      intro x
      by_cases hx : x () = 0
      · simp [hx]
      · have hmem : x ∈ Set.range
            (fun (t : {t : k // t ≠ 0}) (_ : Unit) => (t : k)) := ⟨⟨x (), hx⟩, rfl⟩
        rw [hS] at hmem
        simp [hmem p hp]
    rcases mul_eq_zero.1 hX with h0 | h0
    · exact h0
    · exact absurd h0 (MvPolynomial.X_ne_zero ())
  have hmem : (fun _ : Unit => (0 : k)) ∈ Set.range
      (fun (t : {t : k // t ≠ 0}) (_ : Unit) => (t : k)) := by
    rw [hS]
    intro p hp
    simp [hzero p hp]
  obtain ⟨t, ht⟩ := hmem
  exact t.2 (congrFun ht ())

end Line

section Characters

open CharacterVariety

/-- Source case. On the set of characters of the infinite cyclic group, the trace function of
a generator is a coordinate system for the ring generated by all trace functions: the set of
characters is the affine line. -/
theorem isCoordinateSystem_characterCoordinateRing_int :
    IsCoordinateSystem (characterCoordinateRing (Multiplicative ℤ))
      (fun _ : Fin 1 => traceFunction (Multiplicative.ofAdd (1 : ℤ))) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range_self _)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨g, rfl⟩
      have hmem : traceFunction (Multiplicative.ofAdd (1 : ℤ)) ∈ Algebra.adjoin ℂ (Set.range
          fun _ : Fin 1 => traceFunction (Multiplicative.ofAdd (1 : ℤ))) :=
        Algebra.subset_adjoin ⟨0, rfl⟩
      refine traceFunction_int_induction (P := fun a => a ∈ Algebra.adjoin ℂ (Set.range
          fun _ : Fin 1 => traceFunction (Multiplicative.ofAdd (1 : ℤ)))) ?_ hmem ?_ g
      · rw [traceFunction_ofAdd_zero]
        exact ofNat_mem _ 2
      · intro a b ha hb
        exact sub_mem (mul_mem ha hmem) hb
  · intro χ χ' h
    exact eq_of_traceFunction_ofAdd_one_eq (congrFun h 0)
  · have h : (Set.range fun (χ : characterSet (Multiplicative ℤ)) (_ : Fin 1) =>
        traceFunction (Multiplicative.ofAdd (1 : ℤ)) χ) = Set.univ := by
      ext x
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨χ, hχ⟩ := exists_traceFunction_ofAdd_one_eq (x 0)
      refine ⟨χ, ?_⟩
      funext i
      rw [hχ]
      congr 1
      exact Subsingleton.elim _ _
    rw [h]
    exact ⟨∅, by simp⟩

/-- Source case, non-example. The trace function of the square of a generator is not a
coordinate system on the set of characters of the infinite cyclic group: the characters with
values `1` and `-1` at the generator both take the value `-1` at its square. -/
theorem not_isCoordinateSystem_characterCoordinateRing_int_two :
    ¬ IsCoordinateSystem (characterCoordinateRing (Multiplicative ℤ))
      (fun _ : Fin 1 => traceFunction (Multiplicative.ofAdd (2 : ℤ))) := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_traceFunction_ofAdd_one_eq 1
  obtain ⟨χ', hχ'⟩ := exists_traceFunction_ofAdd_one_eq (-1)
  have heq : χ = χ' := h.2.1 (funext fun _ => by
    simp only [traceFunction_ofAdd_two_apply, hχ, hχ']
    norm_num)
  rw [heq, hχ'] at hχ
  norm_num at hχ

/-- Source case in general (the theorems of Vogt, Fricke, Horowitz and of Culler and Shalen
quoted by the source). If `a 0, …, a (n-1)` generate the group `G`, then the trace functions
of the ordered products of the `a i` form a coordinate system on the set of characters of `G`:
every trace function is a polynomial in them, they separate the characters, and they embed
the set of characters as an algebraic subset of the affine space. -/
theorem isCoordinateSystem_characterCoordinateRing_orderedProd {G : Type*} [Group G] {n : ℕ}
    (a : Fin n → G)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    IsCoordinateSystem (characterCoordinateRing G)
      (fun I : {I : Finset (Fin n) // I.Nonempty} => traceFunction (orderedProd a I.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨I, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range_self _)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨g, rfl⟩
      refine traceIdentity_mem_of_mem_closure (f := traceFunction (G := G)) a ?_ ?_ _
        (fun I hI => Algebra.subset_adjoin
          (Set.mem_range_self (⟨I, hI⟩ : {I : Finset (Fin n) // I.Nonempty})))
        (ha ▸ Subgroup.mem_top g)
      · funext χ
        obtain ⟨_, ρ, rfl⟩ := χ
        simp [traceFunction, character]
      · intro g h
        funext χ
        obtain ⟨_, ρ, rfl⟩ := χ
        simp only [traceFunction, character, Pi.add_apply, Pi.mul_apply, map_mul, map_inv,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
        exact Matrix.trace_mul_add_trace_mul_adjugate _ _
  · rintro ⟨_, ρ, rfl⟩ ⟨_, η, rfl⟩ h
    exact Subtype.ext ((traceCoordinates_eq_iff_character_eq a ha ρ η).1 h)
  · have h : (Set.range fun (χ : characterSet G) (I : {I : Finset (Fin n) // I.Nonempty}) =>
        traceFunction (orderedProd a I.1) χ) = Set.range (traceCoordinates a) := by
      ext x
      constructor
      · rintro ⟨⟨_, ρ, rfl⟩, rfl⟩
        exact ⟨ρ, rfl⟩
      · rintro ⟨ρ, rfl⟩
        exact ⟨characterMapB ρ, rfl⟩
    rw [h]
    exact isAlgebraicSet_range_traceCoordinates a ha

/-- On the set of characters of a group, a family of functions is a coordinate system for the
ring generated by the trace functions exactly when it generates that ring: any two
parametrisations of the set of characters are equivalent. -/
theorem isCoordinateSystem_characterCoordinateRing_iff {G : Type*} [Group G] {σ : Type*}
    (f : σ → characterSet G → ℂ) :
    IsCoordinateSystem (characterCoordinateRing G) f ↔ Algebra.adjoin ℂ (Set.range f) =
        characterCoordinateRing G :=
  isCoordinateSystem_iff_adjoin_eq (isAlgebraicSet_characterSet G) f

/-- The shape of the source's Theorem 3. If `Φ` is a homomorphism of algebras onto the ring of
regular functions on the set of characters and the elements `x i` generate its domain, then
the functions `-Φ (x i)` form a coordinate system on the set of characters. -/
theorem isCoordinateSystem_neg_of_surjective {G : Type*} [Group G] {B : Type*} [CommRing B]
    [Algebra ℂ B] (Φ : B →ₐ[ℂ] characterCoordinateRing G) (hΦ : Function.Surjective Φ) {ι : Type*}
    (x : ι → B) (hx : Algebra.adjoin ℂ (Set.range x) = ⊤) :
    IsCoordinateSystem (characterCoordinateRing G) fun i => -(Φ (x i) : characterSet G → ℂ) := by
  rw [isCoordinateSystem_characterCoordinateRing_iff]
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact neg_mem (Φ (x i)).2
  · intro a ha
    obtain ⟨b, hb⟩ := hΦ ⟨a, ha⟩
    have key : ∀ b ∈ Algebra.adjoin ℂ (Set.range x), (Φ b : characterSet G → ℂ) ∈
        Algebra.adjoin ℂ (Set.range fun i => -(Φ (x i) : characterSet G → ℂ)) := by
      intro b hb
      induction hb using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        have h := neg_mem (Algebra.subset_adjoin (R := ℂ)
          (s := Set.range fun i => -(Φ (x i) : characterSet G → ℂ)) ⟨i, rfl⟩)
        rwa [neg_neg] at h
      | algebraMap r =>
        rw [AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ r
      | add y z _ _ hy hz =>
        rw [map_add]
        exact add_mem hy hz
      | mul y z _ _ hy hz =>
        rw [map_mul]
        exact mul_mem hy hz
    have h := key b (hx ▸ Algebra.mem_top)
    rwa [hb] at h

end Characters

end AffineVariety

import Canon.AffineVariety.AlgebraicSet
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for algebraic subsets of affine space

Examples (hypersurfaces, solution sets of systems of polynomial equations, points, the cubic
surface `x² + y² + z² - xyz - 4 = 0`), a non-example (the punctured line), closure under
intersections, finite unions and preimages under polynomial maps, the classification of the
algebraic subsets of the line, the link with `MvPolynomial.zeroLocus` and the Nullstellensatz.
-/

namespace AffineVariety

open MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

/-- The whole affine space is algebraic: it is cut out by the empty family. -/
theorem isAlgebraicSet_univ : IsAlgebraicSet (Set.univ : Set (σ → k)) :=
  ⟨∅, by simp⟩

/-- The empty set is algebraic: it is cut out by the constant polynomial `1`. -/
theorem isAlgebraicSet_empty : IsAlgebraicSet (∅ : Set (σ → k)) :=
  ⟨{1}, by simp⟩

/-- A hypersurface, the zero set of one polynomial, is algebraic. -/
theorem isAlgebraicSet_zeroSet (p : MvPolynomial σ k) :
    IsAlgebraicSet {x : σ → k | eval x p = 0} :=
  ⟨{p}, by simp⟩

/-- The solution set of a system of polynomial equations `p i = q i` is algebraic. -/
theorem isAlgebraicSet_setOf_forall_eq {ι : Type*} (p q : ι → MvPolynomial σ k) :
    IsAlgebraicSet {x : σ → k | ∀ i, eval x (p i) = eval x (q i)} := by
  refine ⟨Set.range fun i => p i - q i, ?_⟩
  ext x
  simp [sub_eq_zero]

/-- A point is algebraic: it is cut out by the polynomials `X i - a i`. -/
theorem isAlgebraicSet_singleton (a : σ → k) : IsAlgebraicSet ({a} : Set (σ → k)) := by
  refine ⟨Set.range fun i => X i - C (a i), ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.forall_mem_range, map_sub, eval_X,
    eval_C, sub_eq_zero]
  exact ⟨fun h i => by rw [h], fun h => funext h⟩

/-- The intersection of two algebraic sets is algebraic. -/
theorem isAlgebraicSet_inter {V W : Set (σ → k)} (hV : IsAlgebraicSet V)
    (hW : IsAlgebraicSet W) : IsAlgebraicSet (V ∩ W) := by
  obtain ⟨S, rfl⟩ := hV
  obtain ⟨T, rfl⟩ := hW
  refine ⟨S ∪ T, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun h p hp => hp.elim (h.1 p) (h.2 p),
    fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩⟩

/-- An arbitrary intersection of algebraic sets is algebraic. -/
theorem isAlgebraicSet_iInter {ι : Type*} {V : ι → Set (σ → k)}
    (hV : ∀ i, IsAlgebraicSet (V i)) : IsAlgebraicSet (⋂ i, V i) := by
  choose S hS using hV
  refine ⟨⋃ i, S i, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro h p ⟨i, hp⟩
    have := h i
    rw [hS i] at this
    exact this p hp
  · intro h i
    rw [hS i]
    exact fun p hp => h p ⟨i, hp⟩

/-- The union of two algebraic sets is algebraic: it is cut out by the pairwise products. -/
theorem isAlgebraicSet_union {V W : Set (σ → k)} (hV : IsAlgebraicSet V)
    (hW : IsAlgebraicSet W) : IsAlgebraicSet (V ∪ W) := by
  obtain ⟨S, rfl⟩ := hV
  obtain ⟨T, rfl⟩ := hW
  refine ⟨Set.image2 (· * ·) S T, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.forall_mem_image2, map_mul, mul_eq_zero]
  constructor
  · rintro (h | h) p hp q hq
    · exact Or.inl (h p hp)
    · exact Or.inr (h q hq)
  · intro h
    by_contra hcon
    rw [not_or, not_forall, not_forall] at hcon
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hcon
    rw [Classical.not_imp] at hp hq
    exact (h p hp.1 q hq.1).elim hp.2 hq.2

/-- The algebraic sets are the closed sets of a topology on affine space, the Zariski
topology. -/
theorem exists_topologicalSpace_isClosed_iff :
    ∃ t : TopologicalSpace (σ → k), ∀ V : Set (σ → k), @IsClosed _ t V ↔ IsAlgebraicSet V := by
  refine ⟨TopologicalSpace.ofClosed {V | IsAlgebraicSet V} isAlgebraicSet_empty
    (fun A hA => ?_) (fun V hV W hW => isAlgebraicSet_union hV hW), fun V => ?_⟩
  · rw [Set.sInter_eq_iInter]
    exact isAlgebraicSet_iInter fun V => hA V.2
  · rw [← @isOpen_compl_iff]
    show IsAlgebraicSet Vᶜᶜ ↔ IsAlgebraicSet V
    rw [compl_compl]

/-- A finite set of points is algebraic. -/
theorem isAlgebraicSet_of_finite {V : Set (σ → k)} (hV : V.Finite) : IsAlgebraicSet V := by
  induction V, hV using Set.Finite.induction_on with
  | empty => exact isAlgebraicSet_empty
  | insert _ _ ih => exact isAlgebraicSet_union (isAlgebraicSet_singleton _) ih

/-- Algebraic sets are exactly the zero loci, in Mathlib's sense, of ideals of the polynomial
ring. -/
theorem isAlgebraicSet_iff_zeroLocus (V : Set (σ → k)) :
    IsAlgebraicSet V ↔ ∃ I : Ideal (MvPolynomial σ k), V = zeroLocus k I := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨Ideal.span S, by rw [zeroLocus_span]; rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨I, rfl⟩

/-- An algebraic set is cut out by the ideal of all polynomials vanishing on it. -/
theorem zeroLocus_vanishingIdeal_of_isAlgebraicSet {V : Set (σ → k)} (hV : IsAlgebraicSet V) :
    zeroLocus k (vanishingIdeal k V) = V := by
  obtain ⟨S, rfl⟩ := hV
  refine le_antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro x hx p hp
  exact hx p fun y hy => hy p hp

/-- Nullstellensatz: over an algebraically closed field, in finitely many variables, if a
family `S` of polynomials cuts out the set `V`, then `V` is algebraic and the polynomials
vanishing on `V` form the radical of the ideal generated by `S`. -/
theorem isAlgebraicSet_and_vanishingIdeal_eq_radical [IsAlgClosed k] [Finite σ]
    {V : Set (σ → k)} {S : Set (MvPolynomial σ k)}
    (hS : V = {x : σ → k | ∀ p ∈ S, eval x p = 0}) :
    IsAlgebraicSet V ∧ vanishingIdeal k V = (Ideal.span S).radical := by
  refine ⟨⟨S, hS⟩, ?_⟩
  rw [hS, ← vanishingIdeal_zeroLocus_eq_radical (K := k), zeroLocus_span]
  rfl

/-- Nullstellensatz: over an algebraically closed field, in finitely many variables, the
algebraic sets correspond bijectively to the radical ideals of the polynomial ring, an
algebraic set going to the ideal of the polynomials that vanish on it. -/
theorem exists_equiv_isAlgebraicSet_isRadical [IsAlgClosed k] [Finite σ] :
    ∃ e : {V : Set (σ → k) // IsAlgebraicSet V} ≃ {I : Ideal (MvPolynomial σ k) // I.IsRadical},
      ∀ V, (e V : Ideal (MvPolynomial σ k)) = vanishingIdeal k V.1 := by
  have hrad : ∀ V : Set (σ → k), (vanishingIdeal k V).IsRadical := by
    intro V p hp
    obtain ⟨n, hn⟩ := hp
    intro x hx
    have h := hn x hx
    rw [map_pow] at h
    exact eq_zero_of_pow_eq_zero h
  refine ⟨Equiv.ofBijective (fun V => ⟨vanishingIdeal k V.1, hrad V.1⟩) ⟨?_, ?_⟩, fun V => rfl⟩
  · intro V W h
    have h' : vanishingIdeal k V.1 = vanishingIdeal k W.1 := congrArg Subtype.val h
    apply Subtype.ext
    rw [← zeroLocus_vanishingIdeal_of_isAlgebraicSet V.2,
      ← zeroLocus_vanishingIdeal_of_isAlgebraicSet W.2, h']
  · rintro ⟨I, hI⟩
    refine ⟨⟨zeroLocus k I, (isAlgebraicSet_iff_zeroLocus _).2 ⟨I, rfl⟩⟩, Subtype.ext ?_⟩
    show vanishingIdeal k (zeroLocus k I) = I
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]

/-- The preimage of an algebraic set under a polynomial map is algebraic: if `S` cuts out `V`,
the polynomials of `S` composed with the map cut out the preimage. -/
theorem isAlgebraicSet_preimage {τ : Type*} (f : σ → MvPolynomial τ k) {V : Set (σ → k)}
    (hV : IsAlgebraicSet V) : IsAlgebraicSet {x : τ → k | (fun i => eval x (f i)) ∈ V} := by
  obtain ⟨S, rfl⟩ := hV
  refine ⟨bind₁ f '' S, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image]
  refine forall₂_congr fun p _ => ?_
  have h : eval x (bind₁ f p) = eval (fun i => eval x (f i)) p := by
    have h1 := aeval_bind₁ (R := k) (S := k) x f p
    simp only [aeval_eq_eval₂Hom, Algebra.algebraMap_self] at h1
    exact h1
  rw [h]

/-- Over an algebraically closed field, for a polynomial map between affine spaces of finite
dimension: if a family `S` of polynomials cuts out the set `V`, the preimage of `V` is
algebraic, and the polynomials vanishing on the preimage form the radical of the ideal
generated by the polynomials of `S` composed with the map. -/
theorem isAlgebraicSet_preimage_and_vanishingIdeal_eq_radical [IsAlgClosed k] {τ : Type*}
    [Finite τ] (f : σ → MvPolynomial τ k) {V : Set (σ → k)} {S : Set (MvPolynomial σ k)}
    (hS : V = {x : σ → k | ∀ p ∈ S, eval x p = 0}) :
    IsAlgebraicSet {x : τ → k | (fun i => eval x (f i)) ∈ V} ∧
      vanishingIdeal k {x : τ → k | (fun i => eval x (f i)) ∈ V} =
        (Ideal.span (bind₁ f '' S)).radical := by
  refine isAlgebraicSet_and_vanishingIdeal_eq_radical ?_
  subst hS
  ext x
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image]
  refine forall₂_congr fun p _ => ?_
  have h : eval x (bind₁ f p) = eval (fun i => eval x (f i)) p := by
    have h1 := aeval_bind₁ (R := k) (S := k) x f p
    simp only [aeval_eq_eval₂Hom, Algebra.algebraMap_self] at h1
    exact h1
  rw [h]

/-- In finitely many variables, finitely many equations suffice (Hilbert's basis theorem). -/
theorem isAlgebraicSet_iff_exists_finset [Finite σ] (V : Set (σ → k)) :
    IsAlgebraicSet V ↔
      ∃ T : Finset (MvPolynomial σ k), V = {x | ∀ p ∈ T, eval x p = 0} := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg (MvPolynomial σ k)).1 inferInstance
      (Ideal.span S)
    refine ⟨T, ?_⟩
    have h1 := zeroLocus_span (K := k) (S : Set (MvPolynomial σ k))
    have h2 := zeroLocus_span (K := k) (T : Set (MvPolynomial σ k))
    rw [hT, h1] at h2
    simpa using h2
  · rintro ⟨T, rfl⟩
    exact ⟨T, rfl⟩

/-- Evaluating a polynomial in several variables along a polynomial curve gives a polynomial
function of the parameter. -/
theorem eval_comp_polynomial (q : σ → Polynomial k) (p : MvPolynomial σ k) (t : k) :
    eval (fun i => (q i).eval t) p = (aeval q p).eval t := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The algebraic subsets of the affine line are the finite sets and the whole line. -/
theorem isAlgebraicSet_line_iff (V : Set (Unit → k)) :
    IsAlgebraicSet V ↔ V.Finite ∨ V = Set.univ := by
  constructor
  · rintro ⟨S, rfl⟩
    by_cases hS : ∀ p ∈ S, aeval (fun _ : Unit => (Polynomial.X : Polynomial k)) p = 0
    · right
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro p hp
      have := eval_comp_polynomial (fun _ : Unit => (Polynomial.X : Polynomial k)) p (x ())
      simp only [Polynomial.eval_X, hS p hp, Polynomial.eval_zero] at this
      exact this
    · left
      rw [not_forall] at hS
      obtain ⟨p, hp⟩ := hS
      rw [Classical.not_imp] at hp
      have hfin := Polynomial.finite_setOfPred_isRoot hp.2
      refine (hfin.preimage (f := fun x : Unit → k => x ()) ?_).subset ?_
      · intro x _ y _ hxy
        funext u
        exact hxy
      · intro x hx
        have := eval_comp_polynomial (fun _ : Unit => (Polynomial.X : Polynomial k)) p (x ())
        simp only [Polynomial.eval_X] at this
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← this]
        exact hx p hp.1
  · rintro (h | rfl)
    · exact isAlgebraicSet_of_finite h
    · exact isAlgebraicSet_univ

/-- The line with one point removed is not an algebraic subset of the complex line. -/
theorem not_isAlgebraicSet_punctured_line :
    ¬ IsAlgebraicSet {x : Unit → ℂ | x () ≠ 0} := by
  rw [isAlgebraicSet_line_iff]
  rintro (h | h)
  · have hinf : (Set.range fun n : ℕ => fun _ : Unit => ((n : ℂ) + 1)).Infinite := by
      apply Set.infinite_range_of_injective
      intro m n hmn
      have := congrFun hmn ()
      simpa using this
    refine hinf (h.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact Nat.cast_add_one_ne_zero n
  · have : (fun _ : Unit => (0 : ℂ)) ∈ {x : Unit → ℂ | x () ≠ 0} := h ▸ Set.mem_univ _
    exact this rfl

/-- The pair of lines `xy = 0` is an algebraic subset of the complex plane. -/
theorem isAlgebraicSet_pair_of_lines :
    IsAlgebraicSet {v : Fin 2 → ℂ | v 0 * v 1 = 0} :=
  ⟨{X 0 * X 1}, by simp⟩

/-- The cubic surface `x² + y² + z² - xyz - 4 = 0` is an algebraic subset of complex
three-space. -/
theorem isAlgebraicSet_cubic_surface :
    IsAlgebraicSet {v : Fin 3 → ℂ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 0 * v 1 * v 2 - 4 = 0} :=
  ⟨{X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - X 0 * X 1 * X 2 - 4}, by simp⟩

end AffineVariety

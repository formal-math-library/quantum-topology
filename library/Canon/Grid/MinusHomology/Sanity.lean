/-
Tests for the minus version of grid homology as a module.
-/
import Canon.Grid.Complex
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Grid.MinusHomology
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.BlockedSq
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.SignedVariableHomotopy
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.SymmetryHomology
import Canon.Lemmas.Grid.TwoGridSign
import Canon.Lemmas.Grid.VariableHomotopy
import Mathlib.Algebra.Field.ZMod

namespace Grid

namespace Diagram

namespace MinusHomologySanity

variable {n : ℕ} (G : Diagram n)

/-- The differential of the associated graded grid complex on a grid state: the sum over the
empty rectangles without `X` starting at it, each weighted by its sign and by the variables of
the `O`s that it contains. -/
theorem gradedDifferential_state (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (x : Equiv.Perm (Fin n)) :
    G.gradedDifferential k S (Finsupp.single x 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = x ∧ ∀ i, r.rect.chain (i, G.X i) = 0),
        Finsupp.single r.tgt ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
            (r.rect.chain (i, G.O i)).toNat) := by
  unfold gradedDifferential
  rw [Finsupp.linearCombination_single, one_smul]

/-- For the signs of a sign assignment, the differential whose homology is taken is that of the
associated graded grid complex. -/
theorem minusDifferential_sign (k : Type*) [CommRing k] (S : SignAssignment n) :
    G.minusDifferential k S.sign = G.gradedDifferential k S.sign :=
  G.minusDifferential_eq k S.sign (S.isSignFunction k)

/-- Over a ring in which `2 = 0` the signs play no role: the differential whose homology is taken
is that of the associated graded grid complex for any choice of signs. -/
theorem minusDifferential_of_two_eq_zero (k : Type*) [CommRing k] (h : (2 : k) = 0)
    (S : EmptyRectB n → ℤˣ) : G.minusDifferential k S = G.gradedDifferential k S :=
  G.minusDifferential_eq k S (isSignFunction_of_two_eq_zero h S)

/-- Outside these two cases the differential is zero by convention, and the module is the whole
module of chains. -/
theorem minusDifferential_eq_zero_of_not_sign (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (h : (2 : k) ≠ 0) (hS : ¬ ∃ T : SignAssignment n, T.sign = S) :
    G.minusDifferential k S = 0 :=
  G.minusDifferential_eq_zero k S fun h' => h'.elim h hS

/-- For signs that are not those of a sign assignment, over a ring in which `2 ≠ 0`, the minus
homology module is by convention the whole module of chains. -/
theorem minusHomology_of_not_sign (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (h : (2 : k) ≠ 0) (hS : ¬ ∃ T : SignAssignment n, T.sign = S) :
    Nonempty (G.minusHomology k S ≃ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)) :=
  G.nonempty_minusHomology_linearEquiv_chains k S fun h' => h'.elim h hS

/-- The minus homology does not depend on the sign assignment: for two sign assignments the
modules are isomorphic over the polynomial ring, by an isomorphism under which the summands of
each bidegree correspond. -/
theorem minusHomology_signAssignment (k : Type*) [CommRing k] (S₁ S₂ : SignAssignment n) :
    ∃ ε : G.minusHomology k S₁.sign ≃ₗ[MvPolynomial (Fin n) k] G.minusHomology k S₂.sign,
      ∀ (d : ℤ) (s : G.Component → ℚ) (ξ : G.minusHomology k S₁.sign),
        ε ξ ∈ G.minusHomologyPiece k S₂.sign d s ↔ ξ ∈ G.minusHomologyPiece k S₁.sign d s :=
  G.exists_minusHomology_linearEquiv_of_signAssignment S₁ S₂

/-- Over a ring in which `2 = 0` the minus homology module does not depend on the signs. -/
theorem minusHomology_of_two_eq_zero (k : Type*) [CommRing k] (h : (2 : k) = 0)
    (S S' : EmptyRectB n → ℤˣ) : G.minusHomology k S = G.minusHomology k S' :=
  G.minusHomology_eq_of_two_eq_zero h S S'

/-- The differential whose homology is taken squares to zero, for every ring and every choice of
signs: the quotient of its kernel by its image makes sense. -/
theorem minusDifferential_comp_self (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) :
    G.minusDifferential k S ∘ₗ G.minusDifferential k S = 0 :=
  G.minusDifferential_comp_minusDifferential k S

/-- Over a ring in which `2 = 0` the summands of the minus homology module do not depend on the
signs either: the identification of the modules for two choices of signs matches the summands of
each bidegree. -/
theorem minusHomologyPiece_of_two_eq_zero (k : Type*) [CommRing k] (h : (2 : k) = 0)
    (S S' : EmptyRectB n → ℤˣ) :
    ∃ ε : G.minusHomology k S ≃ₗ[MvPolynomial (Fin n) k] G.minusHomology k S',
      ∀ (d : ℤ) (s : G.Component → ℚ) (ξ : G.minusHomology k S),
        ε ξ ∈ G.minusHomologyPiece k S' d s ↔ ξ ∈ G.minusHomologyPiece k S d s := by
  unfold minusHomologyPiece minusHomology
  rw [G.minusDifferential_eq_of_two_eq_zero h S S']
  exact ⟨LinearEquiv.refl _ _, fun d s ξ => Iff.rfl⟩

/-- The minus homology is homology in Mathlib's sense: the homology of the short complex of
modules over the polynomial ring both of whose maps are the differential, for every ring and
every choice of signs. -/
theorem minusHomology_linearEquiv_shortComplex_homology (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) :
    ∃ h : G.minusDifferential k S ∘ₗ G.minusDifferential k S = 0,
      Nonempty (G.minusHomology k S ≃ₗ[MvPolynomial (Fin n) k]
        ((CategoryTheory.ShortComplex.moduleCatMk (G.minusDifferential k S)
          (G.minusDifferential k S) h).homology : ModuleCat (MvPolynomial (Fin n) k))) :=
  ⟨G.minusDifferential_comp_minusDifferential k S,
    G.nonempty_minusHomology_linearEquiv_homology k S⟩

/-- The minus homology is the homology of the associated graded object of the grid complex for
its Alexander filtration. For a sign assignment there is an endomorphism `D` of the grid complex
that lowers the Maslov grading by one, keeps the Alexander multi-grading, and differs from the
differential of the grid complex, on every level `s` of the Alexander filtration, by elements of
the sum of the lower levels `s - e_c` over the components `c`; the minus homology module is the
homology of `D`. -/
theorem minusHomology_associated_graded (k : Type*) [CommRing k] (S : SignAssignment n) :
    ∃ D : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      (∀ (d : ℤ) (s : G.Component → ℚ), ∀ c ∈ G.bigradedPiece k (d + 1) s,
        D c ∈ G.bigradedPiece k d s) ∧
      (∀ (s : G.Component → ℚ), ∀ c ∈ G.alexanderFiltration k s,
        G.gridDifferential k S.sign c - D c ∈
          ⨆ comp : G.Component, G.alexanderFiltration k (s - Pi.single comp 1)) ∧
      (G.minusHomology k S.sign).toModule =
        ModuleCat.of (MvPolynomial (Fin n) k) (endHomology D) := by
  rw [G.gridDifferential_sign k S]
  refine ⟨G.gradedDifferential k S.sign,
    fun d s c hc => G.gradedDifferential_mem_bigradedPiece k S.sign hc,
    fun s c hc => G.differential_sub_gradedDifferential_mem k S.sign hc, ?_⟩
  unfold minusHomology
  rw [G.minusDifferential_eq k S.sign (S.isSignFunction k)]

/-- The endomorphism of the previous test is unique: for a sign assignment, the minus homology
module is the homology of every endomorphism of the grid complex that lowers the Maslov grading
by one, keeps the Alexander multi-grading, and differs from the differential of the grid complex
by elements of lower levels of the Alexander filtration. -/
theorem minusHomology_eq_of_differential_sub_mem (k : Type*) [CommRing k] (S : SignAssignment n)
    (D : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))
    (h1 : ∀ (d : ℤ) (s : G.Component → ℚ), ∀ c ∈ G.bigradedPiece k (d + 1) s,
      D c ∈ G.bigradedPiece k d s)
    (h2 : ∀ (s : G.Component → ℚ), ∀ c ∈ G.alexanderFiltration k s,
      G.gridDifferential k S.sign c - D c ∈
        ⨆ comp : G.Component, G.alexanderFiltration k (s - Pi.single comp 1)) :
    (G.minusHomology k S.sign).toModule =
      ModuleCat.of (MvPolynomial (Fin n) k) (endHomology D) := by
  rw [G.gridDifferential_sign k S] at h2
  rw [G.eq_gradedDifferential_of_sub_mem k S.sign D h1 h2]
  unfold minusHomology
  rw [G.minusDifferential_eq k S.sign (S.isSignFunction k)]

/-- The same over the field with two elements, for any choice of signs: the minus homology
module is the homology of the associated graded object of the grid complex. -/
theorem minusHomology_eq_of_differential_sub_mem_zmod_two (S : EmptyRectB n → ℤˣ)
    (D : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[MvPolynomial (Fin n) (ZMod 2)]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)))
    (h1 : ∀ (d : ℤ) (s : G.Component → ℚ), ∀ c ∈ G.bigradedPiece (ZMod 2) (d + 1) s,
      D c ∈ G.bigradedPiece (ZMod 2) d s)
    (h2 : ∀ (s : G.Component → ℚ), ∀ c ∈ G.alexanderFiltration (ZMod 2) s,
      G.gridDifferential (ZMod 2) S c - D c ∈
        ⨆ comp : G.Component, G.alexanderFiltration (ZMod 2) (s - Pi.single comp 1)) :
    (G.minusHomology (ZMod 2) S).toModule =
      ModuleCat.of (MvPolynomial (Fin n) (ZMod 2)) (endHomology D) := by
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) S (by decide)] at h2
  rw [G.eq_gradedDifferential_of_sub_mem (ZMod 2) S D h1 h2]
  unfold minusHomology
  rw [G.minusDifferential_eq (ZMod 2) S (isSignFunction_of_two_eq_zero (by decide) S)]

/-- The two descriptions of the summand `HL⁻_d(G, s)` agree, for a sign assignment: the subgroup
of the minus homology module is isomorphic to the homology in bidegree `(d, s)` of the complex in
which no variable is set to zero. -/
theorem minusHomologyPiece_addEquiv_gridHomology (k : Type*) [CommRing k]
    (S : SignAssignment n) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S.sign ∅ d s ≃+ ↥(G.minusHomologyPiece k S.sign d s)) :=
  G.nonempty_gridHomology_empty_addEquiv_minusHomologyPiece k S.sign (S.isSignFunction k) d s

/-- The two descriptions of the summand `HL⁻_d(G, s)` agree over the field with two elements,
for any choice of signs. -/
theorem minusHomologyPiece_addEquiv_gridHomology_zmod_two (S : EmptyRectB n → ℤˣ) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) S ∅ d s ≃+ ↥(G.minusHomologyPiece (ZMod 2) S d s)) :=
  G.nonempty_gridHomology_empty_addEquiv_minusHomologyPiece (ZMod 2) S
    (isSignFunction_of_two_eq_zero (by decide) S) d s

/-- The variable of the column `i` lowers the Maslov grading by two and the Alexander grading of
the component of `i` by one: it maps the summand of bidegree `(d, s)` of the minus homology
module into the summand of bidegree `(d - 2, s - e)`, with `e` the basis vector of that
component. -/
theorem variable_shifts_bidegree (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) (i : Fin n)
    (d : ℤ) (s : G.Component → ℚ) (h : G.minusHomology k S)
    (hh : h ∈ G.minusHomologyPiece k S d s) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • h ∈
      G.minusHomologyPiece k S (d - 2) (s - Pi.single (G.comp i) 1) :=
  G.X_smul_mem_minusHomologyPiece k S i hh

/-- Over the field with two elements, the variables of two columns of the same component of the
link act in the same way on the minus homology module: it is a module over the polynomial ring
with one variable for each component. -/
theorem variable_smul_eq_of_comp_eq (S : EmptyRectB n → ℤˣ) (i j : Fin n)
    (h : G.comp i = G.comp j) (ξ : G.minusHomology (ZMod 2) S) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • ξ =
      (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) • ξ :=
  G.X_smul_eq_X_smul_of_comp_eq (ZMod 2) S h ξ

/-- The action of the polynomial ring with one variable for each component does not depend on the
marked columns (Proposition 2.12 of Manolescu, Ozsváth, Szabó and Thurston, on homology): over the
field with two elements, if the columns `start i` and `start' i` lie on the same component for
every `i`, every polynomial in the variables numbered by `i` acts on the minus homology module in
the same way through the columns `start` and through the columns `start'`. -/
theorem rename_smul_eq_of_comp_eq {l : ℕ} (S : EmptyRectB n → ℤˣ) (start start' : Fin l → Fin n)
    (h : ∀ i, G.comp (start i) = G.comp (start' i)) (p : MvPolynomial (Fin l) (ZMod 2))
    (ξ : G.minusHomology (ZMod 2) S) :
    MvPolynomial.rename start p • ξ = MvPolynomial.rename start' p • ξ := by
  induction p using MvPolynomial.induction_on generalizing ξ with
  | C a => rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
  | add p q hp hq => rw [map_add, map_add, add_smul, add_smul, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, mul_smul, mul_smul,
      G.X_smul_eq_X_smul_of_comp_eq (ZMod 2) S (h i) ξ, hp]

/-- With the signs of a sign assignment, over any ring of coefficients, the variables of two
columns of the same component of the link act in the same way on the minus homology module. -/
theorem variable_smul_eq_of_comp_eq_sign (k : Type*) [CommRing k] (S : SignAssignment n)
    (i j : Fin n) (h : G.comp i = G.comp j) (ξ : G.minusHomology k S.sign) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • ξ =
      (MvPolynomial.X j : MvPolynomial (Fin n) k) • ξ :=
  G.X_smul_eq_X_smul_of_isSignFunction k (S.isSignFunction k) h ξ

/-- With the signs of a sign assignment, over any ring of coefficients, the action of the
polynomial ring with one variable for each component does not depend on the marked columns. -/
theorem rename_smul_eq_of_comp_eq_sign {l : ℕ} (k : Type*) [CommRing k] (S : SignAssignment n)
    (start start' : Fin l → Fin n) (h : ∀ i, G.comp (start i) = G.comp (start' i))
    (p : MvPolynomial (Fin l) k) (ξ : G.minusHomology k S.sign) :
    MvPolynomial.rename start p • ξ = MvPolynomial.rename start' p • ξ :=
  G.rename_smul_eq_rename_smul k (S.isSignFunction k) start start' h p ξ

/-- If no generator `U^m x` has bidegree `(d, s)`, the summand `HL⁻_d(G, s)` is zero. -/
theorem minusHomologyPiece_eq_bot (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) (d : ℤ)
    (s : G.Component → ℚ)
    (h : ∀ (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ), G.generatorDegree (x, m) ≠ (d, s)) :
    G.minusHomologyPiece k S d s = ⊥ :=
  G.minusHomologyPiece_eq_bot_of_forall_ne k S d s h

/-- The minus version of grid homology is the direct sum of its summands `HL⁻_d(G, s)`: every
class is, in exactly one way, a finite sum of classes of cycles of one bidegree each.  This holds
for all rings of coefficients and all signs. -/
theorem minusHomology_isInternal (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) :
    DirectSum.IsInternal fun p : ℤ × (G.Component → ℚ) => G.minusHomologyPiece k S p.1 p.2 :=
  G.minusHomologyPiece_isInternal k S

/-- The minus homology module is graded over the graded polynomial ring, by the Maslov grading
and the Alexander multi-grading: the monomial `a U^m` maps the summand of bidegree `(d, s)` into
the one in which `d` is lowered by twice the total exponent and `s`, on each component, by the
total exponent of the variables of that component.  With `m = 0` this says that every summand is
stable under the constants. -/
theorem monomial_smul_mem_minusHomologyPiece (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (m : Fin n →₀ ℕ) (a : k) (d : ℤ) (s : G.Component → ℚ) (ξ : G.minusHomology k S)
    (hξ : ξ ∈ G.minusHomologyPiece k S d s) :
    MvPolynomial.monomial m a • ξ ∈ G.minusHomologyPiece k S (d - 2 * ∑ i, (m i : ℤ))
      (fun c => s c - ∑ i ∈ G.columns c, (m i : ℚ)) := by
  refine smul_mem_endHomologyClasses (G.minusDifferential k S) _ _ _ (fun v hv => ?_) hξ
  unfold bigradedPiece at hv ⊢
  refine Submodule.span_induction
    (p := fun v _ => MvPolynomial.monomial m a • v ∈ _) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, m', hdeg, rfl⟩
    have heq : MvPolynomial.monomial m a • Finsupp.single x (MvPolynomial.monomial m' (1 : k)) =
        a • Finsupp.single x (MvPolynomial.monomial (m' + m) (1 : k)) := by
      simp [Finsupp.smul_single, MvPolynomial.monomial_mul, MvPolynomial.smul_monomial, add_comm]
    rw [heq]
    refine Submodule.smul_mem _ a (Submodule.subset_span ⟨x, m' + m, ?_, rfl⟩)
    rw [Prod.ext_iff] at hdeg ⊢
    simp only [generatorDegree] at hdeg ⊢
    refine ⟨?_, funext fun c => ?_⟩
    · rw [← hdeg.1]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
      ring
    · rw [← hdeg.2]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
      ring
  · simp
  · intro x y _ _ hx hy
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  · intro b x _ hx
    rw [smul_comm]
    exact Submodule.smul_mem _ b hx

/-- The minus homology does not depend on where the torus is cut.  If the diagram `G'` is `G`
with its rows shifted cyclically by `a` and its columns by `b`, there is an additive isomorphism
of the modules that takes the variable of the column `i + b` of `G` to that of the column `i` of
`G'` and each summand of `G` to the one of the same Maslov grading and the corresponding
Alexander multi-grading. -/
theorem minusHomology_cyclicPermutation (k : Type*) [CommRing k] (G' : Diagram n) (a b : Fin n)
    (hO : G'.O = finCycle a * G.O * finCycle b) (hX : G'.X = finCycle a * G.X * finCycle b)
    (S S' : SignAssignment n) :
    ∃ Φ : G.minusHomology k S.sign ≃+ G'.minusHomology k S'.sign,
      (∀ (i : Fin n) (ξ : G.minusHomology k S.sign),
        Φ ((MvPolynomial.X (finCycle b i) : MvPolynomial (Fin n) k) • ξ) =
          (MvPolynomial.X i : MvPolynomial (Fin n) k) • Φ ξ) ∧
      ∀ (d : ℤ) (s : G.Component → ℚ) (s' : G'.Component → ℚ),
        (∀ i, s' (G'.comp i) = s (G.comp (finCycle b i))) →
          (G.minusHomologyPiece k S.sign d s).map Φ.toAddMonoidHom =
            G'.minusHomologyPiece k S'.sign d s' := by
  obtain ⟨Φ, hΦ, hP⟩ := exists_minusHomology_addEquiv_of_finCycle (k := k) hO hX S S'
  refine ⟨Φ, fun i ξ => ?_, hP⟩
  rw [hΦ, MvPolynomial.rename_X, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- On the grid diagram of the unknot of grid number two, the transposition is a cycle of the
associated graded grid complex: each of the two rectangles leaving it contains an `X`. -/
theorem unknotTwo_differential_swap (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ) :
    unknotTwo.gradedDifferential k S (Finsupp.single (Equiv.swap 0 1) 1) = 0 :=
  unknotTwo_linearCombination_poly_swap k S

/-- The differential of the associated graded grid complex of the unknot diagram of grid number
two: with signs `ε₀`, `ε₁`, a chain `c` is sent to `c(1) · (ε₀ U_0 + ε₁ U_1)` times the
transposition; the two rectangles leaving the identity state are the cells of the two `O`s. -/
theorem unknotTwo_differential (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ) :
    ∃ ε₀ ε₁ : ℤˣ, ∀ c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k,
      unknotTwo.gradedDifferential k S c =
        Finsupp.single (Equiv.swap 0 1)
          (c 1 * ((((ε₀ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
            (((ε₁ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 1)) :=
  unknotTwo_exists_gradedDifferential_eq k S

/-- Over a non-zero ring, no power of the variable `U_0` times the transposition is a boundary
in the associated graded grid complex of the unknot diagram: its class in `HL⁻` is not killed by
any power of `U_0`. -/
theorem unknotTwo_pow_not_boundary (k : Type*) [CommRing k] [Nontrivial k]
    (S : EmptyRectB 2 → ℤˣ) (j : ℕ) (c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k) :
    unknotTwo.gradedDifferential k S c ≠
      Finsupp.single (Equiv.swap 0 1) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ j) :=
  unknotTwo_gradedDifferential_ne_single_swap_pow k S j c

/-- For a sign assignment, the differential of the associated graded grid complex of the unknot
diagram of grid number two sends a chain `c` to `± c(1) · (U_0 - U_1)` times the transposition:
the laws of a sign assignment for the horizontal and the vertical annuli give the two rectangles
leaving the identity state opposite signs. -/
theorem unknotTwo_differential_signAssignment (k : Type*) [CommRing k] (S : SignAssignment 2) :
    ∃ ε : ℤˣ, ∀ c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k,
      unknotTwo.gradedDifferential k S.sign c =
        Finsupp.single (Equiv.swap 0 1)
          (c 1 * ((((ε : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            (MvPolynomial.X 0 - MvPolynomial.X 1))) :=
  unknotTwo_exists_gradedDifferential_eq_of_signAssignment k S

/-- The minus grid homology of the unknot, from its diagram of grid number two over a domain and
for a sign assignment: the quotient of the polynomial ring in `U_0`, `U_1` by `U_0 - U_1`, that
is, a polynomial ring in one variable, on which both variables act in the same way. -/
theorem unknotTwo_minusHomology (k : Type*) [CommRing k] [IsDomain k] (S : SignAssignment 2) :
    Nonempty (unknotTwo.minusHomology k S.sign ≃ₗ[MvPolynomial (Fin 2) k]
      (MvPolynomial (Fin 2) k ⧸ Ideal.span
        {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})) :=
  unknotTwo_minusHomology_linearEquiv_of_signAssignment k S

/-- The minus grid homology of the unknot over the field with two elements, from its diagram of
grid number two and for any choice of signs: the quotient of the polynomial ring in `U_0`, `U_1`
by `U_0 + U_1`. -/
theorem unknotTwo_minusHomology_zmod_two (S : EmptyRectB 2 → ℤˣ) :
    Nonempty (unknotTwo.minusHomology (ZMod 2) S ≃ₗ[MvPolynomial (Fin 2) (ZMod 2)]
      (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span
        {(MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2))})) := by
  obtain ⟨ε₀, ε₁, h⟩ := unknotTwo_exists_minusHomology_linearEquiv (ZMod 2) S
    (isSignFunction_of_two_eq_zero (by decide) S)
  have hε : ∀ ε : ℤˣ, (((ε : ℤˣ) : ℤ) : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
        rw [← map_ofNat (MvPolynomial.C (σ := Fin 2) (R := ZMod 2)) 2]
        have h3 : (2 : ZMod 2) = 0 := by decide
        rw [h3, map_zero]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linear_combination (-1 : MvPolynomial (Fin 2) (ZMod 2)) * h2
  rwa [hε, hε, one_mul, one_mul] at h

/-- Over a non-zero ring and for a sign assignment, the summand of bidegree `(0, 0)` of the minus
homology of the unknot diagram of grid number two is not zero: it contains the class of the
transposition. -/
theorem unknotTwo_minusHomologyPiece_zero (k : Type*) [CommRing k] [Nontrivial k]
    (S : SignAssignment 2) : unknotTwo.minusHomologyPiece k S.sign 0 (fun _ => 0) ≠ ⊥ :=
  unknotTwo_minusHomologyPiece_ne_bot k S.sign (S.isSignFunction k)

/-- Over the field with two elements and for any choice of signs, the summand of bidegree `(0, 0)`
of the minus homology of the unknot diagram of grid number two is not zero. -/
theorem unknotTwo_minusHomologyPiece_zero_zmod_two (S : EmptyRectB 2 → ℤˣ) :
    unknotTwo.minusHomologyPiece (ZMod 2) S 0 (fun _ => 0) ≠ ⊥ :=
  unknotTwo_minusHomologyPiece_ne_bot (ZMod 2) S (isSignFunction_of_two_eq_zero (by decide) S)

/-- The summands of the minus homology of the unknot diagram of grid number two, for a sign
assignment over the integers: the summand of bidegree `(-2 j, -j)` is infinite cyclic for every
natural number `j`, as in the polynomial ring in one variable of bidegree `(-2, -1)`. -/
theorem unknotTwo_minusHomologyPiece (S : SignAssignment 2) (j : ℕ) :
    Nonempty
      (↥(unknotTwo.minusHomologyPiece ℤ S.sign (-2 * (j : ℤ)) (fun _ => -(j : ℚ))) ≃+ ℤ) := by
  obtain ⟨e⟩ := unknotTwo.nonempty_gridHomology_empty_addEquiv_minusHomologyPiece ℤ S.sign
    (S.isSignFunction ℤ) (-2 * (j : ℤ)) (fun _ => -(j : ℚ))
  rw [unknotTwo.gridHomology_eq ℤ S.sign ∅ (S.isSignFunction ℤ)] at e
  obtain ⟨f⟩ := unknotTwo_blockedHomology_minus ℤ S.sign j
  exact ⟨e.symm.trans f.toAddEquiv⟩

/-- The summands of the minus homology of the unknot diagram of grid number two in all the other
bidegrees are zero, for a sign assignment over the integers. -/
theorem unknotTwo_minusHomologyPiece_eq_bot (S : SignAssignment 2) (d : ℤ)
    (s : unknotTwo.Component → ℚ)
    (h : ∀ j : ℕ, (d, s) ≠ (-2 * (j : ℤ), fun _ => -(j : ℚ))) :
    unknotTwo.minusHomologyPiece ℤ S.sign d s = ⊥ := by
  obtain ⟨e⟩ := unknotTwo.nonempty_gridHomology_empty_addEquiv_minusHomologyPiece ℤ S.sign
    (S.isSignFunction ℤ) d s
  rw [unknotTwo.gridHomology_eq ℤ S.sign ∅ (S.isSignFunction ℤ)] at e
  have hsub : Subsingleton (unknotTwo.blockedHomology ℤ S.sign ∅ d s) :=
    unknotTwo_blockedHomology_minus_subsingleton ℤ S.sign d s h
  have hsub' : Subsingleton ↥(unknotTwo.minusHomologyPiece ℤ S.sign d s) :=
    e.symm.toEquiv.subsingleton
  exact AddSubgroup.eq_bot_of_subsingleton _

/-- Sign assignments exist, so the values over the integers are not empty statements: for some
sign assignment, and then for every one, the minus homology over the integers of the unknot
diagram of grid number two is the quotient of the polynomial ring by `U_0 - U_1`. -/
theorem unknotTwo_minusHomology_int :
    ∃ S : SignAssignment 2,
      Nonempty (unknotTwo.minusHomology ℤ S.sign ≃ₗ[MvPolynomial (Fin 2) ℤ]
        (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span
          {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)})) := by
  obtain ⟨S⟩ := nonempty_signAssignment 2
  exact ⟨S, unknotTwo_minusHomology ℤ S⟩

/-- A link, with half-integral Alexander gradings.  For the grid diagram of the Hopf link of grid
number four and a sign assignment, the summand of the minus homology in Maslov grading `1` and
Alexander multi-grading `(1/2, 1/2)` is infinite cyclic: it is generated by the class of the
state at the lower left corners of the `X`s. -/
theorem hopfFour_minusHomologyPiece (S : SignAssignment 4) :
    Nonempty (↥(hopfFour.minusHomologyPiece ℤ S.sign 1 (fun _ => 1 / 2)) ≃+ ℤ) := by
  obtain ⟨e⟩ := hopfFour.nonempty_gridHomology_empty_addEquiv_minusHomologyPiece ℤ S.sign
    (S.isSignFunction ℤ) 1 (fun _ => 1 / 2)
  rw [hopfFour.gridHomology_eq ℤ S.sign ∅ (S.isSignFunction ℤ)] at e
  obtain ⟨f⟩ := hopfFour_blockedHomology_top ℤ S.sign ∅
  exact ⟨e.symm.trans f.toAddEquiv⟩

/-- For the grid diagram of the Hopf link of grid number four, the summands of the minus homology
whose Alexander gradings add up to at least `1` are zero, except the one of bidegree
`(1, (1/2, 1/2))`; this holds over any ring and for any signs. -/
theorem hopfFour_minusHomologyPiece_eq_bot (k : Type*) [CommRing k] (S : EmptyRectB 4 → ℤˣ)
    (d : ℤ) (s : hopfFour.Component → ℚ) (hs : 1 ≤ ∑ c, s c)
    (h : (d, s) ≠ (1, fun _ => 1 / 2)) : hopfFour.minusHomologyPiece k S d s = ⊥ :=
  hopfFour.minusHomologyPiece_eq_bot_of_forall_ne k S d s fun x m hg =>
    h (hopfFour_generatorDegree_eq_of_one_le (x, m) d s hs hg)

/-- The summands for an explicit sign assignment, positive on the lower row and negative on the
upper one: over the integers the summand of bidegree `(-2 j, -j)` of the unknot diagram of grid
number two is infinite cyclic for every `j`, and all the other summands are zero. -/
theorem unknotTwo_minusHomologyPiece_lowerRowSign :
    (∀ j : ℕ, Nonempty (↥(unknotTwo.minusHomologyPiece ℤ TwoGrid.lowerRowSign.sign
        (-2 * (j : ℤ)) (fun _ => -(j : ℚ))) ≃+ ℤ)) ∧
      ∀ (d : ℤ) (s : unknotTwo.Component → ℚ),
        (∀ j : ℕ, (d, s) ≠ (-2 * (j : ℤ), fun _ => -(j : ℚ))) →
          unknotTwo.minusHomologyPiece ℤ TwoGrid.lowerRowSign.sign d s = ⊥ :=
  ⟨unknotTwo_minusHomologyPiece _, unknotTwo_minusHomologyPiece_eq_bot _⟩

/-- The values on the Hopf link diagram are not empty statements: some sign assignment on the grid
of size four gives an infinite cyclic summand in bidegree `(1, (1/2, 1/2))` and zero summands in
the other bidegrees whose Alexander gradings add up to at least `1`. -/
theorem hopfFour_exists_minusHomologyPiece :
    ∃ S : SignAssignment 4,
      Nonempty (↥(hopfFour.minusHomologyPiece ℤ S.sign 1 (fun _ => 1 / 2)) ≃+ ℤ) ∧
      ∀ (d : ℤ) (s : hopfFour.Component → ℚ), 1 ≤ ∑ c, s c → (d, s) ≠ (1, fun _ => 1 / 2) →
        hopfFour.minusHomologyPiece ℤ S.sign d s = ⊥ := by
  obtain ⟨S⟩ := nonempty_signAssignment 4
  exact ⟨S, hopfFour_minusHomologyPiece S,
    fun d s hs h => hopfFour_minusHomologyPiece_eq_bot ℤ S.sign d s hs h⟩

/-- The bidegrees of the generators of the unknot diagram of grid number two: `U^m` times the
transposition has bidegree `(-2|m|, -|m|)` and `U^m` times the identity state has bidegree
`(-1 - 2|m|, -1 - |m|)`, with `|m| = m 0 + m 1`. -/
theorem unknotTwo_generator_mem_bigradedPiece (k : Type*) [CommRing k] (m : Fin 2 →₀ ℕ) :
    Finsupp.single (Equiv.swap 0 1) (MvPolynomial.monomial m (1 : k)) ∈
        unknotTwo.bigradedPiece k (-2 * ((m 0 : ℤ) + m 1)) (fun _ => -((m 0 : ℚ) + m 1)) ∧
      Finsupp.single 1 (MvPolynomial.monomial m (1 : k)) ∈
        unknotTwo.bigradedPiece k (-1 - 2 * ((m 0 : ℤ) + m 1))
          (fun _ => -1 - ((m 0 : ℚ) + m 1)) := by
  unfold bigradedPiece
  refine ⟨Submodule.subset_span ⟨Equiv.swap 0 1, m, ?_, rfl⟩,
    Submodule.subset_span ⟨1, m, unknotTwo_generatorDegree_one fun i => m i, rfl⟩⟩
  rw [unknotTwo_generatorDegree_swap fun i => m i]
  exact Prod.ext (by ring) (funext fun _ => by ring)

/-- For a sign assignment over the integers, the summand of bidegree `(-2 j, -j)` of the minus
homology of the unknot diagram of grid number two consists of the integer multiples of the class
of `U_0 ^ j` times the transposition. -/
theorem unknotTwo_minusHomologyPiece_generator (S : SignAssignment 2) (j : ℕ) :
    ∃ h : Finsupp.single (Equiv.swap 0 1) 1 ∈
        LinearMap.ker (unknotTwo.minusDifferential ℤ S.sign),
      ∀ ξ : unknotTwo.minusHomology ℤ S.sign,
        ξ ∈ unknotTwo.minusHomologyPiece ℤ S.sign (-2 * (j : ℤ)) (fun _ => -(j : ℚ)) ↔
          ∃ a : ℤ, ξ = (MvPolynomial.C a * MvPolynomial.X 0 ^ j : MvPolynomial (Fin 2) ℤ) •
            Submodule.Quotient.mk ⟨Finsupp.single (Equiv.swap 0 1) 1, h⟩ := by
  have hker : Finsupp.single (Equiv.swap 0 1) 1 ∈
      LinearMap.ker (unknotTwo.minusDifferential ℤ S.sign) := by
    rw [LinearMap.mem_ker, minusDifferential_sign]
    exact unknotTwo_differential_swap ℤ S.sign
  refine ⟨hker, fun ξ => ⟨fun hξ => ?_, ?_⟩⟩
  · obtain ⟨⟨c, hc⟩, hcP, rfl⟩ := AddSubgroup.mem_map.1 hξ
    have hcP' : c ∈ unknotTwo.bigradedPiece ℤ (-2 * (j : ℤ)) (fun _ => -(j : ℚ)) := hcP
    unfold bigradedPiece at hcP'
    have key : ∃ p : MvPolynomial (Fin 2) ℤ, c = Finsupp.single (Equiv.swap 0 1) p ∧
        ∃ a : ℤ, MvPolynomial.rename (fun _ : Fin 2 => (0 : Fin 2)) p =
          MvPolynomial.C a * MvPolynomial.X 0 ^ j := by
      refine Submodule.span_induction (p := fun c _ => ∃ p : MvPolynomial (Fin 2) ℤ,
        c = Finsupp.single (Equiv.swap 0 1) p ∧ ∃ a : ℤ,
          MvPolynomial.rename (fun _ : Fin 2 => (0 : Fin 2)) p =
            MvPolynomial.C a * MvPolynomial.X 0 ^ j) ?_ ?_ ?_ ?_ hcP'
      · rintro _ ⟨x, m, hdeg, rfl⟩
        rcases perm_fin_two x with rfl | rfl
        · rw [unknotTwo_generatorDegree_one fun i => m i] at hdeg
          have h1 : (-1 : ℤ) - 2 * ((m 0 : ℤ) + m 1) = -2 * (j : ℤ) := congrArg Prod.fst hdeg
          omega
        · rw [unknotTwo_generatorDegree_swap fun i => m i] at hdeg
          have h1 : (0 : ℤ) - 2 * ((m 0 : ℤ) + m 1) = -2 * (j : ℤ) := congrArg Prod.fst hdeg
          refine ⟨_, rfl, 1, ?_⟩
          rw [MvPolynomial.rename_monomial, MvPolynomial.C_1, one_mul,
            MvPolynomial.X_pow_eq_monomial]
          congr 2
          rw [← Finsupp.univ_sum_single m, Fin.sum_univ_two, Finsupp.mapDomain_add,
            Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← Finsupp.single_add]
          congr 1
          omega
      · exact ⟨0, by simp, 0, by simp⟩
      · rintro _ _ _ _ ⟨p, rfl, a, ha⟩ ⟨q, rfl, b, hb⟩
        exact ⟨p + q, (Finsupp.single_add _ _ _).symm, a + b, by
          rw [map_add, ha, hb, map_add, add_mul]⟩
      · rintro a _ _ ⟨p, rfl, b, hb⟩
        exact ⟨a • p, Finsupp.smul_single _ _ _, a * b, by
          rw [map_zsmul, hb, zsmul_eq_mul, map_mul, mul_assoc, eq_intCast MvPolynomial.C a]⟩
    obtain ⟨p, rfl, a, ha⟩ := key
    refine ⟨a, ?_⟩
    have hp : p • (⟨Finsupp.single (Equiv.swap 0 1) 1, hker⟩ :
        ↥(LinearMap.ker (unknotTwo.minusDifferential ℤ S.sign))) =
        ⟨Finsupp.single (Equiv.swap 0 1) p, hc⟩ := Subtype.ext (by simp)
    have hact := rename_smul_eq_of_comp_eq_sign unknotTwo ℤ S id (fun _ => 0)
      (fun i => unknotTwo_comp_eq i 0) p
      (Submodule.Quotient.mk (⟨Finsupp.single (Equiv.swap 0 1) 1, hker⟩ :
        ↥(LinearMap.ker (unknotTwo.minusDifferential ℤ S.sign))))
    rw [MvPolynomial.rename_id_apply, ha] at hact
    refine Eq.trans ?_ hact
    exact (congrArg Submodule.Quotient.mk hp.symm).trans (Submodule.Quotient.mk_smul _ _ _)
  · rintro ⟨a, rfl⟩
    have h0 := monomial_smul_mem_minusHomologyPiece unknotTwo ℤ S.sign (Finsupp.single 0 j) a 0
      (fun _ => 0) (Submodule.Quotient.mk (⟨Finsupp.single (Equiv.swap 0 1) 1, hker⟩ :
        ↥(LinearMap.ker (unknotTwo.minusDifferential ℤ S.sign)))) (AddSubgroup.mem_map.2
          ⟨⟨Finsupp.single (Equiv.swap 0 1) 1, hker⟩,
            by simpa using (unknotTwo_generator_mem_bigradedPiece ℤ 0).1, rfl⟩)
    rw [MvPolynomial.C_mul_X_pow_eq_monomial]
    have hd : (0 : ℤ) - 2 * ∑ i, ((Finsupp.single (0 : Fin 2) j) i : ℤ) = -2 * (j : ℤ) := by
      simp [Fin.sum_univ_two]
    have hs : (fun c : unknotTwo.Component => (0 : ℚ) - ∑ i ∈ unknotTwo.columns c,
        ((Finsupp.single (0 : Fin 2) j) i : ℚ)) = fun _ => -(j : ℚ) :=
      funext fun c => by simp [Fin.sum_univ_two, unknotTwo_columns]
    rw [hd, hs] at h0
    exact h0

/-- If a subgroup of chains consists of the integer multiples of one cycle, the classes of its
cycles are the integer multiples of the class of that cycle. -/
theorem mem_endHomologyClasses_iff_of_span_singleton {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] (d : V →ₗ[R] V) (P : Submodule ℤ V) (x : V) (hx : x ∈ LinearMap.ker d)
    (hP : P = Submodule.span ℤ {x}) (ξ : endHomology d) :
    ξ ∈ endHomologyClasses d P.toAddSubgroup ↔
      ∃ a : ℤ, ξ = a • Submodule.Quotient.mk ⟨x, hx⟩ := by
  subst hP
  constructor
  · intro hξ
    obtain ⟨⟨c, hc⟩, hcP, rfl⟩ := AddSubgroup.mem_map.1 hξ
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hcP
    refine ⟨a, (congrArg _ (Subtype.ext ?_)).trans (map_zsmul _ a (⟨x, hx⟩ : ↥(LinearMap.ker d)))⟩
    exact ha.symm
  · rintro ⟨a, rfl⟩
    refine AddSubgroup.zsmul_mem _ ?_ a
    exact AddSubgroup.mem_map.2 ⟨⟨x, hx⟩, Submodule.mem_span_singleton_self x, rfl⟩

set_option linter.constructorNameAsVariable false in
/-- For a sign assignment over the integers, the summand of bidegree `(1, (1/2, 1/2))` of the minus
homology of the Hopf link diagram of grid number four consists of the integer multiples of the
class of the state at the lower left corners of the `X`s. -/
theorem hopfFour_minusHomologyPiece_generator (S : SignAssignment 4) :
    ∃ h : Finsupp.single (finRotate 4 ^ 2) 1 ∈
        LinearMap.ker (hopfFour.minusDifferential ℤ S.sign),
      ∀ ξ : hopfFour.minusHomology ℤ S.sign,
        ξ ∈ hopfFour.minusHomologyPiece ℤ S.sign 1 (fun _ => 1 / 2) ↔
          ∃ a : ℤ, ξ = a • Submodule.Quotient.mk ⟨Finsupp.single (finRotate 4 ^ 2) 1, h⟩ := by
  have hker : Finsupp.single (finRotate 4 ^ 2) 1 ∈
      LinearMap.ker (hopfFour.minusDifferential ℤ S.sign) := by
    rw [LinearMap.mem_ker, minusDifferential_sign, gradedDifferential_state]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_filter] at hr
    obtain ⟨-, hsrc, hX⟩ := hr
    refine absurd ⟨r.rect.left_ne_right, ?_, ?_, fun i hi => absurd hi (Finset.notMem_empty i)⟩
      (hopfFour_not_rectAllowed_top ∅ r.rect.left r.rect.right)
    · intro i hi
      rw [← hsrc, r.src_left, r.src_right]
      exact r.empty i hi
    · intro i hi
      have h := hX i
      rw [← hsrc, r.src_left, r.src_right] at hi
      rw [RectB.chain, if_pos hi] at h
      exact one_ne_zero h
  have hspan : hopfFour.bigradedPiece ℤ 1 (fun _ => 1 / 2) =
      Submodule.span ℤ {(Finsupp.single (finRotate 4 ^ 2) 1 :
        Equiv.Perm (Fin 4) →₀ MvPolynomial (Fin 4) ℤ)} := by
    unfold bigradedPiece
    refine congrArg _ (Set.ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨x, m, hdeg, rfl⟩
      have h := hopfFour_eq_top_of_one_le (x, fun i => m i) (by
        rw [hdeg, Finset.sum_const, Finset.card_univ, hopfFour_card_component]
        norm_num)
      have hm : m = 0 := Finsupp.ext fun i => congrFun (congrArg Prod.snd h) i
      have hx : x = finRotate 4 ^ 2 := congrArg Prod.fst h
      rw [hm, hx, MvPolynomial.monomial_zero', map_one]
      exact rfl
    · rintro rfl
      exact ⟨finRotate 4 ^ 2, 0, hopfFour_generatorDegree_top, by
        rw [MvPolynomial.monomial_zero', map_one]⟩
  exact ⟨hker, mem_endHomologyClasses_iff_of_span_singleton
    (hopfFour.minusDifferential ℤ S.sign) _ (Finsupp.single (finRotate 4 ^ 2) 1) hker hspan⟩

end MinusHomologySanity

end Diagram

end Grid

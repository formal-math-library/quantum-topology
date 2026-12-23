/-
Tests for the bigraded grid homology groups.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.BlockedSq
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Grid.Homology.Witnesses.HopfFour
import Canon.Lemmas.Grid.UnlinkFour
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.TwoGridSign
import Canon.Grid.Homology.Witnesses.TrefoilFive
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Grid

namespace Diagram

namespace HomologySanity

variable {n : ℕ} (G : Diagram n)

/-- A grid state, taken without any variable, lies in the bidegree given by the Maslov and the
Alexander function. -/
theorem degree_state (x : Equiv.Perm (Fin n)) :
    G.generatorDegree (x, 0) = (G.maslov x, G.alexander x) :=
  G.generatorDegree_zero x

/-- The variable of the column `i` has Maslov grading `-2` and Alexander multi-grading minus the
basis vector of the component of `i`. -/
theorem degree_variable (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (i : Fin n) :
    G.generatorDegree (x, m + Pi.single i 1) =
      G.generatorDegree (x, m) + (-2, -Pi.single (G.comp i) 1) := by
  refine Prod.ext ?_ (funext fun c => ?_)
  · simp only [generatorDegree, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, Prod.fst_add]
    have h : ∑ j, ((Pi.single i 1 : Fin n → ℕ) j : ℤ) = 1 := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [h]
    ring
  · simp only [generatorDegree, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, Prod.snd_add,
      Pi.neg_apply]
    have h : ∑ j ∈ G.columns c, ((Pi.single i 1 : Fin n → ℕ) j : ℚ) =
        (Pi.single (G.comp i) 1 : G.Component → ℚ) c := by
      by_cases hc : G.comp i = c
      · subst hc
        rw [Finset.sum_eq_single i] <;> simp +contextual [mem_columns]
      · rw [Pi.single_eq_of_ne' hc]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := fun h => hc (h ▸ G.mem_columns.1 hj)
        simp [hji]
    rw [h]
    ring

/-- The tilde differential: with all variables set to zero, a grid state is sent to the sum of
the grid states reached through an empty rectangle containing no `X` and no `O`. -/
theorem tilde_boundary_state (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (x : Equiv.Perm (Fin n)) :
    G.blockedBoundary k S Finset.univ (Finsupp.single (x, 0) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = x ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0),
        Finsupp.single (r.tgt, 0) (((S r : ℤ) : k)) := by
  rw [G.blockedBoundary_single]
  have hfilter : Finset.univ.filter (fun r : EmptyRectB n =>
      r.src = ((x, 0) : Equiv.Perm (Fin n) × (Fin n → ℕ)).1 ∧
        (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i ∈ Finset.univ, r.rect.chain (i, G.O i) = 0) =
      Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = x ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0) := by
    ext r
    simp
  rw [hfilter]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨-, -, hO⟩ := (Finset.mem_filter.1 hr).2
  have h0 : G.rectExponent r.rect = 0 := funext fun i => G.rectExponent_eq_zero (hO i)
  simp [h0]

/-- The minus differential: with no variable set to zero, a generator is sent to the sum over all
empty rectangles without `X`, each weighted by the variables of the `O`s that it contains. -/
theorem minus_boundary_generator (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.blockedBoundary k S ∅ (Finsupp.single (x, m) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = x ∧ ∀ i, r.rect.chain (i, G.X i) = 0),
        Finsupp.single (r.tgt, fun i => m i + (r.rect.chain (i, G.O i)).toNat)
          (((S r : ℤ) : k)) := by
  rw [G.blockedBoundary_single]
  have hfilter : Finset.univ.filter (fun r : EmptyRectB n =>
      r.src = ((x, m) : Equiv.Perm (Fin n) × (Fin n → ℕ)).1 ∧
        (∀ i, r.rect.chain (i, G.X i) = 0) ∧
          ∀ i ∈ (∅ : Finset (Fin n)), r.rect.chain (i, G.O i) = 0) =
      Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = x ∧ ∀ i, r.rect.chain (i, G.X i) = 0) := by
    ext r
    simp
  rw [hfilter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [one_mul]
  rfl

/-- Over the field with two elements the signs play no role. -/
theorem boundary_zmod_two (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) :
    G.blockedBoundary (ZMod 2) S Z = G.blockedBoundary (ZMod 2) (fun _ => 1) Z := by
  have h : ∀ u : ℤˣ, ((u : ℤ) : ZMod 2) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · decide
  unfold blockedBoundary
  simp [h]

/-- For the signs of a sign assignment, the differential whose homology is taken is the signed
count of rectangles. -/
theorem gridBoundary_sign (k : Type*) [CommRing k] (S : SignAssignment n) (Z : Finset (Fin n)) :
    G.gridBoundary k S.sign Z = G.blockedBoundary k S.sign Z :=
  G.gridBoundary_eq k S.sign Z (S.isSignFunction k)

/-- Over a ring in which `2 = 0`, the differential whose homology is taken is the count of
rectangles, for any choice of signs. -/
theorem gridBoundary_of_two_eq_zero (k : Type*) [CommRing k] (h : (2 : k) = 0)
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) :
    G.gridBoundary k S Z = G.blockedBoundary k S Z :=
  G.gridBoundary_eq k S Z (isSignFunction_of_two_eq_zero h S)

/-- Outside these two cases the differential is zero by convention. -/
theorem gridBoundary_eq_zero_of_not_sign (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (h : (2 : k) ≠ 0) (hS : ¬ ∃ T : SignAssignment n, T.sign = S) :
    G.gridBoundary k S Z = 0 :=
  G.gridBoundary_eq_zero k S Z fun h' => h'.elim h hS

/-- The differential whose homology is taken squares to zero, for every ring, every choice of
signs and every set of variables set to zero: the boundaries are cycles. -/
theorem gridBoundary_comp_self (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) : G.gridBoundary k S Z ∘ₗ G.gridBoundary k S Z = 0 :=
  G.gridBoundary_comp_gridBoundary k S Z

/-- For signs that are not those of a sign assignment, over a ring in which `2 ≠ 0`, the
differential is zero by convention, and the group of bidegree `(d, s)` is the module of the
chains of that bidegree. -/
theorem gridHomology_of_not_sign (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (h : (2 : k) ≠ 0) (hS : ¬ ∃ T : SignAssignment n, T.sign = S) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S Z d s ≃ₗ[k] G.gradedPiece k Z d s) :=
  G.nonempty_gridHomology_linearEquiv_gradedPiece k S Z (fun h' => h'.elim h hS) d s

/-- Grid homology is homology in Mathlib's sense: the group of bidegree `(d, s)` is the homology
of the short complex formed by the chains of bidegree `(d + 1, s)`, the chains of bidegree
`(d, s)` and all chains, with the restrictions of the differential, for every ring, every choice
of signs and every set of variables set to zero. -/
theorem gridHomology_linearEquiv_shortComplex_homology (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    ∃ (h₁ : ∀ v ∈ G.gradedPiece k Z (d + 1) s, G.gridBoundary k S Z v ∈ G.gradedPiece k Z d s)
      (h₂ : ((G.gridBoundary k S Z).domRestrict (G.gradedPiece k Z d s)).comp
        ((G.gridBoundary k S Z).restrict h₁) = 0),
      Nonempty (G.gridHomology k S Z d s ≃ₗ[k]
        ((CategoryTheory.ShortComplex.moduleCatMk
          (X₁ := ↥(G.gradedPiece k Z (d + 1) s)) (X₂ := ↥(G.gradedPiece k Z d s))
          ((G.gridBoundary k S Z).restrict h₁)
          ((G.gridBoundary k S Z).domRestrict (G.gradedPiece k Z d s)) h₂).homology :
          ModuleCat k)) :=
  G.nonempty_gridHomology_linearEquiv_homology k S Z d s

/-- Over the field with two elements the grid homology groups do not depend on the signs. -/
theorem gridHomology_zmod_two (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d : ℤ)
    (s : G.Component → ℚ) :
    G.gridHomology (ZMod 2) S Z d s = G.gridHomology (ZMod 2) (fun _ => 1) Z d s :=
  G.gridHomology_eq_of_two_eq_zero (by decide) S (fun _ => 1) Z d s

/-- Setting one more variable to zero, over the field with two elements.  If `Z` contains a
column `z` of the component of the column `j ∉ Z`, then the group with the variable of `j` set to
zero as well is, in every bidegree `(d, s)`, the direct sum of the group for `Z` in bidegree
`(d, s)` and the group for `Z` in bidegree `(d + 1, s + e)`, where `e` is the basis vector of
that component: the homology for `Z` tensored with the two-dimensional bigraded space that has a
generator in bidegree `(0, 0)` and one in bidegree `(-1, -e)`. -/
theorem gridHomology_insert (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (j z : Fin n)
    (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty ((G.gridHomology (ZMod 2) S Z d s ×
        G.gridHomology (ZMod 2) S Z (d + 1) (s + Pi.single (G.comp j) 1)) ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) S (insert j Z) d s) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero (by decide) _
  rw [gridHomology_zmod_two G S Z, gridHomology_zmod_two G S Z,
    gridHomology_zmod_two G S (insert j Z), G.gridHomology_eq (ZMod 2) _ Z hS,
    G.gridHomology_eq (ZMod 2) _ Z hS, G.gridHomology_eq (ZMod 2) _ (insert j Z) hS]
  exact G.nonempty_blockedHomology_prod_equiv_insert (ZMod 2) Z j z hj hz hcomp d s

/-- Over the field with two elements the groups do not depend on which `O` of a component has
its variable set to zero: if `Z` contains the column `z`, and the column `j ∉ Z` lies on the
component of `z`, then setting the variable of `j` to zero in place of that of `z` gives
isomorphic groups in every bidegree, for any choice of signs. -/
theorem gridHomology_change_marking (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (j z : Fin n)
    (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) S Z d s ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) S (insert j (Z.erase z)) d s) := by
  rw [gridHomology_zmod_two G S Z, gridHomology_zmod_two G S (insert j (Z.erase z))]
  exact G.nonempty_gridHomology_linearEquiv_insert_erase (ZMod 2) Z j z hj hz hcomp d s

/-- For a grid diagram of a knot, over the field with two elements, the hat version does not
depend on the column whose variable is set to zero. -/
theorem hat_knot_change_marking (h : Fintype.card G.Component = 1) (S : EmptyRectB n → ℤˣ)
    (i j : Fin n) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) S {i} d s ≃ₗ[ZMod 2] G.gridHomology (ZMod 2) S {j} d s) := by
  by_cases hij : j = i
  · subst hij
    exact ⟨LinearEquiv.refl _ _⟩
  · have hsub : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 h.le
    have h1 := gridHomology_change_marking G S {i} j i
      (fun hj => hij (Finset.mem_singleton.1 hj)) (Finset.mem_singleton_self i)
      (Subsingleton.elim _ _) d s
    rwa [Finset.erase_singleton, Finset.insert_empty] at h1

/-- The tilde version is determined by the hat version, over the field with two elements and for
any choice of signs.  If `u` chooses one column on every component, the tilde homology in
bidegree `(d, s)` is the product, over the sets `T` of columns that are not chosen, of the hat
homology in bidegree `(d + |T|, s + ∑ i ∈ T, e_(comp i))`: the hat homology tensored, for every
column of a component `c` that is not chosen, with a two-dimensional space generated in
bidegrees `(0, 0)` and `(-1, -e_c)`. -/
theorem tilde_eq_prod_hat (S : EmptyRectB n → ℤˣ) (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology (ZMod 2) S Finset.univ d s ≃ₗ[ZMod 2]
      ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ},
        G.gridHomology (ZMod 2) S (Finset.univ.image u) (d + T.1.card)
          (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) := by
  have h : ∀ (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ),
      Nonempty (G.gridHomology (ZMod 2) S Z d s ≃ₗ[ZMod 2]
        G.gridHomology (ZMod 2) (fun _ => 1) Z d s) := fun Z d s => by
    rw [gridHomology_zmod_two G S Z d s]
    exact ⟨LinearEquiv.refl _ _⟩
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets (ZMod 2) u hu d s
  exact ⟨(h _ _ _).some.trans (e.trans (LinearEquiv.piCongrRight fun T => (h _ _ _).some.symm))⟩

/-- Grid homology does not depend on the sign assignment: for two sign assignments the groups of
every bidegree are isomorphic, over any commutative ring and with any set of variables set to
zero. -/
theorem gridHomology_signAssignment (k : Type*) [CommRing k] (S₁ S₂ : SignAssignment n)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S₁.sign Z d s ≃ₗ[k] G.gridHomology k S₂.sign Z d s) :=
  G.nonempty_gridHomology_linearEquiv_of_signAssignment S₁ S₂ Z d s

/-- The tilde version in explicit form: with all variables set to zero, the group of bidegree
`(d, s)` is the homology of the free module on the grid states with the differential counting the
empty rectangles that contain no `X` and no `O`, namely the cycles among the combinations of the
states `x` with `M(x) = d` and `A(x) = s` modulo the boundaries of the combinations of the states
with `M(x) = d + 1` and `A(x) = s`. -/
theorem tilde_eq_states_complex (k : Type*) [CommRing k] (S : SignAssignment n) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S.sign Finset.univ d s ≃ₗ[k]
      cyclesModBoundaries
        (Finsupp.linearCombination k fun x : Equiv.Perm (Fin n) =>
          ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
            r.src = x ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0),
            Finsupp.single r.tgt (((S.sign r : ℤ) : k)))
        (Finsupp.supported k k {x : Equiv.Perm (Fin n) | G.maslov x = d ∧ G.alexander x = s})
        (Finsupp.supported k k
          {x : Equiv.Perm (Fin n) | G.maslov x = d + 1 ∧ G.alexander x = s})) := by
  rw [G.gridHomology_eq k S.sign _ (S.isSignFunction k)]
  exact G.nonempty_blockedHomology_univ_linearEquiv k S.sign d s

/-- Setting variables to zero, as a quotient.  Let `U` be the span of the generators `U^m x` in
which a variable of a column of `Z` occurs.  It is stable under the differential with no variable
set to zero, and the group in which the variables of `Z` are set to zero is the homology in
bidegree `(d, s)` of the quotient complex: the cycles of the induced differential among the
classes of the combinations of generators of bidegree `(d, s)`, modulo the boundaries of the
classes of the combinations of generators of bidegree `(d + 1, s)`.  For `Z` one column on each
component this is the passage from the minus version to the hat version. -/
theorem gridHomology_eq_quotient (k : Type*) [CommRing k] (S : SignAssignment n)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    let U := Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Z, g.2 i ≠ 0}
    ∃ hU : U ≤ U.comap (G.blockedBoundary k S.sign ∅),
      Nonempty (G.gridHomology k S.sign Z d s ≃ₗ[k]
        cyclesModBoundaries (U.mapQ U (G.blockedBoundary k S.sign ∅) hU)
          ((G.gradedPiece k ∅ d s).map U.mkQ) ((G.gradedPiece k ∅ (d + 1) s).map U.mkQ)) := by
  refine ⟨G.supported_variable_le_comap k S.sign Z ∅, ?_⟩
  rw [G.gridHomology_eq k S.sign _ (S.isSignFunction k)]
  exact G.nonempty_blockedHomology_linearEquiv_mapQ k S.sign Z d s

/-- Each grid homology group is finitely generated over a Noetherian ring of coefficients, such
as the integers or a field: there are finitely many generators of each bidegree. -/
theorem gridHomology_finite (k : Type*) [CommRing k] [IsNoetherianRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    Module.Finite k (G.gridHomology k S Z d s) :=
  G.finite_gridHomology k S Z d s

/-- The hat homology is not zero in finitely many bidegrees only (Lemma 2.13 of Manolescu,
Ozsváth, Szabó and Thurston): over the field with two elements, as soon as a variable of every
component is set to zero, the set of the bidegrees in which the grid homology is not zero is
finite. -/
theorem hat_finite_support (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) :
    {p : ℤ × (G.Component → ℚ) | Nontrivial (G.gridHomology (ZMod 2) S Z p.1 p.2)}.Finite := by
  have h := G.finite_setOf_nontrivial_blockedHomology (ZMod 2) Z hZ
  have heq : ∀ p : ℤ × (G.Component → ℚ), G.gridHomology (ZMod 2) S Z p.1 p.2 =
      G.blockedHomology (ZMod 2) (fun _ => 1) Z p.1 p.2 := fun p => by
    rw [G.gridHomology_eq_of_two_eq_zero (by decide) S (fun _ => 1),
      G.gridHomology_eq (ZMod 2) _ Z (isSignFunction_of_two_eq_zero (by decide) _)]
  simpa only [heq] using h

/-- The hat homology is a finitely generated module over the field with two elements (Lemma 2.13
of Manolescu, Ozsváth, Szabó and Thurston): as soon as a variable of every component is set to
zero, the direct sum of the grid homology groups over all bidegrees is of finite dimension. -/
theorem hat_finite (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) :
    Module.Finite (ZMod 2)
      (DirectSum (ℤ × (G.Component → ℚ)) fun p => G.gridHomology (ZMod 2) S Z p.1 p.2) := by
  classical
  have hfin : ∀ p : ℤ × (G.Component → ℚ),
      Module.Finite (ZMod 2) (G.gridHomology (ZMod 2) S Z p.1 p.2) :=
    fun p => G.finite_gridHomology (ZMod 2) S Z p.1 p.2
  exact finite_directSum_of_finite_nontrivial _ (hat_finite_support G S Z hZ)

/-- The blocked differential lowers the Maslov grading by one and preserves the Alexander
multi-grading. -/
theorem boundary_homogeneous (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (d : ℤ) (s : G.Component → ℚ) (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hv : v ∈ G.gradedPiece k Z (d + 1) s) :
    G.blockedBoundary k S Z v ∈ G.gradedPiece k Z d s :=
  G.blockedBoundary_mem_gradedPiece k S Z hv

/-- The blocked differential squares to zero when the signs form a sign assignment, over any
commutative ring and with any set of variables set to zero: the boundaries are cycles. -/
theorem boundary_comp_boundary (k : Type*) [CommRing k] (S : SignAssignment n)
    (Z : Finset (Fin n)) :
    G.blockedBoundary k S.sign Z ∘ₗ G.blockedBoundary k S.sign Z = 0 :=
  G.blockedBoundary_comp_blockedBoundary k S Z

/-- Over the field with two elements the blocked differential squares to zero for any signs. -/
theorem boundary_comp_boundary_zmod_two (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) :
    G.blockedBoundary (ZMod 2) S Z ∘ₗ G.blockedBoundary (ZMod 2) S Z = 0 :=
  G.blockedBoundary_comp_blockedBoundary_of_two_eq_zero (ZMod 2) (by decide) S Z

/-- In characteristic two, the variable of a column acts trivially on homology as soon as a
variable of the same component is set to zero: if `z ∈ Z` lies on the component of the column
`j ∉ Z`, then `U_j` times a cycle of bidegree `(d, s)` is the boundary of an element of bidegree
`(d - 1, s - e)`, where `e` is the basis vector of that component. -/
theorem variable_smul_cycle_eq_boundary (k : Type*) [CommRing k] [CharP k 2]
    (Z : Finset (Fin n)) (j z : Fin n) (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j)
    (d : ℤ) (s : G.Component → ℚ) (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hc : c ∈ G.gradedPiece k Z d s) (hdc : G.blockedBoundary k (fun _ => 1) Z c = 0) :
    ∃ w ∈ G.gradedPiece k Z (d - 1) (s - Pi.single (G.comp j) 1),
      G.blockedBoundary k (fun _ => 1) Z w =
        Finsupp.mapDomain (fun p : Equiv.Perm (Fin n) × (Fin n → ℕ) =>
          (p.1, p.2 + Pi.single j 1)) c := by
  obtain ⟨H, hH, hpiece⟩ := G.exists_nullHomotopy (k := k) Z j z hj hz hcomp
  refine ⟨H c, ?_, ?_⟩
  · have h1 := hpiece (d, s) c hc
    have h2 : ((d, s) : ℤ × (G.Component → ℚ)) + (-1, -Pi.single (G.comp j) 1) =
        (d - 1, s - Pi.single (G.comp j) 1) := by
      refine Prod.ext ?_ ?_
      · simp [sub_eq_add_neg]
      · simp [sub_eq_add_neg]
    rw [h2] at h1
    exact h1
  · have h1 := LinearMap.congr_fun hH c
    rw [← G.blockedBoundary_one_eq_countOp (k := k) Z, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hdc, map_zero, add_zero] at h1
    rw [h1]
    rfl

/-- With all variables set to zero, the generators of bidegree `(d, s)` are the grid states `x`
with `M(x) = d` and `A(x) = s`. -/
theorem tilde_piece (k : Type*) [CommRing k] (d : ℤ) (s : G.Component → ℚ) :
    G.gradedPiece k Finset.univ d s =
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        g.2 = 0 ∧ G.maslov g.1 = d ∧ G.alexander g.1 = s} := by
  unfold gradedPiece
  congr 1
  ext ⟨x, m⟩
  simp only [Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h⟩
    have hm : m = 0 := funext h0
    subst hm
    rw [G.generatorDegree_zero] at h
    exact ⟨rfl, (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩
  · rintro ⟨hm, hM, hA⟩
    subst hm
    exact ⟨fun _ => rfl, by rw [G.generatorDegree_zero, hM, hA]⟩

/-- Sign assignments exist for every grid number, so the statements about them are not empty. -/
theorem exists_signAssignment (n : ℕ) : Nonempty (SignAssignment n) :=
  nonempty_signAssignment n

/-- The group in a bidegree without generators is trivial. -/
theorem gridHomology_subsingleton_of_no_generator (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ)
    (h : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ),
      (∀ i ∈ Z, g.2 i = 0) → G.generatorDegree g ≠ (d, s)) :
    Subsingleton (G.gridHomology k S Z d s) := by
  have hbot : G.gradedPiece k Z d s = ⊥ := by
    unfold gradedPiece
    have hempty : {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact h g
    rw [hempty, Finsupp.supported_empty]
  unfold gridHomology cyclesModBoundaries
  rw [hbot, inf_bot_eq]
  have : Subsingleton (⊥ : Submodule k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) :=
    inferInstance
  exact Quotient.instSubsingletonQuotient _

/-- The grid diagram of grid number two with its `O`s on the diagonal and its `X`s on the
antidiagonal: a diagram of the unknot.  It is `Grid.Diagram.unknotTwo`, written out. -/
def unknot : Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩

/-- The grid diagram of grid number five with the `O` of column `i` in row `i` and its `X` in row
`i + 2` modulo `5`: a diagram of a trefoil.  It is `Grid.Diagram.trefoilFive`, written out. -/
def trefoil : Diagram 5 :=
  ⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩

/-- The hat grid homology of the `2 × 2` grid diagram of the unknot, over the integers and for
any sign assignment, is infinite cyclic in bidegree `(0, 0)`. -/
theorem hat_unknotTwo (S : SignAssignment 2) :
    Nonempty (unknot.gridHomology ℤ S.sign {0} 0 (fun _ => 0) ≃ₗ[ℤ] ℤ) := by
  rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact unknotTwo_blockedHomology_hat ℤ S.sign

/-- The hat grid homology of the `2 × 2` grid diagram of the unknot vanishes in every bidegree
other than `(0, 0)`: the generator `U_1 · y` of bidegree `(-2, -1)`, for instance, is a cycle, and
it is the boundary of the generator of bidegree `(-1, -1)`. -/
theorem hat_unknotTwo_subsingleton (S : SignAssignment 2) (d : ℤ) (s : unknot.Component → ℚ)
    (h : (d, s) ≠ (0, fun _ => 0)) : Subsingleton (unknot.gridHomology ℤ S.sign {0} d s) := by
  rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact unknotTwo_blockedHomology_hat_subsingleton ℤ S.sign d s h

/-- The same over the field with two elements, where the signs play no role: the hat grid
homology of the `2 × 2` grid diagram of the unknot is of dimension one in bidegree `(0, 0)`. -/
theorem hat_unknotTwo_zmod_two (S : EmptyRectB 2 → ℤˣ) :
    Nonempty (unknot.gridHomology (ZMod 2) S {0} 0 (fun _ => 0) ≃ₗ[ZMod 2] ZMod 2) := by
  rw [gridHomology_eq _ (ZMod 2) S _ (isSignFunction_of_two_eq_zero (by decide) S)]
  exact unknotTwo_blockedHomology_hat (ZMod 2) S

/-- Over the field with two elements and for any choice of signs, the hat grid homology of the
`2 × 2` grid diagram of the unknot vanishes in every bidegree other than `(0, 0)`. -/
theorem hat_unknotTwo_subsingleton_zmod_two (S : EmptyRectB 2 → ℤˣ) (d : ℤ)
    (s : unknot.Component → ℚ) (h : (d, s) ≠ (0, fun _ => 0)) :
    Subsingleton (unknot.gridHomology (ZMod 2) S {0} d s) := by
  rw [gridHomology_eq _ (ZMod 2) S _ (isSignFunction_of_two_eq_zero (by decide) S)]
  exact unknotTwo_blockedHomology_hat_subsingleton (ZMod 2) S d s h

/-- The sign rules matter over the integers.  The constant sign `+1` on the grid of size `2` is
not a sign assignment, and for it the group of the `2 × 2` grid diagram of the unknot in bidegree
`(-1, -1)` is not zero, by the convention for such signs: it contains the class of the identity
state, which is not a cycle for any sign assignment. -/
theorem hat_unknotTwo_const_one_nontrivial :
    Nontrivial (unknot.gridHomology ℤ (fun _ => 1) {0} (-1) (fun _ => -1)) := by
  have hno : ¬ IsSignFunction ℤ (fun _ : EmptyRectB 2 => (1 : ℤˣ)) := by
    rintro (h | ⟨T, hT⟩)
    · norm_num at h
    · have h : ∃ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src ∧
          ∃ a b : Fin 2, a ≠ b ∧ juxt r₁ r₂ = vAnnulus a b := by decide
      obtain ⟨r₁, r₂, h₁, h₂⟩ := h
      have h₃ := T.vert r₁ r₂ h₁ h₂
      rw [hT] at h₃
      have h₄ : (1 : ℤˣ) * 1 = -1 := h₃
      revert h₄
      decide
  obtain ⟨e⟩ := unknot.nonempty_gridHomology_linearEquiv_gradedPiece ℤ (fun _ => 1) {0} hno (-1)
    (fun _ => -1)
  have hdeg : unknot.generatorDegree (1, 0) = (-1, fun _ => -1) := by
    change unknotTwo.generatorDegree (1, 0) = _
    rw [generatorDegree_zero, unknotTwo_maslov_one]
    exact Prod.ext rfl (funext fun c => unknotTwo_alexander_one c)
  have hmem : Finsupp.single ((1 : Equiv.Perm (Fin 2)), (0 : Fin 2 → ℕ)) (1 : ℤ) ∈
      unknot.gradedPiece ℤ {0} (-1) (fun _ => -1) := by
    unfold gradedPiece
    exact Finsupp.single_mem_supported _ _ ⟨fun _ _ => rfl, hdeg⟩
  have hnt : Nontrivial ↥(unknot.gradedPiece ℤ {0} (-1) (fun _ => -1)) :=
    ⟨⟨⟨_, hmem⟩, 0, fun h => by
      have h1 := congrArg Subtype.val h
      have h2 := DFunLike.congr_fun h1 ((1 : Equiv.Perm (Fin 2)), (0 : Fin 2 → ℕ))
      simp at h2⟩⟩
  exact e.toEquiv.nontrivial

/-- The hat grid homology of the `5 × 5` grid diagram of a trefoil vanishes in Alexander gradings
greater than `1`, the genus of the trefoil. -/
theorem hat_trefoilFive_subsingleton_of_lt (S : SignAssignment 5) (d : ℤ)
    (s : trefoil.Component → ℚ) (hs : ∀ c, 1 < s c) :
    Subsingleton (trefoil.gridHomology ℤ S.sign {0} d s) := by
  rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact trefoilFive_blockedHomology_subsingleton_of_lt ℤ S.sign d s hs

/-- In Alexander grading `1` the hat grid homology of the `5 × 5` grid diagram of a trefoil is
infinite cyclic, in Maslov grading `2`, over the integers and for any sign assignment. -/
theorem hat_trefoilFive_two_one (S : SignAssignment 5) :
    Nonempty (trefoil.gridHomology ℤ S.sign {0} 2 (fun _ => 1) ≃ₗ[ℤ] ℤ) := by
  rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact trefoilFive_blockedHomology_two_one ℤ S.sign

/-- Over the field with two elements, in Alexander grading `1`, the hat grid homology of the
`5 × 5` grid diagram of a trefoil has dimension one in Maslov grading `2`: the only generator of
bidegree `(2, 1)` is the state at the lower left corners of the `X`s, and each of the five empty
rectangles that leave it contains an `X`, so it is a cycle. -/
theorem hat_trefoilFive_two_one_zmod_two (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoil.gridHomology (ZMod 2) S {0} 2 (fun _ => 1) ≃ₗ[ZMod 2] ZMod 2) := by
  rw [trefoil.gridHomology_eq (ZMod 2) S {0} (isSignFunction_of_two_eq_zero (by decide) S)]
  exact trefoilFive_blockedHomology_two_one (ZMod 2) S

/-- In Alexander grading `1` the hat grid homology of the `5 × 5` grid diagram of a trefoil
vanishes in the Maslov gradings other than `2`. -/
theorem hat_trefoilFive_one_subsingleton (S : SignAssignment 5) (d : ℤ) (hd : d ≠ 2) :
    Subsingleton (trefoil.gridHomology ℤ S.sign {0} d (fun _ => 1)) := by
  rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact trefoilFive_blockedHomology_one_subsingleton ℤ S.sign d hd

/-- Over the field with two elements, in Alexander grading `0`, the hat grid homology of the
`5 × 5` grid diagram of a trefoil has dimension one in Maslov grading `1`: five generators, whose
boundaries span the four generators of Maslov grading `0`. -/
theorem hat_trefoilFive_one_zero (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoil.gridHomology (ZMod 2) S {0} 1 (fun _ => 0) ≃ₗ[ZMod 2] ZMod 2) := by
  rw [gridHomology_eq _ (ZMod 2) S _ (isSignFunction_of_two_eq_zero (by decide) S)]
  exact trefoilFive_blockedHomology_one_zero S

/-- Over the field with two elements, in Alexander grading `0`, the hat grid homology of the
`5 × 5` grid diagram of a trefoil vanishes in the Maslov gradings other than `1`. -/
theorem hat_trefoilFive_zero_subsingleton (S : EmptyRectB 5 → ℤˣ) (d : ℤ) (hd : d ≠ 1) :
    Subsingleton (trefoil.gridHomology (ZMod 2) S {0} d (fun _ => 0)) := by
  rw [gridHomology_eq _ (ZMod 2) S _ (isSignFunction_of_two_eq_zero (by decide) S)]
  exact trefoilFive_blockedHomology_zero_subsingleton S d hd

/-- Over the field with two elements, in Alexander grading `-1`, the hat grid homology of the
`5 × 5` grid diagram of a trefoil has dimension one in Maslov grading `0`: the complex there has
`1`, `5`, `20`, `25` and `10` generators in the Maslov gradings `2`, `1`, `0`, `-1` and `-2`. -/
theorem hat_trefoilFive_zero_negOne (S : EmptyRectB 5 → ℤˣ) :
    Nonempty (trefoil.gridHomology (ZMod 2) S {0} 0 (fun _ => -1) ≃ₗ[ZMod 2] ZMod 2) := by
  rw [gridHomology_eq _ (ZMod 2) S _ (isSignFunction_of_two_eq_zero (by decide) S)]
  exact trefoilFive_blockedHomology_zero_negOne S

/-- Over the field with two elements, in Alexander grading `-1`, the hat grid homology of the
`5 × 5` grid diagram of a trefoil vanishes in the Maslov gradings other than `0`. -/
theorem hat_trefoilFive_negOne_subsingleton (S : EmptyRectB 5 → ℤˣ) (d : ℤ) (hd : d ≠ 0) :
    Subsingleton (trefoil.gridHomology (ZMod 2) S {0} d (fun _ => -1)) := by
  rw [gridHomology_eq _ (ZMod 2) S _ (isSignFunction_of_two_eq_zero (by decide) S)]
  exact trefoilFive_blockedHomology_negOne_subsingleton S d hd

/-- The tilde grid homology of the `2 × 2` grid diagram of the unknot, with both variables set to
zero: it is infinite cyclic in the bidegrees `(0, 0)` and `(-1, -1)` and vanishes in every other
bidegree.  This is the hat homology, infinite cyclic in bidegree `(0, 0)`, tensored with one copy
of the bigraded group with one generator in bidegree `(0, 0)` and one in bidegree `(-1, -1)`. -/
theorem tilde_unknotTwo (S : SignAssignment 2) :
    Nonempty (unknot.gridHomology ℤ S.sign Finset.univ 0 (fun _ => 0) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (unknot.gridHomology ℤ S.sign Finset.univ (-1) (fun _ => -1) ≃ₗ[ℤ] ℤ) ∧
      ∀ (d : ℤ) (s : unknot.Component → ℚ), (d, s) ≠ (0, fun _ => 0) →
        (d, s) ≠ (-1, fun _ => -1) →
          Subsingleton (unknot.gridHomology ℤ S.sign Finset.univ d s) := by
  refine ⟨?_, ?_, fun d s h₀ h₁ => ?_⟩
  · rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact unknotTwo_blockedHomology_tilde_zero ℤ S.sign
  · rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact unknotTwo_blockedHomology_tilde_negOne ℤ S.sign
  · rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact unknotTwo_blockedHomology_tilde_subsingleton ℤ S.sign d s h₀ h₁

/-- The minus grid homology of the `2 × 2` grid diagram of the unknot, with no variable set to
zero, over the integers and for any sign assignment: it is infinite cyclic in the bidegree
`(-2 j, -j)` for every natural number `j` and vanishes in every other bidegree, as the polynomial
ring in one variable of bidegree `(-2, -1)` does. -/
theorem minus_unknotTwo (S : SignAssignment 2) :
    (∀ j : ℕ, Nonempty
      (unknot.gridHomology ℤ S.sign ∅ (-2 * (j : ℤ)) (fun _ => -(j : ℚ)) ≃ₗ[ℤ] ℤ)) ∧
      ∀ (d : ℤ) (s : unknot.Component → ℚ),
        (∀ j : ℕ, (d, s) ≠ (-2 * (j : ℤ), fun _ => -(j : ℚ))) →
          Subsingleton (unknot.gridHomology ℤ S.sign ∅ d s) := by
  refine ⟨fun j => ?_, fun d s h => ?_⟩
  · rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact unknotTwo_blockedHomology_minus ℤ S.sign j
  · rw [gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact unknotTwo_blockedHomology_minus_subsingleton ℤ S.sign d s h

/-- With no variable set to zero the homology is not finitely generated over the coefficients:
the minus grid homology of the `2 × 2` grid diagram of the unknot over the field with two
elements is not zero in infinitely many bidegrees. -/
theorem minus_unknotTwo_infinite_support (S : EmptyRectB 2 → ℤˣ) :
    {p : ℤ × (unknot.Component → ℚ) |
      Nontrivial (unknot.gridHomology (ZMod 2) S ∅ p.1 p.2)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => ((-2 * (j : ℤ), fun _ => -(j : ℚ)) : ℤ × (unknot.Component → ℚ)))
    (fun a b hab => ?_) (fun j => ?_)
  · have h := congrArg Prod.fst hab
    simp only [mul_eq_mul_left_iff, Nat.cast_inj] at h
    omega
  · change Nontrivial (unknot.gridHomology (ZMod 2) S ∅ (-2 * (j : ℤ)) (fun _ => -(j : ℚ)))
    rw [gridHomology_eq _ (ZMod 2) S _ (isSignFunction_of_two_eq_zero (by decide) S)]
    obtain ⟨e⟩ := unknotTwo_blockedHomology_minus (ZMod 2) S j
    exact e.toEquiv.nontrivial

/-! ### Links of two components -/

/-- The grid diagram of grid number four with the `O` of column `i` in row `i` and its `X` in row
`i + 2` modulo `4`: a diagram of the Hopf link, whose two components run through the columns
`0, 2` and `1, 3`.  It is `Grid.Diagram.hopfFour`, written out. -/
def hopf : Diagram 4 := ⟨1, finRotate 4 ^ 2, by decide⟩

/-- The grid diagram of grid number four with its `X`s on the diagonal and its `O`s on the
antidiagonal: two nested squares, a diagram of the unlink of two components.  It is
`Grid.Diagram.unlinkFour`, written out. -/
def unlink : Diagram 4 := ⟨Fin.revPerm, 1, by decide⟩

/-- The multi-grading of `hopf` with value `a` on the component through columns `0, 2` and `b` on
the component through columns `1, 3`. -/
def hopfDegree (a b : ℚ) : hopf.Component → ℚ := fun c => if c = hopf.comp 0 then a else b

/-- The Alexander gradings of a link are recorded component by component: the four classes of the
hat grid homology of the Hopf link.  The diagram `hopf` has the two components of the columns
`0, 2` and `1, 3`; with the variables of the columns `0` and `1` set to zero, its homology over
the field with two elements has dimension one in the bidegrees `(1, (1/2, 1/2))`,
`(0, (-1/2, 1/2))`, `(0, (1/2, -1/2))` and `(-1, (-1/2, -1/2))`. -/
theorem hat_hopfFour (S : EmptyRectB 4 → ℤˣ) :
    (hopf.comp 2 = hopf.comp 0 ∧ hopf.comp 3 = hopf.comp 1 ∧ hopf.comp 0 ≠ hopf.comp 1) ∧
      Nonempty (hopf.gridHomology (ZMod 2) S {0, 1} 1 (fun _ => 1 / 2) ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty (hopf.gridHomology (ZMod 2) S {0, 1} 0 (hopfDegree (-1 / 2) (1 / 2))
        ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty (hopf.gridHomology (ZMod 2) S {0, 1} 0 (hopfDegree (1 / 2) (-1 / 2))
        ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty (hopf.gridHomology (ZMod 2) S {0, 1} (-1) (hopfDegree (-1 / 2) (-1 / 2))
        ≃ₗ[ZMod 2] ZMod 2) := by
  have hS : IsSignFunction (ZMod 2) S := isSignFunction_of_two_eq_zero (by decide) S
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_⟩
  · rw [gridHomology_eq _ (ZMod 2) S _ hS]
    exact hopfFour_blockedHomology_top (ZMod 2) S _
  · rw [gridHomology_eq _ (ZMod 2) S _ hS]
    exact hopfFour_blockedHomology_lowHigh S
  · rw [gridHomology_eq _ (ZMod 2) S _ hS]
    exact hopfFour_blockedHomology_highLow S
  · rw [gridHomology_eq _ (ZMod 2) S _ hS]
    exact hopfFour_blockedHomology_low S

/-- The grid homology of the diagram `hopf` vanishes, for every ring, every sign assignment and
every set of variables set to zero, where the two Alexander gradings add up to at least `1`,
except in bidegree `(1, (1/2, 1/2))`, where it is free of rank one. -/
theorem hopfFour_top_only (k : Type*) [CommRing k] (S : SignAssignment 4) (Z : Finset (Fin 4)) :
    Nonempty (hopf.gridHomology k S.sign Z 1 (fun _ => 1 / 2) ≃ₗ[k] k) ∧
      ∀ (d : ℤ) (s : hopf.Component → ℚ), 1 ≤ ∑ c, s c → (d, s) ≠ (1, fun _ => 1 / 2) →
        Subsingleton (hopf.gridHomology k S.sign Z d s) := by
  refine ⟨?_, fun d s hs h => ?_⟩
  · rw [gridHomology_eq _ k S.sign _ (S.isSignFunction k)]
    exact hopfFour_blockedHomology_top k S.sign Z
  · rw [gridHomology_eq _ k S.sign _ (S.isSignFunction k)]
    exact hopfFour_blockedHomology_subsingleton k S.sign Z d s hs h

/-- The grid homology of the diagram `unlink` in the Alexander multi-gradings of sum at least `0`:
for every ring, every sign assignment and every set of variables set to zero it is free of rank
one in Maslov gradings `0` and `-1` with both Alexander gradings `0`, and vanishes otherwise.
The subtraction of `(n_c - 1) / 2` with `n_c = 2` for each of the two components puts these
classes in multi-grading `(0, 0)`. -/
theorem unlinkFour_top_only (k : Type*) [CommRing k] (S : SignAssignment 4)
    (Z : Finset (Fin 4)) :
    (unlink.comp 3 = unlink.comp 0 ∧ unlink.comp 2 = unlink.comp 1 ∧
        unlink.comp 0 ≠ unlink.comp 1) ∧
      Nonempty (unlink.gridHomology k S.sign Z 0 (fun _ => 0) ≃ₗ[k] k) ∧
      Nonempty (unlink.gridHomology k S.sign Z (-1) (fun _ => 0) ≃ₗ[k] k) ∧
      ∀ (d : ℤ) (s : unlink.Component → ℚ), 0 ≤ ∑ c, s c → (d, s) ≠ (0, fun _ => 0) →
        (d, s) ≠ (-1, fun _ => 0) → Subsingleton (unlink.gridHomology k S.sign Z d s) := by
  refine ⟨by decide +kernel, ?_, ?_, fun d s hs h₀ h₁ => ?_⟩
  · rw [gridHomology_eq _ k S.sign _ (S.isSignFunction k)]
    exact unlinkFour_blockedHomology_zero k Z S
  · rw [gridHomology_eq _ k S.sign _ (S.isSignFunction k)]
    exact unlinkFour_blockedHomology_neg_one k Z S
  · rw [gridHomology_eq _ k S.sign _ (S.isSignFunction k)]
    exact unlinkFour_blockedHomology_subsingleton k Z S.sign d s hs h₀ h₁

/-! ### Values at actual sign assignments -/

/-- An explicit sign assignment and the integral complex that it gives.  For the signs that are
`+1` on the two cells of the lower row and `-1` on those of the upper row, the differential of the
`2 × 2` diagram of the unknot sends the identity state to `U_0 - U_1` times the transposition:
the cell of the lower left `O` counts with `+1` and that of the upper right `O` with `-1`. -/
theorem boundary_unknotTwo_lowerRowSign :
    unknot.gridBoundary ℤ TwoGrid.lowerRowSign.sign ∅ (Finsupp.single (1, 0) 1) =
      Finsupp.single (Equiv.swap 0 1, Pi.single 0 1) 1 -
        Finsupp.single (Equiv.swap 0 1, Pi.single 1 1) 1 := by
  have h := unknotTwo_blockedBoundary_one ℤ TwoGrid.lowerRowSign.sign ∅ 0
  rw [if_pos (Finset.notMem_empty _), if_pos (Finset.notMem_empty _), zero_add, zero_add,
    colSign_ofCols ℤ TwoGrid.lowerRowSign.sign 1 0 1 (by decide) (TwoGrid.emptyAt _ _ _),
    colSign_ofCols ℤ TwoGrid.lowerRowSign.sign 1 1 0 (by decide) (TwoGrid.emptyAt _ _ _)] at h
  rw [gridBoundary_sign]
  refine h.trans ?_
  rw [sub_eq_add_neg, ← Finsupp.single_neg]
  rfl

/-- The integral groups of the `2 × 2` diagram of the unknot for that explicit sign assignment:
the hat version is infinite cyclic in bidegree `(0, 0)` and zero elsewhere, the tilde version is
infinite cyclic in bidegrees `(0, 0)` and `(-1, -1)` only, and the minus version is infinite
cyclic in the bidegrees `(-2 j, -j)` only. -/
theorem unknotTwo_lowerRowSign :
    (Nonempty (unknot.gridHomology ℤ TwoGrid.lowerRowSign.sign {0} 0 (fun _ => 0) ≃ₗ[ℤ] ℤ) ∧
      ∀ (d : ℤ) (s : unknot.Component → ℚ), (d, s) ≠ (0, fun _ => 0) →
        Subsingleton (unknot.gridHomology ℤ TwoGrid.lowerRowSign.sign {0} d s)) ∧
    (Nonempty (unknot.gridHomology ℤ TwoGrid.lowerRowSign.sign Finset.univ 0 (fun _ => 0)
        ≃ₗ[ℤ] ℤ) ∧
      Nonempty (unknot.gridHomology ℤ TwoGrid.lowerRowSign.sign Finset.univ (-1) (fun _ => -1)
        ≃ₗ[ℤ] ℤ) ∧
      ∀ (d : ℤ) (s : unknot.Component → ℚ), (d, s) ≠ (0, fun _ => 0) →
        (d, s) ≠ (-1, fun _ => -1) →
          Subsingleton (unknot.gridHomology ℤ TwoGrid.lowerRowSign.sign Finset.univ d s)) ∧
    (∀ j : ℕ, Nonempty (unknot.gridHomology ℤ TwoGrid.lowerRowSign.sign ∅ (-2 * (j : ℤ))
        (fun _ => -(j : ℚ)) ≃ₗ[ℤ] ℤ)) ∧
      ∀ (d : ℤ) (s : unknot.Component → ℚ),
        (∀ j : ℕ, (d, s) ≠ (-2 * (j : ℤ), fun _ => -(j : ℚ))) →
          Subsingleton (unknot.gridHomology ℤ TwoGrid.lowerRowSign.sign ∅ d s) :=
  ⟨⟨hat_unknotTwo _, hat_unknotTwo_subsingleton _⟩, tilde_unknotTwo _, minus_unknotTwo _⟩

/-- On the grid of size five there is a sign assignment, and for it the integral hat homology of
the diagram of a trefoil is infinite cyclic in bidegree `(2, 1)` and vanishes in the other
bidegrees of Alexander grading at least `1`. -/
theorem exists_signAssignment_hat_trefoilFive :
    ∃ S : SignAssignment 5,
      Nonempty (trefoil.gridHomology ℤ S.sign {0} 2 (fun _ => 1) ≃ₗ[ℤ] ℤ) ∧
      (∀ d : ℤ, d ≠ 2 → Subsingleton (trefoil.gridHomology ℤ S.sign {0} d (fun _ => 1))) ∧
      ∀ (d : ℤ) (s : trefoil.Component → ℚ), (∀ c, 1 < s c) →
        Subsingleton (trefoil.gridHomology ℤ S.sign {0} d s) := by
  obtain ⟨S⟩ := nonempty_signAssignment 5
  exact ⟨S, hat_trefoilFive_two_one S, hat_trefoilFive_one_subsingleton S,
    hat_trefoilFive_subsingleton_of_lt S⟩

/-- On the grid of size four there is a sign assignment, and for it the integral tilde homology of
the Hopf link diagram is infinite cyclic in bidegree `(1, (1/2, 1/2))`, and that of the diagram
of the unlink in bidegrees `(0, (0, 0))` and `(-1, (0, 0))`; in the second diagram two rectangles
with equal targets cancel only because their signs are opposite. -/
theorem exists_signAssignment_tilde_hopfFour_unlinkFour :
    ∃ S : SignAssignment 4,
      Nonempty (hopf.gridHomology ℤ S.sign Finset.univ 1 (fun _ => 1 / 2) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (unlink.gridHomology ℤ S.sign Finset.univ 0 (fun _ => 0) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (unlink.gridHomology ℤ S.sign Finset.univ (-1) (fun _ => 0) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨S⟩ := nonempty_signAssignment 4
  exact ⟨S, (hopfFour_top_only ℤ S Finset.univ).1, (unlinkFour_top_only ℤ S Finset.univ).2.1,
    (unlinkFour_top_only ℤ S Finset.univ).2.2.1⟩

/-- The bidegrees of the complex: a variable lowers the Alexander grading of its own component
only, and grid homology vanishes in every bidegree in which no generator lies. -/
theorem gridHomology_subsingleton_and_degree_variable :
    (∀ (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (i : Fin n),
      G.generatorDegree (x, m + Pi.single i 1) =
        G.generatorDegree (x, m) + (-2, -Pi.single (G.comp i) 1)) ∧
      ∀ (k : Type) [CommRing k] (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d : ℤ)
        (s : G.Component → ℚ), (∀ g, G.generatorDegree g ≠ (d, s)) →
          Subsingleton (G.gridHomology k S Z d s) := by
  refine ⟨degree_variable G, fun k _ S Z d s h => ?_⟩
  have hzero : ∀ w ∈ G.gradedPiece k Z d s, w = 0 := fun w hw => by
    ext g
    by_contra hg
    exact h g ((Finsupp.mem_supported k w).1 hw (Finsupp.mem_support_iff.2 hg)).2
  have : Subsingleton ↥(LinearMap.ker (G.gridBoundary k S Z) ⊓ G.gradedPiece k Z d s) :=
    ⟨fun u v => Subtype.ext ((hzero u.1 u.2.2).trans (hzero v.1 v.2.2).symm)⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

end HomologySanity

end Diagram

end Grid

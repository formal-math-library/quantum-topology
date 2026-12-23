/-
Tests for the τ-invariant of a grid diagram with a sign assignment.
-/
import Canon.Grid.HatTau
import Canon.Grid.TauInvariant
import Canon.Lemmas.Grid.HatTau
import Canon.Lemmas.Grid.HatTauTrefoilFive
import Canon.Lemmas.Grid.HatTauTrefoilFiveMirror
import Canon.Lemmas.Grid.HatTauUnknotThree
import Canon.Lemmas.Grid.NonTorsion
import Canon.Lemmas.Grid.SignedHatTau
import Canon.Lemmas.Grid.SignedHatTauColumn
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.TrefoilFiveMirror

/-!
# Tests for the `τ`-invariant of a grid diagram with a sign assignment

* the quotient `Ĉ(G) = C⁻(G) / U_i C⁻(G)`: the submodule `U_i C⁻(G)` consists of the chains
  `U_i · e`; the differential of `Ĉ(G)` is, on classes, the signed count of empty rectangles of
  the sign assignment, and it squares to zero; the levels `F_m(Ĉ(G))` increase with `m`;
* the `τ`-invariant on chains: `m` is the `τ`-invariant exactly when some chain of the level `m`
  of the Alexander filtration is a cycle modulo `U_i` and not a boundary modulo `U_i`, while in
  every lower level every cycle modulo `U_i` is a boundary modulo `U_i`; it is enough to look at
  the levels `m` and `m - 1`; there is at most one such integer;
* the choices are harmless: two sign assignments give the same integers, for every grid diagram
  and every ring of coefficients; for a grid diagram of a knot, all of whose columns lie on one
  component, the variables of any two columns give the same integers;
* the unknot over the integers: for the grid diagram of grid number two, every sign assignment
  and either column, the `τ`-invariant is `0` and no other integer is; a sign assignment exists;
  the same holds over every domain of coefficients;
* the field with two elements, where the signs play no role: the relation is the least level of
  `Grid.Diagram.IsHatTau`, for every column, and the grid `τ`-invariant `Grid.Diagram.IsHatTau`
  itself for the first column;
* the trefoils, over the field with two elements: for the grid diagram of grid number five of
  the left-handed trefoil the `τ`-invariant is `-1`, for its mirror image it is `1`, and for a
  stabilized diagram of the unknot of grid number three it is `0`, for every sign assignment and
  every column; so the invariant is not constant and changes sign under mirror image;
* the zero ring of coefficients gives no `τ`-invariant.

The values rest on `Canon/Lemmas/Grid/SignedHatTau.lean`, `Canon/Lemmas/Grid/SignedHatTauColumn.lean`
and `Canon/Lemmas/Grid/HatTau.lean` with the files of the diagrams next to it; these files are
stated for chains of the grid complex and do not use the definitions tested here.
-/

namespace Grid

namespace Diagram

namespace TauInvariantSanity

/-! ### The quotient complex -/

/-- The submodule `U_i C⁻(G)` consists of the chains of the form `U_i · e`. -/
theorem mem_variableMultiples_iff (k : Type*) [CommRing k] {n : ℕ} (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    c ∈ IsTauInvariant.variableMultiples k n i ↔
      ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) k) • e = c := by
  unfold IsTauInvariant.variableMultiples
  rw [LinearMap.mem_range]
  simp only [LinearMap.lsmul_apply]

/-- A multiple `p · x` of a grid state lies in `U_i C⁻(G)` exactly when `U_i` divides `p`; so a
grid state itself does not, over a non-zero ring. -/
theorem single_mem_variableMultiples_iff (k : Type*) [CommRing k] {n : ℕ} (i : Fin n)
    (x : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    Finsupp.single x p ∈ IsTauInvariant.variableMultiples k n i ↔
      (MvPolynomial.X i : MvPolynomial (Fin n) k) ∣ p :=
  Diagram.single_mem_iff_X_dvd_of_commRing (mem_variableMultiples_iff k i)

/-- The differential of `Ĉ(G)` sends the class of a chain to the class of its image under the
signed count of empty rectangles of the sign assignment. -/
theorem hatDifferential_mk {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    (S : SignAssignment n) (i : Fin n) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    IsTauInvariant.hatDifferential G k S i ((IsTauInvariant.variableMultiples k n i).mkQ c) =
      (IsTauInvariant.variableMultiples k n i).mkQ (G.differential k S.sign c) := by
  rw [← G.gridDifferential_signAssignment k S]
  rfl

/-- The differential of `Ĉ(G)` squares to zero. -/
theorem hatDifferential_comp_self {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    (S : SignAssignment n) (i : Fin n) :
    IsTauInvariant.hatDifferential G k S i ∘ₗ IsTauInvariant.hatDifferential G k S i = 0 :=
  G.mapQ_gridDifferential_comp_self k S _

/-- The levels `F_m(Ĉ(G))` increase with `m`. -/
theorem hatLevel_mono {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (i : Fin n) {m m' : ℤ}
    (h : m ≤ m') : IsTauInvariant.hatLevel G k i m ≤ IsTauInvariant.hatLevel G k i m' :=
  Submodule.map_mono (G.alexanderFiltration_mono k fun _ => Int.cast_le.2 h)

/-! ### The `τ`-invariant on chains -/

/-- The `τ`-invariant in terms of chains of the grid complex `C⁻(G)` over `k[U_1, …, U_n]`, with
the signed count `∂` of empty rectangles of the sign assignment `S`: `m` is the `τ`-invariant
for the column `i` exactly when

* some chain `c` of the level `m` of the Alexander filtration, with `∂c` a multiple of `U_i`, is
  such that `c - ∂e` is a multiple of `U_i` for no chain `e`, and
* in every level `j < m`, every chain `c` with `∂c` a multiple of `U_i` is such that `c - ∂e` is
  a multiple of `U_i` for some chain `e`. -/
theorem isTauInvariant_iff_chains {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    (S : SignAssignment n) (i : Fin n) (m : ℤ) :
    G.IsTauInvariant k S i m ↔
      (∃ c ∈ G.alexanderFiltration k fun _ => (m : ℚ),
        (∃ f, G.differential k S.sign c = (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) ∧
        ∀ e f, c - G.differential k S.sign e ≠
          (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) ∧
      ∀ j < m, ∀ c ∈ G.alexanderFiltration k fun _ => (j : ℚ),
        (∃ f, G.differential k S.sign c = (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) →
        ∃ e f, c - G.differential k S.sign e =
          (MvPolynomial.X i : MvPolynomial (Fin n) k) • f :=
  G.isLeast_inducedFiltration_mapQ_gridDifferential_iff_chains k S (mem_variableMultiples_iff k i)
    _ m

/-- It is enough to look at two consecutive levels: `m` is the `τ`-invariant exactly when the
map to the homology of `Ĉ(G)` is non-zero from the homology of `F_m(Ĉ(G))` and zero from the
homology of `F_(m-1)(Ĉ(G))`. -/
theorem isTauInvariant_iff_pred {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    (S : SignAssignment n) (i : Fin n) (m : ℤ) :
    G.IsTauInvariant k S i m ↔
      FilteredComplex.inducedFiltration (IsTauInvariant.hatDifferential G k S i)
          (IsTauInvariant.hatLevel G k i) m ≠ ⊥ ∧
        FilteredComplex.inducedFiltration (IsTauInvariant.hatDifferential G k S i)
          (IsTauInvariant.hatLevel G k i) (m - 1) = ⊥ :=
  FilteredComplex.isLeast_inducedFiltration_ne_bot_iff_pred _
    (fun _ _ h => hatLevel_mono G k i h) m

/-- A grid diagram with its choices has at most one `τ`-invariant. -/
theorem isTauInvariant_unique {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    (S : SignAssignment n) (i : Fin n) (m m' : ℤ) (h : G.IsTauInvariant k S i m)
    (h' : G.IsTauInvariant k S i m') : m = m' :=
  IsLeast.unique h h'

/-- The `τ`-invariant through the levels of the Alexander filtration that have a chain which is
a cycle and not a boundary modulo `U_i`: the level `m` has one and the level `m - 1` has none. -/
theorem isTauInvariant_iff_hasSignedHatCycle {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    (S : SignAssignment n) (i : Fin n) (m : ℤ) :
    G.IsTauInvariant k S i m ↔
      G.HasSignedHatCycle k S.sign i m ∧ ¬ G.HasSignedHatCycle k S.sign i (m - 1) :=
  G.isLeast_inducedFiltration_mapQ_gridDifferential_iff k S (mem_variableMultiples_iff k i) _ m

/-! ### The choices -/

/-- The sign assignment does not matter: for every grid diagram, every commutative ring of
coefficients and every column, two sign assignments give the same `τ`-invariants. -/
theorem isTauInvariant_signAssignment_iff {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    (S₁ S₂ : SignAssignment n) (i : Fin n) (m : ℤ) :
    G.IsTauInvariant k S₁ i m ↔ G.IsTauInvariant k S₂ i m := by
  rw [isTauInvariant_iff_hasSignedHatCycle, isTauInvariant_iff_hasSignedHatCycle,
    G.hasSignedHatCycle_signAssignment_iff k S₁ S₂ i m,
    G.hasSignedHatCycle_signAssignment_iff k S₁ S₂ i (m - 1)]

/-- The chosen `O` does not matter for a knot: for a grid diagram all of whose columns lie on
one component, every commutative ring of coefficients and every sign assignment, the variables
of any two columns give the same `τ`-invariants. -/
theorem isTauInvariant_column_iff_of_knot {n : ℕ} (G : Diagram n)
    (hG : ∀ j j', G.comp j = G.comp j') (k : Type*) [CommRing k] (S : SignAssignment n)
    (i j : Fin n) (m : ℤ) : G.IsTauInvariant k S i m ↔ G.IsTauInvariant k S j m := by
  rw [isTauInvariant_iff_hasSignedHatCycle, isTauInvariant_iff_hasSignedHatCycle,
    hasSignedHatCycle_iff_of_forall_comp_eq hG S i j m,
    hasSignedHatCycle_iff_of_forall_comp_eq hG S i j (m - 1)]

/-- Neither choice matters for a knot: for a grid diagram all of whose columns lie on one
component, two sign assignments and two columns give the same `τ`-invariants, over every
commutative ring of coefficients. -/
theorem isTauInvariant_iff_of_knot {n : ℕ} (G : Diagram n)
    (hG : ∀ j j', G.comp j = G.comp j') (k : Type*) [CommRing k] (S₁ S₂ : SignAssignment n)
    (i j : Fin n) (m : ℤ) : G.IsTauInvariant k S₁ i m ↔ G.IsTauInvariant k S₂ j m :=
  (isTauInvariant_signAssignment_iff G k S₁ S₂ i m).trans
    (isTauInvariant_column_iff_of_knot G hG k S₂ i j m)

/-! ### The unknot, over the integers -/

/-- The unknot over the integers: for the grid diagram of grid number two with its `O`s on the
diagonal and its `X`s on the antidiagonal, every sign assignment and either column, an integer
is the `τ`-invariant exactly when it is `0`. -/
theorem isTauInvariant_int_unknotTwo_iff (S : SignAssignment 2) (i : Fin 2) (m : ℤ) :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsTauInvariant ℤ S i m ↔ m = 0 :=
  unknotTwo.isLeast_inducedFiltration_mapQ_gridDifferential_iff_eq ℤ S
    (mem_variableMultiples_iff ℤ i) _ (hasSignedHatCycle_unknotTwo_iff S i) m

/-- The unknot over the integers: `0` is the `τ`-invariant of the grid diagram of grid number
two, for every sign assignment and either column. -/
theorem isTauInvariant_int_unknotTwo_zero (S : SignAssignment 2) (i : Fin 2) :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsTauInvariant ℤ S i 0 :=
  (isTauInvariant_int_unknotTwo_iff S i 0).2 rfl

/-- The unknot over the integers: some sign assignment of the grid of size two makes `0` the
`τ`-invariant of the grid diagram of grid number two; so the statements for every sign
assignment are not empty. -/
theorem exists_isTauInvariant_int_unknotTwo_zero :
    ∃ S : SignAssignment 2, (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsTauInvariant ℤ S 0 0 :=
  (nonempty_signAssignment 2).elim fun S => ⟨S, isTauInvariant_int_unknotTwo_zero S 0⟩

/-- The unknot over the integers: `1` is not the `τ`-invariant of the grid diagram of grid
number two. -/
theorem not_isTauInvariant_int_unknotTwo_one (S : SignAssignment 2) (i : Fin 2) :
    ¬ (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsTauInvariant ℤ S i 1 :=
  fun h => absurd ((isTauInvariant_int_unknotTwo_iff S i 1).1 h) (by decide)

/-- The unknot over the integers: `-1` is not the `τ`-invariant of the grid diagram of grid
number two. -/
theorem not_isTauInvariant_int_unknotTwo_neg_one (S : SignAssignment 2) (i : Fin 2) :
    ¬ (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsTauInvariant ℤ S i (-1) :=
  fun h => absurd ((isTauInvariant_int_unknotTwo_iff S i (-1)).1 h) (by decide)

/-- The unknot over a domain of coefficients, such as the rational numbers or a finite field:
for the grid diagram of grid number two, every sign assignment and either column, an integer is
the `τ`-invariant exactly when it is `0`. -/
theorem isTauInvariant_unknotTwo_iff_of_isDomain (k : Type*) [CommRing k] [IsDomain k]
    (S : SignAssignment 2) (i : Fin 2) (m : ℤ) :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsTauInvariant k S i m ↔ m = 0 :=
  unknotTwo.isLeast_inducedFiltration_mapQ_gridDifferential_iff_eq k S
    (mem_variableMultiples_iff k i) _ (hasSignedHatCycle_unknotTwo_iff S i) m

/-! ### The field with two elements -/

/-- Over the field with two elements the signs play no role: for every sign assignment and
every column, the `τ`-invariant is the least level of `Grid.Diagram.IsHatTau` for that column. -/
theorem isTauInvariant_zmod_two_iff_atColumn {n : ℕ} (G : Diagram n) (S : SignAssignment n)
    (i : Fin n) (m : ℤ) : G.IsTauInvariant (ZMod 2) S i m ↔ IsHatTau.atColumn G i m := by
  have hN : ∀ c, c ∈ IsHatTau.varMultiples n i ↔
      ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c := by
    intro c
    unfold IsHatTau.varMultiples
    rw [LinearMap.mem_range]
    simp only [LinearMap.lsmul_apply]
  rw [isTauInvariant_iff_hasSignedHatCycle, G.hasSignedHatCycle_zmod_two_iff,
    G.hasSignedHatCycle_zmod_two_iff]
  exact (G.isLeast_inducedFiltration_mapQ_iff hN _ m).symm

/-- Over the field with two elements, for a grid diagram of grid number `n + 1`, every sign
assignment and the variable of the first column, the `τ`-invariant is the grid `τ`-invariant
`Grid.Diagram.IsHatTau`. -/
theorem isTauInvariant_zmod_two_iff_isHatTau {n : ℕ} (G : Diagram (n + 1))
    (S : SignAssignment (n + 1)) (m : ℤ) : G.IsTauInvariant (ZMod 2) S 0 m ↔ G.IsHatTau m :=
  (isTauInvariant_zmod_two_iff_atColumn G S 0 m).trans
    ⟨fun h => ⟨Nat.succ_pos n, h⟩, fun ⟨_, h⟩ => h⟩

/-- The left-handed trefoil over the field with two elements: for the grid diagram of grid
number five with the `O` of column `i` in row `i` and its `X` in row `i + 2` modulo `5`, every
sign assignment and every column, an integer is the `τ`-invariant exactly when it is `-1`. -/
theorem isTauInvariant_zmod_two_trefoilFive_iff (S : SignAssignment 5) (i : Fin 5) (m : ℤ) :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsTauInvariant (ZMod 2) S i m ↔ m = -1 := by
  rw [isTauInvariant_iff_hasSignedHatCycle, hasSignedHatCycle_zmod_two_iff,
    hasSignedHatCycle_zmod_two_iff]
  have h := hasHatCycle_trefoilFive_iff i
  rw [show (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5) = trefoilFive from rfl, h, h]
  omega

/-- The right-handed trefoil over the field with two elements: for the reflection of the
previous diagram in a horizontal line, the grid diagram of grid number five with the `O` of
column `i` in row `4 - i` and its `X` in row `4 - (i + 2)` (the sum modulo `5`), every sign
assignment and every column, an integer is the `τ`-invariant exactly when it is `1`. -/
theorem isTauInvariant_zmod_two_trefoilFiveMirror_iff (S : SignAssignment 5) (i : Fin 5)
    (m : ℤ) :
    (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsTauInvariant (ZMod 2) S i m ↔ m = 1 := by
  rw [isTauInvariant_iff_hasSignedHatCycle, hasSignedHatCycle_zmod_two_iff,
    hasSignedHatCycle_zmod_two_iff]
  have h := hasHatCycle_trefoilFiveMirror_iff i
  rw [show (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5) = trefoilFiveMirror from rfl, h, h]
  omega

/-- A grid move, over the field with two elements: for the grid diagram of grid number three
with the `O` of column `i` in row `i` and its `X` in row `i + 2` modulo `3`, which arises from
the grid diagram of the unknot of grid number two by a stabilization, every sign assignment and
every column, an integer is the `τ`-invariant exactly when it is `0`. -/
theorem isTauInvariant_zmod_two_unknotThree_iff (S : SignAssignment 3) (i : Fin 3) (m : ℤ) :
    (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ :
      Diagram 3).IsTauInvariant (ZMod 2) S i m ↔ m = 0 := by
  rw [isTauInvariant_iff_hasSignedHatCycle, hasSignedHatCycle_zmod_two_iff,
    hasSignedHatCycle_zmod_two_iff]
  have h := hasHatCycle_unknotThree_iff i
  rw [show (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3) =
      unknotThree from rfl, h, h]
  omega

/-! ### A ring of coefficients without a `τ`-invariant -/

/-- Over the zero ring no integer is a `τ`-invariant: the complex `Ĉ(G)` is zero. -/
theorem not_isTauInvariant_of_subsingleton {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]
    [Subsingleton k] (S : SignAssignment n) (i : Fin n) (m : ℤ) : ¬ G.IsTauInvariant k S i m := by
  rw [isTauInvariant_iff_hasSignedHatCycle]
  rintro ⟨⟨c, -, -, hce⟩, -⟩
  exact hce 0 0 (Subsingleton.elim _ _)

end TauInvariantSanity

end Diagram

end Grid

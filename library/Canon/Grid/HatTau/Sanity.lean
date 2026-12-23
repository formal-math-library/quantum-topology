/-
Tests for the grid τ-invariant through the complex `Ĉ(G)`.
-/
import Canon.Grid.HatTau
import Canon.Grid.Tau
import Canon.Lemmas.Grid.HatTau
import Canon.Lemmas.Grid.HatTauColumn
import Canon.Lemmas.Grid.HatTauTrefoilFive
import Canon.Lemmas.Grid.HatTauTrefoilFiveMirror
import Canon.Lemmas.Grid.HatTauUnknot
import Canon.Lemmas.Grid.HatTauUnknotThree
import Canon.Lemmas.Grid.NonTorsion
import Canon.Lemmas.Grid.TrefoilFiveMirror

/-!
# Tests for the grid `τ`-invariant through the complex `Ĉ(G)`

* the quotient `Ĉ(G) = C⁻(G) / U_i C⁻(G)`: the submodule `U_i C⁻(G)` consists of the chains
  `U_i · e`; the differential of `Ĉ(G)` is the differential of the grid complex on classes and
  squares to zero; the levels `F̂(G, m)` increase with `m`;
* the formulas of the source: on the class of a grid state the differential of `Ĉ(G)` counts the
  empty rectangles that do not contain the `O` of the column `i`, with the variables of the other
  `O`s; the subcomplex `F̂(G, m)` is generated over the field with two elements by the classes of
  the elements `U^a x` with `a i = 0` and `A(x) - ∑_j a_j ≤ m`;
* the least level for a column `i`, on chains: `m` is this level exactly when some chain of the
  level `m` of the Alexander filtration is a cycle modulo `U_i` and not a boundary modulo `U_i`,
  while in every lower level every cycle modulo `U_i` is a boundary modulo `U_i`; it is enough to
  look at the levels `m` and `m - 1`; there is at most one such level; its values on four grid
  diagrams, for every column;
* the grid `τ`-invariant is the least level for the first column: the column `0` when the grid
  number is not zero; the grid diagram with no column has no grid `τ`-invariant; a grid diagram
  has at most one; the relation on chains and the two consecutive levels again, for the variable
  of the first column of a grid diagram of grid number `n + 1`;
* the unknot: for the grid diagram of grid number two the grid `τ`-invariant is `0` and no other
  integer is; the same holds for a grid diagram of grid number three that arises from it by a
  stabilization;
* the trefoils: for the grid diagram of grid number five of the left-handed trefoil the grid
  `τ`-invariant is `-1`, and for its mirror image, a grid diagram of the right-handed trefoil, it
  is `1`; so the invariant is not constant and changes sign under mirror image;
* the choice of the column: on each of these four diagrams the variable of any other column in
  place of the first one gives the same integers;
* the choice of the column is harmless for every knot: for a grid diagram all of whose columns
  lie on one component, which these four are, the least level is the same for every column, so
  the grid `τ`-invariant is the least level for every column and the numbering of the white
  dots does not matter;
* the two `τ`-invariants: on each of these four diagrams an integer is the grid `τ`-invariant
  through `Ĉ(G)` exactly when it is the value of `Grid.Diagram.tau`, the invariant read off from
  the grid homology `GH⁻(G)`.

The values rest on `Canon/Lemmas/Grid/HatTau.lean` and on the files of the four diagrams next to
it, and the independence of the column on `Canon/Lemmas/Grid/HatTauColumn.lean`; these files are
stated for chains of the grid complex and do not use the definitions tested here.
-/

namespace Grid

namespace Diagram

namespace HatTauSanity

/-! ### The quotient complex -/

/-- The submodule `U_i C⁻(G)` consists of the chains of the form `U_i · e`. -/
theorem mem_varMultiples_iff {n : ℕ} (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    c ∈ IsHatTau.varMultiples n i ↔
      ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • e = c := by
  unfold IsHatTau.varMultiples
  rw [LinearMap.mem_range]
  simp only [LinearMap.lsmul_apply]

/-- A multiple `p · x` of a grid state lies in `U_i C⁻(G)` exactly when `U_i` divides `p`; so a
grid state itself does not. -/
theorem single_mem_varMultiples_iff {n : ℕ} (i : Fin n) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    Finsupp.single x p ∈ IsHatTau.varMultiples n i ↔
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ∣ p :=
  Diagram.single_mem_iff_X_dvd (mem_varMultiples_iff i)

/-- The differential of `Ĉ(G)` sends the class of a chain to the class of its differential in
the grid complex over the field with two elements. -/
theorem differential_mk {n : ℕ} (G : Diagram n) (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    IsHatTau.differential G i ((IsHatTau.varMultiples n i).mkQ c) =
      (IsHatTau.varMultiples n i).mkQ (G.differential (ZMod 2) (fun _ => 1) c) :=
  rfl

/-- The differential of `Ĉ(G)` squares to zero. -/
theorem differential_comp_self {n : ℕ} (G : Diagram n) (i : Fin n) :
    IsHatTau.differential G i ∘ₗ IsHatTau.differential G i = 0 :=
  G.mapQ_differential_comp_self _

/-- The levels `F̂(G, m)` increase with `m`. -/
theorem level_mono {n : ℕ} (G : Diagram n) (i : Fin n) {m m' : ℤ} (h : m ≤ m') :
    IsHatTau.level G i m ≤ IsHatTau.level G i m' :=
  Submodule.map_mono (G.alexanderFiltration_mono (ZMod 2) fun _ => Int.cast_le.2 h)

/-! ### The formulas of the source -/

/-- The differential of `Ĉ(G)` on generators: the class of `p · x`, for a grid state `x` and a
polynomial `p`, is sent to the sum over the empty rectangles `r` starting at `x` that do not
contain the `O` of the column `i` of the classes of `p · ∏_{j ≠ i} U_j^{O_j(r)} · y`, where `y`
is the state at which `r` ends and `O_j(r)` is the number of times the `O` of the column `j`
appears in `r`. -/
theorem differential_mkQ_single {n : ℕ} (G : Diagram n) (i : Fin n)
    (x : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) (ZMod 2)) :
    IsHatTau.differential G i ((IsHatTau.varMultiples n i).mkQ (Finsupp.single x p)) =
      ∑ r ∈ Finset.univ.filter
          (fun r : EmptyRectB n => r.src = x ∧ r.rect.chain (i, G.O i) = 0),
        (IsHatTau.varMultiples n i).mkQ (Finsupp.single r.tgt
          (p * ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) ^
            (r.rect.chain (j, G.O j)).toNat)) :=
  G.mapQ_differential_mkQ_single (mem_varMultiples_iff i) _ x p

/-- The generators of the subcomplexes for a knot: for a grid diagram `G` of a knot the
subcomplex `F̂(G, m)` is generated, as a vector space over the field with two elements, by the
classes of the elements `U^a x`, with `x` a grid state and `a` a family of exponents that
vanishes at `i`, such that `A(x) - ∑_j a_j ≤ m`. -/
theorem level_restrictScalars_eq_span_of_knot {n : ℕ} (G : Diagram n)
    (hG : ∀ j j', G.comp j = G.comp j') (i : Fin n) (m : ℤ) :
    (IsHatTau.level G i m).restrictScalars (ZMod 2) = Submodule.span (ZMod 2)
      {q | ∃ (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ), a i = 0 ∧
        G.alexander x (G.comp i) - ∑ j, (a j : ℚ) ≤ m ∧
        q = (IsHatTau.varMultiples n i).mkQ (Finsupp.single x (MvPolynomial.monomial a 1))} :=
  G.map_mkQ_alexanderFiltration_restrictScalars_eq_span_of_forall_comp_eq
    (mem_varMultiples_iff i) hG m

/-- The generators of the subcomplexes for a link: for every grid diagram `G` the subcomplex
`F̂(G, m)` is generated, as a vector space over the field with two elements, by the classes of
the elements `U^a x`, with `x` a grid state and `a` a family of exponents that vanishes at `i`,
such that for every component the Alexander grading of `x` minus the sum of the exponents over
the columns of the component is at most `m`. -/
theorem level_restrictScalars_eq_span {n : ℕ} (G : Diagram n) (i : Fin n) (m : ℤ) :
    (IsHatTau.level G i m).restrictScalars (ZMod 2) = Submodule.span (ZMod 2)
      {q | ∃ (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ), a i = 0 ∧
        (∀ comp : G.Component, G.alexander x comp - ∑ j ∈ G.columns comp, (a j : ℚ) ≤ m) ∧
        q = (IsHatTau.varMultiples n i).mkQ (Finsupp.single x (MvPolynomial.monomial a 1))} :=
  G.map_mkQ_alexanderFiltration_restrictScalars_eq_span (mem_varMultiples_iff i) m

/-- The class of an element `U^a x` whose exponent of `U_i` is not zero vanishes in `Ĉ(G)`. -/
theorem mkQ_single_monomial_eq_zero {n : ℕ} (i : Fin n) (x : Equiv.Perm (Fin n))
    (a : Fin n →₀ ℕ) (ha : a i ≠ 0) :
    (IsHatTau.varMultiples n i).mkQ
      (Finsupp.single x (MvPolynomial.monomial a (1 : ZMod 2))) = 0 :=
  Diagram.mkQ_single_monomial_eq_zero (mem_varMultiples_iff i) x ha

/-! ### The least level for a column -/

/-- The least level for the column `i` in terms of chains of the grid complex `C⁻(G)` over the
field with two elements: `m` is the least level whose map to the homology of
`Ĉ(G) = C⁻(G) / U_i C⁻(G)` is non-zero exactly when

* some chain `c` of the level `m` of the Alexander filtration, with `∂c` a multiple of `U_i`, is
  such that `c - ∂e` is a multiple of `U_i` for no chain `e`, and
* in every level `k < m`, every chain `c` with `∂c` a multiple of `U_i` is such that `c - ∂e` is
  a multiple of `U_i` for some chain `e`. -/
theorem atColumn_iff_chains {n : ℕ} (G : Diagram n) (i : Fin n) (m : ℤ) :
    IsHatTau.atColumn G i m ↔
      (∃ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ),
        (∃ f, G.differential (ZMod 2) (fun _ => 1) c =
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) ∧
        ∀ e f, c - G.differential (ZMod 2) (fun _ => 1) e ≠
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) ∧
      ∀ k < m, ∀ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (k : ℚ),
        (∃ f, G.differential (ZMod 2) (fun _ => 1) c =
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) →
        ∃ e f, c - G.differential (ZMod 2) (fun _ => 1) e =
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f :=
  G.isLeast_inducedFiltration_mapQ_iff_chains (mem_varMultiples_iff i) _ m

/-- It is enough to look at two consecutive levels: `m` is the least level for the column `i`
exactly when the map to the homology of `Ĉ(G)` is non-zero from the homology of `F̂(G, m)` and
zero from the homology of `F̂(G, m - 1)`. -/
theorem atColumn_iff_pred {n : ℕ} (G : Diagram n) (i : Fin n) (m : ℤ) :
    IsHatTau.atColumn G i m ↔
      FilteredComplex.inducedFiltration (IsHatTau.differential G i) (IsHatTau.level G i) m ≠ ⊥ ∧
        FilteredComplex.inducedFiltration (IsHatTau.differential G i) (IsHatTau.level G i)
          (m - 1) = ⊥ :=
  FilteredComplex.isLeast_inducedFiltration_ne_bot_iff_pred _
    (fun _ _ h => level_mono G i h) m

/-- A grid diagram has at most one least level for a given column. -/
theorem atColumn_unique {n : ℕ} (G : Diagram n) (i : Fin n) (m m' : ℤ)
    (h : IsHatTau.atColumn G i m) (h' : IsHatTau.atColumn G i m') : m = m' :=
  IsLeast.unique h h'

/-- The unknot: for the grid diagram of grid number two with its `O`s on the diagonal and its
`X`s on the antidiagonal, an integer is the least level for a column exactly when it is `0`,
whichever of the two variables is set to zero. -/
theorem atColumn_unknotTwo_iff (i : Fin 2) (m : ℤ) :
    IsHatTau.atColumn (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2) i m ↔ m = 0 :=
  unknotTwo.isLeast_inducedFiltration_mapQ_iff_eq (mem_varMultiples_iff i) _
    (hasHatCycle_unknotTwo_iff i) m

/-- A grid move: for the grid diagram of grid number three with the `O` of column `i` in row `i`
and its `X` in row `i + 2` modulo `3`, which arises from the grid diagram of the unknot of grid
number two by a stabilization, an integer is the least level for a column exactly when it is
`0`, whichever of the three variables is set to zero. -/
theorem atColumn_unknotThree_iff (i : Fin 3) (m : ℤ) :
    IsHatTau.atColumn (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3)
      i m ↔ m = 0 :=
  unknotThree.isLeast_inducedFiltration_mapQ_iff_eq (mem_varMultiples_iff i) _
    (hasHatCycle_unknotThree_iff i) m

/-- The left-handed trefoil: for the grid diagram of grid number five with the `O` of column `i`
in row `i` and its `X` in row `i + 2` modulo `5`, an integer is the least level for a column
exactly when it is `-1`, whichever of the five variables is set to zero. -/
theorem atColumn_trefoilFive_iff (i : Fin 5) (m : ℤ) :
    IsHatTau.atColumn (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5) i m ↔ m = -1 :=
  trefoilFive.isLeast_inducedFiltration_mapQ_iff_eq (mem_varMultiples_iff i) _
    (hasHatCycle_trefoilFive_iff i) m

/-- The right-handed trefoil: for the reflection of the previous diagram in a horizontal line,
the grid diagram of grid number five with the `O` of column `i` in row `4 - i` and its `X` in
row `4 - (i + 2)` (the sum modulo `5`), an integer is the least level for a column exactly when
it is `1`, whichever of the five variables is set to zero. -/
theorem atColumn_trefoilFiveMirror_iff (i : Fin 5) (m : ℤ) :
    IsHatTau.atColumn (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5) i m ↔ m = 1 :=
  trefoilFiveMirror.isLeast_inducedFiltration_mapQ_iff_eq (mem_varMultiples_iff i) _
    (hasHatCycle_trefoilFiveMirror_iff i) m

/-! ### The grid `τ`-invariant: the first column -/

/-- When the grid number is not zero, the grid `τ`-invariant is the least level for the column
`0`. -/
theorem isHatTau_iff_atColumn_zero {n : ℕ} [NeZero n] (G : Diagram n) (m : ℤ) :
    G.IsHatTau m ↔ IsHatTau.atColumn G 0 m :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.pos_of_neZero n, h⟩⟩

/-- The grid diagram with no column has no grid `τ`-invariant. -/
theorem not_isHatTau_of_gridNumber_zero (G : Diagram 0) (m : ℤ) : ¬ G.IsHatTau m :=
  fun ⟨h, _⟩ => absurd h (lt_irrefl 0)

/-- The grid `τ`-invariant in terms of chains of the grid complex `C⁻(G)` over the field with
two elements, `U_0` being the variable of the first column of a grid diagram of grid number
`n + 1`: `m` is the grid `τ`-invariant exactly when

* some chain `c` of the level `m` of the Alexander filtration, with `∂c` a multiple of `U_0`, is
  such that `c - ∂e` is a multiple of `U_0` for no chain `e`, and
* in every level `k < m`, every chain `c` with `∂c` a multiple of `U_0` is such that `c - ∂e` is
  a multiple of `U_0` for some chain `e`. -/
theorem isHatTau_iff_chains {n : ℕ} (G : Diagram (n + 1)) (m : ℤ) :
    G.IsHatTau m ↔
      (∃ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ),
        (∃ f, G.differential (ZMod 2) (fun _ => 1) c =
          (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) (ZMod 2)) • f) ∧
        ∀ e f, c - G.differential (ZMod 2) (fun _ => 1) e ≠
          (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) (ZMod 2)) • f) ∧
      ∀ k < m, ∀ c ∈ G.alexanderFiltration (ZMod 2) fun _ => (k : ℚ),
        (∃ f, G.differential (ZMod 2) (fun _ => 1) c =
          (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) (ZMod 2)) • f) →
        ∃ e f, c - G.differential (ZMod 2) (fun _ => 1) e =
          (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) (ZMod 2)) • f :=
  (isHatTau_iff_atColumn_zero G m).trans (atColumn_iff_chains G 0 m)

/-- It is enough to look at two consecutive levels: for a grid diagram of grid number `n + 1`,
`m` is the grid `τ`-invariant exactly when, with the variable of the first column set to zero,
the map to the homology of `Ĉ(G)` is non-zero from the homology of `F̂(G, m)` and zero from the
homology of `F̂(G, m - 1)`. -/
theorem isHatTau_iff_pred {n : ℕ} (G : Diagram (n + 1)) (m : ℤ) :
    G.IsHatTau m ↔
      FilteredComplex.inducedFiltration (IsHatTau.differential G 0) (IsHatTau.level G 0) m ≠ ⊥ ∧
        FilteredComplex.inducedFiltration (IsHatTau.differential G 0) (IsHatTau.level G 0)
          (m - 1) = ⊥ :=
  (isHatTau_iff_atColumn_zero G m).trans (atColumn_iff_pred G 0 m)

/-- A grid diagram has at most one grid `τ`-invariant. -/
theorem isHatTau_unique {n : ℕ} (G : Diagram n) (m m' : ℤ) (h : G.IsHatTau m)
    (h' : G.IsHatTau m') : m = m' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact IsLeast.unique h h'

/-! ### The unknot -/

/-- The unknot: for the grid diagram of grid number two with its `O`s on the diagonal and its
`X`s on the antidiagonal, an integer is the grid `τ`-invariant exactly when it is `0`. -/
theorem isHatTau_unknotTwo_iff (m : ℤ) :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsHatTau m ↔ m = 0 :=
  (isHatTau_iff_atColumn_zero _ m).trans (atColumn_unknotTwo_iff 0 m)

/-- The unknot: `0` is the grid `τ`-invariant of the grid diagram of grid number two. -/
theorem isHatTau_unknotTwo_zero :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsHatTau 0 :=
  (isHatTau_unknotTwo_iff 0).2 rfl

/-- The unknot: `1` is not the grid `τ`-invariant of the grid diagram of grid number two. -/
theorem not_isHatTau_unknotTwo_one :
    ¬ (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsHatTau 1 :=
  fun h => absurd ((isHatTau_unknotTwo_iff 1).1 h) (by decide)

/-- The unknot: `-1` is not the grid `τ`-invariant of the grid diagram of grid number two. -/
theorem not_isHatTau_unknotTwo_neg_one :
    ¬ (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsHatTau (-1) :=
  fun h => absurd ((isHatTau_unknotTwo_iff (-1)).1 h) (by decide)

/-- A grid move: for the grid diagram of grid number three with the `O` of column `i` in row `i`
and its `X` in row `i + 2` modulo `3`, which arises from the grid diagram of the unknot of grid
number two by a stabilization, an integer is the grid `τ`-invariant exactly when it is `0`. -/
theorem isHatTau_unknotThree_iff (m : ℤ) :
    (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3).IsHatTau m ↔
      m = 0 :=
  (isHatTau_iff_atColumn_zero _ m).trans (atColumn_unknotThree_iff 0 m)

/-! ### The trefoils -/

/-- The left-handed trefoil: for the grid diagram of grid number five with the `O` of column `i`
in row `i` and its `X` in row `i + 2` modulo `5`, an integer is the grid `τ`-invariant exactly
when it is `-1`. -/
theorem isHatTau_trefoilFive_iff (m : ℤ) :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau m ↔ m = -1 :=
  (isHatTau_iff_atColumn_zero _ m).trans (atColumn_trefoilFive_iff 0 m)

/-- The right-handed trefoil: for the reflection of the previous diagram in a horizontal line,
the grid diagram of grid number five with the `O` of column `i` in row `4 - i` and its `X` in
row `4 - (i + 2)` (the sum modulo `5`), an integer is the grid `τ`-invariant exactly when it is
`1`. -/
theorem isHatTau_trefoilFiveMirror_iff (m : ℤ) :
    (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau m ↔ m = 1 :=
  (isHatTau_iff_atColumn_zero _ m).trans (atColumn_trefoilFiveMirror_iff 0 m)

/-- The left-handed trefoil: `0` is not the grid `τ`-invariant of its grid diagram of grid number
five, so the invariant is not constant. -/
theorem not_isHatTau_trefoilFive_zero :
    ¬ (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau 0 :=
  fun h => absurd ((isHatTau_trefoilFive_iff 0).1 h) (by decide)

/-- The right-handed trefoil: `-1`, the grid `τ`-invariant of the mirror diagram, is not the grid
`τ`-invariant of its grid diagram of grid number five; the sign is seen. -/
theorem not_isHatTau_trefoilFiveMirror_neg_one :
    ¬ (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau (-1) :=
  fun h => absurd ((isHatTau_trefoilFiveMirror_iff (-1)).1 h) (by decide)

/-! ### The choice of the column -/

/-- The unknot: the grid `τ`-invariant of the grid diagram of grid number two, computed with the
variable of the first column set to zero, is also the least level for the other column. -/
theorem isHatTau_unknotTwo_iff_atColumn (i : Fin 2) (m : ℤ) :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsHatTau m ↔
      IsHatTau.atColumn (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2) i m :=
  (isHatTau_unknotTwo_iff m).trans (atColumn_unknotTwo_iff i m).symm

/-- The unknot of grid number three: the grid `τ`-invariant, computed with the variable of the
first column set to zero, is also the least level for each of the other columns. -/
theorem isHatTau_unknotThree_iff_atColumn (i : Fin 3) (m : ℤ) :
    (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3).IsHatTau m ↔
      IsHatTau.atColumn
        (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3) i m :=
  (isHatTau_unknotThree_iff m).trans (atColumn_unknotThree_iff i m).symm

/-- The left-handed trefoil: the grid `τ`-invariant of its grid diagram of grid number five,
computed with the variable of the first column set to zero, is also the least level for each of
the other columns. -/
theorem isHatTau_trefoilFive_iff_atColumn (i : Fin 5) (m : ℤ) :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau m ↔
    IsHatTau.atColumn (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5) i m :=
  (isHatTau_trefoilFive_iff m).trans (atColumn_trefoilFive_iff i m).symm

/-- The right-handed trefoil: the grid `τ`-invariant of its grid diagram of grid number five,
computed with the variable of the first column set to zero, is also the least level for each of
the other columns. -/
theorem isHatTau_trefoilFiveMirror_iff_atColumn (i : Fin 5) (m : ℤ) :
    (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau m ↔
    IsHatTau.atColumn (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5) i m :=
  (isHatTau_trefoilFiveMirror_iff m).trans (atColumn_trefoilFiveMirror_iff i m).symm

/-! ### The choice of the column is harmless for a knot -/

/-- The choice of the column does not matter for a knot: for a grid diagram all of whose
columns lie on one component, an integer is the least level for the variable of one column
exactly when it is the least level for the variable of any other column.  The operator counting
the empty rectangles through the `X`s between the two columns is a homotopy between the two
variables. -/
theorem atColumn_iff_atColumn_of_knot {n : ℕ} (G : Diagram n)
    (hG : ∀ j j', G.comp j = G.comp j') (i j : Fin n) (m : ℤ) :
    IsHatTau.atColumn G i m ↔ IsHatTau.atColumn G j m :=
  ((G.isLeast_inducedFiltration_mapQ_iff (mem_varMultiples_iff i) _ m).trans
    (and_congr (G.hasHatCycle_iff_of_forall_comp_eq hG i j m)
      (not_congr (G.hasHatCycle_iff_of_forall_comp_eq hG i j (m - 1))))).trans
    (G.isLeast_inducedFiltration_mapQ_iff (mem_varMultiples_iff j) _ m).symm

/-- The numbering of the white dots does not matter for a knot: for a grid diagram all of whose
columns lie on one component, the grid `τ`-invariant, which is defined with the variable of the
first column, is the least level for the variable of every column. -/
theorem isHatTau_iff_atColumn_of_knot {n : ℕ} (G : Diagram n)
    (hG : ∀ j j', G.comp j = G.comp j') (i : Fin n) (m : ℤ) :
    G.IsHatTau m ↔ IsHatTau.atColumn G i m :=
  ⟨fun ⟨h0, h⟩ => (atColumn_iff_atColumn_of_knot G hG ⟨0, h0⟩ i m).1 h,
    fun h => ⟨i.pos, (atColumn_iff_atColumn_of_knot G hG i ⟨0, i.pos⟩ m).1 h⟩⟩

/-- No white dot is singled out for a knot: for a grid diagram all of whose columns lie on one
component, an integer is the grid `τ`-invariant exactly when the grid number is not zero and
the integer is the least level for every column at once. -/
theorem isHatTau_iff_forall_atColumn_of_knot {n : ℕ} (G : Diagram n)
    (hG : ∀ j j', G.comp j = G.comp j') (m : ℤ) :
    G.IsHatTau m ↔ 0 < n ∧ ∀ i, IsHatTau.atColumn G i m :=
  ⟨fun h => ⟨h.1, fun i => (isHatTau_iff_atColumn_of_knot G hG i m).1 h⟩,
    fun h => ⟨h.1, h.2 ⟨0, h.1⟩⟩⟩

/-- The grid diagram of the unknot of grid number two is a diagram of a knot: its two columns
lie on one component. -/
theorem comp_eq_comp_unknotTwo (j j' : Fin 2) :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).comp j =
      (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).comp j' := by
  revert j j'
  decide

/-- The grid diagram of the left-handed trefoil of grid number five is a diagram of a knot: its
five columns lie on one component. -/
theorem comp_eq_comp_trefoilFive (j j' : Fin 5) :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).comp j =
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).comp j' := by
  revert j j'
  decide

/-- The left-handed trefoil again, now from the general statement: the grid `τ`-invariant of
its grid diagram of grid number five is the least level for each of the five columns, because
the diagram is a diagram of a knot. -/
theorem isHatTau_trefoilFive_iff_atColumn_of_knot (i : Fin 5) (m : ℤ) :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau m ↔
    IsHatTau.atColumn (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5) i m :=
  isHatTau_iff_atColumn_of_knot _ comp_eq_comp_trefoilFive i m

/-! ### The two `τ`-invariants -/

/-- The unknot: for the grid diagram of grid number two, an integer is the grid `τ`-invariant
through `Ĉ(G)` exactly when it is the invariant `τ` read off from the grid homology `GH⁻(G)`. -/
theorem isHatTau_iff_eq_tau_unknotTwo (m : ℤ) :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).IsHatTau m ↔
      m = (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).tau := by
  have h : unknotTwo.tau = 0 := by
    unfold tau
    rw [IsGreatest.csSup_eq unknotTwo_isGreatest_nonTorsion, neg_zero]
  exact (isHatTau_unknotTwo_iff m).trans (by rw [← h]; rfl)

/-- The unknot of grid number three: an integer is the grid `τ`-invariant through `Ĉ(G)` exactly
when it is the invariant `τ` read off from the grid homology `GH⁻(G)`. -/
theorem isHatTau_iff_eq_tau_unknotThree (m : ℤ) :
    (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3).IsHatTau m ↔
      m = (⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩ : Diagram 3).tau := by
  have h : unknotThree.tau = 0 := by
    unfold tau
    rw [IsGreatest.csSup_eq unknotThree_isGreatest_nonTorsion, neg_zero]
  exact (isHatTau_unknotThree_iff m).trans (by rw [← h]; rfl)

/-- The left-handed trefoil: for its grid diagram of grid number five, an integer is the grid
`τ`-invariant through `Ĉ(G)` exactly when it is the invariant `τ` read off from the grid
homology `GH⁻(G)`. -/
theorem isHatTau_iff_eq_tau_trefoilFive (m : ℤ) :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau m ↔
      m = (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
        Diagram 5).tau := by
  have h : trefoilFive.tau = -1 := by
    unfold tau
    rw [IsGreatest.csSup_eq trefoilFive_isGreatest_nonTorsion]
  exact (isHatTau_trefoilFive_iff m).trans (by rw [← h]; rfl)

/-- The right-handed trefoil: for its grid diagram of grid number five, an integer is the grid
`τ`-invariant through `Ĉ(G)` exactly when it is the invariant `τ` read off from the grid
homology `GH⁻(G)`. -/
theorem isHatTau_iff_eq_tau_trefoilFiveMirror (m : ℤ) :
    (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
      Diagram 5).IsHatTau m ↔
      m = (⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
        ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩ :
        Diagram 5).tau := by
  have h : trefoilFiveMirror.tau = 1 := by
    unfold tau
    rw [IsGreatest.csSup_eq trefoilFiveMirror_isGreatest_nonTorsion, neg_neg]
  exact (isHatTau_trefoilFiveMirror_iff m).trans (by rw [← h]; rfl)

end HatTauSanity

end Diagram

end Grid

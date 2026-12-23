import Canon.BraidRep.UniversalAnyons
import Canon.Lemmas.BraidRep.AbelianAnyon
import Canon.Lemmas.BraidRep.Anyon
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.BraidRep.Transfer
import Canon.Lemmas.QuantumSl2.TiltingBraidingUniversal
import Canon.Lemmas.QuantumSl2.TiltingNonAbelian
import Canon.Lemmas.QuantumSl2.TiltingPropertyF
import Canon.PropertyF.Basic
import Canon.QuantumSl2.SpinHalf

/-!
# Tests for braiding universality of an object

* Forms of the notion: the simple objects may be replaced by representatives of their
  isomorphism classes, and the spaces `Hom(L i, X^{⊗n})` of all representatives may be put
  together in their direct sum. The notion only depends on the isomorphism class of the
  object; the threshold may be put at a number of strands that has a sector of dimension at
  least two; and "of dimension at least two" may be read as "not a line".
  In a category with kernels in which every `X^{⊗n}` is a finite direct sum of simple objects,
  the notion may be read on the irreducible subrepresentations of the spaces `End(X^{⊗n})`, on
  which the braid groups act by composition: this is the form of Rowell and Wang.
* What it gives: a braiding universal object has an irreducible sector of dimension at least
  two whose closed image contains its special unitary group, so the image of some braid group
  is infinite. In a category with property F, in a symmetric category, and whenever the braid
  groups act on the tensor powers through finite groups, no object is braiding universal.
* The abelian anyons fail it: the unit object, every object whose braiding with itself is a
  scalar, and the graded lines, such as the semion; so does a zero object. The unit object and the semion have the
  first property of the definition from no strands on, and irreducible sectors for every
  number of strands, all of them lines: the second property alone excludes them.
* Objects with large sectors that fail it: every object that has two copies of a simple unit
  object as a retract, such as the plane `ℂ²` of complex vector spaces, whose spaces
  `Hom(ℂ, (ℂ²)^{⊗n})` have irreducible sectors of dimension at least two for all `n ≥ 3`; for
  the plane the failure is also shown on the spaces `End((ℂ²)^{⊗n})`.
* Sufficient conditions: density on the whole spaces `Hom(Y, X^{⊗n})` from some number of
  strands on, with one such space of dimension at least two; the same for a model of the
  representations up to equivalence.
* A real example: the anyon of spin `1/2` of quantum `SU(2)` at a root of unity. For `r ≥ 5`
  other than `6`, the object of spin `1/2` of the Verlinde category of quantum `sl₂` at a
  parameter `s` with `s⁴ = e^{2πi/r}`, such as `s = A⁻¹` with `A = i e^{-πi/(2r)}`, is braiding
  universal; its braid groups have infinite images for arbitrarily large numbers of strands.
  At `r = 5` this is the anyon of spin `1/2` of `(A₁, 3)`.
* Real anyons that fail it: at `r = 4`, the Ising case, and at `r = 6`, the object of spin
  `1/2` at `s = A⁻¹` has irreducible sectors other than lines for arbitrarily large numbers of
  strands, and is not braiding universal, the Verlinde category having property F.
* The criterion of the property F conjecture, for this family: for `r ≥ 2` and
  `s⁴ = e^{2πi/r}`, the object of spin `1/2` is braiding universal exactly when `r` is none of
  `2, 3, 4, 6`, that is, exactly when the square of its Frobenius–Perron dimension
  `2 cos(π/r)` is not an integer.
-/

namespace BraidRep.UniversalAnyonsSanity

open CategoryTheory MonoidalCategory

universe v u

section Forms

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The simple objects may be replaced by representatives: for objects `L i` that represent the
simple objects up to isomorphism, the notion may be read on the spaces `Hom(L i, X^{⊗n})`. -/
theorem isBraidingUniversal_iff_representatives {ι : Type*} (L : ι → C) (hL : ∀ i, Simple (L i))
    (hs : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ L i)) (X : C) :
    IsBraidingUniversal X ↔
      ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → ∀ (i : ι) (W : Subrepresentation (homRep ℂ (L i) X n)),
        W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ n : ℕ, n₀ ≤ n ∧ ∃ (i : ι) (W : Subrepresentation (homRep ℂ (L i) X n)),
          W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule := by
  constructor
  · rintro ⟨n₀, h1, n, hn, Y, hY, W, hW, h2⟩
    obtain ⟨i, ⟨e⟩⟩ := hs Y hY
    obtain ⟨W', hW', h2'⟩ := JonesRep.exists_isIrreducible_one_lt_finrank_of_equiv
      (homRepEquivOfIsoLeft e X n) ⟨W, hW, h2⟩
    exact ⟨n₀, fun n hn i W hW => h1 n hn (L i) (hL i) W hW, n, hn, i, W', hW', h2'⟩
  · rintro ⟨n₀, h1, n, hn, i, W, hW, h2⟩
    refine ⟨n₀, fun n hn Y hY W hW => ?_, n, hn, L i, hL i, W, hW, h2⟩
    obtain ⟨i, ⟨e⟩⟩ := hs Y hY
    exact JonesRep.closureContainsSU_subrepresentation_of_equiv
      (homRepEquivOfIsoLeft e X n).symm (h1 n hn i) W hW

/-- The spaces of all charges together: for objects `L i` that represent the simple objects up
to isomorphism, the notion may be read on the irreducible subrepresentations of the direct
sums of the spaces `Hom(L i, X^{⊗n})`, on which Rowell and Wang let the braid groups act. -/
theorem isBraidingUniversal_iff_directSum {ι : Type*} [DecidableEq ι] (L : ι → C)
    (hL : ∀ i, Simple (L i)) (hs : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ L i)) (X : C) :
    IsBraidingUniversal X ↔
      ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n →
        ∀ W : Subrepresentation (Representation.directSum fun i : ι => homRep ℂ (L i) X n),
          W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ n : ℕ, n₀ ≤ n ∧
          ∃ W : Subrepresentation (Representation.directSum fun i : ι => homRep ℂ (L i) X n),
            W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule := by
  rw [isBraidingUniversal_iff_representatives L hL hs X]
  exact exists_congr fun n₀ => and_congr
    (forall_congr' fun n => forall_congr' fun _ =>
      (JonesRep.closureContainsSU_subrepresentation_directSum_iff
        (fun i : ι => homRep ℂ (L i) X n)).symm)
    (exists_congr fun n => and_congr_right fun _ =>
      (JonesRep.exists_isIrreducible_one_lt_finrank_directSum_iff
        (fun i : ι => homRep ℂ (L i) X n)).symm)

open Classical in
/-- Without a choice of representatives: the notion may be read on the irreducible
subrepresentations of the direct sums of the spaces `Hom(Y, X^{⊗n})` over all simple objects
`Y`. -/
theorem isBraidingUniversal_iff_directSum_simple (X : C) :
    IsBraidingUniversal X ↔
      ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n →
        ∀ W : Subrepresentation
          (Representation.directSum fun Y : {Y : C // Simple Y} => homRep ℂ Y.1 X n),
          W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ n : ℕ, n₀ ≤ n ∧ ∃ W : Subrepresentation
            (Representation.directSum fun Y : {Y : C // Simple Y} => homRep ℂ Y.1 X n),
          W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule :=
  isBraidingUniversal_iff_directSum (fun Y : {Y : C // Simple Y} => Y.1) (fun Y => Y.2)
    (fun Y hY => ⟨⟨Y, hY⟩, ⟨Iso.refl Y⟩⟩) X

/-- Braiding universality only depends on the isomorphism class of the object. -/
theorem isBraidingUniversal_iff_of_iso {X X' : C} (e : X ≅ X') :
    IsBraidingUniversal X ↔ IsBraidingUniversal X' :=
  ⟨isBraidingUniversal_of_iso e, isBraidingUniversal_of_iso e.symm⟩

/-- The threshold may be put at a number of strands that has a sector of dimension at least
two: `X` is braiding universal exactly when some `n₀` has the first property and some space
`Hom(Y, X^{⊗n₀})`, `Y` simple, has an irreducible subrepresentation of dimension at least
two. -/
theorem isBraidingUniversal_iff_exists_at (X : C) :
    IsBraidingUniversal X ↔
      ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → ∀ Y : C, Simple Y →
        ∀ W : Subrepresentation (homRep ℂ Y X n), W.toRepresentation.IsIrreducible →
          JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ Y : C, Simple Y ∧ ∃ W : Subrepresentation (homRep ℂ Y X n₀),
          W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule := by
  constructor
  · rintro ⟨n₀, h1, n, hn, h2⟩
    exact ⟨n, fun m hm => h1 m (le_trans hn hm), h2⟩
  · rintro ⟨n₀, h1, h2⟩
    exact ⟨n₀, h1, n₀, le_rfl, h2⟩

/-- "Of dimension at least two" may be read as "not a line": an irreducible subrepresentation
with the density property has a basis, and is not zero. -/
theorem isBraidingUniversal_iff_ne_one (X : C) :
    IsBraidingUniversal X ↔
      ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → ∀ Y : C, Simple Y →
        ∀ W : Subrepresentation (homRep ℂ Y X n), W.toRepresentation.IsIrreducible →
          JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ n : ℕ, n₀ ≤ n ∧ ∃ Y : C, Simple Y ∧ ∃ W : Subrepresentation (homRep ℂ Y X n),
          W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1 := by
  constructor
  · rintro ⟨n₀, h1, n, hn, Y, hY, W, hW, h2⟩
    exact ⟨n₀, h1, n, hn, Y, hY, W, hW, h2.ne'⟩
  · rintro ⟨n₀, h1, h2⟩
    exact isBraidingUniversal_of_forall_of_exists_ne_one h1 h2

/-- The form of Rowell and Wang, on `End(X^{⊗n})`, on which the braid group `B_n` acts by
composition with its action on `X^{⊗n}`: in a category with kernels, if the identity of every
`X^{⊗n}` is a finite sum of morphisms through simple objects, as when `X^{⊗n}` is a finite
direct sum of simple objects, the notion may be read on the irreducible subrepresentations of
the spaces `End(X^{⊗n})`. -/
theorem isBraidingUniversal_iff_end [Limits.HasKernels C] (X : C)
    (hX : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (Y : ι → C) (f : ∀ j, Y j ⟶ tensorPow X n)
      (g : ∀ j, tensorPow X n ⟶ Y j),
      (∀ j, Simple (Y j)) ∧ ∑ j, g j ≫ f j = 𝟙 (tensorPow X n)) :
    IsBraidingUniversal X ↔
      ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n →
        ∀ W : Subrepresentation (homRep ℂ (tensorPow X n) X n),
          W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ n : ℕ, n₀ ≤ n ∧ ∃ W : Subrepresentation (homRep ℂ (tensorPow X n) X n),
          W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule := by
  constructor
  · rintro ⟨n₀, h1, n, hn, Z, hZ, W, hW, h2⟩
    refine ⟨n₀, fun n hn W hW => ?_, n, hn, ?_⟩
    · obtain ⟨ι, _, Y, f, g, hY, hfg⟩ := hX n
      obtain ⟨j, W', ⟨e⟩⟩ := exists_equiv_subrepresentation_homRep_of_sum_comp_eq_id f g hfg W hW
      exact JonesRep.ClosureContainsSU.of_equiv e.symm
        (h1 n hn (Y j) (hY j) W' (JonesRep.isIrreducible_of_equiv e hW))
    · obtain ⟨ι, _, Y, f, g, hY, hfg⟩ := hX n
      obtain ⟨W', ⟨e⟩⟩ := exists_equiv_subrepresentation_end_of_sum_comp_eq_id hY f g hfg hZ W hW
      exact ⟨W', JonesRep.isIrreducible_of_equiv e hW, JonesRep.finrank_eq_of_equiv e ▸ h2⟩
  · rintro ⟨n₀, h1, n, hn, W, hW, h2⟩
    refine ⟨n₀, fun n hn Z hZ W hW => ?_, n, hn, ?_⟩
    · obtain ⟨ι, _, Y, f, g, hY, hfg⟩ := hX n
      obtain ⟨W', ⟨e⟩⟩ := exists_equiv_subrepresentation_end_of_sum_comp_eq_id hY f g hfg hZ W hW
      exact JonesRep.ClosureContainsSU.of_equiv e.symm
        (h1 n hn W' (JonesRep.isIrreducible_of_equiv e hW))
    · obtain ⟨ι, _, Y, f, g, hY, hfg⟩ := hX n
      obtain ⟨j, W', ⟨e⟩⟩ := exists_equiv_subrepresentation_homRep_of_sum_comp_eq_id f g hfg W hW
      exact ⟨Y j, hY j, W', JonesRep.isIrreducible_of_equiv e hW,
        JonesRep.finrank_eq_of_equiv e ▸ h2⟩

end Forms

section Images

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A braiding universal object has a sector on which the braid group is dense in a group that
is not abelian: for some number `n` of strands and some simple object `Y` the space
`Hom(Y, X^{⊗n})` has an irreducible subrepresentation of dimension at least two whose closed
image contains its special unitary group. -/
theorem exists_closureContainsSU_of_isBraidingUniversal {X : C} (h : IsBraidingUniversal X) :
    ∃ (n : ℕ) (Y : C), Simple Y ∧ ∃ W : Subrepresentation (homRep ℂ Y X n),
      W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule ∧
        JonesRep.ClosureContainsSU W.toRepresentation := by
  obtain ⟨n₀, h1, n, hn, Y, hY, W, hW, h2⟩ := h
  exact ⟨n, Y, hY, W, hW, h2, h1 n hn Y hY W hW⟩

/-- The braid groups of a braiding universal object do not all act through finite groups: for
some number `n` of strands and some simple object `Y` the image of `B_n` on `Hom(Y, X^{⊗n})`
is infinite. -/
theorem infinite_range_of_isBraidingUniversal {X : C} (h : IsBraidingUniversal X) :
    ∃ (n : ℕ) (Y : C), Simple Y ∧ (Set.range (homRep ℂ Y X n)).Infinite := by
  obtain ⟨n, Y, hY, W, -, h2, hc⟩ := exists_closureContainsSU_of_isBraidingUniversal h
  exact ⟨n, Y, hY, fun hfin => JonesRep.not_closureContainsSU_of_finite_range
    (JonesRep.finite_range_toRepresentation W hfin) h2 hc⟩

/-- On a braiding universal object whose spaces have irreducible subrepresentations other than
lines for arbitrarily large numbers of strands, the braid groups have infinite images for
arbitrarily large numbers of strands. -/
theorem infinite_range_of_isBraidingUniversal_of_forall {X : C} (h : IsBraidingUniversal X)
    (h2 : ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∃ Y : C, Simple Y ∧
      ∃ W : Subrepresentation (homRep ℂ Y X n),
        W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ Y : C, Simple Y ∧ (Set.range (homRep ℂ Y X n)).Infinite := by
  obtain ⟨n₀, h1, -⟩ := h
  obtain ⟨n, hn, Y, hY, W, hW, hne⟩ := h2 (max m n₀)
  have hc := h1 n (le_trans (le_max_right _ _) hn) Y hY W hW
  exact ⟨n, le_trans (le_max_left _ _) hn, Y, hY, fun hfin =>
    JonesRep.not_closureContainsSU_of_finite_range
      (JonesRep.finite_range_toRepresentation W hfin)
      (JonesRep.one_lt_finrank_of_closureContainsSU_of_ne_one W hW hc hne) hc⟩

/-- In keeping with the property F conjecture: in a category with property F no object is
braiding universal. -/
theorem not_isBraidingUniversal_of_hasPropertyF (hF : PropertyF.HasPropertyF ℂ C) (X : C) :
    ¬ IsBraidingUniversal X := fun h => by
  obtain ⟨n, Y, hY, hinf⟩ := infinite_range_of_isBraidingUniversal h
  exact hinf (hF.2 X n Y hY)

/-- An object on whose tensor powers the braid groups act through finite groups is not braiding
universal. -/
theorem not_isBraidingUniversal_of_finite {X : C}
    (hF : ∀ n : ℕ, (Set.range (rep X n)).Finite) : ¬ IsBraidingUniversal X := fun h => by
  obtain ⟨n, Y, -, hinf⟩ := infinite_range_of_isBraidingUniversal h
  exact hinf (finite_range_homRep ℂ Y X n (hF n))

/-- If from `n₀` strands on the closed image of the braid group on every nonzero space
`Hom(Y, X^{⊗n})`, `Y` simple, contains the special unitary group of the space, and one of
these spaces has dimension at least two, then `X` is braiding universal. -/
theorem isBraidingUniversal_of_closureContainsSU {X : C} {n₀ : ℕ}
    (h1 : ∀ n : ℕ, n₀ ≤ n → ∀ Y : C, Simple Y →
      Subsingleton (Y ⟶ tensorPow X n) ∨ JonesRep.ClosureContainsSU (homRep ℂ Y X n))
    (h2 : ∃ n : ℕ, n₀ ≤ n ∧ ∃ Y : C, Simple Y ∧ 2 ≤ Module.finrank ℂ (Y ⟶ tensorPow X n)) :
    IsBraidingUniversal X :=
  isBraidingUniversal_of_forall_closureContainsSU h1 h2

/-- From a model to the object: if the representations of the braid groups on the spaces
`Hom(L i, X^{⊗n})`, for objects `L i` that represent the simple objects up to isomorphism, are
equivalent from `N` strands on to representations `ρ n i` whose closed images contain the
special unitary groups, and one of these has dimension at least two, then `X` is braiding
universal. -/
theorem isBraidingUniversal_of_equiv {ι : Type*} {V : ℕ → ι → Type*}
    [∀ n i, AddCommGroup (V n i)] [∀ n i, Module ℂ (V n i)]
    {ρ : ∀ n i, Representation ℂ (Braid.BraidGroup n) (V n i)} (X : C) (L : ι → C)
    (hL : ∀ i, Simple (L i)) (hs : ∀ Y : C, Simple Y → ∃ i, Nonempty (Y ≅ L i)) {N : ℕ}
    (e : ∀ n, N ≤ n → ∀ i, Nonempty ((homRep ℂ (L i) X n).Equiv (ρ n i)))
    (h1 : ∀ n, N ≤ n → ∀ i, JonesRep.ClosureContainsSU (ρ n i))
    (h2 : ∃ n, N ≤ n ∧ ∃ i, 2 ≤ Module.finrank ℂ (V n i)) :
    IsBraidingUniversal X := by
  have hd : ∀ n, N ≤ n → ∀ (i : ι) (W : Subrepresentation (homRep ℂ (L i) X n)),
      W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation :=
    fun n hn i W hW => (e n hn i).elim fun φ => JonesRep.closureContainsSU_subrepresentation
      (JonesRep.ClosureContainsSU.of_equiv φ.symm (h1 n hn i)) W hW
  obtain ⟨n, hn, i, h2⟩ := h2
  obtain ⟨φ⟩ := e n hn i
  obtain ⟨W, hW, hne⟩ := JonesRep.exists_isIrreducible_finrank_ne_one_of_equiv φ.symm
    (JonesRep.exists_isIrreducible_finrank_ne_one_of_closureContainsSU (h1 n hn i) h2)
  exact (isBraidingUniversal_iff_representatives L hL hs X).2 ⟨N, hd, n, hn, i, W, hW,
    JonesRep.one_lt_finrank_of_closureContainsSU_of_ne_one W hW (hd n hn i W hW) hne⟩

end Images

section Symmetric

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [SymmetricCategory C]

/-- In a symmetric category the braid groups act through the symmetric groups, and no object is
braiding universal. -/
theorem not_isBraidingUniversal_of_symmetric (X : C) : ¬ IsBraidingUniversal X :=
  not_isBraidingUniversal_of_finite fun n => finite_range_rep_of_symmetric X n

end Symmetric

section Scalar

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- Abelian anyons are not braiding universal: if the braiding of `X` with itself is a scalar,
the braid groups act by scalars, every irreducible subrepresentation of a space
`Hom(Y, X^{⊗n})` is a line, and the second property fails. -/
theorem not_isBraidingUniversal_of_braiding_eq_smul {X : C} {q : ℂ}
    (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) : ¬ IsBraidingUniversal X := by
  rintro ⟨n₀, -, n, -, Y, -, W, hW, h2⟩
  have h1 := finrank_eq_one_of_isIrreducible_of_braiding_eq_smul h Y n W hW
  omega

/-- A zero object is not braiding universal: none of its spaces has an irreducible
subrepresentation of dimension at least two. -/
theorem not_isBraidingUniversal_of_isZero {X : C} (hX : Limits.IsZero X) :
    ¬ IsBraidingUniversal X :=
  not_isBraidingUniversal_of_braiding_eq_smul (q := 0) (by
    have h0 : 𝟙 (X ⊗ X) = 0 := by
      rw [← id_tensorHom_id, (Limits.IsZero.iff_id_eq_zero X).1 hX,
        MonoidalPreadditive.zero_tensor]
    rw [h0, smul_zero, ← Category.comp_id (β_ X X).hom, h0, Limits.comp_zero])

/-- The vacuum is not braiding universal. -/
theorem not_isBraidingUniversal_tensorUnit : ¬ IsBraidingUniversal (𝟙_ C) :=
  not_isBraidingUniversal_of_braiding_eq_smul (q := 1)
    (by rw [one_smul, braiding_tensorUnit_self])

/-- Only the second property excludes the vacuum. A simple unit object has the first property
from no strands on: on every irreducible subrepresentation of a space `Hom(Y, 𝟙^{⊗n})` the
closed image of the braid group contains the special unitary group. Such subrepresentations
exist for every `n`, in `Hom(𝟙, 𝟙^{⊗n})`, and they are lines. -/
theorem closureContainsSU_tensorUnit_and_exists_isIrreducible [Simple (𝟙_ C)] :
    (∀ (n : ℕ) (Y : C) (W : Subrepresentation (homRep ℂ Y (𝟙_ C) n)),
      W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation ∧
        Module.finrank ℂ W.toSubmodule = 1) ∧
    ∀ n : ℕ, ∃ W : Subrepresentation (homRep ℂ (𝟙_ C) (𝟙_ C) n),
      W.toRepresentation.IsIrreducible := by
  have h : (β_ (𝟙_ C) (𝟙_ C)).hom = (1 : ℂ) • 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [one_smul, braiding_tensorUnit_self]
  exact ⟨fun n Y W hW => ⟨JonesRep.closureContainsSU_subrepresentation_of_forall_eq_smul
      (exists_norm_eq_one_homRep_eq_smul norm_one h Y n) W hW,
      finrank_eq_one_of_isIrreducible_of_braiding_eq_smul h Y n W hW⟩,
    fun n => (exists_isIrreducible_homRep_tensorUnit n).elim fun W hW => ⟨W, hW.1⟩⟩

end Scalar

section Retract

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- An object `X` that has two copies of a simple unit object as a retract, given by morphisms
`ι a : 𝟙 ⟶ X` and `π b : X ⟶ 𝟙` with `ι a ≫ π b = δ_{ab}`, is not braiding universal: the braid
group `B_n` permutes the `n` morphisms `ι 0 ⊗ ⋯ ⊗ ι 1 ⊗ ⋯ ⊗ ι 0` in `Hom(𝟙, X^{⊗n})`, so for
`n ≥ 3` this space has an irreducible subrepresentation of dimension `n - 1` on which the braid
group acts through the symmetric group, and the first property fails for every `n₀`. -/
theorem not_isBraidingUniversal_of_retract_unit [Simple (𝟙_ C)] {X : C}
    (ι : Fin 2 → (𝟙_ C ⟶ X)) (π : Fin 2 → (X ⟶ 𝟙_ C))
    (h : ∀ a b, ι a ≫ π b = if a = b then 𝟙 (𝟙_ C) else 0) :
    ¬ IsBraidingUniversal X := by
  rintro ⟨n₀, hu, -⟩
  obtain ⟨W, hW, -, hW'⟩ := exists_subrepresentation_not_closureContainsSU ι π h
    (id_nonzero (𝟙_ C)) (n := n₀ + 3) (by omega)
  exact hW' (hu (n₀ + 3) (by omega) (𝟙_ C) inferInstance W hW)

/-- In the symmetric monoidal category of complex vector spaces the plane `ℂ²` is not braiding
universal. -/
theorem not_isBraidingUniversal_plane :
    ¬ IsBraidingUniversal (ModuleCat.of ℂ (Fin 2 → ℂ)) := by
  rintro ⟨n₀, hu, -⟩
  obtain ⟨W, hW, -, hW'⟩ := exists_subrepresentation_plane (n := n₀ + 3) (by omega)
  exact hW' (hu (n₀ + 3) (by omega) _ simple_tensorUnit_moduleCat W hW)

/-- The second property alone does not make an object braiding universal: for every `n ≥ 3` the
space `Hom(ℂ, (ℂ²)^{⊗n})` of the plane has an irreducible subrepresentation of dimension at
least two, on which the closed image of the braid group, a finite group, does not contain the
special unitary group. -/
theorem exists_two_le_finrank_plane (n : ℕ) (hn : 3 ≤ n) :
    ∃ W : Subrepresentation
        (homRep ℂ (𝟙_ (ModuleCat.{0} ℂ)) (ModuleCat.of ℂ (Fin 2 → ℂ)) n),
      W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule ∧
        ¬ JonesRep.ClosureContainsSU W.toRepresentation :=
  exists_subrepresentation_plane hn

/-- The plane on `End`: in the category of complex vector spaces the plane `ℂ²` is braiding
universal exactly when some `n₀` has the two properties on the spaces `End((ℂ²)^{⊗n})`: from
`n₀` on the closed image of the braid group `B_n` contains the special unitary group of every
irreducible subrepresentation of `End((ℂ²)^{⊗n})`, and one of these, for some `n ≥ n₀`, has
dimension at least two. Neither holds. -/
theorem not_isBraidingUniversal_plane_end :
    (IsBraidingUniversal (ModuleCat.of ℂ (Fin 2 → ℂ)) ↔
      ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → ∀ W : Subrepresentation
          (homRep ℂ (tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n) (ModuleCat.of ℂ (Fin 2 → ℂ)) n),
        W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ n : ℕ, n₀ ≤ n ∧ ∃ W : Subrepresentation
          (homRep ℂ (tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n) (ModuleCat.of ℂ (Fin 2 → ℂ)) n),
        W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule) ∧
    ¬ ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → ∀ W : Subrepresentation
          (homRep ℂ (tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n) (ModuleCat.of ℂ (Fin 2 → ℂ)) n),
        W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation) ∧
        ∃ n : ℕ, n₀ ≤ n ∧ ∃ W : Subrepresentation
          (homRep ℂ (tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n) (ModuleCat.of ℂ (Fin 2 → ℂ)) n),
        W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule := by
  have hX : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (Y : ι → ModuleCat.{0} ℂ)
      (f : ∀ j, Y j ⟶ tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n)
      (g : ∀ j, tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n ⟶ Y j),
      (∀ j, Simple (Y j)) ∧ ∑ j, g j ≫ f j = 𝟙 (tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n) :=
    fun n => by
      obtain ⟨β, hβ, f, g, hfg⟩ := exists_sum_comp_eq_id_tensorPow_plane n
      exact ⟨β, hβ, fun _ => 𝟙_ (ModuleCat.{0} ℂ), f, g, fun _ => simple_tensorUnit_moduleCat,
        hfg⟩
  have hiff := isBraidingUniversal_iff_end (ModuleCat.of ℂ (Fin 2 → ℂ)) hX
  exact ⟨hiff, fun hA => not_isBraidingUniversal_plane (hiff.2 hA)⟩

end Retract

section Lines

open GradedLines

universe w

variable {A : Type w} [AddCommMonoid A] {χ : A →+ A →+ Additive ℂˣ}

/-- Abelian anyons: a graded line is not braiding universal, whatever its braiding. -/
theorem not_isBraidingUniversal_lines (X : Lines χ) : ¬ IsBraidingUniversal X :=
  not_isBraidingUniversal_of_braiding_eq_smul (Lines.braiding_self_hom X)

/-- A concrete abelian anyon: among the lines graded by the integers with the bicharacter
`i^{ab}`, the line of degree `1` braids with itself by `i`, as a semion does, and is not
braiding universal. -/
theorem not_isBraidingUniversal_semion :
    ¬ IsBraidingUniversal (Lines.of (intBichar (Units.mk0 Complex.I Complex.I_ne_zero)) 1) :=
  not_isBraidingUniversal_lines _

/-- Only the second property excludes a graded line `X` whose braiding with itself has modulus
one, such as the semion. It has the first property from no strands on: on every irreducible
subrepresentation of a space `Hom(Y, X^{⊗n})` the closed image of the braid group contains the
special unitary group. Such subrepresentations exist for every `n`, and they are lines. -/
theorem closureContainsSU_lines_and_exists_isIrreducible (X : Lines χ)
    (hq : ‖(braidUnit χ X.deg X.deg : ℂ)‖ = 1) :
    (∀ (n : ℕ) (Y : Lines χ) (W : Subrepresentation (homRep ℂ Y X n)),
      W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation ∧
        Module.finrank ℂ W.toSubmodule = 1) ∧
    ∀ n : ℕ, ∃ Y : Lines χ, Simple Y ∧ ∃ W : Subrepresentation (homRep ℂ Y X n),
      W.toRepresentation.IsIrreducible :=
  ⟨fun n Y W hW => ⟨JonesRep.closureContainsSU_subrepresentation_of_forall_eq_smul
      (exists_norm_eq_one_homRep_eq_smul hq (Lines.braiding_self_hom X) Y n) W hW,
      finrank_eq_one_of_isIrreducible_of_braiding_eq_smul (Lines.braiding_self_hom X) Y n W hW⟩,
    fun n => (Lines.exists_isIrreducible_homRep X n).elim fun Y h =>
      ⟨Y, h.1, h.2.elim fun W hW => ⟨W, hW.1⟩⟩⟩

/-- The semion has the first property from no strands on, and irreducible subrepresentations,
all of them lines, for every number of strands. -/
theorem closureContainsSU_semion_and_exists_isIrreducible :
    (∀ (n : ℕ) (Y : Lines (intBichar (Units.mk0 Complex.I Complex.I_ne_zero)))
      (W : Subrepresentation (homRep ℂ Y
        (Lines.of (intBichar (Units.mk0 Complex.I Complex.I_ne_zero)) 1) n)),
      W.toRepresentation.IsIrreducible → JonesRep.ClosureContainsSU W.toRepresentation ∧
        Module.finrank ℂ W.toSubmodule = 1) ∧
    ∀ n : ℕ, ∃ Y : Lines (intBichar (Units.mk0 Complex.I Complex.I_ne_zero)), Simple Y ∧
      ∃ W : Subrepresentation (homRep ℂ Y
        (Lines.of (intBichar (Units.mk0 Complex.I Complex.I_ne_zero)) 1) n),
      W.toRepresentation.IsIrreducible :=
  closureContainsSU_lines_and_exists_isIrreducible _ (by
    change ‖((Units.mk0 Complex.I Complex.I_ne_zero ^ ((1 : ℤ) * 1) : ℂˣ) : ℂ)‖ = 1
    simp)

end Lines

section SpinHalf

open QuantumSl2

/-- A real example: the anyon of spin `1/2` of quantum `SU(2)` at a root of unity. For `r ≥ 5`
other than `6` and every parameter `s` with `s⁴ = e^{2πi/r}`, the object of spin `1/2` of the
Verlinde category of quantum `sl₂` at `s` is braiding universal. -/
theorem isBraidingUniversal_spinHalf {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) :
    IsBraidingUniversal (VerlindeCat.spinHalf s) :=
  VerlindeCat.isBraidingUniversal_fundamental_of_pow_four s h5 h6 hs

/-- An anyon of the list of Rowell, Stong and Wang: the simple object of spin `1/2` of
`(A₁, 3)`, quantum `SU(2)` at level `3`, that is `r = 5`, is braiding universal, for each of
the four parameters `s` with `s⁴ = e^{2πi/5}`. -/
theorem isBraidingUniversal_spinHalf_level_three (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))) :
    IsBraidingUniversal (VerlindeCat.spinHalf s) :=
  isBraidingUniversal_spinHalf (r := 5) le_rfl (by norm_num) s hs

/-- One universal anyon, with nothing left to choose: at `r = 5` and `s = A⁻¹`, for the number
`A = i e^{-πi/10}` of the path model of the Jones representations, the object of spin `1/2` is
braiding universal. -/
theorem isBraidingUniversal_spinHalf_five :
    IsBraidingUniversal (VerlindeCat.spinHalf
      (Units.mk0 (JonesRep.kauffmanA 5)⁻¹ (inv_ne_zero (JonesRep.kauffmanA_ne_zero 5)))) :=
  isBraidingUniversal_spinHalf_level_three _ (JonesRep.kauffmanA_inv_pow_four 5)

/-- Such parameters exist: for every `r ≥ 5` other than `6` there is an `s` with
`s⁴ = e^{2πi/r}`, the inverse of the number `A = i e^{-πi/(2r)}` of the path model of the Jones
representations, and at it the object of spin `1/2` of the Verlinde category of quantum `sl₂`
is braiding universal. -/
theorem exists_isBraidingUniversal_spinHalf {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) :
    ∃ s : ℂˣ, (s : ℂ) = (JonesRep.kauffmanA r)⁻¹ ∧
      (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r) ∧
      IsBraidingUniversal (VerlindeCat.spinHalf s) :=
  ⟨Units.mk0 (JonesRep.kauffmanA r)⁻¹ (inv_ne_zero (JonesRep.kauffmanA_ne_zero r)), rfl,
    JonesRep.kauffmanA_inv_pow_four r,
    isBraidingUniversal_spinHalf h5 h6 _ (JonesRep.kauffmanA_inv_pow_four r)⟩

/-- The braid groups of the example are infinite for arbitrarily large numbers of strands: for
`r ≥ 5` other than `6` and `s⁴ = e^{2πi/r}`, for every `m` there are `n ≥ m` and a simple
object `Y` such that the image of `B_n` on `Hom(Y, V^{⊗n})` is infinite, `V` the object of
spin `1/2`. -/
theorem infinite_range_spinHalf {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ Y : VerlindeCat s, Simple Y ∧
      (Set.range (homRep ℂ Y (VerlindeCat.spinHalf s) n)).Infinite :=
  infinite_range_of_isBraidingUniversal_of_forall (isBraidingUniversal_spinHalf h5 h6 s hs)
    (fun m => (VerlindeCat.exists_isIrreducible_finrank_ne_one_fundamental_of_pow_four s h5 h6
      hs m).elim fun n h => ⟨m + n, Nat.le_add_right m n, h⟩) m

/-- Real anyons that fail it, though not abelian: at `r = 4`, the Ising case, and at `r = 6`,
with `s = A⁻¹` and `A = i e^{-πi/(2r)}`, the spaces `Hom(Y, V^{⊗n})` of the object `V` of spin
`1/2` have irreducible subrepresentations other than lines for arbitrarily large `n`, and `V`
is not braiding universal: the Verlinde category has property F. -/
theorem not_isBraidingUniversal_spinHalf_of_mem {r : ℕ} (hr : r = 4 ∨ r = 6) (s : ℂˣ)
    (hs : (s : ℂ) = (JonesRep.kauffmanA r)⁻¹) :
    (∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∃ Y : VerlindeCat s, Simple Y ∧
        ∃ W : Subrepresentation (homRep ℂ Y (VerlindeCat.spinHalf s) n),
          W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1) ∧
      ¬ IsBraidingUniversal (VerlindeCat.spinHalf s) := by
  have hs' : IsPrimitiveRoot ((s : ℂ) ^ 4) r :=
    hs ▸ JonesRep.isPrimitiveRoot_kauffmanA_inv_pow_four (by omega)
  have hF : PropertyF.HasPropertyF ℂ (VerlindeCat s) :=
    ((VerlindeCat.tfae_propertyF (by omega) hs').out 1 2).2 (by
      rcases hr with rfl | rfl <;> simp)
  exact ⟨VerlindeCat.exists_isIrreducible_finrank_ne_one_fundamental s (by omega) hs,
    not_isBraidingUniversal_of_hasPropertyF hF _⟩

/-- The threshold of the density theorem is sharp: for `r ≥ 2` and `s⁴ = e^{2πi/r}`, the object
of spin `1/2` of the Verlinde category of quantum `sl₂` is braiding universal exactly when `r`
is none of `2, 3, 4, 6`. -/
theorem isBraidingUniversal_spinHalf_iff {r : ℕ} (hr : 2 ≤ r) (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) :
    IsBraidingUniversal (VerlindeCat.spinHalf s) ↔ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 6 := by
  have hs' : IsPrimitiveRoot ((s : ℂ) ^ 4) r := hs ▸ Complex.isPrimitiveRoot_exp r (by omega)
  constructor
  · intro h
    by_contra hcon
    exact not_isBraidingUniversal_of_hasPropertyF
      (((VerlindeCat.tfae_propertyF hr hs').out 1 2).2 (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega)) _ h
  · rintro ⟨h2, h3, h4, h6⟩
    exact isBraidingUniversal_spinHalf (by omega) h6 s hs

/-- The criterion of the property F conjecture holds in this family: for `r ≥ 2` and
`s⁴ = e^{2πi/r}`, the object of spin `1/2` is braiding universal exactly when the square of
its Frobenius–Perron dimension, the number `4 cos²(π/r)`, is not an integer. -/
theorem isBraidingUniversal_spinHalf_iff_FPdim_sq {r : ℕ} (hr : 2 ≤ r) (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) :
    IsBraidingUniversal (VerlindeCat.spinHalf s) ↔
      ∀ z : ℤ, TensorCat.FPdim (VerlindeCat.spinHalf s) ^ 2 ≠ z :=
  (isBraidingUniversal_spinHalf_iff hr s hs).trans
    (VerlindeCat.FPdim_fundamental_sq_ne_intCast_iff s hr
      (hs ▸ Complex.isPrimitiveRoot_exp r (by omega))).symm

end SpinHalf

end BraidRep.UniversalAnyonsSanity

/-
Tests of homology orientations.
-/
import Canon.AlgebraicTopology.HomologyOrientationB
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Checks.HomologyOrientation
import Canon.Lemmas.HomologyOrientation.Positive
import Canon.Lemmas.SingularHomology.CellAttachment

/-!
# Tests of homology orientations

A graded basis of the real homology of a pair with finitely many non-zero degrees determines
exactly one homology orientation, and every homology orientation is this one or its opposite.
Negating one vector of the basis, or exchanging two vectors of one degree, gives the opposite
orientation; exchanging two vectors in each of two degrees gives the same one.  Two graded bases
determine the same orientation exactly when the determinant of one with respect to the other is
positive.  The orientation of an alternating form of top degree is the one determined by a
graded basis exactly when the form is positive on the vectors of the basis.  The homology
orientations of a pair are the orientations of its total homology given by ordered bases.

For a space `X`, that is for the pair `(X, ∅)`, the same holds for graded bases of the singular
homology of `X`; the identification of the two homologies sends the class of a cycle to the
class of the same cycle.  On the circle the class of a point and the fundamental class determine
a homology orientation, and the signed classes determine it or its opposite according to the
product of the signs.  The homology orientation of the exterior of a link, given by the classes of a
point, of the meridians and of all boundary tori but one, does not depend on the numbering of the
components and changes sign when one component is reversed.  The standard simplex modulo its
boundary has two homology orientations: the one determined by the class of the simplex, and the one
determined by the opposite class.

The general statements are proved in the lemma file `Canon.Lemmas.HomologyOrientation.Positive`
and are restated here; the identification, the circle, the link exterior and the simplex are
treated here.
-/

namespace AlgebraicTopology.HomologyOrientation

universe u

open CategoryTheory DirectSum

namespace Sanity

section Basis

/-- A vector of the basis of a direct sum formed by bases of the summands is a basis vector of
one summand, placed in that summand. -/
theorem dfinsuppBasis_apply {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℝ (M i)] {η : ι → Type*} (b : ∀ i, Module.Basis (η i) ℝ (M i)) (i : ι)
    (j : η i) : DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) :=
  AlgebraicTopology.HomologyOrientation.dfinsuppBasis_apply b i j

/-- Exchanging two vectors of a basis reverses its orientation. -/
theorem orientation_reindex_swap {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℝ M] (b : Module.Basis ι ℝ M) {a a' : ι} (haa' : a ≠ a') :
    (b.reindex (Equiv.swap a a')).orientation = -b.orientation :=
  AlgebraicTopology.HomologyOrientation.orientation_reindex_swap b haa'

/-- Carrying a basis along a linear equivalence commutes with rescaling its vectors by units. -/
theorem map_unitsSMul {ι M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] (b : Module.Basis ι ℝ M) (w : ι → ℝˣ) (e : M ≃ₗ[ℝ] M') :
    (b.unitsSMul w).map e = (b.map e).unitsSMul w :=
  AlgebraicTopology.HomologyOrientation.map_unitsSMul b w e

/-- Carrying a basis along a linear equivalence commutes with reindexing it. -/
theorem map_reindex {ι ι' M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] (b : Module.Basis ι ℝ M) (σ : ι ≃ ι') (e : M ≃ₗ[ℝ] M') :
    (b.reindex σ).map e = (b.map e).reindex σ :=
  AlgebraicTopology.HomologyOrientation.map_reindex b σ e

/-- The basis of a direct sum formed by bases of the summands, each carried along a linear
equivalence, is that basis carried along the direct sum of the equivalences. -/
theorem dfinsuppBasis_map {ι : Type*} [DecidableEq ι] {M M' : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, AddCommGroup (M' i)]
    [∀ i, Module ℝ (M' i)] {η : ι → Type*} (b : ∀ i, Module.Basis (η i) ℝ (M i))
    (e : ∀ i, M i ≃ₗ[ℝ] M' i) :
    DFinsupp.basis (fun i => (b i).map (e i)) =
      (DFinsupp.basis b).map (DFinsupp.mapRange.linearEquiv e) :=
  AlgebraicTopology.HomologyOrientation.dfinsuppBasis_map b e

end Basis

section Pair

variable {X : Type u} [TopologicalSpace X] {Y : Set X} {k : ℕ → ℕ}
  {h : ∀ i, Module.Basis (Fin (k i)) ℝ
    (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
  {ω ω' : HomologyOrientation X Y}

/-- A homology orientation is determined by a graded basis only when finitely many homology
groups are non-zero. -/
theorem IsPairPositive.finite (hω : ω.IsPairPositive h) : {i | k i ≠ 0}.Finite :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.finite hω

/-- A graded basis determines at most one homology orientation. -/
theorem IsPairPositive.unique (hω : ω.IsPairPositive h) (hω' : ω'.IsPairPositive h) : ω = ω' :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.unique hω hω'

/-- A graded basis of the real homology with finitely many non-zero degrees determines a
homology orientation. -/
theorem exists_isPairPositive
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
    (hk : {i | k i ≠ 0}.Finite) : ∃ ω : HomologyOrientation X Y, ω.IsPairPositive h :=
  AlgebraicTopology.HomologyOrientation.exists_isPairPositive h hk

/-- The opposite of the homology orientation determined by a graded basis is not determined by
that basis. -/
theorem IsPairPositive.not_neg (hω : ω.IsPairPositive h) : ¬ (-ω).IsPairPositive h :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.not_neg hω

/-- Every homology orientation, or its opposite, is determined by a given graded basis with
finitely many non-zero degrees: there are exactly two homology orientations. -/
theorem isPairPositive_or_isPairPositive_neg
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
    (hk : {i | k i ≠ 0}.Finite) (ω : HomologyOrientation X Y) :
    ω.IsPairPositive h ∨ (-ω).IsPairPositive h :=
  AlgebraicTopology.HomologyOrientation.isPairPositive_or_isPairPositive_neg h hk ω

/-- A pair whose real homology has a graded basis with finitely many non-zero degrees has
exactly two homology orientations, opposite to each other. -/
theorem IsPairPositive.eq_or_eq_neg (hω : ω.IsPairPositive h) (ω' : HomologyOrientation X Y) :
    ω' = ω ∨ ω' = -ω :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.eq_or_eq_neg hω ω'

/-- A pair whose real homology has a graded basis with finitely many non-zero degrees has
two homology orientations: the type of its homology orientations has two elements. -/
theorem IsPairPositive.card_eq_two (hω : ω.IsPairPositive h) :
    Nat.card (HomologyOrientation X Y) = 2 :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.card_eq_two hω

/-- If the bases of the total homology formed by two graded bases have opposite orientations,
the graded bases determine opposite homology orientations. -/
theorem IsPairPositive.neg_of_orientation_eq_neg
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h)
    (key : ∀ [Fintype (Σ i : ℕ, Fin (k i))],
      (DFinsupp.basis h').orientation = -(DFinsupp.basis h).orientation) :
    (-ω).IsPairPositive h' :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.neg_of_orientation_eq_neg hω key

/-- Negating one vector of a graded basis reverses the homology orientation that it
determines. -/
theorem IsPairPositive.neg_update_unitsSMul (hω : ω.IsPairPositive h) (i : ℕ) (j : Fin (k i)) :
    (-ω).IsPairPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.neg_update_unitsSMul hω i j

/-- Exchanging two vectors of one degree of a graded basis reverses the homology orientation
that it determines. -/
theorem IsPairPositive.neg_update_reindex_swap (hω : ω.IsPairPositive h) (i : ℕ) {j j' : Fin (k i)}
    (hjj' : j ≠ j') :
    (-ω).IsPairPositive (Function.update h i ((h i).reindex (Equiv.swap j j'))) :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.neg_update_reindex_swap hω i hjj'

/-- Exchanging two vectors in each of two different degrees of a graded basis does not change
the homology orientation that it determines. -/
theorem IsPairPositive.update_reindex_swap_swap (hω : ω.IsPairPositive h) {i i' : ℕ} (hii' : i ≠ i')
    {j₁ j₂ : Fin (k i)} (hj : j₁ ≠ j₂) {l₁ l₂ : Fin (k i')} (hl : l₁ ≠ l₂) :
    ω.IsPairPositive (Function.update (Function.update h i ((h i).reindex (Equiv.swap j₁ j₂))) i'
      ((h i').reindex (Equiv.swap l₁ l₂))) :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.update_reindex_swap_swap hω hii' hj hl

/-- The homology orientation of a top-degree alternating form is determined by a graded basis
exactly when the form is positive on the vectors of the basis. -/
theorem isPairPositive_rayOfNeZero_iff (hk : {i | k i ≠ 0}.Finite)
    (hk' : ∀ i, k i = Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
    (f : (⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)
      [⋀^(Σ i : ℕ, Fin (Module.finrank ℝ
        (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    IsPairPositive (X := X) (Y := Y) (rayOfNeZero ℝ f hf) h ↔
      0 < f fun x => DirectSum.of
        (fun i : ℕ => relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) x.1
        (h x.1 (Fin.cast (hk' x.1).symm x.2)) :=
  AlgebraicTopology.HomologyOrientation.isPairPositive_rayOfNeZero_iff hk hk' f hf

/-- A graded basis with the same vectors determines the same homology orientation. -/
theorem IsPairPositive.of_apply_eq
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h) (heq : ∀ i j, h' i j = h i j) : ω.IsPairPositive h' :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.of_apply_eq hω heq

/-- A graded basis that differs from a given one by the sign of one vector determines the
opposite homology orientation. -/
theorem IsPairPositive.neg_of_apply_eq_neg
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h) (i₀ : ℕ) (j₀ : Fin (k i₀)) (hdiag : h' i₀ j₀ = -h i₀ j₀)
    (hoff : ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨i₀, j₀⟩ → h' x.1 x.2 = h x.1 x.2) :
    (-ω).IsPairPositive h' :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.neg_of_apply_eq_neg hω i₀ j₀ hdiag hoff

/-- A graded basis with one vector negated does not determine the same homology
orientation. -/
theorem IsPairPositive.not_update_unitsSMul (hω : ω.IsPairPositive h) (i : ℕ) (j : Fin (k i)) :
    ¬ ω.IsPairPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.not_update_unitsSMul hω i j

/-- Two graded bases determine the same homology orientation exactly when the basis of the total
homology formed by the second has positive determinant with respect to the basis formed by the
first. -/
theorem IsPairPositive.iff_det_pos
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)}
    (hω : ω.IsPairPositive h) [Fintype (Σ i : ℕ, Fin (k i))] :
    ω.IsPairPositive h' ↔ 0 < (DFinsupp.basis h).det (DFinsupp.basis h') :=
  AlgebraicTopology.HomologyOrientation.IsPairPositive.iff_det_pos hω

/-- The homology orientations of a pair with finite total real homology are the orientations of
that vector space in the usual sense, for arguments in a fixed order: the order `p` of the places
lists lower degrees first, opposites go to opposites, and a graded basis `h` determines `ω` exactly
when the ordered basis of its vectors has the orientation that corresponds to `ω`. -/
theorem exists_equiv_orientation [Fintype (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))] :
    ∃ (N : ℕ) (p : Fin N ≃ Σ i : ℕ, Fin (Module.finrank ℝ
        (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))
      (e : HomologyOrientation X Y ≃ Orientation ℝ
        (⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) (Fin N)),
      (∀ a b, a < b ↔ (p a).1 < (p b).1 ∨ (p a).1 = (p b).1 ∧ ((p a).2 : ℕ) < (p b).2) ∧
      (∀ ω, e (-ω) = -e ω) ∧
      ∀ (ω : HomologyOrientation X Y)
        (h : ∀ i, Module.Basis (Fin (Module.finrank ℝ
          (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))) ℝ
          (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
        (b : Module.Basis (Fin N) ℝ
          (⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)),
        (∀ a, b a = DirectSum.lof ℝ ℕ _ (p a).1 (h (p a).1 (p a).2)) →
          (ω.IsPairPositive h ↔ e ω = b.orientation) :=
  Checks.HomologyOrientation.exists_equiv

end Pair

section Absolute

variable {X : Type u} [TopologicalSpace X] {k : ℕ → ℕ}
  {h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
  {ω ω' : HomologyOrientation X}

/-- A graded basis of the real homology of a space determines a homology orientation of the
space exactly when the corresponding graded basis of the homology of the pair `(X, ∅)`
determines it. -/
theorem isPositive_iff_isPairPositive :
    ω.IsPositive h ↔ ω.IsPairPositive fun i => (h i).map (absoluteEquiv X i) :=
  AlgebraicTopology.HomologyOrientation.isPositive_iff_isPairPositive

/-- Replacing the basis of one degree and passing to the homology of the pair `(X, ∅)` are
done in either order. -/
theorem map_update
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (i₀ : ℕ) (b : Module.Basis (Fin (k i₀)) ℝ
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) i₀).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))) :
    (fun i => (Function.update h i₀ b i).map (absoluteEquiv X i)) =
      Function.update (fun i => (h i).map (absoluteEquiv X i)) i₀
        (b.map (absoluteEquiv X i₀)) :=
  AlgebraicTopology.HomologyOrientation.map_update h i₀ b

/-- A homology orientation of a space is determined by a graded basis only when finitely many
homology groups are non-zero. -/
theorem IsPositive.finite (hω : ω.IsPositive h) : {i | k i ≠ 0}.Finite :=
  AlgebraicTopology.HomologyOrientation.IsPositive.finite hω

/-- A graded basis of the homology of a space determines at most one homology orientation. -/
theorem IsPositive.unique (hω : ω.IsPositive h) (hω' : ω'.IsPositive h) : ω = ω' :=
  AlgebraicTopology.HomologyOrientation.IsPositive.unique hω hω'

/-- A graded basis of the real homology of a space with finitely many non-zero degrees
determines a homology orientation of the space. -/
theorem exists_isPositive
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (hk : {i | k i ≠ 0}.Finite) : ∃ ω : HomologyOrientation X, ω.IsPositive h :=
  AlgebraicTopology.HomologyOrientation.exists_isPositive h hk

/-- The opposite of the homology orientation of a space determined by a graded basis is not
determined by that basis. -/
theorem IsPositive.not_neg (hω : ω.IsPositive h) : ¬ (-ω).IsPositive h :=
  AlgebraicTopology.HomologyOrientation.IsPositive.not_neg hω

/-- Every homology orientation of a space, or its opposite, is determined by a given graded
basis with finitely many non-zero degrees. -/
theorem isPositive_or_isPositive_neg
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (hk : {i | k i ≠ 0}.Finite) (ω : HomologyOrientation X) :
    ω.IsPositive h ∨ (-ω).IsPositive h :=
  AlgebraicTopology.HomologyOrientation.isPositive_or_isPositive_neg h hk ω

/-- A space whose real homology has a graded basis with finitely many non-zero degrees has
exactly two homology orientations, opposite to each other. -/
theorem IsPositive.eq_or_eq_neg (hω : ω.IsPositive h) (ω' : HomologyOrientation X) :
    ω' = ω ∨ ω' = -ω :=
  AlgebraicTopology.HomologyOrientation.IsPositive.eq_or_eq_neg hω ω'

/-- A space whose real homology has a graded basis with finitely many non-zero degrees has
two homology orientations: the type of its homology orientations has two elements. -/
theorem IsPositive.card_eq_two (hω : ω.IsPositive h) : Nat.card (HomologyOrientation X) = 2 :=
  AlgebraicTopology.HomologyOrientation.IsPositive.card_eq_two hω

/-- Negating one vector of a graded basis of the homology of a space reverses the homology
orientation that it determines. -/
theorem IsPositive.neg_update_unitsSMul (hω : ω.IsPositive h) (i : ℕ) (j : Fin (k i)) :
    (-ω).IsPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) :=
  AlgebraicTopology.HomologyOrientation.IsPositive.neg_update_unitsSMul hω i j

/-- Exchanging two vectors of one degree of a graded basis of the homology of a space reverses
the homology orientation that it determines. -/
theorem IsPositive.neg_update_reindex_swap (hω : ω.IsPositive h) (i : ℕ) {j j' : Fin (k i)}
    (hjj' : j ≠ j') :
    (-ω).IsPositive (Function.update h i ((h i).reindex (Equiv.swap j j'))) :=
  AlgebraicTopology.HomologyOrientation.IsPositive.neg_update_reindex_swap hω i hjj'

/-- Exchanging two vectors in each of two different degrees of a graded basis of the homology of
a space does not change the homology orientation that it determines. -/
theorem IsPositive.update_reindex_swap_swap (hω : ω.IsPositive h) {i i' : ℕ} (hii' : i ≠ i')
    {j₁ j₂ : Fin (k i)} (hj : j₁ ≠ j₂) {l₁ l₂ : Fin (k i')} (hl : l₁ ≠ l₂) :
    ω.IsPositive (Function.update (Function.update h i ((h i).reindex (Equiv.swap j₁ j₂))) i'
      ((h i').reindex (Equiv.swap l₁ l₂))) :=
  AlgebraicTopology.HomologyOrientation.IsPositive.update_reindex_swap_swap hω hii' hj hl

/-- Two graded bases of the homology of a space determine the same homology orientation exactly
when the basis of the total homology formed by the second has positive determinant with respect
to the basis formed by the first. -/
theorem IsPositive.iff_det_pos
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    (hω : ω.IsPositive h) [Fintype (Σ i : ℕ, Fin (k i))] :
    ω.IsPositive h' ↔ 0 < (DFinsupp.basis h).det (DFinsupp.basis h') :=
  AlgebraicTopology.HomologyOrientation.IsPositive.iff_det_pos hω

/-- A graded basis of the homology of a space with the same vectors determines the same
homology orientation. -/
theorem IsPositive.of_apply_eq
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    (hω : ω.IsPositive h) (heq : ∀ i j, h' i j = h i j) : ω.IsPositive h' :=
  AlgebraicTopology.HomologyOrientation.IsPositive.of_apply_eq hω heq

/-- A graded basis of the homology of a space that differs from a given one by the sign of one
vector determines the opposite homology orientation. -/
theorem IsPositive.neg_of_apply_eq_neg
    {h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    (hω : ω.IsPositive h) (i₀ : ℕ) (j₀ : Fin (k i₀)) (hdiag : h' i₀ j₀ = -h i₀ j₀)
    (hoff : ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨i₀, j₀⟩ → h' x.1 x.2 = h x.1 x.2) :
    (-ω).IsPositive h' :=
  AlgebraicTopology.HomologyOrientation.IsPositive.neg_of_apply_eq_neg hω i₀ j₀ hdiag hoff

/-- A graded basis of the homology of a space with one vector negated does not determine the
same homology orientation. -/
theorem IsPositive.not_update_unitsSMul (hω : ω.IsPositive h) (i : ℕ) (j : Fin (k i)) :
    ¬ ω.IsPositive (Function.update h i ((h i).unitsSMul (Function.update 1 j (-1)))) :=
  AlgebraicTopology.HomologyOrientation.IsPositive.not_update_unitsSMul hω i j

end Absolute

end Sanity

section Identification

variable {X : Type u} [TopologicalSpace X]

/-- The isomorphism of the homology of a space `X` with the homology of the pair `(X, ∅)` sends
the class of a cycle to the class of the same cycle, read as a chain of the subset `Set.univ`
modulo the chains of the empty subset. -/
theorem absoluteEquiv_cycleClass (i : ℕ) (x : (singularChainComplexB ℝ X).X i)
    (hx : IsCycle ℝ (singularChainComplexB ℝ X) i x) :
    absoluteEquiv X i (cycleClass ℝ (singularChainComplexB ℝ X) i x) =
      cycleClass ℝ (relativeChainComplex ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅)) i
        (((toRelativeChainComplex ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅)).f i).hom
          (((singularChainMap ℝ
            (ContinuousMap.mk (Homeomorph.Set.univ X).symm
              (Homeomorph.Set.univ X).symm.continuous)).f i).hom x)) := by
  have h1 : absoluteEquiv X i (cycleClass ℝ (singularChainComplexB ℝ X) i x) =
      (relativeHomology.fromAbsolute ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℝ
          (ContinuousMap.mk (Homeomorph.Set.univ X).symm
            (Homeomorph.Set.univ X).symm.continuous)) i).hom
          (cycleClass ℝ (singularChainComplexB ℝ X) i x)) := rfl
  rw [h1, homologyMap_cycleClass ℝ _ i x hx,
    relativeHomology.fromAbsolute_cycleClass ℝ _ _ _ i _ (isCycle_map ℝ _ i x hx)]

/-- The isomorphism of the homology of a space `X` with the homology of the pair `(X, ∅)` sends
the class of a point to the class of the constant singular simplex at that point. -/
theorem absoluteEquiv_pointClass (x : X) :
    absoluteEquiv X 0 (pointClass ℝ x) =
      relativeHomology.ofSimplex ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) 0
        (ContinuousMap.const _ x) := by
  unfold pointClass
  rw [absoluteEquiv_cycleClass 0 _ (isCycle_zero ℝ _), singularChainComplexB.map_ofSimplex]
  exact (relativeHomology.ofSimplex_of_mem ℝ _ _ _ 0 (ContinuousMap.const _ x)
    (fun _ => Set.mem_univ _)).symm

end Identification

section Circle

/-- A graded basis of the real homology of the circle has one vector in the degrees `0` and
`1` and no vector in the higher degrees. -/
theorem card_basis_circle {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))) :
    k 0 = 1 ∧ k 1 = 1 ∧ ∀ n, k (n + 2) = 0 := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · have h1 := (Module.finrank_eq_card_basis (h 0)).symm.trans (Module.finrank_eq_card_basis
      (pointClassBasisOfPathConnected ℝ (Fin 1) (0 : UnitAddCircle)))
    simpa using h1
  · have h1 := (Module.finrank_eq_card_basis (h 1)).symm.trans (Module.finrank_eq_card_basis
      ((Module.Basis.singleton (Fin 1) ℝ).map (UnitAddCircle.homologyOneEquivOfRing ℝ).symm))
    simpa using h1
  · have := UnitAddCircle.subsingleton_homology_add_two ℝ n
    have h1 := (Module.finrank_eq_card_basis (h (n + 2))).symm.trans
      (Module.finrank_zero_of_subsingleton (R := ℝ)
        (M := (singularChainComplexB ℝ UnitAddCircle).homology (n + 2)))
    simpa using h1

/-- The circle has a homology orientation determined by the class of a point and the
fundamental class. -/
theorem exists_isPositive_circle :
    ∃ (ω : HomologyOrientation UnitAddCircle) (k : ℕ → ℕ)
      (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))),
      (∀ j, h 0 j = pointClass ℝ (0 : UnitAddCircle)) ∧
      (∀ j, h 1 j = UnitAddCircle.fundamentalClass ℝ) ∧ ω.IsPositive h := by
  have hex : ∃ (k : ℕ → ℕ)
      (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))),
      (∀ j, h 0 j = pointClass ℝ (0 : UnitAddCircle)) ∧
      (∀ j, h 1 j = UnitAddCircle.fundamentalClass ℝ) := by
    refine ⟨fun n => match n with
      | 0 => 1
      | 1 => 1
      | _ + 2 => 0, fun n => match n with
      | 0 => pointClassBasisOfPathConnected ℝ (Fin 1) (0 : UnitAddCircle)
      | 1 => (Module.Basis.singleton (Fin 1) ℝ).map (UnitAddCircle.homologyOneEquivOfRing ℝ).symm
      | m + 2 =>
        have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℝ) (m + 2)).obj
            (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)) :=
          UnitAddCircle.subsingleton_homology_add_two ℝ m
        Module.Basis.empty _, fun j => ?_, fun j => ?_⟩
    · exact pointClassBasisOfPathConnected_apply ℝ (Fin 1) 0 j
    · show ((Module.Basis.singleton (Fin 1) ℝ).map
        (UnitAddCircle.homologyOneEquivOfRing ℝ).symm) j = _
      rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.symm_apply_eq,
        UnitAddCircle.homologyOneEquivOfRing_fundamentalClass]
  obtain ⟨k, h, h0, h1⟩ := hex
  obtain ⟨hk0, hk1, hk2⟩ := card_basis_circle h
  have hfin : {i | k i ≠ 0}.Finite := by
    refine (Set.finite_lt_nat 2).subset fun i hi => ?_
    by_contra hge
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hge)
    exact hi (by rw [Nat.add_comm]; exact hk2 n)
  obtain ⟨ω, hω⟩ := exists_isPositive h hfin
  exact ⟨ω, k, h, h0, h1, hω⟩

/-- On the circle, the graded basis formed by the class of a point with the sign `η₀` and the
fundamental class with the sign `η₁` determines the homology orientation of the class of a
point and the fundamental class when `η₀ η₁ = 1`, and the opposite one otherwise. -/
theorem isPositive_circle_of_sign {k : ℕ → ℕ}
    {h h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle))}
    {ω : HomologyOrientation UnitAddCircle} (hω : ω.IsPositive h) (η₀ η₁ : ℤˣ)
    (h0 : ∀ j, h 0 j = pointClass ℝ (0 : UnitAddCircle))
    (h1 : ∀ j, h 1 j = UnitAddCircle.fundamentalClass ℝ)
    (h0' : ∀ j, h' 0 j = (((η₀ : ℤˣ) : ℤ) : ℝ) • pointClass ℝ (0 : UnitAddCircle))
    (h1' : ∀ j, h' 1 j = (((η₁ : ℤˣ) : ℤ) : ℝ) • UnitAddCircle.fundamentalClass ℝ) :
    (if η₀ * η₁ = 1 then ω else -ω).IsPositive h' := by
  obtain ⟨hk0, hk1, hk2⟩ := card_basis_circle h
  have hs0 : Subsingleton (Fin (k 0)) := by rw [hk0]; infer_instance
  have hs1 : Subsingleton (Fin (k 1)) := by rw [hk1]; infer_instance
  have he : ∀ n, Fin (k (n + 2)) → False := fun n j => (Fin.cast (hk2 n) j).elim0
  have e1 : (((1 : ℤˣ) : ℤ) : ℝ) = 1 := by norm_num
  have e2 : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by norm_num
  let j₀ : Fin (k 0) := ⟨0, by omega⟩
  let j₁ : Fin (k 1) := ⟨0, by omega⟩
  rcases Int.units_eq_one_or η₀ with rfl | rfl <;> rcases Int.units_eq_one_or η₁ with rfl | rfl
  · rw [if_pos (by decide)]
    refine hω.of_apply_eq fun i j => ?_
    match i, j with
    | 0, j => rw [h0', h0, e1, one_smul]
    | 1, j => rw [h1', h1, e1, one_smul]
    | n + 2, j => exact (he n j).elim
  · rw [if_neg (by decide)]
    refine hω.neg_of_apply_eq_neg 1 j₁ (by rw [h1', h1, e2, neg_one_smul]; rfl) ?_
    rintro ⟨i, j⟩ hne
    match i, j, hne with
    | 0, j, _ => show h' 0 j = h 0 j; rw [h0', h0, e1, one_smul]
    | 1, j, hne => exact absurd (by rw [Subsingleton.elim j j₁]) hne
    | n + 2, j, _ => exact (he n j).elim
  · rw [if_neg (by decide)]
    refine hω.neg_of_apply_eq_neg 0 j₀ (by rw [h0', h0, e2, neg_one_smul]; rfl) ?_
    rintro ⟨i, j⟩ hne
    match i, j, hne with
    | 0, j, hne => exact absurd (by rw [Subsingleton.elim j j₀]) hne
    | 1, j, _ => show h' 1 j = h 1 j; rw [h1', h1, e1, one_smul]
    | n + 2, j, _ => exact (he n j).elim
  · rw [if_pos (by decide)]
    have h2 := (hω.neg_update_unitsSMul 0 j₀).neg_of_apply_eq_neg (h' := h') 1 j₁
      (by rw [h1', Function.update_of_ne (by decide), h1, e2, neg_one_smul]; rfl) (by
        rintro ⟨i, j⟩ hne
        match i, j, hne with
        | 0, j, _ =>
          show h' 0 j = (Function.update h 0 ((h 0).unitsSMul (Function.update 1 j₀ (-1)))) 0 j
          rw [Function.update_self, Module.Basis.unitsSMul_apply, h0', h0,
            Subsingleton.elim j j₀, Function.update_self, e2]
          rfl
        | 1, j, hne => exact absurd (by rw [Subsingleton.elim j j₁]) hne
        | n + 2, j, _ => exact (he n j).elim)
    rw [show -(-ω) = ω from neg_neg (G := Orientation ℝ _ _) ω] at h2
    exact h2

end Circle

section LinkExterior

/-- The Betti numbers of the exterior of a link with `n + 1` components in a homology sphere:
`1`, `n + 1`, `n` in the degrees `0`, `1`, `2`. -/
abbrev linkExteriorBetti (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n + 1
  | 2 => n
  | _ + 3 => 0

/-- Let `t` and `g` be families of `n + 1` vectors, the vectors `g j` with the sum `0`.  An
alternating form evaluated at the `n + 1` vectors `t j` and at the `n` first vectors `g j` does not
change when the same permutation is applied to both families. -/
theorem map_perm_of_sum_eq_zero {n : ℕ} {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : M [⋀^ι ⊕ Fin (n + 1) ⊕ Fin n]→ₗ[ℝ] ℝ) (p : ι → M) (t g : Fin (n + 1) → M)
    (hg : ∑ j, g j = 0) (σ : Equiv.Perm (Fin (n + 1))) :
    f (Sum.elim p (Sum.elim (t ∘ σ) (g ∘ σ ∘ Fin.castSucc))) =
      f (Sum.elim p (Sum.elim t (g ∘ Fin.castSucc))) := by
  classical
  -- exchanging two vectors `t j` changes the sign
  have ht (t g') {x y : Fin (n + 1)} (hxy : x ≠ y) :
      f (Sum.elim p (Sum.elim (t ∘ Equiv.swap x y) g')) = -f (Sum.elim p (Sum.elim t g')) := by
    rw [← f.map_swap _ (i := .inr (.inl x)) (j := .inr (.inl y)) (by simpa using hxy)]
    congr 1
    funext z
    rcases z with z | z | z
    · simp [Equiv.swap_apply_of_ne_of_ne]
    · rw [Function.comp_apply, ← Function.Injective.map_swap
        (f := fun z => (.inr (.inl z) : ι ⊕ Fin (n + 1) ⊕ Fin n)) (fun _ _ h => by simpa using h)]
      rfl
    · simp [Equiv.swap_apply_of_ne_of_ne]
  -- exchanging `g x` with the last vector changes the sign
  have hl (t) {g : Fin (n + 1) → M} (hg : ∑ j, g j = 0) (x : Fin n) :
      f (Sum.elim p (Sum.elim t (g ∘ Equiv.swap x.castSucc (Fin.last n) ∘ Fin.castSucc))) =
        -f (Sum.elim p (Sum.elim t (g ∘ Fin.castSucc))) := by
    set v := Sum.elim p (Sum.elim t (g ∘ Fin.castSucc)) with hv
    have h1 : g (Fin.last n) = -∑ j, v (.inr (.inr j)) := by
      rw [Fin.sum_univ_castSucc, add_comm] at hg
      exact eq_neg_of_add_eq_zero_left hg
    have h2 : Sum.elim p (Sum.elim t (g ∘ Equiv.swap x.castSucc (Fin.last n) ∘ Fin.castSucc)) =
        Function.update v (.inr (.inr x)) (g (Fin.last n)) := by
      funext z
      rcases z with z | z | z
      · simp [hv]
      · simp [hv]
      · by_cases hz : z = x
        · simp [hz]
        · simp [hv, hz, Equiv.swap_apply_of_ne_of_ne, Fin.castSucc_ne_last]
    rw [h2, h1, f.map_update_neg, f.map_update_sum, Finset.sum_eq_single x, Function.update_eq_self]
    · exact fun j _ hj => f.map_update_self _ (by simpa using hj.symm)
    · simp
  -- exchanging two vectors `g j` changes the sign
  have hs (t) {g : Fin (n + 1) → M} (hg : ∑ j, g j = 0) {x y : Fin (n + 1)} (hxy : x ≠ y) :
      f (Sum.elim p (Sum.elim t (g ∘ Equiv.swap x y ∘ Fin.castSucc))) =
        -f (Sum.elim p (Sum.elim t (g ∘ Fin.castSucc))) := by
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => exact (hxy rfl).elim
      | cast y => rw [Equiv.swap_comm]; exact hl t hg y
    | cast x =>
      induction y using Fin.lastCases with
      | last => exact hl t hg x
      | cast y =>
        rw [← f.map_swap _ (i := .inr (.inr x)) (j := .inr (.inr y)) (by simpa using hxy)]
        congr 1
        funext z
        rcases z with z | z | z
        · simp [Equiv.swap_apply_of_ne_of_ne]
        · simp [Equiv.swap_apply_of_ne_of_ne]
        · rw [Function.comp_apply, ← Function.Injective.map_swap
            (f := fun z => (.inr (.inr z) : ι ⊕ Fin (n + 1) ⊕ Fin n))
            (fun _ _ h => by simpa using h)]
          simp [← Function.Injective.map_swap (Fin.castSucc_injective n)]
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ x y hxy ih =>
    have h := hs (t ∘ σ ∘ Equiv.swap x y) (g := g ∘ σ)
      ((Equiv.sum_comp σ g).trans hg) hxy
    rw [← ih, ← neg_neg (f (Sum.elim p (Sum.elim (t ∘ σ) (g ∘ σ ∘ Fin.castSucc)))), ← ht _ _ hxy]
    exact h

/-- Let `h` be a graded basis with one vector in degree `0`, vectors `h 1 j` for `n + 1` places `j`,
and the `n` first vectors of a family `g` with the sum `0` in degree `2`.  The graded basis `h'`
obtained by a permutation of the `n + 1` places has determinant `1` with respect to `h`. -/
theorem det_perm_of_sum_eq_zero {n : ℕ} {M : ℕ → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℝ (M i)] {h h' : ∀ i, Module.Basis (Fin (linkExteriorBetti n i)) ℝ (M i)}
    [Fintype (Σ i, Fin (linkExteriorBetti n i))] (σ : Equiv.Perm (Fin (n + 1)))
    (g : Fin (n + 1) → M 2) (hg : ∑ j, g j = 0) (h2 : ∀ j, h 2 j = g j.castSucc)
    (h0' : ∀ j, h' 0 j = h 0 j) (h1' : ∀ j, h' 1 j = h 1 (σ j))
    (h2' : ∀ j, h' 2 j = g (σ j.castSucc)) :
    (DFinsupp.basis h).det (DFinsupp.basis h') = 1 := by
  let a : Fin 1 ⊕ Fin (n + 1) ⊕ Fin n → Σ i, Fin (linkExteriorBetti n i) :=
    Sum.elim (fun j => ⟨0, j⟩) (Sum.elim (fun j => ⟨1, j⟩) fun j => ⟨2, j⟩)
  have ha : a.Bijective := by
    refine ⟨?_, ?_⟩
    · rintro (x | x | x) (y | y | y) h <;> cases h <;> rfl
    · rintro ⟨_ | _ | _ | i, j⟩
      exacts [⟨.inl j, rfl⟩, ⟨.inr (.inl j), rfl⟩, ⟨.inr (.inr j), rfl⟩, j.elim0]
  let e := Equiv.ofBijective a ha
  have key := map_perm_of_sum_eq_zero ((DFinsupp.basis h).det.domDomCongr e.symm)
    (fun j => DFinsupp.single 0 (h 0 j)) (fun j => DFinsupp.single 1 (h 1 j))
    (fun j => DFinsupp.single 2 (g j))
    ((map_sum (DFinsupp.singleAddHom M 2) g _).symm.trans (by rw [hg, map_zero])) σ
  have hb (b : ∀ i, Module.Basis (Fin (linkExteriorBetti n i)) ℝ (M i)) :
      ⇑(DFinsupp.basis b) = Sum.elim (fun j => DFinsupp.single 0 (b 0 j))
        (Sum.elim (fun j => DFinsupp.single 1 (b 1 j)) fun j => DFinsupp.single 2 (b 2 j)) ∘
          e.symm := by
    refine ((Equiv.comp_symm_eq e _ _).2 (funext fun z => ?_)).symm
    rcases z with z | z | z
    exacts [(dfinsuppBasis_apply b 0 z).symm, (dfinsuppBasis_apply b 1 z).symm,
      (dfinsuppBasis_apply b 2 z).symm]
  rw [AlternatingMap.domDomCongr_apply, AlternatingMap.domDomCongr_apply] at key
  rw [← (DFinsupp.basis h).det_self, hb h', hb h]
  simp only [h0', h1', h2', h2]
  exact key

variable {X : Type u} [TopologicalSpace X]

/-- The homology orientation of the exterior of a link does not depend on the numbering of the
components: it is determined by the class of a point, the classes `h 1 j` of the meridians of the
`n + 1` components and the classes `g j` of the boundary tori of all components but the last, where
the classes of all the boundary tori have the sum `0`.  A permutation `σ` of the components changes
this graded basis to a basis `h'` that determines the same homology orientation. -/
theorem IsPositive.of_perm {n : ℕ} {h h' : ∀ i, Module.Basis (Fin (linkExteriorBetti n i)) ℝ
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    {ω : HomologyOrientation X} (hω : ω.IsPositive h) (σ : Equiv.Perm (Fin (n + 1)))
    (g : Fin (n + 1) → ((singularHomologyFunctor (ModuleCat.{u} ℝ) 2).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) (hg : ∑ j, g j = 0)
    (h2 : ∀ j, h 2 j = g j.castSucc) (h0' : ∀ j, h' 0 j = h 0 j) (h1' : ∀ j, h' 1 j = h 1 (σ j))
    (h2' : ∀ j, h' 2 j = g (σ j.castSucc)) : ω.IsPositive h' := by
  obtain ⟨hk, _, -⟩ := id hω
  have : Fintype (Σ i, Fin (linkExteriorBetti n i)) :=
    Fintype.ofEquiv _ (Equiv.sigmaCongrRight fun i => finCongr (hk i)).symm
  rw [hω.iff_det_pos, det_perm_of_sum_eq_zero σ g hg h2 h0' h1' h2']
  exact one_pos

/-- The homology orientation of the exterior of a link changes sign when the orientation of one
component is reversed, which negates the class of the meridian of this component. -/
theorem IsPositive.neg_of_reverse {n : ℕ} {h h' : ∀ i, Module.Basis (Fin (linkExteriorBetti n i)) ℝ
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
    {ω : HomologyOrientation X} (hω : ω.IsPositive h) (j₀ : Fin (n + 1))
    (h0' : ∀ j, h' 0 j = h 0 j) (h1' : ∀ j, h' 1 j = if j = j₀ then -h 1 j else h 1 j)
    (h2' : ∀ j, h' 2 j = h 2 j) : (-ω).IsPositive h' := by
  refine hω.neg_of_apply_eq_neg 1 j₀ (by simp [h1']) ?_
  rintro ⟨_ | _ | _ | i, j⟩ hj
  · exact h0' j
  · exact (h1' j).trans (if_neg fun e => hj (congrArg (Sigma.mk 1) e))
  · exact h2' j
  · exact j.elim0

end LinkExterior

section Simplex

/-- A graded basis of the real homology of the standard `n`-simplex modulo its boundary, the set
of its points with a vanishing coordinate, has one vector in the degree `n` and no vector in the
other degrees. -/
theorem card_basis_simplex (n : ℕ) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) i)) :
    k n = 1 ∧ ∀ i, i ≠ n → k i = 0 := by
  obtain ⟨hz, hb⟩ := relativeHomology.simplex' ℝ n (ContinuousMap.id (stdSimplex ℝ (Fin (n + 1))))
    Topology.IsEmbedding.id (A := Set.univ) (B := {x | ∃ i, x i = 0})
    Set.range_id.symm (Set.image_id _).symm (Set.subset_univ _)
  refine ⟨?_, fun i hi => ?_⟩
  · have h1 := (Module.finrank_eq_card_basis (h n)).symm.trans (Module.finrank_eq_card_basis
      ((Module.Basis.singleton (Fin 1) ℝ).map (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton ℝ _ (relativeHomology.ofSimplex ℝ
          (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0} (Set.subset_univ _) n
          (ContinuousMap.id _))) hb)))
    simpa using h1
  · have := ModuleCat.subsingleton_of_isZero (hz i hi)
    have h1 := (Module.finrank_eq_card_basis (h i)).symm.trans
      (Module.finrank_zero_of_subsingleton (R := ℝ)
        (M := relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1))))
          {x | ∃ i, x i = 0} (Set.subset_univ _) i))
    simpa using h1

/-- The standard `n`-simplex modulo its boundary has a homology orientation determined by the
class of the simplex, the class of the identity map as a singular simplex. -/
theorem exists_isPairPositive_simplex (n : ℕ) :
    ∃ (ω : HomologyOrientation (stdSimplex ℝ (Fin (n + 1))) {x | ∃ i, x i = 0}) (k : ℕ → ℕ)
      (h : ∀ i, Module.Basis (Fin (k i)) ℝ
        (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
          (Set.subset_univ _) i)),
      (∀ j, h n j = relativeHomology.ofSimplex ℝ Set.univ {x | ∃ i, x i = 0} (Set.subset_univ _) n
        (ContinuousMap.id _)) ∧ ω.IsPairPositive h := by
  obtain ⟨hz, hb⟩ := relativeHomology.simplex' ℝ n (ContinuousMap.id (stdSimplex ℝ (Fin (n + 1))))
    Topology.IsEmbedding.id (A := Set.univ) (B := {x | ∃ i, x i = 0})
    Set.range_id.symm (Set.image_id _).symm (Set.subset_univ _)
  let b : Module.Basis (Fin 1) ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) n) :=
    (Module.Basis.singleton (Fin 1) ℝ).map (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℝ _ (relativeHomology.ofSimplex ℝ
        (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0} (Set.subset_univ _) n
        (ContinuousMap.id _))) hb)
  have hfd : ∀ i, Module.Finite ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) i) := by
    intro i
    by_cases hi : i = n
    · subst hi
      exact Module.Finite.of_basis b
    · have := ModuleCat.subsingleton_of_isZero (hz i hi)
      exact Module.Finite.of_finite
  have h1 : 1 = Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) n) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let h : ∀ i, Module.Basis (Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) i))) ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) i) :=
    Function.update (fun i => Module.finBasis ℝ _) n (b.reindex (finCongr h1))
  have hv : ∀ j, h n j = relativeHomology.ofSimplex ℝ Set.univ {x | ∃ i, x i = 0}
      (Set.subset_univ _) n (ContinuousMap.id _) := by
    intro j
    show (Function.update (fun i => Module.finBasis ℝ _) n (b.reindex (finCongr h1))) n j = _
    rw [Function.update_self, Module.Basis.reindex_apply, Module.Basis.map_apply,
      Module.Basis.singleton_apply]
    exact one_smul ℝ _
  obtain ⟨hk1, hk0⟩ := card_basis_simplex n h
  have hfin : {i | Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) i) ≠ 0}.Finite :=
    (Set.finite_singleton n).subset fun i hi => by_contra fun hne => hi (hk0 i hne)
  obtain ⟨ω, hω⟩ := exists_isPairPositive h hfin
  exact ⟨ω, _, h, hv, hω⟩

/-- On the standard `n`-simplex modulo its boundary, the opposite of the class of the simplex
determines the opposite of the homology orientation determined by the class of the simplex. -/
theorem IsPairPositive.neg_simplex {n : ℕ} {k : ℕ → ℕ}
    {h h' : ∀ i, Module.Basis (Fin (k i)) ℝ
      (relativeHomology ℝ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) {x | ∃ i, x i = 0}
        (Set.subset_univ _) i)}
    {ω : HomologyOrientation (stdSimplex ℝ (Fin (n + 1))) {x | ∃ i, x i = 0}}
    (hω : ω.IsPairPositive h)
    (hn : ∀ j, h n j = relativeHomology.ofSimplex ℝ Set.univ {x | ∃ i, x i = 0}
      (Set.subset_univ _) n (ContinuousMap.id _))
    (hn' : ∀ j, h' n j = -relativeHomology.ofSimplex ℝ Set.univ {x | ∃ i, x i = 0}
      (Set.subset_univ _) n (ContinuousMap.id _)) :
    (-ω).IsPairPositive h' := by
  obtain ⟨hk1, hk0⟩ := card_basis_simplex n h
  have hs : Subsingleton (Fin (k n)) := by rw [hk1]; infer_instance
  let j₀ : Fin (k n) := ⟨0, by omega⟩
  refine hω.neg_of_apply_eq_neg n j₀ (by rw [hn', hn]) ?_
  rintro ⟨i, j⟩ hne
  by_cases hi : i = n
  · subst hi
    exact absurd (by rw [Subsingleton.elim j j₀]) hne
  · exact (Fin.cast (hk0 i hi) j).elim0

/-- The standard `n`-simplex modulo its boundary has exactly two homology orientations. -/
theorem card_simplex (n : ℕ) :
    Nat.card (HomologyOrientation (stdSimplex ℝ (Fin (n + 1))) {x | ∃ i, x i = 0}) = 2 := by
  obtain ⟨ω, k, h, -, hω⟩ := exists_isPairPositive_simplex n
  exact hω.card_eq_two

end Simplex

end AlgebraicTopology.HomologyOrientation

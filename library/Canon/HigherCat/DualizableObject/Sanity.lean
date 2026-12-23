import Canon.HigherCat.DualizableObject
import Canon.HigherCat.DualizableThreeCategory.Sanity
import Canon.HigherCat.FullyDualizableCategory.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.InvertibleObj
import Canon.HigherCat.KDualizableObject.Sanity
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.HoArrowUnit
import Canon.Lemmas.HigherCat.IsoArrowEnds
import Canon.HigherCat.Truncation.Sanity
import Canon.Lemmas.HigherCat.ZeroLineComplete
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete
import Canon.Lemmas.HigherCat.ZeroLineSquareDual

/-!
# Tests of dualizable objects of symmetric monoidal 2-categories and 3-categories

An object of a symmetric monoidal 3-category is 2-dualizable when it has a dual whose
evaluation and coevaluation lie in chains of adjoints indexed by the integers, and 3-dualizable
when moreover the units and the counits of the adjunctions of these chains lie in such chains.
An object of a symmetric monoidal 2-category is fully dualizable under the first condition.

The adjunctions with a named unit and counit are the adjunctions of `HigherCat.AdmitsAdjoints`,
and chains of adjoints exist for all 1-morphisms exactly when all 1-morphisms have left and
right adjoints; a chain of left adjoints alone is not enough. The unit object is 2-dualizable
in every functor from `Γ` and 3-dualizable in every symmetric monoidal complete 3-fold Segal
space, and natural transformations preserve the notions; in a functor from `Γ` that is not
complete the same data do not make an object 3-dualizable. The test objects
are symmetric monoidal categories regarded as 3-categories with only identity 2-morphisms and
3-morphisms. In a partially ordered commutative monoid the 2-dualizable and the 3-dualizable
objects are the invertible elements: all integers under addition, although the integers are not
a 2-dualizable symmetric monoidal 3-category, and only `0` among the natural numbers. In the
category of the line and the zero space the zero space has a dual, with an evaluation and a
coevaluation, and is not 2-dualizable: its coevaluation has no adjoint. A dual alone, or
adjoints of 1-morphisms that are not the evaluation and the coevaluation of a duality, do not
make an object 2-dualizable.

The last test object is a symmetric monoidal 2-category regarded as a 3-category with only
identity 3-morphisms: two objects, the unit and an object `Z` with `Z ⊗ Z = Z`, and truth values
as 1-morphisms and 2-morphisms. Its object `Z` is its own dual and is 2-dualizable, by an
evaluation and a coevaluation that are not invertible; it is not 3-dualizable, since the counit
of the adjunction between its evaluation and a right adjoint has no right adjoint. So the two
notions differ, and `Z` is a fully dualizable object of the 2-category that is not invertible
in the sense of `HigherCat.IsInvertibleObj`: its product with every object is `Z`.

An object of a symmetric monoidal 2-category is fully dualizable exactly when it is a
2-dualizable object of the same 2-category regarded as a 3-category with only identity
3-morphisms, so the fully dualizable objects of the test categories, regarded as 2-categories,
are the same: the invertible elements of a partially ordered commutative monoid, and the line
alone in the category of the line and the zero space, where the notion agrees with
`HigherCat.IsFullyDualizable` and with `HigherCat.IsKDualizableObject` in degree 2.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

open NUpleSimplicialSpace (extensionFunctor)

/-! ### Adjunctions with a named unit and counit -/

section Named

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- A 4-simplex presents an adjunction exactly when it presents an adjunction with some unit
and some counit: naming the two does not change the adjunctions. -/
theorem isAdjunctionCell_iff_exists_isAdjunctionCellOf (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjunctionCell Y ω ↔
      ∃ η ε : HoArrow (Y _⦋1⦌), IsTwoDualizableObject.IsAdjunctionCellOf Y ω η ε :=
  unitCounitCell_iff_exists_unitCounitCellOf ω

/-- A 1-morphism `l` is left adjoint to `r` exactly when it is so by an adjunction with some
unit and some counit. -/
theorem isAdjointPair_iff_exists_isAdjointPairOf (l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair Y l r ↔
      ∃ η ε : HoArrow (Y _⦋1⦌), IsTwoDualizableObject.IsAdjointPairOf Y l r η ε :=
  ⟨fun ⟨ω, hω, h⟩ => by
      obtain ⟨η, ε, hηε⟩ := (isAdjunctionCell_iff_exists_isAdjunctionCellOf ω).1 hω
      exact ⟨η, ε, ω, hηε, h⟩,
    fun ⟨η, ε, ω, hω, h⟩ =>
      ⟨ω, (isAdjunctionCell_iff_exists_isAdjunctionCellOf ω).2 ⟨η, ε, hω⟩, h⟩⟩

/-- An adjunction with a named unit and counit is an adjunction. -/
theorem IsTwoDualizableObject.IsAdjointPairOf.isAdjointPair {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow (Y _⦋1⦌)} (h : IsTwoDualizableObject.IsAdjointPairOf Y l r η ε) :
    AdmitsAdjoints.IsAdjointPair Y l r :=
  (isAdjointPair_iff_exists_isAdjointPairOf l r).2 ⟨η, ε, h⟩

/-- The unit of an adjunction presented by a 4-simplex `ω` goes from the identity `ω_{11}` to
the composite `ω_{13}` of the left adjoint followed by the right adjoint, and the counit goes
from the composite `ω_{02}` to the identity `ω_{22}`. -/
theorem IsTwoDualizableObject.IsAdjunctionCellOf.ends {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow (Y _⦋1⦌)} (h : IsTwoDualizableObject.IsAdjunctionCellOf Y ω η ε) :
    η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
      ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 :=
  UnitCounitCellOf.ends h

/-- A map of bisimplicial spaces sends an adjunction with unit `η` and counit `ε` to an
adjunction whose unit and counit are the images of `η` and `ε`. -/
theorem IsTwoDualizableObject.IsAdjointPairOf.map (φ : Y ⟶ Y') {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow (Y _⦋1⦌)} (h : IsTwoDualizableObject.IsAdjointPairOf Y l r η ε) :
    IsTwoDualizableObject.IsAdjointPairOf Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r) (η.map (φ.app (op ⦋1⦌)))
      (ε.map (φ.app (op ⦋1⦌))) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  refine ⟨((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω, UnitCounitCellOf.map φ hω,
    ⟨e.map (φ.app (op ⦋1⦌)), he.map _, ?_, ?_⟩, ⟨e'.map (φ.app (op ⦋1⦌)), he'.map _, ?_, ?_⟩⟩
  · rw [HoArrow.src_map, hes]
  · rw [HoArrow.tgt_map, het, edgeOf_map]
  · rw [HoArrow.src_map, hes']
  · rw [HoArrow.tgt_map, het', edgeOf_map]

/-- The identity 1-morphism of an object is left adjoint to itself by an adjunction whose unit
and counit are the identity 2-morphism of that 1-morphism. -/
theorem isAdjointPairOf_degenerateSimplex (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject.IsAdjointPairOf Y (degenerateSimplex Y 1 x) (degenerateSimplex Y 1 x)
      (HoArrow.id (degenerateSimplex Y 1 x)) (HoArrow.id (degenerateSimplex Y 1 x)) :=
  ⟨degenerateSimplex Y 4 x, unitCounitCellOf_degenerateSimplex x,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, (edgeOf_degenerateSimplex Y x 1 2).symm⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, (edgeOf_degenerateSimplex Y x 2 3).symm⟩⟩

/-- In the ordered group of integers, `a` is left adjoint to `b` by an adjunction with some
unit and some counit exactly when `b = -a`. -/
theorem exists_isAdjointPairOf_int_iff (a b : ℤ) :
    (∃ η ε, IsTwoDualizableObject.IsAdjointPairOf (monoidNerve (Multiplicative ℤ))
      (monoidNerve.arrow (Multiplicative.ofAdd a)) (monoidNerve.arrow (Multiplicative.ofAdd b))
      η ε) ↔ a + b = 0 :=
  (isAdjointPair_iff_exists_isAdjointPairOf _ _).symm.trans (isAdjointPair_int_iff a b)

/-- The integer `1` is left adjoint to `-1` by an adjunction with some unit and some
counit. -/
theorem exists_isAdjointPairOf_int_one_neg_one :
    ∃ η ε, IsTwoDualizableObject.IsAdjointPairOf (monoidNerve (Multiplicative ℤ))
      (monoidNerve.arrow (Multiplicative.ofAdd 1)) (monoidNerve.arrow (Multiplicative.ofAdd (-1)))
      η ε :=
  (exists_isAdjointPairOf_int_iff 1 (-1)).2 (by omega)

/-- The integer `1` is not left adjoint to itself, whatever the unit and the counit. -/
theorem not_exists_isAdjointPairOf_int_one_one :
    ¬ ∃ η ε, IsTwoDualizableObject.IsAdjointPairOf (monoidNerve (Multiplicative ℤ))
      (monoidNerve.arrow (Multiplicative.ofAdd 1)) (monoidNerve.arrow (Multiplicative.ofAdd 1))
      η ε := fun h =>
  absurd ((exists_isAdjointPairOf_int_iff 1 1).1 h) (by omega)

end Named

/-! ### The triangle identities -/

/-- In the row of pairs and in the row of single spaces a composite of two maps is nonzero
exactly when both maps are. -/
theorem zeroLineNerve.val_of_isComposite {k : ℕ}
    {a b c : ((zeroLineNerve _⦋k⦌) _⦋1⦌) _⦋0⦌}
    (h : HoArrow.IsComposite (HoArrow.ofEdge (X := zeroLineNerve _⦋k⦌) a) (HoArrow.ofEdge b)
      (HoArrow.ofEdge c)) (p q : Fin (k + 1)) :
    ((show MonoidChain (ZeroLineChain 1) k from c).1 p q).val 0 1 =
      (((show MonoidChain (ZeroLineChain 1) k from a).1 p q).val 0 1 &&
        ((show MonoidChain (ZeroLineChain 1) k from b).1 p q).val 0 1) := by
  rw [HoArrow.isComposite_iff_exists_triangle
    (hasConstantPaths_discrete ((zeroLineRow k).obj (op ⦋0⦌)))] at h
  obtain ⟨t, h2, h0, h1⟩ := h
  obtain rfl := HoArrow.ofEdge_injective_discrete (zeroLineRow k) h2
  obtain rfl := HoArrow.ofEdge_injective_discrete (zeroLineRow k) h0
  obtain rfl := HoArrow.ofEdge_injective_discrete (zeroLineRow k) h1
  exact (((show MonoidChain (ZeroLineChain 2) k from t).1 p q).and_val 0 1 2 (by decide)
    (by decide)).symm

/-- The triangle identities are part of an adjunction: when the left and the right adjoint are
the line, the unit is not the zero map, although the zero map has the right source and
target. -/
theorem val_unit_of_isAdjunctionCellOf_zeroLineNerve :
    ∀ (ω : ((zeroLineNerve _⦋4⦌) _⦋0⦌) _⦋0⦌) (ε : HoArrow (zeroLineNerve _⦋1⦌))
      (a : ((zeroLineNerve _⦋1⦌) _⦋1⦌) _⦋0⦌),
      IsTwoDualizableObject.IsAdjunctionCellOf zeroLineNerve ω (HoArrow.ofEdge a) ε →
        zeroLineNerve.isLine ω 2 3 = true →
          ((show MonoidChain (ZeroLineChain 1) 1 from a).1 0 1).val 0 1 = true := by
  intro ω ε a h h23
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, h₁, h₂, -, -, -, -, -, -, hC, -, -, -, -,
    ⟨z, hz, hz'⟩⟩ := h
  obtain ⟨W, -, -, -, hW0, hW1⟩ := hC
  obtain ⟨w, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋2⦌)
    (hasConstantPaths_discrete ((zeroLineRow 2).obj (op ⦋0⦌))) W
  rw [HoArrow.map_ofEdge] at hW0 hW1
  obtain rfl := HoArrow.ofEdge_injective_discrete (zeroLineRow 1) hW0
  obtain rfl := hW1
  obtain ⟨r, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) rε
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) z
  obtain ⟨t, ht⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) (T'.map (zeroLineNerve.δ 2))
  rw [HoArrow.id_eq_ofEdge, ht] at hz'
  have e01 : zeroLineNerve.isLine ω 0 1 = true := by
    have hT : T.IsIso := ⟨⟨T', h₁⟩, ⟨T', h₂⟩⟩
    have := zeroLineNerve.isLine_eq_of_isIso hT 0 1
    rw [hTs, hTt, zeroLineNerve.isLine_triangleOf_zero_one _ _ (by decide),
      zeroLineNerve.isLine_triangleOf_zero_one _ _ (by decide)] at this
    rw [this, h23]
  have hr : zeroLineNerve.isLine (edgeOf zeroLineNerve ω 0 1) 0 1 = true :=
    (zeroLineNerve.isLine_edgeOf _ (by decide)).trans e01
  have k1 := zeroLineNerve.val_of_isComposite hz' 0 1
  have hc : ((show MonoidChain (ZeroLineChain 1) 1 from c).1 0 1).val 0 1 = true := by
    have k2 := k1.symm.trans hr
    rw [Bool.and_eq_true] at k2
    exact k2.1
  have k3 := (zeroLineNerve.val_of_isComposite hz 0 1).symm.trans hc
  rw [Bool.and_eq_true] at k3
  have k4 : (((show MonoidChain (ZeroLineChain 1) 2 from w).1 0 1).val 0 1 &&
      ((show MonoidChain (ZeroLineChain 1) 2 from w).1 1 2).val 0 1) = true :=
    (congrArg (fun d : ZeroLineChain 1 => d.val 0 1)
      ((show MonoidChain (ZeroLineChain 1) 2 from w).2.2 0 1 2 (by decide) (by decide))).trans k3.1
  rw [Bool.and_eq_true] at k4
  exact k4.2

/-! ### Dualities -/

/-- Isomorphic arrows have isomorphic images. -/
theorem IsTwoDualizableObject.IsIsoArrow.map {X X' : SimplicialObject SSet.{u}} (φ : X ⟶ X')
    {a b : HoArrow X} (h : IsTwoDualizableObject.IsIsoArrow a b) :
    IsTwoDualizableObject.IsIsoArrow (a.map φ) (b.map φ) :=
  let ⟨p, q, c, hp, hq, h1, h2⟩ := h
  ⟨p.map φ, q.map φ, c.map φ, hp.map φ, hq.map φ, h1.map φ, h2.map φ⟩

/-- In the nerve of a partial order only equal arrows are isomorphic: the invertible arrows are
the identities. -/
theorem isIsoArrow_leArrow_iff {P : Type u} [PartialOrder P] {a b c d : P} (h : a ≤ b)
    (h' : c ≤ d) :
    IsTwoDualizableObject.IsIsoArrow (leArrow a b h) (leArrow c d h') ↔ a = c ∧ b = d := by
  constructor
  · rintro ⟨p, q, r, hp, hq, h1, h2⟩
    rw [HoArrow.isIso_iff_hi_le_lo] at hp hq
    obtain ⟨e1, e2, e3⟩ := h1.lo_hi
    obtain ⟨f1, f2, f3⟩ := h2.lo_hi
    have hp' := le_antisymm hp p.lo_le_hi
    have hq' := le_antisymm hq q.lo_le_hi
    rw [leArrow_hi] at e1 f3
    rw [leArrow_lo] at e2 f1
    exact ⟨e2.symm.trans (f2.trans (hp'.symm.trans f1)), e1.trans (hq'.symm.trans (e3.symm.trans f3))⟩
  · rintro ⟨rfl, rfl⟩
    exact HoArrow.exists_isIso_square_ofEdge _

/-- Arrows with ends that are not isomorphic are not isomorphic, although comparable ends give
a commuting square: the two identities of the natural numbers `0` and `1`. -/
theorem not_isIsoArrow_leArrow_nat :
    ¬ IsTwoDualizableObject.IsIsoArrow (leArrow (0 : ℕ) 0 le_rfl) (leArrow 1 1 le_rfl) := fun h =>
  absurd ((isIsoArrow_leArrow_iff _ _).1 h).1 (by decide)

/-- A map of bisimplicial spaces sends dualities to dualities. -/
theorem IsTwoDualizableObject.IsDualityOf.map {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
    (φ : Y ⟶ Y') {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} {c e : HoArrow (Y _⦋1⦌)}
    (h : IsTwoDualizableObject.IsDualityOf Y l r c e) :
    IsTwoDualizableObject.IsDualityOf Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r) (c.map (φ.app (op ⦋1⦌)))
      (e.map (φ.app (op ⦋1⦌))) :=
  let ⟨η, ε, h1, h2, h3⟩ := h
  ⟨_, _, IsTwoDualizableObject.IsAdjointPairOf.map φ h1, h2.map _, h3.map _⟩

/-- An adjunction whose unit and counit are cells is a duality by these cells: each is
isomorphic to itself. -/
theorem IsTwoDualizableObject.IsAdjointPairOf.isDualityOf {N j : ℕ}
    {X : NUpleSimplicialSpace.{u} N} {l r : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {c e : (((X.cells (j + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsTwoDualizableObject.IsAdjointPairOf (X.cells j) l r (X.cellArrow j c)
      (X.cellArrow j e)) :
    IsTwoDualizableObject.IsDualityOf (X.cells j) l r (X.cellArrow j c) (X.cellArrow j e) :=
  ⟨_, _, h, HoArrow.exists_isIso_square_ofEdge _, HoArrow.exists_isIso_square_ofEdge _⟩

/-! ### Chains of adjoints -/

section Chain

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- A 1-morphism lies in a chain of adjoints exactly when there is a family of 1-morphisms
indexed by the integers, passing through it, in which each member is left adjoint to the next
in the sense of `HigherCat.AdmitsAdjoints`. -/
theorem hasAdjointChain_iff (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject.HasAdjointChain Y f ↔ ∃ g : ℤ → ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, g 0 = f ∧
      ∀ n : ℤ, AdmitsAdjoints.IsAdjointPair Y (g n) (g (n + 1)) :=
  ⟨fun ⟨g, h0, h⟩ => ⟨g, h0, fun n => (isAdjointPair_iff_exists_isAdjointPairOf _ _).2 (h n)⟩,
    fun ⟨g, h0, h⟩ => ⟨g, h0, fun n => (isAdjointPair_iff_exists_isAdjointPairOf _ _).1 (h n)⟩⟩

/-- A 1-morphism in a chain of adjoints has a right adjoint, which is again in a chain of
adjoints. -/
theorem IsTwoDualizableObject.HasAdjointChain.exists_right {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsTwoDualizableObject.HasAdjointChain Y f) :
    ∃ r, AdmitsAdjoints.IsAdjointPair Y f r ∧ IsTwoDualizableObject.HasAdjointChain Y r := by
  obtain ⟨g, rfl, hg⟩ := (hasAdjointChain_iff f).1 h
  exact ⟨g 1, by simpa using hg 0,
    (hasAdjointChain_iff _).2 ⟨fun n => g (n + 1), by simp, fun n => hg (n + 1)⟩⟩

/-- A 1-morphism in a chain of adjoints has a left adjoint, which is again in a chain of
adjoints. -/
theorem IsTwoDualizableObject.HasAdjointChain.exists_left {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsTwoDualizableObject.HasAdjointChain Y f) :
    ∃ l, AdmitsAdjoints.IsAdjointPair Y l f ∧ IsTwoDualizableObject.HasAdjointChain Y l := by
  obtain ⟨g, rfl, hg⟩ := (hasAdjointChain_iff f).1 h
  refine ⟨g (-1), by simpa using hg (-1),
    (hasAdjointChain_iff _).2 ⟨fun n => g (n + -1), by simp, fun n => ?_⟩⟩
  have := hg (n + -1)
  rwa [show n + -1 + 1 = n + 1 + -1 by omega] at this

/-- A 1-morphism in a chain of adjoints has a left adjoint of a left adjoint and a right
adjoint of a right adjoint. -/
theorem IsTwoDualizableObject.HasAdjointChain.exists_left_left_right_right
    {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : IsTwoDualizableObject.HasAdjointChain Y f) :
    ∃ l' l r r', AdmitsAdjoints.IsAdjointPair Y l' l ∧ AdmitsAdjoints.IsAdjointPair Y l f ∧
      AdmitsAdjoints.IsAdjointPair Y f r ∧ AdmitsAdjoints.IsAdjointPair Y r r' := by
  obtain ⟨l, hl, hl'⟩ := h.exists_left
  obtain ⟨r, hr, hr'⟩ := h.exists_right
  obtain ⟨l', hl'', -⟩ := hl'.exists_left
  obtain ⟨r', hr'', -⟩ := hr'.exists_right
  exact ⟨l', l, r, r', hl'', hl, hr, hr''⟩

/-- When every 1-morphism has a left adjoint and a right adjoint, every 1-morphism lies in a
chain of adjoints: the right adjoints are chosen one after the other, and so are the left
adjoints. -/
theorem hasAdjointChain_of_forall
    (h : ∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, (∃ l, AdmitsAdjoints.IsAdjointPair Y l f) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair Y f r) (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject.HasAdjointChain Y f := by
  choose L hL using fun f => (h f).1
  choose R hR using fun f => (h f).2
  refine (hasAdjointChain_iff f).2 ⟨fun n => match n with
    | Int.ofNat k => R^[k] f
    | Int.negSucc k => L^[k + 1] f, rfl, fun n => ?_⟩
  match n with
  | Int.ofNat k =>
    change AdmitsAdjoints.IsAdjointPair Y (R^[k] f) (R^[k + 1] f)
    rw [Function.iterate_succ_apply']
    exact hR _
  | Int.negSucc 0 => exact hL f
  | Int.negSucc (k + 1) =>
    change AdmitsAdjoints.IsAdjointPair Y (L^[k + 1 + 1] f) (L^[k + 1] f)
    rw [Function.iterate_succ_apply' (n := k + 1)]
    exact hL _

/-- The identity 1-morphism of an object lies in a chain of adjoints: it is adjoint to
itself. -/
theorem hasAdjointChain_degenerateSimplex (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject.HasAdjointChain Y (degenerateSimplex Y 1 x) :=
  (hasAdjointChain_iff _).2
    ⟨fun _ => degenerateSimplex Y 1 x, rfl, fun _ => isAdjointPair_degenerateSimplex x⟩

/-- A map of bisimplicial spaces sends a chain of adjoints to a chain of adjoints. -/
theorem IsTwoDualizableObject.HasAdjointChain.map (φ : Y ⟶ Y') {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsTwoDualizableObject.HasAdjointChain Y f) :
    IsTwoDualizableObject.HasAdjointChain Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) := by
  obtain ⟨g, rfl, hg⟩ := (hasAdjointChain_iff f).1 h
  exact (hasAdjointChain_iff _).2 ⟨fun n => ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (g n),
    rfl, fun n => (hg n).map φ⟩

/-- A chain of adjoints whose units and counits lie in chains of adjoints is a chain of
adjoints. -/
theorem IsTwoDualizableObject.HasAdjointChainOf.hasAdjointChain
    {κ : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌ → HoArrow (Y _⦋1⦌)} {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsTwoDualizableObject.HasAdjointChainOf Y Y' κ f) :
    IsTwoDualizableObject.HasAdjointChain Y f := by
  obtain ⟨g, υ, ν, hg, h⟩ := h
  refine ⟨g, hg, fun n => ?_⟩
  obtain ⟨η, ε, hn, -⟩ := (h n).1
  exact ⟨η, ε, hn⟩

/-- In a chain of adjoints whose units and counits lie in chains of adjoints, the 1-morphism
is left adjoint to some `r` by an adjunction whose unit and counit have left adjoints and
right adjoints. -/
theorem IsTwoDualizableObject.HasAdjointChainOf.exists_right
    {κ : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌ → HoArrow (Y _⦋1⦌)} {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsTwoDualizableObject.HasAdjointChainOf Y Y' κ f) :
    ∃ (r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (υ ν : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌),
      IsTwoDualizableObject.IsDualityOf Y f r (κ υ) (κ ν) ∧
        (∃ a b, AdmitsAdjoints.IsAdjointPair Y' a υ ∧ AdmitsAdjoints.IsAdjointPair Y' υ b) ∧
        ∃ a b, AdmitsAdjoints.IsAdjointPair Y' a ν ∧ AdmitsAdjoints.IsAdjointPair Y' ν b := by
  obtain ⟨g, υ, ν, rfl, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := h 0
  obtain ⟨a, ha, -⟩ := h2.exists_left
  obtain ⟨b, hb, -⟩ := h2.exists_right
  obtain ⟨a', ha', -⟩ := h3.exists_left
  obtain ⟨b', hb', -⟩ := h3.exists_right
  exact ⟨g 1, υ 0, ν 0, by simpa using h1, ⟨a, b, ha, hb⟩, ⟨a', b', ha', hb'⟩⟩

/-- Every 1-morphism lies in a chain of adjoints exactly when every 1-morphism has a left
adjoint and a right adjoint. -/
theorem forall_hasAdjointChain_iff :
    (∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, IsTwoDualizableObject.HasAdjointChain Y f) ↔
      ∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, (∃ l, AdmitsAdjoints.IsAdjointPair Y l f) ∧
        ∃ r, AdmitsAdjoints.IsAdjointPair Y f r := by
  constructor
  · intro h f
    obtain ⟨l, hl, -⟩ := (h f).exists_left
    obtain ⟨r, hr, -⟩ := (h f).exists_right
    exact ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
  · exact fun h f => hasAdjointChain_of_forall h f

/-- In the ordered group of integers every 1-morphism lies in a chain of adjoints: the chain
of `a` alternates between `a` and `-a`. -/
theorem hasAdjointChain_int (f : (((monoidNerve (Multiplicative ℤ)) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject.HasAdjointChain (monoidNerve (Multiplicative ℤ)) f :=
  hasAdjointChain_of_forall ((admitsAdjoints_ofBisimplicial_iff _).1 admitsAdjoints_int) f

/-- In the ordered monoid of natural numbers under addition the 1-morphism `1` lies in no
chain of adjoints: it has no right adjoint. -/
theorem not_hasAdjointChain_nat_one :
    ¬ IsTwoDualizableObject.HasAdjointChain (monoidNerve (Multiplicative ℕ))
      (monoidNerve.arrow (Multiplicative.ofAdd 1)) := fun h => by
  obtain ⟨r, hr, -⟩ := h.exists_right
  exact not_isAdjointPair_nat_one r hr

/-- The units and the counits of a chain must themselves lie in chains of adjoints. Mark the
identity 2-morphism of the unit by the 1-morphism `1` of the natural numbers, which lies in no
chain: then the constant chain on the unit has no units that qualify. -/
theorem not_hasAdjointChainOf_nat :
    ¬ IsTwoDualizableObject.HasAdjointChainOf (monoidNerve (Multiplicative ℕ))
      (monoidNerve (Multiplicative ℕ))
      (fun a => if (monoidNerve.chain a).1 0 1 = Multiplicative.ofAdd 1 then
        HoArrow.id (degenerateSimplex (monoidNerve (Multiplicative ℕ)) 1
          (monoidNerve.point (MonoidChain.ofList [] 0)))
        else HoArrow.id (monoidNerve.arrow (Multiplicative.ofAdd 1)))
      (degenerateSimplex (monoidNerve (Multiplicative ℕ)) 1
        (monoidNerve.point (MonoidChain.ofList [] 0))) := by
  rintro ⟨g, υ, ν, -, h⟩
  obtain ⟨⟨η, ε, ⟨ω, hω, -, -⟩, hη, -⟩, hυ, -⟩ := h 0
  by_cases hc : (monoidNerve.chain (υ 0)).1 0 1 = Multiplicative.ofAdd 1
  · rw [← monoidNerve.arrow_chain (υ 0), hc] at hυ
    exact not_hasAdjointChain_nat_one hυ
  · simp only [if_neg hc] at hη
    obtain ⟨⟨p, hp, hps, hpt⟩, -⟩ := hη.exists_isIso_ends
    rw [HoArrow.src_id] at hpt
    rw [hω.ends.1] at hps
    have h1 : p.hi ≤ p.lo := (HoArrow.isIso_iff_hi_le_lo p).1 hp
    replace h1 : orderNerve.pt (P := MonoidChain (Multiplicative ℕ) 1) p.tgt ≤
        orderNerve.pt (P := MonoidChain (Multiplicative ℕ) 1) p.src := h1
    rw [hps, hpt] at h1
    have h2 := h1 0 1
    change (monoidNerve.chain (monoidNerve.arrow (Multiplicative.ofAdd 1))).1 0 1 ≤
      ((monoidNerve.chain ω).edge 1 1).1 0 1 at h2
    rw [monoidNerve.chain_arrow, MonoidChain.edge_apply _ le_rfl, MonoidChain.apply_self] at h2
    exact absurd (show (1 : ℕ) ≤ 0 from h2) (by omega)

/-- Left adjoints without end do not make a chain of adjoints. Among the unbounded monotone
self-maps of the natural numbers the successor map has a left adjoint, which has a left
adjoint, and so on without end; but it lies in no chain of adjoints, because it has no right
adjoint. -/
theorem exists_left_adjoints_and_not_hasAdjointChain_unboundedEnd_succ :
    (∃ g : ℕ → (((monoidNerve UnboundedEnd) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      g 0 = monoidNerve.arrow UnboundedEnd.succ ∧
        ∀ n, AdmitsAdjoints.IsAdjointPair (monoidNerve UnboundedEnd) (g (n + 1)) (g n)) ∧
      ¬ IsTwoDualizableObject.HasAdjointChain (monoidNerve UnboundedEnd)
        (monoidNerve.arrow UnboundedEnd.succ) := by
  constructor
  · choose L hL using exists_isAdjointPair_left_unboundedEnd
    refine ⟨fun n => L^[n] (monoidNerve.arrow UnboundedEnd.succ), rfl, fun n => ?_⟩
    change AdmitsAdjoints.IsAdjointPair _ (L^[n + 1] _) _
    rw [Function.iterate_succ_apply']
    exact hL _
  · intro h
    obtain ⟨r, hr, -⟩ := h.exists_right
    exact not_isAdjointPair_unboundedEnd_succ r hr

end Chain

/-! ### Identity morphisms of the higher degrees -/

section Cells

variable {N : ℕ}

/-- The multi-index of the objects of the bisimplicial space of `(j + 1)`-morphisms and
`(j + 2)`-morphisms is the multi-index of a `j`-morphism. -/
theorem cellIndexFunctor_obj_zero_zero (j N : ℕ) :
    (cellIndexFunctor (j + 1) N).obj (⦋0⦌, ⦋0⦌) = (cellIndexFunctor j N).obj (⦋1⦌, ⦋0⦌) := by
  funext i
  simp only [cellIndexFunctor, Functor.pi'_obj]
  split_ifs <;> first | rfl | omega

/-- A `j`-morphism of an n-uple simplicial space, as an object of the bisimplicial space of
`(j + 1)`-morphisms and `(j + 2)`-morphisms. -/
def NUpleSimplicialSpace.cellObj (j : ℕ) (X : NUpleSimplicialSpace.{u} N)
    (f : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌) : (((X.cells (j + 1)) _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  (X.map (eqToHom (cellIndexFunctor_obj_zero_zero j N)).op).app (op ⦋0⦌) f

/-- The identity `(j + 1)`-morphism of a `j`-morphism of an n-uple simplicial space. -/
def NUpleSimplicialSpace.cellId (j : ℕ) (X : NUpleSimplicialSpace.{u} N)
    (f : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌) : (((X.cells (j + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  degenerateSimplex (X.cells (j + 1)) 1 (X.cellObj j f)

/-- The degeneracy of the second direction is the degeneracy of the third one, for four
indices. -/
theorem cellIndex_degeneracy_one_four :
    eqToHom (cellIndexFunctor_obj_succ 1 4) ≫
      (cellIndexFunctor 2 4).map ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) ≫
      eqToHom (cellIndexFunctor_obj_zero_zero 1 4) =
    (cellIndexFunctor 1 4).map ((𝟙 ⦋1⦌, SimplexCategory.σ 0) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) := by
  funext i
  rw [Pi.comp_apply, Pi.comp_apply, Functor.eqToHom_proj, Functor.eqToHom_proj]
  fin_cases i
  · rfl
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The degeneracy of the third direction is the degeneracy of the fourth one, for four
indices. -/
theorem cellIndex_degeneracy_two_four :
    eqToHom (cellIndexFunctor_obj_succ 2 4) ≫
      (cellIndexFunctor 3 4).map ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) ≫
      eqToHom (cellIndexFunctor_obj_zero_zero 2 4) =
    (cellIndexFunctor 2 4).map ((𝟙 ⦋1⦌, SimplexCategory.σ 0) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) := by
  funext i
  rw [Pi.comp_apply, Pi.comp_apply, Functor.eqToHom_proj, Functor.eqToHom_proj]
  fin_cases i
  · rfl
  · rfl
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The identity 2-morphism of a 1-morphism `f` of a 4-uple simplicial space is, as an arrow of
the homotopy category of the space of 1-morphisms, the identity arrow of `f`. -/
theorem cellArrow_cellId_one (X : NUpleSimplicialSpace.{u} 4)
    (f : (((X.cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) : X.cellArrow 1 (X.cellId 1 f) = HoArrow.id f := by
  rw [HoArrow.id_eq_ofEdge]
  refine congrArg HoArrow.ofEdge ?_
  have := congrArg (fun m => (X.map m.op).app (op ⦋0⦌) f) cellIndex_degeneracy_one_four
  simp only [op_comp, Functor.map_comp] at this
  exact this

/-- The identity 3-morphism of a 2-morphism `f` of a 4-uple simplicial space is, as an arrow of
the homotopy category of the space of 2-morphisms, the identity arrow of `f`. -/
theorem cellArrow_cellId_two (X : NUpleSimplicialSpace.{u} 4)
    (f : (((X.cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌) : X.cellArrow 2 (X.cellId 2 f) = HoArrow.id f := by
  rw [HoArrow.id_eq_ofEdge]
  refine congrArg HoArrow.ofEdge ?_
  have := congrArg (fun m => (X.map m.op).app (op ⦋0⦌) f) cellIndex_degeneracy_two_four
  simp only [op_comp, Functor.map_comp] at this
  exact this

/-- Every 2-morphism between `j`-morphisms that is given by a point of the space of arrows is
the arrow of a `(j + 1)`-morphism. -/
theorem NUpleSimplicialSpace.exists_cellArrow_eq_ofEdge (j : ℕ) (X : NUpleSimplicialSpace.{u} N)
    (e : (((X.cells j) _⦋1⦌) _⦋1⦌) _⦋0⦌) : ∃ f, X.cellArrow j f = HoArrow.ofEdge e := by
  refine ⟨(X.map (eqToHom (cellIndexFunctor_obj_succ j N).symm).op).app (op ⦋0⦌) e, ?_⟩
  refine congrArg HoArrow.ofEdge ?_
  have h := congrArg (fun m => m.app (op ⦋0⦌) e)
    (X.map_comp (eqToHom (cellIndexFunctor_obj_succ j N).symm).op
      (eqToHom (cellIndexFunctor_obj_succ j N)).op)
  rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id, X.map_id] at h
  exact h.symm

/-- In a 4-uple simplicial space the identity 2-morphism of a 1-morphism lies in a chain of
adjoints whose units and counits, identity 3-morphisms, lie in chains of adjoints. -/
theorem hasAdjointChainOf_cellId (X : NUpleSimplicialSpace.{u} 4)
    (f : (((X.cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject.HasAdjointChainOf (X.cells 2) (X.cells 3) (X.cellArrow 2)
      (X.cellId 1 f) := by
  refine ⟨fun _ => X.cellId 1 f, fun _ => X.cellId 2 (X.cellId 1 f),
    fun _ => X.cellId 2 (X.cellId 1 f), rfl, fun _ => ⟨?_, hasAdjointChain_degenerateSimplex _,
      hasAdjointChain_degenerateSimplex _⟩⟩
  have h := isAdjointPairOf_degenerateSimplex (Y := X.cells 2) (X.cellObj 1 f)
  refine IsTwoDualizableObject.IsAdjointPairOf.isDualityOf ?_
  rw [cellArrow_cellId_two]
  exact h

/-- An object `e` of `A⟨0⟩`, for a functor `A` from Segal's category `Γ` to n-uple simplicial
spaces, as an object of the bar construction of `A`. -/
def deloopingObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N) (e : (A.obj (0 : ℕ)).Obj) :
    ((((deloopingSpace A).cells 1) _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  ((A.obj (0 : ℕ)).map
    (toZero fun i : Fin N => (cellIndexFunctor 1 (N + 1)).obj (⦋0⦌, ⦋0⦌) i.succ).op).app
      (op ⦋0⦌) e

/-- The image in `A⟨1⟩` of an object `e` of `A⟨0⟩`, a unit object, is as a 1-morphism of the
bar construction of `A` the identity 1-morphism of the object `e`. -/
theorem deloopingArrow_unit (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N)
    (u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) (e : (A.obj (0 : ℕ)).Obj) :
    deloopingArrow A (NUpleSimplicialSpace.objMap (A.map u) e) =
      degenerateSimplex ((deloopingSpace A).cells 1) 1 (deloopingObj A e) := by
  have hu : SegalGamma.ofSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op = u :=
    SegalGamma.hom_zero_ext _ _
  subst hu
  let k₀ : Fin N → SimplexCategory := fun i => (cellIndexFunctor 1 (N + 1)).obj (⦋0⦌, ⦋0⦌) i.succ
  let k₁ : Fin N → SimplexCategory := fun i => (cellIndexFunctor 1 (N + 1)).obj (⦋1⦌, ⦋0⦌) i.succ
  let m : k₁ ⟶ k₀ := fun i => ((cellIndexFunctor 1 (N + 1)).map
    ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))) i.succ
  have h1 : degenerateSimplex ((deloopingSpace A).cells 1) 1 (deloopingObj A e) =
      ((A.obj (1 : ℕ)).map m.op).app (op ⦋0⦌)
        (((A.map (SegalGamma.ofSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).app (op k₀)).app
          (op ⦋0⦌) (deloopingObj A e)) := rfl
  rw [h1]
  have hnat := congrArg (fun t => t.app (op ⦋0⦌) e)
    ((A.map (SegalGamma.ofSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).naturality
      (toZero k₀).op)
  have hm : m ≫ toZero k₀ = toZero k₁ :=
    funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
  have h2 := congrArg (fun t => t.app (op ⦋0⦌) (NUpleSimplicialSpace.objMap
      (A.map (SegalGamma.ofSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)) e))
    ((A.obj (1 : ℕ)).map_comp (toZero k₀).op m.op)
  rw [← op_comp, hm] at h2
  exact h2.trans (congrArg (((A.obj (1 : ℕ)).map m.op).app (op ⦋0⦌)) hnat.symm)

/-- A map of n-uple simplicial spaces sends the arrow of a `(j + 1)`-morphism to the arrow of
its image. -/
theorem cellArrow_map (j : ℕ) {X X' : NUpleSimplicialSpace.{u} N} (φ : X ⟶ X')
    (f : (((X.cells (j + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (X.cellArrow j f).map ((cellsMap j φ).app (op ⦋1⦌)) =
      X'.cellArrow j ((((cellsMap (j + 1) φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) := by
  refine (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) f)
    (φ.naturality (eqToHom (cellIndexFunctor_obj_succ j N)).op)

/-- A natural transformation `F` of functors from `Γ` sends an object, as a 1-morphism of the
bar construction, to the 1-morphism of its image. -/
theorem deloopingArrow_map {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} N} (F : A ⟶ A')
    (x : (A.obj (1 : ℕ)).Obj) :
    (((cellsMap 1 (deloopingSpaceMap F)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (deloopingArrow A x) =
      deloopingArrow A' (NUpleSimplicialSpace.objMap (F.app (1 : ℕ)) x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x) ((F.app (1 : ℕ)).naturality
    (toZero fun i : Fin N => (cellIndexFunctor 1 (N + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op)

/-- Maps of bisimplicial spaces that are compatible with the passage from 1-morphisms of the
higher degree to 2-morphisms send a chain of adjoints whose units and counits lie in chains of
adjoints to such a chain. -/
theorem IsTwoDualizableObject.HasAdjointChainOf.map
    {Y Y₁ Z Z₁ : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Z) (ψ : Y₁ ⟶ Z₁)
    {κ : ((Y₁ _⦋1⦌) _⦋0⦌) _⦋0⦌ → HoArrow (Y _⦋1⦌)}
    {κ' : ((Z₁ _⦋1⦌) _⦋0⦌) _⦋0⦌ → HoArrow (Z _⦋1⦌)}
    (hκ : ∀ p, (κ p).map (φ.app (op ⦋1⦌)) =
      κ' (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) p))
    {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : IsTwoDualizableObject.HasAdjointChainOf Y Y₁ κ f) :
    IsTwoDualizableObject.HasAdjointChainOf Z Z₁ κ'
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) := by
  obtain ⟨g, υ, ν, rfl, h⟩ := h
  refine ⟨fun n => ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (g n),
    fun n => ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (υ n),
    fun n => ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (ν n), rfl, fun n => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h n
  have h1' := h1.map φ
  rw [hκ, hκ] at h1'
  exact ⟨h1', h2.map ψ, h3.map ψ⟩

end Cells

/-! ### The two notions -/

section Notions

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}

/-- A 3-dualizable object is 2-dualizable, by the same dual, evaluation and coevaluation. -/
theorem IsThreeDualizableObject.isTwoDualizableObject {x : (A.obj (1 : ℕ)).Obj}
    (h : IsThreeDualizableObject A x) : IsTwoDualizableObject A x := by
  obtain ⟨hA, x', ev, coev, h1, h2, h3⟩ := h
  exact ⟨hA, x', ev, coev, h1, h2.hasAdjointChain, h3.hasAdjointChain⟩

/-- A 3-dualizable object is an object of a symmetric monoidal (∞,3)-category. -/
theorem IsThreeDualizableObject.isSymmetricMonoidalComplete {x : (A.obj (1 : ℕ)).Obj}
    (h : IsThreeDualizableObject A x) : IsSymmetricMonoidalComplete A :=
  h.1

/-- A 2-dualizable object has a dual: as a 1-morphism of the bar construction it has a left
adjoint. -/
theorem IsTwoDualizableObject.exists_dual {x : (A.obj (1 : ℕ)).Obj}
    (h : IsTwoDualizableObject A x) :
    ∃ x', AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 1) x' (deloopingArrow A x) := by
  obtain ⟨-, x', ev, coev, ⟨η, ε, h1, -, -⟩, -⟩ := h
  exact ⟨x', h1.isAdjointPair⟩

/-- The evaluation and the coevaluation of a 2-dualizable object have left adjoints and right
adjoints, and these have left adjoints and right adjoints: there are a dual, an evaluation
`ev` and a coevaluation `coev` with 2-morphisms `ev^LL ⊣ ev^L ⊣ ev ⊣ ev^R ⊣ ev^RR` and
`coev^LL ⊣ coev^L ⊣ coev ⊣ coev^R ⊣ coev^RR`. -/
theorem IsTwoDualizableObject.exists_adjoints {x : (A.obj (1 : ℕ)).Obj}
    (h : IsTwoDualizableObject A x) :
    ∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
      IsTwoDualizableObject.IsDualityOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
        ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
      (∃ l' l r r', AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l' l ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l ev ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) ev r ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) r r') ∧
      ∃ l' l r r', AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l' l ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l coev ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) coev r ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) r r' := by
  obtain ⟨-, x', ev, coev, h1, h2, h3⟩ := h
  exact ⟨x', ev, coev, h1, h2.exists_left_left_right_right, h3.exists_left_left_right_right⟩

variable (A) in
/-- The unit object has a dual whose evaluation and coevaluation lie in chains of adjoints
with chains of adjoints through all units and counits, in every functor from `Γ` to 3-uple
simplicial spaces: all the data are identities. -/
theorem exists_hasAdjointChainOf_unit (u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (e : (A.obj (0 : ℕ)).Obj) :
    ∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
      IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x'
          (deloopingArrow A (NUpleSimplicialSpace.objMap (A.map u) e))
          ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
        IsTwoDualizableObject.HasAdjointChainOf ((deloopingSpace A).cells 2)
          ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) ev ∧
        IsTwoDualizableObject.HasAdjointChainOf ((deloopingSpace A).cells 2)
          ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) coev := by
  refine ⟨degenerateSimplex ((deloopingSpace A).cells 1) 1 (deloopingObj A e),
    (deloopingSpace A).cellId 1 (degenerateSimplex ((deloopingSpace A).cells 1) 1
      (deloopingObj A e)),
    (deloopingSpace A).cellId 1 (degenerateSimplex ((deloopingSpace A).cells 1) 1
      (deloopingObj A e)), ?_, hasAdjointChainOf_cellId _ _, hasAdjointChainOf_cellId _ _⟩
  rw [deloopingArrow_unit, cellArrow_cellId_one]
  exact isAdjointPairOf_degenerateSimplex (deloopingObj A e)

/-- The unit object of a symmetric monoidal (∞,3)-category is 3-dualizable: it is its own dual,
its evaluation and coevaluation are the identity 1-morphism of the unit, and all the units and
counits are identity 2-morphisms. -/
theorem isThreeDualizableObject_unit (hA : IsSymmetricMonoidalComplete A)
    (u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) (e : (A.obj (0 : ℕ)).Obj) :
    IsThreeDualizableObject A (NUpleSimplicialSpace.objMap (A.map u) e) :=
  let ⟨x', ev, coev, h1, h2, h3⟩ := exists_hasAdjointChainOf_unit A u e
  ⟨hA, x', ev, coev, h1.isDualityOf, h2, h3⟩

/-- The unit object of a symmetric monoidal (∞,3)-category is 2-dualizable. -/
theorem isTwoDualizableObject_unit (hA : IsSymmetricMonoidalComplete A) (u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (e : (A.obj (0 : ℕ)).Obj) :
    IsTwoDualizableObject A (NUpleSimplicialSpace.objMap (A.map u) e) :=
  (isThreeDualizableObject_unit hA u e).isTwoDualizableObject

/-- A natural transformation between symmetric monoidal (∞,3)-categories sends
2-dualizable objects to 2-dualizable objects. -/
theorem IsTwoDualizableObject.map {A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (hA' : IsSymmetricMonoidalComplete A') (F : A ⟶ A') {x : (A.obj (1 : ℕ)).Obj} (h : IsTwoDualizableObject A x) :
    IsTwoDualizableObject A' (NUpleSimplicialSpace.objMap (F.app (1 : ℕ)) x) := by
  obtain ⟨-, x', ev, coev, h1, h2, h3⟩ := h
  have h1' := h1.map (cellsMap 1 (deloopingSpaceMap F))
  rw [deloopingArrow_map, cellArrow_map, cellArrow_map] at h1'
  exact ⟨hA', _, _, _, h1', h2.map (cellsMap 2 (deloopingSpaceMap F)),
    h3.map (cellsMap 2 (deloopingSpaceMap F))⟩

/-- A natural transformation between symmetric monoidal (∞,3)-categories sends 3-dualizable
objects to 3-dualizable objects. -/
theorem IsThreeDualizableObject.map {A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (hA' : IsSymmetricMonoidalComplete A') (F : A ⟶ A') {x : (A.obj (1 : ℕ)).Obj} (h : IsThreeDualizableObject A x) :
    IsThreeDualizableObject A' (NUpleSimplicialSpace.objMap (F.app (1 : ℕ)) x) := by
  obtain ⟨-, x', ev, coev, h1, h2, h3⟩ := h
  have h1' := h1.map (cellsMap 1 (deloopingSpaceMap F))
  rw [deloopingArrow_map, cellArrow_map, cellArrow_map] at h1'
  exact ⟨hA', _, _, _, h1',
    h2.map (cellsMap 2 (deloopingSpaceMap F)) (cellsMap 3 (deloopingSpaceMap F))
      (cellArrow_map 2 (deloopingSpaceMap F)),
    h3.map (cellsMap 2 (deloopingSpaceMap F)) (cellsMap 3 (deloopingSpaceMap F))
      (cellArrow_map 2 (deloopingSpaceMap F))⟩

end Notions

/-! ### Preordered commutative monoids -/

section Thin
variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- Regarding a preordered commutative monoid `M` as a symmetric monoidal 3-category with only
identity 2-morphisms and 3-morphisms does not change the 1-morphisms and the 2-morphisms of its
bar construction: they are those of the double nerve of `M`, the elements of `M` composed by
multiplication and the inequalities between them. -/
noncomputable def cellsOneDeloopingOrderedGammaExtensionIso :
    (deloopingSpace ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)).cells 1 ≅
      monoidNerve M :=
  cellsOneDeloopingExtensionIso (n := 1) (orderedGamma M ⋙ extensionFunctor 1) ≪≫
    cellsOneDeloopingExtensionIso (n := 0) (orderedGamma M) ≪≫
    cellsMapIso 1 (deloopingSpaceOrderedGammaIso M) ≪≫ cellsOneIso (monoidNerve M)

/-- The object of an element `x`, as a 1-morphism of the bar construction, is the 1-morphism
`x` of the double nerve. -/
theorem cellsOneDeloopingOrderedGammaExtensionIso_hom_deloopingArrow (x : M) :
    (((cellsOneDeloopingOrderedGammaExtensionIso M).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (deloopingArrow ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
        (orderedGamma.object x)) = monoidNerve.arrow x :=
  rfl

/-- An object `x` of a preordered commutative monoid, regarded as a symmetric monoidal
3-category, has a dual exactly when some `y` satisfies `1 ≤ y * x` and `x * y ≤ 1`. -/
theorem exists_isAdjointPair_deloopingArrow_orderedGamma_iff (x : M) :
    (∃ x', AdmitsAdjoints.IsAdjointPair
      ((deloopingSpace ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)).cells 1) x'
      (deloopingArrow ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
        (orderedGamma.object x))) ↔ ∃ y : M, 1 ≤ y * x ∧ x * y ≤ 1 := by
  constructor
  · rintro ⟨x', h⟩
    have h' := h.map (cellsOneDeloopingOrderedGammaExtensionIso M).hom
    rw [cellsOneDeloopingOrderedGammaExtensionIso_hom_deloopingArrow,
      isAdjointPair_monoidNerve_iff, monoidNerve.chain_arrow] at h'
    exact ⟨_, h'⟩
  · rintro ⟨y, hy⟩
    have h := ((isAdjointPair_arrow_iff y x).2 hy).map
      (cellsOneDeloopingOrderedGammaExtensionIso M).inv
    exact ⟨_, h⟩

end Thin

section ThinPartial

variable (M : Type u) [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- In the double nerve of a partially ordered commutative monoid the unit and the counit of
an adjunction are identity 2-morphisms: the two composites of the adjoint 1-morphisms are
equal to the identity. -/
theorem eq_id_of_isAdjunctionCellOf_monoidNerve {ω : (((monoidNerve M) _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow ((monoidNerve M) _⦋1⦌)}
    (h : IsTwoDualizableObject.IsAdjunctionCellOf (monoidNerve M) ω η ε) :
    η = HoArrow.id (edgeOf (monoidNerve M) ω 1 1) ∧
      ε = HoArrow.id (edgeOf (monoidNerve M) ω 2 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (isAdjunctionCell_monoidNerve_iff ω).1
    ((isAdjunctionCell_iff_exists_isAdjunctionCellOf ω).2 ⟨η, ε, h⟩)
  obtain ⟨e1, e2, e3, e4⟩ := h.ends
  have e13 := (monoidNerve.chain ω).apply_mul_apply (i := 1) (j := 2) (l := 3) (by decide)
    (by decide)
  have e02 := (monoidNerve.chain ω).apply_mul_apply (i := 0) (j := 1) (l := 2) (by decide)
    (by decide)
  have hl : (monoidNerve.chain ω).1 1 2 * (monoidNerve.chain ω).1 2 3 = 1 := by
    refine le_antisymm ?_ h1
    rw [mul_comm, le_antisymm h4 h5]
    exact h2
  constructor
  · refine HoArrow.ext_order (congrArg orderNerve.pt e1) ?_
    refine (congrArg orderNerve.pt e2).trans ?_
    refine MonoidChain.ext_one ?_
    change ((monoidNerve.chain ω).edge 1 3).1 0 1 = ((monoidNerve.chain ω).edge 1 1).1 0 1
    rw [MonoidChain.edge_apply _ (by decide), MonoidChain.edge_apply _ (by decide), ← e13, hl,
      MonoidChain.apply_self]
  · refine HoArrow.ext_order ?_ (congrArg orderNerve.pt e4)
    refine (congrArg orderNerve.pt e3).trans ?_
    refine MonoidChain.ext_one ?_
    change ((monoidNerve.chain ω).edge 0 2).1 0 1 = ((monoidNerve.chain ω).edge 2 2).1 0 1
    rw [MonoidChain.edge_apply _ (by decide), MonoidChain.edge_apply _ (by decide), ← e02,
      MonoidChain.apply_self, le_antisymm h7 h6, mul_comm]
    exact hl

/-- A partially ordered commutative monoid, regarded as a 3-category with only identity
2-morphisms and 3-morphisms, is a symmetric monoidal complete 3-fold Segal space. -/
theorem isSymmetricMonoidalComplete_orderedGamma_extension_extension :
    IsSymmetricMonoidalComplete ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) :=
  ((GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff M).2
    fun _ _ => le_antisymm).comp_extensionFunctor.comp_extensionFunctor

/-- In a partially ordered commutative monoid, regarded as a symmetric monoidal 3-category with
only identity 2-morphisms and 3-morphisms, the 3-dualizable objects are the invertible
elements: the dual is the inverse, and the evaluation, the coevaluation and all units and
counits are identities. -/
theorem isThreeDualizableObject_orderedGamma_iff (x : M) :
    IsThreeDualizableObject ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) ↔ IsUnit x := by
  constructor
  · intro h
    obtain ⟨y, h1, h2⟩ := (exists_isAdjointPair_deloopingArrow_orderedGamma_iff M x).1
      h.isTwoDualizableObject.exists_dual
    exact IsUnit.of_mul_eq_one y (le_antisymm h2 (h1.trans (mul_comm y x).le))
  · intro hx
    obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.1 hx
    obtain ⟨η, ε, ω, hω, hl, hr⟩ := (isAdjointPair_iff_exists_isAdjointPairOf _ _).1
      ((isAdjointPair_arrow_iff y x).2 ⟨hyx.symm.le, hxy.le⟩)
    obtain ⟨rfl, rfl⟩ := eq_id_of_isAdjunctionCellOf_monoidNerve M hω
    have h := IsTwoDualizableObject.IsAdjointPairOf.map
      (cellsOneDeloopingOrderedGammaExtensionIso M).inv ⟨ω, hω, hl, hr⟩
    rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow] at h
    refine ⟨isSymmetricMonoidalComplete_orderedGamma_extension_extension M,
      (((cellsOneDeloopingOrderedGammaExtensionIso M).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app
        (op ⦋0⦌) (monoidNerve.arrow y),
      NUpleSimplicialSpace.cellId 1 _
        ((((cellsOneDeloopingOrderedGammaExtensionIso M).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app
          (op ⦋0⦌) (edgeOf (monoidNerve M) ω 2 2)),
      NUpleSimplicialSpace.cellId 1 _
        ((((cellsOneDeloopingOrderedGammaExtensionIso M).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app
          (op ⦋0⦌) (edgeOf (monoidNerve M) ω 1 1)), ?_,
      hasAdjointChainOf_cellId _ _, hasAdjointChainOf_cellId _ _⟩
    refine IsTwoDualizableObject.IsAdjointPairOf.isDualityOf ?_
    rw [cellArrow_cellId_one, cellArrow_cellId_one]
    exact h

/-- In the same symmetric monoidal 3-category the 2-dualizable objects are the invertible
elements as well. -/
theorem isTwoDualizableObject_orderedGamma_iff (x : M) :
    IsTwoDualizableObject ((orderedGamma M ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) ↔ IsUnit x := by
  constructor
  · intro h
    obtain ⟨y, h1, h2⟩ := (exists_isAdjointPair_deloopingArrow_orderedGamma_iff M x).1
      h.exists_dual
    exact IsUnit.of_mul_eq_one y (le_antisymm h2 (h1.trans (mul_comm y x).le))
  · intro hx
    exact ((isThreeDualizableObject_orderedGamma_iff M x).2 hx).isTwoDualizableObject

end ThinPartial

/-- Every integer is a 3-dualizable object of the ordered group of integers under addition,
regarded as a symmetric monoidal 3-category: the dual of `x` is `-x`. -/
theorem isThreeDualizableObject_orderedGamma_int (x : Multiplicative ℤ) :
    IsThreeDualizableObject
      ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) :=
  (isThreeDualizableObject_orderedGamma_iff _ x).2 (Group.isUnit x)

/-- Every integer is a 2-dualizable object of the ordered group of integers under addition. -/
theorem isTwoDualizableObject_orderedGamma_int (x : Multiplicative ℤ) :
    IsTwoDualizableObject
      ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) :=
  (isThreeDualizableObject_orderedGamma_int x).isTwoDualizableObject

/-- A natural number is a 2-dualizable object of the ordered monoid of natural numbers under
addition exactly when it is `0`, the unit. -/
theorem isTwoDualizableObject_orderedGamma_nat_iff (x : Multiplicative ℕ) :
    IsTwoDualizableObject
      ((orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) ↔ x = 1 := by
  rw [isTwoDualizableObject_orderedGamma_iff, isUnit_iff_eq_one]

/-- A natural number is a 3-dualizable object of the ordered monoid of natural numbers under
addition exactly when it is `0`, the unit. -/
theorem isThreeDualizableObject_orderedGamma_nat_iff (x : Multiplicative ℕ) :
    IsThreeDualizableObject
      ((orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object x) ↔ x = 1 := by
  rw [isThreeDualizableObject_orderedGamma_iff, isUnit_iff_eq_one]

/-- The natural number `1` is not a 2-dualizable object of the natural numbers under addition:
it has no dual. -/
theorem not_isTwoDualizableObject_orderedGamma_nat :
    ¬ IsTwoDualizableObject
      ((orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object (Multiplicative.ofAdd 1)) := fun h =>
  absurd (congrArg Multiplicative.toAdd ((isTwoDualizableObject_orderedGamma_nat_iff _).1 h))
    (by decide)

/-- The natural number `1` is not a 3-dualizable object of the natural numbers under
addition. -/
theorem not_isThreeDualizableObject_orderedGamma_nat :
    ¬ IsThreeDualizableObject
      ((orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (orderedGamma.object (Multiplicative.ofAdd 1)) := fun h =>
  not_isTwoDualizableObject_orderedGamma_nat h.isTwoDualizableObject

/-- Being 2-dualizable is a condition on the object: in one symmetric monoidal 3-category one
object can be 2-dualizable and another one not. -/
theorem not_forall_isTwoDualizableObject_of_isTwoDualizableObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x y : (A.obj (1 : ℕ)).Obj),
      IsTwoDualizableObject A x → IsTwoDualizableObject A y := fun h =>
  not_isTwoDualizableObject_orderedGamma_nat
    (h _ _ _ ((isTwoDualizableObject_orderedGamma_nat_iff 1).2 rfl))

/-- The conditions are on the evaluation and the coevaluation of the object and not on all
1-morphisms. The integers under addition are a symmetric monoidal 3-fold Segal space in which
every object is 3-dualizable, with identities as evaluation and coevaluation; but it is not a
2-dualizable symmetric monoidal 3-category, because its 1-morphism `0 ≤ 1` has no adjoint. -/
theorem isThreeDualizableObject_and_not_isTwoDualizableCategory_orderedGamma_int :
    IsSymmetricMonoidal
        ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) ∧
      (∀ x : Multiplicative ℤ, IsThreeDualizableObject
        ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
        (orderedGamma.object x)) ∧
      ¬ IsTwoDualizableCategory
        ((orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) :=
  ⟨isKDualizable_one_and_not_isTwoDualizableCategory_orderedGamma_int_extension.1,
    isThreeDualizableObject_orderedGamma_int,
    isKDualizable_one_and_not_isTwoDualizableCategory_orderedGamma_int_extension.2.2⟩

/-! ### A functor from `Γ` that is not a symmetric monoidal 3-category -/

section Chaotic

/-- The integers under addition with any two of them related, regarded as a 3-category with
only identity 2-morphisms and 3-morphisms, are not a symmetric monoidal 3-category: all
integers are isomorphic objects and they are not equal, so the 3-fold Segal space is not
complete. -/
theorem not_isSymmetricMonoidalComplete_orderedGamma_chaoticInt_extension_extension :
    ¬ IsSymmetricMonoidalComplete
      ((orderedGamma ChaoticInt ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) := fun h =>
  isSymmetricMonoidal_orderedGamma_chaoticInt_and_not_isCompleteNFoldSegal.2
    ((isCompleteNFoldSegal_extensionFunctor_obj_iff _).1
      ((isCompleteNFoldSegal_extensionFunctor_obj_iff _).1 (h.2 (1 : ℕ))))

/-- The ambient symmetric monoidal (∞,3)-category is part of the notion: in a functor from `Γ`
that is not complete, a dual with chains of adjoints through the evaluation, the coevaluation
and all units and counits, which the unit has, does not make an object 3-dualizable. -/
theorem not_forall_isThreeDualizableObject_of_hasAdjointChainOf :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
            ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
          IsTwoDualizableObject.HasAdjointChainOf ((deloopingSpace A).cells 2)
            ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) ev ∧
          IsTwoDualizableObject.HasAdjointChainOf ((deloopingSpace A).cells 2)
            ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) coev) →
        IsThreeDualizableObject A x := fun h =>
  not_isSymmetricMonoidalComplete_orderedGamma_chaoticInt_extension_extension
    (h ((orderedGamma ChaoticInt ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) _
      (exists_hasAdjointChainOf_unit _ unitZero
        (monoidNerve.point (MonoidChain.unit ChaoticInt 0)))).isSymmetricMonoidalComplete

/-- The ambient symmetric monoidal (∞,3)-category is part of being 2-dualizable: in a functor
from `Γ` that is not complete, the identities of the unit are a dual with chains of adjoints
through its evaluation and coevaluation, and the unit is not 2-dualizable. -/
theorem not_forall_isTwoDualizableObject_of_duality_data :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
            ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
          IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) ev ∧
          IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) coev) →
        IsTwoDualizableObject A x := fun h => by
  obtain ⟨x', ev, coev, h1, h2, h3⟩ := exists_hasAdjointChainOf_unit
    ((orderedGamma ChaoticInt ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) unitZero
    (monoidNerve.point (MonoidChain.unit ChaoticInt 0))
  exact not_isSymmetricMonoidalComplete_orderedGamma_chaoticInt_extension_extension
    (h _ _ ⟨x', ev, coev, h1, h2.hasAdjointChain, h3.hasAdjointChain⟩).1

end Chaotic

/-! ### The line and the zero space: a dual whose evaluation has no adjoint -/

section ZeroLine

/-- Regarding the category of the line and the zero space as a symmetric monoidal 3-category
with only identity 2-morphisms and 3-morphisms does not change the 1-morphisms and the
2-morphisms of its bar construction: they are those of the double nerve of the 2-category with
one object whose 1-morphisms are the line and the zero space, composed by the tensor product,
and whose 2-morphisms are the linear maps. -/
noncomputable def cellsOneDeloopingZeroLineGammaExtensionIso :
    (deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)).cells 1 ≅
      zeroLineNerve :=
  cellsOneDeloopingExtensionIso (n := 1) (zeroLineGamma ⋙ extensionFunctor 1) ≪≫
    cellsOneDeloopingExtensionIso (n := 0) zeroLineGamma ≪≫
    cellsMapIso 1 deloopingSpaceZeroLineGammaIso ≪≫ cellsOneIso zeroLineNerve

/-- The zero space, as a 1-morphism of the bar construction, is the 1-morphism of the double
nerve given by the zero space. -/
theorem cellsOneDeloopingZeroLineGammaExtensionIso_hom_deloopingArrow :
    ((cellsOneDeloopingZeroLineGammaExtensionIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (deloopingArrow ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
        (zeroLineNerve.zeroPoint 1)) = zeroLineNerve.zeroPoint 1 :=
  rfl

/-- Regarding an n-uple simplicial space with at least two indices in one dimension more, with
only identity morphisms in the new dimension, does not change its bisimplicial space of
1-morphisms and 2-morphisms. -/
noncomputable def cellsOneExtensionIso {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2)) :
    X.extension.cells 1 ≅ X.cells 1 :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    rfl)) (by
    intro a a' f
    rfl)

/-- The 2-morphisms and the 3-morphisms of the bar construction of the category of the line and
the zero space, regarded as a symmetric monoidal 3-category: the 2-morphisms are the linear
maps between the line and the zero space, and the only 3-morphisms are identities. -/
noncomputable def cellsTwoDeloopingZeroLineGammaExtensionIso :
    (deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)).cells 2 ≅
      (zeroLineRow 1 ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ :=
  cellsDeloopingIso ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) 1 Nat.one_pos ≪≫
    cellsOneExtensionIso (n := 0) ((zeroLineGamma ⋙ extensionFunctor 1).obj (1 : ℕ)) ≪≫
    cellsExtensionIso (zeroLineRow 1 ⋙ discrete)

/-- Whiskering with the isomorphism given by an equality of functors moves no point. -/
theorem isoWhiskerRight_op_eqToIso_hom_app_heq {C D : Type*} [Category C] [Category D]
    {G₁ G₂ : C ⥤ D} (E : G₁ = G₂) (F : Dᵒᵖ ⥤ SSet.{u}) (x : Cᵒᵖ) (k : SimplexCategoryᵒᵖ)
    (z : ((G₁.op ⋙ F).obj x).obj k) :
    HEq (((Functor.isoWhiskerRight (NatIso.op (eqToIso E)).symm F).hom.app x).app k z) z := by
  subst E
  simp

/-- The identification of the `(j + 1)`-morphisms of the bar construction of `A` with the
`j`-morphisms of `A⟨1⟩` moves no point. -/
theorem cellsDeloopingIso_hom_heq {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (j : ℕ)
    (hj : 0 < j) (a b k : SimplexCategoryᵒᵖ)
    (z : ((((deloopingSpace A).cells (j + 1)).obj a).obj b).obj k) :
    HEq ((((cellsDeloopingIso A j hj).hom.app a).app b).app k z) z :=
  isoWhiskerRight_op_eqToIso_hom_app_heq (cellIndexFunctor_succ_comp_unconsFunctor (n := n) j hj)
    ((prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A))
    ((prodOpEquiv SimplexCategory).inverse.obj (a, b)) k z

/-- The map of a functor to simplicial sets induced by an equality of objects moves no
point. -/
theorem heq_map_eqToHom {C : Type*} [Category C] (K : C ⥤ SSet.{u}) {x y : C} (p : x = y)
    (k : SimplexCategoryᵒᵖ) (z : (K.obj x).obj k) : HEq ((K.map (eqToHom p)).app k z) z := by
  subst p
  rw [eqToHom_refl, K.map_id]
  rfl

/-- The zero space is not a 2-dualizable object of the category of the line and the zero
space, regarded as a symmetric monoidal 3-category with only identity 2-morphisms and
3-morphisms. The coevaluation of any duality of the zero space goes from the line to the tensor
product of the dual with the zero space, which is the zero space; a right adjoint of it would
make the line and the zero space isomorphic, the only 2-morphisms being identities. -/
theorem not_isTwoDualizableObject_zeroLineGamma_zeroPoint :
    ¬ IsTwoDualizableObject ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
      (zeroLineNerve.zeroPoint 1) := by
  rintro ⟨-, x', ev, coev,
    ⟨η, ε, ⟨ω, hω, -, ⟨e', he', hes', het'⟩⟩, ⟨p, q, z, hp, hq, hηq, hpc⟩, -⟩, -, hcoev⟩
  obtain ⟨r, hr, -⟩ := hcoev.exists_right
  obtain ⟨hs, ht, -, -⟩ := hω.ends
  let B := deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
  let Ψ : B.cells 1 ⟶ zeroLineNerve := cellsOneDeloopingZeroLineGammaExtensionIso.hom
  let Φ : B.cells 2 ⟶ (zeroLineRow 1 ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ :=
    cellsTwoDeloopingZeroLineGammaExtensionIso.hom
  let c : (((B.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    (B.map (eqToHom (cellIndexFunctor_obj_succ 1 4)).op).app (op ⦋0⦌) coev
  have hp2 : p.src = edgeOf (B.cells 1) ω 1 1 :=
    hpc.endpoints.2.1.symm.trans (hηq.endpoints.2.1.trans hs)
  have hp3 : p.tgt = edgeSource ((B.cells 1) _⦋1⦌) c := hpc.endpoints.1
  have hq2 : q.src = edgeOf (B.cells 1) ω 1 3 := hηq.endpoints.1.symm.trans ht
  have hq3 : q.tgt = edgeTarget ((B.cells 1) _⦋1⦌) c :=
    hηq.endpoints.2.2.symm.trans hpc.endpoints.2.2
  have h23 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 2 3 =
      false := by
    have h9 := zeroLineNerve.isLine_eq_of_isIso (he'.map (Ψ.app (op ⦋1⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hes', het', ← edgeOf_map,
      zeroLineNerve.isLine_edgeOf _ (by decide)] at h9
    exact h9.symm
  have h13 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 1 3 =
      false := by
    rw [← zeroLineNerve.isLine_and_isLine _ (p := 1) (q := 2) (r := 3) (by decide) (by decide),
      h23, Bool.and_false]
  have h6 : ((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) coev =
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c := by
    have e1 := cellsDeloopingIso_hom_heq
      ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) 1 Nat.one_pos (op ⦋1⦌) (op ⦋0⦌)
      (op ⦋0⦌) coev
    have e2 : HEq c coev := by
      change HEq ((B.map (eqToHom (cellIndexFunctor_obj_succ 1 4)).op).app (op ⦋0⦌) coev) coev
      rw [eqToHom_op]
      exact heq_map_eqToHom B _ _ coev
    exact eq_of_heq (e1.trans e2.symm)
  have h5 := (hr.map Φ).isLine_of_const_zeroLineRow
  rw [h6] at h5
  have h0 : ((show MonoidChain (ZeroLineChain 1) 1 from
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c).1 0 1).val 0 0 = true :=
    (Eq.trans (congrArg (fun p => zeroLineNerve.isLine p 0 1)
        ((edgeSource_map (Ψ.app (op ⦋1⦌)) c).trans (congrArg _ hp3.symm)))
      ((zeroLineNerve.isLine_eq_of_isIso (hp.map (Ψ.app (op ⦋1⦌))) 0 1).symm.trans
        (congrArg (fun p => zeroLineNerve.isLine p 0 1)
          ((congrArg _ hp2).trans (edgeOf_map Ψ ω 1 1).symm)))).trans
      ((zeroLineNerve.isLine_edgeOf _ le_rfl).trans (zeroLineNerve.isLine_of_le _ le_rfl))
  have h1 : ((show MonoidChain (ZeroLineChain 1) 1 from
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c).1 0 1).val 1 1 = false :=
    (Eq.trans (congrArg (fun p => zeroLineNerve.isLine p 0 1)
        ((edgeTarget_map (Ψ.app (op ⦋1⦌)) c).trans (congrArg _ hq3.symm)))
      ((zeroLineNerve.isLine_eq_of_isIso (hq.map (Ψ.app (op ⦋1⦌))) 0 1).symm.trans
        (congrArg (fun p => zeroLineNerve.isLine p 0 1)
          ((congrArg _ hq2).trans (edgeOf_map Ψ ω 1 3).symm)))).trans
      ((zeroLineNerve.isLine_edgeOf _ (by decide)).trans h13)
  exact absurd ((h5 h0).symm.trans h1) (by decide)

/-- The category of the line and the zero space, regarded as a 2-category with only identity
2-morphisms, is a symmetric monoidal 2-category: its only isomorphisms are identities. -/
theorem isSymmetricMonoidalComplete_zeroLineGamma_extension :
    IsSymmetricMonoidalComplete (zeroLineGamma ⋙ extensionFunctor 1) :=
  (show IsSymmetricMonoidalComplete zeroLineGamma from
    ⟨isSymmetricMonoidal_zeroLineGamma, fun m =>
      (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
        (isCompleteSegalSpace_zeroLineRow m)⟩).comp_extensionFunctor

/-- The category of the line and the zero space, regarded as a 3-category with only identity
2-morphisms and 3-morphisms, is a symmetric monoidal 3-category. -/
theorem isSymmetricMonoidalComplete_zeroLineGamma_extension_extension :
    IsSymmetricMonoidalComplete ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) :=
  isSymmetricMonoidalComplete_zeroLineGamma_extension.comp_extensionFunctor

/-- The line is a 3-dualizable object of the category of the line and the zero space, regarded
as a symmetric monoidal 3-category with only identity 2-morphisms and 3-morphisms: it is the
unit object. -/
theorem isThreeDualizableObject_zeroLineGamma_of_isLine
    {x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌} (hx : zeroLineNerve.isLine x 0 1 = true) :
    IsThreeDualizableObject ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) x := by
  have h := isThreeDualizableObject_unit
    isSymmetricMonoidalComplete_zeroLineGamma_extension_extension unitZero
    (MonoidChain.unit (ZeroLineChain 0) 0)
  have hx' : NUpleSimplicialSpace.objMap
      (((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2).map unitZero)
      (MonoidChain.unit (ZeroLineChain 0) 0) = x := by
    refine zeroLineNerve.ext_one (Eq.trans ?_ hx.symm)
    change zeroLineNerve.isLine
      (MonoidChain.push unitZero.hom.toFun (MonoidChain.unit (ZeroLineChain 0) 0)) 0 1 = true
    rw [MonoidChain.push_unit]
    rfl
  rw [hx'] at h
  exact h

/-- The zero space has a dual in the category of the line and the zero space, with an
evaluation and a coevaluation: it is its own dual, and the two are zero maps between the line
and the zero space. -/
theorem exists_isAdjointPairOf_zeroLineGamma_zeroPoint :
    ∃ (x' : ((((deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙
        extensionFunctor 2)).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (ev coev : ((((deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙
        extensionFunctor 2)).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
      IsTwoDualizableObject.IsAdjointPairOf
        ((deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)).cells 1) x'
        (deloopingArrow ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)
          (zeroLineNerve.zeroPoint 1))
        ((deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)).cellArrow 1
          coev)
        ((deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2)).cellArrow 1
          ev) := by
  obtain ⟨η, ε, h⟩ := (isAdjointPair_iff_exists_isAdjointPairOf _ _).1
    isAdjointPair_zeroLineNerve_zeroPoint
  obtain ⟨a, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) η
  obtain ⟨b, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) ε
  have h' := h.map cellsOneDeloopingZeroLineGammaExtensionIso.inv
  rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge] at h'
  obtain ⟨coev, hcoev⟩ := NUpleSimplicialSpace.exists_cellArrow_eq_ofEdge 1
    (deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2))
    (((cellsOneDeloopingZeroLineGammaExtensionIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) a)
  obtain ⟨ev, hev⟩ := NUpleSimplicialSpace.exists_cellArrow_eq_ofEdge 1
    (deloopingSpace ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2))
    (((cellsOneDeloopingZeroLineGammaExtensionIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) b)
  refine ⟨((cellsOneDeloopingZeroLineGammaExtensionIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app
    (op ⦋0⦌) (zeroLineNerve.zeroPoint 1), ev, coev, ?_⟩
  rw [hcoev, hev]
  exact h'

/-- In the category of the line and the zero space, regarded as a symmetric monoidal
3-category with only identity 2-morphisms and 3-morphisms, an object is 2-dualizable exactly
when it is the line. -/
theorem isTwoDualizableObject_zeroLineGamma_iff (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) x ↔
      zeroLineNerve.isLine x 0 1 = true := by
  refine ⟨fun h => ?_, fun hx =>
    (isThreeDualizableObject_zeroLineGamma_of_isLine hx).isTwoDualizableObject⟩
  by_contra hx
  have hx' : x = zeroLineNerve.zeroPoint 1 := zeroLineNerve.ext_one (Bool.eq_false_iff.2 hx)
  rw [hx'] at h
  exact not_isTwoDualizableObject_zeroLineGamma_zeroPoint h

/-- In the same symmetric monoidal 3-category an object is 3-dualizable exactly when it is the
line. -/
theorem isThreeDualizableObject_zeroLineGamma_iff (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsThreeDualizableObject ((zeroLineGamma ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) x ↔
      zeroLineNerve.isLine x 0 1 = true :=
  ⟨fun h => (isTwoDualizableObject_zeroLineGamma_iff x).1 h.isTwoDualizableObject,
    isThreeDualizableObject_zeroLineGamma_of_isLine⟩

/-- A dual is not enough: an object with a dual, an evaluation and a coevaluation need not be
2-dualizable. -/
theorem not_forall_isTwoDualizableObject_of_isAdjointPairOf :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A →
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
          ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev)) →
        IsTwoDualizableObject A x := fun h =>
  not_isTwoDualizableObject_zeroLineGamma_zeroPoint
    (h _ _ isSymmetricMonoidalComplete_zeroLineGamma_extension_extension
      exists_isAdjointPairOf_zeroLineGamma_zeroPoint)

/-- Adjoints without end of some 2-morphisms are not enough: they are asked of the evaluation
and the coevaluation of a duality of the object. In the natural numbers under addition the
identity 2-morphisms lie in chains of adjoints, and `1` is not 2-dualizable. -/
theorem not_forall_isTwoDualizableObject_of_hasAdjointChain :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A →
      (∃ ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌,
        IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) ev ∧
          IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) coev) →
        IsTwoDualizableObject A x := fun h =>
  not_isTwoDualizableObject_orderedGamma_nat
    (h _ _ (isSymmetricMonoidalComplete_orderedGamma_extension_extension _) ⟨_, _,
      hasAdjointChain_degenerateSimplex (NUpleSimplicialSpace.cellObj 1 _ (deloopingArrow _
        (orderedGamma.object (Multiplicative.ofAdd 1)))),
      hasAdjointChain_degenerateSimplex (NUpleSimplicialSpace.cellObj 1 _ (deloopingArrow _
        (orderedGamma.object (Multiplicative.ofAdd 1))))⟩)

/-- A dual is not enough for a 3-dualizable object of a symmetric monoidal (∞,3)-category
either. -/
theorem not_forall_isThreeDualizableObject_of_isAdjointPairOf :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A →
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
          ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev)) →
        IsThreeDualizableObject A x := fun h =>
  not_isTwoDualizableObject_zeroLineGamma_zeroPoint
    (h _ _ isSymmetricMonoidalComplete_zeroLineGamma_extension_extension
      exists_isAdjointPairOf_zeroLineGamma_zeroPoint).isTwoDualizableObject

end ZeroLine

/-! ### A 2-category in which a 2-dualizable object is not 3-dualizable -/

section ZeroSquare

/-- In the 2-category with the two objects `1` and `Z`, regarded as a symmetric monoidal
3-category with only identity 3-morphisms, the object `Z` is 2-dualizable: it is its own dual,
and its evaluation and its coevaluation lie in chains of adjoints without end, as every
1-morphism of this 2-category does. -/
theorem isTwoDualizableObject_zeroSquareGamma_object_false :
    IsTwoDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2)
      (zeroSquareGamma.object false) := by
  obtain ⟨x', ev, coev, evR, u, v, h1, h2, h3, -⟩ := zeroSquareGamma.exists_dual_adjoints
  exact ⟨isSymmetricMonoidalComplete_zeroSquareGamma.comp_extensionFunctor,
    x', ev, coev, h1.isDualityOf, h2, h3⟩

/-- The object `Z` is not 3-dualizable. Whatever the dual, the evaluation goes from `Z` to the
unit, so the counit of an adjunction between the evaluation and a right adjoint goes from a
1-morphism of the unit with truth value `false` to the identity of the unit; it is not
invertible, and among identity 3-morphisms it has no right adjoint, while the counits of a
3-dualizable object have one. -/
theorem not_isThreeDualizableObject_zeroSquareGamma_object_false :
    ¬ IsThreeDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2)
      (zeroSquareGamma.object false) := by
  rintro ⟨-, x', ev, coev, h1, h2, -⟩
  obtain ⟨r, υ, ν, hr, -, -, b, -, hb⟩ := h2.exists_right
  exact zeroSquareGamma.not_exists_counit_adjoint ⟨x', ev, coev, r, υ, ν, h1, hr, b, hb⟩

/-- Adjoints without end of a unit and a counit do not make them invertible. In the bar
construction of the 2-category the object `Z` is left adjoint to itself without end, and the
units and the counits of these adjunctions, a coevaluation and an evaluation, lie in chains of
adjoints; but no evaluation of `Z` is invertible. -/
theorem hasAdjointChainOf_zeroSquareGamma_object_false :
    IsTwoDualizableObject.HasAdjointChainOf
        ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1)
        ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2)
        ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1)
        (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false)) ∧
      ∀ x' ev coev, IsTwoDualizableObject.IsDualityOf
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) x'
          (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false))
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 coev)
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 ev) →
        ¬ ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 ev).IsIso := by
  constructor
  · obtain ⟨η, ε, h⟩ := (isAdjointPair_iff_exists_isAdjointPairOf _ _).1
      isAdjointPair_zeroLineNerve_zeroPoint
    obtain ⟨a, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
      (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) η
    obtain ⟨b, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
      (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) ε
    have h' := h.map zeroSquareCellsOneIso.inv
    rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge] at h'
    obtain ⟨coev, hcoev⟩ := zeroSquareGamma.exists_cellArrow_eq_ofEdge 1
      (((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) a)
    obtain ⟨ev, hev⟩ := zeroSquareGamma.exists_cellArrow_eq_ofEdge 1
      (((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) b)
    rw [← hcoev, ← hev] at h'
    have hx : deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2)
        (zeroSquareGamma.object false) =
        ((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (zeroLineNerve.zeroPoint 1) := by
      rw [← zeroSquareCellsOneIso_hom_deloopingArrow]
      exact (congrArg (fun t : (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1 ⟶
          (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1 =>
        ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false)))
        zeroSquareCellsOneIso.hom_inv_id).symm
    exact ⟨fun _ => _, fun _ => coev, fun _ => ev, hx.symm, fun _ => ⟨h'.isDualityOf,
      zeroSquareGamma.hasAdjointChain coev, zeroSquareGamma.hasAdjointChain ev⟩⟩
  · rintro x' ev coev ⟨η, ε, ⟨ω, hω, -, ⟨e', he', hes', het'⟩⟩, -, hε⟩ hiso
    obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hT1, hT2, -, -, hs, ht, -⟩ := hω
    obtain ⟨⟨p, hp, hps, hpt⟩, q, hq, hqs, hqt⟩ := hε.exists_isIso_ends
    let Ψ := zeroSquareCellsOneIso.hom
    have k : ∀ {w : HoArrow
        (((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) _⦋1⦌)}, w.IsIso →
        zeroLineNerve.isLine (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) w.src) 0 1 =
          zeroLineNerve.isLine (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) w.tgt) 0 1 :=
      fun {w} hw => zeroLineNerve.isLine_eq_of_isIso (hw.map (Ψ.app (op ⦋1⦌))) 0 1
    have h1 := (k hp).trans ((congrArg (fun c => zeroLineNerve.isLine
      (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c) 0 1) hpt).trans ((k hiso).trans
      ((congrArg (fun c => zeroLineNerve.isLine
      (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c) 0 1) hqt.symm).trans (k hq).symm)))
    rw [hps, hqs, hs, ht, ← edgeOf_map, ← edgeOf_map,
      zeroLineNerve.isLine_edgeOf _ (by decide), zeroLineNerve.isLine_edgeOf _ le_rfl,
      zeroLineNerve.isLine_of_le _ le_rfl] at h1
    have h2 := k he'
    rw [hes', het', zeroSquareCellsOneIso_hom_deloopingArrow, ← edgeOf_map,
      zeroLineNerve.isLine_edgeOf _ (by decide)] at h2
    have h3 := zeroLineNerve.isLine_eq_of_isIso
      ((show T.IsIso from ⟨⟨T', hT1⟩, ⟨T', hT2⟩⟩).map (Ψ.app (op ⦋2⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hTs, hTt, ← triangleOf_map, ← triangleOf_map,
      zeroLineNerve.isLine_triangleOf_zero_one _ 2 (by decide),
      zeroLineNerve.isLine_triangleOf_zero_one _ 4 (by decide)] at h3
    rw [← zeroLineNerve.isLine_and_isLine _ (p := 0) (q := 1) (r := 2) (by decide) (by decide),
      h3, ← h2, show zeroLineNerve.isLine (zeroLineNerve.zeroPoint 1) 0 1 = false from rfl] at h1
    exact Bool.noConfusion h1

/-- The unit of the 2-category is 3-dualizable. -/
theorem isThreeDualizableObject_zeroSquareGamma_object_true :
    IsThreeDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2)
      (zeroSquareGamma.object true) := by
  have h := isThreeDualizableObject_unit
    (A := zeroSquareGamma ⋙ extensionFunctor 2)
    isSymmetricMonoidalComplete_zeroSquareGamma.comp_extensionFunctor unitZero
    (MonoidChain.unit (ZeroLineSquare 0 0) 0)
  have hx : NUpleSimplicialSpace.objMap ((zeroSquareGamma ⋙ extensionFunctor 2).map unitZero)
      (MonoidChain.unit (ZeroLineSquare 0 0) 0) = zeroSquareGamma.object true := by
    change MonoidChain.push unitZero.hom.toFun (MonoidChain.unit (ZeroLineSquare 0 0) 0) = _
    rw [MonoidChain.push_unit]
    exact zeroSquareNerve.ext_val (by decide)
  rw [hx] at h
  exact h

/-- In the 2-category with the two objects `1` and `Z` both objects are 2-dualizable. -/
theorem isTwoDualizableObject_zeroSquareGamma_object (x : Bool) :
    IsTwoDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object x) := by
  cases x
  · exact isTwoDualizableObject_zeroSquareGamma_object_false
  · exact isThreeDualizableObject_zeroSquareGamma_object_true.isTwoDualizableObject

/-- In the 2-category with the two objects `1` and `Z` only the unit is 3-dualizable. -/
theorem isThreeDualizableObject_zeroSquareGamma_object_iff (x : Bool) :
    IsThreeDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object x) ↔
      x = true := by
  cases x
  · exact ⟨fun h => absurd h not_isThreeDualizableObject_zeroSquareGamma_object_false,
      fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => isThreeDualizableObject_zeroSquareGamma_object_true⟩

/-- The chains of adjoints of the units and the counits are not consequences of the chains of
the evaluation and the coevaluation: a 2-dualizable object of a symmetric monoidal 3-category
need not be 3-dualizable. -/
theorem not_forall_isThreeDualizableObject_of_isTwoDualizableObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A → IsTwoDualizableObject A x →
        IsThreeDualizableObject A x := fun h =>
  not_isThreeDualizableObject_zeroSquareGamma_object_false
    (h _ _ isSymmetricMonoidalComplete_zeroSquareGamma.comp_extensionFunctor
      isTwoDualizableObject_zeroSquareGamma_object_false)

/-- In the space of `m`-tuples of the 2-category of the unit and the object `Z`, regarded with
identity 3-morphisms, equivalent objects are equal. -/
theorem zeroSquareSpace.eq_of_isEquivalentObj_extension {m : ℕ}
    {a b : ((zeroSquareGamma ⋙ extensionFunctor 2).obj m).Obj}
    (h : IsEquivalentObj ((zeroSquareGamma ⋙ extensionFunctor 2).obj m) a b) : a = b :=
  congrArg (π₀DiscreteEquiv (MonoidChain (ZeroLineSquare 0 0) m))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isSymmetricMonoidalComplete_zeroSquareGamma.comp_extensionFunctor.2 m) a b).1 h)

/-- The object `Z` is not invertible in the 3-category with only identity 3-morphisms: its
product with any object is `Z`, which is not the unit. -/
theorem not_isInvertibleObj_zeroSquareGamma_extension_object_false :
    ¬ IsInvertibleObj (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false) := by
  rintro ⟨y, p, e, h0, -, hf⟩
  have h0' := zeroSquareSpace.eq_of_isEquivalentObj_extension h0
  have hf' := zeroSquareSpace.eq_of_isEquivalentObj_extension hf
  let c : MonoidChain (ZeroLineSquare 0 0) 2 := p
  let d : MonoidChain (ZeroLineSquare 0 0) 0 := e
  have k0 : (c.1 0 1).val 0 0 0 0 = false :=
    (congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0)
      (MonoidChain.push_segalMorphism (0 : Fin 2) c)).symm.trans
      (congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => (c.1 0 1).val 0 0 0 0) h0')
  have e1 : (MonoidChain.push TensorCat.foldMorphism.hom.toFun c).1 0 1 = c.1 0 1 * c.1 1 2 := by
    refine (MonoidChain.push_step TensorCat.foldMorphism.hom.toFun c (0 : Fin 1)).trans ?_
    rw [Fin.prod_univ_two]
    rfl
  have e2 : (MonoidChain.push TensorCat.unitMorphism.hom.toFun d).1 0 1 = 1 :=
    (MonoidChain.push_step TensorCat.unitMorphism.hom.toFun d (0 : Fin 1)).trans
      (Fin.prod_univ_zero _)
  have kf : ((c.1 0 1).val 0 0 0 0 && (c.1 1 2).val 0 0 0 0) = true :=
    ((congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0) e1).symm.trans
      (congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => (c.1 0 1).val 0 0 0 0) hf')).trans
      (congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0) e2)
  rw [k0] at kf
  exact Bool.noConfusion kf

/-- A 2-dualizable object need not be invertible: in a symmetric monoidal complete 3-fold Segal
space, the object `Z` is 2-dualizable, is not invertible and is not 3-dualizable. -/
theorem isTwoDualizableObject_and_not_isInvertibleObj_zeroSquareGamma :
    IsSymmetricMonoidalComplete (zeroSquareGamma ⋙ extensionFunctor 2) ∧
      IsTwoDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2)
        (zeroSquareGamma.object false) ∧
      ¬ IsInvertibleObj (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false) ∧
      ¬ IsThreeDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2)
        (zeroSquareGamma.object false) :=
  ⟨isSymmetricMonoidalComplete_zeroSquareGamma.comp_extensionFunctor,
    isTwoDualizableObject_zeroSquareGamma_object_false,
    not_isInvertibleObj_zeroSquareGamma_extension_object_false,
    not_isThreeDualizableObject_zeroSquareGamma_object_false⟩

end ZeroSquare

/-! ### Fully dualizable objects of a symmetric monoidal 2-category -/

section Link

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)

/-- Regarding a symmetric monoidal 2-category as a 3-category with only identity 3-morphisms
does not change the bisimplicial space of 2-morphisms and 3-morphisms of its bar
construction. -/
noncomputable def cellsTwoDeloopingExtensionIso :
    (deloopingSpace (A ⋙ extensionFunctor 2)).cells 2 ≅ (deloopingSpace A).cells 2 :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    rfl)) (by
    intro a a' f
    rfl)

/-- An object is the same 1-morphism of the bar construction, whether or not identity
3-morphisms are added. -/
theorem deloopingArrow_extension (x : (A.obj (1 : ℕ)).Obj) :
    (((cellsOneDeloopingExtensionIso (n := 1) A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (deloopingArrow (A ⋙ extensionFunctor 2) x) = deloopingArrow A x :=
  rfl

/-- A 2-morphism of the bar construction gives the same arrow between 1-morphisms, whether or
not identity 3-morphisms are added. -/
theorem cellArrow_extension
    (c : ((((deloopingSpace (A ⋙ extensionFunctor 2)).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ((deloopingSpace (A ⋙ extensionFunctor 2)).cellArrow 1 c).map
        ((cellsOneDeloopingExtensionIso (n := 1) A).hom.app (op ⦋1⦌)) =
      (deloopingSpace A).cellArrow 1
        ((((cellsTwoDeloopingExtensionIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c) := by
  refine (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge ?_)
  have e1 : HEq (((deloopingSpace (A ⋙ extensionFunctor 2)).map
      (eqToHom (cellIndexFunctor_obj_succ 1 4)).op).app (op ⦋0⦌) c) c := by
    rw [eqToHom_op]
    exact heq_map_eqToHom (deloopingSpace (A ⋙ extensionFunctor 2)) _ _ c
  have e2 : HEq (((deloopingSpace A).map
      (eqToHom (cellIndexFunctor_obj_succ 1 3)).op).app (op ⦋0⦌)
        ((((cellsTwoDeloopingExtensionIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c))
      ((((cellsTwoDeloopingExtensionIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c) := by
    rw [eqToHom_op]
    exact heq_map_eqToHom (deloopingSpace A) _ _ _
  exact eq_of_heq (e1.trans e2.symm)

/-- The same for the inverse identification. -/
theorem cellArrow_extension_inv (c : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ((deloopingSpace A).cellArrow 1 c).map
        ((cellsOneDeloopingExtensionIso (n := 1) A).inv.app (op ⦋1⦌)) =
      (deloopingSpace (A ⋙ extensionFunctor 2)).cellArrow 1
        ((((cellsTwoDeloopingExtensionIso A).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c) := by
  refine (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge ?_)
  have e1 : HEq (((deloopingSpace A).map
      (eqToHom (cellIndexFunctor_obj_succ 1 3)).op).app (op ⦋0⦌) c) c := by
    rw [eqToHom_op]
    exact heq_map_eqToHom (deloopingSpace A) _ _ c
  have e2 : HEq (((deloopingSpace (A ⋙ extensionFunctor 2)).map
      (eqToHom (cellIndexFunctor_obj_succ 1 4)).op).app (op ⦋0⦌)
        ((((cellsTwoDeloopingExtensionIso A).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c))
      ((((cellsTwoDeloopingExtensionIso A).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c) := by
    rw [eqToHom_op]
    exact heq_map_eqToHom (deloopingSpace (A ⋙ extensionFunctor 2)) _ _ _
  exact eq_of_heq (e1.trans e2.symm)

/-- An object of a symmetric monoidal 2-category is fully dualizable exactly when it is a
2-dualizable object of the same 2-category regarded as a symmetric monoidal 3-category with
only identity 3-morphisms: the two notions ask the same of the dual, the evaluation and the
coevaluation. -/
theorem isFullyDualizableObject_iff_isTwoDualizableObject_extension
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    IsFullyDualizableObject A x ↔ IsTwoDualizableObject (A ⋙ extensionFunctor 2) x := by
  constructor
  · rintro ⟨-, x', ev, coev, h1, h2, h3⟩
    have h1' := h1.map (cellsOneDeloopingExtensionIso (n := 1) A).inv
    rw [cellArrow_extension_inv, cellArrow_extension_inv] at h1'
    exact ⟨hA.comp_extensionFunctor, _, _, _, h1', h2.map (cellsTwoDeloopingExtensionIso A).inv,
      h3.map (cellsTwoDeloopingExtensionIso A).inv⟩
  · rintro ⟨-, x', ev, coev, h1, h2, h3⟩
    have h1' := h1.map (cellsOneDeloopingExtensionIso (n := 1) A).hom
    rw [cellArrow_extension, cellArrow_extension, deloopingArrow_extension] at h1'
    exact ⟨hA, _, _, _, h1', h2.map (cellsTwoDeloopingExtensionIso A).hom,
      h3.map (cellsTwoDeloopingExtensionIso A).hom⟩

end Link

/-- The ambient symmetric monoidal (∞,2)-category is part of being fully dualizable: the
integers with any two of them related, regarded as a 2-category, are not complete, and there
the unit, with identities as dual, evaluation and coevaluation, is not fully dualizable. -/
theorem not_forall_isFullyDualizableObject_of_duality_data :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (x : (A.obj (1 : ℕ)).Obj),
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
            ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
          IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) ev ∧
          IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) coev) →
        IsFullyDualizableObject A x := fun h => by
  obtain ⟨x', ev, coev, h1, h2, h3⟩ := exists_hasAdjointChainOf_unit
    ((orderedGamma ChaoticInt ⋙ extensionFunctor 1) ⋙ extensionFunctor 2) unitZero
    (monoidNerve.point (MonoidChain.unit ChaoticInt 0))
  have h1' := h1.map (cellsOneDeloopingExtensionIso (n := 1)
    (orderedGamma ChaoticInt ⋙ extensionFunctor 1)).hom
  rw [cellArrow_extension, cellArrow_extension] at h1'
  exact not_isSymmetricMonoidalComplete_orderedGamma_chaoticInt_extension_extension
    (h (orderedGamma ChaoticInt ⋙ extensionFunctor 1)
      (NUpleSimplicialSpace.objMap ((orderedGamma ChaoticInt ⋙ extensionFunctor 1).map unitZero)
        (monoidNerve.point (MonoidChain.unit ChaoticInt 0)))
      ⟨_, _, _, h1', h2.hasAdjointChain.map (cellsTwoDeloopingExtensionIso _).hom,
      h3.hasAdjointChain.map (cellsTwoDeloopingExtensionIso _).hom⟩).1.comp_extensionFunctor

/-! ### The dual, the adjoints, the unit and functors -/

section Notion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}

/-- A fully dualizable object has a dual: as a 1-morphism of the bar construction it has a
left adjoint. -/
theorem IsFullyDualizableObject.exists_dual {x : (A.obj (1 : ℕ)).Obj}
    (h : IsFullyDualizableObject A x) :
    ∃ x', AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 1) x' (deloopingArrow A x) := by
  obtain ⟨-, x', ev, coev, ⟨η, ε, h1, -, -⟩, -⟩ := h
  exact ⟨x', h1.isAdjointPair⟩

/-- The evaluation and the coevaluation of a fully dualizable object have left adjoints and
right adjoints, and these have left adjoints and right adjoints: there are a dual, an
evaluation `ev` and a coevaluation `coev` with 1-morphisms `ev^LL ⊣ ev^L ⊣ ev ⊣ ev^R ⊣ ev^RR`
and `coev^LL ⊣ coev^L ⊣ coev ⊣ coev^R ⊣ coev^RR`. -/
theorem IsFullyDualizableObject.exists_adjoints {x : (A.obj (1 : ℕ)).Obj}
    (h : IsFullyDualizableObject A x) :
    ∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
      IsTwoDualizableObject.IsDualityOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
        ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
      (∃ l' l r r', AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l' l ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l ev ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) ev r ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) r r') ∧
      ∃ l' l r r', AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l' l ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) l coev ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) coev r ∧
        AdmitsAdjoints.IsAdjointPair ((deloopingSpace A).cells 2) r r' := by
  obtain ⟨-, x', ev, coev, h1, h2, h3⟩ := h
  exact ⟨x', ev, coev, h1, h2.exists_left_left_right_right, h3.exists_left_left_right_right⟩

/-- The unit object of a symmetric monoidal (∞,2)-category is fully dualizable: it is its own
dual, and its evaluation and coevaluation are the identity 1-morphism of the unit. -/
theorem isFullyDualizableObject_unit (hA : IsSymmetricMonoidalComplete A) (u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ))
    (e : (A.obj (0 : ℕ)).Obj) :
    IsFullyDualizableObject A (NUpleSimplicialSpace.objMap (A.map u) e) :=
  (isFullyDualizableObject_iff_isTwoDualizableObject_extension A hA _).2
    (isTwoDualizableObject_unit hA.comp_extensionFunctor u e)

/-- A natural transformation between symmetric monoidal (∞,2)-categories sends
fully dualizable objects to fully dualizable objects. -/
theorem IsFullyDualizableObject.map {A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    (hA' : IsSymmetricMonoidalComplete A') (F : A ⟶ A') {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizableObject A x) :
    IsFullyDualizableObject A' (NUpleSimplicialSpace.objMap (F.app (1 : ℕ)) x) := by
  obtain ⟨-, x', ev, coev, h1, h2, h3⟩ := h
  have h1' := h1.map (cellsMap 1 (deloopingSpaceMap F))
  rw [deloopingArrow_map, cellArrow_map, cellArrow_map] at h1'
  exact ⟨hA', _, _, _, h1', h2.map (cellsMap 2 (deloopingSpaceMap F)),
    h3.map (cellsMap 2 (deloopingSpaceMap F))⟩

end Notion

/-! ### Partially ordered commutative monoids -/

section ThinPartial

variable (M : Type u) [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- In a partially ordered commutative monoid, regarded as a symmetric monoidal 2-category with
only identity 2-morphisms, the fully dualizable objects are the invertible elements: the dual
is the inverse, and the evaluation and the coevaluation are identities. -/
theorem isFullyDualizableObject_orderedGamma_iff (x : M) :
    IsFullyDualizableObject (orderedGamma M ⋙ extensionFunctor 1) (orderedGamma.object x) ↔
      IsUnit x :=
  (isFullyDualizableObject_iff_isTwoDualizableObject_extension _
      ((GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff M).2
        fun _ _ => le_antisymm).comp_extensionFunctor _).trans
    (isTwoDualizableObject_orderedGamma_iff M x)

end ThinPartial

/-- Every integer is a fully dualizable object of the ordered group of integers under
addition, regarded as a symmetric monoidal 2-category: the dual of `x` is `-x`. -/
theorem isFullyDualizableObject_orderedGamma_int (x : Multiplicative ℤ) :
    IsFullyDualizableObject (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1)
      (orderedGamma.object x) :=
  (isFullyDualizableObject_orderedGamma_iff _ x).2 (Group.isUnit x)

/-- The integers under addition are symmetric monoidal, so the objects of the source, in a
symmetric monoidal 2-category, are among those of the notion. -/
theorem isSymmetricMonoidal_and_isFullyDualizableObject_orderedGamma_int :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) ∧
      ∀ x : Multiplicative ℤ, IsFullyDualizableObject
        (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) (orderedGamma.object x) :=
  ⟨isSymmetricMonoidal_comp_extensionFunctor_succ (n := 0) (isSymmetricMonoidal_orderedGamma _),
    isFullyDualizableObject_orderedGamma_int⟩

/-- A natural number is a fully dualizable object of the ordered monoid of natural numbers
under addition exactly when it is `0`, the unit. -/
theorem isFullyDualizableObject_orderedGamma_nat_iff (x : Multiplicative ℕ) :
    IsFullyDualizableObject (orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1)
      (orderedGamma.object x) ↔ x = 1 := by
  rw [isFullyDualizableObject_orderedGamma_iff, isUnit_iff_eq_one]

/-- The natural number `1` is not a fully dualizable object of the natural numbers under
addition: it has no dual. -/
theorem not_isFullyDualizableObject_orderedGamma_nat :
    ¬ IsFullyDualizableObject (orderedGamma (Multiplicative ℕ) ⋙ extensionFunctor 1)
      (orderedGamma.object (Multiplicative.ofAdd 1)) := fun h =>
  absurd (congrArg Multiplicative.toAdd ((isFullyDualizableObject_orderedGamma_nat_iff _).1 h))
    (by decide)

/-- Being fully dualizable is a condition on the object: in one symmetric monoidal 2-category
one object can be fully dualizable and another one not. -/
theorem not_forall_isFullyDualizableObject_of_isFullyDualizableObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (x y : (A.obj (1 : ℕ)).Obj),
      IsFullyDualizableObject A x → IsFullyDualizableObject A y := fun h =>
  not_isFullyDualizableObject_orderedGamma_nat
    (h _ _ _ ((isFullyDualizableObject_orderedGamma_nat_iff 1).2 rfl))

/-- Adjoints without end of some 1-morphisms are not enough: they are asked of the evaluation
and the coevaluation of a duality of the object. In the natural numbers under addition the
identity 1-morphisms lie in chains of adjoints, and `1` is not fully dualizable. -/
theorem not_forall_isFullyDualizableObject_of_hasAdjointChain :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A →
      (∃ ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌,
        IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) ev ∧
          IsTwoDualizableObject.HasAdjointChain ((deloopingSpace A).cells 2) coev) →
        IsFullyDualizableObject A x := fun h =>
  not_isFullyDualizableObject_orderedGamma_nat
    (h _ _ ((GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff _).2
      fun _ _ => le_antisymm).comp_extensionFunctor ⟨_, _,
      hasAdjointChain_degenerateSimplex (NUpleSimplicialSpace.cellObj 1 _ (deloopingArrow _
        (orderedGamma.object (Multiplicative.ofAdd 1)))),
      hasAdjointChain_degenerateSimplex (NUpleSimplicialSpace.cellObj 1 _ (deloopingArrow _
        (orderedGamma.object (Multiplicative.ofAdd 1))))⟩)

/-! ### The line and the zero space: a dual whose coevaluation has no adjoint -/

section ZeroLine

/-- In the category of the line and the zero space, regarded as a symmetric monoidal
2-category with only identity 2-morphisms, an object is fully dualizable exactly when it is
the line. -/
theorem isFullyDualizableObject_zeroLineGamma_iff (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsFullyDualizableObject (zeroLineGamma ⋙ extensionFunctor 1) x ↔
      zeroLineNerve.isLine x 0 1 = true :=
  (isFullyDualizableObject_iff_isTwoDualizableObject_extension _
      isSymmetricMonoidalComplete_zeroLineGamma_extension _).trans
    (isTwoDualizableObject_zeroLineGamma_iff x)

/-- The zero space has a dual in the category of the line and the zero space, with an
evaluation and a coevaluation: it is its own dual, and the two are the zero maps between the
line and the zero space. -/
theorem exists_isAdjointPairOf_extension_zeroLineGamma_zeroPoint :
    ∃ (x' : ((((deloopingSpace (zeroLineGamma ⋙ extensionFunctor 1)).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (ev coev : ((((deloopingSpace (zeroLineGamma ⋙ extensionFunctor 1)).cells 2) _⦋1⦌)
        _⦋0⦌) _⦋0⦌),
      IsTwoDualizableObject.IsAdjointPairOf
        ((deloopingSpace (zeroLineGamma ⋙ extensionFunctor 1)).cells 1) x'
        (deloopingArrow (zeroLineGamma ⋙ extensionFunctor 1) (zeroLineNerve.zeroPoint 1))
        ((deloopingSpace (zeroLineGamma ⋙ extensionFunctor 1)).cellArrow 1 coev)
        ((deloopingSpace (zeroLineGamma ⋙ extensionFunctor 1)).cellArrow 1 ev) := by
  obtain ⟨x', ev, coev, h⟩ := exists_isAdjointPairOf_zeroLineGamma_zeroPoint
  have h' := h.map
    (cellsOneDeloopingExtensionIso (n := 1) (zeroLineGamma ⋙ extensionFunctor 1)).hom
  rw [cellArrow_extension, cellArrow_extension] at h'
  exact ⟨_, _, _, h'⟩

/-- The zero space is not a fully dualizable object of the category of the line and the zero
space, regarded as a symmetric monoidal 2-category with only identity 2-morphisms, although
it has a dual: its coevaluation, a map from the line to the zero space, has no adjoint. -/
theorem not_isFullyDualizableObject_zeroLineGamma_zeroPoint :
    ¬ IsFullyDualizableObject (zeroLineGamma ⋙ extensionFunctor 1)
      (zeroLineNerve.zeroPoint 1) := fun h =>
  absurd ((isFullyDualizableObject_zeroLineGamma_iff _).1 h) (by decide)

/-- A dual is not enough: an object with a dual, an evaluation and a coevaluation need not be
fully dualizable. -/
theorem not_forall_isFullyDualizableObject_of_isAdjointPairOf :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A →
      (∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
        (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
        IsTwoDualizableObject.IsAdjointPairOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
          ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev)) →
        IsFullyDualizableObject A x := fun h =>
  not_isFullyDualizableObject_zeroLineGamma_zeroPoint
    (h _ _ isSymmetricMonoidalComplete_zeroLineGamma_extension
      exists_isAdjointPairOf_extension_zeroLineGamma_zeroPoint)

/-- In the category of the line and the zero space, regarded as a symmetric monoidal
2-category with only identity 2-morphisms, the objects that are fully dualizable by a dual
with adjoints for its evaluation and coevaluation are the fully dualizable objects of
`HigherCat.IsFullyDualizable`, the objects in the image of a symmetric monoidal 2-category
with duals: in both senses the line alone. -/
theorem isFullyDualizableObject_zeroLineGamma_iff_isFullyDualizable
    (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsFullyDualizableObject (zeroLineGamma ⋙ extensionFunctor 1) x ↔
      IsFullyDualizable (zeroLineGamma ⋙ extensionFunctor 1) x :=
  (isFullyDualizableObject_zeroLineGamma_iff x).trans
    (isFullyDualizable_extension_zeroLineGamma_iff x).symm

/-- There they are also the 2-dualizable objects of `HigherCat.IsKDualizableObject`. -/
theorem isFullyDualizableObject_zeroLineGamma_iff_isKDualizableObject_two
    (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsFullyDualizableObject (zeroLineGamma ⋙ extensionFunctor 1) x ↔
      IsKDualizableObject 2 (zeroLineGamma ⋙ extensionFunctor 1) x :=
  (isFullyDualizableObject_zeroLineGamma_iff x).trans
    (isKDualizableObject_two_extension_zeroLineGamma_iff x).symm

end ZeroLine

/-! ### A fully dualizable object that is not the unit -/

section ZeroSquare

/-- In the symmetric monoidal 2-category with the two objects `1` and `Z` both objects are
fully dualizable: the unit, and the object `Z`, which is its own dual and whose evaluation and
coevaluation have adjoints without end. -/
theorem isFullyDualizableObject_zeroSquareGamma_object (x : Bool) :
    IsFullyDualizableObject zeroSquareGamma (zeroSquareGamma.object x) :=
  (isFullyDualizableObject_iff_isTwoDualizableObject_extension zeroSquareGamma
    isSymmetricMonoidalComplete_zeroSquareGamma _).2
    (isTwoDualizableObject_zeroSquareGamma_object x)

/-- In the space of `m`-tuples of the 2-category of the unit and the object `Z`, equivalent
objects are equal. -/
theorem zeroSquareSpace.eq_of_isEquivalentObj {m : ℕ} {a b : (zeroSquareSpace m).Obj}
    (h : IsEquivalentObj (zeroSquareSpace m) a b) : a = b :=
  congrArg (π₀DiscreteEquiv (MonoidChain (ZeroLineSquare 0 0) m))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_zeroSquareSpace m) a b).1 h)

/-- The object `Z` of the 2-category of the unit and the object `Z` is not invertible: its
product with any object is `Z`, which is not the unit. -/
theorem not_isInvertibleObj_zeroSquareGamma_object_false :
    ¬ IsInvertibleObj zeroSquareGamma (zeroSquareGamma.object false) := by
  rintro ⟨y, p, e, h0, -, hf⟩
  have h0' := zeroSquareSpace.eq_of_isEquivalentObj h0
  have hf' := zeroSquareSpace.eq_of_isEquivalentObj hf
  let c : MonoidChain (ZeroLineSquare 0 0) 2 := p
  let d : MonoidChain (ZeroLineSquare 0 0) 0 := e
  have k0 : (c.1 0 1).val 0 0 0 0 = false :=
    (congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0)
      (MonoidChain.push_segalMorphism (0 : Fin 2) c)).symm.trans
      (congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => (c.1 0 1).val 0 0 0 0) h0')
  have e1 : (MonoidChain.push TensorCat.foldMorphism.hom.toFun c).1 0 1 = c.1 0 1 * c.1 1 2 := by
    refine (MonoidChain.push_step TensorCat.foldMorphism.hom.toFun c (0 : Fin 1)).trans ?_
    rw [Fin.prod_univ_two]
    rfl
  have e2 : (MonoidChain.push TensorCat.unitMorphism.hom.toFun d).1 0 1 = 1 :=
    (MonoidChain.push_step TensorCat.unitMorphism.hom.toFun d (0 : Fin 1)).trans
      (Fin.prod_univ_zero _)
  have kf : ((c.1 0 1).val 0 0 0 0 && (c.1 1 2).val 0 0 0 0) = true :=
    ((congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0) e1).symm.trans
      (congrArg (fun c : MonoidChain (ZeroLineSquare 0 0) 1 => (c.1 0 1).val 0 0 0 0) hf')).trans
      (congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0) e2)
  rw [k0] at kf
  exact Bool.noConfusion kf

/-- The 2-category of the unit and the object `Z` is a symmetric monoidal complete 2-fold Segal
space, an object of the source's kind, and its object `Z` is fully dualizable there and not
invertible, while `Z` is not a 3-dualizable object of the same 2-category regarded as a
3-category: the adjoints asked of a fully dualizable object are those of the evaluation and the
coevaluation only. -/
theorem isSymmetricMonoidalComplete_and_isFullyDualizableObject_zeroSquareGamma :
    IsSymmetricMonoidalComplete zeroSquareGamma ∧
      IsFullyDualizableObject zeroSquareGamma (zeroSquareGamma.object false) ∧
      ¬ IsInvertibleObj zeroSquareGamma (zeroSquareGamma.object false) ∧
      ¬ IsThreeDualizableObject (zeroSquareGamma ⋙ extensionFunctor 2)
        (zeroSquareGamma.object false) :=
  ⟨isSymmetricMonoidalComplete_zeroSquareGamma,
    isFullyDualizableObject_zeroSquareGamma_object false,
    not_isInvertibleObj_zeroSquareGamma_object_false,
    not_isThreeDualizableObject_zeroSquareGamma_object_false⟩

/-- A fully dualizable object need not be invertible, even in a symmetric monoidal complete
2-fold Segal space. -/
theorem not_forall_isInvertibleObj_of_isFullyDualizableObject :
    ¬ ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (x : (A.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidalComplete A → IsFullyDualizableObject A x → IsInvertibleObj A x :=
  fun h => not_isInvertibleObj_zeroSquareGamma_object_false
    (h _ _ isSymmetricMonoidalComplete_zeroSquareGamma
      (isFullyDualizableObject_zeroSquareGamma_object false))

end ZeroSquare

end HigherCat

import Canon.HigherCat.Adjoints
import Canon.Lemmas.AdditionalLemmas.FramedCurves.Duality
import Canon.Lemmas.HigherCat.AdjunctionEnds
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.LineNerve
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.UnboundedEnd
import Canon.Lemmas.HigherCat.ZeroLineNerve
import Canon.Lemmas.HigherCat.ZeroLineRetract
import Canon.Lemmas.RefinedNotions.HorizontalComposites.Lines
import Canon.Lemmas.RefinedNotions.HorizontalComposites.SourceIff
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.CategoryTheory.SingleObj
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HoPoint

/-!
# Tests of adjoint pairs and of adjoints in n-uple simplicial spaces

The notions of `Canon.HigherCat.Adjoints` are tested on the double nerve of a preordered monoid
`M`, the 2-category with one object, the elements of `M` as 1-morphisms and a 2-morphism from
`x` to `y` exactly when `x ≤ y`. There the adjoint pairs are the pairs `x`, `y` with
`1 ≤ x * y` and `y * x ≤ 1`; for monotone self-maps of a preorder these are the Galois
connections. General bisimplicial spaces are used for identities and for functoriality, and
for the indices `j = 0` and `j > N`, where every n-uple simplicial space admits adjoints.
Regarded with identity 3-morphisms only, the same 2-category admits adjoints for a 2-morphism
`x ≤ y` only when `y ≤ x`. A preorder regarded with identity 2-morphisms only, whose elements are
the objects, admits adjoints for 1-morphisms exactly when every inequality can be reversed.
In a simplicial set regarded with identity 2-morphisms only a 4-simplex presents an adjunction
exactly when its triangles make the two 1-morphisms strictly inverse to each other.
Adjoints on the two sides are separate conditions: every unbounded monotone self-map of the
natural numbers has a left adjoint among these maps, and the successor map has no right adjoint,
so their 2-category does not admit adjoints for 1-morphisms.

In such a 2-category any two parallel 2-morphisms are equal, so the triangle identities hold by
themselves. They are tested on the lines graded by a monoid, over the field with two elements:
there zero maps give a unit and a counit for every pair of lines, and the adjoint pairs are the
pairs of lines with inverse degrees. There also a counit is determined by its unit (Lurie,
Lemma 2.3.8): a counit satisfying the first triangle identity and one satisfying the second
are equal. In the 2-category with one object whose 1-morphisms are the
line and the zero space over that field, the zero space is adjoint to itself without being
invertible: its unit and its counit are zero maps. Regarded with identity 3-morphisms only, a
map from the line to the zero space has no adjoint.

Horizontal composition of 2-morphisms is the tensor product of linear maps on these lines, so that
two of them have exactly one horizontal composite. In general it has units, and it satisfies the
interchange law.

Both triangle identities are needed. The zero maps between the line and the zero space are a
unit and a counit for these two 1-morphisms, in either order, and satisfy one of the two
triangle identities; the other one fails, because the zero map of the line is not its identity,
and the line and the zero space are not adjoint.

The definition takes the `j`-morphisms with arbitrary sources and targets, where the sources
define adjoints for `(j + 1)`-morphisms by recursion, through the spaces of arrows between two
objects. The two agree: for `j ≥ 1`, adjoints for `(j + 1)`-morphisms of `X` are adjoints for
`j`-morphisms of the n-uple simplicial space `X_{1, •}` of all 1-morphisms of `X`, the union of
the spaces of arrows. On the suspension of `Z`, which has two objects `0` and `1`, the space of
arrows `Z` from `0` to `1` and identities only otherwise, the recursive clause holds as it is
written: the suspension admits adjoints for `(j + 1)`-morphisms exactly when all its spaces of
arrows admit adjoints for `j`-morphisms, that is, exactly when `Z` does. So the suspension of
the ordered group of integers admits adjoints for 2-morphisms, and that of the ordered monoid
of natural numbers does not. Finally a constant n-uple simplicial space, an `∞`-groupoid, has
adjoints.

The ends of the unit and of the counit are fixed only up to the identification of objects that a
4-simplex makes along paths. Where there are no such paths, as in the double nerve of a preordered
monoid, all ends are fixed, and in a group with discrete spaces of objects and 1-morphisms a
4-simplex presents an adjunction only between inverse elements. In the classifying space of the
same group every 4-simplex presents an adjunction, as
`Canon.HigherCat.Adjoints.Witnesses.ClassifyingSpace` shows.

Horizontal composition is a relation. The composite that the homotopy 2-category has, where
2-morphisms fix the objects at their ends, satisfies it, and is the only one that does where the
objects have no loops. Where they form a set, as in every double nerve, any two 2-morphisms have at
most one horizontal composite between given composites of their ends; among the graded lines it is
the tensor product of the two maps.

The `(∞, n)`-category of framed bordisms has adjoints by `FurtherNotions.exists_framedBord`, which rests
on the proofs about bordisms and so stands with them, in
`Canon.Bridge.Proofs.HigherBord.BordismCategories`. Tested here is the 2-category with one object
whose 1-morphisms are the finite sets of framed points, composed by disjoint union, and whose
2-morphisms are the framed curves between them: every 1-morphism has both adjoints.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

/-! ### Adjoint pairs in the double nerve of a preordered monoid -/

section Monoid

variable {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- In the double nerve of a preordered monoid a 4-simplex presents an adjunction exactly when
its chain `r', l, r, l'` satisfies the unit inequality `1 ≤ l * r`, the counit inequalities
`r * l' ≤ 1` and `r' * l ≤ 1`, and `l'`, `r'` are related in both directions to `l`, `r`. -/
theorem isAdjunctionCell_monoidNerve_iff (ω : (((monoidNerve M) _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjunctionCell (monoidNerve M) ω ↔ (monoidNerve.chain ω).IsAdjunction :=
  (unitCounitCell_iff_adjunctionArrows ω).trans (monoidNerve.cell_iff ω)

/-- Adjoint pairs of the double nerve of a preordered monoid: `f` is left adjoint to `g` exactly
when their elements `x` and `y` have a unit `1 ≤ x * y` and a counit `y * x ≤ 1`. -/
theorem isAdjointPair_monoidNerve_iff (f g : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair (monoidNerve M) f g ↔
      1 ≤ (monoidNerve.chain f).1 0 1 * (monoidNerve.chain g).1 0 1 ∧
        (monoidNerve.chain g).1 0 1 * (monoidNerve.chain f).1 0 1 ≤ 1 :=
  monoidNerve.exists_simplex_edges_iff (fun ω => isAdjunctionCell_monoidNerve_iff ω) f g

/-- The 1-morphism of `x` is left adjoint to the 1-morphism of `y` exactly when `1 ≤ x * y`
and `y * x ≤ 1`. -/
theorem isAdjointPair_arrow_iff (x y : M) :
    AdmitsAdjoints.IsAdjointPair (monoidNerve M) (monoidNerve.arrow x) (monoidNerve.arrow y) ↔
      1 ≤ x * y ∧ y * x ≤ 1 := by
  rw [isAdjointPair_monoidNerve_iff, monoidNerve.chain_arrow, monoidNerve.chain_arrow]

/-- An invertible 1-morphism is both left adjoint and right adjoint to its inverse. -/
theorem isAdjointPair_of_mul_eq_one (x y : M) (h : x * y = 1) (h' : y * x = 1) :
    AdmitsAdjoints.IsAdjointPair (monoidNerve M) (monoidNerve.arrow x) (monoidNerve.arrow y) ∧
      AdmitsAdjoints.IsAdjointPair (monoidNerve M) (monoidNerve.arrow y) (monoidNerve.arrow x) :=
  ⟨(isAdjointPair_arrow_iff x y).2 ⟨h.symm.le, h'.le⟩,
    (isAdjointPair_arrow_iff y x).2 ⟨h'.symm.le, h.le⟩⟩

end Monoid

/-! ### When every 2-morphism is invertible, adjoints are inverses -/

section Symmetric

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- When every 2-morphism is invertible, here when the order of `M` is symmetric, a 1-morphism
admits a right adjoint exactly when it is invertible. -/
theorem exists_isAdjointPair_right_iff_isUnit (hM : ∀ a b : M, a ≤ b → b ≤ a) (x : M) :
    (∃ g, AdmitsAdjoints.IsAdjointPair (monoidNerve M) (monoidNerve.arrow x) g) ↔ IsUnit x := by
  constructor
  · rintro ⟨g, hg⟩
    rw [← monoidNerve.arrow_chain g, isAdjointPair_arrow_iff] at hg
    exact isUnit_iff_exists.2 ⟨_, (le_antisymm (hM _ _ hg.1) hg.1),
      le_antisymm hg.2 (hM _ _ hg.2)⟩
  · intro hx
    obtain ⟨y, h1, h2⟩ := isUnit_iff_exists.1 hx
    exact ⟨_, (isAdjointPair_of_mul_eq_one x y h1 h2).1⟩

/-- When every 2-morphism is invertible, a 1-morphism admits a left adjoint exactly when it is
invertible. -/
theorem exists_isAdjointPair_left_iff_isUnit (hM : ∀ a b : M, a ≤ b → b ≤ a) (x : M) :
    (∃ g, AdmitsAdjoints.IsAdjointPair (monoidNerve M) g (monoidNerve.arrow x)) ↔ IsUnit x := by
  constructor
  · rintro ⟨g, hg⟩
    rw [← monoidNerve.arrow_chain g, isAdjointPair_arrow_iff] at hg
    exact isUnit_iff_exists.2 ⟨_, le_antisymm hg.2 (hM _ _ hg.2),
      le_antisymm (hM _ _ hg.1) hg.1⟩
  · intro hx
    obtain ⟨y, h1, h2⟩ := isUnit_iff_exists.1 hx
    exact ⟨_, (isAdjointPair_of_mul_eq_one x y h1 h2).2⟩

end Symmetric

/-! ### Galois connections -/

section Galois

variable {P : Type u} [Preorder P]

/-- In the 2-category of monotone self-maps of a preorder, `l` is left adjoint to `u` exactly
when `l` and `u` form a Galois connection, with `l` the lower adjoint. -/
theorem isAdjointPair_monotoneEnd_iff (l u : P →o P) :
    AdmitsAdjoints.IsAdjointPair (monoidNerve (MonotoneEnd P)) (monoidNerve.arrow ⟨l⟩)
      (monoidNerve.arrow ⟨u⟩) ↔ GaloisConnection l u := by
  rw [isAdjointPair_arrow_iff, MonotoneEnd.galoisConnection_iff]

/-- The constant map to the least truth value is left adjoint to the constant map to the
greatest one. -/
theorem isAdjointPair_const_bot_const_top :
    AdmitsAdjoints.IsAdjointPair (monoidNerve (MonotoneEnd Bool))
      (monoidNerve.arrow ⟨OrderHom.const Bool false⟩)
      (monoidNerve.arrow ⟨OrderHom.const Bool true⟩) := by
  rw [isAdjointPair_monotoneEnd_iff]
  intro a b
  cases a <;> cases b <;> decide

/-- The constant map to the greatest truth value is not left adjoint to the constant map to the
least one: left and right adjoints are not interchangeable. -/
theorem not_isAdjointPair_const_top_const_bot :
    ¬ AdmitsAdjoints.IsAdjointPair (monoidNerve (MonotoneEnd Bool))
      (monoidNerve.arrow ⟨OrderHom.const Bool true⟩)
      (monoidNerve.arrow ⟨OrderHom.const Bool false⟩) := by
  rw [isAdjointPair_monotoneEnd_iff]
  intro h
  exact absurd ((h false false).2 le_rfl) (by decide)

end Galois

/-! ### The integers and the natural numbers under addition -/

/-- In the ordered group of integers, written multiplicatively, `a` is left adjoint to `b`
exactly when `b` is the inverse of `a`. -/
theorem isAdjointPair_int_iff (a b : ℤ) :
    AdmitsAdjoints.IsAdjointPair (monoidNerve (Multiplicative ℤ))
      (monoidNerve.arrow (Multiplicative.ofAdd a))
      (monoidNerve.arrow (Multiplicative.ofAdd b)) ↔ a + b = 0 := by
  rw [isAdjointPair_arrow_iff]
  change (0 ≤ a + b ∧ b + a ≤ 0) ↔ a + b = 0
  omega

/-- Every integer is left adjoint to its negative. -/
theorem isAdjointPair_int_neg (a : ℤ) :
    AdmitsAdjoints.IsAdjointPair (monoidNerve (Multiplicative ℤ))
      (monoidNerve.arrow (Multiplicative.ofAdd a))
      (monoidNerve.arrow (Multiplicative.ofAdd (-a))) :=
  (isAdjointPair_int_iff a (-a)).2 (by omega)

/-- In the ordered monoid of natural numbers under addition the element `1` has no right
adjoint. -/
theorem not_isAdjointPair_nat_one (g : (((monoidNerve (Multiplicative ℕ)) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ¬ AdmitsAdjoints.IsAdjointPair (monoidNerve (Multiplicative ℕ))
      (monoidNerve.arrow (Multiplicative.ofAdd 1)) g := by
  rw [← monoidNerve.arrow_chain g, isAdjointPair_arrow_iff]
  rintro ⟨-, h⟩
  change Multiplicative.toAdd ((monoidNerve.chain g).1 0 1) + 1 ≤ 0 at h
  omega

/-! ### General bisimplicial spaces: identities, functoriality, invertible 2-morphisms -/

section General

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The identity 1-morphism of an object of any bisimplicial space is adjoint to itself. -/
theorem isAdjointPair_degenerateSimplex (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair Y (degenerateSimplex Y 1 x) (degenerateSimplex Y 1 x) :=
  exists_simplex_edges_degenerateSimplex Y x (unitCounitCell_degenerateSimplex x) 1 2 2 3

/-- Strictly inverse 1-morphisms are adjoint, with identities as unit and counit: a 4-simplex `ω`
presents an adjunction when the pairs `ω_{01}`, `ω_{12}` and `ω_{23}`, `ω_{34}` have the same
composition triangle and the triangles that compose two successive edges to an identity are
degenerate. -/
theorem isAdjunctionCell_of_inverse {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : triangleOf Y ω 0 1 2 = triangleOf Y ω 2 3 4)
    (h₁ : triangleOf Y ω 0 1 3 = triangleOf Y ω 0 1 1)
    (h₂ : triangleOf Y ω 0 2 3 = triangleOf Y ω 2 2 3)
    (h₃ : triangleOf Y ω 1 2 4 = triangleOf Y ω 1 2 2)
    (h₄ : triangleOf Y ω 1 3 4 = triangleOf Y ω 3 3 4) : AdmitsAdjoints.IsAdjunctionCell Y ω := by
  have key {m : ℕ} {θ θ' : ⦋m⦌ ⟶ ⦋4⦌} (hθ : ∀ i, θ.toOrderHom i = θ'.toOrderHom i) :
      ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω = ((Y.map θ'.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω := by
    rw [show θ = θ' from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hθ))]
  have d₁ (a b c : Fin 5) (hac : a ⊔ b ⊔ c = a ⊔ c) :
      ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) = edgeOf Y ω a c :=
    (map_op_map_op _ _ ω).trans (key fun i => by fin_cases i; exacts [rfl, hac])
  have e (a b c : Fin 5) (hb : a ⊔ b = b) : ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
        (triangleOf Y ω a b c))) = edgeOf Y ω b b := by
    refine (congrArg _ ((congrArg _ (map_op_map_op _ _ ω)).trans (map_op_map_op _ _ ω))).trans
      ((map_op_map_op _ _ ω).trans (key fun i => ?_))
    fin_cases i
    exacts [hb, hb.trans (sup_idem b).symm]
  have h01 := congrArg (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)) h
  have h12 := congrArg (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌)) h
  have h02 := congrArg (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)) h₂
  have h11 := congrArg (((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)) h12)
  rw [δ_two_triangleOf, δ_two_triangleOf] at h01 h02
  rw [δ_zero_triangleOf ω (by decide) (by decide), δ_zero_triangleOf ω (by decide) (by decide)]
    at h12
  refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
  rw [← h, h₁, h₂, h₃, h₄]
  exact adjunctionArrows_of_faces _ _ _ _ _ _ _ _ _ _ _ _ (edgeOf _ ω 1 1) (edgeOf _ ω 2 2)
    (δ_zero_triangleOf ω (by decide) (by decide)) (δ_two_triangleOf ω _ _ _)
    (δ_two_triangleOf ω _ _ _) (δ_zero_triangleOf ω (by decide) (by decide)) (e 0 1 2 rfl)
    (δ_zero_triangleOf ω (by decide) (by decide))
    ((δ_two_triangleOf ω _ _ _).trans ((e 2 3 4 rfl).symm.trans (h11.symm.trans (e 0 1 2 rfl))))
    ((d₁ 0 1 2 rfl).trans h02) (δ_two_triangleOf ω _ _ _)
    (δ_zero_triangleOf ω (by decide) (by decide)) ((d₁ 3 3 4 rfl).trans h12.symm) (d₁ 1 2 2 rfl)
    (δ_zero_triangleOf ω (by decide) (by decide)) (d₁ 0 1 1 rfl) ((d₁ 2 2 3 rfl).trans h01.symm)
    (δ_two_triangleOf ω _ _ _)

/-- A map of bisimplicial spaces sends a 4-simplex presenting an adjunction to one presenting
an adjunction. -/
theorem AdmitsAdjoints.IsAdjunctionCell.map (φ : Y ⟶ Y') {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjunctionCell Y ω) :
    AdmitsAdjoints.IsAdjunctionCell Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) :=
  UnitCounitCell.map φ h

/-- A map of bisimplicial spaces preserves adjoint pairs. -/
theorem AdmitsAdjoints.IsAdjointPair.map (φ : Y ⟶ Y') {f g : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair Y f g) :
    AdmitsAdjoints.IsAdjointPair Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g) :=
  exists_simplex_edges_map φ (fun _ hω => AdmitsAdjoints.IsAdjunctionCell.map φ hω) 1 2 2 3 f g h

/-- The invertible 2-morphisms in the definition of an adjoint pair are the invertible arrows
of the Segal space of 1-morphisms and 2-morphisms: if a 4-simplex presents an adjunction and
`e`, `e'` are invertible 2-morphisms ending at its edges from `1` to `2` and from `2` to `3`,
then the source of `e` is left adjoint to the source of `e'`. -/
theorem isAdjointPair_of_isInvertible {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (hω : AdmitsAdjoints.IsAdjunctionCell Y ω)
    (e e' : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (he : IsInvertible (Y _⦋1⦌) e)
    (he' : IsInvertible (Y _⦋1⦌) e') (h : edgeTarget (Y _⦋1⦌) e = edgeOf Y ω 1 2)
    (h' : edgeTarget (Y _⦋1⦌) e' = edgeOf Y ω 2 3) :
    AdmitsAdjoints.IsAdjointPair Y (edgeSource (Y _⦋1⦌) e) (edgeSource (Y _⦋1⦌) e') :=
  ⟨ω, hω, ⟨HoArrow.ofEdge e, (HoArrow.isIso_ofEdge_iff e).2 he, rfl, h⟩,
    ⟨HoArrow.ofEdge e', (HoArrow.isIso_ofEdge_iff e').2 he', rfl, h'⟩⟩

end General

/-! ### Horizontal composites -/

section HorizontalComposites

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

open FurtherTheory.FusionLoops.HigherCat in
/-- The unit laws of horizontal composition: a 2-morphism `α` is the horizontal composite of itself
with the 2-morphism of identity 1-morphisms given by one of its ends, on either side. -/
theorem isHorizontalComposite_unit (α : HoArrow (Y _⦋1⦌)) :
    AdmitsAdjoints.IsHorizontalComposite Y (α.map (Y.σ 0)).src (α.map (Y.σ 0)).tgt
        ((α.map (Y.δ 1)).map (Y.σ 0)) α α ∧
      AdmitsAdjoints.IsHorizontalComposite Y (α.map (Y.σ 1)).src (α.map (Y.σ 1)).tgt
        α ((α.map (Y.δ 0)).map (Y.σ 0)) α := by
  have hid {f : Y _⦋1⦌ ⟶ Y _⦋1⦌} (h : f = 𝟙 _) : α.map f = α := by
    rw [h, HoPoint.map_id_arrow_eq]
  refine ⟨⟨α.map (Y.σ 0), rfl, rfl, ?_, ?_, ?_⟩, α.map (Y.σ 1), rfl, rfl, ?_, ?_, ?_⟩
  · rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg α.map (Y.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide))
  · exact (HoArrow.map_map _ _ _).trans (hid (Y.δ_comp_σ_self (i := 0)))
  · exact (HoArrow.map_map _ _ _).trans (hid (Y.δ_comp_σ_succ (i := 0)))
  · exact (HoArrow.map_map _ _ _).trans (hid (Y.δ_comp_σ_succ (i := 1)))
  · rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg α.map (Y.δ_comp_σ_of_le (i := 0) (j := 0) (by decide))
  · exact (HoArrow.map_map _ _ _).trans (hid (Y.δ_comp_σ_self (i := 1)))

open FurtherTheory.FusionLoops.HigherCat in
/-- The interchange law: if `γ` is a horizontal composite of `α` and `β`, and `γ'` one of `α'` and
`β'` that follows it, then `γ` followed by `γ'` is a horizontal composite of `α` followed by `α'`
and `β` followed by `β'`. -/
theorem AdmitsAdjoints.IsHorizontalComposite.comp (hY : IsSegalSpace (Y _⦋2⦌))
    {s t v : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {α β γ α' β' γ' : HoArrow (Y _⦋1⦌)}
    (h : AdmitsAdjoints.IsHorizontalComposite Y s t α β γ)
    (h' : AdmitsAdjoints.IsHorizontalComposite Y t v α' β' γ') :
    ∃ α'' β'' γ'', HoArrow.IsComposite α α' α'' ∧ HoArrow.IsComposite β β' β'' ∧
      HoArrow.IsComposite γ γ' γ'' ∧ AdmitsAdjoints.IsHorizontalComposite Y s v α'' β'' γ'' := by
  obtain ⟨⟨s, t, w⟩, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨t', v, w'⟩, ht, rfl, rfl, rfl, rfl⟩ := h'
  obtain rfl : t' = t := ht
  obtain ⟨c, hc, -⟩ := existsUnique_isComposite_of_isSegalSpace _ hY w w'
  have key : HoArrow.IsComposite (X := Y _⦋2⦌) ⟨s, t', w⟩ ⟨t', v, w'⟩ ⟨s, v, c⟩ :=
    ⟨s, t', v, w, w', c, hc, rfl, rfl, rfl⟩
  exact ⟨_, _, _, key.map _, key.map _, key.map _, ⟨s, v, c⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Among the lines graded by a monoid horizontal composition is the tensor product of linear
maps: two maps, from the members of a pair `s` of lines to those of a pair `t`, have exactly one
horizontal composite, the map between the tensor products whose scalar is the product of theirs. -/
theorem isHorizontalComposite_lineNerve_iff {A : Type u} [Monoid A]
    (s t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌) {α β : HoArrow ((lineNerve A) _⦋1⦌)}
    (hα : α.src = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hα' : α.tgt = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (hβ : β.src = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hβ' : β.tgt = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (γ : HoArrow ((lineNerve A) _⦋1⦌)) :
    AdmitsAdjoints.IsHorizontalComposite (lineNerve A) s t α β γ ↔
      γ.src = (((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) s ∧
        γ.tgt = (((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t ∧
        lineNerve.coeff γ = (lineNerve.coeff α && lineNerve.coeff β) := by
  constructor
  · rintro ⟨W, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, lineNerve.coeff_map_δ_one W⟩
  · rintro ⟨hs, ht, hc⟩
    obtain ⟨W, rfl, rfl, rfl, rfl⟩ := lineNerve.exists_pair s t hα hα' hβ hβ'
    exact ⟨W, rfl, rfl, rfl, rfl,
      lineNerve.ext_arrow hs.symm ht.symm ((lineNerve.coeff_map_δ_one W).trans hc.symm)⟩

end HorizontalComposites

/-! ### The bisimplicial space of `j`-morphisms and `(j + 1)`-morphisms -/

section Cells

/-- With two indices, the bisimplicial space of 1-morphisms and 2-morphisms has the level
`(a, b)` at the pair `(a, b)`. -/
theorem cellIndexFunctor_one_two (a b : SimplexCategory) :
    (cellIndexFunctor 1 2).obj (a, b) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

/-- With four indices, the bisimplicial space of 2-morphisms and 3-morphisms has the level
`(1, a, b, 0)` at the pair `(a, b)`. -/
theorem cellIndexFunctor_two_four (a b : SimplexCategory) :
    (cellIndexFunctor 2 4).obj (a, b) = ![⦋1⦌, a, b, ⦋0⦌] := by
  funext i
  fin_cases i <;> rfl

/-- With three indices, the bisimplicial space of 3-morphisms has the level `(1, 1, a)` at the
pair `(a, b)`: there is no index left for 4-morphisms. -/
theorem cellIndexFunctor_three_three (a b : SimplexCategory) :
    (cellIndexFunctor 3 3).obj (a, b) = ![⦋1⦌, ⦋1⦌, a] := by
  funext i
  fin_cases i <;> rfl

/-- The levels of the bisimplicial space of 2-morphisms and 3-morphisms of a 4-uple simplicial
space `X` are the levels `X_{1, a, b, 0}`. -/
theorem cells_obj_two_four (X : NUpleSimplicialSpace.{u} 4) (a b : SimplexCategory) :
    ((X.cells 2).obj (op a)).obj (op b) = X.obj (op ![⦋1⦌, a, b, ⦋0⦌]) :=
  congrArg (fun k => X.obj (op k)) (cellIndexFunctor_two_four a b)

/-- The bisimplicial space of 1-morphisms and 2-morphisms of the 2-uple simplicial space of a
bisimplicial space `Y` is `Y`. -/
noncomputable def cellsOneIso (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 Y).cells 1 ≅ Y :=
  NUpleSimplicialSpace.ofBisimplicialIso 0 1 (cellIndexFunctor 1 2)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)) Y

/-- The bisimplicial space of 2-morphisms and 3-morphisms of the 3-uple simplicial space that
is a bisimplicial space `Y` in its last two indices is `Y`. -/
noncomputable def cellsTwoIso (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    (NUpleSimplicialSpace.ofBisimplicial (1 : Fin 3) 2 Y).cells 2 ≅ Y :=
  NUpleSimplicialSpace.ofBisimplicialIso 1 2 (cellIndexFunctor 2 3)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)) Y

end Cells

/-! ### Adjoints for `j`-morphisms -/

section Admits

variable {N : ℕ}

/-- Adjoints for `j`-morphisms depend only on the bisimplicial space of `j`-morphisms and
`(j + 1)`-morphisms, up to isomorphism: if it is isomorphic to `Y`, then `X` admits adjoints
for `j`-morphisms exactly when every 1-morphism of `Y` has a left and a right adjoint. -/
theorem admitsAdjoints_iff_of_iso {j : ℕ} {X : NUpleSimplicialSpace.{u} N}
    {Y : SimplicialObject (SimplicialObject SSet.{u})} (e : X.cells j ≅ Y) :
    AdmitsAdjoints j X ↔ ∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌,
      (∃ g, AdmitsAdjoints.IsAdjointPair Y g f) ∧ ∃ g, AdmitsAdjoints.IsAdjointPair Y f g := by
  have h1 : ∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌,
      ((e.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((e.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = f := fun f =>
    congrArg (fun t : Y ⟶ Y => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) e.inv_hom_id
  have h2 : ∀ f : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      ((e.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((e.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = f := fun f =>
    congrArg (fun t : X.cells j ⟶ X.cells j => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
      e.hom_inv_id
  constructor
  · intro h f
    obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := h (((e.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
    have hg1 := hg.map e.hom
    have hg2 := hg'.map e.hom
    rw [h1] at hg1 hg2
    exact ⟨⟨_, hg1⟩, ⟨_, hg2⟩⟩
  · intro h f
    obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := h (((e.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
    have hg1 := hg.map e.inv
    have hg2 := hg'.map e.inv
    rw [h2] at hg1 hg2
    exact ⟨⟨_, hg1⟩, ⟨_, hg2⟩⟩

/-- For a bisimplicial space `Y`, regarded as a 2-uple simplicial space, adjoints for
1-morphisms are adjoints in `Y`: every 1-morphism has a left and a right adjoint. -/
theorem admitsAdjoints_ofBisimplicial_iff (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 Y) ↔
      ∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, (∃ g, AdmitsAdjoints.IsAdjointPair Y g f) ∧
        ∃ g, AdmitsAdjoints.IsAdjointPair Y f g :=
  admitsAdjoints_iff_of_iso (cellsOneIso Y)

/-- For a bisimplicial space `Y` placed in the last two of three indices, adjoints for
2-morphisms are adjoints in `Y`. -/
theorem admitsAdjoints_two_ofBisimplicial_iff
    (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    AdmitsAdjoints 2 (NUpleSimplicialSpace.ofBisimplicial (1 : Fin 3) 2 Y) ↔
      ∀ f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, (∃ g, AdmitsAdjoints.IsAdjointPair Y g f) ∧
        ∃ g, AdmitsAdjoints.IsAdjointPair Y f g :=
  admitsAdjoints_iff_of_iso (cellsTwoIso Y)

/-- A map of n-uple simplicial spaces induces a map of their bisimplicial spaces of
`j`-morphisms and `(j + 1)`-morphisms. -/
def cellsMap (j : ℕ) {X X' : NUpleSimplicialSpace.{u} N} (φ : X ⟶ X') :
    X.cells j ⟶ X'.cells j :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ φ))

/-- An isomorphism of n-uple simplicial spaces induces an isomorphism of their bisimplicial
spaces of `j`-morphisms and `(j + 1)`-morphisms. -/
def cellsMapIso (j : ℕ) {X X' : NUpleSimplicialSpace.{u} N} (e : X ≅ X') :
    X.cells j ≅ X'.cells j :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ e))

/-- Admitting adjoints for `j`-morphisms is invariant under isomorphism of n-uple simplicial
spaces. -/
theorem admitsAdjoints_iff_of_nupleIso {j : ℕ} {X X' : NUpleSimplicialSpace.{u} N} (e : X ≅ X') :
    AdmitsAdjoints j X ↔ AdmitsAdjoints j X' :=
  (admitsAdjoints_iff_of_iso (cellsMapIso j e)).trans (admitsAdjoints_iff_of_iso (Iso.refl _)).symm

end Admits

/-! ### Outside the range `0 < j ≤ N` -/

section OutOfRange

variable {N : ℕ}

/-- For `j = 0` and for `j > N` no entry of the multi-index `(1, …, 1, a, b, 0, …, 0)` is the
first simplex `a`: the index functor sends every map of the first direction to an identity. -/
theorem cellIndexFunctor_map_fst_eq_id {j : ℕ} (hj : j = 0 ∨ N < j) {a : SimplexCategory}
    (φ : a ⟶ a) (b : SimplexCategory) :
    (cellIndexFunctor j N).map ((φ, 𝟙 b) : (a, b) ⟶ (a, b)) = 𝟙 _ := by
  have key : ∀ F : SimplexCategory × SimplexCategory ⥤ SimplexCategory,
      ((∃ c, F = (Functor.const _).obj c) ∨ F = CategoryTheory.Prod.snd _ _) →
        F.map ((φ, 𝟙 b) : (a, b) ⟶ (a, b)) = 𝟙 _ := by
    rintro F (⟨c, rfl⟩ | rfl) <;> rfl
  funext i
  have hi : ¬ ((i : ℕ) + 1 = j) := by
    have := i.isLt
    omega
  refine key _ ?_
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨_, rfl⟩

/-- Outside the range `0 < j ≤ N`, that is for `j = 0` and for `j > N`, every n-uple simplicial
space admits adjoints for `j`-morphisms: the bisimplicial space `X.cells j` is then constant in
its first direction, so that each of its 1-morphisms is an identity 1-morphism, which is adjoint
to itself. -/
theorem admitsAdjoints_of_eq_zero_or_lt {j : ℕ} (X : NUpleSimplicialSpace.{u} N)
    (hj : j = 0 ∨ N < j) : AdmitsAdjoints j X := by
  intro f
  have hf : degenerateSimplex (X.cells j) 1
      ((((X.cells j).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f) =
        f := by
    have h := cellIndexFunctor_map_fst_eq_id hj
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ⦋0⦌
    have h' : ((X.cells j).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) = 𝟙 _ := by
      exact (congrArg (fun t => X.map t.op) h).trans (X.map_id _)
    have h'' := congrArg (fun t => t.app (op ⦋0⦌) f) h'
    simp only [op_comp, Functor.map_comp] at h''
    exact h''
  have h := isAdjointPair_degenerateSimplex (Y := X.cells j)
    ((((X.cells j).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f)
  rw [hf] at h
  exact ⟨⟨f, h⟩, ⟨f, h⟩⟩

end OutOfRange

/-! ### Adjoints in the double nerve of a preordered monoid -/

section AdmitsMonoid

variable {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The double nerve of a preordered monoid admits adjoints for 1-morphisms exactly when every
element `x` has a left adjoint `y`, with `1 ≤ y * x` and `x * y ≤ 1`, and a right adjoint `y`,
with `1 ≤ x * y` and `y * x ≤ 1`. -/
theorem admitsAdjoints_monoidNerve_iff :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) ↔
      ∀ x : M, (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 := by
  rw [admitsAdjoints_ofBisimplicial_iff]
  constructor
  · intro h x
    obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := h (monoidNerve.arrow x)
    rw [← monoidNerve.arrow_chain g, isAdjointPair_arrow_iff] at hg
    rw [← monoidNerve.arrow_chain g', isAdjointPair_arrow_iff] at hg'
    exact ⟨⟨_, hg⟩, ⟨_, hg'⟩⟩
  · intro h f
    obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ := h ((monoidNerve.chain f).1 0 1)
    refine ⟨⟨monoidNerve.arrow y, ?_⟩, ⟨monoidNerve.arrow y', ?_⟩⟩
    · rw [← monoidNerve.arrow_chain f, isAdjointPair_arrow_iff]
      exact hy
    · rw [← monoidNerve.arrow_chain f, isAdjointPair_arrow_iff]
      exact hy'

end AdmitsMonoid

/-- If every 1-morphism is invertible, here for a preordered group, then there are adjoints for
1-morphisms. -/
theorem admitsAdjoints_of_group {G : Type u} [Group G] [Preorder G] [MulLeftMono G]
    [MulRightMono G] :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve G)) :=
  admitsAdjoints_monoidNerve_iff.2 fun x =>
    ⟨⟨x⁻¹, (inv_mul_cancel x).symm.le, (mul_inv_cancel x).le⟩,
      ⟨x⁻¹, (mul_inv_cancel x).symm.le, (inv_mul_cancel x).le⟩⟩

/-- When every 2-morphism is invertible, here when the order of `M` is symmetric, there are
adjoints for 1-morphisms exactly when every 1-morphism is invertible. -/
theorem admitsAdjoints_iff_forall_isUnit {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M]
    [MulRightMono M] (hM : ∀ a b : M, a ≤ b → b ≤ a) :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) ↔
      ∀ x : M, IsUnit x := by
  rw [admitsAdjoints_ofBisimplicial_iff]
  constructor
  · intro h x
    exact (exists_isAdjointPair_right_iff_isUnit hM x).1 (h (monoidNerve.arrow x)).2
  · intro h f
    rw [← monoidNerve.arrow_chain f]
    exact ⟨(exists_isAdjointPair_left_iff_isUnit hM _).2 (h _),
      (exists_isAdjointPair_right_iff_isUnit hM _).2 (h _)⟩

/-- The ordered group of integers admits adjoints for 1-morphisms. -/
theorem admitsAdjoints_int :
    AdmitsAdjoints 1
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ))) :=
  admitsAdjoints_of_group

/-- The ordered monoid of natural numbers under addition does not admit adjoints for
1-morphisms: the element `1` has no right adjoint. -/
theorem not_admitsAdjoints_nat :
    ¬ AdmitsAdjoints 1
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ))) := by
  rw [admitsAdjoints_ofBisimplicial_iff]
  intro h
  obtain ⟨g, hg⟩ := (h (monoidNerve.arrow (Multiplicative.ofAdd 1))).2
  exact not_isAdjointPair_nat_one g hg

/-! ### Left adjoints without right adjoints -/

/-- In the 2-category of unbounded monotone self-maps of the natural numbers, `l` is left adjoint
to `u` exactly when `l` and `u` form a Galois connection, with `l` the lower adjoint. -/
theorem isAdjointPair_unboundedEnd_iff (l u : UnboundedEnd) :
    AdmitsAdjoints.IsAdjointPair (monoidNerve UnboundedEnd) (monoidNerve.arrow l)
      (monoidNerve.arrow u) ↔ GaloisConnection l.toOrderHom u.toOrderHom := by
  rw [isAdjointPair_arrow_iff, UnboundedEnd.galoisConnection_iff]

/-- Every unbounded monotone self-map `x` of the natural numbers has a left adjoint among these
maps: the map sending `a` to the least `b` with `a ≤ x b`. -/
theorem exists_isAdjointPair_left_unboundedEnd
    (f : (((monoidNerve UnboundedEnd) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ∃ g, AdmitsAdjoints.IsAdjointPair (monoidNerve UnboundedEnd) g f := by
  obtain ⟨y, hy⟩ := UnboundedEnd.exists_left_adjoint ((monoidNerve.chain f).1 0 1)
  refine ⟨monoidNerve.arrow y, ?_⟩
  rw [← monoidNerve.arrow_chain f, isAdjointPair_arrow_iff]
  exact hy

/-- The successor map has no right adjoint among the unbounded monotone self-maps of the
natural numbers: a right adjoint `u` would satisfy `u 0 + 1 ≤ 0`. -/
theorem not_isAdjointPair_unboundedEnd_succ
    (g : (((monoidNerve UnboundedEnd) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ¬ AdmitsAdjoints.IsAdjointPair (monoidNerve UnboundedEnd)
      (monoidNerve.arrow UnboundedEnd.succ) g := by
  rw [← monoidNerve.arrow_chain g, isAdjointPair_arrow_iff]
  exact fun h => UnboundedEnd.not_exists_right_adjoint_succ ⟨_, h⟩

/-- Left adjoints alone do not suffice: every 1-morphism of the 2-category of unbounded
monotone self-maps of the natural numbers has a left adjoint, but this 2-category does not
admit adjoints for 1-morphisms, because the successor map has no right adjoint. -/
theorem not_admitsAdjoints_unboundedEnd :
    ¬ AdmitsAdjoints 1
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve UnboundedEnd)) := by
  rw [admitsAdjoints_ofBisimplicial_iff]
  intro h
  obtain ⟨g, hg⟩ := (h (monoidNerve.arrow UnboundedEnd.succ)).2
  exact not_isAdjointPair_unboundedEnd_succ g hg

/-! ### Lines graded by a monoid: the triangle identities -/

section Lines

variable {A : Type u} [Monoid A]

/-- In the double nerve of the lines graded by a monoid, over the field with two elements, a
4-simplex with edges of degrees `r', l, r, l'` presents an adjunction exactly when `l * r = 1`,
`r' * l = 1`, `r' = r` and `l = l'`. -/
theorem isAdjunctionCell_lineNerve_iff (ω : (((lineNerve A) _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjunctionCell (lineNerve A) ω ↔
      lineNerve.entry ω 1 2 * lineNerve.entry ω 2 3 = 1 ∧
        lineNerve.entry ω 0 1 * lineNerve.entry ω 1 2 = 1 ∧
        lineNerve.entry ω 0 1 = lineNerve.entry ω 2 3 ∧
        lineNerve.entry ω 1 2 = lineNerve.entry ω 3 4 :=
  (unitCounitCell_iff_adjunctionArrows ω).trans (lineNerve.cell_iff ω)

/-- Among the lines graded by a monoid, the line of degree `x` is left adjoint to the line of
degree `y` exactly when `x * y = 1` and `y * x = 1`: a unit and a counit that satisfy the
triangle identities are not zero maps, and a map that is not zero joins lines of the same
degree. -/
theorem isAdjointPair_lineNerve_iff (x y : A) :
    AdmitsAdjoints.IsAdjointPair (lineNerve A) (lineNerve.arrow x) (lineNerve.arrow y) ↔
      x * y = 1 ∧ y * x = 1 := by
  have h := lineNerve.exists_simplex_edges_iff (fun ω => isAdjunctionCell_lineNerve_iff ω)
    (lineNerve.arrow x) (lineNerve.arrow y)
  rw [lineNerve.entry_arrow, lineNerve.entry_arrow] at h
  exact h

/-- Among the lines graded by a monoid there are, for all degrees `x` and `y`, a 2-morphism from
the unit line to the line of degree `x * y` and a 2-morphism from the line of degree `y * x` to
the unit line: the zero maps. -/
theorem exists_unit_counit_lineNerve (x y : A) :
    (∃ u : HoArrow ((lineNerve A) _⦋1⦌),
      u.src = lineNerve.arrow 1 ∧ u.tgt = lineNerve.arrow (x * y)) ∧
    ∃ v : HoArrow ((lineNerve A) _⦋1⦌),
      v.src = lineNerve.arrow (y * x) ∧ v.tgt = lineNerve.arrow 1 :=
  ⟨lineNerve.exists_src_tgt _ _, lineNerve.exists_src_tgt _ _⟩

/-- A unit `η`, a counit `ε`, their copies `η'`, `ε'` and four whiskerings that satisfy, for a
4-simplex `ω` and arrows `T`, `T'`, every condition of `AdmitsAdjoints.IsAdjunctionCell` except
the one that makes `ε'` the copy of `ε`: the counit `ε` satisfies the second triangle identity
with `η`, and `ε'` is some counit that satisfies the first one. -/
def AdmitsAdjoints.IsCellUpToCounits (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (T T' : HoArrow (Y _⦋2⦌))
    (η ε η' ε' lη εl ηr rε : HoArrow (Y _⦋1⦌)) : Prop :=
  T.src = triangleOf Y ω 0 1 2 ∧ T.tgt = triangleOf Y ω 2 3 4 ∧
  HoArrow.IsComposite T T' (HoArrow.id T.src) ∧ HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
  η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
  ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 ∧
  HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) η η' ∧
  AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 0 1 1) (triangleOf Y ω 0 1 3)
    (HoArrow.id (edgeOf Y ω 0 1)) η ηr ∧
  AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 0 2 3) (triangleOf Y ω 2 2 3)
    ε (HoArrow.id (edgeOf Y ω 2 3)) rε ∧
  AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 3 3 4) (triangleOf Y ω 1 3 4)
    η' (HoArrow.id (edgeOf Y ω 3 4)) lη ∧
  AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 1 2 4) (triangleOf Y ω 1 2 2)
    (HoArrow.id (edgeOf Y ω 1 2)) ε' εl ∧
  (∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite lη εl z ∧
    HoArrow.IsComposite (T.map (Y.δ 0)) z (HoArrow.id (edgeOf Y ω 1 2))) ∧
  ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite ηr rε z ∧
    HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id (edgeOf Y ω 0 1))

/-- Lemma 2.3.8 of Lurie on the lines graded by a monoid: a counit that satisfies the first
triangle identity with a unit and a counit that satisfies the second triangle identity with the
same unit are equal, so that the unit is the unit of an adjunction. In the presentation of an
adjunction by a 4-simplex `ω` the two counits `ε'` and `ε` are compared through the
identification `T'` of the two copies: if a unit, two counits and their whiskerings satisfy
every condition of `AdmitsAdjoints.IsAdjunctionCell` except the one that compares the two
counits (`AdmitsAdjoints.IsCellUpToCounits`), then they satisfy that one as well, and `ω`
presents an adjunction. Among the lines this is not automatic: between the same two lines there
is, besides the identity, the zero map, which satisfies neither triangle identity. -/
theorem isAdjunctionCell_lineNerve_of_triangle_identities
    (ω : (((lineNerve A) _⦋4⦌) _⦋0⦌) _⦋0⦌) (T T' : HoArrow ((lineNerve A) _⦋2⦌))
    (η ε η' ε' lη εl ηr rε : HoArrow ((lineNerve A) _⦋1⦌))
    (h : AdmitsAdjoints.IsCellUpToCounits (lineNerve A) ω T T' η ε η' ε' lη εl ηr rε) :
    HoArrow.IsComposite (T'.map ((lineNerve A).δ 1)) ε ε' ∧
      AdmitsAdjoints.IsAdjunctionCell (lineNerve A) ω := by
  obtain ⟨hts, htt, h₁, h₂, hηs, hηt, hεs, hεt, hunit, ⟨c, hcs, hct, hc, rfl, rfl⟩,
    ⟨d, hds, hdt, rfl, hd, rfl⟩, ⟨a, has, hat, rfl, ha, rfl⟩, ⟨b, hbs, hbt, hb, rfl, rfl⟩,
    hupper, hlower⟩ := h
  have key : HoArrow.IsComposite (T'.map ((lineNerve A).δ 1)) (d.map ((lineNerve A).δ 2))
      (b.map ((lineNerve A).δ 0)) := by
    have ct' : lineNerve.coeff T' = true := by
      have := lineNerve.coeff_of_isComposite h₂
      rw [lineNerve.coeff_id, eq_comm, Bool.and_eq_true] at this
      exact this.1
    obtain ⟨z, hz, hz'⟩ := hupper
    obtain ⟨z', hw, hw'⟩ := hlower
    have cz : lineNerve.coeff z = true := by
      have := lineNerve.coeff_of_isComposite hz'
      rw [lineNerve.coeff_id, eq_comm, Bool.and_eq_true] at this
      exact this.2
    have cb : lineNerve.coeff (b.map ((lineNerve A).δ 0)) = true := by
      have h := lineNerve.coeff_of_isComposite hz
      rw [cz, eq_comm, Bool.and_eq_true] at h
      have h' := lineNerve.coeff_map_δ_one b
      rw [h.2, eq_comm, Bool.and_eq_true] at h'
      exact h'.2
    have cz' : lineNerve.coeff z' = true := by
      have := lineNerve.coeff_of_isComposite hw'
      rw [lineNerve.coeff_id, eq_comm, Bool.and_eq_true] at this
      exact this.1
    have cd : lineNerve.coeff (d.map ((lineNerve A).δ 2)) = true := by
      have h := lineNerve.coeff_of_isComposite hw
      rw [cz', eq_comm, Bool.and_eq_true] at h
      have h' := lineNerve.coeff_map_δ_one d
      rw [h.2, eq_comm, Bool.and_eq_true] at h'
      exact h'.1
    have ct'1 := lineNerve.coeff_map_of_coeff ct' ((lineNerve A).δ 1)
    have e1 := lineNerve.src_eq_tgt_of_coeff ct'1
    rw [lineNerve.eq_id_of_coeff ct'1, lineNerve.eq_id_of_coeff cd, lineNerve.eq_id_of_coeff cb]
    have p12 : (T'.map ((lineNerve A).δ 1)).src = (d.map ((lineNerve A).δ 2)).src := by
      rw [e1, HoArrow.tgt_map, HoArrow.src_map, h₂.endpoints.1, hts, hds]
      apply lineNerve.ext_one
      simp (disch := decide) only [lineNerve.entry_δ_one, lineNerve.entry_δ_two,
        lineNerve.entry_triangleOf_zero_two, lineNerve.entry_triangleOf_zero_one]
    have p13 : (T'.map ((lineNerve A).δ 1)).src = (b.map ((lineNerve A).δ 0)).src := by
      rw [HoArrow.src_map, HoArrow.src_map, ← h₁.endpoints.1, htt, hbs]
      apply lineNerve.ext_one
      simp (disch := decide) only [lineNerve.entry_δ_one, lineNerve.entry_δ_zero,
        lineNerve.entry_triangleOf_zero_two, lineNerve.entry_triangleOf_one_two]
    rw [← p12, ← p13]
    exact HoArrow.isComposite_id _
  exact ⟨key, T, T', _, _, _, _, _, _, _, _, hts, htt, h₁, h₂, hηs, hηt, hεs, hεt, hunit, key,
    ⟨c, hcs, hct, hc, rfl, rfl⟩, ⟨d, hds, hdt, rfl, hd, rfl⟩, ⟨a, has, hat, rfl, ha, rfl⟩,
    ⟨b, hbs, hbt, hb, rfl, rfl⟩, hupper, hlower⟩

/-- The lines graded by a monoid admit adjoints for 1-morphisms exactly when every degree is
invertible: when the monoid is a group. -/
theorem admitsAdjoints_lineNerve_iff :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (lineNerve A)) ↔
      ∀ x : A, IsUnit x := by
  rw [admitsAdjoints_ofBisimplicial_iff]
  constructor
  · intro h x
    obtain ⟨-, ⟨g, hg⟩⟩ := h (lineNerve.arrow x)
    rw [← lineNerve.arrow_entry g, isAdjointPair_lineNerve_iff] at hg
    exact isUnit_iff_exists.2 ⟨_, hg⟩
  · intro h f
    obtain ⟨y, h1, h2⟩ := isUnit_iff_exists.1 (h (lineNerve.entry f 0 1))
    refine ⟨⟨lineNerve.arrow y, ?_⟩, ⟨lineNerve.arrow y, ?_⟩⟩
    · rw [← lineNerve.arrow_entry f, isAdjointPair_lineNerve_iff]
      exact ⟨h2, h1⟩
    · rw [← lineNerve.arrow_entry f, isAdjointPair_lineNerve_iff]
      exact ⟨h1, h2⟩

end Lines

/-- Among the lines graded by the integers under addition, the line of degree `a` is left
adjoint to the line of degree `-a`. -/
theorem isAdjointPair_lineNerve_int (a : ℤ) :
    AdmitsAdjoints.IsAdjointPair (lineNerve (Multiplicative ℤ))
      (lineNerve.arrow (Multiplicative.ofAdd a)) (lineNerve.arrow (Multiplicative.ofAdd (-a))) := by
  rw [isAdjointPair_lineNerve_iff]
  exact ⟨congrArg Multiplicative.ofAdd (add_neg_cancel a),
    congrArg Multiplicative.ofAdd (neg_add_cancel a)⟩

/-- A unit and a counit do not make an adjunction without the triangle identities: among the
lines graded by the natural numbers under addition, the zero maps are a 2-morphism from the unit
line to the line of degree `1 + n` and a 2-morphism from the line of degree `n + 1` to the unit
line, but the line of degree `1` is not left adjoint to the line of degree `n`. -/
theorem not_isAdjointPair_lineNerve_nat (n : ℕ) :
    (∃ u : HoArrow ((lineNerve (Multiplicative ℕ)) _⦋1⦌), u.src = lineNerve.arrow 1 ∧
      u.tgt = lineNerve.arrow (Multiplicative.ofAdd 1 * Multiplicative.ofAdd n)) ∧
    (∃ v : HoArrow ((lineNerve (Multiplicative ℕ)) _⦋1⦌),
      v.src = lineNerve.arrow (Multiplicative.ofAdd n * Multiplicative.ofAdd 1) ∧
      v.tgt = lineNerve.arrow 1) ∧
    ¬ AdmitsAdjoints.IsAdjointPair (lineNerve (Multiplicative ℕ))
      (lineNerve.arrow (Multiplicative.ofAdd 1)) (lineNerve.arrow (Multiplicative.ofAdd n)) := by
  refine ⟨(exists_unit_counit_lineNerve _ _).1, (exists_unit_counit_lineNerve _ _).2, ?_⟩
  rw [isAdjointPair_lineNerve_iff]
  rintro ⟨h, -⟩
  have : (1 : ℕ) + n = 0 := congrArg Multiplicative.toAdd h
  omega

/-! ### Adjoints for the morphisms of the highest dimension -/

section ConstRows

/-- In a constant simplicial space on a discrete space every arrow of the homotopy category is
an endomorphism: its source and its target are equal. -/
theorem HoArrow.src_eq_tgt_of_const (S : Type u)
    (u : HoArrow ((Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj S))) : u.src = u.tgt := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges _ f
  exact (e₁.src_eq.symm.trans e₁.tgt_eq).symm.trans (e₂.src_eq.symm.trans e₂.tgt_eq)

/-- In a simplicial set `K`, regarded as having only identity 2-morphisms, composites are chosen by
triangles and need not be unique. A 4-simplex `ω` presents an adjunction there exactly when the
pairs `ω_{01}`, `ω_{12}` and `ω_{23}`, `ω_{34}` have the same composition triangle and the triangles
that compose two successive edges to an identity are degenerate: when the two 1-morphisms are
strictly inverse to each other. -/
theorem isAdjunctionCell_const_discrete_iff (K : SSet.{u}) (ω : K _⦋4⦌) :
    AdmitsAdjoints.IsAdjunctionCell ((K ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ) ω ↔
      let t := triangleOf ((K ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ) ω
      t 0 1 2 = t 2 3 4 ∧ t 0 1 3 = t 0 1 1 ∧ t 0 2 3 = t 2 2 3 ∧ t 1 2 4 = t 1 2 2 ∧
        t 1 3 4 = t 3 3 4 := by
  refine ⟨fun h => ?_, fun h => isAdjunctionCell_of_inverse h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2⟩
  obtain ⟨A, B, C, D, T, -, hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, -⟩ :=
    (unitCounitCell_iff_adjunctionArrows _).1 h
  have h (W : HoArrow (((K ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ) _⦋2⦌)) :
      W.src = W.tgt := HoArrow.src_eq_tgt_of_const (K.obj (op ⦋2⦌)) W
  exact ⟨hTs.symm.trans ((h T).trans hTt), hCt.symm.trans ((h C).symm.trans hCs),
    hDs.symm.trans ((h D).trans hDt), hBs.symm.trans ((h B).trans hBt),
    hAt.symm.trans ((h A).symm.trans hAs)⟩

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- For a bisimplicial space `Y` regarded as a 2-uple simplicial space, the bisimplicial space
of 2-morphisms and 3-morphisms is the simplicial space `Y_{1,•}` of 1-morphisms and
2-morphisms, constant in its second direction: there are only identity 3-morphisms. -/
noncomputable def cellsTopIso :
    (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 Y).cells 2 ≅
      Y.obj (op ⦋1⦌) ⋙ Functor.const SimplexCategoryᵒᵖ :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    change ((Y.map (𝟙 (op ⦋1⦌))).app a ≫ (Y.obj (op ⦋1⦌)).map (𝟙 a)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Y.map_id, (Y.obj (op ⦋1⦌)).map_id]
    rfl)) (by
    intro a a' f
    apply NatTrans.ext
    funext b
    change ((Y.map (𝟙 (op ⦋1⦌))).app a ≫ (Y.obj (op ⦋1⦌)).map f) ≫ 𝟙 _ =
      𝟙 _ ≫ (Y.obj (op ⦋1⦌)).map f
    rw [Y.map_id]
    simp)

/-- When the only 2-morphisms between 1-morphisms are identities, a 1-morphism with a right
adjoint is invertible: in the nerve of a preorder `P`, taken constant in the second direction,
an inequality `p ≤ q` with a right adjoint satisfies `q ≤ p`. -/
theorem AdmitsAdjoints.IsAdjointPair.le_of_const_orderSpace {P : Type u} [Preorder P]
    {f g : (((orderSpace P ⋙ Functor.const SimplexCategoryᵒᵖ) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair (orderSpace P ⋙ Functor.const SimplexCategoryᵒᵖ) f g) :
    (show Fin 2 →o P from f) 1 ≤ (show Fin 2 →o P from f) 0 := by
  obtain ⟨ω, hω, ⟨e, -, hes, het⟩, -⟩ := h
  obtain ⟨A, -, -, -, -, -, hAs, hAt, -⟩ := (unitCounitCell_iff_adjunctionArrows ω).1 hω
  have hA := hAs.symm.trans
    ((HoArrow.src_eq_tgt_of_const ((orderNerve P).obj (op ⦋2⦌)) A).trans hAt)
  have he := hes.symm.trans
    ((HoArrow.src_eq_tgt_of_const ((orderNerve P).obj (op ⦋1⦌)) e).trans het)
  have h31 : (show Fin 5 →o P from ω) 3 = (show Fin 5 →o P from ω) 1 :=
    congrArg (fun t => (show Fin 3 →o P from t) 0) hA
  have h0 : (show Fin 2 →o P from f) 0 = (show Fin 5 →o P from ω) 1 :=
    congrArg (fun t => (show Fin 2 →o P from t) 0) he
  have h1 : (show Fin 2 →o P from f) 1 = (show Fin 5 →o P from ω) 2 :=
    congrArg (fun t => (show Fin 2 →o P from t) 1) he
  rw [h0, h1, ← h31]
  exact (show Fin 5 →o P from ω).monotone (by decide)

/-- The ordered group of integers, a 2-category in which every 1-morphism has adjoints, does
not admit adjoints for 2-morphisms when it is regarded as having only identity 3-morphisms:
the 2-morphism `0 ≤ 1` is not invertible. -/
theorem not_admitsAdjoints_two_int :
    ¬ AdmitsAdjoints 2
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ))) := by
  rw [admitsAdjoints_iff_of_iso (cellsTopIso (monoidNerve (Multiplicative ℤ)))]
  intro h
  have hle : MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1 ≤
      MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1 := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact Multiplicative.ofAdd_le.2 zero_le_one
  obtain ⟨g, hg⟩ := (h (orderNerve.edge _ _ hle)).2
  have h2 := (MonoidChain.le_iff_one _ _).1 hg.le_of_const_orderSpace
  change (MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1).1 0 1 ≤
    (MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1).1 0 1 at h2
  rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h2
  exact absurd (Multiplicative.ofAdd_le.1 h2) (by decide)

end ConstRows

section Extension

/-- For a simplicial space `W` regarded as a 2-uple simplicial space that is constant in its
second index, the bisimplicial space of 1-morphisms and 2-morphisms is `W`, constant in its
second direction: there are only identity 2-morphisms. -/
noncomputable def cellsExtensionIso (W : SimplicialObject SSet.{u}) :
    (NUpleSimplicialSpace.ofSimplicial.obj W).extension.cells 1 ≅
      W ⋙ Functor.const SimplexCategoryᵒᵖ :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    change W.map (𝟙 a) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [W.map_id])) (by
    intro a a' f
    apply NatTrans.ext
    funext b
    change W.map f ≫ 𝟙 _ = 𝟙 _ ≫ W.map f
    simp)

/-- Regarded with identity 2-morphisms only, the nerve of a preorder admits adjoints for
1-morphisms only when every inequality can be reversed: a category regarded as a 2-category
does not admit adjoints for 1-morphisms unless it is a groupoid. -/
theorem le_of_admitsAdjoints_extension_orderSpace {P : Type u} [Preorder P]
    (h : AdmitsAdjoints 1 (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)).extension)
    {p q : P} (hpq : p ≤ q) : q ≤ p := by
  rw [admitsAdjoints_iff_of_iso (cellsExtensionIso (orderSpace P))] at h
  obtain ⟨g, hg⟩ := (h (orderNerve.edge p q hpq)).2
  exact hg.le_of_const_orderSpace

/-- Regarded with identity 2-morphisms only, an inequality `p ≤ q` of a preorder that can be
reversed is left adjoint to the reversed inequality: an isomorphism between two objects, which
may be different, is adjoint to its inverse. -/
theorem isAdjointPair_edge_of_le {P : Type u} [Preorder P] {p q : P} (hpq : p ≤ q)
    (hqp : q ≤ p) :
    AdmitsAdjoints.IsAdjointPair (orderSpace P ⋙ Functor.const SimplexCategoryᵒᵖ)
      (orderNerve.edge p q hpq) (orderNerve.edge q p hqp) := by
  let ω : Fin 5 →o P :=
    ⟨![q, p, q, p, q], fun i j _ => by fin_cases i <;> fin_cases j <;> simp [hpq, hqp]⟩
  have tri (a b c a' b' c' : Fin 5) (h : ω a = ω a' ∧ ω (a ⊔ b) = ω (a' ⊔ b') ∧
      ω (a ⊔ b ⊔ c) = ω (a' ⊔ b' ⊔ c')) :
      triangleOf (orderSpace P ⋙ Functor.const SimplexCategoryᵒᵖ) ω a b c =
        triangleOf (orderSpace P ⋙ Functor.const SimplexCategoryᵒᵖ) ω a' b' c' :=
    OrderHom.ext _ _ (funext fun i => by
      fin_cases i
      exacts [h.1, h.2.1, h.2.2])
  refine ⟨ω, (unitCounitCell_iff_adjunctionArrows _).2 ?_,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ?_⟩, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ?_⟩⟩
  · rw [tri 1 3 4 3 3 4 ⟨rfl, rfl, rfl⟩, tri 1 2 4 1 2 2 ⟨rfl, rfl, rfl⟩,
      tri 0 1 3 0 1 1 ⟨rfl, rfl, rfl⟩, tri 0 2 3 2 2 3 ⟨rfl, rfl, rfl⟩,
      tri 2 3 4 0 1 2 ⟨rfl, rfl, rfl⟩]
    refine adjunctionArrows_of_faces _ _ _ _ _ _ _ _ _ _ _ _ (orderNerve.edge p p le_rfl)
      (orderNerve.edge q q le_rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)
  · exact OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)
  · exact OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)

/-- Regarded with identity 2-morphisms only, the nerve of a preorder admits adjoints for
1-morphisms exactly when every inequality can be reversed, that is, when it is a groupoid. -/
theorem admitsAdjoints_extension_orderSpace_iff {P : Type u} [Preorder P] :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)).extension ↔
      ∀ p q : P, p ≤ q → q ≤ p := by
  refine ⟨fun h p q => le_of_admitsAdjoints_extension_orderSpace h, fun hP => ?_⟩
  rw [admitsAdjoints_iff_of_iso (cellsExtensionIso (orderSpace P))]
  intro f
  have hf := (show Fin 2 →o P from f).monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [orderNerve.edge_eta f]
  exact ⟨⟨_, isAdjointPair_edge_of_le (hP _ _ hf) hf⟩,
    ⟨_, isAdjointPair_edge_of_le hf (hP _ _ hf)⟩⟩

end Extension

/-! ### The line and the zero space: an adjunction by zero maps -/

section ZeroLine

/-- The chain of four zero spaces presents an adjunction of the zero space with itself, with
zero maps as unit and counit. -/
theorem isAdjunctionCell_zeroLineNerve_zeroPoint :
    AdmitsAdjoints.IsAdjunctionCell zeroLineNerve (zeroLineNerve.zeroPoint 4) :=
  (unitCounitCell_iff_adjunctionArrows _).2 zeroLineNerve.adjunctionArrows_zeroPoint

/-- In the 2-category with one object whose 1-morphisms are the line and the zero space, the
zero space is adjoint to itself, although it is not invertible. -/
theorem isAdjointPair_zeroLineNerve_zeroPoint :
    AdmitsAdjoints.IsAdjointPair zeroLineNerve (zeroLineNerve.zeroPoint 1)
      (zeroLineNerve.zeroPoint 1) :=
  ⟨zeroLineNerve.zeroPoint 4, isAdjunctionCell_zeroLineNerve_zeroPoint,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, MonoidChain.ext_val (by decide)⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, MonoidChain.ext_val (by decide)⟩⟩

/-- Every 1-morphism of the 2-category of the line and the zero space is adjoint to itself. -/
theorem isAdjointPair_zeroLineNerve_self (f : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair zeroLineNerve f f := by
  by_cases h : zeroLineNerve.isLine f 0 1 = true
  · have hf : f = degenerateSimplex zeroLineNerve 1 (zeroLineNerve.zeroPoint 0) :=
      zeroLineNerve.ext_one (h.trans (zeroLineNerve.isLine_degenerateSimplex _).symm)
    rw [hf]
    exact isAdjointPair_degenerateSimplex _
  · have hf : f = zeroLineNerve.zeroPoint 1 :=
      zeroLineNerve.ext_one (Bool.eq_false_iff.2 h)
    rw [hf]
    exact isAdjointPair_zeroLineNerve_zeroPoint

/-- The 2-category of the line and the zero space admits adjoints for 1-morphisms. -/
theorem admitsAdjoints_zeroLineNerve :
    AdmitsAdjoints 1 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve) :=
  (admitsAdjoints_ofBisimplicial_iff zeroLineNerve).2 fun f =>
    ⟨⟨f, isAdjointPair_zeroLineNerve_self f⟩, ⟨f, isAdjointPair_zeroLineNerve_self f⟩⟩

/-- When the only 2-morphisms between 1-morphisms are identities, a map from the line with a
right adjoint ends at the line: in the nerve of the category of the line and the zero space,
taken constant in the second direction, the zero map from the line to the zero space has no
right adjoint. -/
theorem AdmitsAdjoints.IsAdjointPair.isLine_of_const_zeroLineRow
    {f g : ((((zeroLineRow 1 ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair
      ((zeroLineRow 1 ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ) f g)
    (hf : ((show MonoidChain (ZeroLineChain 1) 1 from f).1 0 1).val 0 0 = true) :
    ((show MonoidChain (ZeroLineChain 1) 1 from f).1 0 1).val 1 1 = true := by
  obtain ⟨ω, hω, ⟨e, -, hes, het⟩, -⟩ := h
  obtain ⟨A, -, -, -, -, -, hAs, hAt, -⟩ := (unitCounitCell_iff_adjunctionArrows ω).1 hω
  have hA := hAs.symm.trans
    ((HoArrow.src_eq_tgt_of_const ((zeroLineRow 1).obj (op ⦋2⦌)) A).trans hAt)
  have he := hes.symm.trans
    ((HoArrow.src_eq_tgt_of_const ((zeroLineRow 1).obj (op ⦋1⦌)) e).trans het)
  have h31 : ((show MonoidChain (ZeroLineChain 4) 1 from ω).1 0 1).val 3 3 =
      ((show MonoidChain (ZeroLineChain 4) 1 from ω).1 0 1).val 1 3 :=
    congrArg (fun t => ((show MonoidChain (ZeroLineChain 2) 1 from t).1 0 1).val 0 1) hA
  have h33 : ((show MonoidChain (ZeroLineChain 4) 1 from ω).1 0 1).val 3 3 =
      ((show MonoidChain (ZeroLineChain 4) 1 from ω).1 0 1).val 1 1 :=
    congrArg (fun t => ((show MonoidChain (ZeroLineChain 2) 1 from t).1 0 1).val 0 0) hA
  have h0 : ((show MonoidChain (ZeroLineChain 1) 1 from f).1 0 1).val 0 0 =
      ((show MonoidChain (ZeroLineChain 4) 1 from ω).1 0 1).val 1 1 :=
    congrArg (fun t => ((show MonoidChain (ZeroLineChain 1) 1 from t).1 0 1).val 0 0) he
  have h1 : ((show MonoidChain (ZeroLineChain 1) 1 from f).1 0 1).val 1 1 =
      ((show MonoidChain (ZeroLineChain 4) 1 from ω).1 0 1).val 2 2 :=
    congrArg (fun t => ((show MonoidChain (ZeroLineChain 1) 1 from t).1 0 1).val 1 1) he
  rw [h1]
  exact ((show MonoidChain (ZeroLineChain 4) 1 from ω).1 0 1).val_self_of_val (a := 1) (b := 2)
    (c := 3) (by decide) (by decide) (h31.symm.trans (h33.trans (h0.symm.trans hf)))

end ZeroLine

/-! ### Adjoints for morphisms of all dimensions -/

section HasAdjoints

variable {N : ℕ}

/-- With at most one index there is no dimension strictly between `0` and the number of
indices, and the condition is empty. -/
theorem hasAdjoints_of_le_one (X : NUpleSimplicialSpace.{u} N) (hN : N ≤ 1) : HasAdjoints X :=
  fun j h0 hj => absurd hj (by omega)

/-- With two indices, having adjoints means admitting adjoints for 1-morphisms. -/
theorem hasAdjoints_two_iff (X : NUpleSimplicialSpace.{u} 2) :
    HasAdjoints X ↔ AdmitsAdjoints 1 X := by
  constructor
  · intro h
    exact h 1 Nat.one_pos (by decide)
  · intro h j h0 h2
    obtain rfl : j = 1 := by omega
    exact h

/-- With three indices, having adjoints means admitting adjoints for 1-morphisms and for
2-morphisms. -/
theorem hasAdjoints_three_iff (X : NUpleSimplicialSpace.{u} 3) :
    HasAdjoints X ↔ AdmitsAdjoints 1 X ∧ AdmitsAdjoints 2 X := by
  constructor
  · intro h
    exact ⟨h 1 Nat.one_pos (by decide), h 2 (by decide) (by decide)⟩
  · intro h j h0 h3
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact h.1
    · exact h.2

/-- The double nerve of the ordered group of integers has adjoints. -/
theorem hasAdjoints_int :
    HasAdjoints
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ))) :=
  (hasAdjoints_two_iff _).2 admitsAdjoints_int

/-- The double nerve of the ordered monoid of natural numbers does not have adjoints. -/
theorem not_hasAdjoints_nat :
    ¬ HasAdjoints
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ))) :=
  fun h => not_admitsAdjoints_nat ((hasAdjoints_two_iff _).1 h)

end HasAdjoints

/-! ### Both triangle identities are needed: the zero space and the line -/

section OneSided

/-- Among the vector spaces of dimension at most one over the field with two elements, under the
tensor product, an adjoint pair consists of two lines or of two zero spaces: the first triangle
identity shows that the right adjoint of the line is the line, and the second one that the left
adjoint of the line is the line. -/
theorem isAdjointPair_zeroLineNerve_isLine_eq {f g : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair zeroLineNerve f g) :
    zeroLineNerve.isLine f 0 1 = zeroLineNerve.isLine g 0 1 := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  obtain ⟨A, B, C, D, T, T', -, hAt, -, -, -, hCt, -, -, hTs, hTt, hTT', hT'T, -, -, -, -, -,
    -, ⟨z, hz, hz'⟩, ⟨z', hw, hw'⟩⟩ := (unitCounitCell_iff_adjunctionArrows ω).1 hω
  have hf : zeroLineNerve.isLine f 0 1 = zeroLineNerve.isLine ω 1 2 := by
    have := zeroLineNerve.isLine_eq_of_isIso he 0 1
    rwa [hes, het, zeroLineNerve.isLine_edgeOf ω (by decide)] at this
  have hg : zeroLineNerve.isLine g 0 1 = zeroLineNerve.isLine ω 2 3 := by
    have := zeroLineNerve.isLine_eq_of_isIso he' 0 1
    rwa [hes', het', zeroLineNerve.isLine_edgeOf ω (by decide)] at this
  have h01 : zeroLineNerve.isLine ω 0 1 = zeroLineNerve.isLine ω 2 3 := by
    have := zeroLineNerve.isLine_eq_of_isIso (u := T) ⟨⟨T', hTT'⟩, ⟨T', hT'T⟩⟩ 0 1
    rwa [hTs, hTt, zeroLineNerve.isLine_triangleOf_zero_one ω 2 (by decide),
      zeroLineNerve.isLine_triangleOf_zero_one ω 4 (by decide)] at this
  have e14 := zeroLineNerve.isLine_and_isLine ω (p := 1) (q := 2) (r := 4) (by decide) (by decide)
  have e24 := zeroLineNerve.isLine_and_isLine ω (p := 2) (q := 3) (r := 4) (by decide) (by decide)
  have e03 := zeroLineNerve.isLine_and_isLine ω (p := 0) (q := 1) (r := 3) (by decide) (by decide)
  have e13 := zeroLineNerve.isLine_and_isLine ω (p := 1) (q := 2) (r := 3) (by decide) (by decide)
  have h1 : zeroLineNerve.isLine ω 1 2 = true → zeroLineNerve.isLine ω 2 3 = true := by
    intro h12
    have := zeroLineNerve.isLine_tgt_of_isComposite_left hz hz' 0 1
      ((zeroLineNerve.isLine_edgeOf ω (by decide)).trans h12)
    rw [HoArrow.tgt_map, hAt, zeroLineNerve.isLine_δ_one_triangleOf ω (by decide) (by decide),
      ← e14, ← e24, Bool.and_eq_true, Bool.and_eq_true] at this
    exact this.2.1
  have h2 : zeroLineNerve.isLine ω 2 3 = true → zeroLineNerve.isLine ω 1 2 = true := by
    intro h23
    have := zeroLineNerve.isLine_tgt_of_isComposite_right hw hw' 0 1
      ((zeroLineNerve.isLine_edgeOf ω (by decide)).trans (h01.trans h23))
    rw [HoArrow.tgt_map, hCt, zeroLineNerve.isLine_δ_one_triangleOf ω (by decide) (by decide),
      ← e03, ← e13, Bool.and_eq_true, Bool.and_eq_true] at this
    exact this.2.1
  rw [hf, hg, Bool.eq_iff_iff]
  exact ⟨h1, h2⟩

/-- The adjoint pairs among the line and the zero space are the two pairs of equal spaces. -/
theorem isAdjointPair_zeroLineNerve_iff (f g : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair zeroLineNerve f g ↔
      zeroLineNerve.isLine f 0 1 = zeroLineNerve.isLine g 0 1 := by
  refine ⟨isAdjointPair_zeroLineNerve_isLine_eq, fun h => ?_⟩
  rw [zeroLineNerve.ext_one h]
  exact isAdjointPair_zeroLineNerve_self g

/-- A unit and a counit with one triangle identity do not make an adjunction. Among the vector
spaces of dimension at most one over the field with two elements, the zero maps are a
2-morphism `c` from the identity 1-morphism, the line, to the zero space and a 2-morphism `v`
back, and `v` followed by `c` is the identity of the zero space; but `c` followed by `v` is not
the identity of the line, and the zero space and the line are not adjoint, in either order. -/
theorem not_isAdjointPair_zeroLineNerve_of_retract (x : ((zeroLineNerve _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    (∃ c v : HoArrow (zeroLineNerve _⦋1⦌),
      c.src = degenerateSimplex zeroLineNerve 1 x ∧ c.tgt = zeroLineNerve.zeroPoint 1 ∧
      v.src = zeroLineNerve.zeroPoint 1 ∧ v.tgt = degenerateSimplex zeroLineNerve 1 x ∧
      HoArrow.IsComposite v c (HoArrow.id (zeroLineNerve.zeroPoint 1)) ∧
      ¬ HoArrow.IsComposite c v (HoArrow.id (degenerateSimplex zeroLineNerve 1 x))) ∧
    ¬ AdmitsAdjoints.IsAdjointPair zeroLineNerve (zeroLineNerve.zeroPoint 1)
      (degenerateSimplex zeroLineNerve 1 x) ∧
    ¬ AdmitsAdjoints.IsAdjointPair zeroLineNerve (degenerateSimplex zeroLineNerve 1 x)
      (zeroLineNerve.zeroPoint 1) := by
  refine ⟨zeroLineNerve.exists_retract x, fun h => ?_, fun h => ?_⟩
  · have := isAdjointPair_zeroLineNerve_isLine_eq h
    rw [zeroLineNerve.isLine_degenerateSimplex] at this
    exact absurd this (by decide)
  · have := isAdjointPair_zeroLineNerve_isLine_eq h
    rw [zeroLineNerve.isLine_degenerateSimplex] at this
    exact absurd this (by decide)

end OneSided

/-! ### The recursive clause, suspensions and constant spaces -/

section Recursion

variable {N : ℕ}

/-- The functor putting the entry `⦋1⦌` in front of a multi-index. -/
def consOneFunctor (N : ℕ) : (Fin N → SimplexCategory) ⥤ (Fin (N + 1) → SimplexCategory) :=
  Functor.prod' ((Functor.const _).obj ⦋1⦌) (𝟭 _) ⋙ consFunctor N

/-- For `j ≥ 1` the multi-index `(1, …, 1, a, b, 0, …, 0)` with `j` entries `1` is the
multi-index with `j - 1` entries `1` behind a first entry `1`. -/
theorem cellIndexFunctor_succ {j : ℕ} (hj : 0 < j) :
    cellIndexFunctor (j + 1) (N + 1) = cellIndexFunctor j N ⋙ consOneFunctor N := by
  apply Functor.pi_ext
  intro i
  refine i.cases ?_ fun i' => ?_
  · show (if ((0 : Fin (N + 1)) : ℕ) + 1 < j + 1 then (Functor.const _).obj ⦋1⦌
      else if ((0 : Fin (N + 1)) : ℕ) + 1 = j + 1 then CategoryTheory.Prod.fst _ _
      else if ((0 : Fin (N + 1)) : ℕ) = j + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌) = (Functor.const _).obj ⦋1⦌
    rw [if_pos (by simpa using hj)]
  · show (if ((i'.succ : Fin (N + 1)) : ℕ) + 1 < j + 1 then (Functor.const _).obj ⦋1⦌
      else if ((i'.succ : Fin (N + 1)) : ℕ) + 1 = j + 1 then CategoryTheory.Prod.fst _ _
      else if ((i'.succ : Fin (N + 1)) : ℕ) = j + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌) =
      (if (i' : ℕ) + 1 < j then (Functor.const _).obj ⦋1⦌
      else if (i' : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
      else if (i' : ℕ) = j then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌)
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- For `j ≥ 1` the bisimplicial space of `(j + 1)`-morphisms and `(j + 2)`-morphisms of an
(n+1)-uple simplicial space `X` is the bisimplicial space of `j`-morphisms and
`(j + 1)`-morphisms of the n-uple simplicial space `X_{1, •}` of the 1-morphisms of `X`. -/
noncomputable def cellsSuccIso {j : ℕ} (hj : 0 < j) (X : NUpleSimplicialSpace.{u} (N + 1)) :
    X.cells (j + 1) ≅ (X.curry _⦋1⦌).cells j :=
  eqToIso (congrArg (fun F : SimplexCategory × SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory) =>
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ X))
    (cellIndexFunctor_succ hj))

/-- The recursive clause of the definition of adjoints: for `j ≥ 1` an (n+1)-uple simplicial
space `X` admits adjoints for `(j + 1)`-morphisms exactly when the n-uple simplicial space
`X_{1, •}` of its 1-morphisms, the union of its spaces of arrows between all pairs of objects,
admits adjoints for `j`-morphisms. -/
theorem admitsAdjoints_succ_iff {j : ℕ} (hj : 0 < j) (X : NUpleSimplicialSpace.{u} (N + 1)) :
    AdmitsAdjoints (j + 1) X ↔ AdmitsAdjoints j (X.curry _⦋1⦌) :=
  admitsAdjoints_iff_of_iso (cellsSuccIso hj X)

/-- An `∞`-groupoid has adjoints: the constant n-uple simplicial space on a space `K`, all of
whose morphisms are identities up to paths of `K`, admits adjoints for `j`-morphisms for
every `j`. -/
theorem admitsAdjoints_const (j : ℕ) (K : SSet.{u}) :
    AdmitsAdjoints j (NUpleSimplicialSpace.const N K) := by
  intro f
  have h := isAdjointPair_degenerateSimplex (Y := (NUpleSimplicialSpace.const N K).cells j) f
  exact ⟨⟨f, h⟩, ⟨f, h⟩⟩

/-- The constant n-uple simplicial space on a space has adjoints. -/
theorem hasAdjoints_const (K : SSet.{u}) : HasAdjoints (NUpleSimplicialSpace.const N K) :=
  fun j _ _ => admitsAdjoints_const j K

open NUpleSimplicialSpace in
/-- The recursive clause of the definition of adjoints on the suspension of an n-uple
simplicial space `Z`, the (n+1)-uple simplicial space with two objects `0` and `1` whose space
of arrows from `0` to `1` is `Z`, the other arrows being the two identities: for `j ≥ 1` it
admits adjoints for `(j + 1)`-morphisms exactly when `Z` admits adjoints for `j`-morphisms. -/
theorem admitsAdjoints_succ_suspension_iff {j : ℕ} (hj : 0 < j) (Z : NUpleSimplicialSpace.{u} N) :
    AdmitsAdjoints (j + 1) (suspension.obj Z) ↔ AdmitsAdjoints j Z := by
  rw [admitsAdjoints_succ_iff hj]
  constructor
  · intro h f
    let x : Z.Obj := (Z.map (show zeroIndex N ⟶ (cellIndexFunctor j N).obj (⦋1⦌, ⦋0⦌) from
      fun i => SimplexCategory.const ⦋0⦌ _ 0).op).app (op ⦋0⦌) f
    obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ :=
      h ((((cellsMap j (suspensionEdge Z)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
    exact ⟨⟨_, hg.map (cellsMap j (suspensionRetract Z x))⟩,
      ⟨_, hg'.map (cellsMap j (suspensionRetract Z x))⟩⟩
  · intro h f
    by_cases hf : IsConstantMap f.1.1.down
    · have key : (((((suspension.obj Z).curry _⦋1⦌).cells j).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f = f :=
        suspension_curry_one_map_eq_self Z _ f hf
      simp only [op_comp, Functor.map_comp] at key
      have h' := isAdjointPair_degenerateSimplex (Y := ((suspension.obj Z).curry _⦋1⦌).cells j)
        ((((((suspension.obj Z).curry _⦋1⦌).cells j).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f)
      have e : degenerateSimplex (((suspension.obj Z).curry _⦋1⦌).cells j) 1
          ((((((suspension.obj Z).curry _⦋1⦌).cells j).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f) = f := key
      rw [e] at h'
      exact ⟨⟨f, h'⟩, ⟨f, h'⟩⟩
    · obtain ⟨z, rfl⟩ := exists_suspensionEdge_app_eq Z f hf
      obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := h z
      exact ⟨⟨_, hg.map (cellsMap j (suspensionEdge Z))⟩,
        ⟨_, hg'.map (cellsMap j (suspensionEdge Z))⟩⟩

open NUpleSimplicialSpace in
/-- The recursive clause of the definition of adjoints, with the spaces of arrows between two
objects, on the suspension of `Z`: for `j ≥ 1` the suspension admits adjoints for
`(j + 1)`-morphisms exactly when, for all objects `x` and `y`, its n-uple simplicial space of
arrows from `x` to `y` admits adjoints for `j`-morphisms. These spaces of arrows are `Z` from
`0` to `1`, the point from an object to itself, and empty from `1` to `0`. -/
theorem admitsAdjoints_succ_suspension_iff_forall_homSpace {j : ℕ} (hj : 0 < j)
    (Z : NUpleSimplicialSpace.{u} N) :
    AdmitsAdjoints (j + 1) (suspension.obj Z) ↔
      ∀ x y : (suspension.obj Z).Obj, AdmitsAdjoints j ((suspension.obj Z).homSpace x y) := by
  rw [admitsAdjoints_succ_suspension_iff hj]
  have := isIso_suspensionToHom Z
  have key : AdmitsAdjoints j Z ↔ AdmitsAdjoints j
      ((suspension.obj Z).homSpace (suspensionPt Z 0) (suspensionPt Z 1)) :=
    admitsAdjoints_iff_of_nupleIso (asIso (suspensionToHom Z))
  constructor
  · intro h x y
    obtain ⟨i, rfl⟩ := exists_eq_suspensionPt Z x
    obtain ⟨i', rfl⟩ := exists_eq_suspensionPt Z y
    by_cases hi : i = i'
    · subst hi
      have := isIso_idHomMap_suspension Z i
      exact (admitsAdjoints_iff_of_nupleIso
        (asIso (idHomMap (suspension.obj Z) (suspensionPt Z i)))).1 (admitsAdjoints_const j Δ[0])
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · obtain rfl : i' = 1 := by omega
        exact key.1 h
      · obtain rfl : i' = 0 := by omega
        intro f
        exact ((isEmpty_homSpace_suspension_one_zero Z _).false f).elim
  · intro h
    exact key.2 (h _ _)

open NUpleSimplicialSpace in
/-- Adjoints for 2-morphisms in a 3-category with two objects. The suspension of the double
nerve of a preordered monoid `M` has two objects `0` and `1`, the elements of `M` as
2-morphisms between arrows from `0` to `1` and the inequalities as 3-morphisms. It admits
adjoints for 2-morphisms exactly when every element of `M` has a left and a right adjoint. -/
theorem admitsAdjoints_two_suspension_monoidNerve_iff {M : Type u} [Monoid M] [Preorder M]
    [MulLeftMono M] [MulRightMono M] :
    AdmitsAdjoints 2
        (suspension.obj (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M))) ↔
      ∀ x : M, (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 :=
  (admitsAdjoints_succ_suspension_iff Nat.one_pos _).trans admitsAdjoints_monoidNerve_iff

open NUpleSimplicialSpace in
/-- The suspension of the ordered group of integers admits adjoints for 2-morphisms, and the
suspension of the ordered monoid of natural numbers does not. -/
theorem admitsAdjoints_two_suspension_int_and_not_nat :
    AdmitsAdjoints 2 (suspension.obj
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℤ)))) ∧
      ¬ AdmitsAdjoints 2 (suspension.obj
        (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ)))) :=
  ⟨(admitsAdjoints_succ_suspension_iff Nat.one_pos _).2 admitsAdjoints_int,
    fun h => not_admitsAdjoints_nat ((admitsAdjoints_succ_suspension_iff Nat.one_pos _).1 h)⟩

end Recursion

/-! ### Having adjoints: monoidal posets, invertible 2-morphisms, one-sided adjoints -/

section HasAdjointsValues

/-- A preordered monoid `M` is a 2-category with one object. Its double nerve has adjoints
exactly when every element `x` of `M` has a left adjoint `y`, with `1 ≤ y * x` and `x * y ≤ 1`,
and a right adjoint `y`, with `1 ≤ x * y` and `y * x ≤ 1`: when `M` has duals. -/
theorem hasAdjoints_monoidNerve_iff {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M]
    [MulRightMono M] :
    HasAdjoints (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) ↔
      ∀ x : M, (∃ y, 1 ≤ y * x ∧ x * y ≤ 1) ∧ ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 :=
  (hasAdjoints_two_iff _).trans admitsAdjoints_monoidNerve_iff

/-- When every 2-morphism is invertible, here when the order of `M` is symmetric, the double
nerve of `M` has adjoints exactly when every 1-morphism is invertible. -/
theorem hasAdjoints_iff_forall_isUnit {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M]
    [MulRightMono M] (hM : ∀ a b : M, a ≤ b → b ≤ a) :
    HasAdjoints (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) ↔
      ∀ x : M, IsUnit x :=
  (hasAdjoints_two_iff _).trans (admitsAdjoints_iff_forall_isUnit hM)

/-- Left adjoints alone do not suffice: in the 2-category of unbounded monotone self-maps of
the natural numbers every 1-morphism has a left adjoint, but it does not have adjoints, because
the successor map has no right adjoint. -/
theorem not_hasAdjoints_unboundedEnd :
    ¬ HasAdjoints
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve UnboundedEnd)) :=
  fun h => not_admitsAdjoints_unboundedEnd ((hasAdjoints_two_iff _).1 h)

open NUpleSimplicialSpace in
/-- With three indices the 2-morphisms count as well: the suspension of the double nerve of the
ordered monoid of natural numbers, a 3-category with two objects, does not have adjoints,
because its 2-morphism `1` has no right adjoint. -/
theorem not_hasAdjoints_suspension_nat :
    ¬ HasAdjoints (suspension.obj
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve (Multiplicative ℕ)))) :=
  fun h => admitsAdjoints_two_suspension_int_and_not_nat.2 (h 2 (by decide) (by decide))

end HasAdjointsValues

end HigherCat

/-! ### Framed bordisms -/

namespace AdditionalLemmas

open CategoryTheory HigherBord HigherCat

/-- **Framed points have adjoints.** The symmetric monoidal `(∞, 1)`-category of framed bordisms of
dimension one is an `(∞, 2)`-category with one object: its 1-morphisms are the finite sets of framed
points, composed by disjoint union, and its 2-morphisms are the framed curves between them. Every
1-morphism has a left and a right adjoint, by curves that turn back. -/
theorem admitsAdjoints_one_framedPoints {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {k : PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) (hB : IsSymmetricMonoidal B) :
    AdmitsAdjoints 1 (deloopingSpace B) :=
  (FramedCurves.hasDuals hk hB).1

end AdditionalLemmas

/-! ### The ends of the unit and of the counit -/

namespace RefinedNotions.AdjunctionCells

universe u

open CategoryTheory Simplicial Opposite HigherCat
open AdjunctionEnds (vertexOf endOf vertexOf_map exists_unit_counit_ends)

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- When there are no paths between objects, here when all arrows of the homotopy category of
`Y_{0,•}` are identities, a 4-simplex `ω` that presents an adjunction is one between two objects,
with all ends fixed: `ω_0` and `ω_3` are the objects `ω_2` and `ω_1`, and there are a unit from the
identity of `ω_1` to `ω_{13}` and a counit from `ω_{02}` to the identity of `ω_2` that fix their
ends. -/
theorem exists_unit_counit_of_forall_eq_id (hY : IsSegalSpace (Y _⦋0⦌))
    (hd : ∀ u : HoArrow (Y _⦋0⦌), u = HoArrow.id u.src) {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjunctionCell Y ω) :
    vertexOf ω 0 = vertexOf ω 2 ∧ vertexOf ω 3 = vertexOf ω 1 ∧
      ∃ η ε : HoArrow (Y _⦋1⦌), η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
        ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 ∧
        (∀ i, endOf η i = HoArrow.id (vertexOf ω 1)) ∧
          ∀ i, endOf ε i = HoArrow.id (vertexOf ω 2) := by
  obtain ⟨T, η, ε, -, hs, ht, h₁, h₂, h₃, h₄, k₁, k₂, k₃, k₄⟩ := exists_unit_counit_ends hY h
  have hv (i : Fin 3) : vertexOf T.tgt i = vertexOf T.src i :=
    congrArg HoArrow.tgt (hd (endOf T i))
  have hη : vertexOf T.src 1 = vertexOf ω 1 :=
    (congrArg (vertexOf · 1) hs).trans (vertexOf_map ω _ 1)
  have hε : vertexOf T.src 0 = vertexOf ω 2 :=
    (hv 0).symm.trans ((congrArg (vertexOf · 0) ht).trans (vertexOf_map ω _ 0))
  refine ⟨?_, ?_, η, ε, h₁, h₂, h₃, h₄,
    Fin.forall_fin_two.2 ⟨k₁, k₂.trans ((hd _).trans (congrArg HoArrow.id hη))⟩,
    Fin.forall_fin_two.2 ⟨k₃.trans ((hd _).trans (congrArg HoArrow.id hε)), k₄⟩⟩
  · exact ((congrArg (vertexOf · 0) hs).trans (vertexOf_map ω _ 0)).symm.trans hε
  · exact ((congrArg (vertexOf · 1) ht).trans (vertexOf_map ω _ 1)).symm.trans ((hv 1).trans hη)

/-- The double nerve of a preordered monoid, a 2-category with one object, has no paths between
objects except the identity. -/
theorem isSegalSpace_and_eq_id_monoidNerve (M : Type u) [Monoid M] [Preorder M] [MulLeftMono M]
    [MulRightMono M] : IsSegalSpace ((monoidNerve M) _⦋0⦌) ∧
      ∀ u : HoArrow ((monoidNerve M) _⦋0⦌), u = HoArrow.id u.src := by
  have : Subsingleton (MonoidChain M 0) := ⟨fun a b => Subtype.ext (funext₂ fun i j =>
    have h : j ≤ i := (Subsingleton.elim (α := Fin 1) j i).le
    (a.2.1 i j h).trans (b.2.1 i j h).symm)⟩
  exact ⟨(NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff _).1
    (isNFoldSegal_ofSimplicial_orderSpace (MonoidChain M 0)), fun u =>
      HoArrow.ext_order (P := MonoidChain M 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- In a group, regarded as a category with one object and with discrete spaces of objects and of
1-morphisms, two elements are the edges `ω_{12}` and `ω_{23}` of a 4-simplex that presents an
adjunction only when they are inverse to each other. -/
theorem comp_eq_one_of_isAdjunctionCell {G : Type u} [Group G]
    (ω : ComposableArrows (SingleObj G) 4) (h : AdmitsAdjoints.IsAdjunctionCell
      ((nerve (SingleObj G) ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ) ω) :
    (show G from ω.map' 1 2 ≫ ω.map' 2 3) = 1 := by
  obtain ⟨-, h, -⟩ := (isAdjunctionCell_const_discrete_iff (nerve (SingleObj G)) ω).1 h
  have h' := congrArg (fun t : ComposableArrows (SingleObj G) 2 => (show G from t.map' 1 2)) h
  exact (ω.map_comp _ _).symm.trans (h'.trans (ω.map_id _))

end RefinedNotions.AdjunctionCells

/-! ### Horizontal composites -/

namespace RefinedNotions.HorizontalComposition

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat NUpleSimplicialSpace
open HorizontalComposites (cellArrow cellPoint)

/-- Let `a` and `b` be 2-morphisms between the short edges of two triangles `s` and `t` of an
(n + 2)-fold Segal space, all of them with the same fixed vertices. Their composite in the homotopy
2-category (`NUpleSimplicialSpace.horizontalComp`), moved to the long edges of `s` and `t` along
these triangles, is a horizontal composite of `a` and `b`. -/
theorem isHorizontalComposite_horizontalComp {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) {x y z : X.Obj} {s t : FibreCat X ![x, y, z]}
    (a : (X.firstEdge x y z).obj s ⟶ (X.firstEdge x y z).obj t)
    (b : (X.secondEdge x y z).obj s ⟶ (X.secondEdge x y z).obj t) :
    AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
      (cellArrow hX a) (cellArrow hX b) (cellArrow hX ((triangleCell hX x y z).hom.app s ≫
        (horizontalComp hX x y z).map (X := (X.twoEdges x y z).obj s)
          (Y := (X.twoEdges x y z).obj t) (a, b) ≫ (triangleCell hX x y z).inv.app t)) :=
  HorizontalComposites.isHorizontalComposite_horizontalComp hX a b

/-- If moreover the space of paths between any two objects of `X` is empty or contractible, this is
the only horizontal composite of `a` and `b`: the relation gives back the operation of the homotopy
2-category. -/
theorem isHorizontalComposite_iff_eq_horizontalComp {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) (h₀ : ∀ p q : (((X.cells 1) _⦋0⦌) _⦋0⦌) _⦋0⦌,
      Nonempty ((mapSpace ((X.cells 1) _⦋0⦌) p q) _⦋0⦌) →
        IsWeakEquivalence (toUnit (mapSpace ((X.cells 1) _⦋0⦌) p q)))
    {x y z : X.Obj} {s t : FibreCat X ![x, y, z]}
    (a : (X.firstEdge x y z).obj s ⟶ (X.firstEdge x y z).obj t)
    (b : (X.secondEdge x y z).obj s ⟶ (X.secondEdge x y z).obj t) (γ : HoArrow ((X.cells 1) _⦋1⦌)) :
    AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
        (cellArrow hX a) (cellArrow hX b) γ ↔
      γ = cellArrow hX ((triangleCell hX x y z).hom.app s ≫
        (horizontalComp hX x y z).map (X := (X.twoEdges x y z).obj s)
          (Y := (X.twoEdges x y z).obj t) (a, b) ≫ (triangleCell hX x y z).inv.app t) :=
  HorizontalComposites.isHorizontalComposite_iff_eq_horizontalComp hX h₀ a b

/-- Where the objects form a set `D`, as in every double nerve, two 2-morphisms have at most one
horizontal composite between given composites `s` and `t` of their ends: there is only one way to
glue them at the object where they meet. -/
theorem isHorizontalComposite_unique {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hY : ∀ b : ℕ, IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋b⦌)))
    {D : Type u} (e : Y _⦋0⦌ ≅ (Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj D))
    (s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌) (α β : HoArrow (Y _⦋1⦌)) :
    {γ | AdmitsAdjoints.IsHorizontalComposite Y s t α β γ}.Subsingleton :=
  fun _ h _ h' => HorizontalComposites.eq_of_isHorizontalComposite_of_discrete hY e h h'

/-- Among the lines graded by a monoid, over the field with two elements, horizontal composition is
the tensor product of maps. Let `α` be a map from the line `d₂ s` to the line `d₂ t`, and `β` one
from `d₀ s` to `d₀ t`. Their horizontal composite is the map from the tensor product `d₁ s` to the
tensor product `d₁ t` whose scalar is the product of the scalars of `α` and `β`. -/
theorem isHorizontalComposite_lineNerve_iff {A : Type u} [Monoid A]
    (s t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌) (α β γ : HoArrow ((lineNerve A) _⦋1⦌)) :
    AdmitsAdjoints.IsHorizontalComposite (lineNerve A) s t α β γ ↔
      (α.src = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) s ∧
        α.tgt = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t) ∧
      (β.src = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) s ∧
        β.tgt = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t) ∧
      (γ.src = (((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) s ∧
        γ.tgt = (((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t) ∧
      lineNerve.coeff γ = (lineNerve.coeff α && lineNerve.coeff β) :=
  HorizontalComposites.isHorizontalComposite_lineNerve_iff

end RefinedNotions.HorizontalComposition

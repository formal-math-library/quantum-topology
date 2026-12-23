/-
Tests for the isomorphisms of determinant lines of glued surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.EmptyUnion
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.UnionSplitting
import Canon.FurtherNotions.OpenClosedModuli.OutgoingLine

/-!
# Tests for the isomorphisms of determinant lines of glued surfaces

* Composites and disjoint unions have exactly one natural isomorphism, and none of its multiples is
  natural.  It respects the degrees of sections.
* The isomorphisms for composites are associative and commute with maps of families.
* The isomorphism for a disjoint union is the one that the sum of the cohomology groups gives.
* The isomorphisms for disjoint unions are associative and commute with maps of families.  The empty
  surface is a unit.  The exchange of the parts changes them by the sign of graded lines.
  Composites of disjoint unions are disjoint unions of composites, up to such a sign.
* Strips and annuli of width zero are units.  The section of an annulus that is a unit has the
  coordinate `1` at the classes that have the value `1` on points and on the circle, anticlockwise.
* For surfaces without closed boundaries these are the isomorphisms of the exact sequence relative
  to the outgoing open boundaries.
-/

noncomputable section

namespace OutgoingLineSanity

open AlgebraicTopology CategoryTheory ChainFactorization Function Module Set TensorProduct
open FurtherNotions FurtherNotions.OpenClosedModuli _root_.StatementNotions.OpenModuli PairOrientation

universe u

variable {L K : Type u} [CommRing K] {d : ℤ} {α α' β β' γ γ' δ : OpenClosedBoundary L} {m n : ℕ}

variable (K d) in
/-- The determinant line of a family of surfaces. -/
abbrev Det (X : OpenClosedFamily α β n) : Type u := surfaceLine K d X.outgoingPart

section Composites

variable (K d) in
/-- The surface `V` is glued from `X` and `Y`; `iso` is an isomorphism for the two embeddings. -/
structure Composite (X : OpenClosedFamily α β n) (Y : OpenClosedFamily β γ n)
    (V : OpenClosedFamily α γ n) where
  left : ExtendedSimplex n → X.carrier → V.carrier
  right : ExtendedSimplex n → Y.carrier → V.carrier
  isComposite : OpenClosedFamily.IsComposite X Y V left right
  iso : Det K d Y ⊗[K] Det K d X ≃ₗ[K] Det K d V
  isGluing : IsGluing isComposite iso

/-- The embedding of the first piece, for all members of the family at once. -/
def Composite.leftMap {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {V : OpenClosedFamily α γ n} (a : Composite K d X Y V) (q : ExtendedSimplex n × X.carrier) :
    ExtendedSimplex n × V.carrier := (q.1, a.left q.1 q.2)

/-- The embedding of the second piece, for all members of the family at once. -/
def Composite.rightMap {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {V : OpenClosedFamily α γ n} (a : Composite K d X Y V) (q : ExtendedSimplex n × Y.carrier) :
    ExtendedSimplex n × V.carrier := (q.1, a.right q.1 q.2)

variable {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n} {V : OpenClosedFamily α γ n}

variable (K d) in
/-- A surface that is glued from `X` and `Y` has exactly one natural isomorphism
`det Y ⊗ det X → det (Y ∘ X)`. -/
theorem existsUnique_composite {i : ExtendedSimplex n → X.carrier → V.carrier}
    {j : ExtendedSimplex n → Y.carrier → V.carrier} (h : OpenClosedFamily.IsComposite X Y V i j) :
    ∃! φ : Det K d Y ⊗[K] Det K d X ≃ₗ[K] Det K d V, IsGluing h φ :=
  existsUnique_isGluing K d h

variable (K d) in
/-- Composable families of surfaces can be glued. -/
theorem exists_composite (X : OpenClosedFamily α β n) (Y : OpenClosedFamily β γ n) :
    ∃ V, Nonempty (Composite K d X Y V) :=
  (exists_isComposite X Y).imp fun _ ⟨_, _, h⟩ =>
    ⟨⟨_, _, h, _, (existsUnique_composite K d h).choose_spec.1⟩⟩

/-- No other multiple of the isomorphism is natural. -/
theorem isGluing_smul_iff (a : Composite K d X Y V) (r : Kˣ) :
    IsGluing a.isComposite (a.iso.trans (LinearEquiv.smulOfUnit r)) ↔ r = 1 :=
  have key := trans_smulOfUnit_eq_iff a.iso
    (exists_coordinate K d V (nonempty_orientation V).some).choose r
  ⟨fun H => key.1 ((existsUnique_composite K d a.isComposite).unique H a.isGluing),
    fun hr => (key.2 hr).symm ▸ a.isGluing⟩

/-- The isomorphism takes sections of the degrees `e'` and `e` to sections of degree `e' + e`. -/
theorem iso_mem (a : Composite K d X Y V) {e e' : ℤ} (y : Y.detSections K d e')
    (x : X.detSections K d e) : a.iso (y.1 ⊗ₜ x.1) ∈ V.detSections K d (e' + e) :=
  mem_detSections a.iso (isPairGluing_composite a.isComposite) y x

/-- Three surfaces can be glued in two ways, which give the same isomorphism. -/
theorem iso_assoc {Z : OpenClosedFamily γ δ n} {W : OpenClosedFamily β δ n}
    {T : OpenClosedFamily α δ n} (a : Composite K d X Y V) (b : Composite K d V Z T)
    (c : Composite K d Y Z W) : ∃ e : Composite K d X W T,
      (∀ p x, e.left p x = b.left p (a.left p x)) ∧
      (∀ p y, e.right p (c.left p y) = b.left p (a.right p y)) ∧
      (∀ p z, e.right p (c.right p z) = b.right p z) ∧
        ∀ x y z, b.iso (z ⊗ₜ a.iso (y ⊗ₜ x)) = e.iso (c.iso (z ⊗ₜ y) ⊗ₜ x) := by
  obtain ⟨m, hm, e₁, e₂⟩ := a.isComposite.assoc b.isComposite c.isComposite
  obtain ⟨ψ, hψ, -⟩ := existsUnique_composite K d hm
  exact ⟨⟨_, m, hm, ψ, hψ⟩, fun _ _ => rfl, e₁, e₂, tmul_assoc a.isComposite b.isComposite
    c.isComposite hm e₁ e₂ a.isGluing b.isGluing c.isGluing hψ⟩

/-- The pullback of sections along a map of families, which is an isomorphism of one family with the
pullback of another. -/
abbrev pull {X' : OpenClosedFamily α β m} (u : X'.simplex ⟶ X.simplex) : Det K d X → Det K d X' :=
  surfaceLine.pull _ _ (ModuliSimplex.isLineIso_total u)

/-- The isomorphisms commute with pullbacks. -/
theorem pull_iso {X' : OpenClosedFamily α β m} {Y' : OpenClosedFamily β γ m}
    {V' : OpenClosedFamily α γ m} (a : Composite K d X Y V) (a' : Composite K d X' Y' V')
    (u : X'.simplex ⟶ X.simplex) (v : Y'.simplex ⟶ Y.simplex) (w : V'.simplex ⟶ V.simplex)
    (hu : ModuliSimplex.total w ∘ a'.leftMap = a.leftMap ∘ ModuliSimplex.total u)
    (hv : ModuliSimplex.total w ∘ a'.rightMap = a.rightMap ∘ ModuliSimplex.total v) (x y) :
    pull w (a.iso (y ⊗ₜ x)) = a'.iso (pull v y ⊗ₜ pull u x) :=
  pull_tmul (isPairGluing_composite a.isComposite) (isPairGluing_composite a'.isComposite)
    a.isGluing a'.isGluing u v w (congrFun hu) (congrFun hv) _ _

end Composites

section Unions

variable (K d) in
/-- The surface `Z` is the disjoint union of `X` and `Y`; `iso` is an isomorphism for the two
embeddings. -/
structure DisjointUnion (X : OpenClosedFamily α α' n) (Y : OpenClosedFamily β β' n)
    (Z : OpenClosedFamily (α.union β) (α'.union β') n) where
  left : ExtendedSimplex n → X.carrier → Z.carrier
  right : ExtendedSimplex n → Y.carrier → Z.carrier
  isUnion : OpenClosedFamily.IsUnion X Y Z left right
  iso : Det K d X ⊗[K] Det K d Y ≃ₗ[K] Det K d Z
  isUnionIso : IsUnionIso isUnion iso

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
  {Z : OpenClosedFamily (α.union β) (α'.union β') n}

variable (K d) in
/-- A disjoint union has exactly one natural isomorphism `det X ⊗ det Y → det (X ∐ Y)`. -/
theorem existsUnique_union {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion X Y Z i j) :
    ∃! φ : Det K d X ⊗[K] Det K d Y ≃ₗ[K] Det K d Z, IsUnionIso h φ :=
  existsUnique_isUnionIso K d h

/-- The cohomology of a family of surfaces relative to its outgoing boundaries. -/
abbrev EndCohomology (X : OpenClosedFamily α β n) (k : ℕ) : Type :=
  relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ (outgoingEnds X) k

variable (K d) in
/-- **Agreement with the isomorphism of a direct sum.**  By restriction, the cohomology of a
disjoint union relative to its outgoing boundaries is the sum of that of the parts, `e₀` and `e₁` in
the degrees `0` and `1`.  The natural isomorphism `φ` is the one that this sum gives.  In the lines
of these groups, at the bases of the sums that are joined from bases `b₀`, `b₁` for `Y` and `a₀`,
`a₁` for `X`, the coordinate of `φ (x ⊗ₜ y)` is the product of those of `x` and `y`, with the sign
that exchanges `(det H¹(Y))⁻¹` with the line of `X`. -/
theorem isUnionIso_iff_sum {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion X Y Z i j) :
    ∃ (e₀ : EndCohomology Z 0 ≃ₗ[ℤ] EndCohomology Y 0 × EndCohomology X 0)
      (e₁ : EndCohomology Z 1 ≃ₗ[ℤ] EndCohomology Y 1 × EndCohomology X 1),
      (∀ c, IsRestriction (totalMap h.right.1.1) c (e₀ c).1 ∧
        IsRestriction (totalMap h.left.1.1) c (e₀ c).2) ∧
      (∀ c, IsRestriction (totalMap h.right.1.1) c (e₁ c).1 ∧
        IsRestriction (totalMap h.left.1.1) c (e₁ c).2) ∧
      ∀ φ : Det K d X ⊗[K] Det K d Y ≃ₗ[K] Det K d Z, IsUnionIso h φ ↔ ∀ x y x' y' z,
        IsEndRelative X x x' → IsEndRelative Y y y' → IsEndRelative Z (φ (x ⊗ₜ y)) z →
          ∀ {p q r s : ℕ} (b₀ : Basis (Fin p) ℤ (EndCohomology Y 0))
            (a₀ : Basis (Fin q) ℤ (EndCohomology X 0)) (b₁ : Basis (Fin r) ℤ (EndCohomology Y 1))
            (a₁ : Basis (Fin s) ℤ (EndCohomology X 1)),
            z.1 _ _ (((b₀.prod a₀).map e₀.symm).reindex finSumFinEquiv)
              (((b₁.prod a₁).map e₁.symm).reindex finSumFinEquiv) =
                (d * (r * (q + s))).negOnePow • (x'.1 _ _ a₀ a₁ * y'.1 _ _ b₀ b₁) :=
  ⟨_, _, fun _ => ⟨⟨_, rfl⟩, _, rfl⟩, fun _ => ⟨⟨_, rfl⟩, _, rfl⟩,
    fun _ => isUnionIso_iff_joinBasis h⟩

variable (K d) in
/-- Families of surfaces have disjoint unions. -/
theorem exists_disjointUnion (X : OpenClosedFamily α α' n) (Y : OpenClosedFamily β β' n) :
    ∃ Z, Nonempty (DisjointUnion K d X Y Z) :=
  (X.exists_isUnion Y).imp fun _ ⟨_, _, h⟩ =>
    ⟨⟨_, _, h, _, (existsUnique_union K d h).choose_spec.1⟩⟩

/-- No other multiple of the isomorphism is natural. -/
theorem isUnionIso_smul_iff (a : DisjointUnion K d X Y Z) (r : Kˣ) :
    IsUnionIso a.isUnion (a.iso.trans (LinearEquiv.smulOfUnit r)) ↔ r = 1 :=
  have key := trans_smulOfUnit_eq_iff a.iso
    (exists_coordinate K d Z (nonempty_orientation Z).some).choose r
  ⟨fun H => key.1 ((existsUnique_union K d a.isUnion).unique H a.isUnionIso),
    fun hr => (key.2 hr).symm ▸ a.isUnionIso⟩

variable (K d) in
/-- The exact sequence for the parts in the other order gives an isomorphism that differs by the
sign of graded lines. -/
theorem tmul_comm {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion X Y Z i j) :
    ∃ (φ : Det K d X ⊗[K] Det K d Y ≃ₗ[K] Det K d Z) (ψ : Det K d Y ⊗[K] Det K d X ≃ₗ[K] Det K d Z),
      IsUnionIso h φ ∧ IsProductIso (totalMap h.left.1.1) (totalMap h.right.1.1) ψ ∧ ∀ x y,
        ψ (y ⊗ₜ x) = (((d * X.degree * (d * Y.degree)).negOnePow : ℤ) : K) • φ (x ⊗ₜ y) := by
  have P := isPairGluing_union h
  have Q := P.symm fun y x e =>
    h.ne y.1 x.2 y.2 ((congrArg (i · x.2) (Prod.mk.inj e).1).trans (Prod.mk.inj e).2.symm)
  obtain ⟨φ, hφ, -⟩ := existsUnique_union K d h
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isProductIso K d Q
  exact ⟨φ, ψ, hφ, hψ, apply_tmul_swap P Q hφ hψ⟩

/-- The disjoint unions in the two orders are the same surface with its boundaries numbered in
another way, and the isomorphisms agree up to the sign of graded lines. -/
theorem iso_union_swap {Z' : OpenClosedFamily (β.union α) (β'.union α') n}
    (a : DisjointUnion K d X Y Z) (b : DisjointUnion K d Y X Z') :
    ∃ (u : C(ExtendedSimplex n × Z.carrier, ExtendedSimplex n × Z'.carrier))
      (h : MapsTo u Z.outgoingPart Z'.outgoingPart) (hu : IsLineIso u h),
      (∀ p x, u (p, a.left p x) = (p, b.right p x)) ∧
      (∀ p y, u (p, a.right p y) = (p, b.left p y)) ∧ ∀ x y,
        surfaceLine.pull u h hu (b.iso (y ⊗ₜ x)) =
          (((d * X.degree * (d * Y.degree)).negOnePow : ℤ) : K) • a.iso (x ⊗ₜ y) :=
  exists_pull_tmul_swap a.isUnion b.isUnion a.isUnionIso b.isUnionIso

/-- Three surfaces have the same disjoint union, whichever two are united first, up to the numbering
of its boundaries, and the isomorphisms agree. -/
theorem iso_union_assoc {W : OpenClosedFamily γ γ' n} {V : OpenClosedFamily (β.union γ) _ n}
    {T : OpenClosedFamily ((α.union β).union γ) _ n}
    {T' : OpenClosedFamily (α.union (β.union γ)) _ n} (a : DisjointUnion K d X Y Z)
    (b : DisjointUnion K d Z W T) (c : DisjointUnion K d Y W V) (e : DisjointUnion K d X V T') :
    ∃ (u : C(ExtendedSimplex n × T.carrier, ExtendedSimplex n × T'.carrier))
      (h : MapsTo u T.outgoingPart T'.outgoingPart) (hu : IsLineIso u h),
      (∀ p x, u (p, b.left p (a.left p x)) = (p, e.left p x)) ∧
      (∀ p y, u (p, b.left p (a.right p y)) = (p, e.right p (c.left p y))) ∧
      (∀ p w, u (p, b.right p w) = (p, e.right p (c.right p w))) ∧ ∀ x y w,
        surfaceLine.pull u h hu (e.iso (x ⊗ₜ c.iso (y ⊗ₜ w))) = b.iso (a.iso (x ⊗ₜ y) ⊗ₜ w) :=
  exists_pull_tmul_assoc a.isUnion b.isUnion c.isUnion e.isUnion a.isUnionIso b.isUnionIso
    c.isUnionIso e.isUnionIso

/-- The embedding of the first part, for all members of the family at once. -/
def DisjointUnion.leftMap (a : DisjointUnion K d X Y Z) (q : ExtendedSimplex n × X.carrier) :
    ExtendedSimplex n × Z.carrier := (q.1, a.left q.1 q.2)

/-- The embedding of the second part, for all members of the family at once. -/
def DisjointUnion.rightMap (a : DisjointUnion K d X Y Z) (q : ExtendedSimplex n × Y.carrier) :
    ExtendedSimplex n × Z.carrier := (q.1, a.right q.1 q.2)

/-- The isomorphisms for disjoint unions commute with pullbacks. -/
theorem pull_iso_union {X' : OpenClosedFamily α α' m} {Y' : OpenClosedFamily β β' m}
    {Z' : OpenClosedFamily (α.union β) (α'.union β') m} (a : DisjointUnion K d X Y Z)
    (a' : DisjointUnion K d X' Y' Z') (u : X'.simplex ⟶ X.simplex) (v : Y'.simplex ⟶ Y.simplex)
    (w : Z'.simplex ⟶ Z.simplex)
    (hu : ModuliSimplex.total w ∘ a'.leftMap = a.leftMap ∘ ModuliSimplex.total u)
    (hv : ModuliSimplex.total w ∘ a'.rightMap = a.rightMap ∘ ModuliSimplex.total v) (x y) :
    pull w (a.iso (x ⊗ₜ y)) = a'.iso (pull u x ⊗ₜ pull v y) :=
  pull_tmul (isPairGluing_union a.isUnion) (isPairGluing_union a'.isUnion) a.isUnionIso
    a'.isUnionIso v u w (congrFun hv) (congrFun hu) _ _

variable (L K d n) in
/-- There is an empty surface.  Its determinant line has the number `1`, and with this section it is
a unit for disjoint unions: the union of it and a surface is the same surface, with its boundaries
numbered in another way. -/
theorem exists_empty_unit :
    ∃ (E : OpenClosedFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n) (s : Det K d E),
      IsEmpty E.carrier ∧ surfaceLine.IsOne s ∧ ∀ {β β'} {Y : OpenClosedFamily β β' n},
        (∀ {Z} (a : DisjointUnion K d E Y Z), ∃ u h hu, (∀ p y, u (p, y) = (p, a.right p y)) ∧
          ∀ y, surfaceLine.pull u h hu (a.iso (s ⊗ₜ y)) = y) ∧
        ∀ {Z} (a : DisjointUnion K d Y E Z), ∃ u h hu, (∀ p y, u (p, y) = (p, a.left p y)) ∧
          ∀ y, surfaceLine.pull u h hu (a.iso (y ⊗ₜ s)) = y :=
  let ⟨E, _, s, hs⟩ := exists_isOne_empty L K d n
  ⟨E, s, ‹_›, hs, fun a => exists_pull_empty_tmul a.isUnion a.isUnionIso hs,
    fun a => exists_pull_tmul_empty a.isUnion a.isUnionIso hs⟩

/-- A composite of disjoint unions is the disjoint union of the composites.  The isomorphisms agree
up to the sign of the exchange of `det Y'` and `det X`. -/
theorem iso_interchange {α'' β'' : OpenClosedBoundary L} {X' : OpenClosedFamily α' α'' n}
    {Y' : OpenClosedFamily β' β'' n} {Z' : OpenClosedFamily (α'.union β') (α''.union β'') n}
    {T : OpenClosedFamily (α.union β) (α''.union β'') n} {V : OpenClosedFamily α α'' n}
    {W : OpenClosedFamily β β'' n} (a : DisjointUnion K d X Y Z) (a' : DisjointUnion K d X' Y' Z')
    (t : Composite K d Z Z' T) (v : Composite K d X X' V) (w : Composite K d Y Y' W) :
    ∃ u : DisjointUnion K d V W T, ∀ x y x' y', u.iso (v.iso (x' ⊗ₜ x) ⊗ₜ w.iso (y' ⊗ₜ y)) =
      (((d * Y'.degree * (d * X.degree)).negOnePow : ℤ) : K) •
        t.iso (a'.iso (x' ⊗ₜ y') ⊗ₜ a.iso (x ⊗ₜ y)) :=
  (a.isUnion.interchange a'.isUnion t.isComposite v.isComposite w.isComposite).elim fun _ h =>
    h.elim fun _ ⟨hu, e₁, e₂, e₃, e₄⟩ =>
      ⟨⟨_, _, hu, _, (existsUnique_union K d hu).choose_spec.1⟩, tmul_interchange a.isUnion
        a'.isUnion t.isComposite v.isComposite w.isComposite hu e₁ e₂ e₃ e₄ a.isUnionIso
          a'.isUnionIso t.isGluing v.isGluing w.isGluing (existsUnique_union K d hu).choose_spec.1⟩

end Unions

section Units

variable (K d) in
/-- A union of strips and annuli of width zero has a section that is a unit for gluing. -/
theorem exists_unit {S : OpenClosedFamily α α n} (hS : ∀ b x, ∃ k z, S.outgoing k b z = x) :
    ∃ s : Det K d S,
      (∀ {β} {X : OpenClosedFamily α β n} (a : Composite K d S X X), (a.right = fun _ => id) →
        ∀ x, a.iso (x ⊗ₜ s) = x) ∧
      ∀ {β} {X : OpenClosedFamily β α n} (a : Composite K d X S X), (a.left = fun _ => id) →
        ∀ x, a.iso (s ⊗ₜ x) = x := by
  obtain ⟨o, ho⟩ := exists_isOne fun q => (hS q.1 q.2 : q ∈ outgoingEnds S)
  refine ⟨(endEquiv S).symm (o.power K d), fun ⟨_, _, h, _, hφ⟩ e => ?_,
    fun ⟨_, _, h, _, hφ⟩ e => ?_⟩
  · cases e
    exact tmul_unit ho h hφ
  · cases e
    exact unit_tmul ho h hφ

/-- The section `s` over an annulus has the coordinate `1` at the class `1` and the class with the
value `1` on the outgoing circle, once around anticlockwise. -/
def IsStandard {X : OpenClosedFamily α ⟨1, 0, Fin.elim0, Fin.elim0⟩ n} (s : Det K d X) : Prop :=
  ∃ (x : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0))
    (y : Basis (Fin 0) ℤ (relativeCohomology ℤ X.outgoingPart ℤ ∅ 0))
    (z : Basis (Fin 1) ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1)),
    x 0 = relativeCohomology.unitClass ℤ rfl ∧
      (∀ b q (c : Path q q), (∀ t : unitInterval, ∃ w,
        w.1.1 = !₂[9 + 4 * Real.sin (2 * Real.pi * t), 4 * Real.cos (2 * Real.pi * t)] ∧
          c t = (b, X.outgoing (.inl 0) b w)) → relativeCohomology.evalLoop ℤ ℤ ∅ c (z 0) = 1) ∧
      s.1 _ _ ((x.prod y).reindex finSumFinEquiv) z = 1

variable (L K d n) in
/-- There is an annulus that is a single collar, incoming and outgoing at once.  It is glued from
itself and itself, and the section that has the coordinate `1` is a unit. -/
theorem exists_annulus_unit : ∃ X : OpenClosedFamily (⟨1, 0, Fin.elim0, Fin.elim0⟩ :
      OpenClosedBoundary L) ⟨1, 0, Fin.elim0, Fin.elim0⟩ n,
    (∀ b, Surjective (X.outgoing (.inl 0) b) ∧ X.incoming (.inl 0) b = X.outgoing (.inl 0) b) ∧
      ∃ s : Det K d X, IsStandard s ∧ ∃ i, ∃ h : OpenClosedFamily.IsComposite X X X i fun _ => id,
        ∃ φ, IsGluing h φ ∧ ∀ t, φ (t ⊗ₜ s) = t := by
  have hX : ∀ b, Surjective ((ThinAnnulus.family L n).outgoing (.inl 0) b) := fun _ z => ⟨z, rfl⟩
  obtain ⟨x, y, z, h, h'⟩ := exists_bases_annulus hX
  obtain ⟨s, hs⟩ := linePower.exists_apply_eq (K := K) (d := d)
    ((x.prod y).reindex finSumFinEquiv) z 1
  obtain ⟨o, ho⟩ := exists_isOne fun q =>
    (⟨.inl 0, q.2, rfl⟩ : q ∈ outgoingEnds (ThinAnnulus.family L n))
  refine ⟨_, fun b => ⟨hX b, rfl⟩, s, ⟨x, y, z, h, fun _ _ _ H => evalLoop_eq_one h h' H, hs⟩,
    (FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.exists_isComposite_refl_left
      ⟨by rintro b ⟨k | k, w⟩ <;> [rfl; exact k.elim0], fun _ z => ⟨⟨.inl 0, z⟩, rfl⟩⟩ _).imp
        fun _ hi => ⟨hi, _, (existsUnique_composite K d hi).choose_spec.1, fun t => ?_⟩⟩
  rw [eq_symm_power_of_apply_eq_one hX h' hs ho]
  exact tmul_unit ho hi (existsUnique_composite K d hi).choose_spec.1 t

end Units

section Open

/-- For surfaces without closed boundaries, the isomorphism is that of the exact sequence relative
to the outgoing open boundaries. -/
theorem isGluing_iff_of_open {α β γ : OpenBoundary L} {X : OpenClosedFamily α.1 β.1 n}
    {Y : OpenClosedFamily β.1 γ.1 n} {Z : OpenClosedFamily α.1 γ.1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsComposite X Y Z i j) {φ : Det K d Y ⊗[K] Det K d X ≃ₗ[K] Det K d Z} :
    IsGluing h φ ↔ surfaceLine.IsGluing (totalMap h.left.1.1) (totalMap h.right.1.1) φ := by
  have key : ∀ {ψ : Det K d Y ⊗[K] Det K d X ≃ₗ[K] Det K d Z},
      surfaceLine.IsGluing (totalMap h.left.1.1) (totalMap h.right.1.1) ψ → IsGluing h ψ :=
    isProductIso_of_open (isPairGluing_composite h)
      (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing
  have H := (h.existsUnique_isGluing K d).choose_spec.1
  refine ⟨fun hφ => ?_, key⟩
  rwa [(existsUnique_composite K d h).unique hφ (key H)]

/-- For surfaces without closed boundaries, the isomorphism for a disjoint union is that of the
exact sequence relative to the outgoing open boundaries, too. -/
theorem isUnionIso_iff_of_open {α α' β β' : OpenBoundary L} {X : OpenClosedFamily α.1 α'.1 n}
    {Y : OpenClosedFamily β.1 β'.1 n} {Z : OpenClosedFamily (α.union β).1 (α'.union β').1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsUnion X Y Z i j) {φ : Det K d X ⊗[K] Det K d Y ≃ₗ[K] Det K d Z} :
    IsUnionIso h φ ↔ surfaceLine.IsGluing (totalMap h.right.1.1) (totalMap h.left.1.1) φ := by
  have key : ∀ {ψ : Det K d X ⊗[K] Det K d Y ≃ₗ[K] Det K d Z},
      surfaceLine.IsGluing (totalMap h.right.1.1) (totalMap h.left.1.1) ψ → IsUnionIso h ψ :=
    isProductIso_of_open (isPairGluing_union h)
      (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPairGluing
  have H := (h.existsUnique_isGluing K d).choose_spec.1
  refine ⟨fun hφ => ?_, key⟩
  rwa [(existsUnique_union K d h).unique hφ (key H)]

end Open

end OutgoingLineSanity

end

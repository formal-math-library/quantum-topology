import Canon.LanglandsStatement.SatakeFunctor.ChainSections
import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant
import Mathlib.RingTheory.PicardGroup

/-!
# Chains of modifications with square roots of their relative determinants

A run of steps of a chain has the relative determinant of the adjoint sections of the bundles at
its two ends, and a root is a line with its square identified with it.  A run split into an
earlier and a later one has, as root, the product of theirs, compatibly with composing the
relative determinants.  For one step these are the square roots over the Hecke space; for two
they are the square roots on the space of convolution.

## Main definitions

* `LanglandsStatement.RootedChainPoint k H X`: the category of chains with these roots.
* `LanglandsStatement.RootedChainPoint.toChain`: forgetting the roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat TensorProduct

namespace LanglandsStatement

open FactorisationOperation RelativeDet

namespace RootSet

variable {ρ : FactorisationOperation.{w}} {D D₁ D₂ D₃ : RootSet ρ}

lemma agreesOff_before_after (D : RootSet ρ) :
    ChainNode.AgreesOff D.before D.after D.labels := fun a ha _ hj _ =>
  ⟨a, by_contra fun h => ha ⟨Or.inl, fun h' => h'.resolve_right h⟩, hj⟩

lemma IsSplit.agreesOff_before_middle (h : IsSplit D₁ D₂ D₃) :
    ChainNode.AgreesOff D₃.before h.middle D₃.labels := fun a ha _ hj _ =>
  ⟨a, h.subset_left (by_contra fun h' => ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩), hj⟩

lemma IsSplit.agreesOff_middle_after (h : IsSplit D₁ D₂ D₃) :
    ChainNode.AgreesOff h.middle D₃.after D₃.labels := fun a ha _ hj _ =>
  ⟨a, by_contra fun h' => ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
    fun h'' => Or.inl (h''.resolve_right h')⟩, hj⟩

lemma IsSplit.around_before_left (h : IsSplit D₁ D₂ D₃) :
    D₃.before.around D₃.labels ≤ D₁.before.around D₁.labels :=
  h.before_le_left

lemma IsSplit.around_middle_left (h : IsSplit D₁ D₂ D₃) :
    h.middle.around D₃.labels ≤ D₁.after.around D₁.labels :=
  h.middle_le_left

lemma IsSplit.around_middle_right (h : IsSplit D₁ D₂ D₃) :
    h.middle.around D₃.labels ≤ D₂.before.around D₂.labels :=
  h.middle_le_right

lemma IsSplit.around_after_right (h : IsSplit D₁ D₂ D₃) :
    D₃.after.around D₃.labels ≤ D₂.after.around D₂.labels :=
  h.after_le_right

end RootSet

namespace ChainPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The ideal, on the disc around some labels, of the union of the graphs of their points: the
functions that vanish on every one of the graphs.  Its powers give the topology of the disc.

See more: zhu-intro-affine-grassmannians p.19 ; zhu-intro-affine-grassmannians p.39 ; zhu-intro-affine-grassmannians p.38 -/
abbrev graphsUnionIdeal (A : ChainPoint.{u, w} X (hopfGroup k H)) (L : Set (Label A.operation)) :
    Ideal (PuncturedDiscData.functionsFunctor.obj (A.discOn L) : Type u) :=
  (⨅ i, pointDiscIdeal (A.discOn L).tuple i).map
    (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom

/-- The relative determinant of the adjoint sections of the bundles at the ends of a run of
steps, the lattices being open for the powers of the ideal of the graphs. -/
abbrev runLine (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    Submodule A.algebra (Family A.algebra (A.graphsUnionIdeal D.labels)
      (A.agreeing D.agreesOff_before_after)) :=
  relativeDetLine A.algebra (A.graphsUnionIdeal D.labels) (A.agreeing D.agreesOff_before_after)

/-- The relative determinant of a run of steps: the line of the relative determinants of the
adjoint sections of the bundles at its two ends.  The group may be any affine algebraic group over
any field and `X` any proper scheme.  In the source `X` is a smooth projective curve over an
algebraically closed field of characteristic zero and the group is reductive, so that the two
lattices of sections have one index.

See more: zhu-intro-affine-grassmannians p.19 ; glc-ii-kac-moody-fle p.107
Convention: on the disc around the points of the run, of pairs agreeing off them; order det(Λ₁|Λ₂) for the bundle before and the one after, so inverse to (10.5), the line (10.6); any affine algebraic group over any field, in the source a reductive one, so that the two lattices have one index. -/
def RunDet (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    ModuleCat.{u} A.algebra :=
  letI : AddCommGroup (A.runLine D) := Module.addCommMonoidToAddCommGroup A.algebra
  ModuleCat.of A.algebra (A.runLine D)

/-- The maps from the square of a line to the relative determinant of a run. -/
abbrev SquareMap (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)
    (M : ModuleCat.{u} A.algebra) : Type u :=
  M ⊗[A.algebra] M →ₗ[A.algebra] A.RunDet D

section Composite

variable (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
  (h : RootSet.IsSplit D₁ D₂ D₃) (ω₁ : A.RunDet D₁) (ω₂ : A.RunDet D₂) (ω₃ : A.RunDet D₃)

/-- An element of the relative determinant of a run is composed of one for its earlier and one for
its later part: it is the image of their product by the canonical isomorphism
`γ₁₂₃ : det(Λ₁|Λ₂) ⊗ det(Λ₂|Λ₃) ≅ det(Λ₁|Λ₃)` for the bundles before, between and after the parts.

See more: zhu-intro-affine-grassmannians p.19
Convention: the isomorphism of the relative determinants of three lattices, as a relation on their elements; each part's line is first carried to the disc around the whole run, its two bundles being identified off the points of the part. -/
def IsRunComposite : Prop :=
  let L₁ := relativeDetLine A.algebra (A.graphsUnionIdeal D₃.labels)
    (A.agreeing h.agreesOff_before_middle)
  let L₂ := relativeDetLine A.algebra (A.graphsUnionIdeal D₃.labels)
    (A.agreeing h.agreesOff_middle_after)
  ∃ (e₁ : A.RunDet D₁ ≃ₗ[A.algebra] L₁) (e₂ : A.RunDet D₂ ≃ₗ[A.algebra] L₂)
    (γ : L₁ ⊗[A.algebra] L₂ ≃ₗ[A.algebra] A.RunDet D₃),
    IsExtensionOf (A.sectionsRestrict h.labels_left h.around_before_left)
        (A.sectionsRestrict h.labels_left h.around_middle_left) e₁ ∧
      IsExtensionOf (A.sectionsRestrict h.labels_right h.around_middle_right)
          (A.sectionsRestrict h.labels_right h.around_after_right) e₂ ∧
        IsComposite γ ∧ ω₃ = γ (e₁ ω₁ ⊗ₜ e₂ ω₂)

end Composite

/-- The map identifies the square with the relative determinant. -/
abbrev SquareMap.IsBijective {A : ChainPoint.{u, w} X (hopfGroup k H)} {D : RootSet A.operation}
    {M : ModuleCat.{u} A.algebra} (f : A.SquareMap D M) : Prop :=
  Function.Bijective f

/-- With the map the module is a square root of the relative determinant: a line whose square is
identified with it. -/
abbrev SquareMap.IsRoot {A : ChainPoint.{u, w} X (hopfGroup k H)} {D : RootSet A.operation}
    {M : ModuleCat.{u} A.algebra} (f : A.SquareMap D M) : Prop :=
  Module.Invertible A.algebra M ∧ SquareMap.IsBijective f

/-- A product of lines squares to the composite of relative determinants. -/
abbrev IsSquareMul (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {M₁ M₂ M₃ : ModuleCat.{u} A.algebra} (f₁ : A.SquareMap D₁ M₁)
    (f₂ : A.SquareMap D₂ M₂) (f₃ : A.SquareMap D₃ M₃)
    (μ : M₁ ⊗[A.algebra] M₂ →ₗ[A.algebra] M₃) : Prop :=
  ∀ (x₁ y₁ : M₁) (x₂ y₂ : M₂), A.IsRunComposite h (f₁ (x₁ ⊗ₜ y₁)) (f₂ (x₂ ⊗ₜ y₂))
    (f₃ (μ (x₁ ⊗ₜ x₂) ⊗ₜ μ (y₁ ⊗ₜ y₂)))

section Laws

variable {R : Type u} [CommRing R] {M₁ M₂ M₃ M₁₂ M₂₃ M : ModuleCat.{u} R}

/-- The two ways to multiply three lines agree. -/
abbrev IsAssociativeMul (μ₁₂ : M₁ ⊗[R] M₂ →ₗ[R] M₁₂) (μ : M₁₂ ⊗[R] M₃ →ₗ[R] M)
    (μ₂₃ : M₂ ⊗[R] M₃ →ₗ[R] M₂₃) (μ' : M₁ ⊗[R] M₂₃ →ₗ[R] M) : Prop :=
  ∀ (x : M₁) (y : M₂) (z : M₃), μ (μ₁₂ (x ⊗ₜ y) ⊗ₜ z) = μ' (x ⊗ₜ μ₂₃ (y ⊗ₜ z))

/-- The two orders to multiply two lines agree, with no sign. -/
abbrev IsSwappedMul (μ : M₁ ⊗[R] M₂ →ₗ[R] M₃) (μ' : M₂ ⊗[R] M₁ →ₗ[R] M₃) : Prop :=
  ∀ (x : M₁) (y : M₂), μ' (y ⊗ₜ x) = μ (x ⊗ₜ y)

end Laws

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
  {D : RootSet A.operation} {D' : RootSet B.operation}

/-- The map of the sections just before runs over each other. -/
abbrev pushBefore (h : RootSet.IsComap f.operation D D') :
    A.SectionsOn D.labels D.before →ₛₗ[f.map.hom.toRingHom] B.SectionsOn D'.labels D'.before :=
  pushSections f (L := D.labels) (L' := D'.labels) (n := D.before) (n' := D'.before)
    h.before_le_lift

/-- The map of the sections just after runs over each other. -/
abbrev pushAfter (h : RootSet.IsComap f.operation D D') :
    A.SectionsOn D.labels D.after →ₛₗ[f.map.hom.toRingHom] B.SectionsOn D'.labels D'.after :=
  pushSections f (L := D.labels) (L' := D'.labels) (n := D.after) (n' := D'.after)
    h.after_le_lift

/-- An element of the relative determinant of a run goes to one of a run of the part below it along
a morphism of chains on discs: the first is carried to the second by the maps of the sections just
before and just after the runs.

See more: zhu-intro-affine-grassmannians p.19
Convention: the pullback of relative determinant lines along a morphism, as a relation on their elements. -/
def IsRunPushed (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D) (ω' : B.RunDet D') : Prop :=
  IsPushedBy (pushBefore f h) (pushAfter f h) ω.1 ω'.1

/-- A map of square roots of relative determinants, over a morphism of chains: under the
identifications of the squares of the lines with the relative determinants of the runs, the square
of the map is the pullback of these.

See more: zhu-intro-affine-grassmannians p.19 ; glc-i-construction-functor p.9
Convention: pullback of relative determinants is being pushed along the maps of sections, the naturality of Lemma 1.5.6 (1) for a morphism of chains; said of a given semilinear map of the lines: morphisms in the gerbe of square roots commute with it. -/
abbrev IsRootSquare (h : RootSet.IsComap f.operation D D') {M : ModuleCat.{u} A.algebra}
    {N : ModuleCat.{u} B.algebra} {sq : A.SquareMap D M} {sq' : B.SquareMap D' N}
    (_ : SquareMap.IsRoot sq) (_ : SquareMap.IsRoot sq') (φ : M →ₛₗ[f.map.hom.toRingHom] N) :
    Prop :=
  ∀ x y : M, IsRunPushed f h (sq (x ⊗ₜ y)) (sq' (φ x ⊗ₜ φ y))

variable {f}

/-- The identity pulls every relative determinant back to itself. -/
theorem isRunPushed_self (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D)
    (ω : A.RunDet D) : IsRunPushed (ChainPoint.Hom.id A) h ω ω :=
  IsPushedBy.refl (fun _ => rfl) (pushSections_id (L := D.labels) (n := D.before) h.before_le_lift)
    (pushSections_id (L := D.labels) (n := D.after) h.after_le_lift) _

/-- Pullback along a composite is pullback twice. -/
theorem IsRunPushed.trans {C : ChainPoint.{u, w} X (hopfGroup k H)} {g : ChainPoint.Hom B C}
    {D'' : RootSet C.operation} {h : RootSet.IsComap f.operation D D'}
    {h' : RootSet.IsComap g.operation D' D''} {ω : A.RunDet D} {ω' : B.RunDet D'}
    {ω'' : C.RunDet D''} (hω : IsRunPushed f h ω ω') (hω' : IsRunPushed g h' ω' ω'')
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp f g).operation D D'') :
    IsRunPushed (ChainPoint.Hom.comp f g) h'' ω ω'' :=
  IsPushedBy.comp (fun _ => rfl)
    (fun v => (pushSections_comp f g (L := D.labels) (L' := D'.labels) (L'' := D''.labels)
      (n := D.before) (n' := D'.before) (n'' := D''.before) h.before_le_lift h'.before_le_lift
      h''.before_le_lift v).symm)
    (fun v => (pushSections_comp f g (L := D.labels) (L' := D'.labels) (L'' := D''.labels)
      (n := D.after) (n' := D'.after) (n'' := D''.after) h.after_le_lift h'.after_le_lift
      h''.after_le_lift v).symm) hω hω'

/-- The identity of lines squares to the identity of relative determinants. -/
theorem isRootSquare_id {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) {M : ModuleCat.{u} A.algebra}
    {sq : A.SquareMap D M} (hs : SquareMap.IsRoot sq)
    (φ : M →ₛₗ[(ChainPoint.Hom.id A).map.hom.toRingHom] M) (hφ : ∀ x, φ x = x) :
    IsRootSquare (ChainPoint.Hom.id A) h hs hs φ := by
  intro x y
  have e : φ x ⊗ₜ[A.algebra] φ y = x ⊗ₜ y := congrArg₂ (TensorProduct.tmul _) (hφ x) (hφ y)
  exact Eq.mpr (congrArg (IsRunPushed _ h _) (congrArg sq e)) (isRunPushed_self h _)

end ChainPoint

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- A point with a chain of modifications and square roots: a line for every run of steps, its
square identified with the relative determinant of the adjoint sections at the two ends, and the
products of the lines of an earlier and a later run, compatible with composition.  For a single
step this is a point of the gerbe of square roots of the determinant line of the Hecke space.
By (10.5) and (10.6) the line of a run is the ratio of detBunG at the bundle after it and the one
before, in which the normalisation by the trivial bundle cancels.  The products are the
multiplicative structure of that line.  For reductive groups they need no sign `(-1) ^ (r * s)`: the
quotients of the two lattices of sections by a common one have the same rank, so `r` and `s` are 0.
The group may be any affine algebraic group over any field and `X` any proper scheme, where the
source has a reductive group and a smooth projective curve over an algebraically closed field of
characteristic zero; outside reductive groups the products have no sign either.

See more: glc-i-construction-functor p.9 ; zhu-intro-affine-grassmannians p.19 ; zhu-intro-affine-grassmannians p.20 ; glc-ii-kac-moody-fle p.16 ; glc-ii-kac-moody-fle p.107
Convention: square roots are lines with squares identified, of the relative determinant on the local Hecke stack, in place of detBunG, whose ratios it gives by (10.5), (10.6); multiplicative (GLC II 1.1.14): all runs have roots, with products, no choice; no Koszul sign: for reductive G the relative rank is 0; any affine G. -/
structure RootedChainPoint : Type (max (u + 1) w) where
  /-- The chain. -/
  chain : ChainPoint.{u, w} X (hopfGroup k H)
  /-- The line of a run. -/
  root (D : RootSet chain.operation) : ModuleCat.{u} chain.algebra
  invertible (D : RootSet chain.operation) : Module.Invertible chain.algebra (root D)
  /-- The identification of the square of a line. -/
  square (D : RootSet chain.operation) : chain.SquareMap D (root D)
  square_bijective (D : RootSet chain.operation) : ChainPoint.SquareMap.IsBijective (square D)
  /-- The product of the lines of an earlier and of a later run. -/
  mul {D₁ D₂ D₃ : RootSet chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    root D₁ ⊗[chain.algebra] root D₂ →ₗ[chain.algebra] root D₃
  mul_bijective {D₁ D₂ D₃ : RootSet chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    Function.Bijective (mul h)
  square_mul {D₁ D₂ D₃ : RootSet chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    chain.IsSquareMul h (square D₁) (square D₂) (square D₃) (mul h)
  /-- Products are associative. -/
  mul_mul {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet chain.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) :
    ChainPoint.IsAssociativeMul (mul h₁₂) (mul h) (mul h₂₃) (mul h')
  /-- The product of two runs of which neither is before the other does not depend on their
  order. -/
  mul_swap {D₁ D₂ D₃ : RootSet chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit D₂ D₁ D₃) : ChainPoint.IsSwappedMul (mul h) (mul h')

namespace RootedChainPoint

variable {k H X} {A B C : RootedChainPoint.{u, w} k H X}

variable (A) in
theorem isRoot (D : RootSet A.chain.operation) : ChainPoint.SquareMap.IsRoot (A.square D) :=
  ⟨A.invertible D, A.square_bijective D⟩

variable (A) in
/-- The identification of the lines of equal runs. -/
def rootCast {D D' : RootSet A.chain.operation} (e : D = D') :
    A.root D →ₗ[A.chain.algebra] A.root D' :=
  (eqToHom (congrArg A.root e)).hom

@[simp] lemma rootCast_rfl {D : RootSet A.chain.operation} (e : D = D) (x : A.root D) :
    A.rootCast e x = x :=
  rfl

/-- Products are compatible with the identifications of lines of equal runs. -/
theorem rootCast_mul {D₁ D₂ D₃ E₁ E₂ E₃ : RootSet A.chain.operation} (e₁ : D₁ = E₁) (e₂ : D₂ = E₂)
    (e₃ : D₃ = E₃) (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit E₁ E₂ E₃) (x : A.root D₁)
    (y : A.root D₂) :
    A.rootCast e₃ (A.mul h (x ⊗ₜ y)) = A.mul h' (A.rootCast e₁ x ⊗ₜ A.rootCast e₂ y) := by
  subst e₁ e₂ e₃
  simp only [rootCast_rfl]

/-- A morphism of chains with roots: a morphism of chains and, for every run of the part, a base
change of the lines of the run over it, compatible with the squares and the products.

See more: glc-i-construction-functor p.9 ; zhu-intro-affine-grassmannians p.43 ; glc-ii-kac-moody-fle p.16
Convention: the gerbes are the local ones, so a map for every root that `RootedChainPoint` keeps, products respected; every run of the target has exactly one run over it, the inputs over its own (`RootSet.comap`): every root of the target gets its map, as for a point pulled back in a gerbe. -/
structure Hom (A B : RootedChainPoint.{u, w} k H X) where
  /-- The morphism of chains. -/
  chain : ChainPoint.Hom A.chain B.chain
  /-- The maps of lines. -/
  root {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
    (h : RootSet.IsComap chain.operation D D') :
    A.root D →ₛₗ[chain.map.hom.toRingHom] B.root D'
  span_root {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
    (h : RootSet.IsComap chain.operation D D') :
    Submodule.span B.chain.algebra (Set.range (root h)) = ⊤
  root_square {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
    (h : RootSet.IsComap chain.operation D D') :
    ChainPoint.IsRootSquare chain h (A.isRoot D) (B.isRoot D') (root h)
  root_mul {D₁ D₂ D₃ : RootSet A.chain.operation} {E₁ E₂ E₃ : RootSet B.chain.operation}
    (h₁ : RootSet.IsComap chain.operation D₁ E₁) (h₂ : RootSet.IsComap chain.operation D₂ E₂)
    (h₃ : RootSet.IsComap chain.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) (x : A.root D₁) (y : A.root D₂) :
    root h₃ (A.mul h (x ⊗ₜ y)) = B.mul h' (root h₁ x ⊗ₜ root h₂ y)

theorem Hom.ext' {f g : Hom A B} (hc : f.chain = g.chain)
    (hr : ∀ {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
      (h : RootSet.IsComap f.chain.operation D D') (h' : RootSet.IsComap g.chain.operation D D')
      (x : A.root D), f.root h x = g.root h' x) : f = g := by
  obtain ⟨c, r, _, _, _⟩ := f
  obtain ⟨c', r', _, _, _⟩ := g
  dsimp only at hc
  subst hc
  obtain rfl : @r = @r' := funext fun D => funext fun D' => funext fun h =>
    LinearMap.ext fun x => hr h h x
  rfl

/-- The identity. -/
def Hom.id (A : RootedChainPoint.{u, w} k H X) : Hom A A where
  chain := ChainPoint.Hom.id A.chain
  root {D D'} h :=
    { toFun := A.rootCast (RootSet.isComap_id_iff.1 h)
      map_add' := map_add _
      map_smul' := (A.rootCast (RootSet.isComap_id_iff.1 h)).map_smul }
  span_root {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    exact top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩
  root_square {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    exact ChainPoint.isRootSquare_id h (A.isRoot D) _ fun _ => rfl
  root_mul h₁ h₂ h₃ h h' x y := A.rootCast_mul (RootSet.isComap_id_iff.1 h₁)
    (RootSet.isComap_id_iff.1 h₂) (RootSet.isComap_id_iff.1 h₃) h h' x y

/-- The composite. -/
def Hom.comp (f : Hom A B) (g : Hom B C) : Hom A C where
  chain := ChainPoint.Hom.comp f.chain g.chain
  root {D D''} h :=
    { toFun := fun x => g.root (RootSet.isComap_comap g.chain.operation D'') (f.root h.of_comp x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [map_smulₛₗ, map_smulₛₗ]; rfl }
  span_root {D D''} h := by
    refine top_unique ((g.span_root (RootSet.isComap_comap g.chain.operation D'')).ge.trans
      (Submodule.span_le.2 ?_))
    rintro _ ⟨z, rfl⟩
    have hz := (f.span_root h.of_comp).ge (Submodule.mem_top (x := z))
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      exact Submodule.subset_span ⟨x, rfl⟩
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ ha
  root_square {D D''} h x y :=
    (f.root_square h.of_comp x y).trans (g.root_square _ _ _) h
  root_mul {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y :=
    (congrArg (g.root (RootSet.isComap_comap g.chain.operation E₃))
      (f.root_mul h₁.of_comp h₂.of_comp h₃.of_comp h
        (h'.comap (RootSet.isComap_comap _ E₁) (RootSet.isComap_comap _ E₂)
          (RootSet.isComap_comap _ E₃)) x y)).trans
      (g.root_mul _ _ _ _ h' _ _)

/-- The composite through any run over a run of the last part. -/
theorem Hom.comp_root (f : Hom A B) (g : Hom B C) {D : RootSet A.chain.operation}
    {D' : RootSet B.chain.operation} {D'' : RootSet C.chain.operation}
    (h : RootSet.IsComap (Hom.comp f g).chain.operation D D'')
    (h₁ : RootSet.IsComap f.chain.operation D D') (h₂ : RootSet.IsComap g.chain.operation D' D'')
    (x : A.root D) : (Hom.comp f g).root h x = g.root h₂ (f.root h₁ x) := by
  obtain rfl := h₂.eq_comap
  rfl

theorem Hom.id_comp (f : Hom A B) : Hom.comp (Hom.id A) f = f :=
  Hom.ext' (ChainPoint.Hom.id_comp f.chain) fun h h' x =>
    Hom.comp_root _ f h (RootSet.isComap_id_iff.2 rfl) h' x

theorem Hom.comp_id (f : Hom A B) : Hom.comp f (Hom.id B) = f :=
  Hom.ext' (ChainPoint.Hom.comp_id f.chain) fun h h' x =>
    Hom.comp_root f _ h h' (RootSet.isComap_id_iff.2 rfl) x

theorem Hom.assoc {D : RootedChainPoint.{u, w} k H X} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    Hom.comp (Hom.comp f g) h = Hom.comp f (Hom.comp g h) :=
  Hom.ext' (ChainPoint.Hom.assoc f.chain g.chain h.chain) fun {E₀ E₃} e e' x => by
    let E₂ := RootSet.comap h.chain.operation E₃
    let E₁ := RootSet.comap g.chain.operation E₂
    have h₂ : RootSet.IsComap h.chain.operation E₂ E₃ := RootSet.isComap_comap _ _
    have h₁ : RootSet.IsComap g.chain.operation E₁ E₂ := RootSet.isComap_comap _ _
    have h₀₂ : RootSet.IsComap (Hom.comp f g).chain.operation E₀ E₂ := RootSet.IsComap.of_comp e
    have h₀ : RootSet.IsComap f.chain.operation E₀ E₁ := RootSet.IsComap.of_comp h₀₂
    exact (Hom.comp_root (Hom.comp f g) h e h₀₂ h₂ x).trans
      ((congrArg (h.root h₂) (Hom.comp_root f g h₀₂ h₀ h₁ x)).trans
        ((Hom.comp_root f (Hom.comp g h) e' h₀ (h₁.comp h₂) x).trans
          (Hom.comp_root g h (h₁.comp h₂) h₁ h₂ _)).symm)

/-- The category of chains with roots: composites compose the morphisms of chains and, through the
run of the middle part over a run of the last, the maps of lines.

See more: glc-i-construction-functor p.9 ; zhu-intro-affine-grassmannians p.43 ; glc-ii-kac-moody-fle p.16
Convention: the gerbe of square roots is the local one, of relative determinants, over chains: on a chain of several steps it is the product of the steps' μ₂-gerbes, a sign for each step, as on a convolution space; morphisms are those of chains with compatible maps of all roots. -/
instance category : Category (RootedChainPoint.{u, w} k H X) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

variable (k H X) in
/-- Forgetting the roots. -/
def toChain : RootedChainPoint.{u, w} k H X ⥤ ChainPoint.{u, w} X (hopfGroup k H) where
  obj A := A.chain
  map {A B} (f : Hom A B) := f.chain

end RootedChainPoint

end LanglandsStatement
